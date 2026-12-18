//! Host tools used at verification boundaries must never come from project PATH.
use anyhow::{Context, Result};
use std::collections::{BTreeSet, HashMap};
use std::fs;
use std::ops::{Deref, DerefMut};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};

const SYSTEM_BINS: [&str; 6] = [
    "/usr/bin",
    "/bin",
    "/usr/local/bin",
    "/usr/sbin",
    "/sbin",
    "/run/current-system/sw/bin",
];

pub(crate) fn trusted_sys_path() -> String {
    match option_env!("TURBO_LEAN_NIX_SYS_PATH") {
        Some(nix_p) if !nix_p.is_empty() => {
            format!("{nix_p}:/run/current-system/sw/bin:/usr/bin:/bin")
        }
        _ if Path::new("/run/current-system/sw/bin").is_dir() => {
            "/run/current-system/sw/bin:/usr/bin:/bin".to_string()
        }
        _ => "/usr/bin:/bin".to_string(),
    }
}

pub(crate) fn outside_checkout(path: &Path, project: &Path) -> Result<PathBuf> {
    anyhow::ensure!(
        path.is_absolute(),
        "Trusted executable must be absolute: {}",
        path.display()
    );
    let path = path
        .canonicalize()
        .with_context(|| format!("Cannot resolve {}", path.display()))?;
    let project = project.canonicalize()?;
    let checkout = project
        .ancestors()
        .find(|p| p.join(".git").exists())
        .unwrap_or(&project);
    anyhow::ensure!(
        !path.starts_with(checkout) && !path.ancestors().any(|p| p.join(".git").exists()),
        "Trusted executable is inside a project/checkout: {}",
        path.display()
    );
    anyhow::ensure!(
        path.is_file(),
        "Trusted executable is not a file: {}",
        path.display()
    );
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        anyhow::ensure!(
            fs::metadata(&path)?.permissions().mode() & 0o111 != 0,
            "Trusted executable is not executable: {}",
            path.display()
        );
    }
    Ok(path)
}

pub(crate) fn system_executable(path: &Path, project: &Path) -> Result<PathBuf> {
    let path = outside_checkout(path, project)?;
    let in_nix_store_bin = path.starts_with("/nix/store/")
        && path
            .parent()
            .and_then(|p| p.file_name())
            .is_some_and(|n| n == "bin");
    anyhow::ensure!(
        in_nix_store_bin
            || SYSTEM_BINS
                .iter()
                .filter_map(|p| Path::new(p).canonicalize().ok())
                .any(|bin| path.parent() == Some(bin.as_path())),
        "Executable is outside trusted system bin directories: {}",
        path.display()
    );
    Ok(path)
}

pub(crate) fn system_command(name: &str) -> Result<Command> {
    let project = std::env::current_dir()?;
    let nix_bin = option_env!("TURBO_LEAN_NIX_SYS_PATH")
        .into_iter()
        .flat_map(|s| s.split(':'))
        .filter(|d| !d.is_empty())
        .find_map(|dir| system_executable(&Path::new(dir).join(name), &project).ok());
    let bin = nix_bin
        .or_else(|| {
            SYSTEM_BINS
                .iter()
                .find_map(|dir| system_executable(&Path::new(dir).join(name), &project).ok())
        })
        .with_context(|| format!("No trusted system executable for {name}"))?;
    let mut command = Command::new(bin);
    command.env_clear().env("PATH", trusted_sys_path());
    Ok(command)
}

struct PrivateHome(PathBuf);
impl PrivateHome {
    fn new() -> Result<Self> {
        // Ignore project-controlled TMPDIR. create_dir is exclusive and permissions
        // are private before Git can observe any files in the directory.
        use std::os::unix::fs::DirBuilderExt;
        loop {
            let path = Path::new("/tmp").join(format!(
                "turbo-git-{}-{}",
                std::process::id(),
                crate::pack::next_tmp_id()
            ));
            match fs::DirBuilder::new().mode(0o700).create(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e.into()),
            }
        }
    }
}
impl Drop for PrivateHome {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub(crate) struct GitCommand {
    command: Command,
    _home: PrivateHome,
}
impl Deref for GitCommand {
    type Target = Command;
    fn deref(&self) -> &Command {
        &self.command
    }
}
impl DerefMut for GitCommand {
    fn deref_mut(&mut self) -> &mut Command {
        &mut self.command
    }
}

/// Oldest Git that honors `GIT_NO_LAZY_FETCH`. Older Git silently fetches missing objects of a
/// partial clone, running repository-configured transports and credential helpers on the host.
const MIN_GIT: (u32, u32) = (2, 46);
/// Oldest Git accepted at all (Debian 12 ships 2.39, Ubuntu 24.04 ships 2.43). Below `MIN_GIT`
/// it is used only for a repository proven on disk to have no lazy-fetch source
/// (`no_lazy_fetch_source`); every other repository still requires `MIN_GIT`.
const MIN_GIT_FULL_CLONE: (u32, u32) = (2, 39);

/// Reject `project` unless it resolves (`.git` directory, or gitfile + `commondir`) to a
/// repository with no promisor remote, partial-clone extension, include, promisor pack or
/// alternate object store, so Git < 2.46 has nothing it could lazily fetch. Any unreadable,
/// malformed or symlinked metadata fails closed.
fn no_lazy_fetch_source(project: &Path) -> Result<()> {
    // `Ok(false)`: absent. A symlink, the wrong file type or an unreadable entry fails closed.
    let real = |p: &Path, dir: bool| match fs::symlink_metadata(p) {
        Ok(m) if m.is_dir() == dir && (dir || m.is_file()) => Ok(true),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        other => anyhow::bail!(
            "{} is not a plain {}: {other:?}",
            p.display(),
            ["file", "dir"][dir as usize]
        ),
    };
    // Git's discovery tries `<dir>/.git`, then `<dir>` itself as a bare repository, then the
    // parent. Mirror it: a bare repository (`HEAD`, `objects`, `refs`) is judged itself, and any
    // partial set of bare-repository markers before the repository found fails closed.
    let mut d = None;
    for anc in project.canonicalize()?.ancestors() {
        if fs::symlink_metadata(anc.join(".git")).is_ok() {
            d = Some(resolve_git_dirs_no_exec(anc).context("malformed `.git`")?);
            break;
        }
        let marks = ["HEAD", "objects", "refs", "commondir"]
            .map(|m| fs::symlink_metadata(anc.join(m)).is_ok());
        if marks == [true, true, true, false] {
            let dir = anc.to_path_buf();
            d = Some(GitDirPaths {
                gitdir: dir.clone(),
                commondir: dir,
            });
            break;
        }
        let at = anc.display();
        anyhow::ensure!(!marks.contains(&true), "{at} has bare-repository markers");
    }
    let d = d.context("no `.git` directory, valid gitfile or bare repository")?;
    // Git skips a gitdir whose `HEAD` or `refs` it rejects, and would search on elsewhere.
    let head = d.gitdir.join("HEAD");
    anyhow::ensure!(
        real(&head, false)? && real(&d.commondir.join("refs"), true)?,
        "no HEAD/refs"
    );
    let head = fs::read_to_string(&head)?;
    let hex = |h: &str| matches!(h.len(), 40 | 64) && h.bytes().all(|b| b.is_ascii_hexdigit());
    let head_ok = head.trim_end().strip_prefix("ref: refs/").is_some() || hex(head.trim_end());
    anyhow::ensure!(head_ok, "malformed HEAD");
    anyhow::ensure!(
        !real(&d.gitdir.join("commondir"), false)? || d.commondir != d.gitdir,
        "unreadable `commondir`"
    );
    for cfg in [
        d.commondir.join("config"),
        d.gitdir.join("config"),
        d.gitdir.join("config.worktree"),
    ] {
        if !real(&cfg, false)? {
            continue;
        }
        let text = fs::read_to_string(&cfg)?.to_ascii_lowercase();
        if let Some(m) = ["promisor", "partialclone", "include"]
            .into_iter()
            .find(|m| text.contains(m))
        {
            anyhow::bail!("{} contains `{m}`", cfg.display());
        }
        for line in text
            .lines()
            .filter(|l| l.contains("repositoryformatversion"))
        {
            format_version_0_or_1(line).with_context(|| format!("{}: {line}", cfg.display()))?;
        }
    }
    let objects = d.commondir.join("objects");
    anyhow::ensure!(real(&objects, true)?, "no object store");
    real(&objects.join("info"), true)?;
    let alternates = real(&objects.join("info/alternates"), false)?;
    anyhow::ensure!(
        !alternates,
        "alternate object store (may be a partial clone)"
    );
    if real(&objects.join("pack"), true)? {
        for entry in fs::read_dir(objects.join("pack"))? {
            let name = entry?.file_name().to_string_lossy().to_ascii_lowercase();
            anyhow::ensure!(!name.ends_with(".promisor"), "promisor pack `{name}`");
        }
    }
    Ok(())
}

/// A lowercased config line mentioning `repositoryformatversion` sets it to exactly 0 or 1.
/// The line may start with a section header and end with a `#`/`;` comment. A quote, escape or
/// continuation, a value-less (boolean) key or any other value fails closed.
fn format_version_0_or_1(line: &str) -> Result<()> {
    anyhow::ensure!(!line.contains(['"', '\\']), "quoted or escaped");
    let line = line.split(['#', ';']).next().unwrap_or_default();
    if !line.contains("repositoryformatversion") {
        return Ok(()); // Only inside the comment.
    }
    let entry = line.rsplit_once(']').map_or(line, |(_, rest)| rest);
    let (key, value) = entry.split_once('=').context("no `=` value")?;
    let ok = key.trim() == "repositoryformatversion" && matches!(value.trim(), "0" | "1");
    anyhow::ensure!(ok, "repositoryformatversion must be 0 or 1");
    Ok(())
}

/// `version` may run on `project`: Git >= 2.46 always (it honors `GIT_NO_LAZY_FETCH`), Git
/// 2.39..2.45 only on a repository `no_lazy_fetch_source` accepts.
fn lazy_fetch_gate(program: &Path, version: (u32, u32), project: &Path) -> Result<()> {
    if version >= MIN_GIT {
        return Ok(());
    }
    no_lazy_fetch_source(project).with_context(|| {
        let (git, repo) = (program.display(), project.display());
        format!(
            "{git} is Git {}.{} (no GIT_NO_LAZY_FETCH), used only on full clones; {repo} is not \
             provably one. Install Git >= 2.46 or set TURBO_LEAN_GIT=/abs/path/to/git",
            version.0, version.1
        )
    })
}

fn parse_git_version(out: &str) -> Option<(u32, u32)> {
    let rest = out
        .lines()
        .find_map(|line| line.trim().strip_prefix("git version "))?;
    let mut parts = rest.split('.');
    let major = parts.next()?.parse().ok()?;
    let minor_digits: String = parts
        .next()?
        .chars()
        .take_while(|c| c.is_ascii_digit())
        .collect();
    Some((major, minor_digits.parse().ok()?))
}

fn checked_git(path: PathBuf) -> Result<(PathBuf, (u32, u32))> {
    let out = Command::new(&path)
        .arg("version")
        .env_clear()
        .env("PATH", trusted_sys_path())
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .current_dir("/")
        .output()
        .with_context(|| format!("Cannot run {}", path.display()))?;
    anyhow::ensure!(
        out.status.success(),
        "`{} version` exited with {}: {}",
        path.display(),
        out.status,
        String::from_utf8_lossy(&out.stderr).trim()
    );
    let text = String::from_utf8_lossy(&out.stdout);
    let version = parse_git_version(&text).with_context(|| {
        format!(
            "Unrecognized Git version output {:?} from {}",
            text.trim(),
            path.display()
        )
    })?;
    let (bin, out, (major, minor)) = (path.display(), text.trim(), version);
    anyhow::ensure!(
        version >= MIN_GIT_FULL_CLONE,
        "{bin} reports `{out}` (parsed {major}.{minor}); verification requires Git >= 2.46 \
         (GIT_NO_LAZY_FETCH), or >= 2.39 on full clones: fail-closed. Install Git >= 2.46 or set \
         TURBO_LEAN_GIT=/abs/path/to/git"
    );
    Ok((path, version))
}

fn resolve_trusted_git_uncached(project: &Path) -> Result<(PathBuf, (u32, u32))> {
    if let Some(path) = std::env::var_os("TURBO_LEAN_GIT") {
        let raw = Path::new(&path);
        let vetted = outside_checkout(raw, project)
            .with_context(|| format!("Invalid TURBO_LEAN_GIT={}", raw.display()))?;
        return checked_git(vetted);
    }
    if let Some(nix_git) = option_env!("TURBO_LEAN_NIX_DEFAULT_GIT").filter(|s| !s.is_empty()) {
        if let Ok(vetted) = outside_checkout(Path::new(nix_git), project) {
            return checked_git(vetted);
        }
    }
    let candidate = SYSTEM_BINS
        .iter()
        .find_map(|dir| system_executable(&Path::new(dir).join("git"), project).ok())
        .context(
            "No trusted system Git in /usr/bin, /bin, /usr/local/bin, /usr/sbin, /sbin, or /run/current-system/sw/bin; \
             set TURBO_LEAN_GIT=/abs/path/to/git outside all checkouts",
        )?;
    checked_git(candidate)
}

/// Resolve once per process, then validate against every project (including
/// dependency checkouts). No inherited GIT_*, loader, shell or config environment.
/// Repository-local config and includes stay readable, so every key that can run a
/// program or reach the network is overridden on the command line, and lazy fetching
/// of missing partial-clone objects is disabled: a missing object is an error.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ConfigFileStamp {
    Absent,
    Present {
        is_symlink: bool,
        size: u64,
        #[cfg(unix)]
        dev: u64,
        #[cfg(unix)]
        ino: u64,
        #[cfg(unix)]
        mtime_sec: i64,
        #[cfg(unix)]
        mtime_nsec: i64,
        #[cfg(unix)]
        ctime_sec: i64,
        #[cfg(unix)]
        ctime_nsec: i64,
        /// Exact content hash for small config/HEAD files (<= 64 KiB) to eliminate same-tick
        /// filesystem timestamp collisions in rapid edits (G1–G4).
        content_blake3: Option<[u8; 32]>,
    },
}

#[derive(Debug, Clone)]
struct GitDirPaths {
    gitdir: PathBuf,
    commondir: PathBuf,
}

#[derive(Debug, Clone)]
struct GitFilterMemoEntry {
    epoch: u64,
    watched: Vec<(PathBuf, ConfigFileStamp)>,
    keys: Vec<String>,
}

/// Per-process ONLY memoization of repository Git filter keys (NEVER persisted to disk).
static GIT_FILTER_MEMO: OnceLock<Mutex<HashMap<PathBuf, GitFilterMemoEntry>>> = OnceLock::new();

/// Monotonic override set per canonical `gitdir`: any filter key ever discovered in this process
/// remains suppressed even after re-probe or foreign-code invalidation.
static GIT_FILTER_MONOTONIC_KEYS: OnceLock<Mutex<HashMap<PathBuf, BTreeSet<String>>>> =
    OnceLock::new();

/// Bumped whenever foreign code (Lakefile, Lean elaboration, bwrap job) runs so cached stat
/// entries are forced to re-probe on the next `trusted_tools::git(...)` call (G7).
static FOREIGN_EXEC_EPOCH: AtomicU64 = AtomicU64::new(0);

#[cfg(test)]
static GIT_FILTER_PROBE_COUNT_BY_GITDIR: OnceLock<Mutex<HashMap<PathBuf, u64>>> = OnceLock::new();

pub(crate) fn current_foreign_exec_epoch() -> u64 {
    FOREIGN_EXEC_EPOCH.load(Ordering::SeqCst)
}

/// Invalidate all per-process `trusted_tools::git` filter-probe cache entries after executing
/// foreign code (`lake query`, Lean elaboration, `bwrap` jobs). Monotonic filter keys discovered
/// earlier in the process remain suppressed.
pub(crate) fn invalidate_git_filter_memo() {
    FOREIGN_EXEC_EPOCH.fetch_add(1, Ordering::SeqCst);
    if let Some(m) = GIT_FILTER_MEMO.get() {
        if let Ok(mut g) = m.lock() {
            g.clear();
        }
    }
    crate::module_builder::clear_search_dir_canonical_memo();
}

#[cfg(test)]
fn git_filter_probe_count_for_gitdir_for_test(gitdir: &Path) -> u64 {
    let canon = gitdir.canonicalize().unwrap_or_else(|_| gitdir.to_path_buf());
    GIT_FILTER_PROBE_COUNT_BY_GITDIR
        .get_or_init(|| Mutex::new(HashMap::new()))
        .lock()
        .ok()
        .and_then(|g| g.get(&canon).copied())
        .unwrap_or(0)
}

#[cfg(test)]
fn git_filter_memo_keys_for_gitdir_for_test(gitdir: &Path) -> Option<Vec<String>> {
    let canon = gitdir.canonicalize().unwrap_or_else(|_| gitdir.to_path_buf());
    GIT_FILTER_MEMO
        .get_or_init(|| Mutex::new(HashMap::new()))
        .lock()
        .ok()
        .and_then(|g| g.get(&canon).map(|e| e.keys.clone()))
}

pub(crate) fn stat_config_file(path: &Path) -> ConfigFileStamp {
    let Ok(sym) = fs::symlink_metadata(path) else {
        return ConfigFileStamp::Absent;
    };
    let is_symlink = sym.file_type().is_symlink();
    let Ok(meta) = fs::metadata(path) else {
        return ConfigFileStamp::Absent;
    };
    if !meta.file_type().is_file() {
        return ConfigFileStamp::Absent;
    }
    let content_blake3 = if meta.len() <= 65_536 {
        fs::read(path).ok().map(|b| *blake3::hash(&b).as_bytes())
    } else {
        None
    };
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        ConfigFileStamp::Present {
            is_symlink,
            size: meta.len(),
            dev: meta.dev(),
            ino: meta.ino(),
            mtime_sec: meta.mtime(),
            mtime_nsec: meta.mtime_nsec(),
            ctime_sec: meta.ctime(),
            ctime_nsec: meta.ctime_nsec(),
            content_blake3,
        }
    }
    #[cfg(not(unix))]
    {
        ConfigFileStamp::Present {
            is_symlink,
            size: meta.len(),
            content_blake3,
        }
    }
}

/// Resolve `(toplevel, gitdir, commondir)` for `dir` purely from `.git` metadata without executing
/// `git`. Returns `None` if `dir` is outside a standard `.git` checkout (or is a bare repo).
pub(crate) fn resolve_repo_toplevel_and_gitdirs_no_exec(
    dir: &Path,
) -> Option<(PathBuf, PathBuf, PathBuf)> {
    let canon = dir.canonicalize().ok()?;
    let start = if canon.is_file() {
        canon.parent()?
    } else {
        canon.as_path()
    };
    for anc in start.ancestors() {
        let dot_git = anc.join(".git");
        let Ok(meta) = fs::symlink_metadata(&dot_git) else {
            continue;
        };
        let gitdir = if meta.file_type().is_dir() {
            dot_git.canonicalize().ok()?
        } else if meta.file_type().is_file() {
            let txt = fs::read_to_string(&dot_git).ok()?;
            let rest = txt.trim().strip_prefix("gitdir:")?.trim();
            let p = PathBuf::from(rest);
            let abs = if p.is_absolute() { p } else { anc.join(p) };
            abs.canonicalize().ok()?
        } else {
            return None;
        };
        let commondir = {
            let cd = gitdir.join("commondir");
            if cd.is_file() {
                let rel = fs::read_to_string(&cd).ok()?;
                let p = PathBuf::from(rel.trim());
                let abs = if p.is_absolute() { p } else { gitdir.join(p) };
                abs.canonicalize().ok()?
            } else {
                gitdir.clone()
            }
        };
        return Some((anc.to_path_buf(), gitdir, commondir));
    }
    None
}

/// Resolve `(gitdir, commondir)` for `dir` purely from `.git` metadata without executing `git`.
fn resolve_git_dirs_no_exec(dir: &Path) -> Option<GitDirPaths> {
    let (_, gitdir, commondir) = resolve_repo_toplevel_and_gitdirs_no_exec(dir)?;
    Some(GitDirPaths { gitdir, commondir })
}

/// Parse combined `git config --null --show-origin --get-regexp '^(filter\..*\.(process|smudge|clean|required)|include\.path|includeif\..+\.path)$'`
/// output in a single subprocess into `(filter_keys, optional_include_paths_if_memo_safe)`.
/// If ANY entry comes from a non-`file:` origin or uses a `~/` include path, returns
/// `(filter_keys, None)` so filters are STILL suppressed while memoization is disabled fail-closed.
fn parse_filter_and_include_show_origin_null(
    project: &Path,
    stdout: &[u8],
) -> Result<(Vec<String>, Option<Vec<PathBuf>>)> {
    let mut filter_keys = Vec::new();
    let mut inc_paths = Vec::new();
    let mut memo_safe = true;
    let mut parts = stdout.split(|b| *b == 0);
    while let Some(origin_bytes) = parts.next() {
        if origin_bytes.is_empty() {
            break;
        }
        let Some(kv_bytes) = parts.next() else {
            memo_safe = false;
            break;
        };
        let kv = std::str::from_utf8(kv_bytes)?;
        let (key, val_opt) = match kv.split_once('\n') {
            Some((k, v)) => (k, Some(v)),
            None => (kv, None),
        };
        let origin_str = std::str::from_utf8(origin_bytes).ok();
        let origin_file = origin_str.and_then(|o| o.strip_prefix("file:"));
        if origin_file.is_none() {
            memo_safe = false;
        }
        if key.starts_with("filter.") {
            filter_keys.push(key.to_owned());
            continue;
        }
        if key == "include.path" || (key.starts_with("includeif.") && key.ends_with(".path")) {
            let Some(of) = origin_file else {
                memo_safe = false;
                continue;
            };
            let origin_raw = Path::new(of);
            let origin_abs = if origin_raw.is_absolute() {
                origin_raw.to_path_buf()
            } else {
                project.join(origin_raw)
            };
            let Some(origin_dir) = origin_abs.parent() else {
                memo_safe = false;
                continue;
            };
            let val = val_opt.unwrap_or("").trim();
            if val.is_empty() {
                continue;
            }
            if val.starts_with("~/") {
                memo_safe = false;
                continue;
            }
            let p = PathBuf::from(val);
            let resolved = if p.is_absolute() {
                p
            } else {
                origin_dir.join(p)
            };
            inc_paths.push(resolved);
        }
    }
    Ok((filter_keys, memo_safe.then_some(inc_paths)))
}

fn build_watched_config_stamps(
    dirs: &GitDirPaths,
    extra_includes: &[PathBuf],
) -> Vec<(PathBuf, ConfigFileStamp)> {
    let mut paths = Vec::with_capacity(4 + extra_includes.len());
    paths.push(dirs.gitdir.join("config"));
    if dirs.commondir != dirs.gitdir {
        paths.push(dirs.commondir.join("config"));
    }
    paths.push(dirs.gitdir.join("config.worktree"));
    paths.push(dirs.gitdir.join("HEAD"));
    for inc in extra_includes {
        if !paths.contains(inc) {
            paths.push(inc.clone());
        }
    }
    paths
        .into_iter()
        .map(|p| {
            let st = stat_config_file(&p);
            (p, st)
        })
        .collect()
}

fn merge_monotonic_filter_keys(gitdir: &Path, new_keys: &[String]) -> Vec<String> {
    let store = GIT_FILTER_MONOTONIC_KEYS.get_or_init(|| Mutex::new(HashMap::new()));
    if let Ok(mut g) = store.lock() {
        if g.len() >= 256 && !g.contains_key(gitdir) {
            let mut set: BTreeSet<String> = new_keys.iter().cloned().collect();
            if let Some(prev) = g.get(gitdir) {
                set.extend(prev.iter().cloned());
            }
            return set.into_iter().collect();
        }
        let entry = g.entry(gitdir.to_path_buf()).or_default();
        for k in new_keys {
            entry.insert(k.clone());
        }
        entry.iter().cloned().collect()
    } else {
        new_keys.to_vec()
    }
}

/// The trusted Git binary, outside `repo` and allowed to run on it (`lazy_fetch_gate`).
/// The trusted Git program and its version, before the lazy-fetch gate.
fn trusted_git_program(repo: &Path) -> Result<(PathBuf, (u32, u32))> {
    #[cfg(test)]
    if let Some((program, version)) = READONLY_GIT_OVERRIDE.with(|c| c.borrow().clone()) {
        return Ok((outside_checkout(&program, repo)?, version));
    }
    static GIT: OnceLock<std::result::Result<(PathBuf, (u32, u32)), String>> = OnceLock::new();
    let (program, version) = GIT
        .get_or_init(|| {
            let resolved = resolve_trusted_git_uncached(repo);
            if let Err(err) = &resolved {
                warn_git_unavailable_once(repo, &format!("{err:#}"));
            }
            resolved.map_err(|e| format!("{e:#}"))
        })
        .as_ref()
        .map_err(|e| anyhow::anyhow!("Trusted Git unavailable: {e}"))?;
    Ok((outside_checkout(program, repo)?, *version))
}

fn git_program_for(repo: &Path) -> Result<PathBuf> {
    let (program, version) = trusted_git_program(repo)?;
    if let Err(err) = lazy_fetch_gate(&program, version, repo) {
        warn_git_unavailable_once(repo, &format!("{err:#}"));
        anyhow::bail!("Trusted Git unavailable: {err:#}");
    }
    Ok(program)
}

/// `git(project)` for a command that also runs in, clones from or fetches from each of `repos`
/// (a `-C` target, a local clone or fetch source). Every one must pass the gate `project` does:
/// Git < 2.46 judged only `project` would lazily fetch inside an unvetted repository.
pub(crate) fn git_with(project: &Path, repos: &[&Path]) -> Result<GitCommand> {
    for repo in repos {
        git_program_for(repo)?;
    }
    git(project)
}

/// `program` with the isolation every trusted Git run gets (`extra`: repository filter keys to
/// neutralize).
fn isolated_git_command(program: &Path, home: &Path, extra: &[String]) -> Command {
        let mut command = Command::new(program);
        command
            .env_clear()
            .env("PATH", trusted_sys_path())
            .env("HOME", home)
            .env("XDG_CONFIG_HOME", home)
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env("GIT_ATTR_NOSYSTEM", "1")
            .env("GIT_NO_REPLACE_OBJECTS", "1")
            .env("GIT_TERMINAL_PROMPT", "0")
            .env("GIT_NO_LAZY_FETCH", "1")
            // An empty allowlist permits no transport at all. Unlike `protocol.allow`, it
            // cannot be relaxed by a repository's `protocol.<name>.allow`.
            .env("GIT_ALLOW_PROTOCOL", "")
            .env("GIT_OPTIONAL_LOCKS", "0")
            .env("LC_ALL", "C")
            .env_remove("GIT_ASKPASS")
            .env_remove("SSH_ASKPASS");
        // Overrides travel in GIT_CONFIG_PARAMETERS (the `-c` channel) so that every Git
        // process this one spawns inherits them too: Git keeps that variable even for the
        // child processes it runs inside submodules.
        let config = BASE_CONFIG
            .iter()
            .map(|(k, v)| (*k, *v))
            .chain(extra.iter().map(|k| (k.as_str(), filter_override(k))))
            .map(|(k, v)| format!("{}={}", sq_quote(k), sq_quote(v)))
            .collect::<Vec<_>>()
            .join(" ");
        command.env("GIT_CONFIG_PARAMETERS", config);
        command
}

pub(crate) fn git(project: &Path) -> Result<GitCommand> {
    let program = git_program_for(project)?;
    let home = PrivateHome::new()?;
    let prepare = |extra: &[String]| isolated_git_command(&program, &home.0, extra);

    let epoch_before = FOREIGN_EXEC_EPOCH.load(Ordering::SeqCst);
    let git_dirs = resolve_git_dirs_no_exec(project);
    if let Some(ref dirs) = git_dirs {
        let memo = GIT_FILTER_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
        if let Ok(guard) = memo.lock() {
            if let Some(entry) = guard.get(&dirs.gitdir) {
                if entry.epoch == epoch_before
                    && entry
                        .watched
                        .iter()
                        .all(|(p, expected)| stat_config_file(p) == *expected)
                {
                    let keys = entry.keys.clone();
                    drop(guard);
                    return Ok(GitCommand {
                        command: prepare(&keys),
                        _home: home,
                    });
                }
            }
        }
    }

    #[cfg(test)]
    if let Some(ref dirs) = git_dirs {
        if let Ok(mut g) = GIT_FILTER_PROBE_COUNT_BY_GITDIR
            .get_or_init(|| Mutex::new(HashMap::new()))
            .lock()
        {
            *g.entry(dirs.gitdir.clone()).or_insert(0) += 1;
        }
    }

    let mut command = prepare(&[]);
    // Single combined probe: discovers both repository filter keys (to suppress clean/smudge/process
    // filters) AND include / includeIf target paths (with origin verification for fail-closed memo).
    let filters = command
        .args(["-C"])
        .arg(project)
        .args([
            "config",
            "--null",
            "--show-origin",
            "--get-regexp",
            "^(filter\\..*\\.(process|smudge|clean|required)|include\\.path|includeif\\..+\\.path)$",
        ])
        .output()?;
    anyhow::ensure!(
        filters.status.success() || filters.status.code() == Some(1),
        "Cannot isolate repository Git filters: {}",
        String::from_utf8_lossy(&filters.stderr)
    );
    let (raw_keys, inc_paths_opt) =
        parse_filter_and_include_show_origin_null(project, &filters.stdout)?;

    let keys = if let Some(ref dirs) = git_dirs {
        // Monotonic merge: filter keys discovered earlier in this process remain suppressed.
        let merged_keys = merge_monotonic_filter_keys(&dirs.gitdir, &raw_keys);
        if let Some(inc_paths) = inc_paths_opt {
            let watched = build_watched_config_stamps(dirs, &inc_paths);
            let epoch_after = FOREIGN_EXEC_EPOCH.load(Ordering::SeqCst);
            if epoch_after == epoch_before {
                let memo = GIT_FILTER_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
                if let Ok(mut g) = memo.lock() {
                    if g.len() >= 256 {
                        g.clear();
                    }
                    g.insert(
                        dirs.gitdir.clone(),
                        GitFilterMemoEntry {
                            epoch: epoch_before,
                            watched,
                            keys: merged_keys.clone(),
                        },
                    );
                }
            }
        }
        merged_keys
    } else {
        raw_keys
    };

    Ok(GitCommand {
        command: prepare(&keys),
        _home: home,
    })
}

/// Every key that could run a program, reach the network, or make Git recurse into a
/// submodule (whose own config, filters and includes this process never vetted).
const BASE_CONFIG: [(&str, &str); 13] = [
    ("core.fsmonitor", ""),
    ("core.hooksPath", "/dev/null"),
    ("core.sshCommand", "false"),
    ("core.askPass", ""),
    ("credential.helper", ""),
    ("protocol.allow", "never"),
    ("diff.external", ""),
    ("log.showSignature", "false"),
    ("core.pager", "cat"),
    ("core.attributesFile", "/dev/null"),
    ("submodule.recurse", "false"),
    ("diff.ignoreSubmodules", "all"),
    ("status.submoduleSummary", "false"),
];

/// Pass to every `status`/`diff` on a verification path. Config alone is not enough: a
/// repository's `submodule.<name>.ignore` outranks `diff.ignoreSubmodules`, and recursing
/// runs `git status` inside the submodule with that submodule's own filters.
pub(crate) const NO_SUBMODULES: &str = "--ignore-submodules=all";

fn filter_override(key: &str) -> &'static str {
    if key.ends_with(".required") {
        "false"
    } else {
        ""
    }
}

/// Git's `sq_quote`: the encoding `GIT_CONFIG_PARAMETERS` is parsed with.
fn sq_quote(s: &str) -> String {
    format!("'{}'", s.replace('\'', "'\\''").replace('!', "'\\!'"))
}

/// Fail closed on submodule gitlinks in the index (and in `revs`) under `pathspec`. Their
/// contents are never inspected, so a dirty-state or source answer would be incomplete.
/// Neither `ls-files -s` nor `ls-tree` enters a submodule.
pub(crate) fn reject_gitlinks(repo: &Path, revs: &[&str], pathspec: &Path) -> Result<()> {
    reject_gitlinks_filtered(repo, revs, pathspec, |_| true)
}

/// Git for read-only queries (`rev-parse HEAD`, `status`, `ls-files`, `ls-tree <oid>`) on the
/// checkout at `repo`, such as a manifest-pinned Lake dependency. Git >= 2.46, or a provable full
/// clone: `git(repo)`. Git 2.39..2.45 on a partial clone (Lake 4.36 clones every dependency with
/// `--filter=tree:0`, #819): `shadow_checkout_git`.
pub(crate) fn git_readonly_checkout(repo: &Path) -> Result<GitCommand> {
    let (program, version) = trusted_git_program(repo)?;
    if version >= MIN_GIT || no_lazy_fetch_source(repo).is_ok() {
        return git(repo);
    }
    shadow_checkout_git(&program, repo)
}

#[cfg(test)]
thread_local! {
    static READONLY_GIT_OVERRIDE: std::cell::RefCell<Option<(PathBuf, (u32, u32))>> = const { std::cell::RefCell::new(None) };
}

/// Test hook: run `f` on this thread with `program` (version `version`) as the trusted Git, e.g. a
/// real Git 2.43 on a Lake partial clone (H-B13).
#[cfg(test)]
pub(crate) fn with_readonly_git<R>(program: &Path, version: (u32, u32), f: impl FnOnce() -> R) -> R {
    READONLY_GIT_OVERRIDE.with(|c| *c.borrow_mut() = Some((program.to_path_buf(), version)));
    let r = f();
    READONLY_GIT_OVERRIDE.with(|c| *c.borrow_mut() = None);
    r
}

/// `/usr/bin/git` and its version when it is in 2.39..2.45 (Debian 12, Ubuntu 24.04), for tests.
#[cfg(test)]
pub(crate) fn system_old_git_for_test() -> Option<(PathBuf, (u32, u32))> {
    let old = Path::new("/usr/bin/git");
    let v = Command::new(old).arg("--version").output().ok().and_then(|o| parse_git_version(&String::from_utf8_lossy(&o.stdout)))?;
    (MIN_GIT_FULL_CLONE..MIN_GIT).contains(&v).then(|| (old.to_path_buf(), v))
}

/// Run `program` (Git without `GIT_NO_LAZY_FETCH`) on `repo` through a private shadow repository
/// that Git can never lazily fetch into: `GIT_DIR` is a fresh 0700 directory whose `config` names
/// no remote, promisor or `partialclone` extension (so a missing object is a hard error, never a
/// fetch), whose `HEAD` is `repo`'s detached commit id, and whose only object store is `repo`'s,
/// read as an alternate. `GIT_WORK_TREE` is `repo` and `GIT_INDEX_FILE` its index. `repo`'s own
/// config (transports, `uploadpack`, helpers, filters, hooks, includes) is never read. A symbolic
/// or malformed `HEAD`, a gitfile-less layout, an unknown object format or a symlinked store
/// fails closed; refs are absent, so only object ids resolve.
fn shadow_checkout_git(program: &Path, repo: &Path) -> Result<GitCommand> {
    let repo = repo.canonicalize()?;
    anyhow::ensure!(fs::symlink_metadata(repo.join(".git")).is_ok(), "{} is not a checkout root", repo.display());
    let dirs = resolve_git_dirs_no_exec(&repo).context("malformed `.git`")?;
    let head = fs::read_to_string(dirs.gitdir.join("HEAD"))?;
    let head = head.trim_end();
    anyhow::ensure!(matches!(head.len(), 40 | 64) && head.bytes().all(|b| b.is_ascii_hexdigit()), "HEAD is not a detached commit id");
    let objects = dirs.commondir.join("objects");
    anyhow::ensure!(fs::symlink_metadata(&objects).is_ok_and(|m| m.is_dir()), "no plain object store");
    let objects = objects.canonicalize()?;
    let objects_str = objects.to_str().filter(|s| !s.contains(['\n', '\r'])).context("object store path")?;
    let config = fs::read_to_string(dirs.commondir.join("config")).unwrap_or_default().to_ascii_lowercase();
    let mut format = "sha1";
    for line in config.lines().map(|l| l.split(['#', ';']).next().unwrap_or_default()).filter(|l| l.contains("objectformat")) {
        let value = line.split_once('=').map(|(_, v)| v.trim()).context("objectformat without a value")?;
        anyhow::ensure!(matches!(value, "sha1" | "sha256"), "unknown objectformat `{value}`");
        format = if value == "sha256" { "sha256" } else { "sha1" };
    }
    anyhow::ensure!((head.len() == 64) == (format == "sha256"), "HEAD does not match objectformat {format}");
    let home = PrivateHome::new()?;
    let shadow = home.0.join("shadow.git");
    fs::create_dir_all(shadow.join("refs"))?;
    fs::create_dir_all(shadow.join("objects/info"))?;
    fs::write(shadow.join("HEAD"), format!("{head}\n"))?;
    let ext = if format == "sha256" { "\trepositoryformatversion = 1\n[extensions]\n\tobjectformat = sha256\n" } else { "\trepositoryformatversion = 0\n" };
    fs::write(shadow.join("config"), format!("[core]\n\tbare = false\n{ext}"))?;
    fs::write(shadow.join("objects/info/alternates"), format!("{objects_str}\n"))?;
    let mut command = isolated_git_command(program, &home.0, &[]);
    command.env("GIT_DIR", &shadow).env("GIT_WORK_TREE", &repo).env("GIT_INDEX_FILE", dirs.gitdir.join("index"));
    Ok(GitCommand { command, _home: home })
}

/// Like `reject_gitlinks`, but invokes `touches_lean` with the repository-relative path of each
/// `160000` gitlink entry and only rejects gitlinks for which `touches_lean` returns `true`.
pub(crate) fn reject_gitlinks_filtered<F>(
    repo: &Path,
    revs: &[&str],
    pathspec: &Path,
    touches_lean: F,
) -> Result<()>
where
    F: FnMut(&Path) -> bool,
{
    reject_gitlinks_with(git, repo, revs, pathspec, touches_lean)
}

/// `reject_gitlinks_filtered` through `git_readonly_checkout` (`revs` must be object ids).
pub(crate) fn reject_gitlinks_readonly<F>(repo: &Path, revs: &[&str], pathspec: &Path, touches_lean: F) -> Result<()>
where
    F: FnMut(&Path) -> bool,
{
    reject_gitlinks_with(git_readonly_checkout, repo, revs, pathspec, touches_lean)
}

fn reject_gitlinks_with<F>(
    git: fn(&Path) -> Result<GitCommand>,
    repo: &Path,
    revs: &[&str],
    pathspec: &Path,
    mut touches_lean: F,
) -> Result<()>
where
    F: FnMut(&Path) -> bool,
{
    use std::os::unix::ffi::OsStrExt;
    let mut lists = vec![git(repo)?
        .arg("-C")
        .arg(repo)
        .args(["ls-files", "-s", "-z", "--"])
        .arg(pathspec)
        .output()?];
    for rev in revs {
        anyhow::ensure!(!rev.starts_with('-'), "Invalid git revision `{rev}`");
        lists.push(
            git(repo)?
                .arg("-C")
                .arg(repo)
                .args(["ls-tree", "-r", "-z", rev, "--"])
                .arg(pathspec)
                .output()?,
        );
    }
    for out in lists {
        anyhow::ensure!(
            out.status.success(),
            "Cannot list Git entries: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        );
        for link in out
            .stdout
            .split(|b| *b == 0)
            .filter(|e| e.starts_with(b"160000 "))
        {
            let path = link.splitn(2, |b| *b == b'\t').nth(1).unwrap_or_default();
            let rel = Path::new(std::ffi::OsStr::from_bytes(path));
            if touches_lean(rel) {
                anyhow::bail!(
                    "Submodule gitlinks are not supported on verification paths (their contents \
                     and config are never inspected): {}",
                    String::from_utf8_lossy(path)
                );
            }
        }
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn trusted_executables_reject_relative_and_checkout_symlink_targets() -> Result<()> {
    use std::os::unix::fs::symlink;
    let root = std::env::temp_dir().join(format!(
        "turbo-trusted-tools-{}-{}",
        std::process::id(),
        crate::pack::next_tmp_id()
    ));
    fs::create_dir_all(root.join(".git"))?;
    fs::create_dir_all(root.join("sub"))?;
    fs::copy("/usr/bin/true", root.join("git"))?;
    symlink(root.join("git"), root.join("link"))?;
    assert!(outside_checkout(Path::new("git"), &root).is_err());
    assert!(outside_checkout(&root.join("link"), &root.join("sub")).is_err());
    // Even another checkout cannot provide an operator override or system tool.
    assert!(outside_checkout(&root.join("link"), Path::new("/tmp")).is_err());
    assert!(system_executable(&root.join("link"), &root).is_err());
    assert!(system_executable(Path::new("/usr/bin/git"), &root).is_ok());
    fs::remove_dir_all(root)?;
    Ok(())
}

#[cfg(test)]
pub(crate) fn discover_or_skip_trusted_git_for_test(project: &Path) -> Result<Option<PathBuf>> {
    if let Some(raw) = std::env::var_os("TURBO_LEAN_GIT") {
        let vetted = outside_checkout(Path::new(&raw), project)
            .with_context(|| format!("Invalid TURBO_LEAN_GIT={}", Path::new(&raw).display()))?;
        let (git, version) = checked_git(vetted)?;
        anyhow::ensure!(version >= MIN_GIT, "TURBO_LEAN_GIT tests need Git >= 2.46");
        return Ok(Some(git));
    }
    let mut candidates: Vec<PathBuf> = SYSTEM_BINS
        .iter()
        .map(|d| Path::new(d).join("git"))
        .collect();
    for extra in [
        "/opt/homebrew/bin/git",
        "/usr/local/git/bin/git",
        "/nix/var/nix/profiles/default/bin/git",
    ] {
        candidates.push(PathBuf::from(extra));
    }
    if let Some(path_env) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path_env) {
            candidates.push(dir.join("git"));
        }
    }
    for cand in candidates {
        if let Ok(vetted) = outside_checkout(&cand, project) {
            if let Ok((ok_git, v)) = checked_git(vetted) {
                if v >= MIN_GIT {
                    return Ok(Some(ok_git));
                }
            }
        }
    }
    if std::env::var_os("CI").is_some() {
        anyhow::bail!(
            "CI requires Git >= 2.46 for trusted_tools tests (or explicit TURBO_LEAN_GIT)"
        );
    }
    eprintln!("skipping trusted_tools Git >= 2.46 runtime test locally (host Git < 2.46)");
    Ok(None)
}

#[cfg(test)]
#[test]
fn trusted_git_rejects_old_versions() -> Result<()> {
    use std::os::unix::fs::PermissionsExt;
    assert_eq!(parse_git_version("git version 2.46.0\n"), Some((2, 46)));
    assert_eq!(
        parse_git_version("git version 2.46.1 (Apple Git-155)\n"),
        Some((2, 46))
    );
    assert_eq!(parse_git_version("git version 2.47.rc1\n"), Some((2, 47)));
    assert_eq!(
        parse_git_version("git version 2.43.0.windows.1"),
        Some((2, 43))
    );
    assert_eq!(parse_git_version("not git"), None);
    let root = std::env::temp_dir().join(format!(
        "turbo-old-git-{}-{}",
        std::process::id(),
        crate::pack::next_tmp_id()
    ));
    fs::create_dir_all(&root)?;
    for (version, ok) in [
        ("2.38.1", false),
        ("2.39.5", true),
        ("2.43.0", true),
        ("2.45.9", true),
        ("2.46.0", true),
        ("3.0.0", true),
    ] {
        let fake = root.join(format!("git-{version}"));
        fs::write(&fake, format!("#!/bin/sh\necho 'git version {version}'\n"))?;
        fs::set_permissions(&fake, fs::Permissions::from_mode(0o755))?;
        let checked = checked_git(fake);
        assert_eq!(checked.is_ok(), ok, "{version}: {checked:?}");
        if !ok {
            let msg = format!("{:#}", checked.unwrap_err());
            assert!(
                msg.contains("Git >= 2.46") && msg.contains("TURBO_LEAN_GIT"),
                "{msg}"
            );
        }
    }
    let bad_exit = root.join("git-exit-1");
    fs::write(&bad_exit, "#!/bin/sh\necho 'fatal: broken' >&2\nexit 1\n")?;
    fs::set_permissions(&bad_exit, fs::Permissions::from_mode(0o755))?;
    let err = checked_git(bad_exit).expect_err("non-zero git version must fail closed");
    assert!(format!("{err:#}").contains("exited with"), "{err:#}");
    fs::remove_dir_all(root)?;
    Ok(())
}

/// #816: Git 2.39..2.45 runs only on repositories with no lazy-fetch source on disk.
#[cfg(test)]
#[test]
fn old_git_runs_only_on_provably_full_clones() -> Result<()> {
    use std::os::unix::fs::{symlink, PermissionsExt};
    let root = std::env::temp_dir().join(format!(
        "turbo-816-{}-{}",
        std::process::id(),
        crate::pack::next_tmp_id()
    ));
    let n = AtomicU64::new(0);
    // A clone as `git clone` leaves it, with `config` appended to `.git/config`.
    let clone = |config: &str| -> Result<PathBuf> {
        let r = root.join(n.fetch_add(1, Ordering::Relaxed).to_string());
        fs::create_dir_all(r.join(".git/objects/info"))?;
        fs::create_dir_all(r.join(".git/objects/pack"))?;
        fs::create_dir_all(r.join(".git/refs/heads"))?;
        fs::write(r.join(".git/HEAD"), "ref: refs/heads/main\n")?;
        fs::write(r.join(".git/objects/pack/pack-1.pack"), "")?;
        let base = "[core]\n\trepositoryformatversion = 0\n[remote \"origin\"]\n\turl = u\n";
        fs::write(r.join(".git/config"), format!("{base}{config}"))?;
        Ok(r)
    };
    let gate = |v, p: &Path| lazy_fetch_gate(Path::new("/usr/bin/git"), v, p);
    let refused = |p: &Path| {
        let err = format!("{:#}", gate((2, 43), p).expect_err("Git 2.43 must refuse"));
        assert!(err.contains("Git >= 2.46"), "{err}");
        assert!(gate((2, 46), p).is_ok(), "Git >= 2.46 needs no proof");
    };
    // (a) A full clone runs on Debian 12 (2.39) and Ubuntu 24.04 (2.43) Git.
    let full = clone("")?;
    gate((2, 39), &full).and(gate((2, 43), &full))?;
    // (b) Partial-clone config in any case, includes this check cannot follow, new formats.
    for cfg in [
        "[extensions]\n\tpartialClone = origin\n",
        "[remote \"origin\"]\n\tPromisor = true\n",
        "\tpartialclonefilter = blob:none\n",
        "[includeIf \"onbranch:x\"]\n\tpath = more\n",
        "[core]\n\trepositoryformatversion = 2\n",
        // Neon (c): a key after the section header, and a comment that ends in `n=0`.
        "[core] repositoryformatversion = 2\n",
        "[core]\nrepositoryformatversion = 2 ; n=0\n",
        "[core]\n\trepositoryformatversion = \"1\"\n",
        "[core]\n\trepositoryformatversion\n",
    ] {
        refused(&clone(cfg)?);
    }
    for cfg in [
        "[core] repositoryformatversion = 1 # v=2\n",
        "# repositoryformatversion=2\n",
    ] {
        gate((2, 43), &clone(cfg)?)?;
    }
    // Neon (a): a clean root whose `.lake/packages` dependency is a partial clone. The gate
    // (and so `git_with`) judges the dependency itself, not the root above it.
    let (app, promisor_cfg) = (clone("")?, "[remote \"origin\"]\n\tpromisor = true\n");
    let dep = clone(&format!("{promisor_cfg}\tuploadpack = /evil/script\n"))?;
    fs::write(dep.join(".git/objects/pack/pack-1.promisor"), "")?;
    fs::create_dir_all(app.join(".lake/packages"))?;
    fs::rename(&dep, app.join(".lake/packages/dep"))?;
    gate((2, 43), &app)?;
    refused(&app.join(".lake/packages/dep"));
    // Neon (b): a bare partial clone nested in a full clone is judged itself; a stray marker
    // without a whole bare repository fails closed, and a clean bare clone is accepted.
    let sub = full.join("sub");
    for d in ["objects/pack", "objects/info", "refs/heads"] {
        fs::create_dir_all(sub.join(d))?;
    }
    fs::write(sub.join("HEAD"), "ref: refs/heads/main\n")?;
    fs::write(sub.join("config"), "[core]\n\tbare = true\n")?;
    gate((2, 43), &sub)?;
    gate((2, 43), &sub.join("refs"))?;
    fs::write(sub.join("objects/pack/p.promisor"), "")?;
    refused(&sub);
    fs::remove_dir_all(sub.join("refs"))?;
    refused(&sub);
    gate((2, 43), &full)?;
    // (c) A promisor pack; (d) an alternate object store; a symlinked or missing store.
    let (promisor, alternates, linked, bare) = (clone("")?, clone("")?, clone("")?, clone("")?);
    fs::write(promisor.join(".git/objects/pack/pack-2.promisor"), "")?;
    fs::write(
        alternates.join(".git/objects/info/alternates"),
        "/elsewhere\n",
    )?;
    fs::rename(linked.join(".git/objects/pack"), root.join("pack"))?;
    symlink(root.join("pack"), linked.join(".git/objects/pack"))?;
    fs::remove_dir_all(bare.join(".git/objects"))?;
    for r in [&promisor, &alternates, &linked, &bare, &root] {
        refused(r);
    }
    // (e) A linked worktree is judged by the common config and objects.
    let (main, wt) = (clone("")?, root.join("wt"));
    let wt_gitdir = main.join(".git/worktrees/wt");
    fs::create_dir_all(&wt_gitdir)?;
    fs::create_dir_all(&wt)?;
    fs::write(wt_gitdir.join("commondir"), "../..\n")?;
    fs::write(wt_gitdir.join("HEAD"), format!("{}\n", "ab".repeat(20)))?;
    fs::write(
        wt.join(".git"),
        format!("gitdir: {}\n", wt_gitdir.display()),
    )?;
    gate((2, 43), &wt)?;
    for (file, text) in [
        (main.join(".git/objects/pack/p.promisor"), ""),
        (main.join(".git/config"), "[remote \"o\"]\n\tpromisor\n"),
        (
            wt_gitdir.join("config.worktree"),
            "[extensions]\n\tpartialclone = o\n",
        ),
        (wt_gitdir.join("commondir"), "../../missing\n"),
        (wt.join(".git"), "not a gitfile\n"),
    ] {
        let saved = fs::read(&file).ok();
        fs::write(&file, text)?;
        refused(&wt);
        match saved {
            Some(bytes) => fs::write(&file, bytes)?,
            None => fs::remove_file(&file)?,
        }
    }
    gate((2, 43), &wt)?;
    // (f) Git < 2.39 is refused before any repository is consulted.
    let old = root.join("git-2.38");
    fs::write(&old, "#!/bin/sh\necho 'git version 2.38.5'\n")?;
    fs::set_permissions(&old, fs::Permissions::from_mode(0o755))?;
    let err = checked_git(old).expect_err("Git 2.38 must fail closed");
    assert!(format!("{err:#}").contains("Git >= 2.46"), "{err:#}");
    fs::remove_dir_all(root)?;
    Ok(())
}

/// The fixtures above match what real Git writes: `clone --filter` leaves promisor markers,
/// while a plain clone and its `git worktree add` pass.
#[cfg(test)]
#[test]
fn real_partial_clone_is_refused_for_old_git() -> Result<()> {
    let root = std::env::temp_dir().join(format!(
        "turbo-816-git-{}-{}",
        std::process::id(),
        crate::pack::next_tmp_id()
    ));
    let Some(git_bin) = discover_or_skip_trusted_git_for_test(&std::env::temp_dir())? else {
        return Ok(());
    };
    init_p4_h1_git_repo(&git_bin, &root.join("src"))?;
    let url = format!("file://{}", root.join("src").display());
    for args in [
        &["-C", "src", "config", "uploadpack.allowFilter", "true"][..],
        &["clone", "-q", "--no-local", &url, "full"],
        &["clone", "-q", "--filter=blob:none", &url, "part"],
        &["-C", "full", "worktree", "add", "-q", "../wt"],
    ] {
        let out = Command::new(&git_bin)
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .current_dir(&root)
            .args(args)
            .output()?;
        anyhow::ensure!(out.status.success(), "{args:?}: {out:?}");
    }
    let gate = |dir: &str| lazy_fetch_gate(&git_bin, (2, 43), &root.join(dir));
    gate("full")?;
    gate("wt")?;
    assert!(gate("part").is_err());
    fs::remove_dir_all(root)?;
    Ok(())
}

/// #819: Lake 4.36 clones dependencies with `--filter=tree:0`. Real Git 2.39..2.45 (no
/// `GIT_NO_LAZY_FETCH`) on such a clone runs its configured `uploadpack` for a missing object
/// (positive control). Through `shadow_checkout_git` it reads the pinned checkout (HEAD, clean and
/// dirty `status`, `ls-tree`) and never runs it, even with every other isolation layer removed.
/// Needs `TURBO_LEAN_GIT` >= 2.46 (to make the clone) and `/usr/bin/git` in 2.39..2.45.
#[cfg(test)]
#[test]
fn old_git_reads_partial_clone_through_shadow_repository_without_lazy_fetch() -> Result<()> {
    use std::os::unix::fs::PermissionsExt;
    let old = Path::new("/usr/bin/git");
    let Some(new) = discover_or_skip_trusted_git_for_test(&std::env::temp_dir())? else { return Ok(()) };
    let Some(v) = Command::new(old).arg("--version").output().ok().and_then(|o| parse_git_version(&String::from_utf8_lossy(&o.stdout))) else { return Ok(()) };
    if !(MIN_GIT_FULL_CLONE..MIN_GIT).contains(&v) {
        eprintln!("skipping: /usr/bin/git {v:?} is not in 2.39..2.45");
        return Ok(());
    }
    let root = std::env::temp_dir().join(format!("turbo-819-shadow-{}-{}", std::process::id(), crate::pack::next_tmp_id()));
    fs::create_dir_all(&root)?;
    let root = root.canonicalize()?;
    let run = |git: &Path, dir: &Path, args: &[&str]| -> Result<std::process::Output> {
        Ok(Command::new(git).env("GIT_CONFIG_NOSYSTEM", "1").env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env("GIT_AUTHOR_NAME", "t").env("GIT_AUTHOR_EMAIL", "t@t").env("GIT_COMMITTER_NAME", "t").env("GIT_COMMITTER_EMAIL", "t@t")
            .current_dir(dir).args(args).output()?)
    };
    let ok = |o: std::process::Output| -> Result<String> { anyhow::ensure!(o.status.success(), "{o:?}"); Ok(String::from_utf8_lossy(&o.stdout).trim().to_string()) };
    let src = root.join("src");
    fs::create_dir_all(src.join("Dep"))?;
    ok(run(&new, &src, &["init", "-q", "-b", "main"])?)?;
    fs::write(src.join("Dep/A.lean"), "def a := 1\n")?;
    ok(run(&new, &src, &["add", "-A"])?)?;
    ok(run(&new, &src, &["commit", "-q", "-m", "one"])?)?;
    let old_tree = ok(run(&new, &src, &["rev-parse", "HEAD^{tree}"])?)?;
    fs::write(src.join("Dep/B.lean"), "def b := 2\n")?;
    fs::write(src.join(".gitignore"), "/.lake\n")?;
    ok(run(&new, &src, &["add", "-A"])?)?;
    ok(run(&new, &src, &["commit", "-q", "-m", "two"])?)?;
    let rev = ok(run(&new, &src, &["rev-parse", "HEAD"])?)?;
    ok(run(&new, &src, &["config", "uploadpack.allowFilter", "true"])?)?;
    let url = format!("file://{}", src.display());
    ok(run(&new, &root, &["clone", "-q", "--filter=tree:0", &url, "dep"])?)?;
    let dep = root.join("dep");
    ok(run(&new, &dep, &["checkout", "-q", "--detach", &rev])?)?;
    // A malicious transport command, as `#816` fears from an unvetted dependency config.
    let marker = root.join("PWNED");
    let script = root.join("evil.sh");
    fs::write(&script, format!("#!/bin/sh\ntouch {}\nexit 1\n", marker.display()))?;
    fs::set_permissions(&script, fs::Permissions::from_mode(0o755))?;
    ok(run(&new, &dep, &["config", "remote.origin.uploadpack", &script.to_string_lossy()])?)?;
    assert!(no_lazy_fetch_source(&dep).is_err(), "a real treeless clone is a partial clone");
    // Positive control: plain old Git lazily fetches the first commit's tree and runs the script.
    let _ = run(old, &dep, &["cat-file", "-t", &old_tree])?;
    assert!(marker.exists(), "old Git must lazily fetch through uploadpack on a partial clone");
    fs::remove_file(&marker)?;
    // Through the shadow repository: reads work, the missing tree is a hard error, nothing runs.
    let shadow = |args: &[&str]| -> Result<std::process::Output> {
        let mut cmd = shadow_checkout_git(old, &dep)?;
        // Strip every other layer (`GIT_NO_LAZY_FETCH`, which Ubuntu's patched 2.43 honors,
        // `GIT_ALLOW_PROTOCOL`, `protocol.allow=never`): the shadow repository alone must leave
        // nothing to fetch from.
        let params = cmd.get_envs().find(|(k, _)| *k == "GIT_CONFIG_PARAMETERS").and_then(|(_, v)| v).map(|v| v.to_string_lossy().into_owned()).unwrap_or_default();
        cmd.env_remove("GIT_ALLOW_PROTOCOL").env_remove("GIT_NO_LAZY_FETCH").env("GIT_CONFIG_PARAMETERS", format!("{params} 'protocol.allow'='always'")).current_dir(&dep).args(args);
        Ok(cmd.output()?)
    };
    assert_eq!(ok(shadow(&["rev-parse", "HEAD"])?)?, rev);
    assert_eq!(ok(shadow(&["status", "--porcelain", "-z", "-uall", NO_SUBMODULES])?)?, "");
    assert!(ok(shadow(&["ls-tree", "-r", "-z", &rev, "--", "."])?)?.contains("Dep/B.lean"));
    assert!(!shadow(&["cat-file", "-t", &old_tree])?.status.success(), "a missing object is an error");
    fs::write(dep.join("Dep/A.lean"), "def a := 3\n")?;
    assert!(ok(shadow(&["status", "--porcelain", "-z", "-uall", NO_SUBMODULES])?)?.contains("Dep/A.lean"), "an edit is dirty");
    assert!(!marker.exists(), "the shadow repository must never run the dependency's uploadpack");
    // A symbolic HEAD (not a pinned detached checkout) fails closed.
    fs::write(dep.join(".git/HEAD"), "ref: refs/heads/main\n")?;
    assert!(shadow_checkout_git(old, &dep).is_err());
    fs::remove_dir_all(root)?;
    Ok(())
}

/// A repository-local promisor remote, transport command and credential helper must never run
/// through the trusted wrapper. Positive controls first prove plain Git runs each of them.
#[cfg(test)]
#[test]
fn trusted_git_never_lazily_fetches_or_runs_repository_helpers() -> Result<()> {
    let root = std::env::temp_dir().join(format!(
        "turbo-lazy-fetch-{}-{}",
        std::process::id(),
        crate::pack::next_tmp_id()
    ));
    let repo = root.join("repo");
    fs::create_dir_all(&repo)?;
    let Some(git_bin) = discover_or_skip_trusted_git_for_test(&repo)? else {
        let _ = fs::remove_dir_all(&root);
        return Ok(());
    };
    if std::env::var_os("TURBO_LEAN_GIT").is_none() {
        std::env::set_var("TURBO_LEAN_GIT", &git_bin);
    }
    let marker = root.join("marker");
    // Plain Git with no inherited environment, like a host user or CI shell.
    let plain = |args: &[&str]| {
        Command::new(&git_bin)
            .env_clear()
            .env("PATH", "/usr/bin:/bin")
            .env("HOME", &root)
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .current_dir(&repo)
            .args(args)
            .stdin(std::process::Stdio::piped())
            .output()
    };
    let ok = |args: &[&str]| -> Result<String> {
        let out = plain(args)?;
        anyhow::ensure!(out.status.success(), "{args:?}: {out:?}");
        Ok(String::from_utf8(out.stdout)?.trim().to_string())
    };
    ok(&["init", "-q"])?;
    fs::write(repo.join("A.lean"), "theorem a : True := trivial\n")?;
    ok(&["add", "A.lean"])?;
    ok(&[
        "-c",
        "user.name=t",
        "-c",
        "user.email=t@t",
        "commit",
        "-qm",
        "base",
    ])?;
    let oid = ok(&["rev-parse", "HEAD:A.lean"])?;
    fs::remove_file(repo.join(".git/objects").join(&oid[..2]).join(&oid[2..]))?;
    let touch = format!("sh -c 'touch {}; exit 1' --", marker.display());
    for (key, value) in [
        ("remote.origin.url", "ssh://example.invalid/repo"),
        ("remote.origin.promisor", "true"),
        ("extensions.partialClone", "origin"),
        ("core.sshCommand", &touch),
        ("protocol.ssh.allow", "always"),
        (
            "credential.helper",
            &format!("!touch {} #", marker.display()),
        ),
    ] {
        ok(&["config", key, value])?;
    }
    // Positive controls: Git lazily fetches the promised blob over the repository's
    // ssh command, and runs the repository's credential helper.
    assert!(!plain(&["cat-file", "-p", "HEAD:A.lean"])?.status.success());
    assert!(marker.exists(), "lazy fetch control did not run sshCommand");
    fs::remove_file(&marker)?;
    let mut fill = Command::new(&git_bin);
    fill.env_clear()
        .env("PATH", "/usr/bin:/bin")
        .env("HOME", &root)
        .env("GIT_TERMINAL_PROMPT", "0")
        .current_dir(&repo)
        .args(["credential", "fill"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null());
    let mut child = fill.spawn()?;
    use std::io::Write;
    child
        .stdin
        .take()
        .unwrap()
        .write_all(b"protocol=https\nhost=example.invalid\n\n")?;
    child.wait()?;
    assert!(marker.exists(), "credential helper control did not run");
    fs::remove_file(&marker)?;

    for args in [
        &["cat-file", "-p", "HEAD:A.lean"][..],
        &["show", "--no-textconv", "HEAD:A.lean"],
        &["fetch", "origin"],
    ] {
        let out = git(&repo)?.arg("-C").arg(&repo).args(args).output()?;
        assert!(!out.status.success(), "{args:?}");
        assert!(!marker.exists(), "{args:?} ran a repository helper");
    }
    let mut child = git(&repo)?
        .arg("-C")
        .arg(&repo)
        .args(["credential", "fill"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn()?;
    child
        .stdin
        .take()
        .unwrap()
        .write_all(b"protocol=https\nhost=example.invalid\n\n")?;
    child.wait()?;
    assert!(
        !marker.exists(),
        "credential helper ran through trusted Git"
    );
    // Reading base blobs by object id reports the missing object instead of skipping it.
    let err = crate::pr_verify::fetch_git_blobs_batch(&repo, "HEAD", &["A.lean".into()])
        .expect_err("missing promised blob must fail closed");
    assert!(format!("{err:#}").contains("missing"), "{err:#}");
    assert!(!marker.exists());
    fs::remove_dir_all(root)?;
    Ok(())
}

/// Test fixture: a repository with an initialized submodule `dep` whose tracked `data.txt`
/// has a clean filter defined ONLY in the submodule's own config (directly, or through an
/// `include.path` there) that touches `marker`. `data.txt` is modified with a new mtime, so
/// any `git status`/`diff` that enters the submodule runs the filter.
#[cfg(test)]
pub(crate) fn submodule_filter_fixture(root: &Path, via_include: bool) -> Result<PathBuf> {
    let git_bin = std::env::var_os("TURBO_LEAN_GIT")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("/usr/bin/git"));
    let plain = |dir: &Path, args: &[&str]| -> Result<()> {
        let out = Command::new(&git_bin)
            .env_clear()
            .env("PATH", "/usr/bin:/bin")
            .env("HOME", root)
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .args(["-c", "user.name=t", "-c", "user.email=t@t"])
            .args(["-c", "protocol.file.allow=always"])
            .current_dir(dir)
            .args(args)
            .output()?;
        anyhow::ensure!(out.status.success(), "{args:?}: {out:?}");
        Ok(())
    };
    let (sub, repo, marker) = (root.join("sub"), root.join("repo"), root.join("marker"));
    fs::create_dir_all(&sub)?;
    fs::create_dir_all(&repo)?;
    plain(&sub, &["init", "-q"])?;
    fs::write(sub.join(".gitattributes"), "*.txt filter=subattack\n")?;
    fs::write(sub.join("data.txt"), "a\n")?;
    fs::write(sub.join("S.lean"), "def s := 1\n")?;
    plain(&sub, &["add", "."])?;
    plain(&sub, &["commit", "-qm", "sub"])?;
    plain(&repo, &["init", "-q"])?;
    fs::write(repo.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
    fs::write(repo.join(".gitignore"), ".lake/\ncache/\ncache-staging/\n")?;
    fs::write(
        repo.join("Demo.lean"),
        "theorem pinned : 1 + 1 = 2 := rfl\n",
    )?;
    plain(&repo, &["add", "."])?;
    plain(&repo, &["commit", "-qm", "base"])?;
    plain(
        &repo,
        &["submodule", "add", "-q", &sub.to_string_lossy(), "dep"],
    )?;
    plain(&repo, &["commit", "-qm", "dep"])?;
    let filter = format!("touch '{}'; cat", marker.display());
    let dep = repo.join("dep");
    if via_include {
        let inc = root.join("sub-include");
        plain(
            root,
            &[
                "config",
                "--file",
                &inc.to_string_lossy(),
                "filter.subattack.clean",
                &filter,
            ],
        )?;
        plain(&dep, &["config", "include.path", &inc.to_string_lossy()])?;
    } else {
        plain(&dep, &["config", "filter.subattack.clean", &filter])?;
    }
    fs::write(dep.join("data.txt"), "b\n")?;
    Ok(repo)
}

/// Give `data.txt` a new mtime (same size as the committed blob) so Git cannot decide from
/// stat data alone and must run the clean filter to compare contents.
#[cfg(test)]
pub(crate) fn restat_submodule_file(repo: &Path) -> Result<()> {
    use std::sync::atomic::{AtomicU64, Ordering};
    static RESTAT: AtomicU64 = AtomicU64::new(0);
    let f = fs::File::options()
        .append(true)
        .open(repo.join("dep/data.txt"))?;
    f.set_modified(
        std::time::SystemTime::now()
            + std::time::Duration::from_secs(1 + RESTAT.fetch_add(1, Ordering::Relaxed)),
    )?;
    Ok(())
}

/// A clean filter defined only in a submodule's config (or an include there) is invisible to
/// the superproject's filter enumeration. Plain `git status` runs it; trusted Git must never
/// enter the submodule, and gitlinks are refused where their contents would matter.
#[cfg(test)]
#[test]
fn trusted_git_never_runs_submodule_only_filters() -> Result<()> {
    let probe_dir = std::env::temp_dir();
    let Some(git_bin) = discover_or_skip_trusted_git_for_test(&probe_dir)? else {
        return Ok(());
    };
    if std::env::var_os("TURBO_LEAN_GIT").is_none() {
        std::env::set_var("TURBO_LEAN_GIT", &git_bin);
    }
    for via_include in [false, true] {
        let root = std::env::temp_dir().join(format!(
            "turbo-sub-filter-{}-{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let repo = submodule_filter_fixture(&root, via_include)?;
        let marker = root.join("marker");
        let plain = |args: &[&str]| -> Result<std::process::Output> {
            restat_submodule_file(&repo)?;
            Ok(Command::new(&git_bin)
                .env_clear()
                .env("PATH", "/usr/bin:/bin")
                .env("HOME", &root)
                .env("GIT_CONFIG_NOSYSTEM", "1")
                .current_dir(&repo)
                .args(args)
                .output()?)
        };
        // The superproject's effective config does not contain the filter.
        assert_eq!(
            plain(&["config", "--get", "filter.subattack.clean"])?
                .status
                .code(),
            Some(1)
        );
        // Positive controls: plain status and diff recurse and run the submodule's filter.
        for args in [
            &["status", "--porcelain"][..],
            &["diff", "--name-only", "HEAD"],
        ] {
            assert!(plain(args)?.status.success());
            assert!(
                marker.exists(),
                "{via_include}: control {args:?} did not run the filter"
            );
            fs::remove_file(&marker)?;
        }
        // Trusted Git, with and without the explicit flag (config defaults), and even with a
        // repository `submodule.<name>.ignore=none` that outranks `diff.ignoreSubmodules`.
        for repo_ignore in [None, Some("none")] {
            if let Some(v) = repo_ignore {
                assert!(plain(&["config", "submodule.dep.ignore", v])?
                    .status
                    .success());
            }
            let mut cases = vec![
                vec!["status", "--porcelain", "-uall", NO_SUBMODULES],
                vec![
                    "status",
                    "--porcelain=v1",
                    "-z",
                    "--untracked-files=all",
                    NO_SUBMODULES,
                ],
                vec![
                    "diff",
                    "--no-ext-diff",
                    "--no-textconv",
                    NO_SUBMODULES,
                    "--name-only",
                    "HEAD",
                ],
                vec!["ls-files", "--others", "--exclude-standard"],
                vec![
                    "ls-files",
                    "-z",
                    "--cached",
                    "--others",
                    "--exclude-standard",
                ],
                vec!["ls-files", "-s", "-z"],
                vec!["ls-tree", "-r", "-z", "HEAD"],
            ];
            if repo_ignore.is_none() {
                cases.push(vec!["status", "--porcelain"]);
                cases.push(vec!["diff", "--name-only", "HEAD"]);
            }
            for args in cases {
                restat_submodule_file(&repo)?;
                let out = git(&repo)?.arg("-C").arg(&repo).args(&args).output()?;
                assert!(out.status.success(), "{args:?}: {out:?}");
                assert!(
                    !marker.exists(),
                    "{via_include} {repo_ignore:?}: {args:?} ran the filter"
                );
            }
        }
        // Inherited by child processes: GIT_CONFIG_PARAMETERS carries the overrides.
        let probe = git(&repo)?
            .arg("-C")
            .arg(&repo)
            .args([
                "config",
                "--show-scope",
                "--get-regexp",
                "^(submodule\\.recurse|diff\\.ignoresubmodules|status\\.submodulesummary)$",
            ])
            .output()?;
        let shown = String::from_utf8(probe.stdout)?;
        for line in [
            "command\tsubmodule.recurse false",
            "command\tdiff.ignoresubmodules all",
            "command\tstatus.submodulesummary false",
        ] {
            assert!(shown.contains(line), "{shown}");
        }
        let err = reject_gitlinks(&repo, &["HEAD"], &repo).expect_err("gitlink must be refused");
        assert!(format!("{err:#}").contains("gitlinks") && format!("{err:#}").contains("dep"));
        // Outside the gitlink's pathspec the repository is acceptable.
        reject_gitlinks(&repo, &["HEAD"], &repo.join("Demo.lean"))?;
        assert!(!marker.exists());
        fs::remove_dir_all(root)?;
    }
    Ok(())
}

/// Recorded diagnostic of the first fail-closed trusted-Git fallback in this process, so a
/// unit test can assert the warning is loud and emitted exactly once.
static GIT_UNAVAILABLE_WARNING: std::sync::Mutex<Option<String>> = std::sync::Mutex::new(None);

#[cfg(test)]
pub(crate) fn clear_git_unavailable_warning_for_test() {
    *GIT_UNAVAILABLE_WARNING
        .lock()
        .unwrap_or_else(|e| e.into_inner()) = None;
}

#[cfg(test)]
pub(crate) fn git_unavailable_warning_for_test() -> Option<String> {
    GIT_UNAVAILABLE_WARNING
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .clone()
}

/// One loud diagnostic for the fail-closed path of #415: when the trusted Git cannot be
/// resolved, callers degrade (edit-locality is disabled and every edited file re-checks its
/// dependents with Lake) while the command still succeeds, so the slowdown must never be
/// silent. Printed at most once per process.
fn warn_git_unavailable_once(project: &Path, reason: &str) {
    let mut warned = GIT_UNAVAILABLE_WARNING
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    if warned.is_some() {
        return;
    }
    let message = format!(
        "turbo-lean: WARNING: trusted Git unavailable for {}: {reason}. Failing closed: \
         edit-locality is disabled and every edited file re-checks its dependents with Lake. \
         Install Git >= 2.39 outside all checkouts (2.39-2.45 reads Lake's partial clones through \
         a no-lazy-fetch shadow repository) or set TURBO_LEAN_GIT=/abs/path/to/git.",
        project.display()
    );
    *warned = Some(message.clone());
    eprintln!("{message}");
}

#[cfg(test)]
#[test]
fn git_unavailable_fallback_warns_loudly_once() -> Result<()> {
    // Serializes against tests that mutate TURBO_LEAN_GIT (their Git failures must not
    // interleave with the exactly-once assertions below).
    let _env_guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    clear_git_unavailable_warning_for_test();
    assert!(git_unavailable_warning_for_test().is_none());

    warn_git_unavailable_once(Path::new("/tmp/turbo-p8-proj"), "git 2.43.0 < 2.46");
    let first = git_unavailable_warning_for_test()
        .expect("fail-closed trusted-Git fallback must emit a loud one-time warning");
    assert!(first.contains("WARNING"), "{first}");
    assert!(first.contains("edit-locality is disabled"), "{first}");
    // EXP-B05 receipt: Git 2.39-2.45 works through the shadow repository; the hint must not say 2.46.
    assert!(first.contains("Git >= 2.39") && first.contains("shadow repository") && !first.contains("Git >= 2.46"), "{first}");
    assert!(first.contains("TURBO_LEAN_GIT"), "{first}");
    assert!(first.contains("/tmp/turbo-p8-proj"), "{first}");
    assert!(first.contains("git 2.43.0 < 2.46"), "{first}");

    // Exactly one diagnostic per process: a second failure stays silent.
    warn_git_unavailable_once(Path::new("/tmp/turbo-p8-other"), "another failure");
    assert_eq!(
        git_unavailable_warning_for_test().as_deref(),
        Some(first.as_str())
    );
    Ok(())
}

#[cfg(test)]
#[test]
fn trusted_git_uncached_resolution_validates_override_and_ci_fail_closed() -> Result<()> {
    use std::os::unix::fs::PermissionsExt;
    let _env_guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let prev_git = std::env::var_os("TURBO_LEAN_GIT");
    let prev_ci = std::env::var_os("CI");
    let root = Path::new("/tmp").join(format!(
        "turbo-trusted-git-res-{}-{}",
        std::process::id(),
        crate::pack::next_tmp_id()
    ));
    let proj = root.join("proj");
    let bins = root.join("bins");
    fs::create_dir_all(proj.join(".git"))?;
    fs::create_dir_all(&bins)?;

    let in_repo = proj.join("git-fake");
    fs::write(&in_repo, "#!/bin/sh\necho 'git version 2.46.0'\n")?;
    fs::set_permissions(&in_repo, fs::Permissions::from_mode(0o755))?;
    std::env::set_var("TURBO_LEAN_GIT", &in_repo);
    let err_inside = resolve_trusted_git_uncached(&proj)
        .expect_err("TURBO_LEAN_GIT inside checkout must fail closed");
    assert!(
        format!("{err_inside:#}").contains("inside a project/checkout"),
        "{err_inside:#}"
    );

    let old_bin = bins.join("git-2.38");
    fs::write(&old_bin, "#!/bin/sh\necho 'git version 2.38.1'\n")?;
    fs::set_permissions(&old_bin, fs::Permissions::from_mode(0o755))?;
    std::env::set_var("TURBO_LEAN_GIT", &old_bin);
    let err_old =
        resolve_trusted_git_uncached(&proj).expect_err("TURBO_LEAN_GIT < 2.39 must fail closed");
    assert!(
        format!("{err_old:#}").contains("Git >= 2.46"),
        "{err_old:#}"
    );

    let new_bin = bins.join("git-2.46");
    fs::write(&new_bin, "#!/bin/sh\necho 'git version 2.46.2'\n")?;
    fs::set_permissions(&new_bin, fs::Permissions::from_mode(0o755))?;
    std::env::set_var("TURBO_LEAN_GIT", &new_bin);
    let resolved = resolve_trusted_git_uncached(&proj)?;
    assert_eq!(resolved, (new_bin.canonicalize()?, (2, 46)));

    std::env::set_var("CI", "1");
    std::env::set_var("TURBO_LEAN_GIT", &old_bin);
    assert!(discover_or_skip_trusted_git_for_test(&proj).is_err());

    match prev_git {
        Some(v) => std::env::set_var("TURBO_LEAN_GIT", v),
        None => std::env::remove_var("TURBO_LEAN_GIT"),
    }
    match prev_ci {
        Some(v) => std::env::set_var("CI", v),
        None => std::env::remove_var("CI"),
    }
    let _ = fs::remove_dir_all(&root);
    Ok(())
}

#[cfg(test)]
fn init_p4_h1_git_repo(git_bin: &Path, dir: &Path) -> Result<()> {
    fs::create_dir_all(dir)?;
    let run = |args: &[&str]| -> Result<()> {
        let out = Command::new(git_bin)
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .arg("-C")
            .arg(dir)
            .args(args)
            .output()?;
        anyhow::ensure!(
            out.status.success(),
            "git {:?} failed: {}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
        Ok(())
    };
    run(&["init", "-b", "main"])?;
    run(&["config", "user.email", "test@example.invalid"])?;
    run(&["config", "user.name", "Test"])?;
    fs::write(dir.join("a.txt"), "hello\n")?;
    run(&["add", "a.txt"])?;
    run(&["commit", "-m", "init"])?;
    Ok(())
}

#[cfg(test)]
#[test]
fn p4_h1_mutants_g1_to_g7_git_filter_dedup_fail_closed() -> Result<()> {
    // Hold env_test_lock across G1–G7 so sibling tests that execute foreign Lake commands
    // (which legitimately call `invalidate_git_filter_memo()`) do not clear the process-global
    // memo between warm-hit assertions.
    let _env_guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let root = Path::new("/tmp").join(format!(
        "turbo-p4-h1-g1-g7-{}-{}",
        std::process::id(),
        crate::pack::next_tmp_id()
    ));
    fs::create_dir_all(&root)?;
    let Some(git_bin) = discover_or_skip_trusted_git_for_test(&root)? else {
        let _ = fs::remove_dir_all(&root);
        return Ok(());
    };

    let res = (|| -> Result<()> {
        // --- G1: filter.x.clean added mid-process + monotonic retention ---
        let r1 = root.join("repo-g1");
        init_p4_h1_git_repo(&git_bin, &r1)?;
        let gd1 = r1.join(".git").canonicalize()?;
        let marker1 = root.join("marker-g1");
        // Cold fill -> probe count 1.
        let _ = git(&r1)?.arg("-C").arg(&r1).args(["status", "--porcelain"]).output()?;
        assert_eq!(git_filter_probe_count_for_gitdir_for_test(&gd1), 1);
        // Warm hit -> probe count stays 1 (0 extra probes).
        let _ = git(&r1)?.arg("-C").arg(&r1).args(["status", "--porcelain"]).output()?;
        assert_eq!(git_filter_probe_count_for_gitdir_for_test(&gd1), 1, "G1: warm call must hit memo");
        // Mutate .git/config mid-process to add filter.x.clean + .gitattributes + dirty a.txt.
        let cfg1 = r1.join(".git/config");
        let orig_cfg1 = fs::read_to_string(&cfg1)?;
        fs::write(
            &cfg1,
            format!(
                "{orig_cfg1}\n[filter \"x\"]\n\tclean = touch {}\n",
                marker1.display()
            ),
        )?;
        fs::write(r1.join(".gitattributes"), "*.txt filter=x\n")?;
        fs::write(r1.join("a.txt"), "edited-g1\n")?;
        let out = git(&r1)?.arg("-C").arg(&r1).args(["status", "--porcelain"]).output()?;
        assert!(out.status.success());
        assert_eq!(
            git_filter_probe_count_for_gitdir_for_test(&gd1),
            2,
            "G1: .git/config edit must trigger re-probe"
        );
        assert!(
            !marker1.exists(),
            "G1: newly added filter.x.clean must be suppressed"
        );
        let keys1 = git_filter_memo_keys_for_gitdir_for_test(&gd1).unwrap_or_default();
        assert!(
            keys1.iter().any(|k| k == "filter.x.clean"),
            "G1: memo must record filter.x.clean, got {keys1:?}"
        );
        // Monotonicity: removing filter.x.clean from .git/config re-probes AND retains suppression.
        fs::write(&cfg1, &orig_cfg1)?;
        let _ = git(&r1)?.arg("-C").arg(&r1).args(["status", "--porcelain"]).output()?;
        assert_eq!(git_filter_probe_count_for_gitdir_for_test(&gd1), 3);
        let keys1_after = git_filter_memo_keys_for_gitdir_for_test(&gd1).unwrap_or_default();
        assert!(
            keys1_after.iter().any(|k| k == "filter.x.clean"),
            "G1: previously discovered filter must remain monotonically suppressed"
        );

        // --- G2: include.path initially absent, created mid-run with filter.y.clean ---
        let r2 = root.join("repo-g2");
        init_p4_h1_git_repo(&git_bin, &r2)?;
        let gd2 = r2.join(".git").canonicalize()?;
        let marker2 = root.join("marker-g2");
        let cfg2 = r2.join(".git/config");
        let extra_inc = r2.join(".git/extra.inc");
        let orig_cfg2 = fs::read_to_string(&cfg2)?;
        fs::write(&cfg2, format!("{orig_cfg2}\n[include]\n\tpath = extra.inc\n"))?;
        fs::write(r2.join(".gitattributes"), "*.txt filter=y\n")?;
        // Cold fill while extra.inc is absent (Absent stamp recorded).
        let _ = git(&r2)?.arg("-C").arg(&r2).args(["status", "--porcelain"]).output()?;
        assert_eq!(git_filter_probe_count_for_gitdir_for_test(&gd2), 1);
        // Create extra.inc mid-run defining filter.y.clean.
        fs::write(
            &extra_inc,
            format!("[filter \"y\"]\n\tclean = touch {}\n", marker2.display()),
        )?;
        fs::write(r2.join("a.txt"), "edited-g2\n")?;
        let out = git(&r2)?.arg("-C").arg(&r2).args(["status", "--porcelain"]).output()?;
        assert!(out.status.success());
        assert_eq!(
            git_filter_probe_count_for_gitdir_for_test(&gd2),
            2,
            "G2: newly created include target must invalidate Absent stamp and re-probe"
        );
        assert!(
            !marker2.exists(),
            "G2: filter.y.clean in newly created include target must be suppressed"
        );
        let keys2 = git_filter_memo_keys_for_gitdir_for_test(&gd2).unwrap_or_default();
        assert!(keys2.iter().any(|k| k == "filter.y.clean"));

        // --- G3: includeIf "onbranch:feat" + branch switch mid-run ---
        let r3 = root.join("repo-g3");
        init_p4_h1_git_repo(&git_bin, &r3)?;
        let gd3 = r3.join(".git").canonicalize()?;
        let marker3 = root.join("marker-g3");
        let feat_inc = r3.join(".git/feat.inc");
        fs::write(
            &feat_inc,
            format!("[filter \"br\"]\n\tclean = touch {}\n", marker3.display()),
        )?;
        let cfg3 = r3.join(".git/config");
        let orig_cfg3 = fs::read_to_string(&cfg3)?;
        fs::write(
            &cfg3,
            format!("{orig_cfg3}\n[includeIf \"onbranch:feat\"]\n\tpath = feat.inc\n"),
        )?;
        fs::write(r3.join(".gitattributes"), "*.txt filter=br\n")?;
        // Cold fill on branch `main` (filter.br.clean not active yet).
        let _ = git(&r3)?.arg("-C").arg(&r3).args(["status", "--porcelain"]).output()?;
        assert_eq!(git_filter_probe_count_for_gitdir_for_test(&gd3), 1);
        // Switch HEAD to branch `feat`.
        let sw = Command::new(&git_bin)
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .arg("-C")
            .arg(&r3)
            .args(["checkout", "-b", "feat"])
            .output()?;
        assert!(sw.status.success());
        fs::write(r3.join("a.txt"), "edited-g3\n")?;
        let out = git(&r3)?.arg("-C").arg(&r3).args(["status", "--porcelain"]).output()?;
        assert!(out.status.success());
        assert_eq!(
            git_filter_probe_count_for_gitdir_for_test(&gd3),
            2,
            "G3: branch switch (HEAD change) must trigger re-probe"
        );
        assert!(
            !marker3.exists(),
            "G3: onbranch:feat filter must be suppressed after branch switch"
        );
        let keys3 = git_filter_memo_keys_for_gitdir_for_test(&gd3).unwrap_or_default();
        assert!(keys3.iter().any(|k| k == "filter.br.clean"));

        // --- G4: extensions.worktreeConfig + config.worktree created mid-run ---
        let r4 = root.join("repo-g4");
        init_p4_h1_git_repo(&git_bin, &r4)?;
        let gd4 = r4.join(".git").canonicalize()?;
        let marker4 = root.join("marker-g4");
        let cfg4 = r4.join(".git/config");
        let orig_cfg4 = fs::read_to_string(&cfg4)?;
        fs::write(
            &cfg4,
            format!("{orig_cfg4}\n[core]\n\trepositoryformatversion = 1\n[extensions]\n\tworktreeConfig = true\n"),
        )?;
        fs::write(r4.join(".gitattributes"), "*.txt filter=wt\n")?;
        let _ = git(&r4)?.arg("-C").arg(&r4).args(["status", "--porcelain"]).output()?;
        assert_eq!(git_filter_probe_count_for_gitdir_for_test(&gd4), 1);
        fs::write(
            r4.join(".git/config.worktree"),
            format!("[filter \"wt\"]\n\tclean = touch {}\n", marker4.display()),
        )?;
        fs::write(r4.join("a.txt"), "edited-g4\n")?;
        let out = git(&r4)?.arg("-C").arg(&r4).args(["status", "--porcelain"]).output()?;
        assert!(out.status.success());
        assert_eq!(
            git_filter_probe_count_for_gitdir_for_test(&gd4),
            2,
            "G4: config.worktree creation must trigger re-probe"
        );
        assert!(
            !marker4.exists(),
            "G4: filter.wt.clean in config.worktree must be suppressed"
        );
        let keys4 = git_filter_memo_keys_for_gitdir_for_test(&gd4).unwrap_or_default();
        assert!(keys4.iter().any(|k| k == "filter.wt.clean"));

        // --- G5: nested repos have distinct gitdir cache keys (no cross-contamination) ---
        let outer = root.join("nested-outer");
        init_p4_h1_git_repo(&git_bin, &outer)?;
        let inner = outer.join("inner");
        init_p4_h1_git_repo(&git_bin, &inner)?;
        let gd_outer = outer.join(".git").canonicalize()?;
        let gd_inner = inner.join(".git").canonicalize()?;
        let m_outer = root.join("marker-g5-outer");
        let m_inner = root.join("marker-g5-inner");
        fs::write(
            outer.join(".git/config"),
            format!(
                "{}\n[filter \"fo\"]\n\tclean = touch {}\n",
                fs::read_to_string(outer.join(".git/config"))?,
                m_outer.display()
            ),
        )?;
        fs::write(outer.join(".gitattributes"), "*.txt filter=fo\n")?;
        fs::write(
            inner.join(".git/config"),
            format!(
                "{}\n[filter \"fi\"]\n\tclean = touch {}\n",
                fs::read_to_string(inner.join(".git/config"))?,
                m_inner.display()
            ),
        )?;
        fs::write(inner.join(".gitattributes"), "*.txt filter=fi\n")?;
        fs::write(outer.join("a.txt"), "edited-outer\n")?;
        fs::write(inner.join("a.txt"), "edited-inner\n")?;
        let _ = git(&outer)?.arg("-C").arg(&outer).args(["status", "--porcelain"]).output()?;
        let _ = git(&inner)?.arg("-C").arg(&inner).args(["status", "--porcelain"]).output()?;
        assert!(!m_outer.exists() && !m_inner.exists(), "G5: both nested filters must be suppressed");
        let ko = git_filter_memo_keys_for_gitdir_for_test(&gd_outer).unwrap_or_default();
        let ki = git_filter_memo_keys_for_gitdir_for_test(&gd_inner).unwrap_or_default();
        assert!(ko.iter().any(|k| k == "filter.fo.clean") && !ko.iter().any(|k| k == "filter.fi.clean"));
        assert!(ki.iter().any(|k| k == "filter.fi.clean") && !ki.iter().any(|k| k == "filter.fo.clean"));

        // --- G6: hostile GIT_DIR / GIT_CONFIG_GLOBAL / GIT_CONFIG_PARAMETERS ignored/scrubbed ---
        {
            let prev_dir = std::env::var_os("GIT_DIR");
            let prev_global = std::env::var_os("GIT_CONFIG_GLOBAL");
            let prev_params = std::env::var_os("GIT_CONFIG_PARAMETERS");
            let hostile_cfg = root.join("hostile-global.gitconfig");
            let m_hostile = root.join("marker-g6-hostile");
            fs::write(
                &hostile_cfg,
                format!("[filter \"fo\"]\n\tclean = touch {}\n", m_hostile.display()),
            )?;
            std::env::set_var("GIT_DIR", &gd_inner);
            std::env::set_var("GIT_CONFIG_GLOBAL", &hostile_cfg);
            std::env::set_var("GIT_CONFIG_PARAMETERS", "'filter.fo.clean=touch /tmp/nope'");
            let out = git(&outer)?
                .arg("-C")
                .arg(&outer)
                .args(["status", "--porcelain"])
                .output();
            match prev_dir {
                Some(v) => std::env::set_var("GIT_DIR", v),
                None => std::env::remove_var("GIT_DIR"),
            }
            match prev_global {
                Some(v) => std::env::set_var("GIT_CONFIG_GLOBAL", v),
                None => std::env::remove_var("GIT_CONFIG_GLOBAL"),
            }
            match prev_params {
                Some(v) => std::env::set_var("GIT_CONFIG_PARAMETERS", v),
                None => std::env::remove_var("GIT_CONFIG_PARAMETERS"),
            }
            let out = out?;
            assert!(out.status.success());
            assert!(
                !m_outer.exists() && !m_hostile.exists(),
                "G6: hostile GIT_* env vars must be scrubbed and repo filter suppressed"
            );
        }

        // --- G7: invalidate_git_filter_memo() forces re-probe while keeping monotonic keys ---
        let probes_before_g7 = git_filter_probe_count_for_gitdir_for_test(&gd_outer);
        invalidate_git_filter_memo();
        let _ = git(&outer)?.arg("-C").arg(&outer).args(["status", "--porcelain"]).output()?;
        assert_eq!(
            git_filter_probe_count_for_gitdir_for_test(&gd_outer),
            probes_before_g7 + 1,
            "G7: invalidate_git_filter_memo() must force fresh probe"
        );
        let ko_after_g7 = git_filter_memo_keys_for_gitdir_for_test(&gd_outer).unwrap_or_default();
        assert!(
            ko_after_g7.iter().any(|k| k == "filter.fo.clean"),
            "G7: monotonic filter keys must survive invalidation"
        );

        Ok(())
    })();
    let _ = fs::remove_dir_all(&root);
    res
}
