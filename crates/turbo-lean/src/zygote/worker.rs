use crate::db::TurboStore;
use crate::pack::next_tmp_id;
use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::Command;

use super::*;

pub(super) const BLAKE3_LEAN_SRC: &str = include_str!("../../../../lean/TurboLean/Blake3.lean");
pub(super) const STATEMENT_HASH_LEAN_SRC: &str = include_str!("../../../../lean/TurboLean/StatementHash.lean");
// `zygote_fork_posix.lean` needs glibc's `__errno_location` and `prctl`; other hosts embed the sequential fallback.
#[cfg(target_os = "linux")]
pub(super) const ZYGOTE_FORK_LEAN_SRC: &str = include_str!("../zygote_fork_posix.lean");
#[cfg(not(target_os = "linux"))]
pub(super) const ZYGOTE_FORK_LEAN_SRC: &str = include_str!("../../../../lean/TurboLean/ZygoteFork.lean");
pub(super) const ZYGOTE_WORKER_LEAN_SRC: &str = include_str!("../../../../lean/TurboLean/ZygoteWorker.lean");
pub(crate) const POISON_GATE_PLUGIN_LEAN_SRC: &str = include_str!("../poison_gate_plugin.lean");

#[derive(Debug, Clone, Copy)]
pub(crate) struct EmbeddedZygoteModule {
    pub(super) module: &'static str,
    pub(super) rel_path: &'static str,
    pub(super) src: &'static str,
    pub(super) emit_olean: bool,
    pub(super) c_opt: &'static str,
}

pub(crate) const ZYGOTE_EMBEDDED_MODULES: &[EmbeddedZygoteModule] = &[
    EmbeddedZygoteModule {
        module: "TurboLean.Blake3",
        rel_path: "TurboLean/Blake3.lean",
        src: BLAKE3_LEAN_SRC,
        emit_olean: true,
        c_opt: "-O3",
    },
    EmbeddedZygoteModule {
        module: "TurboLean.StatementHash",
        rel_path: "TurboLean/StatementHash.lean",
        src: STATEMENT_HASH_LEAN_SRC,
        emit_olean: true,
        c_opt: "-O3",
    },
    EmbeddedZygoteModule {
        module: "TurboLean.ZygoteFork",
        rel_path: "TurboLean/ZygoteFork.lean",
        src: ZYGOTE_FORK_LEAN_SRC,
        emit_olean: true,
        c_opt: "-O3",
    },
    // S3b-M revised decomposition (review 9f6cb6dc): only the shim-free public-only
    // ranges live in submodules (`Env`, `Wire`, `KernelAudit`). The shim block (whose
    // private `formatReducibilityStatus` is consumed by the root signature-audit code),
    // the replay/compiler/signature/hotspot ranges and root `main` stay in the
    // entrypoint barrel, keeping compiled private mangling and public order
    // baseline-exact. The manifest is the write/compile order: every submodule imports
    // only earlier entries, so each emits its `.olean` into the scratch `LEAN_PATH`
    // before its importers compile. All worker submodules keep the monolith's `-O0`
    // (`c_opt`). The entrypoint barrel `TurboLean.ZygoteWorker` stays last.
    EmbeddedZygoteModule {
        module: "TurboLean.ZygoteWorker.Env",
        rel_path: "TurboLean/ZygoteWorker/Env.lean",
        src: include_str!("../../../../lean/TurboLean/ZygoteWorker/Env.lean"),
        emit_olean: true,
        c_opt: "-O0",
    },
    EmbeddedZygoteModule {
        module: "TurboLean.ZygoteWorker.Wire",
        rel_path: "TurboLean/ZygoteWorker/Wire.lean",
        src: include_str!("../../../../lean/TurboLean/ZygoteWorker/Wire.lean"),
        emit_olean: true,
        c_opt: "-O0",
    },
    EmbeddedZygoteModule {
        module: "TurboLean.ZygoteWorker.KernelAudit",
        rel_path: "TurboLean/ZygoteWorker/KernelAudit.lean",
        src: include_str!("../../../../lean/TurboLean/ZygoteWorker/KernelAudit.lean"),
        emit_olean: true,
        c_opt: "-O0",
    },
    EmbeddedZygoteModule {
        module: "TurboLean.ZygoteWorker.NearMiss",
        rel_path: "TurboLean/ZygoteWorker/NearMiss.lean",
        src: include_str!("../../../../lean/TurboLean/ZygoteWorker/NearMiss.lean"),
        emit_olean: true,
        c_opt: "-O0",
    },
    EmbeddedZygoteModule {
        module: "TurboLean.ProvedRuns",
        rel_path: "TurboLean/ProvedRuns.lean",
        src: include_str!("../../../../lean/TurboLean/ProvedRuns.lean"),
        emit_olean: true,
        c_opt: "-O0",
    },
    EmbeddedZygoteModule {
        module: "TurboLean.ZygoteWorker.ProvedRuns",
        rel_path: "TurboLean/ZygoteWorker/ProvedRuns.lean",
        src: include_str!("../../../../lean/TurboLean/ZygoteWorker/ProvedRuns.lean"),
        emit_olean: true,
        c_opt: "-O0",
    },
    EmbeddedZygoteModule {
        module: "TurboLean.ZygoteWorker",
        rel_path: "TurboLean/ZygoteWorker.lean",
        src: ZYGOTE_WORKER_LEAN_SRC,
        emit_olean: false,
        c_opt: "-O0",
    },
];

fn worker_recipe_digest() -> &'static str {
    static DIGEST: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    DIGEST.get_or_init(|| blake3::hash(include_bytes!("worker.rs")).to_hex().to_string())
}

/// Cache key of the worker binary: a digest of exactly what the binary is built from. That is
/// the embedded modules (name, path, `.olean` emission, C optimization level, source, in link
/// order), the manifest and compile/link recipe (`worker_recipe_digest`, a digest
/// of this file), the target os/arch and [`zygote_toolchain_identity`]. The worker's import
/// search path and compiler environment are pinned in [`compile_embedded_zygote_modules`].
/// The CLI build epoch is deliberately absent: a binary is a pure function of these inputs,
/// so a CLI that embeds the same sources gets a byte-for-byte equivalent worker.
pub(crate) fn compute_zygote_bin_name(
    lean_bin: &Path,
    toolchain: Option<&str>,
    modules: &[EmbeddedZygoteModule],
) -> String {
    zygote_bin_name_from(
        [
            worker_recipe_digest(),
            std::env::consts::OS,
            std::env::consts::ARCH,
        ],
        &zygote_toolchain_identity(lean_bin, toolchain),
        modules,
    )
}

/// [`compute_zygote_bin_name`] over explicit inputs: recipe digest, os and arch.
pub(super) fn zygote_bin_name_from(
    recipe_os_arch: [&str; 3],
    toolchain_identity: &str,
    modules: &[EmbeddedZygoteModule],
) -> String {
    fn field(hasher: &mut blake3::Hasher, bytes: &[u8]) {
        hasher.update(&(bytes.len() as u64).to_le_bytes());
        hasher.update(bytes);
    }
    let mut hasher = blake3::Hasher::new();
    field(&mut hasher, b"turbo-zygote:v8:stable-key");
    for part in recipe_os_arch {
        field(&mut hasher, part.as_bytes());
    }
    field(&mut hasher, toolchain_identity.as_bytes());
    for m in modules {
        field(&mut hasher, m.module.as_bytes());
        field(&mut hasher, m.rel_path.as_bytes());
        field(&mut hasher, &[u8::from(m.emit_olean)]);
        field(&mut hasher, m.c_opt.as_bytes());
        field(&mut hasher, m.src.as_bytes());
    }
    format!("turbo_zygote_{}", &hasher.finalize().to_hex()[..16])
}

/// Resolve an elan proxy on every lookup. Its inode and channel name survive both
/// default changes and upgrades. Pin compilation to the very same prefix we stamp.
fn selected_lean(
    lean: &Path,
    env: &std::collections::HashMap<String, String>,
) -> Result<PathBuf> {
    if lean.parent().and_then(Path::parent).is_some_and(|p| p.join("lib/lean").is_dir()) {
        return Ok(lean.to_owned());
    }
    let out = Command::new(lean)
        .env_clear()
        .envs(zygote_compile_env(lean, env, None))
        .arg("--print-prefix")
        .output()?;
    let prefix = PathBuf::from(std::str::from_utf8(&out.stdout)?.trim());
    anyhow::ensure!(
        out.status.success() && prefix.is_absolute() && prefix.join("lib/lean").is_dir(),
        "cannot resolve Lean toolchain for {}: {}",
        lean.display(),
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(prefix.join("bin/lean"))
}

fn worker_toolchain(
    lean: &Path,
    env: &std::collections::HashMap<String, String>,
) -> Result<crate::module_builder::ToolchainExecutables> {
    use crate::module_builder::ToolchainExecutables;
    let tools = ToolchainExecutables::from_lean(lean)?;
    let selected = selected_lean(&tools.lean, env)?;
    if selected == tools.lean {
        Ok(tools)
    } else {
        ToolchainExecutables::from_lean(&selected)
    }
}

/// Stamp the selected compiler, linker and runtime libraries. An unresolved proxy
/// can have a provisional name for status queries, but cannot load or build a worker.
pub(super) fn zygote_toolchain_identity(lean_bin: &Path, toolchain: Option<&str>) -> String {
    let mut env = std::collections::HashMap::new();
    if let Some(tc) = toolchain {
        env.insert("ELAN_TOOLCHAIN".to_owned(), tc.to_owned());
    }
    let resolved = selected_lean(lean_bin, &env).ok();
    let lean_bin = resolved.as_deref().unwrap_or(lean_bin);
    let stamp = |path: &Path| {
        fs::metadata(path)
            .map(|m| {
                let mtime = m
                    .modified()
                    .ok()
                    .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                    .map_or(0, |d| d.as_nanos());
                format!("{}:{mtime}", m.len())
            })
            .unwrap_or_else(|_| "missing".to_string())
    };
    let mut id = format!(
        "{}\0{}\0leanc\0{}",
        lean_bin.to_string_lossy(),
        stamp(lean_bin),
        stamp(&lean_bin.with_file_name("leanc"))
    );
    let lib_lean = lean_bin
        .parent()
        .and_then(Path::parent)
        .map(|tc| tc.join("lib").join("lean"))
        .filter(|dir| dir.is_dir());
    let Some(lib_lean) = lib_lean else {
        id.push('\0');
        id.push_str(toolchain.unwrap_or(""));
        return id;
    };
    let mut libs: Vec<String> = fs::read_dir(&lib_lean)
        .into_iter()
        .flatten()
        .flatten()
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|n| {
            ["libleanshared", "libLake_shared", "libInit_shared"]
                .iter()
                .any(|p| n.starts_with(p))
        })
        .collect();
    libs.sort();
    for name in libs {
        id.push_str(&format!("\0{name}\0{}", stamp(&lib_lean.join(&name))));
    }
    id
}

/// Human name of the toolchain a worker is built for (its elan directory, else the path).
fn zygote_toolchain_label(lean_bin: &Path) -> String {
    lean_bin
        .parent()
        .and_then(Path::parent)
        .and_then(Path::file_name)
        .map(|n| n.to_string_lossy().replace("---", ":").replace("--", "/"))
        .unwrap_or_else(|| lean_bin.display().to_string())
}

/// Where every store of this user finds and publishes worker binaries: the private
/// `$TMPDIR` dir, else the user's persistent store, so a daemon's private store reuses the
/// worker its CLI built instead of compiling it again.
fn zygote_shared_dir(bin_dir: &Path) -> Option<(Option<PathBuf>, PathBuf)> {
    private_shared_zygote_dir().map(|d| (None, d)).or_else(|| {
        let (user_root, uid) = (crate::shm_cache::cache_root(), unsafe { libc::geteuid() });
        let user_bins = user_root.join("fastcheck_bins");
        use std::os::unix::fs::MetadataExt;
        (user_bins != bin_dir && crate::db::open_store_subdir_fd(&user_root, "fastcheck_bins", false)
            .and_then(|fd| fd.metadata()).is_ok_and(|m| m.is_dir() && m.uid() == uid && m.mode() & 0o077 == 0))
            .then_some((Some(user_root), user_bins))
    })
}

/// The directory holding the per-key build locks and failure records: the private `$TMPDIR`
/// dir, else the user's persistent store (which a daemon also reaches through
/// `TURBO_LEAN_HOME`), so the CLI, its daemon and an MCP server all wait for the same build.
fn zygote_lock_dir(bin_dir: &Path) -> PathBuf {
    private_shared_zygote_dir()
        .or_else(|| {
            let user_root = crate::shm_cache::cache_root();
            ensure_private_store_dir(&user_root, Path::new("fastcheck_bins")).ok()?;
            Some(user_root.join("fastcheck_bins"))
        })
        .unwrap_or_else(|| bin_dir.to_path_buf())
}

fn zygote_build_lock_path(bin_dir: &Path, bin_name: &str) -> PathBuf {
    zygote_lock_dir(bin_dir).join(format!(".{bin_name}.lock"))
}

fn ensure_private_store_dir(store_root: &Path, rel: &Path) -> Result<fs::File> {
    use std::os::unix::fs::{MetadataExt, PermissionsExt};
    crate::shm_cache::register_store_root(store_root);
    let fd = crate::db::open_store_dir_fd(store_root, &store_root.join(rel), true)?;
    let m = fd.metadata()?;
    anyhow::ensure!(m.is_dir() && m.uid() == unsafe { libc::geteuid() }, "`{}` is not a private directory owned by this user", store_root.join(rel).display());
    if m.mode() & 0o077 != 0 { fd.set_permissions(fs::Permissions::from_mode(0o700))?; }
    Ok(fd)
}

fn open_worker_dir_fd(store_root: Option<&Path>, dir: &Path, create: bool) -> std::io::Result<fs::File> {
    match store_root { Some(sr) => crate::db::open_store_dir_fd(sr, dir, create), None => crate::db::open_dir_fd(dir, true) }
}

fn check_reg_or_absent_in_dir(dir_fd: &fs::File, leaf: &str) -> std::io::Result<()> {
    match crate::db::stat_in_dir_nofollow(dir_fd, &crate::db::c_store_leaf(leaf)?) {
        Ok((m, _, _)) if (m & libc::S_IFMT) != libc::S_IFREG => Err(std::io::Error::from_raw_os_error(libc::ELOOP)),
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => Err(e),
        _ => Ok(()),
    }
}

struct WorkerScratchGuard(PathBuf, String);
impl Drop for WorkerScratchGuard {
    fn drop(&mut self) {
        if let Ok(bfd) = crate::db::open_store_subdir_fd(&self.0, "fastcheck_bins", false) {
            let _ = crate::db::remove_dir_tree_at_nofollow(&bfd, &self.1);
        }
    }
}

pub(crate) fn acquire_zygote_lock_anchored(store_root: &Path, lock_path: &Path, create: bool, nonblocking: bool) -> std::io::Result<Option<fs::File>> {
    use std::os::unix::io::{AsRawFd, FromRawFd};
    let (Some(parent), Some(leaf)) = (lock_path.parent(), lock_path.file_name().and_then(|s| s.to_str())) else {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "invalid lock path"));
    };
    let user_root = crate::shm_cache::cache_root();
    let dir_fd = if parent == store_root.join("fastcheck_bins") { crate::db::open_store_subdir_fd(store_root, "fastcheck_bins", create)? }
        else if parent == user_root.join("fastcheck_bins") { crate::db::open_store_subdir_fd(&user_root, "fastcheck_bins", create)? }
        else { crate::db::open_dir_fd(parent, true)? };
    check_reg_or_absent_in_dir(&dir_fd, leaf)?;
    let c = crate::db::c_store_leaf(leaf)?;
    let flags = libc::O_RDWR | libc::O_NOFOLLOW | libc::O_NONBLOCK | libc::O_CLOEXEC | if create { libc::O_CREAT } else { 0 };
    let fd = unsafe { libc::openat(dir_fd.as_raw_fd(), c.as_ptr(), flags, 0o600 as libc::c_uint) };
    if fd < 0 { return Err(std::io::Error::last_os_error()); }
    let f = unsafe { fs::File::from_raw_fd(fd) };
    if !f.metadata()?.is_file() { return Err(std::io::Error::from_raw_os_error(libc::ELOOP)); }
    if unsafe { libc::flock(f.as_raw_fd(), libc::LOCK_EX | if nonblocking { libc::LOCK_NB } else { 0 }) } != 0 {
        let err = std::io::Error::last_os_error();
        return if nonblocking && err.kind() == std::io::ErrorKind::WouldBlock { Ok(None) } else { Err(err) };
    }
    Ok(Some(f))
}

fn split_lock_root_sub(lock_path: &Path) -> Option<(PathBuf, String)> {
    let dir = lock_path.parent()?;
    let sub = dir.file_name()?.to_str()?.to_string();
    Some((dir.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new(".")).to_path_buf(), sub))
}

/// Create `dir` (mode 0700) and require it to be ours and private.
fn ensure_private_dir(dir: &Path) -> Result<()> {
    fs::create_dir_all(dir)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};
        let m = fs::symlink_metadata(dir)?;
        if m.is_dir() && m.uid() == unsafe { libc::geteuid() } && m.mode() & 0o077 != 0 {
            fs::set_permissions(dir, fs::Permissions::from_mode(0o700))?;
        }
    }
    anyhow::ensure!(
        owned_private_entry(dir, true),
        "`{}` is not a private directory owned by this user",
        dir.display()
    );
    Ok(())
}

/// `<bin>.blake3`: the digest a worker binary had when it was published.
fn worker_seal_path(bin: &Path) -> PathBuf {
    let mut name = bin.file_name().unwrap_or_default().to_os_string();
    name.push(".blake3");
    bin.with_file_name(name)
}

/// Write `tmp`'s digest next to `dest`, then move `tmp` to `dest`, syncing the file before and
/// the directory after the rename: a crash leaves the old state or the complete new one.
pub(crate) fn publish_sealed_anchored(store_root: Option<&Path>, tmp: &Path, dest: &Path) -> Result<()> {
    let (Some(dest_dir), Some(dest_leaf)) = (dest.parent(), dest.file_name().and_then(|s| s.to_str())) else {
        anyhow::bail!("invalid sealed destination {}", dest.display());
    };
    let (dir_fd, seal_leaf) = (open_worker_dir_fd(store_root, dest_dir, false)?, format!("{dest_leaf}.blake3"));
    for leaf in [dest_leaf, seal_leaf.as_str()] { check_reg_or_absent_in_dir(&dir_fd, leaf)?; }
    let (mut src_f, mut bytes) = (crate::db::open_regular_nofollow(tmp)?.0, Vec::new());
    std::io::Read::read_to_end(&mut src_f, &mut bytes)?;
    let digest = blake3::hash(&bytes).to_hex().to_string();
    crate::db::write_in_dir_fd_nofollow(&dir_fd, None, &seal_leaf, 0o600, true, |sf| sf.write_all(digest.as_bytes()))?;
    crate::db::write_in_dir_fd_nofollow(&dir_fd, None, dest_leaf, 0o755, true, |bf| bf.write_all(&bytes))?;
    Ok(())
}

/// True iff `bin` is an owned, not group/other-writable file whose content still has the
/// digest sealed next to it when it was published. Hashed once per process per file version
/// (path, inode, size, mtime, ctime).
fn sealed_worker_ok_anchored(store_root: Option<&Path>, bin: &Path) -> bool {
    use std::os::unix::{fs::MetadataExt, io::AsRawFd};
    type Version = (PathBuf, u64, u64, std::time::SystemTime, i64, i64);
    static VERIFIED: std::sync::Mutex<Vec<Version>> = std::sync::Mutex::new(Vec::new());
    let (Some(dir), Some(bin_leaf)) = (bin.parent(), bin.file_name().and_then(|s| s.to_str())) else { return false };
    let Ok(dir_fd) = open_worker_dir_fd(store_root, dir, false) else { return false };
    let (Ok(bin_c), Ok(seal_c)) = (crate::db::c_store_leaf(bin_leaf), crate::db::c_store_leaf(&format!("{bin_leaf}.blake3"))) else { return false };
    let (Ok((mut bf, meta)), Ok((mut sf, smeta))) = (
        crate::db::open_regular_at_nofollow(dir_fd.as_raw_fd(), &bin_c),
        crate::db::open_regular_at_nofollow(dir_fd.as_raw_fd(), &seal_c),
    ) else { return false };
    let uid = unsafe { libc::geteuid() };
    if meta.uid() != uid || smeta.uid() != uid || (meta.mode() | smeta.mode()) & 0o022 != 0 { return false; }
    let id = (bin.to_path_buf(), meta.ino(), meta.len(), meta.modified().unwrap_or(std::time::UNIX_EPOCH), meta.ctime(), meta.ctime_nsec());
    if VERIFIED.lock().unwrap_or_else(|e| e.into_inner()).contains(&id) { return true; }
    let (mut want, mut hasher) = (String::new(), blake3::Hasher::new());
    let ok = std::io::Read::read_to_string(&mut sf, &mut want).is_ok()
        && std::io::copy(&mut bf, &mut hasher).is_ok() && hasher.finalize().to_hex().as_str() == want.trim();
    if ok { VERIFIED.lock().unwrap_or_else(|e| e.into_inner()).push(id); }
    ok
}

#[cfg(test)]
fn sealed_worker_ok(bin: &Path) -> bool { sealed_worker_ok_anchored(None, bin) }

/// Remove a worker binary and its seal (under the build lock).
fn remove_sealed_anchored(store_root: Option<&Path>, bin: &Path) -> std::io::Result<()> {
    let (Some(dir), Some(bin_leaf)) = (bin.parent(), bin.file_name().and_then(|s| s.to_str())) else { return Ok(()) };
    let dir_fd = match open_worker_dir_fd(store_root, dir, false) {
        Ok(fd) => fd,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e),
    };
    let _ = worker_seal_path(bin);
    for leaf in [bin_leaf, &format!("{bin_leaf}.blake3")] {
        match crate::db::unlinkat_in_dir(&dir_fd, &crate::db::c_store_leaf(leaf)?) {
            Ok(()) => {}
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

#[cfg(test)]
fn remove_sealed(bin: &Path) {
    let _ = remove_sealed_anchored(None, bin);
}

/// Install `script` as a stub worker at `path`, sealed as a real build would leave it.
#[cfg(all(test, unix))]
pub(crate) fn install_test_worker(path: &Path, script: &str) {
    use std::os::unix::fs::PermissionsExt;
    let tmp = path.with_extension("install_tmp");
    fs::write(&tmp, script).unwrap();
    fs::set_permissions(&tmp, fs::Permissions::from_mode(0o700)).unwrap();
    publish_sealed_anchored(None, &tmp, path).unwrap();
    let _ = fs::remove_file(&tmp);
    fs::set_permissions(path, fs::Permissions::from_mode(0o700)).unwrap();
}

/// How long this process reports a failed worker build instead of compiling it again.
const FAILED_BUILD_RETRY_AFTER: std::time::Duration = std::time::Duration::from_secs(600);

type FailedBuild = (String, String, std::time::Instant);

/// Worker builds that failed in this process, by key: a broken toolchain costs one compile
/// per [`FAILED_BUILD_RETRY_AFTER`], not one per request. Only consulted when no sealed
/// binary exists, so a worker built meanwhile (e.g. by another process) is used at once.
static FAILED_WORKER_BUILDS: std::sync::Mutex<Vec<FailedBuild>> = std::sync::Mutex::new(Vec::new());

fn failed_worker_build(bin_name: &str) -> Option<String> {
    let mut failed = FAILED_WORKER_BUILDS
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    failed.retain(|(_, _, at)| at.elapsed() < FAILED_BUILD_RETRY_AFTER);
    failed
        .iter()
        .find(|(k, _, _)| k == bin_name)
        .map(|(_, e, _)| e.clone())
}

fn remember_failed_worker_build(bin_name: &str, error: &str) {
    let mut failed = FAILED_WORKER_BUILDS
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    failed.retain(|(k, _, _)| k != bin_name);
    failed.push((
        bin_name.to_string(),
        error.to_string(),
        std::time::Instant::now(),
    ));
}

/// The whole environment of a worker or plugin compile step. The cache key covers only the
/// embedded sources, the recipe and the toolchain, so nothing else may reach `lean`, `leanc` or
/// its C toolchain: commands start from an empty environment and get only `PATH` (the
/// toolchain's `bin`, then fixed system directories), `HOME`, `TMPDIR`, `LEAN_PATH` (the given
/// scratch dir, then the toolchain's `lib/lean`) and `LEAN_SYSROOT` (the toolchain root `leanc`
/// infers anyway). A `lean` outside a toolchain layout (an elan proxy, keyed with the toolchain
/// it selects) also gets `ELAN_HOME` and the caller's `ELAN_TOOLCHAIN`.
pub(super) fn zygote_compile_env(
    lean_bin: &Path,
    env_vars: &std::collections::HashMap<String, String>,
    scratch_dir: Option<&Path>,
) -> std::collections::HashMap<String, String> {
    let tc_root = lean_bin
        .parent()
        .and_then(Path::parent)
        .filter(|tc| tc.join("lib").join("lean").is_dir());
    let tc_lib_lean = tc_root.map(|tc| tc.join("lib").join("lean"));
    let mut env = std::collections::HashMap::from([(
        "PATH".to_string(),
        crate::module_builder::verifier_path(lean_bin),
    )]);
    for name in ["HOME", "TMPDIR"] {
        if let Ok(value) = std::env::var(name) {
            env.insert(name.to_string(), value);
        }
    }
    let lean_path = scratch_dir
        .into_iter()
        .chain(tc_lib_lean.as_deref())
        .map(|p| p.to_string_lossy().into_owned())
        .collect::<Vec<_>>()
        .join(":");
    env.insert("LEAN_PATH".to_string(), lean_path);
    if let Some(tc) = tc_root {
        env.insert(
            "LEAN_SYSROOT".to_string(),
            tc.to_string_lossy().into_owned(),
        );
    } else {
        let elan_home = env_vars.get("ELAN_HOME").cloned();
        let selection = [
            (
                "ELAN_HOME",
                elan_home.or_else(|| std::env::var("ELAN_HOME").ok()),
            ),
            ("ELAN_TOOLCHAIN", env_vars.get("ELAN_TOOLCHAIN").cloned()),
        ];
        for (name, value) in selection {
            if let Some(value) = value {
                env.insert(name.to_string(), value);
            }
        }
    }
    env
}

/// Appended to worker and plugin compile failures: a toolchain whose `leanc` is a wrapper
/// needing other variables (e.g. Nix's `NIX_*`) fails here and nowhere else.
const ZYGOTE_COMPILE_ENV_NOTE: &str = "note: the proof worker is compiled with a cleared \
    environment: only PATH (toolchain bin, then system dirs), HOME, TMPDIR, LEAN_PATH and \
    LEAN_SYSROOT are set (plus ELAN_HOME/ELAN_TOOLCHAIN for an elan proxy `lean`), so a `leanc` \
    wrapper that needs other variables cannot work";

/// A compile command that sees exactly `env` (see [`zygote_compile_env`]).
pub(super) fn zygote_compile_command(
    program: &Path,
    dir: &Path,
    env: &std::collections::HashMap<String, String>,
) -> Command {
    let mut cmd = Command::new(program);
    cmd.env_clear().envs(env).current_dir(dir);
    cmd
}

pub(super) fn zygote_scratch_lean_path(
    scratch_dir: &Path,
    m: &EmbeddedZygoteModule,
    tmp_id: &str,
) -> PathBuf {
    if m.emit_olean {
        scratch_dir.join(m.rel_path)
    } else {
        let stem = m.rel_path.trim_end_matches(".lean").replace('/', "_");
        scratch_dir.join(format!("{stem}_{tmp_id}.lean"))
    }
}

pub(super) fn zygote_scratch_olean_path(scratch_dir: &Path, m: &EmbeddedZygoteModule) -> PathBuf {
    scratch_dir.join(format!("{}.olean", m.rel_path.trim_end_matches(".lean")))
}

pub(super) fn write_zygote_scratch_sources(
    scratch_dir: &Path,
    modules: &[EmbeddedZygoteModule],
    tmp_id: &str,
) -> Result<Vec<PathBuf>> {
    let mut paths = Vec::with_capacity(modules.len());
    for m in modules {
        let lean_file = zygote_scratch_lean_path(scratch_dir, m, tmp_id);
        if let Some(parent) = lean_file.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&lean_file, m.src)?;
        paths.push(lean_file);
    }
    Ok(paths)
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct TimeoutHotspot {
    pub kind: String,
    pub label: String,
    pub line: usize,
    pub elapsed_ms: u64,
    pub heartbeats: u64,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct SimpHotspot {
    pub lemma: String,
    pub attempts: u64,
    pub succeeded: u64,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct NearMissLemma {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: String,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CandidateFailureDigest {
    pub candidate_idx: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub line: Option<usize>,
    #[serde(default)]
    pub error: String,
    #[serde(default)]
    pub goal_count: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub goal: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub near_miss_lemmas: Vec<NearMissLemma>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct BatchDiagEntry {
    pub idx: usize,
    #[serde(default)]
    pub decl: String,
    #[serde(default)]
    pub ok: bool,
    #[serde(default)]
    pub used_sorry: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub line: Option<usize>,
    #[serde(default)]
    pub error: String,
    #[serde(default)]
    pub goal_count: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub goal: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub near_miss_lemmas: Vec<NearMissLemma>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ZygoteEvalReply {
    pub ok: bool,
    #[serde(default)]
    pub winning_candidate_idx: Option<usize>,
    #[serde(default)]
    pub kernel_gate_active: bool,
    #[serde(default)]
    pub import_ok: bool,
    pub env_cache_hit: bool,
    #[serde(default)]
    pub prefix_cache_hit: bool,
    #[serde(default)]
    pub compact_prefix: bool,
    pub import_us: u64,
    #[serde(default)]
    pub prefix_us: u64,
    pub elab_us: u64,
    #[serde(default)]
    pub heartbeats: u64,
    #[serde(default)]
    pub proof_term_nodes: u64,
    #[serde(default)]
    pub rss_delta_mb: i64,
    #[serde(default)]
    pub peak_rss_mb: u64,
    #[serde(default)]
    pub subshards_verified: usize,
    #[serde(default)]
    pub stdout: String,
    #[serde(default)]
    pub messages: Vec<String>,
    pub errors: Vec<String>,
    #[serde(default)]
    pub used_constants: Vec<String>,
    #[serde(default)]
    pub timed_out: bool,
    #[serde(default)]
    pub crashed: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub exit_code: Option<i32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub exit_signal: Option<i32>,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub stderr_tail: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub last_request: Option<String>,
    /// `ZYGOTE_SCANNER_VERSION` when the host stderr panic scan vetted this reply; `0` for
    /// replies from older hosts. Persisted eval replies without the current version are rejected.
    #[serde(default)]
    pub scanner_version: u32,
    /// `ZYGOTE_REPLAY_VERSION` when this reply came from a worker that kernel-replays every new
    /// declaration (`kernelReplayNewDecls`); `0` for replies from older hosts/workers. Persisted
    /// verdicts without the current version are rejected (see `verifier_provenance_ok`).
    #[serde(default)]
    pub replay_version: u32,
    /// Newly elaborated theorem declarations mapped to their canonical `statement-v1` BLAKE3
    /// kernel type hash (`TurboLean.StatementHash` / `ZygoteWorker.kernelStatementHash`).
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub decl_types: std::collections::BTreeMap<String, String>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub used_sorry: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub sorry_decls: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub timeout_hotspots: Vec<TimeoutHotspot>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub simp_hotspots: Vec<SimpHotspot>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub near_miss_lemmas: Vec<NearMissLemma>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub candidate_failures: Vec<CandidateFailureDigest>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub batch_diagnostics: Vec<BatchDiagEntry>,
    /// Real transitive kernel axioms reachable from audited target declarations (`Lean.collectAxioms`).
    /// `None` when the worker did not audit target axioms (callers requiring strict axiom audits fail closed).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub target_axioms: Option<Vec<String>>,
    /// Effective fork concurrency cap parsed and honored by `ZygoteWorker.lean` in `race_candidates` mode.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub race_fork_jobs: Option<usize>,
}

/// Version of the host-side reply vetting (`StderrScan` + `mark_runtime_panic` + `decl_types`).
/// Bump whenever a reply that an older host accepted could now be rejected, so persisted replies
/// are not replayed.
/// v6: reject module audit successes accompanied by runtime panic diagnostics.
/// A v5 receipt can carry a clean JSON verdict from a panicked worker.
pub(crate) const ZYGOTE_SCANNER_VERSION: u32 = 6;

/// Version of the independent kernel replay of newly added declarations (worker
/// `kernelReplayNewDecls`, dependency/module audits via `--kernel-replay-module`). Verdicts
/// cached before the replay existed may have been produced with `debug.skipKernelTC` in effect,
/// so every persisted verdict must carry this version. Bump when the replay is strengthened.
/// v2: trusted non-root dependency modules (compiled, CAS-restored or prebuilt) are replayed
/// too; v1 outputs may import an unreplayed dependency `.olean`.
/// v3: duplicate realized theorems in Lean 4.36 `module` closures are audited for axioms and
/// kernel-checked under fresh names rather than skipped when already present in `base`.
/// v4: module audits and direct kernel replays reject runtime panics even on exit 0.
/// v5: every kernel replay (`--kernel-replay-module`, `--kernel-replay-closure` and the spine)
/// runs one per-module validator (`replayValidatedModules` in `ZygoteWorker.lean`): consistent
/// `constNames`/`constants` arrays, and every reference of a module's declarations inside that
/// module's own import closure, so a closure batch can no longer lend a module constants of
/// another member it does not import (review C04-02/03/08).
/// v6: the validator accepts the identical (or kernel-checked duplicate theorem) copies that Lean
/// realizes in modules not importing each other (`X.congr_simp`, `X.eq_1`, EXP-C04 D04-03): a
/// reference may resolve to such a copy in the module's own closure, and a copy may collide with a
/// constant owned outside it; a different colliding declaration is a spine refusal.
/// Local audit and replay MACs and portable replay attestations have no scanner
/// version, so they also need a new replay version to exclude pre-guard evidence.
pub(crate) const ZYGOTE_REPLAY_VERSION: u32 = 6;

/// Fail-closed provenance gate for every persisted verifier verdict: it must have been vetted
/// by the current stderr scanner *and* produced under the current kernel replay.
pub(crate) fn verifier_provenance_ok(scanner_version: u32, replay_version: u32) -> bool {
    scanner_version == ZYGOTE_SCANNER_VERSION && replay_version == ZYGOTE_REPLAY_VERSION
}

/// Version of the Rust code that takes part in a kernel-replay / audit authority verdict. The
/// Rust items that decide acceptance are hashed automatically ([`VERIFIER_RUST_BOUNDARY`]), so an
/// edit of one of them invalidates authority by itself. Bump this by hand for a semantic change
/// the boundary does not contain: a helper outside it that one of its items now depends on, a
/// moved or renamed item (also add it to the boundary), or a Lean toolchain that keeps its
/// githash but changes what the kernel accepts (equal githashes are assumed to be semantically
/// equal trusted toolchains). Bump in both directions: a change that could accept a module an
/// older build refused, and a correction of a previously permissive verifier (otherwise authority
/// the permissive build granted stays usable under the stricter one). The areas are:
/// - acceptance of worker replies and exits: `check_module_diagnostics`, audit JSON / violation
///   parsing and the bisect/retry acceptance in `zygote/audit.rs`;
/// - the arguments and environment handed to the replay/audit worker: `--skip-child-replay`,
///   `--audit-modules`, policy hooks, `pinned_ffi_allow_args`, `KERNEL_AUDIT_CLEARED_ALLOW_ENVS`;
/// - the worker compile/link recipe in this file (`compile_embedded_zygote_modules`,
///   `zygote_compile_env`), which builds the binary from the hashed sources;
/// - what a row binds or how it is granted: `snapshot_authority_recorder`, the CoW pool gate's
///   lookups, the import-cone check, and the replay / environment digests
///   (`compute_replayed_olean_ilean_digest`, `transitive_env_digest`).
///
/// Unrelated Rust edits (`main.rs`, CLI, scheduling) must not bump it: they keep stored and
/// portable authority valid.
///
/// Transitive helpers. Hashing the full call closure of the boundary would hash most of the crate
/// (the CLI build epoch again), so each Rust input to a stored verdict is covered by one of:
/// 1. **Hashed:** the boundary items plus the helpers they call that shape the worker's verdict
///    at record time and whose output no row binds: the worker environment and `PATH`s, sandbox
///    search paths, FFI allow arguments, replay batches and slices, the bound closure, the
///    built-in axiom set and `native_decide` rule, trusted toolchain `.olean`s, the worker compile
///    recipe, and the row writers. An edit invalidates authority by itself.
/// 2. **Value-bound:** helpers whose *output* each row binds (`current_policy_identity`, closure,
///    `.olean` / `.ilean` and environment digests, toolchain hash). A change that alters the output
///    misses the rows (fail closed); one that keeps the output does not change what a row attests.
///    Lean spec gates linked into the CLI through the C ABI (`PolicyGates.lean`) are hashed
///    whole: their Rust declarations carry no behaviour.
/// 3. **Re-checked on use:** checks run again on every attach and never read from authority
///    (source gate and hygiene, snapshot binding, row and cone MAC verification, freshness).
///    A change applies at once and needs no invalidation.
/// 4. **Reviewed tripwire:** every other crate function a boundary item calls directly is pinned
///    by name and text digest in `verifier_boundary_direct_callees_are_reviewed`. Editing one,
///    or calling a new helper from a boundary item, fails that test until the author classifies
///    the change: move the helper into the boundary (1), bump this version, or re-pin it as
///    non-semantic. Helpers two or more calls deep are covered by (2) or (3), or by this review
///    when their callers are edited; a deep helper that decides acceptance belongs in the
///    boundary.
pub(crate) const AUTHORITY_SEMANTICS_VERSION: u32 = 1;

/// C04-07: the Rust verifier-acceptance boundary, hashed into [`zygote_verifier_digest`]. Each
/// entry is a source file (path relative to `src/`, its text embedded at build time) and the
/// items in it that decide whether a module is accepted or what an authority row attests: reply
/// and exit acceptance, the worker arguments and environment, the policy hook, the authority
/// recorder and lookups, the replay / environment digests and the worker compile recipe. An item
/// is its text from the header (`fn name`, `const NAME`, `impl Type`) through its closing `}` or
/// `;`, so edits elsewhere in these files, and every other file, keep authority. An item that
/// no longer resolves to exactly one item hashes its whole file (fail closed);
/// `verifier_rust_boundary_is_pinned` fails on it.
pub(crate) const VERIFIER_RUST_BOUNDARY: &[(&str, &str, &[&str])] = &[
    (
        "zygote/audit.rs",
        include_str!("audit.rs"),
        &[
            "const PINNED_FFI_PACKAGES",
            "fn hardcoded_pinned_ffi_allow_args",
            "fn pinned_ffi_allow_args",
            "fn record_snapshot_modules_in_store",
            "fn snapshot_module_authority_identity",
            "fn snapshot_authority_recorder",
            "const KERNEL_AUDIT_CLEARED_ALLOW_ENVS",
            "fn check_module_diagnostics",
            "fn check_replay_diagnostics",
            "fn parse_module_kernel_audit_reply",
            "fn parse_audit_modules_reply",
            "fn replay_and_audit_on_bound_snapshot",
            "fn compute_module_audit_policy_digest",
            "fn kernel_replay_modules_exec_pinned",
            "fn audit_compiled_module_batch_exec_pinned_inner",
            "fn classify_audit_attempt",
            "fn audit_child_failure_is_resource",
            "fn replay_slice_incompatibility",
            "fn kernel_reader_command",
            "fn project_ffi_allow_args",
            "fn ensure_bound_audit_closure",
            "fn snapshot_parent_search_path",
            "fn build_replay_closure_batches",
            "fn build_auditor_bootstrap_env",
            "fn derive_lean_sysroot_from_bin",
            "fn partition_replay_targets",
            "fn parse_project_ffi_allow",
            "fn snapshot_pinned_dir_raw_fd",
            "fn drive_replay_slices",
            "fn drive_replay_pass",
            "fn attempt_outcome",
            "fn climb_slice_ladder",
            "fn ensure_live_closure_unchanged",
            "fn materialize_bound_audit_closure",
            // C05 selection extraction: which modules get rows, and from which pass.
            "fn audit_compiled_modules_with_zygote_snapshot",
            "fn replay_and_audit_modules_with_zygote_snapshot",
            "fn kernel_replay_modules_with_zygote",
            "impl SnapshotRecordPlan",
            "impl SnapshotAuthority",
            "fn ensure_live_closure_matches_snapshot",
        ],
    ),
    (
        "zygote/spine.rs",
        include_str!("spine.rs"),
        &[
            "const VERDICT_OK",
            "const VERDICT_REFUSED",
            "fn classify_spine_output",
            "impl SpineServer / fn start",
            "impl SpineServer / fn child_status",
            "impl SpineForks / fn replay",
            "impl SpineForks / fn confirm",
            "impl SpineForks / fn wait_exit",
            "impl SpineRouting / fn replay",
        ],
    ),
    (
        "zygote/dispatch.rs",
        include_str!("dispatch.rs"),
        &[
            "impl CowAuditPolicy",
            "fn plan_pool_gate_authority",
            "fn gate_cow_pool_worktree_sources",
            // C05 selection extraction: pool-gate rows, audit rows only under the ambient policy.
            "fn audit_cow_pool_closure_oleans",
            "fn pool_gate_recorded_audits",
        ],
    ),
    (
        "zygote/worker.rs",
        include_str!("worker.rs"),
        &[
            "fn zygote_compile_env",
            "fn compile_embedded_zygote_modules",
            "fn is_runtime_panic_text",
            "fn mark_runtime_panic",
            "fn zygote_compile_command",
            "fn write_zygote_scratch_sources",
        ],
    ),
    (
        "module_builder/freshness.rs",
        include_str!("../module_builder/freshness.rs"),
        &[
            "fn compute_replayed_olean_ilean_digest",
            "fn replayed_olean_ilean_specs",
            "fn compose_replayed_olean_ilean_digest",
            "fn transitive_env_digest",
            // Director review of `77bd468`: the lookup helpers that verify stored authority.
            "impl ReplayLookupBatchCache / fn new_with_extra_root_lib",
            "impl ReplayLookupBatchCache / fn set_batch_read_only",
            "impl ReplayLookupBatchCache / fn compute_env_digest_and_root",
            "impl ReplayLookupBatchCache / fn capture_verified_closure_authority",
            "impl ReplayLookupBatchCache / fn verify_fast_store_authority",
            "impl ReplayLookupBatchCache / fn verified_dep_digest",
            "impl ReplayLookupBatchCache / fn is_root_module_olean",
            "impl ReplayLookupBatchCache / fn verify_replayed_in_store_authority",
            "impl ReplayLookupBatchCache / fn verify_audited_in_store_authority",
            "impl ReplayLookupBatchCache / fn disallowed_roots",
            "impl ReplayLookupBatchCache / fn resolve_module_olean",
            "impl ReplayLookupBatchCache / fn closure_memo_is_fresh",
            "impl ReplayLookupBatchCache / fn ensure_node_closure",
            "impl ReplayLookupBatchCache / fn is_root_olean",
            "impl ReplayLookupBatchCache / fn refresh_replay_hmac_key",
            "fn compute_env_digest_with_binds_policy",
            "fn is_replayed_in_store_with_binds_policy",
            "fn is_audited_in_store_with_binds_policy",
            "fn project_disallowed_replay_store_roots",
        ],
    ),
    (
        "db.rs",
        include_str!("../db.rs"),
        &[
            "fn has_authority_row_with_key",
            "fn has_kernel_replayed_olean_with_key",
            "fn has_kernel_audited_olean_with_key",
            "fn has_verified_import_cone",
            "fn record_kernel_replayed_olean",
            "fn record_kernel_audited_olean",
            "fn install_authority_rows",
            "fn import_attested_replayed_oleans",
        ],
    ),
    (
        "module_builder/host_effects.rs",
        include_str!("../module_builder/host_effects.rs"),
        &[
            "fn scrub_untrusted_env",
            "fn validate_untrusted_sandbox_search_paths",
            "impl ChildCancel",
            "fn run_command_with_timeout_pinned_fd_observed",
            // C05 selection extraction: whether a pool-gate module needs a policy audit.
            "fn imported_module_needs_policy_audit",
            // C05 (Director review of `77bd468`): the native scheduler's audit chunks. Which
            // failures may be bisected or retried, and which modules of a chunk pass.
            "fn run_audit_chunk_subprocess_inner",
            "fn parse_worker_audit_reply_with_csimp",
            "fn terminal_audit_failure",
            "fn is_terminal_audit_failure",
            "fn record_terminal_chunk",
            "fn take_terminal_single",
            "fn recover_capped_chunk",
            "fn recover_failed_chunk",
            // Which rows a module's accepted pass may record (the five batch-worker constructors),
            // and the batch worker that decides which pass each module had (Director selection
            // probe on `b88e83d`: its call-site arguments are selection decisions).
            "fn snapshot_pass_authority",
            "fn run_audit_or_replay_batch_worker_bound_with_csimp",
        ],
    ),
    (
        "module_builder/dag.rs",
        include_str!("../module_builder/dag.rs"),
        &[
            "fn verifier_path",
            "fn is_verified_toolchain_olean_file",
            "fn read_olean_header_version_and_githash",
            "fn parse_olean_header_version_and_githash",
        ],
    ),
    (
        "splitter.rs",
        include_str!("../splitter.rs"),
        &[
            "const STANDARD_AXIOMS",
            "fn allowed_axioms",
            "fn allowed_axioms_with_extra",
            "fn native_violation_under",
            "fn item_allowed",
            "fn item_kind",
            "fn axiom_allowed_under",
            "fn allow_macro_cmd_enabled",
            "fn glob_match",
            // C05 selection extraction: modules never granted rows.
            "fn hygiene_negative_control_module",
            "fn module_has_allowed_ffi",
        ],
    ),
    ("zygote/budget.rs", include_str!("budget.rs"), &["fn is_strict_standard_axioms_env"]),
    // C05 selection extraction: replay rows a dependency-cone install or a pack import grants.
    (
        "module_builder/dep_cone.rs",
        include_str!("../module_builder/dep_cone.rs"),
        &[
            "fn record_dep_cone_authority",
            // Which cones are verified and which cone owns a module (Director review of
            // `5c45d6c`: ownership is a selection decision).
            "impl DepConeSet",
            "fn dep_cone_set",
            "fn dep_cone_set_for",
        ],
    ),
    ("pack/archive.rs", include_str!("../pack/archive.rs"), &["fn import_pack_replay_authority"]),
    (
        "pack/manifest.rs",
        include_str!("../pack/manifest.rs"),
        &[
            "fn pack_manifest_has_verified_ed25519",
            "fn verify_pack_manifest_ed25519",
            // What the signature covers (verification semantics).
            "fn compute_pack_attestation_digest_with_version",
            "fn decode_hex_fixed",
            "fn hash_lp",
        ],
    ),
    ("trusted_tools.rs", include_str!("../trusted_tools.rs"), &["fn trusted_sys_path"]),
    (
        "zygote/recovery.rs",
        include_str!("recovery.rs"),
        &["const REJECTION_MARKERS", "const ALLOCATION_MARKERS", "fn classify", "impl ChildEnd", "impl OomEvidence", "impl Ladder"],
    ),
    (
        "authority_pack.rs",
        include_str!("../authority_pack.rs"),
        &["fn import_bundle", "fn verify_bundle", "fn check_header", "fn canonical_digest", "fn lp", "fn is_hex64"],
    ),
    (
        "zygote/digest_index.rs",
        include_str!("digest_index.rs"),
        &["fn compute_replayed_olean_ilean_digest_indexed"],
    ),
    (
        "zygote/closure.rs",
        include_str!("closure.rs"),
        &[
            "impl MaterializedClosure / fn binding",
            "impl ClosureSnapshot / fn binding",
            "impl ClosureSnapshot / fn rebind",
            "fn fstatat_dir_sig",
            "impl OleanFileStatSig / fn from_meta",
            "impl OleanFileStatSig / fn ctime_ns",
            "fn dev_records_subsecond_timestamps",
            "fn forced_ts_granularity_ns",
            "fn digest_olean_path_entry_tiered",
            "fn resolve_closure_module",
            "fn resolve_closure_module_with_githash",
            "fn read_file_digest",
            "fn probe_subsecond_ctime",
            "fn olean_companion_paths",
        ],
    ),
    // The Lean spec gates linked into this binary through the C ABI (hygiene item admission,
    // `turbo_spec_verify_hygiene_item_admitted`), hashed whole.
    (
        "../../../lean/TurboLean/PolicyGates.lean",
        include_str!("../../../../lean/TurboLean/PolicyGates.lean"),
        &[VERIFIER_BOUNDARY_WHOLE_FILE],
    ),
];

/// A [`VERIFIER_RUST_BOUNDARY`] header that hashes its file whole (a non-Rust source).
pub(crate) const VERIFIER_BOUNDARY_WHOLE_FILE: &str = "*";

/// The text a [`VERIFIER_RUST_BOUNDARY`] header names: [`rust_item_text`] of `header`, or for a
/// qualified header `outer / inner` (a method whose name its file defines more than once, e.g.
/// `impl SpineForks / fn replay`), the one item `inner` inside the one item `outer`.
pub(crate) fn boundary_item_text<'a>(src: &'a str, header: &str) -> Option<&'a str> {
    match header.split_once(" / ") {
        Some((outer, inner)) => rust_item_text(rust_item_text(src, outer)?, inner),
        None => rust_item_text(src, header),
    }
}

/// The text of the one item of `src` whose header is `header` (followed by `(`, `<`, `:`, ` ` or
/// `{`, never by an identifier character or a quote), through the `}` that closes its body or a
/// `;` at nesting depth 0. Comments, string, raw string and char literals are skipped. `None`
/// when the header occurs other than exactly once or the item does not end.
pub(crate) fn rust_item_text<'a>(src: &'a str, header: &str) -> Option<&'a str> {
    let b = src.as_bytes();
    let ident = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    let mut starts = src.match_indices(header).map(|(i, _)| i).filter(|&i| {
        (i == 0 || !ident(b[i - 1]))
            && b.get(i + header.len()).is_some_and(|c| b"(<: {".contains(c))
    });
    let (start, None) = (starts.next()?, starts.next()) else {
        return None;
    };
    let (mut i, mut depth, mut braced) = (start, 0usize, false);
    while i < b.len() {
        match b[i] {
            b'/' if b.get(i + 1) == Some(&b'/') => {
                i = src[i..].find('\n').map_or(b.len(), |n| i + n);
            }
            b'/' if b.get(i + 1) == Some(&b'*') => {
                let mut nest = 0usize;
                while i < b.len() {
                    if b[i..].starts_with(b"/*") {
                        nest += 1;
                        i += 2;
                    } else if b[i..].starts_with(b"*/") {
                        nest -= 1;
                        i += 2;
                        if nest == 0 {
                            break;
                        }
                    } else {
                        i += 1;
                    }
                }
                continue;
            }
            b'r' if !(i > 0 && ident(b[i - 1]) && !(b[i - 1] == b'b' && (i < 2 || !ident(b[i - 2])))) => {
                let hashes = b[i + 1..].iter().take_while(|&&c| c == b'#').count();
                if b.get(i + 1 + hashes) == Some(&b'"') {
                    let close = format!("\"{}", "#".repeat(hashes));
                    i = src[i + 2 + hashes..].find(&close).map(|n| i + 2 + hashes + n + close.len())?;
                    continue;
                }
            }
            b'"' => {
                i += 1;
                while i < b.len() && b[i] != b'"' {
                    i += if b[i] == b'\\' { 2 } else { 1 };
                }
            }
            b'\'' => {
                if b.get(i + 1) == Some(&b'\\') {
                    i = src.get(i + 3..)?.find('\'').map(|n| i + 3 + n)?;
                } else if let Some(c) = src[i + 1..].chars().next() {
                    if b.get(i + 1 + c.len_utf8()) == Some(&b'\'') {
                        i += 1 + c.len_utf8();
                    }
                }
            }
            b'(' | b'[' | b'{' => {
                braced |= depth == 0 && b[i] == b'{';
                depth += 1;
            }
            b')' | b']' | b'}' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 && braced && b[i] == b'}' {
                    return Some(&src[start..=i]);
                }
            }
            b';' if depth == 0 => return Some(&src[start..=i]),
            _ => {}
        }
        i += 1;
    }
    None
}

/// Digest of `boundary`: each file path, then each header and its item text (or the whole file
/// when the header does not resolve), length-prefixed.
pub(crate) fn verifier_rust_boundary_digest(boundary: &[(&str, &str, &[&str])]) -> String {
    let mut h = blake3::Hasher::new();
    let mut field = |bytes: &[u8]| {
        h.update(&(bytes.len() as u64).to_le_bytes());
        h.update(bytes);
    };
    field(b"turbo-lean-verifier-rust-boundary-v1");
    for (path, src, headers) in boundary {
        field(path.as_bytes());
        for header in *headers {
            field(header.as_bytes());
            let item = (*header != VERIFIER_BOUNDARY_WHOLE_FILE).then(|| boundary_item_text(src, header)).flatten();
            field(item.unwrap_or(src).as_bytes());
        }
    }
    h.finalize().to_hex().to_string()
}

/// [`verifier_rust_boundary_digest`] of this build's [`VERIFIER_RUST_BOUNDARY`].
fn this_build_rust_boundary_digest() -> &'static str {
    static DIGEST: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    DIGEST.get_or_init(|| verifier_rust_boundary_digest(VERIFIER_RUST_BOUNDARY))
}

/// Digest of the verifier: what decides a kernel-replay / audit verdict besides the module bytes,
/// closure and policy that each authority row binds itself. Length-prefixed, it covers
/// [`AUTHORITY_SEMANTICS_VERSION`], [`ZYGOTE_REPLAY_VERSION`], [`ZYGOTE_SCANNER_VERSION`], the
/// Rust acceptance items of [`VERIFIER_RUST_BOUNDARY`], every `ZYGOTE_EMBEDDED_MODULES` entry the worker binary is compiled from (module, path, `.olean`
/// emission, C optimization level and source text, in link order) and the Lean toolchain githash.
/// It replaces the CLI build epoch in replay/audit authority (row MACs, import-cone MACs and
/// portable bundles): a CLI rebuilt from other Rust sources keeps its authority, and any change
/// of these inputs invalidates it (fail closed).
pub(crate) fn zygote_verifier_digest(toolchain_hash: &str) -> String {
    #[cfg(test)]
    if let Some(sources) = VERIFIER_SOURCES_DIGEST_OVERRIDE.with(|o| o.borrow().clone()) {
        return verifier_digest_with_toolchain(&sources, toolchain_hash);
    }
    static SOURCES: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    let sources = SOURCES.get_or_init(|| {
        verifier_sources_digest(
            AUTHORITY_SEMANTICS_VERSION,
            ZYGOTE_REPLAY_VERSION,
            ZYGOTE_SCANNER_VERSION,
            ZYGOTE_EMBEDDED_MODULES,
        )
    });
    verifier_digest_with_toolchain(sources, toolchain_hash)
}

/// [`zygote_verifier_digest`] over explicit inputs.
#[cfg(test)]
pub(crate) fn zygote_verifier_digest_from(
    semantics_version: u32,
    replay_version: u32,
    scanner_version: u32,
    modules: &[EmbeddedZygoteModule],
    toolchain_hash: &str,
) -> String {
    let sources = verifier_sources_digest(semantics_version, replay_version, scanner_version, modules);
    verifier_digest_with_toolchain(&sources, toolchain_hash)
}

fn verifier_sources_digest(
    semantics_version: u32,
    replay_version: u32,
    scanner_version: u32,
    modules: &[EmbeddedZygoteModule],
) -> String {
    verifier_sources_digest_with(
        semantics_version,
        replay_version,
        scanner_version,
        this_build_rust_boundary_digest(),
        modules,
    )
}

/// [`verifier_sources_digest`] over an explicit Rust boundary digest.
pub(super) fn verifier_sources_digest_with(
    semantics_version: u32,
    replay_version: u32,
    scanner_version: u32,
    rust_boundary_digest: &str,
    modules: &[EmbeddedZygoteModule],
) -> String {
    let mut h = blake3::Hasher::new();
    let mut field = |bytes: &[u8]| {
        h.update(&(bytes.len() as u64).to_le_bytes());
        h.update(bytes);
    };
    field(b"turbo-lean-zygote-verifier-sources-v2");
    for v in [semantics_version, replay_version, scanner_version] {
        field(&v.to_le_bytes());
    }
    field(rust_boundary_digest.as_bytes());
    field(&(modules.len() as u64).to_le_bytes());
    for m in modules {
        field(m.module.as_bytes());
        field(m.rel_path.as_bytes());
        field(&[u8::from(m.emit_olean)]);
        field(m.c_opt.as_bytes());
        field(m.src.as_bytes());
    }
    h.finalize().to_hex().to_string()
}

fn verifier_digest_with_toolchain(sources_digest: &str, toolchain_hash: &str) -> String {
    let mut h = blake3::Hasher::new();
    for part in [b"turbo-lean-zygote-verifier-v1".as_slice(), sources_digest.as_bytes(), toolchain_hash.as_bytes()] {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part);
    }
    h.finalize().to_hex().to_string()
}

#[cfg(test)]
thread_local! {
    /// Test-only stand-in for this build's verifier sources digest, so one test process can play
    /// several builds with the same or a different verifier.
    static VERIFIER_SOURCES_DIGEST_OVERRIDE: std::cell::RefCell<Option<String>> =
        const { std::cell::RefCell::new(None) };
}

/// Runs `f` as a build whose verifier is built from `modules` under the given versions
/// (`(semantics, replay, scanner)`): this thread's [`zygote_verifier_digest`] follows them.
#[cfg(test)]
pub(crate) fn with_simulated_verifier<R>(
    versions: (u32, u32, u32),
    modules: &[EmbeddedZygoteModule],
    f: impl FnOnce() -> R,
) -> R {
    let sources = verifier_sources_digest(versions.0, versions.1, versions.2, modules);
    let prev = VERIFIER_SOURCES_DIGEST_OVERRIDE.with(|o| o.replace(Some(sources)));
    struct Restore(Option<String>);
    impl Drop for Restore {
        fn drop(&mut self) {
            let prev = self.0.take();
            VERIFIER_SOURCES_DIGEST_OVERRIDE.with(|o| *o.borrow_mut() = prev);
        }
    }
    let _restore = Restore(prev);
    f()
}

/// The (semantics, replay, scanner) versions of this build.
#[cfg(test)]
pub(crate) const VERIFIER_VERSIONS: (u32, u32, u32) =
    (AUTHORITY_SEMANTICS_VERSION, ZYGOTE_REPLAY_VERSION, ZYGOTE_SCANNER_VERSION);

/// This build's embedded verifier modules with `suffix` appended to the source of module `idx`.
#[cfg(test)]
pub(crate) fn verifier_modules_with_edit(idx: usize, suffix: &str) -> Vec<EmbeddedZygoteModule> {
    let mut mods = ZYGOTE_EMBEDDED_MODULES.to_vec();
    mods[idx].src = Box::leak(format!("{}{suffix}", mods[idx].src).into_boxed_str());
    mods
}

/// A Rust verifier boundary: `(path, source, item headers)` per file.
#[cfg(test)]
pub(crate) type RustBoundary = Vec<(&'static str, &'static str, &'static [&'static str])>;

/// Runs `f` as a build whose Rust verifier boundary is `boundary` (embedded modules and versions
/// as built): this thread's [`zygote_verifier_digest`] follows it.
#[cfg(test)]
pub(crate) fn with_simulated_rust_boundary<R>(boundary: &[(&str, &str, &[&str])], f: impl FnOnce() -> R) -> R {
    let (s, r, c) = VERIFIER_VERSIONS;
    let sources =
        verifier_sources_digest_with(s, r, c, &verifier_rust_boundary_digest(boundary), ZYGOTE_EMBEDDED_MODULES);
    let prev = VERIFIER_SOURCES_DIGEST_OVERRIDE.with(|o| o.replace(Some(sources)));
    struct Restore(Option<String>);
    impl Drop for Restore {
        fn drop(&mut self) {
            let prev = self.0.take();
            VERIFIER_SOURCES_DIGEST_OVERRIDE.with(|o| *o.borrow_mut() = prev);
        }
    }
    let _restore = Restore(prev);
    f()
}

/// This build's boundary with a comment added inside item `header` of file `file_idx`, just
/// before its closing `}` or `;` (a whole-file entry gets a trailing Lean comment).
#[cfg(test)]
pub(crate) fn verifier_boundary_with_item_edit(file_idx: usize, header: &str) -> RustBoundary {
    let mut b = VERIFIER_RUST_BOUNDARY.to_vec();
    let src = b[file_idx].1;
    let edited = if header == VERIFIER_BOUNDARY_WHOLE_FILE {
        format!("{src}\n-- mutated\n")
    } else {
        let item = boundary_item_text(src, header).expect("boundary header resolves");
        let at = item.as_ptr() as usize - src.as_ptr() as usize + item.len() - 1;
        format!("{}\n// mutated\n{}", &src[..at], &src[at..])
    };
    b[file_idx].1 = Box::leak(edited.into_boxed_str());
    b
}

/// This build's boundary with every Rust file edited outside all of its items (a leading and a
/// trailing comment): what an unrelated change to a boundary file looks like.
#[cfg(test)]
pub(crate) fn verifier_boundary_with_outside_edits() -> RustBoundary {
    let mut b = VERIFIER_RUST_BOUNDARY.to_vec();
    for entry in b.iter_mut().filter(|(p, _, _)| p.ends_with(".rs")) {
        entry.1 = Box::leak(format!("// unrelated edit\n{}\n// unrelated edit\n", entry.1).into_boxed_str());
    }
    b
}

struct LeanNativeCoreWorkerHandle {
    bin_path: PathBuf,
    bin_digest: String,
    child: std::process::Child,
    stdin: std::process::ChildStdin,
    stdout: std::io::BufReader<std::process::ChildStdout>,
}

impl Drop for LeanNativeCoreWorkerHandle {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

static LEAN_NATIVE_CORE_WORKER: std::sync::OnceLock<
    std::sync::Mutex<Option<LeanNativeCoreWorkerHandle>>,
> = std::sync::OnceLock::new();

fn fail_closed_lean_native_worker_response(
    method: &str,
    reason: &str,
    bin_digest: Option<&str>,
    fallback: bool,
    ok: bool,
) -> serde_json::Value {
    let result = serde_json::json!({
        "status": if fallback { "unavailable" } else { "error" },
        "method": method,
        "certified": false,
        "verified": false,
        "allPassed": false,
        "lean_native_certified": false,
        "lean_native_core_bin_digest": bin_digest,
        "overallAssurance": "FallbackUnverified",
        "fallback": fallback,
        "falsePositives": 1,
        "certification": "unavailable",
        "reason": reason
    });
    let mut top = serde_json::json!({
        "id": 1,
        "ok": ok,
        "fallback": fallback,
        "result": result
    });
    if !ok {
        if let Some(obj) = top.as_object_mut() {
            obj.insert("error".to_string(), serde_json::json!(reason));
        }
    }
    top
}

fn spawn_lean_native_core_worker(
    bin_path: &Path,
    bin_digest: &str,
) -> Result<LeanNativeCoreWorkerHandle> {
    let mut cmd = Command::new(bin_path);
    cmd.arg("worker")
        .env("LEAN_NATIVE_TELEMETRY", "off")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::null());
    let mut child = cmd.spawn().with_context(|| {
        format!(
            "Failed to spawn external lean-native-core worker: {}",
            bin_path.display()
        )
    })?;
    let stdin = child
        .stdin
        .take()
        .ok_or_else(|| anyhow::anyhow!("lean-native-core worker missing piped stdin"))?;
    let stdout = child
        .stdout
        .take()
        .ok_or_else(|| anyhow::anyhow!("lean-native-core worker missing piped stdout"))?;
    Ok(LeanNativeCoreWorkerHandle {
        bin_path: bin_path.to_path_buf(),
        bin_digest: bin_digest.to_string(),
        child,
        stdin,
        stdout: std::io::BufReader::new(stdout),
    })
}

/// Check whether `path` is a readable, executable regular file (`0o111` on Unix),
/// using `fstat` on the opened descriptor so unreadable `0000`-mode files or
/// non-executable regular files never shadow later `PATH` entries or pass validation.
pub fn is_executable_regular_file(path: &Path) -> bool {
    let Ok(file) = fs::File::open(path) else {
        return false;
    };
    let Ok(meta) = file.metadata() else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if (meta.permissions().mode() & 0o111) == 0 {
            return false;
        }
    }
    true
}

/// Compute the BLAKE3 hex digest of an external executable binary file unconditionally
/// from a single opened file descriptor (`File::open` + `fstat` + `read_to_end`), with
/// zero pathname re-resolution (`canonicalize`) and zero stat-cache lookup.
pub(crate) fn hash_binary_file_uncached(path: &Path) -> Result<String> {
    use std::io::Read;
    let mut file = fs::File::open(path)
        .with_context(|| format!("Failed to open external verifier binary {}", path.display()))?;
    let meta = file
        .metadata()
        .with_context(|| format!("Failed to fstat external verifier binary {}", path.display()))?;
    anyhow::ensure!(
        meta.is_file(),
        "External verifier binary is not a regular file: {}",
        path.display()
    );
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        anyhow::ensure!(
            (meta.permissions().mode() & 0o111) != 0,
            "External verifier binary is not executable (missing 0o111 mode): {}",
            path.display()
        );
    }
    let mut bytes = Vec::with_capacity(meta.len() as usize);
    file.read_to_end(&mut bytes)
        .with_context(|| format!("Failed to read external verifier binary {}", path.display()))?;
    Ok(blake3::hash(&bytes).to_hex().to_string())
}

/// Compute the BLAKE3 hex digest of an external executable binary file (e.g. `LEAN_NATIVE_CORE_BIN`)
/// from a single opened file descriptor (`File::open` + `fstat`), enforcing a 2-second racy-stat guard.
pub fn hash_binary_file(path: &Path) -> Result<String> {
    use std::collections::HashMap;
    use std::io::Read;
    use std::sync::{Mutex, OnceLock};
    use std::time::{SystemTime, UNIX_EPOCH};

    const RACY_GUARD_SECS: i64 = 2;

    #[derive(Hash, PartialEq, Eq)]
    struct BinStatKey {
        len: u64,
        mtime_secs: i64,
        mtime_nanos: i64,
        ctime_secs: i64,
        ctime_nanos: i64,
        dev: u64,
        ino: u64,
    }

    static CACHE: OnceLock<Mutex<HashMap<BinStatKey, String>>> = OnceLock::new();

    let mut file = fs::File::open(path)
        .with_context(|| format!("Failed to open external verifier binary {}", path.display()))?;
    let meta = file
        .metadata()
        .with_context(|| format!("Failed to fstat external verifier binary {}", path.display()))?;
    anyhow::ensure!(
        meta.is_file(),
        "External verifier binary is not a regular file: {}",
        path.display()
    );
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        anyhow::ensure!(
            (meta.permissions().mode() & 0o111) != 0,
            "External verifier binary is not executable (missing 0o111 mode): {}",
            path.display()
        );
    }
    #[cfg(unix)]
    let (dev, ino, mtime_secs, mtime_nanos, ctime_secs, ctime_nanos) = {
        use std::os::unix::fs::MetadataExt;
        (
            meta.dev(),
            meta.ino(),
            meta.mtime(),
            meta.mtime_nsec(),
            meta.ctime(),
            meta.ctime_nsec(),
        )
    };
    #[cfg(not(unix))]
    let (dev, ino, mtime_secs, mtime_nanos, ctime_secs, ctime_nanos) = {
        let (ms, mn) = meta
            .modified()
            .ok()
            .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
            .map(|d| (d.as_secs() as i64, d.subsec_nanos() as i64))
            .unwrap_or((0, 0));
        (0u64, 0u64, ms, mn, ms, mn)
    };

    let now_secs = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .ok()
        .map(|d| d.as_secs() as i64);
    let cache_eligible = cfg!(unix)
        && now_secs.is_some_and(|now| {
            now >= mtime_secs.saturating_add(RACY_GUARD_SECS)
                && now >= ctime_secs.saturating_add(RACY_GUARD_SECS)
        });

    let key = BinStatKey {
        len: meta.len(),
        mtime_secs,
        mtime_nanos,
        ctime_secs,
        ctime_nanos,
        dev,
        ino,
    };
    let cache = CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if cache_eligible {
        if let Some(hit) = cache.lock().unwrap_or_else(|e| e.into_inner()).get(&key) {
            return Ok(hit.clone());
        }
    }
    let mut bytes = Vec::with_capacity(meta.len() as usize);
    file.read_to_end(&mut bytes)
        .with_context(|| format!("Failed to read external verifier binary {}", path.display()))?;
    let digest = blake3::hash(&bytes).to_hex().to_string();
    if cache_eligible {
        cache
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert(key, digest.clone());
    }
    Ok(digest)
}

pub(crate) fn resolve_optional_lean_native_core_bin_from(
    explicit_bin: Option<&std::ffi::OsStr>,
    search_path: Option<&std::ffi::OsStr>,
) -> Option<PathBuf> {
    if let Some(raw_os) = explicit_bin {
        let trimmed = raw_os.to_string_lossy();
        let trimmed = trimmed.trim();
        if !trimmed.is_empty() {
            let candidate = PathBuf::from(trimmed);
            return is_executable_regular_file(&candidate).then_some(candidate);
        }
    }
    if let Some(path_os) = search_path {
        for dir in std::env::split_paths(path_os) {
            let candidate = dir.join("lean-native-core");
            if is_executable_regular_file(&candidate) {
                return Some(candidate);
            }
        }
    }
    None
}

pub(crate) fn resolve_lean_native_core_bin_from(
    explicit_bin: Option<&std::ffi::OsStr>,
    search_path: Option<&std::ffi::OsStr>,
) -> Result<PathBuf> {
    if let Some(raw_os) = explicit_bin {
        let trimmed = raw_os.to_string_lossy();
        let trimmed = trimmed.trim();
        if !trimmed.is_empty() {
            let candidate = PathBuf::from(trimmed);
            anyhow::ensure!(
                is_executable_regular_file(&candidate),
                "lean_native_unavailable: LEAN_NATIVE_CORE_BIN points to missing or non-executable file: {}",
                candidate.display()
            );
            return Ok(candidate);
        }
    }
    if let Some(path_os) = search_path {
        for dir in std::env::split_paths(path_os) {
            let candidate = dir.join("lean-native-core");
            if is_executable_regular_file(&candidate) {
                return Ok(candidate);
            }
        }
    }
    anyhow::bail!(
        "lean_native_unavailable: unable to locate executable lean-native-core binary (set LEAN_NATIVE_CORE_BIN or add it to PATH)"
    )
}

pub fn resolve_optional_lean_native_core_bin() -> Option<PathBuf> {
    resolve_optional_lean_native_core_bin_from(
        std::env::var_os("LEAN_NATIVE_CORE_BIN").as_deref(),
        std::env::var_os("PATH").as_deref(),
    )
}

#[allow(dead_code)]
pub fn resolve_lean_native_core_bin() -> Result<PathBuf> {
    resolve_lean_native_core_bin_from(
        std::env::var_os("LEAN_NATIVE_CORE_BIN").as_deref(),
        std::env::var_os("PATH").as_deref(),
    )
}

#[cfg(test)]
pub(crate) fn lock_lean_native_test_env() -> (
    std::sync::MutexGuard<'static, ()>,
    std::sync::MutexGuard<'static, ()>,
    std::sync::MutexGuard<'static, ()>,
) {
    let g1 = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let g2 = crate::module_builder::BWRAP_TEST_ENV_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let g3 = crate::zygote::tests::LNC_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    (g1, g2, g3)
}

fn send_external_lean_native_worker_rpc(
    bin_path: &Path,
    bin_digest: &str,
    req_line: &str,
) -> Result<serde_json::Value> {
    let lock = LEAN_NATIVE_CORE_WORKER.get_or_init(|| std::sync::Mutex::new(None));
    let mut slot = lock.lock().unwrap_or_else(|e| e.into_inner());
    let needs_spawn = match slot.as_mut() {
        Some(h) => {
            h.bin_path != bin_path
                || h.bin_digest != bin_digest
                || h.child.try_wait().ok().flatten().is_some()
        }
        None => true,
    };
    if needs_spawn {
        *slot = None;
        let pre_spawn = hash_binary_file_uncached(bin_path)?;
        if pre_spawn != bin_digest {
            anyhow::bail!("lean-native-core binary digest changed before worker spawn");
        }
        *slot = Some(spawn_lean_native_core_worker(bin_path, bin_digest)?);
        let post_spawn = hash_binary_file_uncached(bin_path);
        if !post_spawn.is_ok_and(|d| d == bin_digest) {
            *slot = None;
            anyhow::bail!("lean-native-core binary digest changed during worker spawn");
        }
    }
    let handle = slot
        .as_mut()
        .ok_or_else(|| anyhow::anyhow!("lean-native-core worker unavailable"))?;
    let write_res = handle
        .stdin
        .write_all(req_line.as_bytes())
        .and_then(|()| handle.stdin.write_all(b"\n"))
        .and_then(|()| handle.stdin.flush());
    if let Err(e) = write_res {
        *slot = None;
        return Err(anyhow::anyhow!(
            "Failed writing request to lean-native-core worker: {e}"
        ));
    }
    let mut resp_line = String::new();
    match handle.stdout.read_line(&mut resp_line) {
        Ok(0) => {
            *slot = None;
            anyhow::bail!("lean-native-core worker exited without replying (EOF)");
        }
        Ok(_) => {}
        Err(e) => {
            *slot = None;
            return Err(anyhow::anyhow!(
                "Failed reading reply from lean-native-core worker: {e}"
            ));
        }
    }
    let parsed: serde_json::Value = match serde_json::from_str(resp_line.trim()) {
        Ok(v) => v,
        Err(e) => {
            *slot = None;
            return Err(anyhow::anyhow!(
                "Invalid JSON reply from lean-native-core worker: {e}"
            ));
        }
    };
    let Some(ok_flag) = parsed.get("ok").and_then(|v| v.as_bool()) else {
        *slot = None;
        anyhow::bail!("Malformed JSON-RPC reply from lean-native-core worker: missing bool `ok`");
    };
    if ok_flag && !parsed.get("result").is_some_and(|v| v.is_object()) {
        *slot = None;
        anyhow::bail!(
            "Malformed JSON-RPC reply from lean-native-core worker: `ok: true` requires object `result`"
        );
    }
    Ok(parsed)
}

/// Probe and verify that an optional external `lean-native-core` binary is executable,
/// responds cleanly to a live `worker` JSONL `ping` RPC (`ok: true, result.status == "pong"`),
/// and preserves an unchanged uncached FD BLAKE3 digest across the probe.
pub(crate) fn verify_external_lean_native_core_live() -> std::result::Result<String, &'static str> {
    let explicit_bin = std::env::var("LEAN_NATIVE_CORE_BIN")
        .ok()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty());
    if explicit_bin
        .as_deref()
        .is_some_and(|s| !is_executable_regular_file(Path::new(s)))
    {
        return Err("lean_native_unavailable");
    }
    let Some(bin_path) = resolve_optional_lean_native_core_bin() else {
        return Err("lean_native_unavailable");
    };
    let pre_digest =
        hash_binary_file_uncached(&bin_path).map_err(|_| "lean_native_bin_hash_failed")?;
    let resp = send_external_lean_native_worker_rpc(
        &bin_path,
        &pre_digest,
        r#"{"id":1,"method":"ping"}"#,
    )
    .map_err(|_| "lean_native_worker_failed")?;
    let pong_ok = resp.get("ok").and_then(|v| v.as_bool()) == Some(true)
        && resp
            .get("result")
            .and_then(|r| r.get("status"))
            .and_then(|v| v.as_str())
            == Some("pong");
    if !pong_ok {
        if let Some(lock) = LEAN_NATIVE_CORE_WORKER.get() {
            *lock.lock().unwrap_or_else(|e| e.into_inner()) = None;
        }
        return Err("lean_native_worker_failed");
    }
    let post_digest =
        hash_binary_file_uncached(&bin_path).map_err(|_| "lean_native_bin_hash_failed")?;
    if post_digest != pre_digest {
        if let Some(lock) = LEAN_NATIVE_CORE_WORKER.get() {
            *lock.lock().unwrap_or_else(|e| e.into_inner()) = None;
        }
        return Err("lean_native_bin_digest_changed");
    }
    Ok(pre_digest)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum LnirWireParseError {
    InvalidWire,
    MalformedDeclWire,
    UnsupportedAssuranceLevelDecl,
}

impl LnirWireParseError {
    fn as_error_code(&self) -> &'static str {
        match self {
            Self::InvalidWire => "invalid_lnir_wire",
            Self::MalformedDeclWire => "malformed_lnir_wire",
            Self::UnsupportedAssuranceLevelDecl => "unsupported_assurance_level_decl",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ParsedLnirWire {
    /// Canonical wire string ready to send to `<lean-native-core> worker`
    /// (unwrapped from JSON `{"wire": "..."}` when wrapped).
    pub canonical_wire: String,
    /// Decoded module name (from `LNIR_WIRE_V1|<hex_mod>|...` or known short name).
    pub module_name: Option<String>,
    /// Decoded declaration names from `LNIR_WIRE_V1` (empty for short aliases).
    pub decl_names: Vec<String>,
    /// True when the wire is an explicit `LNIR_WIRE_V1|...` module payload.
    pub is_custom_wire: bool,
}

/// Structural parser and normalizer for `LNIR_WIRE_V1` wire strings matching
/// `LeanNative/IR/Codec.lean`'s exact token grammar and `Worker.lean`'s `A_L0` rejection
/// (`unsupported_assurance_level_decl`). Unwraps JSON-wrapped `{"wire": "LNIR_WIRE_V1|..."}`
/// strings to their canonical inner `LNIR_WIRE_V1|...` string and extracts module/decl provenance.
pub(crate) fn parse_and_normalize_lnir_wire_str(
    s: &str,
) -> std::result::Result<ParsedLnirWire, LnirWireParseError> {
    let trimmed = s.trim();
    match trimmed {
        "canonical" | "LeanNative.Benchmarks.Canonical" => {
            return Ok(ParsedLnirWire {
                canonical_wire: trimmed.to_string(),
                module_name: Some("LeanNative.Benchmarks.Canonical".to_string()),
                decl_names: Vec::new(),
                is_custom_wire: false,
            });
        }
        "fastcheck" | "LeanNative.FastCheck.Sample" => {
            return Ok(ParsedLnirWire {
                canonical_wire: trimmed.to_string(),
                module_name: Some("LeanNative.FastCheck.Sample".to_string()),
                decl_names: Vec::new(),
                is_custom_wire: false,
            });
        }
        _ => {}
    }
    if trimmed.starts_with('{') {
        let Ok(serde_json::Value::Object(obj)) = serde_json::from_str::<serde_json::Value>(trimmed)
        else {
            return Err(LnirWireParseError::InvalidWire);
        };
        let Some(inner) = obj.get("wire").and_then(|v| v.as_str()) else {
            return Err(LnirWireParseError::InvalidWire);
        };
        return parse_lnir_wire_v1_tokens(inner);
    }
    parse_lnir_wire_v1_tokens(trimmed)
}

/// Structural validator for `LNIR_WIRE_V1` wire strings matching `LeanNative/IR/Codec.lean`'s
/// exact token grammar so malformed wire payloads fail closed BEFORE reaching any external
/// `lean-native-core` binary (including older binaries that silently fell back to canonical).
#[cfg(test)]
pub(crate) fn is_valid_lnir_wire_str(s: &str) -> bool {
    parse_and_normalize_lnir_wire_str(s).is_ok()
}

fn parse_lnir_wire_v1_tokens(
    raw: &str,
) -> std::result::Result<ParsedLnirWire, LnirWireParseError> {
    struct Cursor<'a> {
        toks: Vec<&'a str>,
        pos: usize,
        saw_unsupported_assurance: bool,
    }
    impl<'a> Cursor<'a> {
        fn next(&mut self) -> Option<&'a str> {
            let t = *self.toks.get(self.pos)?;
            self.pos += 1;
            Some(t)
        }
        fn peek(&self) -> Option<&'a str> {
            self.toks.get(self.pos).copied()
        }
        fn nat(&mut self) -> Option<usize> {
            let t = self.next()?;
            if t.is_empty() || !t.bytes().all(|b| b.is_ascii_digit()) {
                return None;
            }
            t.parse::<usize>().ok()
        }
        fn u64_tok(&mut self) -> Option<u64> {
            let t = self.next()?;
            if t.is_empty() || !t.bytes().all(|b| b.is_ascii_digit()) {
                return None;
            }
            // Codec.lean's `decodeU64` accepts any Nat and truncates mod 2^64.
            t.parse::<u128>().ok().map(|n| n as u64)
        }
        fn bool_tok(&mut self) -> Option<bool> {
            match self.next()? {
                "0" => Some(false),
                "1" => Some(true),
                _ => None,
            }
        }
        fn hex_str(&mut self) -> Option<String> {
            let t = self.next()?;
            if t == "_" {
                return Some(String::new());
            }
            let bytes = t.as_bytes();
            if bytes.is_empty() || bytes.len() % 2 != 0 {
                return None;
            }
            let mut decoded = Vec::with_capacity(bytes.len() / 2);
            for pair in bytes.chunks_exact(2) {
                let hi = (pair[0] as char).to_digit(16)?;
                let lo = (pair[1] as char).to_digit(16)?;
                decoded.push(((hi << 4) | lo) as u8);
            }
            String::from_utf8(decoded).ok()
        }
        fn nat_list(&mut self) -> Option<()> {
            let n = self.nat()?;
            if n > self.toks.len().saturating_sub(self.pos) {
                return None;
            }
            for _ in 0..n {
                self.nat()?;
            }
            Some(())
        }
        fn ty(&mut self, depth: usize) -> Option<()> {
            if depth == 0 {
                return None;
            }
            match self.next()? {
                "T_i1" | "T_i8" | "T_i16" | "T_i32" | "T_i64" | "T_usize" | "T_u256"
                | "T_i256" | "T_f16" | "T_f32" | "T_f64" | "T_objPtr" | "T_taggedPtr"
                | "T_storageMap" | "T_unit" | "T_nat" => Some(()),
                "T_sarray" | "T_rawPtr" => self.ty(depth - 1),
                "T_tuple" => {
                    let count = self.nat()?;
                    if count > self.toks.len().saturating_sub(self.pos) {
                        return None;
                    }
                    for _ in 0..count {
                        self.ty(depth - 1)?;
                    }
                    Some(())
                }
                _ => None,
            }
        }
        fn scalar(&mut self, depth: usize) -> Option<()> {
            if depth == 0 {
                return None;
            }
            match self.next()? {
                "S_u64" => {
                    self.u64_tok()?;
                    Some(())
                }
                "S_bool" => {
                    self.bool_tok()?;
                    Some(())
                }
                "S_var" => {
                    self.nat()?;
                    Some(())
                }
                "S_bin" => {
                    match self.next()? {
                        "B_add" | "B_sub" | "B_mul" | "B_div" | "B_mod" | "B_bitAnd"
                        | "B_bitOr" | "B_bitXor" | "B_shl" | "B_shr" | "B_sar" | "B_eq"
                        | "B_lt" | "B_le" | "B_addChecked256" | "B_subChecked256"
                        | "B_mulChecked256" | "B_clmul64" | "B_clmul64Hi" | "B_gf2Affine"
                        | "B_eor3" => {}
                        _ => return None,
                    }
                    self.scalar(depth - 1)?;
                    self.scalar(depth - 1)
                }
                "S_un" => {
                    match self.next()? {
                        "U_not" | "U_neg" | "U_clz256" => {}
                        _ => return None,
                    }
                    self.scalar(depth - 1)
                }
                "S_sel" | "S_fma" => {
                    self.scalar(depth - 1)?;
                    self.scalar(depth - 1)?;
                    self.scalar(depth - 1)
                }
                _ => None,
            }
        }
        fn kernel(&mut self, depth: usize) -> Option<()> {
            match self.next()? {
                "K_msa" => {
                    self.u64_tok()?;
                    self.u64_tok()?;
                    Some(())
                }
                "K_za" | "K_zm" | "K_dot" => Some(()),
                "K_saxpy" => {
                    self.u64_tok()?;
                    Some(())
                }
                "K_st3" => {
                    self.u64_tok()?;
                    self.u64_tok()?;
                    self.u64_tok()?;
                    Some(())
                }
                "K_cust" => {
                    self.nat()?;
                    self.nat_list()?;
                    self.scalar(depth)
                }
                _ => None,
            }
        }
        fn expr(&mut self, depth: usize) -> Option<()> {
            if depth == 0 {
                return None;
            }
            match self.next()? {
                "E_scalar" => self.scalar(depth - 1),
                "E_u256" => {
                    for _ in 0..4 {
                        self.u64_tok()?;
                    }
                    Some(())
                }
                "E_mdd" | "E_mdu" | "E_sstore" => {
                    self.nat()?;
                    self.nat()?;
                    self.nat()?;
                    Some(())
                }
                "E_sload" | "E_projtup" | "E_cgeto" => {
                    self.nat()?;
                    self.nat()?;
                    Some(())
                }
                "E_mktup" => self.nat_list(),
                "E_ctor" => {
                    self.nat()?;
                    self.nat_list()?;
                    self.nat_list()
                }
                "E_cgets" | "E_saget" | "E_rload" => {
                    self.nat()?;
                    self.nat()?;
                    self.ty(depth - 1)
                }
                "E_isexcl" | "E_salen" => {
                    self.nat()?;
                    Some(())
                }
                "E_sadptr" | "E_saexcl" | "E_box" | "E_unbox" => {
                    self.nat()?;
                    self.ty(depth - 1)
                }
                "E_saset" => {
                    self.nat()?;
                    self.nat()?;
                    self.nat()?;
                    self.ty(depth - 1)
                }
                "E_call" => {
                    self.hex_str()?;
                    self.bool_tok()?;
                    self.nat_list()?;
                    self.ty(depth - 1)
                }
                _ => None,
            }
        }
        fn code(&mut self, depth: usize) -> Option<()> {
            if depth == 0 {
                return None;
            }
            match self.next()? {
                "C_let" => {
                    self.nat()?;
                    self.ty(depth - 1)?;
                    self.expr(depth - 1)?;
                    self.code(depth - 1)
                }
                "C_rstore" => {
                    self.nat()?;
                    self.nat()?;
                    self.nat()?;
                    self.ty(depth - 1)?;
                    self.code(depth - 1)
                }
                "C_inc" | "C_dec" => {
                    self.nat()?;
                    self.nat()?;
                    self.code(depth - 1)
                }
                "C_ite" => {
                    self.nat()?;
                    self.code(depth - 1)?;
                    self.code(depth - 1)
                }
                "C_seq" => {
                    for _ in 0..5 {
                        self.nat()?;
                    }
                    self.ty(depth - 1)?;
                    self.code(depth - 1)?;
                    self.code(depth - 1)
                }
                "C_par" => {
                    self.nat()?;
                    self.nat()?;
                    self.nat_list()?;
                    self.ty(depth - 1)?;
                    self.kernel(depth - 1)?;
                    self.code(depth - 1)
                }
                "C_ret" => {
                    self.nat()?;
                    Some(())
                }
                "C_unreach" => Some(()),
                _ => None,
            }
        }
        fn fact(&mut self) -> Option<()> {
            match self.next()? {
                "F_lt" | "F_aln" => {
                    self.nat()?;
                    self.nat()?;
                    Some(())
                }
                "F_add" | "F_sub" | "F_mul" => {
                    self.nat()?;
                    self.nat()?;
                    self.bool_tok()?;
                    self.bool_tok()?;
                    Some(())
                }
                "F_disj" => {
                    for _ in 0..4 {
                        self.nat()?;
                    }
                    Some(())
                }
                "F_excl" => {
                    self.nat()?;
                    Some(())
                }
                _ => None,
            }
        }
        fn decl(&mut self, depth: usize) -> Option<String> {
            if self.next()? != "D_decl" {
                return None;
            }
            let decl_name = self.hex_str()?;
            match self.next()? {
                "A_L0" => {
                    self.saw_unsupported_assurance = true;
                }
                "A_L1" | "A_L2" | "A_L3" | "A_L4" | "A_TEST" => {}
                _ => return None,
            }
            self.bool_tok()?;
            let param_len = self.nat()?;
            if param_len > self.toks.len().saturating_sub(self.pos) {
                return None;
            }
            for _ in 0..param_len {
                self.nat()?;
                self.hex_str()?;
                self.bool_tok()?;
                self.ty(depth)?;
            }
            self.ty(depth)?;
            self.code(depth)?;
            if self.peek() == Some("F_facts") {
                self.next()?;
                let fact_len = self.nat()?;
                if fact_len > self.toks.len().saturating_sub(self.pos) {
                    return None;
                }
                for _ in 0..fact_len {
                    self.fact()?;
                }
            }
            Some(decl_name)
        }
    }

    let mut cur = Cursor {
        toks: raw.split('|').collect(),
        pos: 0,
        saw_unsupported_assurance: false,
    };
    if cur.next() != Some("LNIR_WIRE_V1") {
        return Err(LnirWireParseError::InvalidWire);
    }
    let Some(module_name) = cur.hex_str() else {
        return Err(LnirWireParseError::InvalidWire);
    };
    let Some(decl_count) = cur.nat() else {
        return Err(LnirWireParseError::InvalidWire);
    };
    if decl_count > cur.toks.len().saturating_sub(cur.pos) {
        return Err(LnirWireParseError::InvalidWire);
    }
    let mut decl_names = Vec::with_capacity(decl_count);
    for _ in 0..decl_count {
        let Some(decl_name) = cur.decl(512) else {
            return Err(LnirWireParseError::InvalidWire);
        };
        decl_names.push(decl_name);
    }
    if cur.pos != cur.toks.len() {
        return Err(LnirWireParseError::InvalidWire);
    }
    if cur.saw_unsupported_assurance {
        return Err(LnirWireParseError::UnsupportedAssuranceLevelDecl);
    }
    Ok(ParsedLnirWire {
        canonical_wire: raw.to_string(),
        module_name: Some(module_name),
        decl_names,
        is_custom_wire: true,
    })
}

fn hex_encode_lnir_token(s: &str) -> String {
    if s.is_empty() {
        return "_".to_string();
    }
    let mut out = String::with_capacity(s.len() * 2);
    for b in s.as_bytes() {
        use std::fmt::Write;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

/// Tag token 1 (`<hex_mod>`) of a custom `LNIR_WIRE_V1|<hex_mod>|...` payload with a
/// deterministic 64-bit BLAKE3 nonce suffix (`<orig_mod>.__tlw_<16hex>`). Because no built-in
/// fallback (`LeanNative.Benchmarks.Canonical` or `LeanNative.FastCheck.Sample`) can predict this
/// nonce, post-RPC verification of `tagged_mod` cryptographically detects silent fallback even when
/// `<orig_mod>` collides with `"LeanNative.Benchmarks.Canonical"` and has identical decl names.
fn tag_custom_lnir_wire_with_nonce(parsed: &ParsedLnirWire) -> Option<(String, String, String)> {
    if !parsed.is_custom_wire {
        return None;
    }
    let orig_mod = parsed.module_name.as_deref()?;
    let mut parts = parsed.canonical_wire.splitn(3, '|');
    let magic = parts.next()?;
    let _old_mod_hex = parts.next()?;
    let rest = parts.next()?;
    if magic != "LNIR_WIRE_V1" {
        return None;
    }
    let digest = blake3::hash(parsed.canonical_wire.as_bytes()).to_hex();
    let nonce_suffix = format!(".__tlw_{}", &digest[..16]);
    let tagged_mod = format!("{orig_mod}{nonce_suffix}");
    let tagged_wire = format!("LNIR_WIRE_V1|{}|{rest}", hex_encode_lnir_token(&tagged_mod));
    Some((tagged_wire, tagged_mod, nonce_suffix))
}

fn validate_and_unwrap_wire_field(
    map: &mut serde_json::Map<String, serde_json::Value>,
    key: &str,
    require_custom_wire: bool,
    tag_module_nonce: bool,
) -> std::result::Result<Option<(ParsedLnirWire, Option<(String, String)>)>, LnirWireParseError> {
    let mut active: Option<(ParsedLnirWire, Option<(String, String)>)> = None;
    let process_val = |v: &mut serde_json::Value| -> std::result::Result<(ParsedLnirWire, Option<(String, String)>), LnirWireParseError> {
        let Some(raw) = v.as_str() else {
            return Err(LnirWireParseError::InvalidWire);
        };
        let parsed = parse_and_normalize_lnir_wire_str(raw)?;
        if require_custom_wire && !parsed.is_custom_wire {
            return Err(LnirWireParseError::MalformedDeclWire);
        }
        if tag_module_nonce {
            if let Some((tagged_wire, tagged_mod, nonce_suffix)) =
                tag_custom_lnir_wire_with_nonce(&parsed)
            {
                *v = serde_json::Value::String(tagged_wire);
                return Ok((parsed, Some((tagged_mod, nonce_suffix))));
            }
        }
        *v = serde_json::Value::String(parsed.canonical_wire.clone());
        Ok((parsed, None))
    };
    if let Some(v) = map.get_mut(key) {
        active = Some(process_val(v)?);
    }
    if let Some(params) = map.get_mut("params").and_then(|v| v.as_object_mut()) {
        if let Some(v) = params.get_mut(key) {
            let p = process_val(v)?;
            if active.is_none() {
                active = Some(p);
            }
        }
    }
    Ok(active)
}

fn decl_array_matches(arr: &[serde_json::Value], expected: &[String]) -> bool {
    if arr.len() != expected.len() {
        return false;
    }
    arr.iter().zip(expected.iter()).all(|(item, exp)| {
        item.get("declName").and_then(|v| v.as_str()) == Some(exp.as_str())
    })
}

fn check_module_report_provenance(
    obj: &serde_json::Value,
    tagged_mod: &str,
    expected_decls: &[String],
) -> bool {
    if obj.get("moduleName").and_then(|v| v.as_str()) != Some(tagged_mod) {
        return false;
    }
    if let Some(total) = obj.get("totalDecls").and_then(|v| v.as_u64()) {
        if total != expected_decls.len() as u64 {
            return false;
        }
    }
    if let Some(decls) = obj.get("decls").and_then(|v| v.as_u64()) {
        if decls != expected_decls.len() as u64 {
            return false;
        }
    }
    for key in ["declSummaries", "declResults", "results"] {
        if let Some(arr) = obj.get(key).and_then(|v| v.as_array()) {
            if !decl_array_matches(arr, expected_decls) {
                return false;
            }
        }
    }
    true
}

fn strip_nonce_suffix_from_response(resp: &mut serde_json::Value, nonce_suffix: &str) {
    let strip_field = |obj: &mut serde_json::Map<String, serde_json::Value>,
                       field: &str,
                       bytes_field: Option<&str>| {
        if let Some(s) = obj.get(field).and_then(|v| v.as_str()) {
            if s.contains(nonce_suffix) {
                let cleaned = s.replace(nonce_suffix, "");
                let new_len = cleaned.len();
                obj.insert(field.to_string(), serde_json::Value::String(cleaned));
                if let Some(bf) = bytes_field {
                    if obj.contains_key(bf) {
                        obj.insert(bf.to_string(), serde_json::json!(new_len));
                    }
                }
            }
        }
    };
    if let Some(res_obj) = resp.get_mut("result").and_then(|v| v.as_object_mut()) {
        strip_field(res_obj, "moduleName", None);
        strip_field(res_obj, "ir", Some("irBytes"));
        strip_field(res_obj, "ptx", Some("ptxBytes"));
        strip_field(res_obj, "metal", Some("metalBytes"));
        strip_field(res_obj, "mlir", Some("mlirBytes"));
        strip_field(res_obj, "stablehlo", Some("stablehloBytes"));
        strip_field(res_obj, "pallas", Some("pallasBytes"));
        if let Some(rep_obj) = res_obj.get_mut("report").and_then(|v| v.as_object_mut()) {
            strip_field(rep_obj, "moduleName", None);
        }
    }
}

fn collect_root_and_params_field<'a>(
    map: &'a serde_json::Map<String, serde_json::Value>,
    key: &str,
) -> Vec<&'a serde_json::Value> {
    let mut vals = Vec::new();
    if let Some(v) = map.get(key) {
        vals.push(v);
    }
    if let Some(params) = map.get("params").and_then(|v| v.as_object()) {
        if let Some(v) = params.get(key) {
            vals.push(v);
        }
    }
    vals
}

fn lookup_root_or_params<'a>(
    map: &'a serde_json::Map<String, serde_json::Value>,
    key: &str,
) -> Option<&'a serde_json::Value> {
    map.get(key)
        .or_else(|| map.get("params").and_then(|v| v.as_object()).and_then(|p| p.get(key)))
}

/// Dispatcher for optional external `lean-native-core` worker methods (`"ping"`, `"validate-tv"`,
/// `"verify-certs"`, `"compile-fastcheck"`, `"eval-cex"`, `"compile-llvm"`, `"compile-ptx"`).
/// Treats `lean-native-core` strictly as an optional external executable binary
/// (`LEAN_NATIVE_CORE_BIN` or `PATH`), spawning and communicating over JSONL-stdio with
/// `<lean-native-core> worker` rather than fabricating certificates. Fails closed whenever
/// the binary is absent, non-executable, fails hashing, crashes, or rejects the request.
/// `"eval-cex"` uses `"decl_wire"`/`"declWire"` for external LNIR worker evaluation (rejecting
/// `"wire"` with `"wire_not_supported_by_method"`), or TurboLean's Lean kernel refutation engine
/// paired with a live external-core verification probe before setting `lean_native_certified: true`.
#[allow(dead_code)]
pub fn query_lean_native_core_worker(
    method: &str,
    extra_fields_json: Option<&str>,
) -> Result<serde_json::Value> {
    let explicit_bin = std::env::var("LEAN_NATIVE_CORE_BIN")
        .ok()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty());
    let custom_unavailable = explicit_bin
        .as_deref()
        .is_some_and(|s| !is_executable_regular_file(Path::new(s)));
    let optional_core_bin = if custom_unavailable {
        None
    } else {
        resolve_optional_lean_native_core_bin()
    };
    let (core_bin_digest, hash_failed) = match optional_core_bin.as_deref() {
        Some(p) => match hash_binary_file(p) {
            Ok(d) => (Some(d), false),
            Err(_) => (None, true),
        },
        None => (None, false),
    };

    let mut parsed_extra = match extra_fields_json {
        Some(raw) => match serde_json::from_str::<serde_json::Value>(raw) {
            Ok(serde_json::Value::Object(map)) => Some(map),
            _ => {
                return Ok(fail_closed_lean_native_worker_response(
                    method,
                    "invalid_request_json",
                    None,
                    false,
                    false,
                ));
            }
        },
        None => None,
    };

    // Strict LNIR wire & `decl_wire`/`declWire` validation, `A_L0` rejection, and JSON-wrapped
    // `{"wire": inner}` unwrapping across BOTH root and `"params"`, mirroring
    // `LeanNative/Driver/Worker.lean` + `LeanNative/IR/Codec.lean`.
    let mut active_wire_meta: Option<(ParsedLnirWire, Option<(String, String)>)> = None;
    let mut active_decl_wire_meta: Option<ParsedLnirWire> = None;
    let mut requested_eval_decl: Option<String> = None;
    if let Some(ref mut map) = parsed_extra {
        let wire_vals = collect_root_and_params_field(map, "wire");
        if !wire_vals.is_empty() {
            if wire_vals.iter().any(|v| !v.is_string()) {
                return Ok(fail_closed_lean_native_worker_response(
                    method,
                    "invalid_lnir_wire",
                    None,
                    false,
                    false,
                ));
            }
            if matches!(method, "ping" | "eval-cex" | "select-target" | "riscv-step-audit") {
                return Ok(fail_closed_lean_native_worker_response(
                    method,
                    "wire_not_supported_by_method",
                    None,
                    false,
                    false,
                ));
            }
            match validate_and_unwrap_wire_field(map, "wire", false, true) {
                Ok(meta) => {
                    active_wire_meta = meta;
                }
                Err(err) => {
                    return Ok(fail_closed_lean_native_worker_response(
                        method,
                        err.as_error_code(),
                        None,
                        false,
                        false,
                    ));
                }
            }
        }
        if method == "eval-cex" {
            requested_eval_decl = lookup_root_or_params(map, "decl")
                .or_else(|| lookup_root_or_params(map, "declName"))
                .and_then(|v| v.as_str())
                .map(|s| s.to_string());
            let parsed_snake = match validate_and_unwrap_wire_field(map, "decl_wire", true, false) {
                Ok(m) => m.map(|(p, _)| p),
                Err(err) => {
                    return Ok(fail_closed_lean_native_worker_response(
                        method,
                        err.as_error_code(),
                        None,
                        false,
                        false,
                    ));
                }
            };
            let parsed_camel = match validate_and_unwrap_wire_field(map, "declWire", true, false) {
                Ok(m) => m.map(|(p, _)| p),
                Err(err) => {
                    return Ok(fail_closed_lean_native_worker_response(
                        method,
                        err.as_error_code(),
                        None,
                        false,
                        false,
                    ));
                }
            };
            active_decl_wire_meta = parsed_snake.or(parsed_camel);
        }
    }
    let eval_cex_has_decl_wire = active_decl_wire_meta.is_some();

    if method == "eval-cex" && !eval_cex_has_decl_wire {
        let mut eval_decl_name = "candidate_witness".to_string();
        let (mut eval_certified, mut eval_reason, mut effective_digest, mut top_fallback) =
            if custom_unavailable {
                (false, Some("lean_native_unavailable"), None, true)
            } else if hash_failed {
                (false, Some("lean_native_bin_hash_failed"), None, true)
            } else if let Some(ref map) = parsed_extra {
                let lhs = lookup_root_or_params(map, "lhs")
                    .or_else(|| lookup_root_or_params(map, "lhs_value"))
                    .and_then(|v| v.as_str());
                let rhs = lookup_root_or_params(map, "rhs")
                    .or_else(|| lookup_root_or_params(map, "rhs_value"))
                    .and_then(|v| v.as_str());
                let stmt = lookup_root_or_params(map, "stmt")
                    .or_else(|| lookup_root_or_params(map, "stmt_src"))
                    .and_then(|v| v.as_str());
                let decl_name = lookup_root_or_params(map, "decl")
                    .or_else(|| lookup_root_or_params(map, "declName"))
                    .and_then(|v| v.as_str())
                    .unwrap_or("candidate_witness");
                let bindings = lookup_root_or_params(map, "bindings").and_then(|v| {
                    if let Some(arr) = v.as_array() {
                        arr.iter()
                            .map(|pair| {
                                let items = pair.as_array()?;
                                Some((
                                    items.first()?.as_str()?.to_string(),
                                    items.get(1)?.as_str()?.to_string(),
                                ))
                            })
                            .collect::<Option<Vec<_>>>()
                    } else if let Some(obj) = v.as_object() {
                        obj.iter()
                            .map(|(k, val)| Some((k.clone(), val.as_str()?.to_string())))
                            .collect::<Option<Vec<_>>>()
                    } else {
                        None
                    }
                });
                let witness_summary = lookup_root_or_params(map, "witness_summary")
                    .and_then(|v| v.as_str());
                if let Some(stmt_src) = stmt {
                    eval_decl_name = decl_name.to_string();
                    let (kc, kr) =
                        crate::fast_check::certify_standalone_statement_witness_via_lean_kernel(
                            decl_name,
                            stmt_src,
                            bindings,
                            witness_summary,
                            lhs,
                            rhs,
                        );
                    (kc, kr, core_bin_digest.clone(), false)
                } else {
                    let r = match (
                        lhs.and_then(crate::fast_check::parse_u64_witness_str),
                        rhs.and_then(crate::fast_check::parse_u64_witness_str),
                    ) {
                        (Some(l), Some(r)) if l == r => Some("lhs_eq_rhs"),
                        (Some(_), Some(_)) => Some("statement_required"),
                        _ => Some("missing_witness"),
                    };
                    (false, r, core_bin_digest.clone(), false)
                }
            } else {
                (false, Some("missing_witness"), core_bin_digest.clone(), false)
            };

        // Never stamp `lean_native_certified: true` or `VerifiedKernelProof` (or trust an
        // explicit `LEAN_NATIVE_CORE_BIN` like `/bin/false`) without a live verified external
        // worker `ping` + uncached pre/post digest check.
        if eval_certified || (explicit_bin.is_some() && !custom_unavailable && !hash_failed) {
            match verify_external_lean_native_core_live() {
                Ok(live_digest) => {
                    effective_digest = Some(live_digest);
                }
                Err(live_err) => {
                    eval_certified = false;
                    eval_reason = Some(live_err);
                    effective_digest = None;
                    top_fallback = true;
                }
            }
        }
        if !eval_certified && effective_digest.is_some() && optional_core_bin.is_none() {
            effective_digest = None;
        }
        return Ok(serde_json::json!({
            "id": 1,
            "ok": true,
            "fallback": top_fallback,
            "result": {
                "declName": eval_decl_name,
                "certified": eval_certified,
                "lean_native_certified": eval_certified,
                "lean_native_core_bin_digest": effective_digest,
                "overallAssurance": if eval_certified { "VerifiedKernelProof" } else { "FallbackUnverified" },
                "fallback": !eval_certified,
                "falsePositives": u8::from(!eval_certified),
                "certification": if eval_certified { "lean_kernel" } else { "unavailable" },
                "reason": eval_reason,
                "theorem": "TurboLean.FastCheckCore.certifyCounterexample_no_false_positive"
            }
        }));
    }

    if custom_unavailable {
        return Ok(fail_closed_lean_native_worker_response(
            method,
            "lean_native_unavailable",
            None,
            true,
            true,
        ));
    }
    if hash_failed {
        return Ok(fail_closed_lean_native_worker_response(
            method,
            "lean_native_bin_hash_failed",
            None,
            true,
            true,
        ));
    }
    let (Some(bin_path), Some(bin_digest)) = (optional_core_bin, core_bin_digest) else {
        return Ok(fail_closed_lean_native_worker_response(
            method,
            "lean_native_unavailable",
            None,
            true,
            true,
        ));
    };

    let mut req_map = serde_json::Map::new();
    req_map.insert("id".to_string(), serde_json::json!(1));
    req_map.insert("method".to_string(), serde_json::json!(method));
    if let Some(map) = parsed_extra {
        for (k, v) in map {
            if k != "id" && k != "method" {
                req_map.insert(k, v);
            }
        }
    }
    let req_line = serde_json::Value::Object(req_map).to_string();

    let mut resp = match send_external_lean_native_worker_rpc(&bin_path, &bin_digest, &req_line) {
        Ok(v) => v,
        Err(_) => {
            return Ok(fail_closed_lean_native_worker_response(
                method,
                "lean_native_worker_failed",
                None,
                true,
                true,
            ));
        }
    };

    let post_digest_ok =
        hash_binary_file(&bin_path).is_ok_and(|post| post == bin_digest);
    if !post_digest_ok {
        if let Some(lock) = LEAN_NATIVE_CORE_WORKER.get() {
            *lock.lock().unwrap_or_else(|e| e.into_inner()) = None;
        }
        return Ok(fail_closed_lean_native_worker_response(
            method,
            "lean_native_bin_digest_changed",
            None,
            true,
            true,
        ));
    }

    let worker_ok = resp.get("ok").and_then(|v| v.as_bool()).unwrap_or(false);
    if !worker_ok {
        let err_reason = resp
            .get("error")
            .and_then(|v| v.as_str())
            .unwrap_or("lean_native_worker_rejected");
        return Ok(fail_closed_lean_native_worker_response(
            method,
            err_reason,
            Some(&bin_digest),
            false,
            false,
        ));
    }

    // Post-RPC provenance binding: reject responses from older `lean-native-core` binaries that
    // silently fell back to `LeanNative.Benchmarks.Canonical` or ignored `decl_wire` and returned
    // built-in `evm_constrained_buggy_prop` without `"certification": "evalCode"`.
    if method == "eval-cex" {
        if let Some(ref dw) = active_decl_wire_meta {
            let res_opt = resp.get("result");
            let actual_decl = res_opt
                .and_then(|r| r.get("declName"))
                .and_then(|v| v.as_str());
            let cert_is_eval_code = res_opt
                .and_then(|r| r.get("certification"))
                .and_then(|v| v.as_str())
                == Some("evalCode");
            let decl_matches = match actual_decl {
                Some(actual) => {
                    let in_wire = dw.is_custom_wire && dw.decl_names.iter().any(|d| d == actual);
                    let matches_req = requested_eval_decl
                        .as_deref()
                        .is_none_or(|req| req == actual);
                    in_wire && matches_req
                }
                None => false,
            };
            if !(decl_matches && cert_is_eval_code) {
                return Ok(fail_closed_lean_native_worker_response(
                    method,
                    "worker_decl_mismatch",
                    Some(&bin_digest),
                    false,
                    false,
                ));
            }
        }
    } else if let Some((ref wm, ref nonce_info)) = active_wire_meta {
        if wm.is_custom_wire {
            if let Some((ref tagged_mod, ref nonce_suffix)) = nonce_info {
                let res_opt = resp.get("result");
                let provenance_ok = match method {
                    "verify-certs" | "validate-tv" | "compile-fastcheck" | "superopt"
                    | "plugins" => res_opt.is_some_and(|r| {
                        check_module_report_provenance(r, tagged_mod, &wm.decl_names)
                    }),
                    "batch-fastcheck" => res_opt
                        .and_then(|r| r.get("report"))
                        .is_some_and(|rep| {
                            check_module_report_provenance(rep, tagged_mod, &wm.decl_names)
                        }),
                    "compile-llvm" => {
                        let has_nonce = res_opt
                            .and_then(|r| r.get("moduleName"))
                            .and_then(|v| v.as_str())
                            == Some(tagged_mod.as_str())
                            || res_opt
                                .and_then(|r| r.get("ir"))
                                .and_then(|v| v.as_str())
                                .is_some_and(|s| s.contains(tagged_mod.as_str()));
                        let decls_ok = res_opt
                            .and_then(|r| r.get("decls"))
                            .and_then(|v| v.as_u64())
                            == Some(wm.decl_names.len() as u64);
                        let ir_decls_ok = res_opt
                            .and_then(|r| r.get("ir"))
                            .and_then(|v| v.as_str())
                            .is_none_or(|ir| {
                                wm.decl_names
                                    .iter()
                                    .filter(|d| !d.is_empty())
                                    .all(|d| ir.contains(d.as_str()))
                            });
                        has_nonce && decls_ok && ir_decls_ok
                    }
                    "compile-ptx" => {
                        let has_nonce = res_opt
                            .and_then(|r| r.get("moduleName"))
                            .and_then(|v| v.as_str())
                            == Some(tagged_mod.as_str())
                            || res_opt
                                .and_then(|r| r.get("ptx"))
                                .and_then(|v| v.as_str())
                                .is_some_and(|s| s.contains(tagged_mod.as_str()));
                        let decls_ok = res_opt
                            .and_then(|r| r.get("decls"))
                            .and_then(|v| v.as_u64())
                            == Some(wm.decl_names.len() as u64);
                        has_nonce && decls_ok
                    }
                    "compile-metal" => {
                        let has_nonce = res_opt
                            .and_then(|r| r.get("moduleName"))
                            .and_then(|v| v.as_str())
                            == Some(tagged_mod.as_str())
                            || res_opt
                                .and_then(|r| r.get("metal"))
                                .and_then(|v| v.as_str())
                                .is_some_and(|s| s.contains(tagged_mod.as_str()));
                        let decls_ok = res_opt
                            .and_then(|r| r.get("decls"))
                            .and_then(|v| v.as_u64())
                            == Some(wm.decl_names.len() as u64);
                        has_nonce && decls_ok
                    }
                    "compile-mlir" => {
                        let has_nonce = res_opt
                            .and_then(|r| r.get("moduleName"))
                            .and_then(|v| v.as_str())
                            == Some(tagged_mod.as_str())
                            || res_opt
                                .and_then(|r| r.get("mlir"))
                                .and_then(|v| v.as_str())
                                .is_some_and(|s| s.contains(tagged_mod.as_str()));
                        let decls_ok = res_opt
                            .and_then(|r| r.get("decls"))
                            .and_then(|v| v.as_u64())
                            == Some(wm.decl_names.len() as u64);
                        has_nonce && decls_ok
                    }
                    "compile-tpu" => {
                        let has_nonce = res_opt
                            .and_then(|r| r.get("moduleName"))
                            .and_then(|v| v.as_str())
                            == Some(tagged_mod.as_str())
                            || (res_opt
                                .and_then(|r| r.get("stablehlo"))
                                .and_then(|v| v.as_str())
                                .is_some_and(|s| s.contains(tagged_mod.as_str()))
                                && res_opt
                                    .and_then(|r| r.get("pallas"))
                                    .and_then(|v| v.as_str())
                                    .is_some_and(|s| s.contains(tagged_mod.as_str())));
                        let decls_ok = res_opt
                            .and_then(|r| r.get("decls"))
                            .and_then(|v| v.as_u64())
                            == Some(wm.decl_names.len() as u64);
                        has_nonce && decls_ok
                    }
                    _ => {
                        res_opt
                            .and_then(|r| r.get("moduleName"))
                            .and_then(|v| v.as_str())
                            == Some(tagged_mod.as_str())
                    }
                };
                if !provenance_ok {
                    return Ok(fail_closed_lean_native_worker_response(
                        method,
                        "worker_module_mismatch",
                        Some(&bin_digest),
                        false,
                        false,
                    ));
                }
                strip_nonce_suffix_from_response(&mut resp, nonce_suffix);
            }
        }
    }

    let certified = {
        let res = resp.get("result");
        match method {
            "ping" => res.and_then(|r| r.get("status")).and_then(|v| v.as_str()) == Some("pong"),
            "validate-tv" => {
                res.and_then(|r| r.get("allPassed")).and_then(|v| v.as_bool()) == Some(true)
            }
            "verify-certs" => {
                res.and_then(|r| r.get("verified")).and_then(|v| v.as_bool()) == Some(true)
                    && matches!(
                        res.and_then(|r| r.get("overallAssurance"))
                            .and_then(|v| v.as_str()),
                        Some("VerifiedKernelProof" | "TranslationValidated" | "Tested")
                    )
                    && res
                        .and_then(|r| r.get("errors"))
                        .and_then(|v| v.as_array())
                        .is_none_or(|e| e.is_empty())
            }
            "eval-cex" => {
                res.and_then(|r| r.get("certified")).and_then(|v| v.as_bool()) == Some(true)
                    && res
                        .and_then(|r| r.get("certification"))
                        .and_then(|v| v.as_str())
                        == Some("evalCode")
                    && res
                        .and_then(|r| r.get("falsePositives"))
                        .and_then(|v| v.as_u64())
                        == Some(0)
            }
            "compile-fastcheck" => {
                res.and_then(|r| r.get("certified")).and_then(|v| v.as_bool()) == Some(true)
                    && res
                        .and_then(|r| r.get("falsePositives"))
                        .and_then(|v| v.as_u64())
                        == Some(0)
                    && res
                        .and_then(|r| r.get("vacuousPasses"))
                        .and_then(|v| v.as_u64())
                        == Some(0)
            }
            "compile-metal" => {
                res.and_then(|r| r.get("valid")).and_then(|v| v.as_bool()) == Some(true)
                    && res.and_then(|r| r.get("certified")).and_then(|v| v.as_bool()) == Some(true)
            }
            _ => false,
        }
    };

    if let Some(top_obj) = resp.as_object_mut() {
        top_obj.insert("fallback".to_string(), serde_json::json!(false));
        if let Some(res_obj) = top_obj.get_mut("result").and_then(|v| v.as_object_mut()) {
            res_obj.insert("fallback".to_string(), serde_json::json!(false));
            res_obj.insert(
                "lean_native_certified".to_string(),
                serde_json::json!(certified),
            );
            res_obj.insert(
                "lean_native_core_bin_digest".to_string(),
                serde_json::json!(bin_digest),
            );
            if !certified {
                res_obj.insert(
                    "overallAssurance".to_string(),
                    serde_json::json!("FallbackUnverified"),
                );
                if res_obj.contains_key("certified")
                    || matches!(method, "eval-cex" | "compile-fastcheck")
                {
                    res_obj.insert("certified".to_string(), serde_json::json!(false));
                }
                if res_obj.contains_key("verified") || method == "verify-certs" {
                    res_obj.insert("verified".to_string(), serde_json::json!(false));
                }
                if res_obj.contains_key("allPassed")
                    && matches!(method, "validate-tv" | "batch-fastcheck")
                {
                    res_obj.insert("allPassed".to_string(), serde_json::json!(false));
                }
                if method == "eval-cex"
                    && res_obj
                        .get("falsePositives")
                        .and_then(|v| v.as_u64())
                        .unwrap_or(0)
                        == 0
                {
                    res_obj.insert("falsePositives".to_string(), serde_json::json!(1));
                }
            }
        }
    }

    Ok(resp)
}

/// Drop pooled children before returning from a CLI invocation or shutting down a server.
pub(crate) fn clear_zygote_pool() {
    clear_cow_zygote_pool();
    if let Some(pool) = ZYGOTE_POOL.get() {
        pool.lock().unwrap_or_else(|e| e.into_inner()).clear();
    }
    if let Some(masters) = ZYGOTE_MASTERS.get() {
        masters.lock().unwrap_or_else(|e| e.into_inner()).clear();
    }
    if let Some(worker) = LEAN_NATIVE_CORE_WORKER.get() {
        *worker.lock().unwrap_or_else(|e| e.into_inner()) = None;
    }
}

/// Test-only, targeted sibling of `clear_zygote_pool`: drop the cached external
/// lean-native-core worker (killing its child through `LeanNativeCoreWorkerHandle`'s `Drop`)
/// and nothing else; a no-op when no worker was ever pooled. In-process tests that point
/// `LEAN_NATIVE_CORE_BIN` at a scratch mock use this to reap the mock before deleting its
/// binary, instead of the wholesale clear, which `run_in_isolated_child`'s docstring reserves
/// for isolated children because it drops every other test's pooled workers and masters
/// mid-eval. The next query whose resolved binary (or digest) differs respawns a worker on its
/// own, in `send_external_lean_native_worker_rpc`.
#[cfg(test)]
pub(super) fn drop_lean_native_core_worker_for_test() {
    if let Some(worker) = LEAN_NATIVE_CORE_WORKER.get() {
        *worker.lock().unwrap_or_else(|e| e.into_inner()) = None;
    }
}

pub(super) const ZYGOTE_STDERR_TAIL_CAP: usize = 8192;

/// Mirrors `TurboLean.ZygoteWorker.stderrReplyMark`: the worker writes it to stderr before each reply.
pub(super) const ZYGOTE_STDERR_REPLY_MARK: &str = "[TurboLean.ZygoteWorker] reply";

/// How long the host waits, after reading a reply, for that reply's stderr mark.
pub(super) const ZYGOTE_STDERR_MARK_WAIT: std::time::Duration = std::time::Duration::from_secs(2);

/// Byte-stream scan of a worker's whole stderr (the tail alone loses panics behind long
/// backtraces or long unterminated lines): counts runtime-panic signatures and reply marks.
#[derive(Default)]
pub(super) struct StderrScan {
    pub(super) state: std::sync::Mutex<StderrScanState>,
    pub(super) cv: std::sync::Condvar,
}

#[derive(Default)]
pub(super) struct StderrScanState {
    pub(super) panics: u64,
    pub(super) marks: u64,
    /// Last `longest signature - 1` bytes, so a signature split across chunks is still seen.
    pub(super) overlap: Vec<u8>,
}

impl StderrScan {
    /// Scans every byte of `chunk`; only matches ending inside `chunk` are new.
    pub(super) fn feed(&self, chunk: &[u8]) {
        let Ok(mut g) = self.state.lock() else {
            return;
        };
        let keep = g.overlap.len();
        let mut buf = std::mem::take(&mut g.overlap);
        buf.extend_from_slice(chunk);
        let count = |pat: &str| {
            let pat = pat.as_bytes();
            buf.windows(pat.len())
                .enumerate()
                .filter(|(i, w)| *w == pat && i + pat.len() > keep)
                .count() as u64
        };
        let marks = count(ZYGOTE_STDERR_REPLY_MARK);
        g.panics += RUNTIME_PANIC_SIGNATURES
            .iter()
            .map(|s| count(s))
            .sum::<u64>();
        g.marks += marks;
        let longest = RUNTIME_PANIC_SIGNATURES
            .iter()
            .chain([&ZYGOTE_STDERR_REPLY_MARK])
            .map(|s| s.len())
            .max()
            .unwrap_or(1);
        g.overlap = buf[buf.len().saturating_sub(longest - 1)..].to_vec();
        drop(g);
        if marks > 0 {
            self.cv.notify_all();
        }
    }

    pub(super) fn snapshot(&self) -> (u64, u64) {
        self.state
            .lock()
            .map(|g| (g.panics, g.marks))
            .unwrap_or((u64::MAX, u64::MAX))
    }

    /// Whether the request since `before` must be treated as panicked: a runtime panic hit stderr,
    /// or its reply mark did not arrive within `wait` (fail closed: an unseen mark means unseen
    /// stderr, which may hold a panic).
    pub(super) fn panicked_since(&self, before: (u64, u64), wait: std::time::Duration) -> bool {
        let Ok(g) = self.state.lock() else {
            return true;
        };
        match self.cv.wait_timeout_while(g, wait, |s| s.marks <= before.1) {
            Ok((g, _)) => g.marks <= before.1 || g.panics > before.0,
            Err(_) => true,
        }
    }
}

#[derive(Debug, Clone, Default)]
pub(super) struct WorkerCrashDiagnostics {
    pub(super) message: String,
    pub(super) status: Option<std::process::ExitStatus>,
    pub(super) exit_code: Option<i32>,
    pub(super) exit_signal: Option<i32>,
    pub(super) stderr_tail: String,
    pub(super) peak_rss_mb: u64,
    pub(super) last_request: Option<String>,
}

pub struct ZygoteWorkerProcess {
    pub child: Option<std::process::Child>,
    pub(super) clone_pid: Option<u32>,
    // Linux parent-death signals follow the spawning thread, so keep it alive with the worker.
    pub(super) _owner: std::sync::mpsc::Sender<()>,
    pub(super) stdin: WorkerInput,
    pub(super) stdout: BufReader<WorkerOutput>,
    pub(super) stderr_tail: std::sync::Arc<std::sync::Mutex<Vec<u8>>>,
    pub(super) stderr_scan: std::sync::Arc<StderrScan>,
    #[cfg(target_os = "linux")]
    pub(super) pinned_snapshot_dir: Option<(u64, u64)>,
    pub(super) spawn_lean_path: String,
    pub(super) warm_prefixes: std::collections::HashSet<String>,
    pub(super) warm_prefix_tree: Vec<(String, String)>,
    pub(super) warm_imports: std::collections::HashMap<String, String>,
    pub request_count: usize,
    pub(super) cold_import_us: Option<u64>,
    pub(super) is_master: bool,
    pub(super) sandboxed: bool,
    pub(super) _master: Option<std::sync::Arc<ZygoteMasterEntry>>,
    /// H2.3: the effective RLIMIT_DATA cap this worker runs under, if any — the smaller
    /// of the process-uniform budgeted cap and a replay fan-out's width-derived share.
    /// `apply_worker_rlimit` lowers `rlim_max` too, so the cap is permanent; every pool
    /// entry is keyed by this value, so the key describes its contents and a request
    /// never reuses a worker whose cap it does not expect (an unexpected tighter cap
    /// fails allocations with no `memory_kill_note`).
    pub(super) rlimit_mb: Option<u64>,
}

#[cfg(unix)]
pub(super) type WorkerInput = std::fs::File;
#[cfg(unix)]
pub(super) type WorkerOutput = std::fs::File;
#[cfg(not(unix))]
pub(super) type WorkerInput = std::process::ChildStdin;
#[cfg(not(unix))]
pub(super) type WorkerOutput = std::process::ChildStdout;

pub(super) fn worker_input(input: std::process::ChildStdin) -> WorkerInput {
    #[cfg(unix)]
    { std::fs::File::from(std::os::fd::OwnedFd::from(input)) }
    #[cfg(not(unix))]
    { input }
}

pub(super) fn worker_output(output: std::process::ChildStdout) -> WorkerOutput {
    #[cfg(unix)]
    { std::fs::File::from(std::os::fd::OwnedFd::from(output)) }
    #[cfg(not(unix))]
    { output }
}

impl ZygoteWorkerProcess {
    pub(super) fn pid(&self) -> u32 {
        self.clone_pid.unwrap_or_else(|| self.child.as_ref().unwrap().id())
    }

    #[cfg(target_os = "linux")]
    pub(super) fn fork_clone(&mut self, deadline: std::time::Instant) -> Result<Self> {
        use std::os::unix::{io::OwnedFd, net::UnixListener};
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        use std::os::unix::ffi::OsStrExt;
        let sock_dir = private_staging_child("fork-sockets")?;
        let name = format!(
            "clone-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
        );
        let mut path = sock_dir.join(&name);
        if path.with_extension("err").as_os_str().as_bytes().len() >= 104 {
            // The Lean clone child connects to the raw path (`sun_path` holds 108 bytes), so a
            // `/proc/self/fd` alias cannot shorten it: bind in a short private directory instead.
            let short_dir = PathBuf::from(format!("/dev/shm/turbo-lean-forksock-{}", unsafe { libc::geteuid() }));
            crate::shm_cache::ensure_private_dir_all(&short_dir)
                .with_context(|| format!("create clone socket directory {}", short_dir.display()))?;
            path = short_dir.join(&name);
        }
        anyhow::ensure!(
            path.with_extension("err").as_os_str().as_bytes().len() < 104,
            "clone socket path too long"
        );
        struct Cleanup(PathBuf);
        impl Drop for Cleanup {
            fn drop(&mut self) { let _ = std::fs::remove_file(&self.0); let _ = std::fs::remove_file(self.0.with_extension("err")); }
        }
        let _cleanup = Cleanup(path.clone());
        let listener = UnixListener::bind(&path)?;
        let errors = UnixListener::bind(path.with_extension("err"))?;
        writeln!(self.stdin, "fork_clone:{}", path.display())?;
        self.stdin.flush()?;
        let mut reply = String::new();
        read_line_with_timeout(&mut self.stdout, &mut reply, deadline)?;
        let pid: u32 = reply.trim().strip_prefix("clone ").ok_or_else(|| anyhow::anyhow!("clone unavailable"))?.parse()?;
        let accept = |l: UnixListener| -> Result<std::os::unix::net::UnixStream> {
            l.set_nonblocking(true)?;
            loop {
                match l.accept() {
                    Ok((s, _)) => return Ok(s),
                    Err(e)
                        if e.kind() == std::io::ErrorKind::WouldBlock
                            && std::time::Instant::now() < deadline =>
                    {
                        std::thread::sleep(std::time::Duration::from_millis(1))
                    }
                    Err(e) => return Err(e.into()),
                }
            }
        };
        let channels = (|| Ok::<_, anyhow::Error>((accept(listener)?, accept(errors)?)))();
        let (stream, mut err) = match channels {
            Ok(c) => c,
            Err(e) => { unsafe { libc::kill(pid as i32, libc::SIGKILL); } return Err(e); }
        };
        let stderr_tail = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let stderr_scan = std::sync::Arc::new(StderrScan::default());
        let (tail, scan) = (stderr_tail.clone(), stderr_scan.clone());
        std::thread::spawn(move || {
            use std::io::Read;
            let mut buf = [0; 1024];
            while let Ok(n) = err.read(&mut buf) {
                if n == 0 { break; }
                scan.feed(&buf[..n]);
                if let Ok(mut t) = tail.lock() {
                    t.extend_from_slice(&buf[..n]);
                    let excess = t.len().saturating_sub(ZYGOTE_STDERR_TAIL_CAP);
                    t.drain(..excess);
                }
            }
        });
        #[cfg(target_os = "linux")]
        if let Some(proc) = LifecycleProcess::open(pid, None, Some(self.pid())) {
            let map = CLONE_LIFECYCLES
                .get_or_init(|| std::sync::Mutex::new(std::collections::HashMap::new()));
            if let Ok(mut g) = map.lock() {
                g.insert(pid, proc);
            }
        }
        Ok(Self {
            child: None, clone_pid: Some(pid), _owner: self._owner.clone(),
            stdin: std::fs::File::from(OwnedFd::from(stream.try_clone()?)),
            stdout: BufReader::new(std::fs::File::from(OwnedFd::from(stream))),
            stderr_tail, stderr_scan, pinned_snapshot_dir: self.pinned_snapshot_dir,
            spawn_lean_path: self.spawn_lean_path.clone(), warm_prefixes: self.warm_prefixes.clone(),
            warm_prefix_tree: self.warm_prefix_tree.clone(), warm_imports: self.warm_imports.clone(), request_count: 0, cold_import_us: None, sandboxed: false, is_master: false, _master: None,
            // A clone inherits the master's process limits across fork, so it carries
            // the master's recorded cap.
            rlimit_mb: self.rlimit_mb,
        })
    }
}

#[cfg(target_os = "linux")]
static CLONE_LIFECYCLES: std::sync::OnceLock<
    std::sync::Mutex<std::collections::HashMap<u32, LifecycleProcess>>,
> = std::sync::OnceLock::new();

#[allow(dead_code)]
extern "C" {
    pub(super) fn turbo_spec_zygote_lca_reuse_safe(ancestor_len: u64, prefix_len: u64) -> u8;
}

impl Drop for ZygoteWorkerProcess {
    fn drop(&mut self) {
        if let Some(child) = &mut self.child {
            #[cfg(target_os = "linux")]
            if self.sandboxed {
                // Keep the leader unreaped until killpg so its process ID cannot be reused.
                // Killing namespace init also tears down descendants that changed groups.
                unsafe { libc::killpg(child.id() as i32, libc::SIGKILL); }
            }
            // Let a master kill and reap its clones before reaping the master itself.
            if self.is_master {
                let _ = self.stdin.write_all(b"shutdown\n");
                let _ = self.stdin.flush();
                let deadline = std::time::Instant::now() + std::time::Duration::from_secs(1);
                while matches!(child.try_wait(), Ok(None)) && std::time::Instant::now() < deadline {
                    std::thread::sleep(std::time::Duration::from_millis(5));
                }
            }
            let _ = child.kill();
            let _ = child.wait();
        }
        #[cfg(unix)]
        if let Some(pid) = self.clone_pid {
            #[cfg(target_os = "linux")]
            let proc_guard = CLONE_LIFECYCLES
                .get()
                .and_then(|m| m.lock().ok())
                .and_then(|mut g| g.remove(&pid))
                .or_else(|| {
                    let parent = self._master.as_ref().map(|m| m.pid);
                    LifecycleProcess::open(pid, None, parent)
                });
            let _ = self.stdin.write_all(b"shutdown\n");
            let _ = self.stdin.flush();
            #[cfg(target_os = "linux")]
            if let Some(proc) = proc_guard {
                // Linux `pidfd` `POLLIN` only fires once the ENTIRE thread group exits (not when
                // only the leader enters `'Z'` while Lean's `TaskManager` threads stay parked in
                // `'S'`). If the whole thread group does not exit promptly after `"shutdown\n"`,
                // send `SIGKILL` directly via the verified `pidfd` and wait for `POLLIN` so
                // `master`'s subsequent `waitpid(WNOHANG)` reaps `pid` immediately.
                if !proc.wait_exited(std::time::Duration::from_millis(50)) {
                    proc.signal_verified_pidfd(libc::SIGKILL);
                    let _ = proc.wait_exited(std::time::Duration::from_millis(500));
                }
            } else {
                let deadline = std::time::Instant::now() + std::time::Duration::from_millis(80);
                while owned_process_alive(pid) && std::time::Instant::now() < deadline {
                    std::thread::sleep(std::time::Duration::from_millis(5));
                }
            }
            #[cfg(not(target_os = "linux"))]
            {
                let deadline = std::time::Instant::now() + std::time::Duration::from_millis(80);
                while owned_process_alive(pid) && std::time::Instant::now() < deadline {
                    std::thread::sleep(std::time::Duration::from_millis(5));
                }
                if owned_process_alive(pid) {
                    unsafe {
                        libc::kill(pid as i32, libc::SIGKILL);
                    }
                    let kill_deadline =
                        std::time::Instant::now() + std::time::Duration::from_millis(80);
                    while owned_process_alive(pid) && std::time::Instant::now() < kill_deadline {
                        std::thread::sleep(std::time::Duration::from_millis(2));
                    }
                }
            }
        }
    }
}

pub(super) type ZygoteChild = ZygoteWorkerProcess;

pub(super) struct ZygoteMasterEntry {
    pub(super) worker: std::sync::Mutex<ZygoteWorkerProcess>,
    pub(super) pid: u32,
    pub(super) last_used_seq: std::sync::atomic::AtomicU64,
}

impl ZygoteMasterEntry {
    pub(super) fn touch(&self) {
        use std::sync::atomic::{AtomicU64, Ordering};
        static NEXT: AtomicU64 = AtomicU64::new(1);
        self.last_used_seq.store(NEXT.fetch_add(1, Ordering::Relaxed), Ordering::Relaxed);
        govern_machine_wide_zygote_rss(self.pid, measure_process_rss_mb(self.pid));
    }
}

#[allow(clippy::type_complexity)]
pub(super) static ZYGOTE_POOL: std::sync::OnceLock<
    std::sync::Mutex<std::collections::HashMap<(String, String, String), Vec<ZygoteWorkerProcess>>>,
> = std::sync::OnceLock::new();

/// Live parallel declaration-replay workers across concurrent requests (H2.3 unified RAM budget).
pub(super) static REPLAY_PERMITS: ReplayPermits = ReplayPermits::new();

/// Private (anonymous) resident MiB of `pid`: `statm` resident minus file-backed/shared pages, so
/// mmapped `.olean` imports shared through the page cache do not count. Elsewhere
/// [`measure_process_rss_mb`].
pub(crate) fn measure_private_rss_mb(pid: u32) -> u64 {
    #[cfg(target_os = "linux")]
    if let Ok(statm) = fs::read_to_string(format!("/proc/{pid}/statm")) {
        let pages: Vec<u64> = statm.split_whitespace().take(3).filter_map(|f| f.parse().ok()).collect();
        if let [_, resident, shared] = pages[..] {
            let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) }.max(4096) as u64;
            return resident.saturating_sub(shared).saturating_mul(page) >> 20;
        }
    }
    measure_process_rss_mb(pid)
}

/// Enforce a per-worker private-RSS ceiling while one replay request is in flight: polls `pid`
/// until `stop` fires (sender dropped or sent) and `SIGKILL`s it above `ceiling_mb`; `true` if so.
pub(super) fn rss_watchdog(pid: u32, ceiling_mb: u64, stop: &std::sync::mpsc::Receiver<()>) -> bool {
    loop {
        if measure_private_rss_mb(pid) > ceiling_mb {
            #[cfg(unix)]
            unsafe {
                libc::kill(pid as i32, libc::SIGKILL);
            }
            return true;
        }
        if !matches!(
            stop.recv_timeout(std::time::Duration::from_millis(20)),
            Err(std::sync::mpsc::RecvTimeoutError::Timeout)
        ) {
            return false;
        }
    }
}

#[allow(clippy::type_complexity)]
pub(super) static ZYGOTE_MASTERS: std::sync::OnceLock<
    std::sync::Mutex<std::collections::HashMap<(String, String, String), std::sync::Arc<ZygoteMasterEntry>>>,
> = std::sync::OnceLock::new();

/// Linux `/proc/<pid>/smaps_rollup` memory breakdown in bytes for CoW RSS accounting.
#[derive(Debug, Clone, Copy, Default, Serialize, Deserialize)]
pub struct ProcSmapsRollup {
    pub rss_bytes: u64,
    pub pss_bytes: u64,
    pub shared_clean_bytes: u64,
    pub shared_dirty_bytes: u64,
    pub private_clean_bytes: u64,
    pub private_dirty_bytes: u64,
}

/// Read `/proc/<pid>/smaps_rollup` on Linux and parse `Rss`, `Pss`, `Shared_Clean`,
/// `Shared_Dirty`, `Private_Clean`, and `Private_Dirty` into bytes.
pub fn read_proc_smaps_rollup(pid: u32) -> Option<ProcSmapsRollup> {
    #[cfg(target_os = "linux")]
    {
        let text = fs::read_to_string(format!("/proc/{pid}/smaps_rollup")).ok()?;
        let mut out = ProcSmapsRollup::default();
        let mut found_any = false;
        for line in text.lines() {
            let Some((key, rest)) = line.split_once(':') else {
                continue;
            };
            let kb = rest
                .split_whitespace()
                .next()
                .and_then(|s| s.parse::<u64>().ok())
                .unwrap_or(0);
            let bytes = kb.saturating_mul(1024);
            match key.trim() {
                "Rss" => {
                    out.rss_bytes = bytes;
                    found_any = true;
                }
                "Pss" => {
                    out.pss_bytes = bytes;
                    found_any = true;
                }
                "Shared_Clean" => {
                    out.shared_clean_bytes = bytes;
                    found_any = true;
                }
                "Shared_Dirty" => {
                    out.shared_dirty_bytes = bytes;
                    found_any = true;
                }
                "Private_Clean" => {
                    out.private_clean_bytes = bytes;
                    found_any = true;
                }
                "Private_Dirty" => {
                    out.private_dirty_bytes = bytes;
                    found_any = true;
                }
                _ => {}
            }
        }
        found_any.then_some(out)
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = pid;
        None
    }
}

/// Fast stat memo key `(path, dev, ino, size, mtime_ns, ctime_ns)` used to skip redundant
/// closure re-scans and compiler re-hashing on warm worktree requests.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) struct FastFileStatKey {
    pub path: PathBuf,
    pub dev: u64,
    pub ino: u64,
    pub size: u64,
    pub mtime_ns: i128,
    pub ctime_ns: i128,
}

pub(crate) fn fast_file_stat_key(path: &Path) -> Option<FastFileStatKey> {
    let meta = fs::metadata(path).ok()?;
    let sig = OleanFileStatSig::from_meta(&meta);
    let mtime_ns = (sig.mtime_sec as i128) * 1_000_000_000 + (sig.mtime_nsec as i128);
    Some(FastFileStatKey {
        path: path.to_path_buf(),
        dev: sig.dev,
        ino: sig.ino,
        size: sig.size,
        mtime_ns,
        ctime_ns: sig.ctime_ns(),
    })
}

/// Worktree-local delta module outside the shared immutable `base_closure_prefix`.
#[derive(Debug, Clone)]
#[allow(dead_code)]
pub(crate) struct DeltaModuleInfo {
    pub module: String,
    pub olean_path: PathBuf,
    pub olean_hash: String,
    pub lean_source_path: Option<PathBuf>,
    pub deps: Vec<String>,
}

/// A single warmed shared base Zygote master importing `base_closure_prefix`, keyed by
/// `(toolchain_policy, base_label)`. Holds `_closure_lease` so `MaterializedClosure.lease_fd`
/// (`LOCK_SH`) remains pinned against GC for the entire lifetime of this base entry.
#[allow(dead_code)]
pub(super) struct CowBaseEntry {
    pub base_label: String,
    pub toolchain_policy: String,
    pub base_imports_csv: String,
    pub base_module_hashes: std::collections::BTreeMap<String, String>,
    pub snapshot_dir: PathBuf,
    #[cfg(target_os = "linux")]
    pub snapshot_dir_dev_ino: (u64, u64),
    pub _closure_lease: ClosureSnapshot,
    /// Optional 1-slot live untouched CoW standby clone of `master`. Declared BEFORE `master`
    /// so it drops before `master` shuts down; also lets `cow_pool_evict` wake `master`'s
    /// `reapClones` immediately after dropping an evicted fork so zero `'Z'` zombies remain.
    pub standby_fork: std::sync::Mutex<Option<ZygoteWorkerProcess>>,
    pub master: std::sync::Arc<ZygoteMasterEntry>,
    pub fork_count: std::sync::atomic::AtomicU64,
}

/// Per-worktree CoW-forked child worker slot derived from a shared `CowBaseEntry`.
pub(crate) struct WorktreeForkSlot {
    pub worker: ZygoteWorkerProcess,
    pub base_label: String,
    pub toolchain_policy: String,
    pub pid: u32,
}

/// An attached worktree bound to a shared `base_label` + isolated `delta_label`.
pub(crate) struct AttachedWorktree {
    pub worktree: PathBuf,
    pub lean_path: String,
    pub lean_path_override: Option<String>,
    pub src_roots: Vec<PathBuf>,
    pub toolchain: String,
    pub toolchain_policy: String,
    pub base_label: String,
    pub full_base_label: String,
    pub attach_delta_label: String,
    pub delta_label: String,
    pub checked_delta_labels: std::collections::HashSet<String>,
    pub delta_modules_digest: String,
    pub base_imports_csv: String,
    pub base_module_hashes: std::collections::BTreeMap<String, String>,
    pub delta_modules: std::collections::BTreeMap<String, DeltaModuleInfo>,
    pub watched_stats: Vec<FastFileStatKey>,
    pub warm: bool,
    /// Lock-free atomic mirror of the live CoW fork PID (`0` when no fork is active), so
    /// `pool.stats` and `count_active_cow_forks` never contend on `fork_worker` during checks.
    pub active_fork_pid: std::sync::Arc<std::sync::atomic::AtomicU32>,
    pub fork_worker: std::sync::Arc<std::sync::Mutex<Option<WorktreeForkSlot>>>,
}

/// Full verdict cache key binding worktree, toolchain, base closure, transitive delta closure,
/// effective policy, Lake `lean_args`, target declaration, and shard content.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) struct CowPoolVerdictKey {
    pub worktree: PathBuf,
    pub toolchain: String,
    pub base_label: String,
    pub delta_label: String,
    pub policy_digest: String,
    pub lean_args_digest: String,
    pub decl_key: String,
    pub shard_blake3: String,
}

#[derive(Default)]
pub(crate) struct CowPoolMetrics {
    pub total_forks: std::sync::atomic::AtomicU64,
    pub check_latencies_us: std::sync::Mutex<Vec<u64>>,
}

impl CowPoolMetrics {
    pub(crate) fn record_check_latency_us(&self, us: u64) {
        if let Ok(mut guard) = self.check_latencies_us.lock() {
            if guard.len() >= 4096 {
                guard.drain(..1024);
            }
            guard.push(us);
        }
    }

    pub(crate) fn latency_percentiles_ms(&self) -> (f64, f64) {
        let mut samples = self
            .check_latencies_us
            .lock()
            .map(|g| g.clone())
            .unwrap_or_default();
        if samples.is_empty() {
            return (0.0, 0.0);
        }
        samples.sort_unstable();
        let n = samples.len();
        let idx_p50 = ((n - 1) * 50) / 100;
        let idx_p95 = ((n * 95).div_ceil(100)).saturating_sub(1).min(n - 1);
        let to_ms = |us: u64| ((us as f64) / 1000.0 * 1000.0).round() / 1000.0;
        (to_ms(samples[idx_p50]), to_ms(samples[idx_p95]))
    }
}

#[allow(clippy::type_complexity)]
pub(super) static COW_POOL_BASES: std::sync::OnceLock<
    std::sync::Mutex<std::collections::HashMap<(String, String), std::sync::Arc<CowBaseEntry>>>,
> = std::sync::OnceLock::new();

#[allow(clippy::type_complexity)]
pub(super) static COW_BASE_INFLIGHT: std::sync::OnceLock<
    std::sync::Mutex<
        std::collections::HashMap<(String, String), std::sync::Arc<std::sync::Mutex<()>>>,
    >,
> = std::sync::OnceLock::new();

#[allow(clippy::type_complexity)]
pub(super) static COW_POOL_WORKTREES: std::sync::OnceLock<
    std::sync::Mutex<
        std::collections::HashMap<(PathBuf, String), std::sync::Arc<std::sync::Mutex<AttachedWorktree>>>,
    >,
> = std::sync::OnceLock::new();

/// Verdict cache bound to the FULL `(worktree, toolchain, base_label, delta_label, policy_digest,
/// lean_args_digest, decl_key, shard_blake3)` closure so worktree edits stay 100% isolated.
#[allow(clippy::type_complexity)]
pub(super) static COW_POOL_VERDICT_CACHE: std::sync::OnceLock<
    std::sync::Mutex<std::collections::HashMap<CowPoolVerdictKey, serde_json::Value>>,
> = std::sync::OnceLock::new();

/// Memo of `(closure_label, effective_policy_digest)` pairs that have already passed full
/// kernel replay + source hygiene audit in this daemon process.
pub(super) static COW_POOL_AUDITED_CLOSURES: std::sync::OnceLock<
    std::sync::Mutex<std::collections::HashSet<(String, String)>>,
> = std::sync::OnceLock::new();

/// Per-`(closure_label, policy_digest)` singleflight lock so N concurrent `pool.attach` calls
/// on the same shared base run `--audit-modules` ONCE instead of thundering-herding N auditors.
#[allow(clippy::type_complexity)]
pub(super) static COW_AUDIT_INFLIGHT: std::sync::OnceLock<
    std::sync::Mutex<
        std::collections::HashMap<(String, String), std::sync::Arc<std::sync::Mutex<()>>>,
    >,
> = std::sync::OnceLock::new();

/// Memo of stock-`lean` declaration identity attestations keyed by the full elaboration context
/// `(worktree, toolchain, base_label, delta_modules_digest, lean_args_digest, policy_digest,
/// expected_decl, coarse_stmt_blake3)`. Safe across proof-body edits (invariant prefix + stmt)
/// and skipped whenever the prefix may read host state or `include_str`.
#[allow(clippy::type_complexity)]
pub(super) static COW_DECL_IDENTITY_MEMO: std::sync::OnceLock<
    std::sync::Mutex<
        std::collections::HashMap<
            (PathBuf, String, String, String, String, String, String, String),
            (String, String),
        >,
    >,
> = std::sync::OnceLock::new();

pub(super) static COW_POOL_METRICS: std::sync::OnceLock<CowPoolMetrics> =
    std::sync::OnceLock::new();

pub(super) static COMPILER_DIGEST_MEMO: std::sync::OnceLock<
    std::sync::Mutex<std::collections::HashMap<FastFileStatKey, String>>,
> = std::sync::OnceLock::new();

pub(crate) fn clear_cow_zygote_pool() {
    // Drop worktree CoW forks before shutting down their base masters.
    if let Some(wts) = COW_POOL_WORKTREES.get() {
        let drained: Vec<_> = {
            let mut g = wts.lock().unwrap_or_else(|e| e.into_inner());
            g.drain().map(|(_, v)| v).collect()
        };
        for wt in drained {
            let fork_parts = wt
                .lock()
                .ok()
                .map(|att| (att.active_fork_pid.clone(), att.fork_worker.clone()));
            if let Some((pid_atom, fw)) = fork_parts {
                pid_atom.store(0, std::sync::atomic::Ordering::Relaxed);
                if let Ok(mut slot) = fw.lock() {
                    *slot = None;
                }
            }
        }
    }
    if let Some(bases) = COW_POOL_BASES.get() {
        bases.lock().unwrap_or_else(|e| e.into_inner()).clear();
    }
    if let Some(vcache) = COW_POOL_VERDICT_CACHE.get() {
        vcache.lock().unwrap_or_else(|e| e.into_inner()).clear();
    }
    if let Some(audited) = COW_POOL_AUDITED_CLOSURES.get() {
        audited.lock().unwrap_or_else(|e| e.into_inner()).clear();
    }
    if let Some(id_memo) = COW_DECL_IDENTITY_MEMO.get() {
        id_memo.lock().unwrap_or_else(|e| e.into_inner()).clear();
    }
}

/// H2.3: what a bounded queue run left one pooled worker as, deciding whether it may go
/// back to `ZYGOTE_POOL`: `Unused` = never ran a request (exactly as acquired); `Healthy`
/// = its last request replied and the reply qualifies for pooling; `Dead` = its last
/// request crashed, timed out, or disqualified the worker (runtime panic, failed import).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum QueueWorkerFate {
    Unused,
    Healthy,
    Dead,
}

/// H2.3 (parallel replay under the RAM budget): run `jobs` indexed requests over the given
/// workers, at most `workers.len()` concurrently, each worker pulling the next request
/// index from a shared queue so a slow request never idles the other workers. Results come
/// back indexed by request — deterministic order whatever the completion order. A result
/// `is_fatal` stops the queue (requests already running finish; never-started slots stay
/// `None`), so the caller fails closed exactly as a serial loop would at its first fatal
/// request; a `Dead` fate retires only that worker, and the rest keep draining the queue.
/// Workers come back with the fate their last request left them.
pub(super) fn run_request_queue_over_workers<W, T>(
    workers: Vec<W>,
    jobs: usize,
    is_fatal: impl Fn(&T) -> bool + Sync,
    run: impl Fn(&mut W, usize) -> (T, QueueWorkerFate) + Sync,
) -> (Vec<(W, QueueWorkerFate)>, Vec<Option<T>>)
where
    W: Send,
    T: Send,
{
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    let stop = std::sync::atomic::AtomicBool::new(false);
    let results: Vec<std::sync::Mutex<Option<T>>> =
        (0..jobs).map(|_| std::sync::Mutex::new(None)).collect();
    let finished_workers = std::thread::scope(|s| {
        let (next_idx, stop, results, is_fatal, run) = (&next_idx, &stop, &results, &is_fatal, &run);
        let handles: Vec<_> = workers
            .into_iter()
            .map(|mut w| {
                s.spawn(move || {
                    let mut fate = QueueWorkerFate::Unused;
                    loop {
                        if stop.load(std::sync::atomic::Ordering::SeqCst) {
                            break;
                        }
                        let idx = next_idx.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                        if idx >= jobs {
                            break;
                        }
                        let (res, new_fate) = run(&mut w, idx);
                        fate = new_fate;
                        let fatal = is_fatal(&res);
                        if let Ok(mut slot) = results[idx].lock() {
                            *slot = Some(res);
                        }
                        if fatal {
                            stop.store(true, std::sync::atomic::Ordering::SeqCst);
                            break;
                        }
                        if fate == QueueWorkerFate::Dead {
                            // This worker is unusable (panic / failed import); the other
                            // workers keep draining the queue.
                            break;
                        }
                    }
                    (w, fate)
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("Zygote request-queue worker thread panicked"))
            .collect::<Vec<_>>()
    });
    let outcomes = results
        .into_iter()
        .map(|m| m.into_inner().ok().flatten())
        .collect();
    (finished_workers, outcomes)
}

/// Split a shard body (without imports) into `(prefix_code, decl_code, prefix_key)` if it contains
/// a non-empty command prefix before the final top-level `theorem` or `lemma` declaration.
pub fn split_body_into_prefix_and_decl(body_code: &str) -> Option<(String, String, String)> {
    if body_code.contains("/-") || body_code.contains("-- namespace _TurboCrossFileShard_") {
        return None;
    }
    let lines: Vec<&str> = body_code.lines().collect();
    if lines.len() < 2 {
        return None;
    }
    let mut last_thm_idx: Option<usize> = None;
    let mut cur_mutual_start: Option<usize> = None;
    for (idx, line) in lines.iter().enumerate() {
        let trimmed = line.split("--").next().unwrap_or(line).trim();
        if cur_mutual_start.is_none() && (trimmed == "mutual" || trimmed.starts_with("mutual ")) {
            cur_mutual_start = Some(idx);
        } else if cur_mutual_start.is_some() && (trimmed == "end" || trimmed.starts_with("end ")) {
            cur_mutual_start = None;
        } else if trimmed.starts_with("theorem ") || trimmed.starts_with("lemma ") {
            last_thm_idx = Some(cur_mutual_start.unwrap_or(idx));
        }
    }
    let split_idx = last_thm_idx?;
    if split_idx == 0 {
        return None;
    }
    let mut has_prefix_cmd = false;
    let mut prev_nonempty = "";
    for &line in &lines[..split_idx] {
        let without_comment = line.split("--").next().unwrap_or(line).trim();
        if !without_comment.is_empty() {
            has_prefix_cmd = true;
            prev_nonempty = without_comment;
        }
    }
    if !has_prefix_cmd
        || prev_nonempty.starts_with("@[")
        || prev_nonempty.starts_with("/--")
        || prev_nonempty.ends_with("-/")
    {
        return None;
    }
    let mut prefix_code = lines[..split_idx].join("\n");
    prefix_code.push('\n');
    let decl_code = format!(
        "{}{}\n",
        "\n".repeat(split_idx),
        lines[split_idx..].join("\n")
    );
    let prefix_key = blake3::hash(prefix_code.trim().as_bytes()).to_hex()[..16].to_string();
    Some((prefix_code, decl_code, prefix_key))
}

/// Split an `evalMode` body (without imports) into `(prefix_key, prefix_code, decl_code)` if it
/// contains a pure declaration prefix before the first top-level evaluation/query command
/// (`#eval`, `#check`, `#reduce`, `#print`, or `#rsgb_`).
/// Prepends `"\n".repeat(split_idx)` to `decl_code` so `Parser.mkInputContext` preserves exact
/// 1-indexed line numbers on every message emitted by `decl_code`.
pub fn split_eval_body_into_prefix_and_cmds(body_code: &str) -> Option<(String, String, String)> {
    if body_code.contains("/-") {
        return None;
    }
    let lines: Vec<&str> = body_code.lines().collect();
    if lines.len() < 2 {
        return None;
    }
    let mut first_eval_idx: Option<usize> = None;
    for (idx, &line) in lines.iter().enumerate() {
        if !line.starts_with(' ') && !line.starts_with('\t') {
            let trimmed = line.trim();
            if trimmed == "#eval"
                || trimmed.starts_with("#eval ")
                || trimmed.starts_with("#eval\t")
                || trimmed.starts_with("#check ")
                || trimmed.starts_with("#reduce ")
                || trimmed.starts_with("#print ")
                || trimmed.starts_with("#rsgb_")
            {
                first_eval_idx = Some(idx);
                break;
            }
        }
    }
    let split_idx = first_eval_idx?;
    if split_idx == 0 {
        return None;
    }
    let mut has_prefix_decl = false;
    let mut prev_nonempty = "";
    for &line in &lines[..split_idx] {
        let without_comment = line.split("--").next().unwrap_or(line).trim();
        if without_comment.is_empty() {
            continue;
        }
        if without_comment.starts_with('#')
            || without_comment.starts_with("run_cmd")
            || without_comment.contains("run_cmd ")
            || without_comment.contains("run_cmd\t")
            || without_comment.starts_with("initialize ")
            || without_comment.starts_with("builtin_initialize ")
        {
            return None;
        }
        has_prefix_decl = true;
        prev_nonempty = without_comment;
    }
    if !has_prefix_decl
        || prev_nonempty.ends_with(" in")
        || prev_nonempty.starts_with("@[")
        || prev_nonempty.starts_with("/--")
        || prev_nonempty.ends_with("-/")
    {
        return None;
    }
    let prefix_code = format!("{}\n", lines[..split_idx].join("\n"));
    let decl_code = format!(
        "{}{}\n",
        "\n".repeat(split_idx),
        lines[split_idx..].join("\n")
    );
    let prefix_key =
        blake3::hash(format!("eval_prefix_v1:{}:{}", prefix_code.len(), prefix_code).as_bytes())
            .to_hex()
            .to_string();
    Some((prefix_key, prefix_code, decl_code))
}

impl ZygoteEvalReply {
    pub(super) fn timed_out_reply(
        eval_mode: bool,
        elab_us: u64,
        timeout_ms: u64,
        peak_rss_mb: u64,
        stderr_tail: String,
        last_request: Option<String>,
    ) -> Self {
        let mut msg = format!("Zygote evaluation timed out after {} ms", timeout_ms);
        if peak_rss_mb > 0 {
            msg.push_str(&format!(" (peak_rss_mb={})", peak_rss_mb));
        }
        if let Some(ref req) = last_request {
            msg.push_str(&format!(" [{}]", req));
        }
        Self {
            kernel_gate_active: !eval_mode,
            import_ok: true,
            elab_us,
            peak_rss_mb,
            errors: vec![msg],
            timed_out: true,
            stderr_tail,
            last_request,
            ..Default::default()
        }
    }

    pub(super) fn crashed_reply_with_diag(eval_mode: bool, diag: WorkerCrashDiagnostics) -> Self {
        Self {
            kernel_gate_active: !eval_mode,
            peak_rss_mb: diag.peak_rss_mb,
            errors: vec![diag.message],
            crashed: true,
            exit_code: diag.exit_code,
            exit_signal: diag.exit_signal,
            stderr_tail: diag.stderr_tail,
            last_request: diag.last_request,
            ..Default::default()
        }
    }
}

/// Error a worker reports (and this host adds) once a Lean runtime panic made it unusable.
pub(super) const RUNTIME_PANIC_ERR: &str =
    "[TurboLean.ZygoteWorker] runtime panic; worker environment is unusable";

/// Mirrors `TurboLean.ZygoteWorker.isRuntimePanicText`: Lean panic output or `EnvExtension`
/// corruption, not any mention of the word `PANIC`.
pub(super) fn is_runtime_panic_text(s: &str) -> bool {
    RUNTIME_PANIC_SIGNATURES.iter().any(|m| s.contains(m))
}

pub(super) const RUNTIME_PANIC_SIGNATURES: [&str; 3] = [
    "PANIC at ",
    "INTERNAL PANIC",
    "invalid environment extension",
];

/// H2.3: the one pool-eligibility predicate for every arm — a reply that fails this
/// retires its worker: a failed import, an `importsCsv changed` renegotiation, or a Lean
/// runtime panic that poisoned the worker environment.
pub(super) fn reply_disqualifies_worker(rep: &ZygoteEvalReply) -> bool {
    !rep.import_ok
        || rep
            .errors
            .iter()
            .any(|e| e == RUNTIME_PANIC_ERR || e.contains("importsCsv changed"))
}

/// H2.3: the subset of disqualifying replies that stop a whole fan-out: a failed import
/// or an `importsCsv changed` renegotiation poisons every slice against this closure. A
/// runtime panic is specific to the slice that tripped it — the worker retires, and the
/// other slices still need checking.
pub(super) fn reply_stops_the_fanout(rep: &ZygoteEvalReply) -> bool {
    !rep.import_ok || rep.errors.iter().any(|e| e.contains("importsCsv changed"))
}

/// Fails a reply whose worker hit a runtime panic (reported, in its messages, or seen on the
/// worker's stderr during the request); returns whether the worker must be discarded.
pub(super) fn mark_runtime_panic(rep: &mut ZygoteEvalReply, stderr_panic: bool) -> bool {
    let reported = rep.errors.iter().any(|e| e == RUNTIME_PANIC_ERR);
    if !reported && !stderr_panic && !rep.messages.iter().any(|m| is_runtime_panic_text(m)) {
        return false;
    }
    rep.ok = false;
    rep.import_ok = true;
    if !reported {
        rep.errors.push(RUNTIME_PANIC_ERR.to_string());
    }
    true
}

pub(super) fn collect_worker_exit_status(
    child: &mut std::process::Child,
) -> Option<std::process::ExitStatus> {
    let mut status_opt = child.try_wait().ok().flatten();
    if status_opt.is_none() {
        for _ in 0..10 {
            std::thread::sleep(std::time::Duration::from_millis(2));
            if let Ok(Some(st)) = child.try_wait() {
                status_opt = Some(st);
                break;
            }
        }
    }
    let st = status_opt?;
    crate::shm_cache::record_child_exit_status(st);
    Some(st)
}

impl WorkerCrashDiagnostics {
    /// The crash was recovered (respawned worker answered): withdraw its recorded exit status.
    pub(super) fn forgive(&self) {
        if let Some(st) = self.status.as_ref() {
            crate::shm_cache::forgive_child_exit_status(st);
        }
    }
}

pub(super) fn snapshot_worker_stderr_tail(buf: &std::sync::Arc<std::sync::Mutex<Vec<u8>>>) -> String {
    buf.lock()
        .ok()
        .map(|g| String::from_utf8_lossy(&g).trim().to_string())
        .unwrap_or_default()
}

pub(super) fn build_worker_crash_diagnostics(
    worker: &mut ZygoteChild,
    reason: &str,
    peak_rss_mb: u64,
    last_request: &str,
) -> WorkerCrashDiagnostics {
    let status = if worker.sandboxed {
        None // Drop owns the group leader until the entire sandbox has been killed.
    } else {
        worker.child.as_mut().and_then(collect_worker_exit_status)
    };
    let exit_code = status.and_then(|st| st.code());
    #[cfg(unix)]
    let exit_signal = {
        use std::os::unix::process::ExitStatusExt;
        status.and_then(|st| st.signal())
    };
    #[cfg(not(unix))]
    let exit_signal: Option<i32> = None;
    let stderr_tail = snapshot_worker_stderr_tail(&worker.stderr_tail);
    let mut details: Vec<String> = Vec::new();
    if let Some(code) = exit_code {
        details.push(format!("exit_code={}", code));
    }
    if let Some(sig) = exit_signal {
        details.push(format!("signal={}", sig));
    }
    if peak_rss_mb > 0 {
        details.push(format!("peak_rss_mb={}", peak_rss_mb));
    }
    if !last_request.is_empty() {
        details.push(format!("request={}", last_request));
    }
    let mut message = if details.is_empty() {
        reason.to_string()
    } else {
        format!("{} ({})", reason, details.join(", "))
    };
    if !stderr_tail.is_empty() {
        message.push_str(": ");
        message.push_str(&stderr_tail);
    }
    // #794: a worker under the `--max-memory-mb` cap that died allocating (Lean's `INTERNAL
    // PANIC: out of memory`, exit 1) or by a signal names the cap and the knobs that raise it.
    if let Some(mb) = worker.rlimit_mb {
        message.push_str(&match status {
            Some(st) => ReplayWorkerBudget::memory_kill_note(&st, &stderr_tail, Some(mb)),
            None if stderr_tail.to_ascii_lowercase().contains("out of memory") => format!(
                "\nworker failed to allocate under the per-worker memory cap of {mb} MiB \
                 (RLIMIT_DATA from --max-memory-mb / TURBO_LEAN_MAX_MEMORY_MB); raise the \
                 budget or lower the worker count"
            ),
            None => String::new(),
        });
    }
    WorkerCrashDiagnostics {
        message,
        status,
        exit_code,
        exit_signal,
        stderr_tail,
        peak_rss_mb,
        last_request: (!last_request.is_empty()).then(|| last_request.to_string()),
    }
}

pub fn parse_zygote_import_entry(raw_entry: &str) -> Option<(String, bool, bool, bool)> {
    let trimmed = raw_entry.trim();
    if trimmed.is_empty()
        || trimmed == "__PRELUDE__"
        || trimmed == "__MODULE__"
        || trimmed == "__HEADER_ERR__"
    {
        return None;
    }
    if let Some((flags, mod_name)) = trimmed.split_once('@') {
        let m = mod_name.trim();
        if m.is_empty() {
            return None;
        }
        return Some((
            m.to_string(),
            flags.contains('p'),
            flags.contains('m'),
            flags.contains('a'),
        ));
    }
    Some((trimmed.to_string(), true, false, false))
}

/// Split a Lean shard source into `(imports_csv, body_without_imports)` while preserving line numbers and import order.
pub fn split_shard_for_zygote(shard_source: &str) -> (String, String) {
    let hdr = crate::module_builder::parse_header_info(shard_source);
    if hdr.header_error.is_some() {
        let mut body = shard_source.to_string();
        if !body.ends_with('\n') {
            body.push('\n');
        }
        return ("__HEADER_ERR__".to_string(), body);
    }

    let body_offset = hdr.body_byte_offset.min(shard_source.len());
    let header_slice = &shard_source[..body_offset];
    let rest_slice = &shard_source[body_offset..];
    let header_newlines = header_slice
        .as_bytes()
        .iter()
        .filter(|&&b| b == b'\n')
        .count();
    let mut body = String::with_capacity(header_newlines + rest_slice.len() + 1);
    for _ in 0..header_newlines {
        body.push('\n');
    }
    body.push_str(rest_slice);
    if !body.ends_with('\n') {
        body.push('\n');
    }

    let can_use_plain_legacy_csv = !hdr.is_module
        && hdr
            .import_specs
            .iter()
            .all(|s| s.module == "Init" || (s.is_exported && !s.is_meta && !s.import_all));
    if can_use_plain_legacy_csv {
        let explicit: Vec<String> = hdr
            .import_specs
            .iter()
            .skip(if hdr.has_prelude { 0 } else { 2 })
            .map(|s| s.module.clone())
            .collect();
        let mut deduped: Vec<String> = Vec::with_capacity(explicit.len());
        let mut seen = std::collections::HashSet::new();
        for m in explicit {
            if seen.insert(m.clone()) {
                deduped.push(m);
            }
        }
        if hdr.has_prelude && !deduped.is_empty() {
            deduped.insert(0, "__PRELUDE__".to_string());
        }
        let imports_csv = if deduped.is_empty() {
            if hdr.has_prelude {
                "__PRELUDE__".to_string()
            } else {
                "Init".to_string()
            }
        } else {
            deduped.join(",")
        };
        return (imports_csv, body);
    }

    let mut entries: Vec<String> = Vec::with_capacity(hdr.import_specs.len() + 1);
    if hdr.is_module {
        entries.push("__MODULE__".to_string());
    }
    if hdr.import_specs.is_empty() {
        entries.push("__PRELUDE__".to_string());
    } else {
        for spec in &hdr.import_specs {
            let mut flags = String::new();
            if spec.is_exported {
                flags.push('p');
            }
            if spec.is_meta {
                flags.push('m');
            }
            if spec.import_all {
                flags.push('a');
            }
            if flags == "p" && !hdr.is_module {
                entries.push(spec.module.clone());
            } else {
                entries.push(format!("{}@{}", flags, spec.module));
            }
        }
    }
    (entries.join(","), body)
}

/// True iff `path` is a non-symlink entry of the expected kind, owned by the effective uid,
/// with no group/other write access (directories additionally no group/other access).
#[cfg(unix)]
pub(super) fn owned_private_entry(path: &Path, want_dir: bool) -> bool {
    use std::os::unix::fs::MetadataExt;
    let Ok(m) = fs::symlink_metadata(path) else {
        return false;
    };
    let mask = if want_dir { 0o077 } else { 0o022 };
    let kind_ok = if want_dir { m.is_dir() } else { m.is_file() };
    kind_ok && m.uid() == unsafe { libc::geteuid() } && m.mode() & mask == 0
}

#[cfg(not(unix))]
pub(super) fn owned_private_entry(_path: &Path, _want_dir: bool) -> bool {
    true
}

#[cfg(test)]
pub(super) fn owned_private_file(path: &Path) -> bool {
    owned_private_entry(path, false)
}

/// Per-uid `$TMPDIR/turbo_lean_shared_zygote_bins_<uid>` (mode 0700), or `None` when it cannot
/// be created or is not owned by us (e.g. pre-created by another local user).
pub(crate) fn private_shared_zygote_dir() -> Option<PathBuf> {
    private_shared_zygote_dir_in(&std::env::temp_dir())
}

pub(super) fn private_shared_zygote_dir_in(base: &Path) -> Option<PathBuf> {
    private_temp_subdir_in(base, "turbo_lean_shared_zygote_bins")
}

pub(crate) fn private_temp_subdir(prefix: &str) -> Option<PathBuf> {
    private_temp_subdir_in(&std::env::temp_dir(), prefix)
}

pub(super) fn private_temp_subdir_in(base: &Path, prefix: &str) -> Option<PathBuf> {
    #[cfg(unix)]
    let uid = unsafe { libc::geteuid() };
    #[cfg(not(unix))]
    let uid = 0u32;
    #[cfg(unix)]
    let dir = {
        use std::os::unix::fs::DirBuilderExt;
        // Another user must not be able to rename/replace our dir anywhere up the resolved
        // hierarchy: every ancestor must be owned by root or us and may only be
        // group/other-writable when sticky (like the default /tmp).
        let base = fs::canonicalize(base).ok()?;
        if !crate::shm_cache::resolved_ancestors_trusted(&base) {
            return None;
        }
        let dir = base.join(format!("{prefix}_{uid}"));
        match fs::DirBuilder::new().mode(0o700).create(&dir) {
            Ok(()) => {}
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
            Err(_) => return None,
        }
        dir
    };
    #[cfg(not(unix))]
    let dir = {
        let dir = base.join(format!("{prefix}_{uid}"));
        let _ = fs::create_dir_all(&dir);
        dir
    };
    owned_private_entry(&dir, true).then_some(dir)
}

pub(crate) fn ensure_zygote_binary(
    store: &TurboStore,
    lean_bin: &Path,
    env_vars: &std::collections::HashMap<String, String>,
) -> Result<std::path::PathBuf> {
    ensure_zygote_binary_at(&store.root, lean_bin, env_vars)
}

/// State of the proof worker binary for a project's toolchain.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub(crate) enum WorkerStatus {
    Built,
    Building,
    Missing,
}

/// What the one-time worker build usually takes, for progress messages.
const WORKER_BUILD_ESTIMATE_SECS: u64 = 45;

type WorkerInputs = (PathBuf, PathBuf, std::collections::HashMap<String, String>);

/// The store, compiler and environment a check of `project_dir` builds its worker with, or
/// `None` outside a Lean project. The toolchain is resolved exactly as checks resolve it
/// (`lean-toolchain`, then elan).
fn project_worker_inputs(
    project_dir: &Path,
    cache_dir: Option<&Path>,
) -> Result<Option<WorkerInputs>> {
    if !crate::lake_build::find_project_root(project_dir)
        .join("lean-toolchain")
        .is_file()
    {
        return Ok(None);
    }
    let toolchain = crate::lake_build::detect_toolchain(project_dir);
    let tools = crate::module_builder::ToolchainExecutables::resolve(project_dir, &toolchain)?;
    let mut env_vars = std::collections::HashMap::new();
    tools.apply_env(&mut env_vars);
    let store_root = cache_dir.map_or_else(crate::shm_cache::cache_root, Path::to_path_buf);
    Ok(Some((store_root, selected_lean(&tools.lean, &env_vars)?, env_vars)))
}

pub(crate) fn worker_bin_name(
    lean_bin: &Path,
    env_vars: &std::collections::HashMap<String, String>,
) -> String {
    compute_zygote_bin_name(
        lean_bin,
        env_vars.get("ELAN_TOOLCHAIN").map(String::as_str),
        ZYGOTE_EMBEDDED_MODULES,
    )
}

fn worker_status_at(
    store_root: &Path,
    lean_bin: &Path,
    env_vars: &std::collections::HashMap<String, String>,
) -> WorkerStatus {
    let bin_name = worker_bin_name(lean_bin, env_vars);
    let bin_dir = store_root.join("fastcheck_bins");
    if sealed_worker_ok_anchored(Some(store_root), &bin_dir.join(&bin_name))
        || zygote_shared_dir(&bin_dir).is_some_and(|(a, d)| sealed_worker_ok_anchored(a.as_deref(), &d.join(&bin_name)))
    {
        return WorkerStatus::Built;
    }
    let lock_path = zygote_build_lock_path(&bin_dir, &bin_name);
    if matches!(acquire_zygote_lock_anchored(store_root, &lock_path, false, true), Ok(None)) {
        return WorkerStatus::Building;
    }
    WorkerStatus::Missing
}

/// Build the proof worker for `project_dir`'s toolchain, or wait for a build already running,
/// before a request starts its clock: the one-time compile never consumes a request budget.
/// Returns a note for the caller's reply when this call had to build or wait; does nothing
/// outside a Lean project.
pub(crate) fn ensure_worker_for_project(
    project_dir: &Path,
    cache_dir: Option<&Path>,
) -> Result<Option<String>> {
    let Some((store_root, lean_bin, env_vars)) = project_worker_inputs(project_dir, cache_dir)?
    else {
        return Ok(None);
    };
    if worker_status_at(&store_root, &lean_bin, &env_vars) == WorkerStatus::Built {
        return Ok(None);
    }
    let started = std::time::Instant::now();
    ensure_zygote_binary_at(&store_root, &lean_bin, &env_vars)?;
    Ok(Some(format!(
        "waited {:.0} s for the one-time proof worker build for {}",
        started.elapsed().as_secs_f64(),
        zygote_toolchain_label(&lean_bin)
    )))
}

/// One worker build running on a thread of this process, shared by all its waiters.
struct WorkerBuild {
    label: String,
    started: std::time::Instant,
    outcome: std::sync::Mutex<Option<std::result::Result<(), String>>>,
    done: std::sync::Condvar,
}

/// Start building `inputs`' worker on a background thread, or join the build of the same key
/// this process is already running.
fn start_worker_build(inputs: WorkerInputs) -> Result<std::sync::Arc<WorkerBuild>> {
    type Builds = Vec<(PathBuf, String, std::sync::Arc<WorkerBuild>)>;
    static BUILDS: std::sync::Mutex<Builds> = std::sync::Mutex::new(Vec::new());
    let (store_root, lean_bin, env_vars) = inputs;
    let bin_name = worker_bin_name(&lean_bin, &env_vars);
    let mut builds = BUILDS.lock().unwrap_or_else(|e| e.into_inner());
    builds.retain(|(_, _, b)| {
        b.outcome
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .is_none()
    });
    if let Some((_, _, build)) = builds
        .iter()
        .find(|(r, n, _)| *r == store_root && *n == bin_name)
    {
        return Ok(build.clone());
    }
    let build = std::sync::Arc::new(WorkerBuild {
        label: zygote_toolchain_label(&lean_bin),
        started: std::time::Instant::now(),
        outcome: std::sync::Mutex::new(None),
        done: std::sync::Condvar::new(),
    });
    let (shared, key_root) = (build.clone(), store_root.clone());
    std::thread::Builder::new()
        .name("turbo-worker-build".to_string())
        .spawn(move || {
            let result = ensure_zygote_binary_at(&store_root, &lean_bin, &env_vars)
                .map(drop)
                .map_err(|e| format!("{e:#}"));
            if let Err(error) = &result {
                eprintln!("turbo-lean: {error}");
            }
            *shared.outcome.lock().unwrap_or_else(|e| e.into_inner()) = Some(result);
            shared.done.notify_all();
        })?;
    builds.push((key_root, bin_name, build.clone()));
    Ok(build)
}

/// What waiting for a project's proof worker came to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum WorkerWait {
    /// Built, or not a Lean project; `Some(note)` when the caller had to wait for the build.
    Ready(Option<String>),
    /// Still compiling when the wait ended; the build goes on in the background.
    Pending {
        toolchain: String,
        secs_left: u64,
    },
    Failed(String),
}

/// Wait at most `max_wait` for the proof worker of `project_dir`'s toolchain, starting its
/// build in the background if needed and calling `tick` every 5 s while it runs.
pub(crate) fn wait_for_project_worker(
    project_dir: &Path,
    cache_dir: Option<&Path>,
    max_wait: std::time::Duration,
    tick: &mut dyn FnMut(std::time::Duration),
) -> WorkerWait {
    // A project whose toolchain cannot be resolved gets that error from the call itself.
    let Ok(Some(inputs)) = project_worker_inputs(project_dir, cache_dir) else {
        return WorkerWait::Ready(None);
    };
    if worker_status_at(&inputs.0, &inputs.1, &inputs.2) == WorkerStatus::Built {
        return WorkerWait::Ready(None);
    }
    let build = match start_worker_build(inputs) {
        Ok(build) => build,
        Err(error) => return WorkerWait::Failed(format!("{error:#}")),
    };
    let started = std::time::Instant::now();
    loop {
        let outcome = build.outcome.lock().unwrap_or_else(|e| e.into_inner());
        let waited = started.elapsed();
        let slice = max_wait
            .saturating_sub(waited)
            .min(std::time::Duration::from_secs(5));
        let (outcome, _) = build
            .done
            .wait_timeout_while(outcome, slice, |o| o.is_none())
            .unwrap_or_else(|e| e.into_inner());
        match outcome.clone() {
            Some(Ok(())) => {
                return WorkerWait::Ready(Some(format!(
                    "waited {:.0} s for the one-time proof worker build for {}",
                    started.elapsed().as_secs_f64(),
                    build.label
                )))
            }
            Some(Err(error)) => return WorkerWait::Failed(error),
            None if started.elapsed() >= max_wait => {
                return WorkerWait::Pending {
                    toolchain: build.label.clone(),
                    secs_left: WORKER_BUILD_ESTIMATE_SECS
                        .saturating_sub(build.started.elapsed().as_secs())
                        .max(5),
                }
            }
            None => {
                drop(outcome);
                tick(started.elapsed());
            }
        }
    }
}

/// Outcome of launching a detached proof worker build.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Prewarm {
    NotLeanProject,
    AlreadyBuilt,
    AlreadyBuilding,
    /// A detached `turbo-lean prewarm-worker` is building it, logging to this file.
    Started(PathBuf),
}

/// Start the proof worker build for `project_dir`'s toolchain in a detached
/// `turbo-lean prewarm-worker` process and return at once. The process outlives the caller
/// (own session, stdin closed, output appended to `<store>/fastcheck_bins/prewarm.log`).
pub(crate) fn spawn_detached_prewarm(
    project_dir: &Path,
    cache_dir: Option<&Path>,
) -> Result<Prewarm> {
    use std::os::unix::{fs::PermissionsExt, io::{AsRawFd, FromRawFd}};
    let Some((store_root, lean_bin, env_vars)) = project_worker_inputs(project_dir, cache_dir)? else {
        return Ok(Prewarm::NotLeanProject);
    };
    crate::shm_cache::register_store_root(&store_root);
    let wname = worker_bin_name(&lean_bin, &env_vars);
    let log_c = crate::db::c_store_leaf("prewarm.log")?;
    match crate::db::open_store_subdir_fd(&store_root, "fastcheck_bins", false) {
        Ok(fd) => {
            check_reg_or_absent_in_dir(&fd, "prewarm.log")?;
            check_reg_or_absent_in_dir(&fd, &format!(".{wname}.lock"))?;
        }
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(e.into()),
        Err(_) => {}
    }
    match worker_status_at(&store_root, &lean_bin, &env_vars) {
        WorkerStatus::Built => return Ok(Prewarm::AlreadyBuilt),
        WorkerStatus::Building => return Ok(Prewarm::AlreadyBuilding),
        WorkerStatus::Missing => {}
    }
    let (bin_fd, log_path) = (
        ensure_private_store_dir(&store_root, Path::new("fastcheck_bins"))?,
        store_root.join("fastcheck_bins/prewarm.log"),
    );
    check_reg_or_absent_in_dir(&bin_fd, "prewarm.log")?;
    let raw_fd = unsafe {
        libc::openat(bin_fd.as_raw_fd(), log_c.as_ptr(), libc::O_WRONLY | libc::O_CREAT | libc::O_APPEND | libc::O_NOFOLLOW | libc::O_NONBLOCK | libc::O_CLOEXEC, 0o600 as libc::c_uint)
    };
    if raw_fd < 0 { return Err(std::io::Error::last_os_error().into()); }
    let log = unsafe { fs::File::from_raw_fd(raw_fd) };
    let meta = log.metadata()?;
    if !meta.is_file() { return Err(std::io::Error::from_raw_os_error(libc::ELOOP).into()); }
    let fl = unsafe { libc::fcntl(log.as_raw_fd(), libc::F_GETFL) };
    if fl >= 0 { let _ = unsafe { libc::fcntl(log.as_raw_fd(), libc::F_SETFL, fl & !libc::O_NONBLOCK) }; }
    log.set_permissions(fs::Permissions::from_mode(0o600))?;
    if meta.len() > (1 << 20) { log.set_len(0)?; }
    let mut cmd = Command::new(std::env::current_exe()?);
    cmd.arg("prewarm-worker")
        .arg("--project-dir")
        .arg(project_dir);
    if let Some(dir) = cache_dir {
        cmd.arg("--cache-dir").arg(dir);
    }
    cmd.stdin(std::process::Stdio::null())
        .stdout(log.try_clone()?)
        .stderr(log);
    spawn_and_reap_prewarm(cmd)?;
    Ok(Prewarm::Started(log_path))
}

fn spawn_and_reap_prewarm(mut cmd: Command) -> std::io::Result<u32> {
    #[cfg(unix)]
    unsafe {
        std::os::unix::process::CommandExt::pre_exec(&mut cmd, || {
            if libc::setsid() < 0 {
                return Err(std::io::Error::last_os_error());
            }
            Ok(())
        });
    }
    // setsid leaves MCP as the parent until it exits.
    let mut child = cmd.spawn()?;
    let pid = child.id();
    std::thread::spawn(move || {
        let _ = child.wait();
    });
    Ok(pid)
}

pub(crate) fn compiler_failure(source: &Path, out: &std::process::Output) -> anyhow::Error {
    anyhow::anyhow!(
        "`lean -c` failed on {}:\n{}\n{}",
        source.display(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

pub(crate) fn ensure_zygote_binary_at(
    store_root: &Path,
    lean_bin: &Path,
    env_vars: &std::collections::HashMap<String, String>,
) -> Result<std::path::PathBuf> {
    let tools = worker_toolchain(lean_bin, env_vars)?;
    let lean_bin = tools.lean.as_path();
    let label = zygote_toolchain_label(lean_bin);
    let bin_name = worker_bin_name(lean_bin, env_vars);
    let bin_dir = store_root.join("fastcheck_bins");
    let bin_fd = ensure_private_store_dir(store_root, Path::new("fastcheck_bins"))?;
    let fail_leaf = format!(".{bin_name}.failed");
    check_reg_or_absent_in_dir(&bin_fd, &fail_leaf)?;
    check_reg_or_absent_in_dir(&bin_fd, &format!(".{bin_name}.lock"))?;
    let _ = crate::db::read_in_store_subdir(store_root, "fastcheck_bins", &fail_leaf)?;
    let _lifecycle = lifecycle_lock(false)?;
    let cached_bin = bin_dir.join(&bin_name);
    if sealed_worker_ok_anchored(Some(store_root), &cached_bin) {
        return Ok(cached_bin);
    }

    // The shared dir lives in world-writable $TMPDIR: only use it when it is a private,
    // euid-owned 0700 directory, and only execute sealed regular files we own.
    let shared_pair = zygote_shared_dir(&bin_dir);
    let shared_anchor = shared_pair.as_ref().and_then(|(a, _)| a.as_deref());
    let shared_bin = shared_pair.as_ref().map(|(_, d)| d.join(&bin_name));
    // One build per key: concurrent callers (a prewarm, a check, an audit) wait for it.
    let lock_path = zygote_build_lock_path(&bin_dir, &bin_name);
    let wait_started = std::time::SystemTime::now();
    let mut waited = false;
    let _lock_guard = match acquire_zygote_lock_anchored(store_root, &lock_path, true, true)? {
        Some(guard) => Some(guard),
        None => {
            waited = true;
            if !shared_bin.as_ref().is_some_and(|b| sealed_worker_ok_anchored(shared_anchor, b)) {
                eprintln!("turbo-lean: waiting for the proof worker build for {label} to finish…");
            }
            acquire_zygote_lock_anchored(store_root, &lock_path, true, false)?
        }
    };

    if sealed_worker_ok_anchored(Some(store_root), &cached_bin) {
        return Ok(cached_bin);
    }
    // Missing, unsealed, or no longer matching its seal (e.g. truncated by a crash).
    remove_sealed_anchored(Some(store_root), &cached_bin)?;
    if let Some(shared_bin) = shared_bin.as_ref().filter(|b| sealed_worker_ok_anchored(shared_anchor, b)) {
        if publish_sealed_anchored(Some(store_root), shared_bin, &cached_bin).is_ok()
            && sealed_worker_ok_anchored(Some(store_root), &cached_bin)
        {
            return Ok(cached_bin);
        }
        return Ok(shared_bin.clone());
    }
    if let Some(error) = failed_worker_build(&bin_name) {
        let mins = FAILED_BUILD_RETRY_AFTER.as_secs() / 60;
        anyhow::bail!("{error} (this process retries the build at most every {mins} min)");
    }
    // The build we waited for failed: report its error instead of compiling again.
    if waited {
        let mut prev_fail = crate::db::read_in_store_subdir(store_root, "fastcheck_bins", &fail_leaf)?;
        if prev_fail.is_none() {
            if let Some((lroot, lsub)) = split_lock_root_sub(&lock_path).filter(|(r, s)| r.join(s) != bin_dir) {
                prev_fail = crate::db::read_in_store_subdir(&lroot, &lsub, &fail_leaf)?;
            }
        }
        if let Some((raw, meta)) = prev_fail {
            if meta.modified().is_ok_and(|t| t >= wait_started) {
                if let Ok(error) = String::from_utf8(raw) {
                    remember_failed_worker_build(&bin_name, &error);
                    anyhow::bail!("{error}");
                }
            }
        }
    }

    eprintln!(
        "turbo-lean: building the proof worker for {label} (one-time, ~{WORKER_BUILD_ESTIMATE_SECS} s)…"
    );
    let tmp_id = next_tmp_id();
    let scratch_name = format!(".zygote_build_{}", tmp_id);
    let _ = crate::db::child_directory(&bin_fd, std::ffi::OsStr::new(&scratch_name), true)?;
    drop(bin_fd);
    let scratch_dir = bin_dir.join(&scratch_name);
    let _scratch_guard = WorkerScratchGuard(store_root.to_path_buf(), scratch_name);
    let tmp_bin = scratch_dir.join(format!(".{}.{}.tmp", bin_name, tmp_id));
    let built = compile_embedded_zygote_modules(&scratch_dir, &tmp_bin, lean_bin, &tools.leanc, env_vars, ZYGOTE_EMBEDDED_MODULES, &tmp_id)
        .and_then(|_| {
            if let Some(sb) = &shared_bin { let _ = publish_sealed_anchored(shared_anchor, &tmp_bin, sb); }
            publish_sealed_anchored(Some(store_root), &tmp_bin, &cached_bin)
        });
    match built {
        Ok(()) => {
            let _ = crate::db::unlink_in_store_subdir(store_root, "fastcheck_bins", &fail_leaf, false)?;
            if let Some((lroot, lsub)) = split_lock_root_sub(&lock_path).filter(|(r, s)| r.join(s) != bin_dir) {
                let _ = crate::db::unlink_in_store_subdir(&lroot, &lsub, &fail_leaf, false);
            }
            Ok(cached_bin)
        }
        Err(error) => {
            let err_msg = format!("the proof worker build for {label} failed: {error:#}\n{ZYGOTE_COMPILE_ENV_NOTE}");
            remember_failed_worker_build(&bin_name, &err_msg);
            crate::db::write_in_store_subdir_durable(store_root, "fastcheck_bins", &fail_leaf, 0o600, err_msg.as_bytes())?;
            if let Some((lroot, lsub)) = split_lock_root_sub(&lock_path).filter(|(r, s)| r.join(s) != bin_dir) {
                let _ = crate::db::write_in_store_subdir_durable(&lroot, &lsub, &fail_leaf, 0o600, err_msg.as_bytes());
            }
            Err(anyhow::anyhow!(err_msg))
        }
    }
}

pub(crate) fn poison_gate_plugin_filename(poison_eval: bool) -> &'static str {
    if cfg!(target_os = "macos") {
        if poison_eval {
            "libTurboPoisonGateStrict.dylib"
        } else {
            "libTurboPoisonGate.dylib"
        }
    } else if cfg!(target_os = "windows") {
        if poison_eval {
            "TurboPoisonGateStrict.dll"
        } else {
            "TurboPoisonGate.dll"
        }
    } else if poison_eval {
        "libTurboPoisonGateStrict.so"
    } else {
        "libTurboPoisonGate.so"
    }
}

/// Cache key of a poison-gate plugin: the worker's key ([`compute_zygote_bin_name`]: recipe,
/// target, toolchain identity) over the plugin source as its one module.
pub(crate) fn compute_poison_gate_plugin_key(
    lean_bin: &Path,
    toolchain: Option<&str>,
    poison_eval: bool,
) -> String {
    let variant = if poison_eval { "strict" } else { "base" };
    let plugin = EmbeddedZygoteModule {
        module: poison_gate_module(poison_eval),
        rel_path: poison_gate_plugin_filename(poison_eval),
        src: POISON_GATE_PLUGIN_LEAN_SRC,
        emit_olean: false,
        c_opt: "-O2",
    };
    let key = compute_zygote_bin_name(lean_bin, toolchain, &[plugin]);
    format!("poison_gate_{variant}_{}", &key["turbo_zygote_".len()..])
}

fn poison_gate_module(poison_eval: bool) -> &'static str {
    if poison_eval {
        "TurboPoisonGateStrict"
    } else {
        "TurboPoisonGate"
    }
}

/// Compile and cache the in-process stock-`lean` `--plugin` shared library (`poison_gate_plugin.lean`)
/// for the target toolchain. When `poison_eval` is `true`, `#eval`, `#eval!`, and `#exit` are
/// poisoned in addition to `run_cmd`, `run_elab`, and `run_meta`. Built, sealed and locked like
/// the worker binary, with the same pinned compile environment.
pub(crate) fn ensure_poison_gate_plugin_at(
    store_root: &Path,
    lean_bin: &Path,
    env_vars: &std::collections::HashMap<String, String>,
    poison_eval: bool,
) -> Result<PathBuf> {
    let tools = worker_toolchain(lean_bin, env_vars)?;
    let lean_bin = tools.lean.as_path();
    let key = compute_poison_gate_plugin_key(
        lean_bin,
        env_vars.get("ELAN_TOOLCHAIN").map(String::as_str),
        poison_eval,
    );
    let lib_filename = poison_gate_plugin_filename(poison_eval);
    let mod_stem = poison_gate_module(poison_eval);

    let bin_dir = store_root.join("fastcheck_bins");
    let bin_fd = ensure_private_store_dir(store_root, Path::new("fastcheck_bins"))?;
    let fail_leaf = format!(".{key}.failed");
    check_reg_or_absent_in_dir(&bin_fd, &fail_leaf)?;
    check_reg_or_absent_in_dir(&bin_fd, &format!(".{key}.lock"))?;
    let _ = crate::db::read_in_store_subdir(store_root, "fastcheck_bins", &fail_leaf)?;
    let _lifecycle = lifecycle_lock(false)?;
    let plugin_rel = Path::new("fastcheck_bins").join(&key);
    let _ = ensure_private_store_dir(store_root, &plugin_rel)?;
    let plugin_dir = bin_dir.join(&key);
    let cached_plugin = plugin_dir.join(lib_filename);
    let canon_cached_plugin = |sr: &Path, fallback: PathBuf| -> PathBuf {
        sr.canonicalize().map(|r| r.join("fastcheck_bins").join(&key).join(lib_filename)).unwrap_or(fallback)
    };
    if sealed_worker_ok_anchored(Some(store_root), &cached_plugin) {
        return Ok(canon_cached_plugin(store_root, cached_plugin));
    }

    let shared_plugin_dir = private_shared_zygote_dir()
        .map(|d| d.join(&key))
        .filter(|sub| ensure_private_dir(sub).is_ok());
    let shared_plugin = shared_plugin_dir.as_ref().map(|d| d.join(lib_filename));
    let lock_path = zygote_build_lock_path(&bin_dir, &key);
    let _lock_guard = acquire_zygote_lock_anchored(store_root, &lock_path, true, false)?;

    if sealed_worker_ok_anchored(Some(store_root), &cached_plugin) {
        return Ok(canon_cached_plugin(store_root, cached_plugin));
    }
    remove_sealed_anchored(Some(store_root), &cached_plugin)?;
    if let Some(sp) = shared_plugin.as_ref().filter(|b| sealed_worker_ok_anchored(None, b)) {
        if publish_sealed_anchored(Some(store_root), sp, &cached_plugin).is_ok()
            && sealed_worker_ok_anchored(Some(store_root), &cached_plugin)
        {
            return Ok(canon_cached_plugin(store_root, cached_plugin));
        }
        return Ok(sp.canonicalize().unwrap_or_else(|_| sp.clone()));
    }

    let tmp_id = next_tmp_id();
    let scratch_name = format!(".poison_plugin_build_{}", tmp_id);
    let _ = crate::db::child_directory(&bin_fd, std::ffi::OsStr::new(&scratch_name), true)?;
    drop(bin_fd);
    let scratch_dir = bin_dir.join(&scratch_name);
    let _scratch_guard = WorkerScratchGuard(store_root.to_path_buf(), scratch_name);

    let rendered_src = if poison_eval {
        let patched = POISON_GATE_PLUGIN_LEAN_SRC.replacen(
            "def poisonEvalEnabled : Bool := false",
            "def poisonEvalEnabled : Bool := true",
            1,
        );
        anyhow::ensure!(
            patched.contains("def poisonEvalEnabled : Bool := true"),
            "Internal error: PoisonGatePlugin.lean missing `poisonEvalEnabled` toggle"
        );
        patched
    } else {
        POISON_GATE_PLUGIN_LEAN_SRC.to_string()
    };

    let lean_file = scratch_dir.join(format!("{mod_stem}.lean"));
    let c_file = scratch_dir.join(format!("{mod_stem}.c"));
    let tmp_out = scratch_dir.join(format!(".{}.{}.tmp", lib_filename, tmp_id));
    fs::write(&lean_file, rendered_src.as_bytes())?;

    let tc_lib_lean = lean_bin
        .parent()
        .and_then(|b| b.parent())
        .map(|tc| tc.join("lib").join("lean"))
        .filter(|p| p.exists());
    let compile_env = zygote_compile_env(lean_bin, env_vars, None);
    let built: Result<()> = (|| {
        let c_gen_out = zygote_compile_command(lean_bin, &scratch_dir, &compile_env)
            .arg(format!("--root={}", scratch_dir.display()))
            .arg("-c")
            .arg(&c_file)
            .arg(&lean_file)
            .output()
            .context("Failed to compile PoisonGatePlugin.lean to C")?;
        if !c_gen_out.status.success() {
            return Err(compiler_failure(&lean_file, &c_gen_out).context(ZYGOTE_COMPILE_ENV_NOTE));
        }

        let mut link_cmd = zygote_compile_command(&tools.leanc, &scratch_dir, &compile_env);
        link_cmd.args(["-O2", "-DLEAN_EXPORTING", "-shared", "-fPIC"]).arg(&c_file).arg("-lleanshared").arg("-o").arg(&tmp_out);
        if let Some(ref tc_ll) = tc_lib_lean { link_cmd.arg(format!("-Wl,-rpath,{}", tc_ll.display())); }
        let link_out = link_cmd.output().context("Failed to link PoisonGatePlugin shared library via `leanc -shared`")?;
        if !link_out.status.success() {
            anyhow::bail!("`leanc -shared` failed on PoisonGatePlugin:\n{}\n{}\n{ZYGOTE_COMPILE_ENV_NOTE}", String::from_utf8_lossy(&link_out.stdout), String::from_utf8_lossy(&link_out.stderr));
        }
        if let Some(sp) = &shared_plugin { let _ = publish_sealed_anchored(None, &tmp_out, sp); }
        publish_sealed_anchored(Some(store_root), &tmp_out, &cached_plugin)
    })();
    match built {
        Ok(()) => {
            let _ = crate::db::unlink_in_store_subdir(store_root, "fastcheck_bins", &fail_leaf, false)?;
            Ok(canon_cached_plugin(store_root, cached_plugin))
        }
        Err(err) => {
            crate::db::write_in_store_subdir_durable(store_root, "fastcheck_bins", &fail_leaf, 0o600, format!("{err:#}").as_bytes())?;
            Err(err)
        }
    }
}

/// Build both `--allow-macro-cmd` poison-gate plugins for `project_dir`'s toolchain (which one
/// a request loads depends on its source) before a request clock starts, in `store_root` (audits)
/// and the user cache root (declaration identity probes).
pub(crate) fn ensure_poison_plugins_for_project(
    project_dir: &Path,
    store_root: &Path,
) -> Result<()> {
    if let Some((_, lean_bin, env_vars)) = project_worker_inputs(project_dir, None)? {
        let user_root = crate::shm_cache::cache_root();
        let mut roots = vec![store_root.to_path_buf()];
        if user_root != store_root {
            roots.push(user_root);
        }
        for root in &roots {
            for poison_eval in [false, true] {
                ensure_poison_gate_plugin_at(root, &lean_bin, &env_vars, poison_eval)?;
            }
        }
    }
    Ok(())
}

/// Resolve the stock-`lean` `--plugin` path when `require_plugin` is `true` (`--allow-macro-cmd`).
/// When `--allow-macro-cmd` is disabled (`require_plugin == false`), Layer 1
/// (`reject_checking_weakening`) already rejects `run_cmd` / `run_elab` / `run_meta` at the CLI
/// boundary, while internal unit tests that invoke low-level shard/probe compilers directly on
/// `run_cmd` fixtures observe unmodified stock-`lean` behavior.
pub(crate) fn resolve_stock_lean_poison_plugin(
    store_root: &Path,
    lean_bin: &Path,
    env_vars: &std::collections::HashMap<String, String>,
    poison_eval: bool,
    require_plugin: bool,
) -> Result<Option<PathBuf>> {
    if !require_plugin {
        return Ok(None);
    }
    ensure_poison_gate_plugin_at(store_root, lean_bin, env_vars, poison_eval).map(Some)
}

/// Compile `modules` (in manifest order) via `lean [-o <olean>] -c` + `leanc <c_opt> -c`
/// inside `scratch_dir`, then link them into `out_bin`. Returns the compile list: the
/// object files in link order, exactly one per manifest entry.
pub(super) fn compile_embedded_zygote_modules(
    scratch_dir: &Path,
    out_bin: &Path,
    lean_bin: &Path,
    leanc_bin: &Path,
    env_vars: &std::collections::HashMap<String, String>,
    modules: &[EmbeddedZygoteModule],
    tmp_id: &str,
) -> Result<Vec<PathBuf>> {
    fs::create_dir_all(scratch_dir)?;
    let tmp_bin = out_bin;
    let tc_lib_lean = lean_bin
        .parent()
        .and_then(|b| b.parent())
        .map(|tc| tc.join("lib").join("lean"))
        .filter(|p| p.exists());
    // Worker imports resolve from the scratch dir and the toolchain only (never a project's
    // `LEAN_PATH`), and no other inherited variable reaches the compilers.
    let compile_env = zygote_compile_env(lean_bin, env_vars, Some(scratch_dir));
    let command = |program: &Path| zygote_compile_command(program, scratch_dir, &compile_env);

    let lean_files = write_zygote_scratch_sources(scratch_dir, modules, tmp_id)?;
    let n = modules.len();
    let idx_by_mod: std::collections::HashMap<&str, usize> = modules
        .iter()
        .enumerate()
        .map(|(i, m)| (m.module, i))
        .collect();
    // Build the exact in-manifest import DAG so independent modules elaborate in parallel
    // while every importer strictly waits for its dependencies' `.olean`s. Each module's
    // `leanc -c` runs asynchronously in the background as soon as its `.c` is emitted.
    let mut deps: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (i, m) in modules.iter().enumerate() {
        for line in m.src.lines() {
            let trimmed = line.trim();
            if let Some(rest) = trimmed.strip_prefix("import ") {
                if let Some(target) = rest.split_whitespace().next() {
                    if let Some(&dep_idx) = idx_by_mod.get(target) {
                        if dep_idx < i && !deps[i].contains(&dep_idx) {
                            deps[i].push(dep_idx);
                        }
                    }
                }
            }
        }
    }
    let mut wave_of: Vec<usize> = vec![0; n];
    let mut max_wave = 0usize;
    for i in 0..n {
        let w = deps[i]
            .iter()
            .map(|&d| wave_of[d] + 1)
            .max()
            .unwrap_or(0);
        wave_of[i] = w;
        max_wave = max_wave.max(w);
    }
    let mut waves: Vec<Vec<usize>> = vec![Vec::new(); if n == 0 { 0 } else { max_wave + 1 }];
    for (i, &w) in wave_of.iter().enumerate() {
        waves[w].push(i);
    }

    let mut obj_files: Vec<PathBuf> = Vec::with_capacity(n);
    let mut c_files: Vec<PathBuf> = Vec::with_capacity(n);
    let mut stems: Vec<String> = Vec::with_capacity(n);
    for m in modules {
        let stem = m.rel_path.trim_end_matches(".lean").replace('/', "_");
        c_files.push(scratch_dir.join(format!("{stem}_{tmp_id}.c")));
        obj_files.push(scratch_dir.join(format!("{stem}_{tmp_id}.o")));
        stems.push(stem);
    }

    let command_ref = &command;
    std::thread::scope(|s| -> Result<()> {
        let mut c_handles: Vec<std::thread::ScopedJoinHandle<'_, Result<()>>> =
            Vec::with_capacity(n);
        for wave in &waves {
            let mut lean_handles: Vec<std::thread::ScopedJoinHandle<'_, Result<usize>>> =
                Vec::with_capacity(wave.len());
            for &i in wave {
                let m = &modules[i];
                let lean_file = &lean_files[i];
                let c_file = &c_files[i];
                lean_handles.push(s.spawn(move || {
                    let mut cmd = command_ref(lean_bin);
                    cmd.arg(format!("--root={}", scratch_dir.display()));
                    if m.emit_olean {
                        let olean_file = zygote_scratch_olean_path(scratch_dir, m);
                        if let Some(parent) = olean_file.parent() {
                            fs::create_dir_all(parent)?;
                        }
                        cmd.arg("-o").arg(olean_file);
                    }
                    let out = cmd
                        .arg("-c")
                        .arg(c_file)
                        .arg(lean_file)
                        .output()
                        .with_context(|| {
                            format!("Failed to compile {} ({}) to C", m.module, m.rel_path)
                        })?;
                    if !out.status.success() {
                        return Err(compiler_failure(Path::new(m.rel_path), &out));
                    }
                    Ok(i)
                }));
            }
            for h in lean_handles {
                let i = h
                    .join()
                    .map_err(|_| anyhow::anyhow!("Zygote `lean -c` worker thread panicked"))??;
                let m = &modules[i];
                let c_file = &c_files[i];
                let obj_file = &obj_files[i];
                let stem = &stems[i];
                c_handles.push(s.spawn(move || {
                    let c_out = command_ref(leanc_bin)
                        .arg(m.c_opt)
                        .arg("-c")
                        .arg(c_file)
                        .arg("-o")
                        .arg(obj_file)
                        .output()
                        .with_context(|| {
                            format!("Failed to compile {stem}.c via `leanc {} -c`", m.c_opt)
                        })?;
                    if !c_out.status.success() {
                        anyhow::bail!(
                            "`leanc {} -c` failed on {stem}.c:\n{}",
                            m.c_opt,
                            String::from_utf8_lossy(&c_out.stderr)
                        );
                    }
                    Ok(())
                }));
            }
        }
        for h in c_handles {
            h.join()
                .map_err(|_| anyhow::anyhow!("Zygote `leanc -c` worker thread panicked"))??;
        }
        Ok(())
    })?;

    let mut link_cmd = command(leanc_bin);
    for obj_file in &obj_files {
        link_cmd.arg(obj_file);
    }
    link_cmd
        .arg("-lleanshared")
        .arg("-lLake_shared")
        .arg("-o")
        .arg(tmp_bin);
    if let Some(tc_lib_lean) = tc_lib_lean {
        link_cmd.arg(format!("-Wl,-rpath,{}", tc_lib_lean.display()));
    }
    let out2 = link_cmd
        .output()
        .context("Failed to link ZygoteWorker binary via `leanc -O3 -lleanshared`")?;
    if !out2.status.success() {
        let _ = fs::remove_file(tmp_bin);
        anyhow::bail!(
            "`leanc -O3 -lleanshared` failed on ZygoteWorker.c:\n{}",
            String::from_utf8_lossy(&out2.stderr)
        );
    }
    Ok(obj_files)
}


/// Kill any remaining owned process whose `/proc/<pid>/environ` carries exact
/// `TURBO_LEAN_PROBE_NONCE=<nonce>` using PID-reuse-safe `pidfd_open` + `pidfd_send_signal(SIGKILL)`.
pub(crate) fn reap_processes_with_nonce(nonce: &str) {
    #[cfg(target_os = "linux")]
    {
        use std::os::fd::{AsRawFd, FromRawFd};
        use std::os::unix::fs::MetadataExt;
        let expected = format!("TURBO_LEAN_PROBE_NONCE={nonce}");
        let euid = unsafe { libc::geteuid() };
        let my_pid = std::process::id();
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(2);
        while std::time::Instant::now() < deadline {
            let mut held: Vec<std::os::fd::OwnedFd> = Vec::new();
            for entry in fs::read_dir("/proc").into_iter().flatten().flatten() {
                let Some(pid) = entry
                    .file_name()
                    .to_str()
                    .and_then(|s| s.parse::<u32>().ok())
                else {
                    continue;
                };
                if pid == my_pid {
                    continue;
                }
                if fs::metadata(entry.path()).map(|m| m.uid()).ok() != Some(euid) {
                    continue;
                }
                let fd = unsafe { libc::syscall(libc::SYS_pidfd_open, pid, 0) };
                if fd < 0 {
                    continue;
                }
                let pidfd = unsafe { std::os::fd::OwnedFd::from_raw_fd(fd as i32) };
                let has_nonce = fs::read(entry.path().join("environ"))
                    .unwrap_or_default()
                    .split(|b| *b == 0)
                    .any(|v| v == expected.as_bytes());
                if !has_nonce {
                    continue;
                }
                let is_zombie = fs::read_to_string(entry.path().join("stat"))
                    .ok()
                    .and_then(|st| st.rsplit_once(") ").map(|(_, rest)| rest.starts_with('Z')))
                    .unwrap_or(false);
                if is_zombie {
                    continue;
                }
                let _ = unsafe {
                    libc::syscall(
                        libc::SYS_pidfd_send_signal,
                        pidfd.as_raw_fd(),
                        libc::SIGKILL,
                        std::ptr::null::<libc::siginfo_t>(),
                        0,
                    )
                };
                held.push(pidfd);
            }
            if held.is_empty() {
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(5));
        }
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = nonce;
    }
}

pub(super) type ZygoteLeanPathKey = (String, String, std::path::PathBuf);

pub(super) static ZYGOTE_LEAN_PATH_CACHE: std::sync::OnceLock<
    std::sync::Mutex<std::collections::HashMap<ZygoteLeanPathKey, String>>,
> = std::sync::OnceLock::new();

pub(super) fn read_line_with_timeout(
    reader: &mut BufReader<WorkerOutput>,
    line: &mut String,
    deadline: std::time::Instant,
) -> std::io::Result<Option<usize>> {
    let mut raw_bytes: Vec<u8> = Vec::new();
    loop {
        if reader.buffer().is_empty() {
            let now = std::time::Instant::now();
            if now >= deadline {
                return Ok(None);
            }
            let rem_ms = deadline
                .duration_since(now)
                .as_millis()
                .min(i32::MAX as u128) as i32;
            #[cfg(unix)]
            {
                use std::os::unix::io::AsRawFd;
                let fd = reader.get_ref().as_raw_fd();
                let mut pfd = libc::pollfd {
                    fd,
                    events: libc::POLLIN,
                    revents: 0,
                };
                let rc = unsafe { libc::poll(&mut pfd, 1, rem_ms.max(1)) };
                if rc == 0 {
                    return Ok(None);
                }
                if rc < 0 {
                    let err = std::io::Error::last_os_error();
                    if err.kind() == std::io::ErrorKind::Interrupted {
                        continue;
                    }
                    return Err(err);
                }
            }
        }
        let available = match reader.fill_buf() {
            Ok(b) => b,
            Err(ref e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        };
        if available.is_empty() {
            if !raw_bytes.is_empty() {
                *line = String::from_utf8_lossy(&raw_bytes).into_owned();
                return Ok(Some(raw_bytes.len()));
            }
            return Ok(Some(0));
        }
        if let Some(nl_pos) = available.iter().position(|&b| b == b'\n') {
            raw_bytes.extend_from_slice(&available[..=nl_pos]);
            reader.consume(nl_pos + 1);
            *line = String::from_utf8_lossy(&raw_bytes).into_owned();
            return Ok(Some(raw_bytes.len()));
        } else {
            let len = available.len();
            raw_bytes.extend_from_slice(available);
            reader.consume(len);
        }
    }
}

pub fn eval_with_zygote_pool(
    store: &TurboStore,
    toolchain: &str,
    req_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    shard_source: &str,
    allow_stub: bool,
) -> Result<ZygoteEvalReply> {
    eval_with_zygote_pool_with_args(
        store,
        toolchain,
        req_lean_path,
        env_vars,
        lean_bin,
        shard_source,
        allow_stub,
        &[],
    )
}

#[allow(clippy::too_many_arguments)]
pub fn eval_with_zygote_pool_with_args(
    store: &TurboStore,
    toolchain: &str,
    req_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    shard_source: &str,
    allow_stub: bool,
    lean_args: &[String],
) -> Result<ZygoteEvalReply> {
    eval_with_zygote_pool_inner(
        store,
        toolchain,
        req_lean_path,
        env_vars,
        lean_bin,
        shard_source,
        allow_stub,
        false,
        None,
        None,
        None,
        lean_args,
        &[],
        false,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn eval_with_zygote_pool_opts(
    store: &TurboStore,
    toolchain: &str,
    req_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    shard_source: &str,
    allow_stub: bool,
    eval_mode: bool,
    file_name: Option<&str>,
    timeout_ms: Option<u64>,
) -> Result<ZygoteEvalReply> {
    eval_with_zygote_pool_opts_with_args(
        store,
        toolchain,
        req_lean_path,
        env_vars,
        lean_bin,
        shard_source,
        allow_stub,
        eval_mode,
        file_name,
        timeout_ms,
        &[],
    )
}

#[allow(clippy::too_many_arguments)]
pub fn eval_with_zygote_pool_opts_with_args(
    store: &TurboStore,
    toolchain: &str,
    req_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    shard_source: &str,
    allow_stub: bool,
    eval_mode: bool,
    file_name: Option<&str>,
    timeout_ms: Option<u64>,
    lean_args: &[String],
) -> Result<ZygoteEvalReply> {
    eval_with_zygote_pool_inner(
        store,
        toolchain,
        req_lean_path,
        env_vars,
        lean_bin,
        shard_source,
        allow_stub,
        eval_mode,
        file_name,
        timeout_ms,
        None,
        lean_args,
        &[],
        false,
        None,
    )
}

/// The cache and executor must agree on the final import search order and artifacts.
pub(crate) struct ResolvedZygoteContext {
    pub(crate) lean_path: String,
    /// What the worker searches: the closure snapshot and the toolchain, when materialized.
    pub(crate) worker_lean_path: String,
    pub(crate) imports_csv: String,
    pub(crate) olean_digest: String,
    /// Worktree-path-independent closure digest (`snap:<manifest>[#inputs:<lake_inputs>]` when
    /// materialized, otherwise `olean_digest`), keying `ZygotePool` and verified-shard dedup across worktrees.
    pub(crate) closure_pool_digest: String,
    pub(crate) host_closure_digest: String,
    pub(crate) toolchain_policy: String,
    pub(crate) lake_inputs_uncacheable: bool,
    pub(crate) identity: String,
    /// The imported closure `identity` was computed from. Its materialized snapshot is all the
    /// worker can import besides the toolchain; without one nothing is cached under `identity`.
    pub(super) closure: ClosureSnapshot,
}

pub(super) fn encode_lean_args_hex(lean_args: &[String]) -> String {
    let filtered = crate::module_builder::filter_allowed_lean_args(lean_args);
    if filtered.is_empty() {
        String::new()
    } else {
        hex_encode_bytes(filtered.join("\n").as_bytes())
    }
}

pub(super) fn encode_fast_map_lines(entries: &[crate::splitter::FastVerifyEntry]) -> String {
    entries
        .iter()
        .map(|e| format!("{}\t{}", e.orig_rooted, e.gen_rooted))
        .collect::<Vec<_>>()
        .join("\n")
}

/// Worker mode flag for a stubbed (`allow_stub`) or strict check of `shard_source`. Named `stub_targets`
/// (the declarations under check) travel as `<allow_stub|strict>:<hex targets>:<hex stubs>[:<hex req>:<hex fast_map>]`,
/// with the stubs the host wrote (`… := sorry` declarations that are not targets). The worker exempts only
/// those, by kernel value and name, never a target; with no named targets it exempts nothing in the final run.
pub(super) fn stub_mode_flag(
    allow_stub: bool,
    stub_targets: &[String],
    extra_stubs: &[String],
    shard_source: &str,
) -> Result<String> {
    let shards = crate::splitter::split_lean_source(shard_source, &[]).shards;
    let fast_map = crate::splitter::FastVerifyMap::parse_and_validate(shard_source, &shards)?;
    let prefix = if allow_stub { "allow_stub" } else { "strict" };
    if stub_targets.is_empty() && fast_map.is_empty() {
        return Ok(prefix.to_string());
    }
    let targets: std::collections::HashSet<String> = stub_targets.iter().cloned().collect();
    let target_canons: std::collections::HashSet<String> = stub_targets
        .iter()
        .map(|t| {
            crate::splitter::canonicalize_lean_name(t.strip_prefix("_root_.").unwrap_or(t.as_str()))
        })
        .collect();
    let mut stubs: Vec<String> = if allow_stub && !stub_targets.is_empty() {
        shards
            .iter()
            .filter(|sh| {
                crate::splitter::strip_lean_comments(&sh.proof_text).trim() == "sorry"
                    && !fast_map.shard_matches_targets(sh, &targets)
            })
            .map(|sh| sh.rooted_name())
            .collect()
    } else {
        Vec::new()
    };
    if allow_stub && !stub_targets.is_empty() {
        for es in extra_stubs {
            let trimmed = es.trim();
            if trimmed.is_empty() {
                continue;
            }
            let canon = crate::splitter::canonicalize_lean_name(
                trimmed.strip_prefix("_root_.").unwrap_or(trimmed),
            );
            if !targets.contains(trimmed) && !target_canons.contains(&canon) {
                stubs.push(trimmed.to_string());
            }
        }
    }
    let targets_hex = hex_encode_bytes(stub_targets.join("\n").as_bytes());
    let stubs_hex = hex_encode_bytes(stubs.join("\n").as_bytes());
    if fast_map.is_empty() {
        Ok(format!("{}:{}:{}", prefix, targets_hex, stubs_hex))
    } else {
        let fmap_hex = hex_encode_bytes(encode_fast_map_lines(fast_map.entries()).as_bytes());
        Ok(format!(
            "{}:{}:{}:{}:{}",
            prefix, targets_hex, stubs_hex, targets_hex, fmap_hex
        ))
    }
}

/// `stub_mode` for one cross-file block of a request: every target still counts for ownership (never
/// exempt), but the block must declare only the targets and fast-verify mappings its own text declares.
pub(super) fn block_stub_mode(stub_mode: &str, stub_targets: &[String], blk: &str) -> Result<String> {
    let (allow_sorry_prefix, inner_mode) = if stub_mode == "allow_sorry" {
        (true, "strict_all")
    } else if let Some(rest) = stub_mode.strip_prefix("allow_sorry+") {
        (true, rest)
    } else {
        (false, stub_mode)
    };
    let wrap = |m: String| {
        if allow_sorry_prefix {
            if m == "strict_all" {
                "allow_sorry".to_string()
            } else {
                format!("allow_sorry+{m}")
            }
        } else {
            m
        }
    };
    let shards = crate::splitter::split_lean_source(blk, &[]).shards;
    let blk_map = crate::splitter::FastVerifyMap::parse_and_validate(blk, &shards)?;
    if !inner_mode.starts_with("allow_stub:") && !inner_mode.starts_with("strict:") {
        if blk_map.is_empty() {
            return Ok(wrap(inner_mode.to_string()));
        }
        let prefix = if inner_mode == "allow_stub" {
            "allow_stub"
        } else {
            "strict"
        };
        let fmap_hex = hex_encode_bytes(encode_fast_map_lines(blk_map.entries()).as_bytes());
        return Ok(wrap(format!("{}::::{}", prefix, fmap_hex)));
    }
    let parts: Vec<&str> = inner_mode.split(':').collect();
    let base_prefix = parts.first().copied().unwrap_or("strict");
    let targets_hex = parts.get(1).copied().unwrap_or("");
    let stubs_hex = parts.get(2).copied().unwrap_or("");
    let required: Vec<&str> = stub_targets
        .iter()
        .filter(|t| {
            let one = std::collections::HashSet::from([(*t).clone()]);
            shards
                .iter()
                .any(|sh| blk_map.shard_matches_targets(sh, &one))
        })
        .map(String::as_str)
        .collect();
    let req_hex = hex_encode_bytes(required.join("\n").as_bytes());
    if blk_map.is_empty() {
        Ok(wrap(format!(
            "{}:{}:{}:{}",
            base_prefix, targets_hex, stubs_hex, req_hex
        )))
    } else {
        let fmap_hex = hex_encode_bytes(encode_fast_map_lines(blk_map.entries()).as_bytes());
        Ok(wrap(format!(
            "{}:{}:{}:{}:{}",
            base_prefix, targets_hex, stubs_hex, req_hex, fmap_hex
        )))
    }
}

#[cfg(test)]
mod worker_embed_tests {
    use super::*;

    fn collect_files(dir: &Path, out: &mut Vec<PathBuf>) {
        for entry in fs::read_dir(dir).unwrap() {
            let entry = entry.unwrap();
            let p = entry.path();
            if p.is_dir() {
                collect_files(&p, out);
            } else {
                out.push(p);
            }
        }
    }

    #[test]
    fn zygote_embedded_modules_sync_order_and_cache_key_sensitivity() {
        let repo_lean = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
        let mut disk_modules: Vec<String> = Vec::new();
        let mut stack = vec![repo_lean.join("TurboLean")];
        while let Some(d) = stack.pop() {
            if !d.is_dir() {
                continue;
            }
            for e in fs::read_dir(&d).unwrap() {
                let p = e.unwrap().path();
                if p.is_dir() {
                    stack.push(p);
                } else if p.extension().and_then(|s| s.to_str()) == Some("lean") {
                    let rel = p.strip_prefix(&repo_lean).unwrap().to_string_lossy().replace('\\', "/");
                    if rel == "TurboLean/Blake3.lean"
                        || rel == "TurboLean/ProvedRuns.lean"
                        || rel == "TurboLean/StatementHash.lean"
                        || rel == "TurboLean/ZygoteFork.lean"
                        || rel == "TurboLean/ZygoteWorker.lean"
                        || rel.starts_with("TurboLean/ZygoteWorker/")
                    {
                        disk_modules.push(rel);
                    }
                }
            }
        }
        disk_modules.sort();
        let mut embedded_rels: Vec<String> = ZYGOTE_EMBEDDED_MODULES
            .iter()
            .map(|m| m.rel_path.to_string())
            .collect();
        let mut embedded_sorted = embedded_rels.clone();
        embedded_sorted.sort();
        assert_eq!(
            embedded_sorted, disk_modules,
            "ZYGOTE_EMBEDDED_MODULES must match on-disk ZygoteWorker + dependency sources"
        );
        embedded_rels.dedup();
        assert_eq!(embedded_rels.len(), ZYGOTE_EMBEDDED_MODULES.len());

        for m in ZYGOTE_EMBEDDED_MODULES {
            assert!(!m.src.is_empty(), "{} must be non-empty", m.module);
            let expected_rel = format!("{}.lean", m.module.replace('.', "/"));
            assert_eq!(m.rel_path, expected_rel);
            if m.module != "TurboLean.ZygoteFork" {
                let disk = fs::read_to_string(repo_lean.join(m.rel_path)).unwrap();
                assert_eq!(m.src, disk, "embedded source drifted from {}", m.rel_path);
            }
        }
        assert_eq!(
            ZYGOTE_EMBEDDED_MODULES.last().map(|m| (m.module, m.emit_olean)),
            Some(("TurboLean.ZygoteWorker", false)),
            "entrypoint TurboLean.ZygoteWorker must be compiled last without emitting over imported .olean"
        );
        assert!(ZYGOTE_EMBEDDED_MODULES[..ZYGOTE_EMBEDDED_MODULES.len() - 1]
            .iter()
            .all(|m| m.emit_olean));

        let known: std::collections::HashSet<&str> =
            ZYGOTE_EMBEDDED_MODULES.iter().map(|m| m.module).collect();
        let mut seen: std::collections::HashSet<&str> = std::collections::HashSet::new();
        for m in ZYGOTE_EMBEDDED_MODULES {
            for line in m.src.lines() {
                let trimmed = line.trim_start();
                if let Some(rest) = trimmed.strip_prefix("import ") {
                    for tok in rest.split_whitespace() {
                        if tok == "public" || tok == "all" || tok == "meta" {
                            continue;
                        }
                        if known.contains(tok) {
                            assert!(
                                seen.contains(tok),
                                "{} imports {} before it appears in ZYGOTE_EMBEDDED_MODULES",
                                m.module,
                                tok
                            );
                        }
                        break;
                    }
                }
            }
            seen.insert(m.module);
        }

        let lean_bin = Path::new("/tmp/fake-lean");
        let base_key = compute_zygote_bin_name(lean_bin, Some("v4.36.0"), ZYGOTE_EMBEDDED_MODULES);
        for idx in 0..ZYGOTE_EMBEDDED_MODULES.len() {
            let mut mutated = ZYGOTE_EMBEDDED_MODULES.to_vec();
            let mut bumped = mutated[idx].src.as_bytes().to_vec();
            bumped[0] ^= 1;
            let bumped_str = Box::leak(String::from_utf8_lossy(&bumped).into_owned().into_boxed_str());
            mutated[idx].src = bumped_str;
            let next_key = compute_zygote_bin_name(lean_bin, Some("v4.36.0"), &mutated);
            assert_ne!(
                base_key, next_key,
                "1-byte edit in {} must change zygote binary cache key",
                ZYGOTE_EMBEDDED_MODULES[idx].module
            );
        }

        let scratch = std::env::temp_dir().join(format!(
            "zygote_embed_pin_{}_{}",
            std::process::id(),
            next_tmp_id()
        ));
        let written = write_zygote_scratch_sources(&scratch, ZYGOTE_EMBEDDED_MODULES, "42").unwrap();
        assert_eq!(written.len(), ZYGOTE_EMBEDDED_MODULES.len());
        let mut on_scratch = Vec::new();
        collect_files(&scratch, &mut on_scratch);
        let mut a = written.clone();
        a.sort();
        on_scratch.sort();
        assert_eq!(a, on_scratch);
        let _ = fs::remove_dir_all(&scratch);
    }

    /// S3b-M: the pure Lean move splits `TurboLean.ZygoteWorker` into dependency-ordered
    /// submodules under `TurboLean/ZygoteWorker/`. Every new submodule must be embedded in
    /// `ZYGOTE_EMBEDDED_MODULES`, in dependency chain order, strictly before the
    /// `TurboLean.ZygoteWorker` entrypoint, emitting an `.olean` for later submodules, and
    /// participating in the zygote binary cache key (a 1-byte source edit must change it).
    #[test]
    fn zygote_worker_split_submodules_manifest_and_cache_key() {
        const SUBMODULES: [&str; 3] = [
            "TurboLean/ZygoteWorker/Env.lean",
            "TurboLean/ZygoteWorker/Wire.lean",
            "TurboLean/ZygoteWorker/KernelAudit.lean",
        ];
        let pos_of = |rel: &str| {
            ZYGOTE_EMBEDDED_MODULES
                .iter()
                .position(|m| m.rel_path == rel)
                .unwrap_or_else(|| panic!("ZYGOTE_EMBEDDED_MODULES entry missing for {rel} (S3b-M submodule split)"))
        };
        let mut prev = 0;
        for rel in SUBMODULES {
            let pos = pos_of(rel);
            assert!(pos > prev, "{rel} must appear in dependency chain order");
            prev = pos;
        }
        let entrypoint = pos_of("TurboLean/ZygoteWorker.lean");
        assert!(
            prev < entrypoint,
            "all ZygoteWorker submodules must precede the TurboLean.ZygoteWorker entrypoint"
        );
        let lean_bin = Path::new("/tmp/fake-lean");
        let base_key = compute_zygote_bin_name(lean_bin, Some("v4.36.0"), ZYGOTE_EMBEDDED_MODULES);
        for rel in SUBMODULES {
            let idx = pos_of(rel);
            let m = &ZYGOTE_EMBEDDED_MODULES[idx];
            assert!(m.emit_olean, "{rel} must emit an .olean for later submodules");
            assert!(!m.src.is_empty(), "{rel} must embed a non-empty source");
            let mut mutated = ZYGOTE_EMBEDDED_MODULES.to_vec();
            let mut bumped = mutated[idx].src.as_bytes().to_vec();
            bumped[0] ^= 1;
            mutated[idx].src =
                Box::leak(String::from_utf8_lossy(&bumped).into_owned().into_boxed_str());
            assert_ne!(
                base_key,
                compute_zygote_bin_name(lean_bin, Some("v4.36.0"), &mutated),
                "1-byte edit in {rel} must change the zygote binary cache key"
            );
        }
    }

    /// H-C4a: the verifier digest is exactly a function of the verifier inputs. Every embedded
    /// module field, the module order, each protocol/semantics version and the toolchain hash
    /// change it; the CLI build epoch (any Rust-only edit) is not an input.
    #[test]
    fn zygote_verifier_digest_changes_with_every_verifier_input_only() {
        let (s, r, c) = VERIFIER_VERSIONS;
        let mods = ZYGOTE_EMBEDDED_MODULES;
        let base = zygote_verifier_digest_from(s, r, c, mods, "tc");
        assert_eq!(base, zygote_verifier_digest("tc"), "no input beyond the explicit ones");
        assert_eq!(base, zygote_verifier_digest_from(s, r, c, &mods.to_vec(), "tc"));
        assert_eq!(base, with_simulated_verifier(VERIFIER_VERSIONS, mods, || zygote_verifier_digest("tc")));
        assert!(!base.contains(crate::TURBO_LEAN_BUILD_EPOCH));
        let mut seen = std::collections::HashSet::from([base]);
        let mut distinct = |d: String, what: &str| assert!(seen.insert(d), "{what} must change the verifier digest");
        distinct(zygote_verifier_digest_from(s, r, c, mods, "tc2"), "toolchain hash");
        distinct(zygote_verifier_digest_from(s + 1, r, c, mods, "tc"), "AUTHORITY_SEMANTICS_VERSION");
        distinct(zygote_verifier_digest_from(s, r + 1, c, mods, "tc"), "ZYGOTE_REPLAY_VERSION");
        distinct(zygote_verifier_digest_from(s, r, c + 1, mods, "tc"), "ZYGOTE_SCANNER_VERSION");
        let edits: [(&str, fn(&mut EmbeddedZygoteModule)); 5] = [
            ("module name", |m| m.module = "TurboLean.Other"),
            ("module path", |m| m.rel_path = "TurboLean/Other.lean"),
            ("olean emission", |m| m.emit_olean = !m.emit_olean),
            ("C optimization level", |m| m.c_opt = "-O1"),
            ("module source", |m| m.src = "-- edited"),
        ];
        for idx in [0, mods.len() / 2, mods.len() - 1] {
            for (what, edit) in edits {
                let mut mutated = mods.to_vec();
                edit(&mut mutated[idx]);
                distinct(zygote_verifier_digest_from(s, r, c, &mutated, "tc"), &format!("{what} of module {idx}"));
            }
            distinct(zygote_verifier_digest_from(s, r, c, &verifier_modules_with_edit(idx, " "), "tc"), "one appended byte");
        }
        let mut reordered = mods.to_vec();
        reordered.swap(0, 1);
        distinct(zygote_verifier_digest_from(s, r, c, &reordered, "tc"), "module order");
        distinct(zygote_verifier_digest_from(s, r, c, &mods[..mods.len() - 1], "tc"), "a dropped module");
    }

    /// C04-07: the Rust verifier-acceptance boundary is exactly these files (never `main.rs` or
    /// any other), each header names exactly one item of the file as it is on disk, and the
    /// verifier digest follows an edit inside an item but not one outside every item.
    #[test]
    fn verifier_rust_boundary_is_pinned() {
        let files: Vec<&str> = VERIFIER_RUST_BOUNDARY.iter().map(|(p, _, _)| *p).collect();
        assert_eq!(
            files,
            [
                "zygote/audit.rs",
                "zygote/spine.rs",
                "zygote/dispatch.rs",
                "zygote/worker.rs",
                "module_builder/freshness.rs",
                "db.rs",
                "module_builder/host_effects.rs",
                "module_builder/dag.rs",
                "splitter.rs",
                "zygote/budget.rs",
                "module_builder/dep_cone.rs",
                "pack/archive.rs",
                "pack/manifest.rs",
                "trusted_tools.rs",
                "zygote/recovery.rs",
                "authority_pack.rs",
                "zygote/digest_index.rs",
                "zygote/closure.rs",
                "../../../lean/TurboLean/PolicyGates.lean",
            ]
        );
        assert!(files.iter().all(|p| !p.ends_with("main.rs")), "a `main.rs` edit must keep authority");
        let src_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
        for (path, src, headers) in VERIFIER_RUST_BOUNDARY {
            assert_eq!(*src, fs::read_to_string(src_dir.join(path)).unwrap(), "{path} is embedded as built");
            if path.ends_with(".lean") {
                assert_eq!(*headers, [VERIFIER_BOUNDARY_WHOLE_FILE], "{path}: a Lean source is hashed whole");
                continue;
            }
            for header in *headers {
                let item = boundary_item_text(src, header)
                    .unwrap_or_else(|| panic!("{path}: `{header}` must name exactly one item"));
                let innermost = header.rsplit(" / ").next().unwrap();
                assert!(item.starts_with(innermost) && (item.ends_with('}') || item.ends_with(';')), "{path}: {item}");
                assert!(item.len() < src.len() / 4, "{path}: `{header}` must not run over the file");
            }
        }
        let base = verifier_rust_boundary_digest(VERIFIER_RUST_BOUNDARY);
        assert_eq!(base, this_build_rust_boundary_digest());
        let edited = |edit: &dyn Fn(&str) -> String| {
            let mut b = VERIFIER_RUST_BOUNDARY.to_vec();
            b[0].1 = Box::leak(edit(b[0].1).into_boxed_str());
            verifier_rust_boundary_digest(&b)
        };
        // Outside every item of `zygote/audit.rs`: authority kept.
        assert_eq!(edited(&|s| format!("// header edit\n{s}\n// trailer edit\n")), base);
        // Inside an acceptance item, and the item renamed away: authority lost.
        let inside = edited(&|s| s.replacen("fn check_module_diagnostics(", "fn check_module_diagnostics(\n// edit\n", 1));
        let renamed = edited(&|s| s.replacen("fn check_module_diagnostics(", "fn check_module_diagnostics_v2(", 1));
        assert!(inside != base && renamed != base && inside != renamed);
        // Any edit of the linked Lean spec gates: authority lost.
        let mut spec_edit = VERIFIER_RUST_BOUNDARY.to_vec();
        let spec = spec_edit.iter_mut().find(|(p, _, _)| p.ends_with("PolicyGates.lean")).unwrap();
        spec.1 = Box::leak(format!("{}\n-- edit\n", spec.1).into_boxed_str());
        assert_ne!(verifier_rust_boundary_digest(&spec_edit), base, "the linked Lean spec gates are hashed");
        let (s, r, c) = VERIFIER_VERSIONS;
        let digest = |boundary: &str| verifier_sources_digest_with(s, r, c, boundary, ZYGOTE_EMBEDDED_MODULES);
        assert_eq!(digest(&base), verifier_sources_digest(s, r, c, ZYGOTE_EMBEDDED_MODULES));
        assert_ne!(digest(&inside), digest(&base), "the verifier digest covers the Rust boundary");
    }

    /// Category 4 of [`AUTHORITY_SEMANTICS_VERSION`]: every crate function a boundary item calls
    /// directly that is not itself in the boundary, reviewed as non-semantic for stored authority
    /// (resource limits, process plumbing, logging, row/cone MAC computation that a stored row is
    /// re-verified against on use, policy values bound per row). `?::name` marks a name the crate
    /// defines more than once (methods such as `new`, `from`); it is pinned by name only.
    const REVIEWED_DIRECT_CALLEES: &[&str] = &[
        "zygote/spine.rs::abort", "?::acquire", "zygote/audit.rs::acquire_bounded",
        "splitter.rs::allowed_ffi_c_symbols_for_module",
        "zygote/budget.rs::append_memory_kill_note", "zygote/dispatch.rs::apply",
        "zygote/budget.rs::apply_worker_rlimit",
        "module_builder/freshness.rs::artifact_hash_shm_allowed", "?::as_ref", "?::as_str",
        "zygote/stall.rs::assess", "zygote/audit.rs::audit_batch_size",
        "zygote/audit.rs::audit_compiled_module_batch_exec_pinned",
        "zygote/budget.rs::audit_timeout_ms", "splitter.rs::audited_pinned_modules_policy",
        "db.rs::authority_row_mac", "?::begin", "zygote/audit.rs::bind_audit_closure",
        "zygote/closure.rs::bind_failure_detail", "?::binding", "module_builder/dag.rs::build_root",
        "zygote/dispatch.rs::build_synthetic_project_config", "db.rs::bytes",
        "zygote/audit.rs::cancel_all", "zygote/audit.rs::cancel_token",
        "module_builder/host_effects.rs::cancelled",
        "module_builder/freshness.rs::canonicalize_dir_cached",
        "module_builder/host_effects.rs::canonicalize_path_with_missing_tail",
        "module_builder/freshness.rs::capture_verified_closure_authority",
        "module_builder/host_effects.rs::carry_failed_chunk_child_status",
        "authority_pack.rs::check_bundle_bounds", "zygote/budget.rs::child_rlimit_mb",
        "zygote/spine.rs::child_status", "module_builder/host_effects.rs::chunk_child_statuses",
        "module_builder/freshness.rs::clone", "zygote/closure.rs::closure_cache_base",
        "module_builder/freshness.rs::closure_memo_is_fresh", "module_builder/dag.rs::cmp",
        "zygote/worker.rs::code", "zygote/spine.rs::collect", "?::command",
        "lake_build/build.rs::commit", "zygote/worker.rs::compiler_failure",
        "module_builder/freshness.rs::compute_env_digest_and_root",
        "db.rs::compute_import_cone_mac", "db.rs::compute_kernel_authority_mac",
        "module_builder/freshness.rs::compute_module_artifact_tier_digests_with_policy",
        "module_builder/dep_cone.rs::cone_store_root_for", "zygote/spine.rs::confirm",
        "zygote/closure.rs::ctime_ns", "splitter.rs::current_policy_identity", "?::default",
        "module_builder/host_effects.rs::deliver", "module_builder/host_effects.rs::delivered",
        "module_builder/dep_cone.rs::dep_cone_keys",
        "module_builder/freshness.rs::disallowed_roots",
        "module_builder/dag.rs::discover_host_installed_lean_githashes", "?::drop",
        "zygote/audit.rs::dump_module_csimp_with_zygote", "phase_timing.rs::elapsed",
        "db.rs::emit_replay_skip_note", "module_builder/freshness.rs::ensure_node_closure",
        "zygote/worker.rs::ensure_zygote_binary_at", "?::enter",
        "zygote/budget.rs::error_names_definite_memory_cap",
        "zygote/budget.rs::error_names_memory_cap", "zygote/audit.rs::estimate",
        "zygote/dispatch.rs::evict_idle_singleflight_locks",
        "splitter.rs::extra_allowed_axiom_patterns", "db.rs::extract_file_stat_tuple",
        "zygote/spine.rs::finish_one", "zygote/recovery.rs::for_attempt",
        "zygote/audit.rs::for_pass", "shm_cache.rs::forgive_child_exit_status", "?::from",
        "zygote/closure.rs::from_meta", "kernel.rs::from_str", "zygote/audit.rs::gate_solo_unit",
        "?::get", "db.rs::get_or_create_verified_replay_hmac_key_checked",
        "module_builder/freshness.rs::host_rss_guard", "zygote/budget.rs::inbound_setting",
        "module_builder/freshness.rs::intern_node", "trusted_tools.rs::invalidate_git_filter_memo",
        "module_builder/freshness.rs::invalidate_memo", "?::is_empty",
        "zygote/closure.rs::is_resolved_toolchain_builtin_with_githash",
        "module_builder/freshness.rs::is_root_module_olean",
        "module_builder/freshness.rs::is_root_olean", "db.rs::is_store_outside_disallowed_roots",
        "module_builder/freshness.rs::is_tc_olean_cached",
        "zygote/closure.rs::is_toolchain_dir_match", "db.rs::is_well_formed",
        "module_builder/dep_cone.rs::lib_dirs", "zygote/audit.rs::live_children", "?::load",
        "module_builder/dep_cone.rs::load_dep_cone_set", "db.rs::load_verified_replay_hmac_key",
        "zygote/spine.rs::lock", "db.rs::mac_eq", "zygote/closure.rs::materialize",
        "zygote/budget.rs::memory_kill_note", "module_builder/freshness.rs::merge_reach_bits",
        "zygote/dispatch.rs::module_name_to_lean_paths",
        "module_builder/dag.rs::module_name_to_rel_slash", "?::new",
        "module_builder/freshness.rs::new_with_extra_root_lib", "?::next",
        "zygote/dispatch.rs::normalized_policy_csv", "splitter.rs::normalized_policy_env_vec",
        "db.rs::note_authority_row", "db.rs::now_unix", "zygote/audit.rs::observe",
        "zygote/audit.rs::observed_mb", "?::of", "module_builder/dag.rs::olean_root_ptr_offset",
        "module_builder/host_effects.rs::olean_search_dirs", "zygote/recovery.rs::on_failure",
        "zygote/recovery.rs::on_success", "?::open",
        "module_builder/dep_cone.rs::open_dep_cone_dir_fd", "module_builder/dep_cone.rs::owner",
        "mcp.rs::parse", "kernel.rs::parse_compiled_csimp_observation_json",
        "kernel.rs::parse_public_signature_csimp_entries",
        "module_builder/freshness.rs::path_olean_stat_sig",
        "zygote/audit.rs::plan_memory_weighted_replay_slices", "zygote/audit.rs::preemption_victim",
        "zygote/audit.rs::preempts", "module_builder/host_effects.rs::probe_bwrap_sandbox",
        "zygote/closure.rs::probe_ctime_fence", "module_builder/freshness.rs::reach_bit_ids",
        "?::read", "zygote/closure.rs::read_file_digest_opts",
        "module_builder/freshness.rs::read_olean_binary_imports_cached",
        "module_builder/dag.rs::read_olean_header_prefix",
        "zygote/budget.rs::reader_timeout_context", "zygote/closure.rs::rebind",
        "zygote/audit.rs::record", "shm_cache.rs::record_child_exit_status",
        "module_builder/publish.rs::record_scheduler_test_event",
        "module_builder/freshness.rs::refresh_replay_hmac_key",
        "splitter.rs::reject_checking_weakening_for_module", "zygote/audit.rs::release",
        "check/identity.rs::remove", "?::replay", "zygote/audit.rs::replay_batch_byte_budget",
        "module_builder/freshness.rs::replay_closure", "zygote/audit.rs::replay_closure_batch_size",
        "zygote/budget.rs::replay_jobs_env", "zygote/audit.rs::replay_memory_budget_mb",
        "zygote/audit.rs::replay_module_cost_lookup", "zygote/audit.rs::replay_preemption_enabled",
        "zygote/spine.rs::replay_spine_enabled", "zygote/audit.rs::replay_stall_window_s",
        "zygote/budget.rs::replay_worker_budget_with_jobs", "zygote/budget.rs::request_policy",
        "module_builder/host_effects.rs::requested", "db.rs::reset_authority_snapshot",
        "?::resolve", "module_builder/freshness.rs::resolve_artifact_bundle_hashes",
        "module_builder/freshness.rs::resolve_module_along_dirs",
        "module_builder/freshness.rs::resolve_module_along_dirs_cached",
        "module_builder/freshness.rs::resolve_module_along_dirs_memoized",
        "module_builder/freshness.rs::resolve_module_olean",
        "module_builder/dag.rs::resolve_olean_along_search_dirs",
        "module_builder/dag.rs::resolve_project_config", "?::retire", "zygote/spine.rs::routes",
        "main.rs::run", "module_builder/host_effects.rs::run_audit_chunk_subprocess_with_csimp",
        "module_builder/host_effects.rs::run_command_with_timeout_pinned_fd",
        "zygote/closure.rs::run_digest_test_hook", "zygote/recovery.rs::rung",
        "module_builder/host_effects.rs::scheduler_audit_batch_size", "?::send",
        "module_builder/host_effects.rs::set", "module_builder/freshness.rs::set_batch_read_only",
        "zygote/audit.rs::set_pid", "zygote/audit.rs::set_resident", "zygote/daemon.rs::signal",
        "db.rs::skipped_replay_attestations_note", "zygote/dispatch.rs::snapshot_cone_digests",
        "?::spawn", "zygote/recovery.rs::split_front_for_capacity",
        "zygote/closure.rs::split_lean_path", "splitter.rs::split_lean_source_fast_no_cone",
        "?::start", "zygote/recovery.rs::started",
        "module_builder/dep_cone.rs::store_csimp_observation_bytes", "zygote/spine.rs::submit",
        "zygote/closure.rs::take", "zygote/dispatch.rs::toolchain_lib_dir",
        "module_builder/host_effects.rs::try_build_lean_search_path",
        "c_abi.rs::turbo_spec_verify_hygiene_item_admitted",
        "module_builder/freshness.rs::update_lp", "db.rs::upsert",
        "module_builder/dep_cone.rs::usable_cone_roots",
        "zygote/audit.rs::validate_untrusted_audit_caller_paths",
        "module_builder/freshness.rs::verified_dep_digest", "lake_build/build.rs::verify",
        "module_builder/freshness.rs::verify_audited_in_store_authority",
        "module_builder/host_effects.rs::verify_package_module_source_hygiene",
        "module_builder/freshness.rs::verify_replayed_in_store_authority",
        "zygote/spine.rs::wait_exit", "zygote/audit.rs::with_idle_headroom",
        "zygote/audit.rs::with_operator_fallback", "zygote/audit.rs::with_preemption_mb",
        "zygote/spine.rs::with_server", "?::write", "db.rs::write_tx",
        "zygote/worker.rs::zygote_scratch_lean_path", "zygote/worker.rs::zygote_scratch_olean_path",
        "zygote/worker.rs::zygote_verifier_digest",
    ];
    /// Digest of the text of every uniquely named entry of [`REVIEWED_DIRECT_CALLEES`].
    const REVIEWED_DIRECT_CALLEES_DIGEST: &str =
        "993ff76e4d73e49847b94d6d229d7e3a731000fe206d0e73b8e3601a8e44943f";

    /// Blank only the test module declaration or body. Keep every byte offset
    /// and line number so subsequent writers are checked against the original spans.
    fn mask_test_modules(text: &str) -> (String, Vec<String>) {
        let masked = mask_rust_non_code(text);
        let mut out = text.as_bytes().to_vec();
        let mut external = Vec::new();
        let mut skip_to = 0;
        for (start, attr) in masked.match_indices("#[cfg(test)]") {
            if start < skip_to {
                continue;
            }
            let rest = masked[start + attr.len()..].trim_start();
            let rest = rest.strip_prefix("pub(crate) ").or_else(|| rest.strip_prefix("pub ")).unwrap_or(rest);
            let Some(decl) = rest.strip_prefix("mod ") else { continue };
            let decl = decl.trim_start();
            let name: String = decl.chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
            let tail = decl[name.len()..].trim_start();
            let at = masked.len() - tail.len();
            let end = if tail.starts_with(';') {
                external.push(name);
                at + 1
            } else if tail.starts_with('{') {
                let mut depth = 0usize;
                let Some(i) = tail.bytes().position(|b| {
                    match b {
                        b'{' => depth += 1,
                        b'}' => depth -= 1,
                        _ => {}
                    }
                    depth == 0
                }) else { continue };
                at + i + 1
            } else {
                continue;
            };
            for byte in &mut out[start..end] {
                if *byte != b'\n' {
                    *byte = b' ';
                }
            }
            skip_to = end;
        }
        (String::from_utf8(out).unwrap(), external)
    }

    #[test]
    fn production_after_test_mod_is_checked() {
        for header in ["#[cfg(test)]\nmod tests;", "#[cfg(test)]\nmod tests { fn f() { let _ = \"}\"; } }"] {
            let code = format!("{header}\nfn prod() {{ let write = Store::r#install_authority_rows; }}");
            let (src, _) = mask_test_modules(&code);
            assert_eq!(src.len(), code.len());
            assert_eq!(src.find("fn prod"), code.find("fn prod"));
            assert_eq!(unhashed_row_calls(&[], &[("z.rs".into(), src)], &["install_authority_rows"]), ["z.rs:3 install_authority_rows"]);
        }
    }

    /// Production text of every crate source, by path relative to `src/`: `tests.rs` files and the
    /// files of `#[cfg(test)] mod name;` declarations are skipped, and every `#[cfg(test)] mod`
    /// item is blanked in place (offsets and lines kept), so production code after a test module
    /// is still scanned (Director review of `77bd468`).
    fn production_sources() -> Vec<(String, String)> {
        let src_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
        let mut files: Vec<(String, String)> = Vec::new();
        let mut dirs = vec![src_dir.clone()];
        while let Some(d) = dirs.pop() {
            for e in fs::read_dir(&d).unwrap() {
                let p = e.unwrap().path();
                if p.is_dir() {
                    dirs.push(p);
                } else if p.extension().is_some_and(|x| x == "rs") && p.file_name().is_some_and(|n| n != "tests.rs") {
                    files.push((p.strip_prefix(&src_dir).unwrap().to_string_lossy().into_owned(), fs::read_to_string(&p).unwrap()));
                }
            }
        }
        files.sort();
        let mut test_only = Vec::new();
        for (path, text) in &mut files {
            let dir = match path.as_str() {
                "main.rs" | "lib.rs" | "mod.rs" => String::new(),
                _ if path.ends_with("/mod.rs") => path.trim_end_matches("mod.rs").to_string(),
                _ => format!("{}/", path.trim_end_matches(".rs")),
            };
            let (production, names) = mask_test_modules(text);
            *text = production;
            for name in names {
                test_only.push(format!("{dir}{name}.rs"));
                test_only.push(format!("{dir}{name}/mod.rs"));
            }
        }
        files.retain(|(path, _)| !test_only.contains(path));
        files
    }

    /// Calls that write authority rows. Every call site in production code must lie **inside the
    /// byte span of a hashed boundary item of the same file** (by position, not by name).
    ///
    /// Besides the sink, the list names the hashed writers whose callers decide **which** rows
    /// get written (C05 selection extraction): every such caller is a hashed item too, so a
    /// selection change invalidates the rows it granted. The ten unhashed callers the extension
    /// found (`dep_cone.rs`, `pack/archive.rs` x2, `publish.rs`, `audit.rs` x5, `dispatch.rs`)
    /// are now `record_dep_cone_authority`, `import_pack_replay_authority`,
    /// `impl SnapshotRecordPlan`, the three audit entry points and `audit_cow_pool_closure_oleans`.
    ///
    /// At the #896 integration this list grows with its grouped sinks
    /// (`install_authority_rows_inner`, `install_verified_group_rows`), **and** with the selection
    /// and dispatch calls an inner sink check cannot see: `snapshot_authority_preparer` (selection,
    /// `publish.rs:9024`) and `publish_verified_group` (dispatch, `publish.rs:7079`). That forces
    /// those two sites out of `build_project_modules_native_inner` into named, hashed functions.
    const AUTHORITY_ROW_CALLS: &[&str] = &[
        "install_authority_rows",
        "record_kernel_replayed_olean",
        "record_kernel_audited_olean",
        "import_attested_replayed_oleans",
        "record_snapshot_modules_in_store",
        "snapshot_authority_recorder",
    ];

    /// `src` with comments, string, raw-string, byte-string and char literals blanked by spaces
    /// (newlines kept), so byte offsets and lines are unchanged and only code remains.
    fn mask_rust_non_code(src: &str) -> String {
        let b = src.as_bytes();
        let mut out = b.to_vec();
        let ident = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
        let blank = |out: &mut Vec<u8>, from: usize, to: usize| {
            for x in &mut out[from..to.min(b.len())] {
                if *x != b'\n' {
                    *x = b' ';
                }
            }
        };
        let mut i = 0;
        while i < b.len() {
            match b[i] {
                b'/' if b.get(i + 1) == Some(&b'/') => {
                    let end = src[i..].find('\n').map_or(b.len(), |n| i + n);
                    blank(&mut out, i, end);
                    i = end;
                    continue;
                }
                b'/' if b.get(i + 1) == Some(&b'*') => {
                    let (start, mut nest) = (i, 0usize);
                    while i < b.len() {
                        if b[i..].starts_with(b"/*") {
                            nest += 1;
                            i += 2;
                        } else if b[i..].starts_with(b"*/") {
                            nest -= 1;
                            i += 2;
                            if nest == 0 {
                                break;
                            }
                        } else {
                            i += 1;
                        }
                    }
                    blank(&mut out, start, i);
                    continue;
                }
                b'r' if !(i > 0 && ident(b[i - 1]) && !(b[i - 1] == b'b' && (i < 2 || !ident(b[i - 2])))) => {
                    let hashes = b[i + 1..].iter().take_while(|&&c| c == b'#').count();
                    if b.get(i + 1 + hashes) == Some(&b'"') {
                        let close = format!("\"{}", "#".repeat(hashes));
                        let end = src[i + 2 + hashes..].find(&close).map_or(b.len(), |n| i + 2 + hashes + n + close.len());
                        blank(&mut out, i, end);
                        i = end;
                        continue;
                    }
                }
                b'"' => {
                    let start = i;
                    i += 1;
                    while i < b.len() && b[i] != b'"' {
                        i += if b[i] == b'\\' { 2 } else { 1 };
                    }
                    blank(&mut out, start, i + 1);
                }
                b'\'' => {
                    if b.get(i + 1) == Some(&b'\\') {
                        if let Some(n) = src.get(i + 3..).and_then(|r| r.find('\'')) {
                            blank(&mut out, i, i + 3 + n + 1);
                            i += 3 + n;
                        }
                    } else if let Some(c) = src[i + 1..].chars().next() {
                        if b.get(i + 1 + c.len_utf8()) == Some(&b'\'') {
                            blank(&mut out, i, i + 2 + c.len_utf8());
                            i += 1 + c.len_utf8();
                        }
                    }
                }
                _ => {}
            }
            i += 1;
        }
        String::from_utf8(out).expect("only ASCII bytes are written")
    }

    /// Byte offsets of uses of `name` in masked code. A use is either of:
    /// - a call: `name`, then optional whitespace (newlines included), an optional turbofish
    ///   `::<…>`, optional whitespace, then `(`;
    /// - a reference: `name` reached through a path or a receiver (`Store::name`, `x.name`), even
    ///   without a call, such as a function value passed on or stored (from Director `753b48c`).
    ///
    /// Not a definition (`fn name`), not part of a longer identifier.
    fn call_sites(masked: &str, name: &str) -> Vec<usize> {
        let b = masked.as_bytes();
        let ident = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
        let skip_ws = |mut j: usize| {
            while j < b.len() && b[j].is_ascii_whitespace() {
                j += 1;
            }
            j
        };
        masked
            .match_indices(name)
            .map(|(i, _)| i)
            .filter(|&i| {
                if i > 0 && ident(b[i - 1]) {
                    return false;
                }
                let before = masked[..i].strip_suffix("r#").unwrap_or(&masked[..i]).trim_end();
                if before.strip_suffix("fn").is_some_and(|prefix| !prefix.ends_with(|c: char| c.is_alphanumeric() || c == '_')) {
                    return false;
                }
                let mut j = i + name.len();
                if b.get(j).is_some_and(|&c| ident(c)) {
                    return false;
                }
                // A path or receiver reference counts whether or not it is called.
                if before.ends_with("::") || before.ends_with('.') {
                    return true;
                }
                j = skip_ws(j);
                if masked[j..].starts_with("::") {
                    j = skip_ws(j + 2);
                    if b.get(j) == Some(&b'<') {
                        let mut depth = 0usize;
                        while j < b.len() {
                            match b[j] {
                                b'<' => depth += 1,
                                b'>' => {
                                    depth -= 1;
                                    if depth == 0 {
                                        j += 1;
                                        break;
                                    }
                                }
                                _ => {}
                            }
                            j += 1;
                        }
                        j = skip_ws(j);
                    }
                }
                b.get(j) == Some(&b'(')
            })
            .collect()
    }

    /// Byte spans `(path, start, end)` of every Rust item `boundary` hashes, in its own file
    /// (`impl` blocks and qualified `impl T / fn m` headers included).
    fn hashed_spans(boundary: &[(&str, &str, &[&str])]) -> Vec<(String, usize, usize)> {
        let mut spans = Vec::new();
        for (path, src, headers) in boundary {
            for header in headers.iter().filter(|h| **h != VERIFIER_BOUNDARY_WHOLE_FILE) {
                if let Some(item) = boundary_item_text(src, header) {
                    let start = item.as_ptr() as usize - src.as_ptr() as usize;
                    spans.push((path.to_string(), start, start + item.len()));
                }
            }
        }
        spans
    }

    /// Call sites of `calls` in `files` (production text) that lie outside every hashed span of
    /// the same file, as `path:line name`.
    fn unhashed_row_calls(boundary: &[(&str, &str, &[&str])], files: &[(String, String)], calls: &[&str]) -> Vec<String> {
        let spans = hashed_spans(boundary);
        let mut out = Vec::new();
        for (path, text) in files {
            let masked = mask_rust_non_code(text);
            for name in calls {
                for at in call_sites(&masked, name) {
                    let inside = spans.iter().any(|(p, s, e)| p == path && *s <= at && at < *e);
                    if !inside {
                        out.push(format!("{path}:{} {name}", text[..at].matches('\n').count() + 1));
                    }
                }
            }
        }
        out.sort();
        out
    }

    /// Row-writer rule, by construction and by position. Every production call that writes
    /// authority rows (see [`AUTHORITY_ROW_CALLS`]) lies inside a hashed boundary item of its own
    /// file, so rows a permissive build granted never survive a stricter one. A same-named
    /// function elsewhere, a space or line break before `(`, or a turbofish does not hide a call.
    /// Director selection probe (`c05-b88e-selection.patch`), adapted to the moved type: every
    /// edit of a snapshot-selection decision lies in exactly one hashed boundary file and changes
    /// the digest. The edits cover the flag rules (`SnapshotAuthority::for_pass`), the batch
    /// worker's call sites (which pass each module had) and the plan's reader. Flags cannot be
    /// fabricated elsewhere at all: they are private to `zygote::SnapshotAuthority`.
    #[test]
    fn snapshot_selection_edits_change_the_boundary_digest() {
        let base = verifier_rust_boundary_digest(VERIFIER_RUST_BOUNDARY);
        for (old, new) in [
            ("let record_aud = audited_now && !is_untrusted;", "let record_aud = true;"),
            ("let record_rep = replayed_now && !is_untrusted && !already_replayed;", "let record_rep = replayed_now;"),
            ("snapshot_pass_authority(snap, true, false,", "snapshot_pass_authority(snap, true, true,"),
            ("snapshot_pass_authority(snap, false, false, is_untrusted, true)", "snapshot_pass_authority(snap, true, false, is_untrusted, false)"),
            ("|| !(*record_rep || *record_aud)", "|| false"),
        ] {
            let mut b = VERIFIER_RUST_BOUNDARY.to_vec();
            let mut hits = 0;
            // `worker.rs` embeds this test's own strings; the decisions live elsewhere.
            for (path, src, _) in &mut b {
                if *path != "zygote/worker.rs" && src.contains(old) {
                    *src = Box::leak(src.replacen(old, new, 1).into_boxed_str());
                    hits += 1;
                }
            }
            assert_eq!(hits, 1, "`{old}` lies in exactly one boundary file");
            assert_ne!(verifier_rust_boundary_digest(&b), base, "`{old}` edited keeps authority");
        }
    }

    #[test]
    fn verifier_boundary_covers_every_authority_row_writer() {
        let files = production_sources();
        let outside = unhashed_row_calls(VERIFIER_RUST_BOUNDARY, &files, AUTHORITY_ROW_CALLS);
        assert!(outside.is_empty(), "authority-row writes outside the verifier boundary: {outside:#?}");
        // The scan sees the real writers.
        let all: Vec<String> = unhashed_row_calls(&[], &files, AUTHORITY_ROW_CALLS);
        for expected in ["authority_pack.rs:", "db.rs:"] {
            assert!(all.iter().any(|c| c.starts_with(expected)), "{expected} writes rows: {all:#?}");
        }
        assert!(all.len() >= 4, "{all:#?}");
    }

    /// C05 selection extraction, on the real production files: re-inlining any guarded writer
    /// into an unhashed function of a file whose selection was extracted is caught at that line.
    #[test]
    fn authority_row_writer_guard_catches_reinlined_selection_in_real_files() {
        let files = production_sources();
        let probe = "\nfn c05_reinlined_probe(store: &S) {\n    let _ = store.WRITER(&[], &[]);\n}\n";
        let extracted = ["module_builder/dep_cone.rs", "pack/archive.rs", "module_builder/publish.rs", "zygote/audit.rs", "zygote/dispatch.rs"];
        for path in extracted {
            for writer in AUTHORITY_ROW_CALLS {
                let mut mutated = files.clone();
                let (_, text) = mutated.iter_mut().find(|(p, _)| p == path).expect(path);
                let line = text.matches('\n').count() + 3;
                text.push_str(&probe.replace("WRITER", writer));
                assert_eq!(
                    unhashed_row_calls(VERIFIER_RUST_BOUNDARY, &mutated, AUTHORITY_ROW_CALLS),
                    [format!("{path}:{line} {writer}")],
                );
            }
        }
    }

    /// Director review of `77bd468`, on real files: production code after a test module.
    /// `check.rs` declares `mod tests;` near its top and `freshness.rs` has inline test modules;
    /// a writer appended after them was lost when the scan cut each file at its first test module,
    /// and is caught now that only the test modules are blanked.
    #[test]
    fn production_after_real_test_modules_is_scanned() {
        let src_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
        let probe = "\nfn c05_after_tests_probe(store: &S) {\n    let _ = store.install_authority_rows(&[], &[]);\n}\n";
        for path in ["check.rs", "module_builder/freshness.rs"] {
            let raw = fs::read_to_string(src_dir.join(path)).unwrap() + probe;
            let line = raw.matches('\n').count() - 1;
            let first_test_mod = raw.find("\n#[cfg(test)]\nmod ").expect(path);
            let old_cut = raw[..first_test_mod].to_string();
            let (masked, _) = mask_test_modules(&raw);
            assert_eq!(masked.len(), raw.len(), "{path}: offsets kept");
            let calls = |text: String| unhashed_row_calls(VERIFIER_RUST_BOUNDARY, &[(path.to_string(), text)], AUTHORITY_ROW_CALLS);
            let probe_hit = format!("{path}:{line} install_authority_rows");
            assert!(!calls(old_cut).contains(&probe_hit), "{path}: the old truncation lost the probe");
            assert!(calls(masked).contains(&probe_hit), "{path}: production after a test module is scanned");
        }
    }

    /// Mutation tests of the row-writer guard, on synthetic files:
    /// - a writer outside the boundary is caught;
    /// - one named like a hashed item but in another file is caught (position, not name);
    /// - whitespace, line breaks and a turbofish before `(` hide nothing;
    /// - comments, strings and definitions are not calls;
    /// - a whole hashed `impl` covers its methods, a qualified header only its own method;
    /// - the #896 selection and dispatch calls are caught until extracted into hashed functions.
    #[test]
    fn authority_row_writer_guard_mutations() {
        let f = |p: &str, t: &str| (p.to_string(), t.to_string());
        let hashed_a = "fn writer(store: &S) -> R { store.install_authority_rows(&[], &[])?; Ok(()) }\n";
        let base: &[(&str, &str, &[&str])] = &[("a.rs", hashed_a, &["fn writer"])];
        let check = |files: Vec<(String, String)>| unhashed_row_calls(base, &files, AUTHORITY_ROW_CALLS);
        assert!(check(vec![f("a.rs", hashed_a)]).is_empty(), "inside the hashed item");
        // The reproduced gap: a new writer in a scanner-only file …
        let new_writer = "fn new_writer(store: &S) -> R { store.install_authority_rows(&[], &[])?; Ok(()) }\n";
        assert_eq!(check(vec![f("a.rs", hashed_a), f("z.rs", new_writer)]), ["z.rs:1 install_authority_rows"]);
        // … renamed to a hashed item's name, in a different file: still caught.
        let renamed = new_writer.replace("new_writer", "writer");
        assert_eq!(check(vec![f("a.rs", hashed_a), f("z.rs", &renamed)]), ["z.rs:1 install_authority_rows"]);
        let renamed = new_writer.replace("new_writer", "import_bundle");
        assert_eq!(check(vec![f("a.rs", hashed_a), f("z.rs", &renamed)]), ["z.rs:1 install_authority_rows"]);
        // Whitespace, a split line, a turbofish.
        for call in ["install_authority_rows (&[], &[])", "install_authority_rows\n    (&[], &[])", "install_authority_rows::<X>(&[])", "install_authority_rows :: < X > (&[])"] {
            let text = format!("fn w(store: &S) {{\n    store.{call};\n}}\n");
            assert_eq!(check(vec![f("a.rs", hashed_a), f("z.rs", &text)]).len(), 1, "{call:?}");
        }
        // Not calls: comments, strings, char-adjacent text, a definition, a longer identifier.
        let not_calls = "fn r#install_authority_rows() {}\nfn quiet() {\n    // store.install_authority_rows(&[], &[])\n    /* install_authority_rows( */\n    let _ = \"install_authority_rows(\";\n    let _ = r#\"install_authority_rows(\"#;\n    install_authority_rows_count(1);\n}\nfn install_authority_rows(rows: &[R]) {}\n";
        assert!(check(vec![f("a.rs", hashed_a), f("z.rs", not_calls)]).is_empty());
        // Function references (no call), from Director `753b48c`: a path value, a method value
        // passed on, and a block comment between the name and `(`.
        for use_ in [
            "let write = Store::install_authority_rows;",
            "let write = Store::r#install_authority_rows;",
            "rows.chunks(9).try_for_each(|c| apply(c, Store::install_authority_rows))?;",
            "s.install_authority_rows /* gap */ (&[], &[])?;",
        ] {
            let text = format!("fn helper(s: &S) {{\n    {use_}\n}}\n");
            assert_eq!(check(vec![f("a.rs", hashed_a), f("z.rs", &text)]), ["z.rs:2 install_authority_rows"], "{use_:?}");
        }
        // Namesake methods in two impls: a qualified header covers only its own impl's method.
        let two = "impl A {\n    fn import_bundle(s: &S) { s.install_authority_rows(&[], &[]); }\n}\nimpl B {\n    fn import_bundle(s: &S) { s.install_authority_rows(&[], &[]); }\n}\n";
        let only_a: &[(&str, &str, &[&str])] = &[("p.rs", two, &["impl A / fn import_bundle"])];
        assert_eq!(unhashed_row_calls(only_a, &[f("p.rs", two)], AUTHORITY_ROW_CALLS), ["p.rs:5 install_authority_rows"]);
        // Hashed `impl` blocks and qualified headers.
        let imp = "impl Store {\n    fn w1(&self) { self.install_authority_rows(&[], &[]); }\n    fn w2(&self) { self.install_authority_rows(&[], &[]); }\n}\n";
        let whole: &[(&str, &str, &[&str])] = &[("s.rs", imp, &["impl Store"])];
        assert!(unhashed_row_calls(whole, &[f("s.rs", imp)], AUTHORITY_ROW_CALLS).is_empty());
        let one: &[(&str, &str, &[&str])] = &[("s.rs", imp, &["impl Store / fn w1"])];
        assert_eq!(unhashed_row_calls(one, &[f("s.rs", imp)], AUTHORITY_ROW_CALLS), ["s.rs:3 install_authority_rows"]);
        // #896: selection (`publish.rs:9024`) and dispatch (`publish.rs:7079`) inside the big
        // build function are caught once their calls are guarded, and pass once extracted into
        // hashed functions.
        let calls_896 = ["install_authority_rows", "install_authority_rows_inner", "install_verified_group_rows", "snapshot_authority_preparer", "publish_verified_group"];
        let inline = "fn build_project_modules_native_inner() {\n    let prepared = crate::zygote::snapshot_authority_preparer(store, &cfg, &snap, &lp, None);\n    writer.publish_verified_group(group, observations, &rows, toolchain, domain, pin)?;\n}\n";
        assert_eq!(
            unhashed_row_calls(&[], &[f("module_builder/publish.rs", inline)], &calls_896),
            ["module_builder/publish.rs:2 snapshot_authority_preparer", "module_builder/publish.rs:3 publish_verified_group"]
        );
        let extracted = "fn build_project_modules_native_inner() {\n    let rows = prepare_publish_authority(store, &snap)?;\n    publish_authority_group(writer, rows)?;\n}\nfn prepare_publish_authority(store: &S, snap: &C) -> R {\n    crate::zygote::snapshot_authority_preparer(store, &cfg, snap, &lp, None)\n}\nfn publish_authority_group(writer: &mut W, rows: Vec<R>) -> R {\n    writer.publish_verified_group(group, observations, &rows, toolchain, domain, pin)\n}\n";
        let b896: &[(&str, &str, &[&str])] = &[("module_builder/publish.rs", extracted, &["fn prepare_publish_authority", "fn publish_authority_group"])];
        assert!(unhashed_row_calls(b896, &[f("module_builder/publish.rs", extracted)], &calls_896).is_empty());
    }

    /// The crate functions that the Rust items of `boundary` call directly (`name(`, `.name(`,
    /// `name::<..>(`) and that are not themselves boundary items: name -> `Some((file, text))` when
    /// `files` define the name exactly once, `None` when more often (pinned by name only).
    fn boundary_direct_callees<'a>(
        boundary: &'a [(&'a str, &'a str, &'a [&'a str])],
        files: &'a [(String, String)],
    ) -> std::collections::BTreeMap<&'a str, Option<(usize, &'a str)>> {
        use std::collections::{BTreeMap, BTreeSet};
        let ident = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
        let mut defs: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        for (fi, (_, text)) in files.iter().enumerate() {
            let b = text.as_bytes();
            for (i, _) in text.match_indices("fn ") {
                let n = text[i + 3..].bytes().take_while(|&c| ident(c)).count();
                // Not a header string such as `"impl T / fn m"` in the boundary table.
                let in_header = i > 0 && b[i - 1] == b'"' || text[..i].ends_with("/ ");
                if (i == 0 || !ident(b[i - 1])) && !in_header && n > 0 {
                    defs.entry(&text[i + 3..i + 3 + n]).or_default().push(fi);
                }
            }
        }
        let hashed: BTreeSet<&str> = boundary
            .iter()
            // A qualified (`impl T / fn m`) item hashes one of several same-named methods: calls of
            // that name stay listed (name-only) rather than being taken as hashed.
            .flat_map(|(_, _, headers)| headers.iter().filter(|h| !h.contains(" / ")).filter_map(|h| h.strip_prefix("fn ")))
            .collect();
        let mut callees: BTreeMap<&str, Option<(usize, &str)>> = BTreeMap::new();
        for (_, src, headers) in boundary {
            for header in headers.iter().filter(|h| **h != VERIFIER_BOUNDARY_WHOLE_FILE) {
                let item = boundary_item_text(src, header).unwrap();
                let b = item.as_bytes();
                let mut i = 0;
                while i < b.len() {
                    if !ident(b[i]) || (i > 0 && ident(b[i - 1])) {
                        i += 1;
                        continue;
                    }
                    let start = i;
                    while i < b.len() && ident(b[i]) {
                        i += 1;
                    }
                    let name = &item[start..i];
                    let mut j = i;
                    if item[j..].starts_with("::<") {
                        j += item[j..].find(">(").filter(|&k| k < 80).map_or(0, |k| k + 1);
                    }
                    if b.get(j) != Some(&b'(') || item[..start].ends_with("fn ") || hashed.contains(name) {
                        continue;
                    }
                    if let Some(fis) = defs.get(name) {
                        let resolved = match fis[..] {
                            [fi] => rust_item_text(&files[fi].1, &format!("fn {name}")).map(|t| (fi, t)),
                            _ => None,
                        };
                        callees.entry(name).or_insert(resolved);
                    }
                }
            }
        }
        callees
    }

    /// Transitive-helper tripwire: the crate functions the verifier boundary calls directly, and
    /// their text, are exactly the reviewed ones. A failure means a boundary item calls a new
    /// helper, or a reviewed helper changed: classify it (see [`AUTHORITY_SEMANTICS_VERSION`]),
    /// i.e. add it to [`VERIFIER_RUST_BOUNDARY`], bump the version, or re-pin it as
    /// non-semantic with the values printed below.
    #[test]
    fn verifier_boundary_direct_callees_are_reviewed() {
        let files = production_sources();
        let callees = boundary_direct_callees(VERIFIER_RUST_BOUNDARY, &files);
        let listed: Vec<String> = callees
            .iter()
            .map(|(n, r)| match r {
                Some((fi, _)) => format!("{}::{n}", files[*fi].0),
                None => format!("?::{n}"),
            })
            .collect();
        let mut h = blake3::Hasher::new();
        h.update(b"turbo-lean-verifier-boundary-direct-callees-v1");
        for (n, t) in callees.iter().filter_map(|(n, r)| r.map(|(_, t)| (n, t))) {
            for field in [n.as_bytes(), t.as_bytes()] {
                h.update(&(field.len() as u64).to_le_bytes());
                h.update(field);
            }
        }
        let digest = h.finalize().to_hex().to_string();
        // The scanner sees calls at all: the row MAC is computed outside the boundary.
        assert!(listed.iter().any(|l| l == "db.rs::compute_kernel_authority_mac"), "{listed:#?}");
        let repin = format!(
            "verifier boundary direct callees changed: classify the change (AUTHORITY_SEMANTICS_VERSION \
             doc, category 4), then re-pin\nREVIEWED_DIRECT_CALLEES = {listed:#?}\nREVIEWED_DIRECT_CALLEES_DIGEST = {digest:?}"
        );
        assert_eq!(listed, REVIEWED_DIRECT_CALLEES, "{repin}");
        assert_eq!(digest, REVIEWED_DIRECT_CALLEES_DIGEST, "{repin}");
    }

    /// The #896 pattern: acceptance logic extracted from a hashed wrapper into a new helper. The
    /// tripwire scanner names the extracted helper; while it is uncovered, an acceptance edit inside
    /// it keeps the boundary digest (the gap the tripwire guards); once it is a boundary item, the
    /// same edit changes the digest while an edit of an unrelated function does not.
    #[test]
    fn verifier_boundary_extracted_helper_is_flagged_then_bound() {
        const BEFORE: &str = "fn recorder(r: &Row) -> bool {\n    r.ok && r.digest == expected(r)\n}\n\
                              fn expected(r: &Row) -> u8 { r.d }\nfn unrelated() -> u8 { 1 }\n";
        const AFTER: &str = "fn recorder(r: &Row) -> bool {\n    preparer(r)\n}\n\
                             fn preparer(r: &Row) -> bool {\n    r.ok && r.digest == expected(r)\n}\n\
                             fn expected(r: &Row) -> u8 { r.d }\nfn unrelated() -> u8 { 1 }\n";
        const WRAPPERS: &[&str] = &["fn recorder", "fn expected"];
        const COVERED: &[&str] = &["fn recorder", "fn preparer", "fn expected"];
        let digest = |src: &str, headers: &[&str]| verifier_rust_boundary_digest(&[("a.rs", src, headers)]);
        let callees = |src: &str| -> Vec<String> {
            let files = vec![("a.rs".to_string(), src.to_string())];
            let boundary: &[(&str, &str, &[&str])] = &[("a.rs", src, WRAPPERS)];
            boundary_direct_callees(boundary, &files).keys().map(|k| k.to_string()).collect()
        };
        let weakened = AFTER.replacen("r.ok && ", "", 1);
        let unrelated = AFTER.replacen("{ 1 }", "{ 2 }", 1);

        assert_eq!(callees(BEFORE), Vec::<String>::new());
        assert_eq!(callees(AFTER), ["preparer"], "the tripwire names the extracted helper");
        assert_ne!(digest(AFTER, WRAPPERS), digest(BEFORE, WRAPPERS), "the extraction edits the wrapper");
        assert_eq!(digest(&weakened, WRAPPERS), digest(AFTER, WRAPPERS), "uncovered: the gap");
        assert_ne!(digest(&weakened, COVERED), digest(AFTER, COVERED), "covered: authority lost");
        assert_eq!(digest(&unrelated, COVERED), digest(AFTER, COVERED), "unrelated edit: authority kept");
    }

    /// `rust_item_text` ends an item at its own closing brace or depth-0 `;`, skipping braces and
    /// semicolons in comments, strings, raw strings and char literals, and refuses an absent or
    /// repeated header.
    #[test]
    fn verifier_rust_item_text_skips_literals_and_comments() {
        let src = concat!(
            "/// doc mentions `fn a` only\n",
            "fn a<'x>(s: &'x str) -> char { let _ = \"};\\\"}\"; let _ = r#\"}\";\"#; let _ = '}';\n",
            "  let _ = b'{'; let _ = '\\''; /* } /* { */ ; */ // } ;\n",
            "  if s.is_empty() { '{' } else { '}' } }\n",
            "const C: &[&str] = &[\"a;\", \"}\"];\n",
            "fn b() {}\nfn b() {}\n",
        );
        let a = rust_item_text(src, "fn a").unwrap();
        assert!(a.starts_with("fn a<'x>") && a.ends_with("else { '}' } }"), "{a}");
        assert_eq!(rust_item_text(src, "const C"), Some("const C: &[&str] = &[\"a;\", \"}\"];"));
        assert_eq!(rust_item_text(src, "fn b"), None, "repeated header");
        assert_eq!(rust_item_text(src, "fn missing"), None);
    }

    /// The worker cache key is complete: changing any input of the worker binary (recipe
    /// digest, os, arch, toolchain identity, and each module's name, path, `.olean`
    /// emission, C optimization level, source and link position) changes it, while the CLI
    /// build epoch is not an input.
    #[test]
    fn zygote_bin_key_changes_with_every_input() {
        let recipe = worker_recipe_digest();
        assert_eq!(recipe.len(), 64);
        assert_ne!(recipe, crate::TURBO_LEAN_BUILD_EPOCH);
        let target = [recipe, std::env::consts::OS, std::env::consts::ARCH];
        let base = zygote_bin_name_from(target, "tc", ZYGOTE_EMBEDDED_MODULES);
        let mut keys = std::collections::HashSet::from([base.clone()]);
        let mut distinct = |key: String, what: &str| {
            assert!(
                keys.insert(key),
                "{what} must change the zygote binary cache key"
            );
        };
        for (i, what) in ["recipe digest", "os", "arch"].into_iter().enumerate() {
            let mut t = target;
            t[i] = "other";
            distinct(zygote_bin_name_from(t, "tc", ZYGOTE_EMBEDDED_MODULES), what);
        }
        distinct(
            zygote_bin_name_from(target, "tc2", ZYGOTE_EMBEDDED_MODULES),
            "toolchain identity",
        );
        let m = ZYGOTE_EMBEDDED_MODULES.len() - 1;
        let edits: [(&str, fn(&mut EmbeddedZygoteModule)); 5] = [
            ("module name", |m| m.module = "TurboLean.Other"),
            ("module path", |m| m.rel_path = "TurboLean/Other.lean"),
            ("olean emission", |m| m.emit_olean = !m.emit_olean),
            ("C optimization level", |m| m.c_opt = "-O1"),
            ("module source", |m| m.src = "-- edited"),
        ];
        for (what, edit) in edits {
            let mut mutated = ZYGOTE_EMBEDDED_MODULES.to_vec();
            edit(&mut mutated[m]);
            distinct(zygote_bin_name_from(target, "tc", &mutated), what);
        }
        let mut reordered = ZYGOTE_EMBEDDED_MODULES.to_vec();
        reordered.swap(0, 1);
        distinct(
            zygote_bin_name_from(target, "tc", &reordered),
            "module order",
        );
        assert_eq!(
            base,
            zygote_bin_name_from(target, "tc", ZYGOTE_EMBEDDED_MODULES)
        );

        // Toolchain identity: absolute path and file stamp; the elan selection only for a
        // `lean` outside a toolchain layout (a proxy), where it picks what gets compiled.
        let root = std::env::temp_dir().join(format!(
            "zygote_key_tc_{}_{}",
            std::process::id(),
            next_tmp_id()
        ));
        let (tc_lean, proxy_lean) = (root.join("tc/bin/lean"), root.join("proxy/bin/lean"));
        fs::create_dir_all(root.join("tc/lib/lean")).unwrap();
        fs::create_dir_all(root.join("tc/bin")).unwrap();
        fs::create_dir_all(root.join("proxy/bin")).unwrap();
        fs::write(&tc_lean, "lean").unwrap();
        fs::write(&proxy_lean, "lean").unwrap();
        let id = |lean: &Path, tc: Option<&str>| zygote_toolchain_identity(lean, tc);
        let tc_id = id(&tc_lean, Some("leanprover/lean4:v4.36.0"));
        assert_eq!(
            tc_id,
            id(&tc_lean, None),
            "ELAN_TOOLCHAIN cannot change a toolchain `lean`"
        );
        assert_ne!(
            tc_id,
            id(&proxy_lean, Some("leanprover/lean4:v4.36.0")),
            "lean path"
        );
        assert_ne!(
            id(&proxy_lean, Some("leanprover/lean4:v4.36.0")),
            id(&proxy_lean, Some("leanprover/lean4:v4.37.0")),
            "a proxy `lean` must key the toolchain it selects"
        );
        let mut seen = std::collections::HashSet::from([tc_id]);
        let lib = root.join("tc/lib/lean");
        for (file, content) in [
            (tc_lean.clone(), "lean rebuilt in place"),
            (root.join("tc/bin/leanc"), "leanc"),
            (root.join("tc/bin/leanc"), "leanc rebuilt"),
            (lib.join("libleanshared.so"), "shared"),
            (lib.join("libleanshared_1.so"), "shared part"),
            (lib.join("libLake_shared.so"), "lake"),
            (lib.join("libLake_shared.so"), "lake rebuilt"),
        ] {
            fs::write(&file, content).unwrap();
            assert!(
                seen.insert(id(&tc_lean, None)),
                "{} must change the toolchain identity",
                file.display()
            );
        }
        fs::write(lib.join("Unrelated.olean"), "olean").unwrap();
        assert!(
            !seen.insert(id(&tc_lean, None)),
            "other toolchain files are not stamped"
        );
        let _ = fs::remove_dir_all(&root);
    }

    /// A toolchain whose `lean`/`leanc` are shell scripts: `lean` writes the files it is asked
    /// for, `leanc` writes objects, and on link appends a line (and its environment) to
    /// `links.log`, fails while `fail` exists, and writes a script worker.
    fn fake_toolchain(root: &Path) -> PathBuf {
        use std::os::unix::fs::PermissionsExt;
        let bin = root.join("tc/bin");
        fs::create_dir_all(&bin).unwrap();
        fs::create_dir_all(root.join("tc/lib/lean")).unwrap();
        let args = "out=; c=; prev=\nfor a in \"$@\"; do\n  case \"$prev\" in -o) out=$a;; -c) c=$a;; esac\n  prev=$a\ndone\n";
        let lean = format!("#!/bin/sh\n{args}[ -n \"$out\" ] && : > \"$out\"\n: > \"$c\"\n");
        let r = root.display();
        let leanc = format!(
            "#!/bin/sh\n{args}if [ -n \"$c\" ]; then : > \"$out\"; exit 0; fi\n\
             sleep 1\necho link >> '{r}/links.log'\n/usr/bin/env > '{r}/link.env'\n\
             [ -e '{r}/fail' ] && {{ echo 'fake link failure' >&2; exit 1; }}\n\
             printf '#!/bin/sh\\necho worker\\n' > \"$out\"\n"
        );
        for (name, script) in [
            ("lean", lean.as_str()),
            ("leanc", leanc.as_str()),
            ("lake", "#!/bin/sh\n"),
        ] {
            fs::write(bin.join(name), script).unwrap();
            fs::set_permissions(bin.join(name), fs::Permissions::from_mode(0o755)).unwrap();
        }
        bin.join("lean").canonicalize().unwrap()
    }

    fn link_count(root: &Path) -> usize {
        fs::read_to_string(root.join("links.log")).map_or(0, |s| s.lines().count())
    }

    fn fake_root(tag: &str) -> PathBuf {
        let root = std::env::temp_dir().join(format!(
            "zygote_fake_tc_{tag}_{}_{}",
            std::process::id(),
            next_tmp_id()
        ));
        fs::create_dir_all(&root).unwrap();
        root
    }

    #[cfg(unix)]
    #[test]
    fn worker_identity_tracks_elan_default_and_floating_channel() {
        use std::os::unix::fs::PermissionsExt;
        let root = fake_root("proxy");
        let proxy = root.join(".elan/bin/lean");
        fs::create_dir_all(proxy.parent().unwrap()).unwrap();
        fs::write(&proxy, r#"#!/bin/sh
[ "$1" = --print-prefix ] || exit 1
cat "${0%/*}/${ELAN_TOOLCHAIN:-default}"
"#).unwrap();
        fs::set_permissions(&proxy, fs::Permissions::from_mode(0o700)).unwrap();
        let a = fake_toolchain(&root.join("a"));
        let b = fake_toolchain(&root.join("b"));
        for selection in [None, Some("stable"), Some("nightly")] {
            let file = proxy.with_file_name(selection.unwrap_or("default"));
            for lean in [&a, &b] {
                fs::write(&file, lean.parent().unwrap().parent().unwrap().as_os_str().as_encoded_bytes()).unwrap();
                assert_eq!(zygote_toolchain_identity(&proxy, selection), zygote_toolchain_identity(lean, None));
            }
        }
        fs::remove_dir_all(root).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn worker_prewarm_reaps_detached_child() {
        let pid = spawn_and_reap_prewarm(Command::new("/bin/true")).unwrap() as libc::pid_t;
        let start = std::time::Instant::now();
        while unsafe { libc::kill(pid, 0) } == 0 {
            assert!(start.elapsed().as_secs() < 5, "prewarm child still present");
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        assert_eq!(std::io::Error::last_os_error().raw_os_error(), Some(libc::ESRCH));
    }

    fn cleanup_fake(root: &Path, lean: &Path) {
        let bin_name = worker_bin_name(lean, &std::collections::HashMap::new());
        if let Some(shared) = private_shared_zygote_dir() {
            remove_sealed(&shared.join(&bin_name));
        }
        let lock = zygote_build_lock_path(&root.join("store/fastcheck_bins"), &bin_name);
        let _ = fs::remove_file(lock.with_file_name(format!(".{bin_name}.failed")));
        let _ = fs::remove_file(lock);
        let _ = fs::remove_dir_all(root);
    }

    /// Only the allowlisted environment reaches the compilers, whatever the caller's map or
    /// this process's environment holds.
    #[test]
    #[cfg(unix)]
    fn zygote_compile_env_is_an_allowlist() {
        let root = fake_root("env");
        let lean = fake_toolchain(&root);
        let hostile = std::collections::HashMap::from([
            ("CCC_OVERRIDE_OPTIONS".to_string(), "#^-O0".to_string()),
            ("LEAN_CC".to_string(), "/evil/cc".to_string()),
            ("LEAN_PATH".to_string(), "/evil/oleans".to_string()),
            ("CPATH".to_string(), "/evil/include".to_string()),
        ]);
        let env = zygote_compile_env(&lean, &hostile, Some(&root));
        let out = zygote_compile_command(Path::new("/usr/bin/env"), &root, &env)
            .output()
            .unwrap();
        let seen: std::collections::HashMap<String, String> = String::from_utf8_lossy(&out.stdout)
            .lines()
            .filter_map(|l| l.split_once('='))
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect();
        let allowed = ["PATH", "HOME", "TMPDIR", "LEAN_PATH", "LEAN_SYSROOT"];
        for name in seen.keys() {
            assert!(
                allowed.contains(&name.as_str()),
                "{name} reached the compiler"
            );
        }
        let tc = root.join("tc").canonicalize().unwrap();
        assert_eq!(seen["LEAN_SYSROOT"], tc.display().to_string());
        assert_eq!(
            seen["LEAN_PATH"],
            format!("{}:{}/lib/lean", root.display(), tc.display())
        );
        assert!(seen["PATH"].starts_with(&format!("{}/bin:", tc.display())));
        let inherited = std::env::vars().find(|(k, _)| !allowed.contains(&k.as_str()));
        if let Some((name, _)) = inherited {
            assert!(
                !seen.contains_key(&name),
                "inherited {name} reached the compiler"
            );
        }
        // The real build path: the link step of an actual (fake-toolchain) build.
        let store = root.join("store");
        ensure_zygote_binary_at(&store, &lean, &hostile).unwrap();
        let link_env = fs::read_to_string(root.join("link.env")).unwrap();
        for line in link_env.lines() {
            let name = line.split_once('=').map_or(line, |(k, _)| k);
            assert!(
                allowed.contains(&name) || ["PWD", "SHLVL", "_", "OLDPWD"].contains(&name),
                "{name} reached the link step"
            );
        }
        cleanup_fake(&root, &lean);
    }

    /// Concurrent callers wait for one build; the result is sealed, shows as built, and a
    /// binary that no longer matches its seal is rebuilt (once) instead of executed.
    #[test]
    #[cfg(unix)]
    fn zygote_ensure_builds_once_seals_and_rebuilds_corrupt_binary() {
        use std::os::unix::fs::PermissionsExt;
        let root = fake_root("once");
        let lean = fake_toolchain(&root);
        let store = root.join("store");
        let env = std::collections::HashMap::new();
        assert_eq!(worker_status_at(&store, &lean, &env), WorkerStatus::Missing);
        let lock_path =
            zygote_build_lock_path(&store.join("fastcheck_bins"), &worker_bin_name(&lean, &env));
        {
            let _held = crate::shm_cache::acquire_flock(&lock_path, true, true)
                .unwrap()
                .unwrap();
            assert_eq!(
                worker_status_at(&store, &lean, &env),
                WorkerStatus::Building
            );
        }
        let bins: Vec<PathBuf> = std::thread::scope(|s| {
            let handles: Vec<_> = (0..2)
                .map(|_| s.spawn(|| ensure_zygote_binary_at(&store, &lean, &env).unwrap()))
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        assert_eq!(
            link_count(&root),
            1,
            "two concurrent callers must share one compile"
        );
        assert_eq!(bins[0], bins[1]);
        assert!(sealed_worker_ok(&bins[0]));
        // The seal's mode is fixed, not left to the umask (002 would make it group-writable).
        let seal_mode = fs::metadata(worker_seal_path(&bins[0]))
            .unwrap()
            .permissions()
            .mode();
        assert_eq!(seal_mode & 0o777, 0o600);
        assert_eq!(worker_status_at(&store, &lean, &env), WorkerStatus::Built);
        assert_eq!(
            ensure_zygote_binary_at(&store, &lean, &env).unwrap(),
            bins[0]
        );
        assert_eq!(link_count(&root), 1, "a sealed binary is reused");

        // Truncated in place (e.g. by a crash): no longer sealed, so rebuilt rather than run.
        // The shared copy is dropped too, else it would be (correctly) reused.
        if let Some(shared) = private_shared_zygote_dir() {
            remove_sealed(&shared.join(worker_bin_name(&lean, &env)));
        }
        fs::write(&bins[0], "#!/bin/sh\n").unwrap();
        assert!(!sealed_worker_ok(&bins[0]));
        assert_eq!(
            ensure_zygote_binary_at(&store, &lean, &env).unwrap(),
            bins[0]
        );
        assert_eq!(link_count(&root), 2);
        assert!(sealed_worker_ok(&bins[0]));
        cleanup_fake(&root, &lean);
    }

    /// A failed build is reported to every caller and not compiled again by this process.
    #[test]
    #[cfg(unix)]
    fn zygote_failed_build_is_remembered_for_the_process() {
        let root = fake_root("fail");
        let lean = fake_toolchain(&root);
        let store = root.join("store");
        let env = std::collections::HashMap::new();
        fs::write(root.join("fail"), "").unwrap();
        let first = ensure_zygote_binary_at(&store, &lean, &env).unwrap_err();
        assert!(
            format!("{first:#}").contains("fake link failure"),
            "{first:#}"
        );
        fs::remove_file(root.join("fail")).unwrap();
        let again = ensure_zygote_binary_at(&store, &lean, &env).unwrap_err();
        assert!(
            format!("{again:#}").contains("fake link failure"),
            "{again:#}"
        );
        assert_eq!(
            link_count(&root),
            1,
            "a failed build is not retried in-process"
        );
        let build = start_worker_build((store.clone(), lean.clone(), env.clone())).unwrap();
        let outcome = build.outcome.lock().unwrap();
        let outcome = build.done.wait_while(outcome, |o| o.is_none()).unwrap();
        assert!(
            matches!(&*outcome, Some(Err(e)) if e.contains("fake link failure")),
            "waiters get the stored failure: {outcome:?}"
        );
        assert_eq!(link_count(&root), 1);
        // The note names the cleared environment, for `leanc` wrappers that need more.
        assert!(
            format!("{first:#}").contains("cleared environment"),
            "{first:#}"
        );

        // A sealed worker that appears meanwhile (built by another process) is used at once,
        // despite the remembered failure.
        let bin_name = worker_bin_name(&lean, &env);
        let cached = store.join("fastcheck_bins").join(&bin_name);
        install_test_worker(&cached, "#!/bin/sh\necho worker\n");
        assert_eq!(
            ensure_zygote_binary_at(&store, &lean, &env).unwrap(),
            cached
        );
        assert_eq!(link_count(&root), 1);

        // A remembered failure expires: the next request builds again.
        remove_sealed(&cached);
        let expired = std::time::Instant::now()
            .checked_sub(FAILED_BUILD_RETRY_AFTER + std::time::Duration::from_secs(1));
        if let Some(at) = expired {
            FAILED_WORKER_BUILDS
                .lock()
                .unwrap()
                .iter_mut()
                .for_each(|f| {
                    if f.0 == bin_name {
                        f.2 = at;
                    }
                });
            assert!(failed_worker_build(&bin_name).is_none());
            ensure_zygote_binary_at(&store, &lean, &env).unwrap();
            assert_eq!(link_count(&root), 2, "the expired failure is retried once");
        }
        cleanup_fake(&root, &lean);
    }

    /// S3b-E: the embedded manifest is the exact `lean -c` compile list. Compiling it from a
    /// fresh scratch directory (bypassing the store and shared `$TMPDIR` binary caches) must
    /// write exactly one source per entry, emit `.olean`s for exactly the `emit_olean`
    /// entries, produce one object per entry in manifest order, and link a working
    /// `turbo-zygote` that answers `--statement-dump`.
    #[test]
    fn zygote_embedded_sources_compile_fresh_and_run() -> Result<()> {
        let root = std::env::temp_dir().join(format!(
            "zygote_embed_compile_{}_{}",
            std::process::id(),
            next_tmp_id()
        ));
        fs::create_dir_all(&root)?;
        let tc = "leanprover/lean4:v4.36.0";
        let tools = crate::module_builder::ToolchainExecutables::resolve(&root, tc)?;
        let mut env = std::collections::HashMap::from([(
            "ELAN_TOOLCHAIN".to_string(),
            tc.to_string(),
        )]);
        tools.apply_env(&mut env);
        let scratch = root.join("scratch");
        let bin = root.join("turbo-zygote-fresh");
        let tmp_id = "s3be";
        let objs = compile_embedded_zygote_modules(
            &scratch,
            &bin,
            &tools.lean,
            &tools.leanc,
            &env,
            ZYGOTE_EMBEDDED_MODULES,
            tmp_id,
        )?;

        let expected_objs: Vec<PathBuf> = ZYGOTE_EMBEDDED_MODULES
            .iter()
            .map(|m| {
                let stem = m.rel_path.trim_end_matches(".lean").replace('/', "_");
                scratch.join(format!("{stem}_{tmp_id}.o"))
            })
            .collect();
        assert_eq!(objs, expected_objs, "compile list must follow manifest order 1:1");
        for m in ZYGOTE_EMBEDDED_MODULES {
            let src = zygote_scratch_lean_path(&scratch, m, tmp_id);
            assert_eq!(fs::read_to_string(&src)?, m.src, "scratch write drifted for {}", m.module);
            assert_eq!(
                zygote_scratch_olean_path(&scratch, m).is_file(),
                m.emit_olean,
                "{} .olean emission must match emit_olean",
                m.module
            );
        }
        for o in &objs {
            assert!(o.is_file(), "missing object {}", o.display());
        }

        let prefix = Command::new(&tools.lean).arg("--print-prefix").envs(&env).output()?;
        assert!(prefix.status.success());
        let prefix = String::from_utf8_lossy(&prefix.stdout).trim().to_string();
        let out = Command::new(&bin)
            .arg("--statement-dump")
            .arg("TurboLean.Blake3")
            .envs(&env)
            .env("LEAN", &tools.lean)
            .env("LEAN_PATH", &scratch)
            .env("LD_LIBRARY_PATH", format!("{prefix}/lib/lean:{prefix}/lib"))
            .output()?;
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            out.status.success() && stdout.contains("\"audit\":\"TurboLean.Blake3."),
            "fresh turbo-zygote must run --statement-dump: status={:?} stdout={} stderr={}",
            out.status,
            stdout.chars().take(400).collect::<String>(),
            String::from_utf8_lossy(&out.stderr)
        );
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn test_rss_watchdog_enforces_per_worker_ceiling() {
        // Over the ceiling: killed while the request is in flight.
        let mut hog = Command::new("/bin/sh")
            .args(["-c", "x=$(head -c 33554432 /dev/zero | tr '\\0' a); sleep 60"])
            .spawn()
            .unwrap();
        let (stop, rx) = std::sync::mpsc::channel::<()>();
        let bound = std::thread::spawn(move || {
            std::thread::sleep(std::time::Duration::from_secs(20));
            drop(stop);
        });
        assert!(rss_watchdog(hog.id(), 8, &rx), "a 32 MiB worker exceeds an 8 MiB ceiling");
        use std::os::unix::process::ExitStatusExt;
        assert_eq!(hog.wait().unwrap().signal(), Some(libc::SIGKILL));
        drop(bound);
        // Under the ceiling: the watchdog returns as soon as the request finishes.
        let mut idle = Command::new("/bin/sh").args(["-c", "sleep 60"]).spawn().unwrap();
        let (stop, rx) = std::sync::mpsc::channel::<()>();
        let t0 = std::time::Instant::now();
        std::thread::spawn(move || {
            std::thread::sleep(std::time::Duration::from_millis(50));
            drop(stop);
        });
        assert!(!rss_watchdog(idle.id(), u64::MAX, &rx));
        assert!(t0.elapsed() < std::time::Duration::from_secs(5));
        assert!(idle.try_wait().unwrap().is_none(), "an in-budget worker is left alive");
        let _ = idle.kill();
        let _ = idle.wait();
    }
}

/// H2.3: the bounded request queue the cross-file replay fan-out runs on. These tests use
/// stub workers (no Lean): the scheduling properties (width bound, deterministic result
/// order, fail-closed stop) are the queue's own, whatever the requests do.
#[cfg(test)]
mod pool_queue_tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[test]
    fn queue_runs_workers_concurrently_and_preserves_result_order() {
        let live = AtomicUsize::new(0);
        let max_live = AtomicUsize::new(0);
        let (finished, outcomes) = run_request_queue_over_workers(
            vec![0usize, 1, 2],
            9,
            |_: &usize| false,
            |_w, idx| {
                let now = live.fetch_add(1, Ordering::SeqCst) + 1;
                max_live.fetch_max(now, Ordering::SeqCst);
                std::thread::sleep(std::time::Duration::from_millis(40));
                live.fetch_sub(1, Ordering::SeqCst);
                (idx * 10, QueueWorkerFate::Healthy)
            },
        );
        assert_eq!(finished.len(), 3);
        assert!(finished
            .iter()
            .all(|(_, fate)| *fate == QueueWorkerFate::Healthy));
        let vals: Vec<usize> = outcomes.into_iter().map(|o| o.unwrap()).collect();
        assert_eq!(
            vals,
            (0..9).map(|i| i * 10).collect::<Vec<_>>(),
            "results must come back in request order whatever the completion order"
        );
        assert!(
            max_live.load(Ordering::SeqCst) <= 3,
            "more concurrent requests than workers"
        );
        // H2.3: the concurrency counter is the proof; a wall-time bound
        // flakes on a loaded runner and was removed.
        assert!(
            max_live.load(Ordering::SeqCst) >= 2,
            "9 sleep-shaped requests over 3 workers never overlapped: the queue ran serially"
        );
    }

    #[test]
    fn queue_stops_scheduling_after_a_fatal_result_and_leaves_unrun_slots_none() {
        // Deterministic (review F8): one worker drains serially, so the fatal stop's
        // boundary is exact — no sleep or scheduler window decides what ran. (With
        // several workers the stop lands within an unobservable window by design; the
        // width and drain properties are the concurrency test's.)
        // Review r2 F6: the fatal request keeps a Healthy fate, so only the fatal-stop
        // branch can end the loop — a deleted stop branch turns this red instead of
        // hiding behind the Dead-fate retirement break.
        let (finished, outcomes) = run_request_queue_over_workers(
            vec![0usize],
            12,
            |v: &usize| *v == 1,
            |_w, idx| (idx, QueueWorkerFate::Healthy),
        );
        assert_eq!(outcomes.len(), 12);
        assert_eq!(outcomes[0], Some(0));
        assert_eq!(outcomes[1], Some(1), "the fatal request's own result is kept");
        assert_eq!(
            outcomes.iter().flatten().count(),
            2,
            "the queue scheduled past the fatal result"
        );
        assert!(
            outcomes[2..].iter().all(|o| o.is_none()),
            "slots past the fatal stop must stay None (the caller fails closed on them)"
        );
        assert!(
            finished
                .iter()
                .all(|(_, fate)| *fate == QueueWorkerFate::Healthy),
            "the fatal verdict is the result's, not the worker's"
        );
    }

    #[test]
    fn queue_with_no_workers_leaves_every_slot_none() {
        let (finished, outcomes) = run_request_queue_over_workers(
            Vec::<usize>::new(),
            3,
            |_: &usize| false,
            |_w, idx| (idx, QueueWorkerFate::Healthy),
        );
        assert!(finished.is_empty());
        assert!(outcomes.iter().all(|o| o.is_none()));
    }
}
