use anyhow::{Context, Result};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::db::TurboStore;
use crate::splitter;

use super::*;

pub(crate) fn find_project_root(start: &Path) -> PathBuf {
    let mut cur = if start.is_file() {
        start
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."))
            .to_path_buf()
    } else if start.as_os_str().is_empty() {
        PathBuf::from(".")
    } else {
        start.to_path_buf()
    };
    if let Ok(canon) = cur.canonicalize() {
        cur = canon;
    }
    let mut dir = cur.as_path();
    loop {
        if dir.join("lean-toolchain").exists()
            || dir.join("lakefile.lean").exists()
            || dir.join("lakefile.toml").exists()
            || dir.join("lake-manifest.json").exists()
        {
            return dir.to_path_buf();
        }
        match dir.parent() {
            Some(parent) if parent != dir && !parent.as_os_str().is_empty() => dir = parent,
            _ => break,
        }
    }
    cur
}

pub(crate) fn detect_toolchain(project_dir: &Path) -> String {
    let tc_file = project_dir.join("lean-toolchain");
    if let Ok(s) = fs::read_to_string(&tc_file) {
        return s.trim().to_string();
    }
    let root = find_project_root(project_dir);
    let root_tc = root.join("lean-toolchain");
    if let Ok(s) = fs::read_to_string(&root_tc) {
        return s.trim().to_string();
    }
    "leanprover/lean4:v4.36.0".to_string()
}

use crate::module_builder::path_to_utf8_env_entry;

/// Every entry a Lake env carries must be absolute BEFORE anything is cached or served: a
/// relative entry would be checked against one directory and resolved by Lean against another
/// (whatever cwd the consuming process has), and a cached relative entry would serve on the
/// first call and fail on every later hit. All of `spawn_lake_env`'s entries derive from the
/// project dir or the toolchain root, so making the project dir absolute makes them absolute:
/// canonicalize when possible, keep an absolute path on canonicalize failure, absolutize a
/// relative one against the cwd, and fail closed when neither works.
fn absolute_project_dir(project_dir: &Path) -> Result<PathBuf> {
    let p = match project_dir.canonicalize() {
        Ok(p) => p,
        Err(_) if project_dir.is_absolute() => project_dir.to_path_buf(),
        Err(_) => std::env::current_dir()
            .map(|cwd| cwd.join(project_dir))
            .with_context(|| {
                format!(
                    "project dir `{}` is relative and the process cwd is unreadable, so no absolute Lake env can be built",
                    project_dir.display()
                )
            })?,
    };
    // Fail UP FRONT on a path-list separator in the project path itself: every search-path
    // entry this module builds derives from it (Lean splits LEAN_PATH on `:`; the dynamic
    // loader splits LD_LIBRARY_PATH on `:` and `;`), so such a project can never import or
    // load from its own build dirs — and without this check the failure surfaces far
    // downstream as "must be absolute: `<fragment the user never wrote>`". `;` is rejected
    // although Lean itself tolerates it, because the LD entries are built from this path
    // unconditionally and a fragmented loader entry resolves relative to the cwd.
    for sep in [':', ';'] {
        anyhow::ensure!(
            !p.to_string_lossy().contains(sep),
            "project dir `{}` contains `{sep}`, a path-list separator (LEAN_PATH splits on \
             `:`; LD_LIBRARY_PATH on `:` and `;`), so search-path entries under it cannot \
             work; use a project path without `{sep}`",
            p.display()
        );
    }
    Ok(p)
}

/// Build a project's Lake env in its CACHE FORM: absolute, tool-derived entries only. This
/// map (and so every SQLite row and shared-memory copy made from it) deliberately carries no
/// per-process value — no caller `LEAN_PATH`, no inherited `LD_LIBRARY_PATH`. Nothing hands
/// this map, a raw `get_lake_env` row or the shm JSON to a Lean process directly: a serve
/// appends the per-process halves first, in the process that owns them. The `LEAN_PATH`
/// entries are validated one by one as the map is built (`path_to_utf8_lean_path_entry` per
/// entry, plus the absolute backstop at the end).
pub(crate) fn spawn_lake_env(project_dir: &Path) -> Result<HashMap<String, String>> {
    Ok(spawn_lake_env_with_pairs(project_dir)?.0)
}

/// `spawn_lake_env` plus the validated `(path, entry)` pairs its construction produced, for
/// the resolver's fresh tier, which serves immediately and must not re-walk the disk the
/// construction just checked. Private: every other caller wants the map alone.
fn spawn_lake_env_with_pairs(
    project_dir: &Path,
) -> Result<(HashMap<String, String>, Vec<(PathBuf, String)>)> {
    crate::module_builder::ensure_caller_lean_path_utf8()?;
    let tc = detect_toolchain(project_dir);
    let tools = crate::module_builder::ToolchainExecutables::resolve(project_dir, &tc)?;
    let tc_root = tools
        .lean
        .parent()
        .and_then(Path::parent)
        .context("Missing toolchain prefix")?;
    let canon_proj = absolute_project_dir(project_dir)?;
    let tc_lib_lean = tc_root.join("lib/lean");
    let tc_lib = tc_root.join("lib");

    let mut lean_path_parts = Vec::new();
    for dir in collect_project_lean_lib_dirs(&canon_proj) {
        let s = crate::module_builder::path_to_utf8_lean_path_entry(&dir)?;
        // Declared dirs (the project's own and manifest packages) fail hard, with the real
        // cause, when their path carries the list separator; scan-only strays are skipped.
        ensure_entry_has_no_separator(&s, &dir, "LEAN_PATH")?;
        if !lean_path_parts.contains(&s) {
            lean_path_parts.push(s);
        }
    }
    let mut ld_parts = vec![path_to_utf8_env_entry(
        &canon_proj.join(".lake/build/lib"),
        "LD_LIBRARY_PATH",
    )?];
    let pkgs_dir = canon_proj.join(".lake").join("packages");
    if let Ok(entries) = fs::read_dir(&pkgs_dir) {
        let mut pkg_dirs: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
        pkg_dirs.sort();
        for pkg_dir in pkg_dirs {
            let pkg_lib = pkg_dir.join(".lake/build/lib");
            if pkg_lib.is_dir() {
                // A scan-only folder (not named by the manifest) must not break the resolve:
                // an unrepresentable path is skipped with a warning, while a MANIFEST-LISTED
                // package fails the spawn hard (the LEAN_PATH side's collect fires first;
                // the manifest arm below is this variable's own check). The LD rule is
                // DELIBERATELY weaker than the LEAN_PATH scan's symlink-chasing walk: the
                // entry must be valid UTF-8 BYTES, but the loader resolves symlinks itself,
                // so a validly NAMED dir symlinked into a non-UTF-8 target stays usable here
                // while the LEAN_PATH side drops it (the straylink phase pins both sides).
                match crate::module_builder::path_to_utf8_env_entry(&pkg_lib, "LD_LIBRARY_PATH")
                    .and_then(|s| scanned_entry_no_separator(s, "LD_LIBRARY_PATH"))
                {
                    Ok(s) => ld_parts.push(s),
                    Err(e) => warn_scan_skip_once(&pkg_lib, &e),
                }
            }
        }
    }
    if let Ok((_, manifest_pkgs, _)) =
        crate::module_builder::parse_lake_manifest(&canon_proj, false)
    {
        for mp in manifest_pkgs {
            let pkg_lib = mp
                .dir
                .canonicalize()
                .unwrap_or(mp.dir)
                .join(".lake/build/lib");
            if pkg_lib.is_dir() {
                let s = path_to_utf8_env_entry(&pkg_lib, "LD_LIBRARY_PATH")?;
                // A manifest package is a declared dependency: a separator in its path
                // fails hard with the cause (the scan arm above skips the same shape).
                ensure_entry_has_no_separator(&s, &pkg_lib, "LD_LIBRARY_PATH")?;
                if !ld_parts.contains(&s) {
                    ld_parts.push(s);
                }
            }
        }
    }
    lean_path_parts.push(crate::module_builder::path_to_utf8_lean_path_entry(&tc_lib_lean)?);
    ld_parts.push(path_to_utf8_env_entry(&tc_lib_lean, "LD_LIBRARY_PATH")?);
    ld_parts.push(path_to_utf8_env_entry(&tc_lib, "LD_LIBRARY_PATH")?);
    // The inherited LD_LIBRARY_PATH is deliberately NOT part of this map: the map is cached
    // under the project's key, and an inherited value is per process. `serve_lake_env`
    // appends the current process's filtered value on every serve, so the first caller's
    // library path is never frozen into the cache and the drop warnings print for the
    // process that owns the dropped entries.

    let mut env_map = HashMap::new();
    env_map.insert("LEAN_PATH".to_string(), lean_path_parts.join(":"));
    env_map.insert(
        "LEAN_SRC_PATH".to_string(),
        format!("{}:{}/src/lean", canon_proj.display(), tc_root.display()),
    );
    env_map.insert("LD_LIBRARY_PATH".to_string(), ld_parts.join(":"));
    tools.apply_env(&mut env_map);
    env_map.insert(
        "LEAN_STACK_SIZE_KB".to_string(),
        std::env::var("LEAN_STACK_SIZE_KB").unwrap_or_else(|_| "262144".to_string()),
    );
    // Backstop for the absolute-entries contract above: nothing relative may leave this
    // function, whatever source produced it, because callers cache this map as is. The pairs
    // collected here are the validated view the serve reuses.
    let mut pairs = Vec::new();
    for p in
        crate::module_builder::split_lean_path_entries(std::ffi::OsStr::new(&env_map["LEAN_PATH"]))
    {
        anyhow::ensure!(
            p.is_absolute(),
            "Lake env LEAN_PATH entry must be absolute: `{}`",
            p.display()
        );
        let s = p
            .to_str()
            .map(str::to_owned)
            .ok_or_else(|| anyhow::anyhow!("non-UTF8 LEAN_PATH is unsupported"))?;
        pairs.push((p, s));
    }
    Ok((env_map, pairs))
}

/// The caller-merge half of `serve_lake_env`: fold the caller's `LEAN_PATH` into the env's,
/// reusing the validated `(path, entry)` pairs instead of re-walking the project entries.
/// The caller value is resolved ONCE by the caller and passed in, so one serve cannot read
/// the environment twice and act on two different values.
fn merge_caller_lean_path_entries(
    env_map: &mut HashMap<String, String>,
    project_pairs: &[(PathBuf, String)],
    caller_lp: Option<&str>,
) -> Result<()> {
    let Some(caller_lp) = caller_lp else {
        return Ok(());
    };
    let caller_dirs: Vec<PathBuf> =
        crate::module_builder::split_lean_path_entries(std::ffi::OsStr::new(caller_lp)).collect();
    if caller_dirs.is_empty() {
        return Ok(());
    }
    let tc_lib = env_map.get("LEAN").map(PathBuf::from).and_then(|b| b.parent()?.parent().map(|r| r.join("lib/lean")));
    let entry = env_map.entry("LEAN_PATH".to_string()).or_default();
    let (mut merged, mut tc_tail) = (Vec::new(), Vec::new());
    let push_unique = |dst: &mut Vec<String>, s: String| {
        if !dst.contains(&s) {
            dst.push(s);
        }
    };
    for (anchored, s) in project_pairs {
        let dst = if tc_lib.as_deref().is_some_and(|tc| crate::zygote::is_toolchain_dir_match(anchored, Some(tc))) {
            &mut tc_tail
        } else {
            &mut merged
        };
        push_unique(dst, s.clone());
    }
    // One base read, tolerating a missing cwd: an all-absolute caller LEAN_PATH must merge
    // under a deleted cwd the way the project half already survives one; only a relative
    // caller entry still needs the base, and errors through the anchor when there is none.
    let caller_base = crate::module_builder::default_lean_path_anchor_cwd().ok().flatten();
    for p in caller_dirs {
        let anchored =
            crate::module_builder::anchor_lean_path_entry_with_base(p, caller_base.as_deref())?;
        push_unique(&mut merged, crate::module_builder::path_to_utf8_lean_path_entry(&anchored)?);
    }
    for s in tc_tail {
        push_unique(&mut merged, s);
    }
    *entry = merged.join(":");
    Ok(())
}

/// Sentinel-on-error wrapper for envs handed out OUTSIDE the resolvers (a fresh
/// `spawn_lake_env` result, whose entries are absolute by construction). With no caller
/// `LEAN_PATH` this is a no-op, as it always was: the env was validated when it was built,
/// and callers that never merge must not start paying the walk or turning validation errors
/// into the sentinel. The caller value is read once.
pub(crate) fn merge_caller_lean_path(env_map: &mut HashMap<String, String>) {
    let res = (|| -> Result<()> {
        let caller_lp = crate::module_builder::caller_lean_path_utf8()?;
        let has_caller_entries = caller_lp.as_deref().is_some_and(|lp| {
            crate::module_builder::split_lean_path_entries(std::ffi::OsStr::new(lp))
                .next()
                .is_some()
        });
        if !has_caller_entries {
            return Ok(());
        }
        let pairs = validate_project_lean_path_entries(env_map)?;
        merge_caller_lean_path_entries(env_map, &pairs, caller_lp.as_deref())
    })();
    if res.is_err() {
        env_map.insert(
            "LEAN_PATH".to_string(),
            crate::module_builder::INVALID_LEAN_PATH_SENTINEL.to_string(),
        );
    }
    // The per-process LD append is not conditional on the caller's LEAN_PATH and cannot
    // fail; a fresh spawn result no longer carries the inherited value itself.
    append_inherited_ld_library_path(env_map);
}

pub(super) fn hardlink_tree_recursive(src: &Path, dst: &Path) -> usize {
    let Ok(entries) = fs::read_dir(src) else {
        return 0;
    };
    let _ = fs::create_dir_all(dst);
    let mut count = 0usize;
    for entry in entries.flatten() {
        let path = entry.path();
        let name = entry.file_name();
        if name == ".git" {
            continue;
        }
        let target = dst.join(&name);
        if path.is_dir() {
            count += hardlink_tree_recursive(&path, &target);
        } else if path.is_file()
            && !target.exists()
            && (fs::hard_link(&path, &target).is_ok() || fs::copy(&path, &target).is_ok())
        {
            count += 1;
        }
    }
    count
}

pub(super) fn strip_module_artifact_rel_slash(rel_path: &Path) -> Option<String> {
    let rel_str = rel_path.to_string_lossy().replace('\\', "/");
    let stripped = rel_str
        .strip_prefix("lib/lean/")
        .or_else(|| rel_str.strip_prefix("ir/"))?;
    let stripped = stripped.strip_suffix(".hash").unwrap_or(stripped);
    for suffix in [
        ".olean.server",
        ".olean.private",
        ".ir.sig",
        ".olean",
        ".ilean",
        ".ir",
        ".trace",
        ".setup.json",
        ".c",
    ] {
        if let Some(stem) = stripped.strip_suffix(suffix) {
            if !stem.is_empty() {
                return Some(stem.to_string());
            }
        }
    }
    None
}

pub(super) fn is_worktree_module_identical_to_main(
    main_project_dir: &Path,
    wt_project_dir: &Path,
    rel_slash: &str,
    memo: &mut HashMap<String, bool>,
    visiting: &mut HashSet<String>,
) -> bool {
    if let Some(&res) = memo.get(rel_slash) {
        return res;
    }
    if !visiting.insert(rel_slash.to_string()) {
        return true;
    }
    let main_src = resolve_project_lean_source(main_project_dir, rel_slash);
    let wt_src = resolve_project_lean_source(wt_project_dir, rel_slash);
    let ok = match (main_src, wt_src) {
        (None, None) => true,
        (Some(ms), Some(ws)) => {
            let same_hash = match (
                compute_cached_source_blake3(&ms),
                compute_cached_source_blake3(&ws),
            ) {
                (Some(mh), Some(wh)) => mh == wh,
                _ => false,
            };
            let main_olean = main_project_dir
                .join(".lake/build/lib/lean")
                .join(format!("{}.olean", rel_slash));
            let main_olean_fresh = match (
                fs::metadata(&main_olean).and_then(|m| m.modified()),
                fs::metadata(&ms).and_then(|m| m.modified()),
            ) {
                (Ok(om), Ok(sm)) => om >= sm,
                _ => false,
            };
            if !same_hash || !main_olean_fresh {
                false
            } else if let Some(imps) = read_header_imports_from_file(&ws) {
                imps.into_iter().all(|imp| {
                    let imp_slash = crate::module_builder::module_name_to_rel_slash(&imp);
                    if resolve_project_lean_source(main_project_dir, &imp_slash).is_some()
                        || resolve_project_lean_source(wt_project_dir, &imp_slash).is_some()
                    {
                        is_worktree_module_identical_to_main(
                            main_project_dir,
                            wt_project_dir,
                            &imp_slash,
                            memo,
                            visiting,
                        )
                    } else {
                        true
                    }
                })
            } else {
                false
            }
        }
        _ => false,
    };
    visiting.remove(rel_slash);
    memo.insert(rel_slash.to_string(), ok);
    ok
}

pub(super) fn hardlink_worktree_build_tree_verified(
    main_project_dir: &Path,
    wt_project_dir: &Path,
    build_root: &Path,
    src: &Path,
    dst: &Path,
    memo: &mut HashMap<String, bool>,
) -> usize {
    let Ok(entries) = fs::read_dir(src) else {
        return 0;
    };
    let _ = fs::create_dir_all(dst);
    let mut count = 0usize;
    for entry in entries.flatten() {
        let path = entry.path();
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        if name_str == ".git"
            || name_str == ".turbo_verified_sources.json"
            || name_str == ".turbo_lean_verified_sources.json"
        {
            continue;
        }
        let target = dst.join(&name);
        if path.is_dir() {
            count += hardlink_worktree_build_tree_verified(
                main_project_dir,
                wt_project_dir,
                build_root,
                &path,
                &target,
                memo,
            );
        } else if path.is_file() && !target.exists() {
            if let Ok(rel_in_build) = path.strip_prefix(build_root) {
                if let Some(rel_slash) = strip_module_artifact_rel_slash(rel_in_build) {
                    let mut visiting = HashSet::new();
                    if !is_worktree_module_identical_to_main(
                        main_project_dir,
                        wt_project_dir,
                        &rel_slash,
                        memo,
                        &mut visiting,
                    ) {
                        continue;
                    }
                }
            }
            if fs::copy(&path, &target).is_ok() {
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    let _ = fs::set_permissions(&target, fs::Permissions::from_mode(0o644));
                }
                count += 1;
            }
        }
    }
    count
}

#[allow(clippy::type_complexity)]
pub(super) static WORKTREE_AUTO_LINK_DISABLED_MEMO: std::sync::OnceLock<
    std::sync::Mutex<
        HashMap<
            PathBuf,
            (
                u64,
                Option<(PathBuf, crate::module_builder::FileStatFingerprint)>,
                bool,
            ),
        >,
    >,
> = std::sync::OnceLock::new();

pub(crate) fn clear_worktree_auto_link_memo() {
    if let Some(m) = WORKTREE_AUTO_LINK_DISABLED_MEMO.get() {
        if let Ok(mut g) = m.lock() {
            g.clear();
        }
    }
}

/// True when auto worktree `.lake` linking is opted out. Any one of `--no-auto-worktree-link`
/// (which sets `TURBO_LEAN_NO_WORKTREE_LINK`), `TURBO_LEAN_NO_WORKTREE_LINK=1`, or
/// `[worktree] auto_link = false` in `turbo-lean.toml` is enough.
pub(crate) fn worktree_auto_link_disabled(project_dir: &Path) -> bool {
    if crate::shm_cache::parse_relaxed_bool(
        &std::env::var("TURBO_LEAN_NO_WORKTREE_LINK").unwrap_or_default(),
    ) == Some(true)
    {
        return true;
    }
    let window = crate::module_builder::current_memo_window();
    let memo =
        WORKTREE_AUTO_LINK_DISABLED_MEMO.get_or_init(|| std::sync::Mutex::new(HashMap::new()));
    let toml_path = crate::shm_cache::find_nearest_project_toml(Some(project_dir));
    let toml_stat = toml_path.as_deref().map(|tp| {
        (
            tp.to_path_buf(),
            crate::module_builder::path_stat_fingerprint(tp),
        )
    });
    if let Ok(g) = memo.lock() {
        if let Some((w, cached_toml, res)) = g.get(project_dir) {
            if *w == window && *cached_toml == toml_stat {
                return *res;
            }
        }
    }
    let computed: Option<bool> = match toml_path.as_deref() {
        None => Some(false),
        Some(p) => fs::read_to_string(p).ok().map(|t| {
            crate::shm_cache::toml_value(&t, "worktree", "auto_link")
                .and_then(|v| crate::shm_cache::parse_relaxed_bool(&v))
                == Some(false)
        }),
    };
    let res = match computed {
        Some(v) => v,
        None => return true,
    };
    if let Ok(mut g) = memo.lock() {
        if crate::module_builder::current_memo_window() == window {
            if g.len() >= 1024 {
                g.clear();
            }
            g.insert(project_dir.to_path_buf(), (window, toml_stat, res));
        }
    }
    res
}

/// Automatically detect if `project_dir` is inside a git worktree (`git worktree add`) whose `.lake/build/lib`
/// is missing, and hardlink verified `.lake/build` + `.lake/packages` from the main repository's `.lake/` in `< 5 ms`.
pub(crate) fn auto_hardlink_worktree_oleans_from_main_repo(project_dir: &Path) -> usize {
    if worktree_auto_link_disabled(project_dir) {
        return 0;
    }
    if project_dir.join(".lake/build/lib").is_dir() {
        return 0;
    }
    let mut cur = Some(project_dir);
    let mut found_wt_root: Option<PathBuf> = None;
    while let Some(dir) = cur {
        if dir.join(".git").is_file() {
            found_wt_root = Some(dir.to_path_buf());
            break;
        }
        cur = dir.parent();
    }
    let Some(wt_root) = found_wt_root else {
        return 0;
    };
    let Ok(git_file) = fs::read_to_string(wt_root.join(".git")) else {
        return 0;
    };
    let Some(gitdir_str) = git_file
        .lines()
        .find_map(|l| l.strip_prefix("gitdir:").map(str::trim))
    else {
        return 0;
    };
    let gitdir_path = if Path::new(gitdir_str).is_absolute() {
        PathBuf::from(gitdir_str)
    } else {
        wt_root.join(gitdir_str)
    };
    let main_git_dir = if let Ok(common) = fs::read_to_string(gitdir_path.join("commondir")) {
        gitdir_path.join(common.trim())
    } else if let Some(p) = gitdir_path.parent().and_then(|p| p.parent()) {
        p.to_path_buf()
    } else {
        return 0;
    };
    let Ok(canon_git) = main_git_dir.canonicalize() else {
        return 0;
    };
    let Some(main_repo_root) = canon_git.parent() else {
        return 0;
    };
    let rel_sub = project_dir.strip_prefix(&wt_root).unwrap_or(Path::new(""));
    let main_project_dir = main_repo_root.join(rel_sub);
    if !main_project_dir.join(".lake").is_dir() {
        return 0;
    }
    for cfg_name in ["lean-toolchain", "lake-manifest.json"] {
        let m_cfg = main_project_dir.join(cfg_name);
        let w_cfg = project_dir.join(cfg_name);
        match (m_cfg.is_file(), w_cfg.is_file()) {
            (true, true) => {
                if fs::read(&m_cfg).ok() != fs::read(&w_cfg).ok() {
                    return 0;
                }
            }
            (false, false) => {}
            _ => return 0,
        }
    }
    let (Ok(m_cands), Ok(w_cands)) = (
        crate::module_builder::workspace_lake_config_candidates(&main_project_dir),
        crate::module_builder::workspace_lake_config_candidates(project_dir),
    ) else {
        return 0;
    };
    let rel_cands = |base: &Path, cands: &[PathBuf]| -> Option<Vec<(PathBuf, Vec<u8>)>> {
        let canon_base = base.canonicalize().unwrap_or_else(|_| base.to_path_buf());
        let mut out = Vec::with_capacity(cands.len());
        for c in cands {
            let canon_c = c.canonicalize().ok()?;
            let rel = canon_c.strip_prefix(&canon_base).ok()?.to_path_buf();
            let bytes = fs::read(&canon_c).ok()?;
            out.push((rel, bytes));
        }
        out.sort_by(|a, b| a.0.cmp(&b.0));
        Some(out)
    };
    match (
        rel_cands(&main_project_dir, &m_cands),
        rel_cands(project_dir, &w_cands),
    ) {
        (Some(mc), Some(wc)) if mc == wc => {}
        _ => return 0,
    }
    let may_have_inputs =
        crate::module_builder::workspace_may_declare_lake_inputs(&main_project_dir)
            || crate::module_builder::workspace_may_declare_lake_inputs(project_dir);
    let mut main_inputs_verified = true;
    if may_have_inputs {
        let (Ok(m_cfg), Ok(w_cfg)) = (
            crate::module_builder::resolve_project_config(&main_project_dir),
            crate::module_builder::resolve_project_config(project_dir),
        ) else {
            return 0;
        };
        let (Ok(m_dig), Ok(w_dig)) = (
            crate::module_builder::workspace_lake_inputs_digest(&m_cfg),
            crate::module_builder::workspace_lake_inputs_digest(&w_cfg),
        ) else {
            return 0;
        };
        if m_dig != w_dig || m_cfg.canonical_config_digest != w_cfg.canonical_config_digest {
            return 0;
        }
        if !m_dig.is_empty() {
            // Only link `.olean` artifacts from `main_project_dir` when its verified manifest
            // proves those `.olean`s were built against `m_dig` (preventing stale `.olean`s from
            // an un-rebuilt dirty main repo from being copied into a worktree with matching bytes).
            main_inputs_verified = load_verified_project_manifest(&main_project_dir).is_some()
                && m_cfg.dep_pkgs.iter().all(|dp| {
                    let dp_build = dp.build_root();
                    if !dp_build.is_dir() {
                        return true;
                    }
                    fs::read(dp_build.join(".turbo_verified_sources.json"))
                        .ok()
                        .and_then(|b| {
                            serde_json::from_slice::<crate::module_builder::VerifiedDepManifest>(&b)
                                .ok()
                        })
                        .is_some_and(|m| m.lake_inputs_digest == m_dig)
                });
            if !main_inputs_verified {
                return 0;
            }
        }
    }
    let _ = main_inputs_verified;
    let mut linked = 0usize;
    let src_pkgs = main_project_dir.join(".lake").join("packages");
    if src_pkgs.is_dir() {
        linked += hardlink_tree_recursive(&src_pkgs, &project_dir.join(".lake").join("packages"));
    }
    let src_build = main_project_dir.join(".lake").join("build");
    if src_build.is_dir() {
        let mut memo = HashMap::new();
        linked += hardlink_worktree_build_tree_verified(
            &main_project_dir,
            project_dir,
            &src_build,
            &src_build,
            &project_dir.join(".lake").join("build"),
            &mut memo,
        );
    }
    linked
}

/// Validate a served Lake env's own `LEAN_PATH` entries and return them with the path each
/// names. `serve_lake_env` runs this on every serve, caller `LEAN_PATH` or not: an entry can
/// stop being usable after it was cached (a lib dir replaced by a symlink to a non-UTF-8
/// dir, say), and whether the env is served must depend on the env's validity, not on
/// whether the caller happens to have a `LEAN_PATH` set (the caller-merge was the only
/// re-check before, so exactly that dependence existed). Every entry must be absolute —
/// `spawn_lake_env` guarantees that before anything is cached, so one rule covers hits and
/// misses alike, and a served env's raw string always names the directory that was checked.
/// The disk check is one `canonicalize` per entry on a built tree (the fast path), and an
/// entry whose leaf is not built yet goes through `path_to_utf8_lean_path_entry`, the same
/// check the spawn uses (every existing ancestor canonicalized, symlink hops on the missing
/// components chased), so a DANGLING symlink chain to a non-UTF-8 target fails here before a
/// later build makes the leaf real, a hit and a miss answer by one rule, and a hit stays
/// near the resolver doc's "< 0.2 ms".
fn validate_project_lean_path_entries(
    env_map: &HashMap<String, String>,
) -> Result<Vec<(PathBuf, String)>> {
    let Some(entry) = env_map.get("LEAN_PATH") else {
        return Ok(Vec::new());
    };
    let mut pairs = Vec::new();
    for p in crate::module_builder::split_lean_path_entries(std::ffi::OsStr::new(entry)) {
        let entry_label = p.display().to_string();
        let pair = (|| -> Result<(PathBuf, String)> {
            anyhow::ensure!(
                p.to_str().is_some_and(|s| !s.contains('\0')),
                "non-UTF8 LEAN_PATH is unsupported"
            );
            anyhow::ensure!(p.is_absolute(), "Lake env LEAN_PATH entry must be absolute");
            // One rule for hits and misses: a built entry canonicalizes in one syscall, and
            // an unbuilt leaf falls back to the spawn's own check, which canonicalizes every
            // existing ancestor and chases symlink hops on the missing components — a string
            // read of one hop's target is not enough, since a valid-UTF-8 link can point
            // through further hops into a non-UTF-8 dir.
            match fs::canonicalize(&p) {
                Ok(canon) => {
                    anyhow::ensure!(
                        canon.to_str().is_some_and(|s| !s.contains('\0')),
                        "non-UTF8 LEAN_PATH is unsupported"
                    );
                }
                Err(_) => {
                    crate::module_builder::path_to_utf8_lean_path_entry(&p)?;
                }
            }
            let s = p
                .to_str()
                .map(str::to_owned)
                .ok_or_else(|| anyhow::anyhow!("non-UTF8 LEAN_PATH is unsupported"))?;
            Ok((p, s))
        })()
        .with_context(|| {
            format!("project Lake env LEAN_PATH entry `{entry_label}` is not usable")
        })?;
        pairs.push(pair);
    }
    Ok(pairs)
}

/// Append the CURRENT process's filtered inherited `LD_LIBRARY_PATH` to the env's tool-derived
/// one. This runs at serve time, never at build time: the env map is cached per project, an
/// inherited value is per process, and freezing the first caller's library path into the
/// cache would hand it to every later caller (with the drop warnings printed only once, by
/// the wrong process). For the same reason the append is skipped when this process is
/// serving on someone else's behalf — in the daemon, or under a scoped caller env — since
/// `var_os` would then read the DAEMON's value (whichever client started it), not the client
/// being served: the `LEAN_PATH` side travels in the scoped caller env, no `LD_LIBRARY_PATH`
/// travels with a request, and appending nothing beats freezing a stranger's library path
/// into every answer.
fn append_inherited_ld_library_path(env_map: &mut HashMap<String, String>) {
    let Some(orig) = crate::module_builder::inherited_ld_library_path() else {
        return;
    };
    let inherited =
        crate::module_builder::split_inherited_utf8_env_entries(&orig, "LD_LIBRARY_PATH");
    if inherited.is_empty() {
        return;
    }
    let entry = env_map.entry("LD_LIBRARY_PATH".to_string()).or_default();
    let mut parts: Vec<String> = entry
        .split(':')
        .filter(|s| !s.is_empty())
        .map(str::to_owned)
        .collect();
    for s in inherited {
        if !parts.contains(&s) {
            parts.push(s);
        }
    }
    *entry = parts.join(":");
}

/// The one way a resolved Lake env reaches a caller: validate the env's own entries, merge
/// the caller's `LEAN_PATH` when one is set, and append the process's inherited
/// `LD_LIBRARY_PATH`. Every serve site goes through here so no half can be skipped on one
/// path and kept on another. The caller value is read once, up front.
pub(crate) fn serve_lake_env(env_map: &mut HashMap<String, String>) -> Result<()> {
    let caller_lp = crate::module_builder::caller_lean_path_utf8()?;
    let pairs = validate_project_lean_path_entries(env_map)?;
    merge_caller_lean_path_entries(env_map, &pairs, caller_lp.as_deref())?;
    append_inherited_ld_library_path(env_map);
    Ok(())
}

/// Resolve `LEAN_PATH` and environment variables once via SQLite `lake_env_cache` (< 0.2 ms),
/// shared `/dev/shm/turbo-lean-staging/lake_env_v1_<key>.json`, or static installed-toolchain paths.
pub(crate) fn resolve_lake_env(
    store: &TurboStore,
    project_dir: &Path,
) -> Result<(HashMap<String, String>, bool)> {
    crate::module_builder::ensure_caller_lean_path_utf8()?;
    let canon_dir = project_dir
        .canonicalize()
        .unwrap_or_else(|_| project_dir.to_path_buf());
    let _ = auto_hardlink_worktree_oleans_from_main_repo(&canon_dir);
    let project_key = TurboStore::compute_lake_env_key(&canon_dir);

    if let Some(mut cached) = store.get_lake_env(&project_key)? {
        sanitize_toolchain_env(&canon_dir, &mut cached)?;
        serve_lake_env(&mut cached)?;
        return Ok((cached, true));
    }

    let shm_env_path = store.fast_staging_dir().join(format!(
        "lake_env_v2_{}_{}.json",
        crate::build_epoch_short(),
        project_key
    ));
    if let Ok(bytes) = fs::read(&shm_env_path) {
        if let Ok(mut env_map) = serde_json::from_slice::<HashMap<String, String>>(&bytes) {
            if !env_map.is_empty() {
                let _ = store.put_lake_env(&project_key, &env_map);
                sanitize_toolchain_env(&canon_dir, &mut env_map)?;
                serve_lake_env(&mut env_map)?;
                return Ok((env_map, false));
            }
        }
    }

    let mut env_map = spawn_lake_env(&canon_dir)?;
    if !env_map.is_empty() {
        if let Ok(bytes) = serde_json::to_vec(&env_map) {
            let _ = crate::shm_cache::atomic_write_shm(&shm_env_path, &bytes);
        }
        let _ = store.put_lake_env(&project_key, &env_map);
    }
    sanitize_toolchain_env(&canon_dir, &mut env_map)?;
    serve_lake_env(&mut env_map)?;
    Ok((env_map, false))
}

pub(crate) fn resolve_or_share_lake_env(
    store: &TurboStore,
    canon_dir: &Path,
    env_key: &str,
) -> Result<Option<(HashMap<String, String>, bool)>> {
    crate::module_builder::ensure_caller_lean_path_utf8()?;
    if let Some(mut m) = store.get_lake_env(env_key)? {
        sanitize_toolchain_env(canon_dir, &mut m)?;
        serve_lake_env(&mut m)?;
        return Ok(Some((m, false)));
    }
    let shm_env_path = store.fast_staging_dir().join(format!(
        "lake_env_v2_{}_{}.json",
        crate::build_epoch_short(),
        env_key
    ));
    if let Ok(bytes) = fs::read(&shm_env_path) {
        if let Ok(mut env_map) = serde_json::from_slice::<HashMap<String, String>>(&bytes) {
            if !env_map.is_empty() {
                sanitize_toolchain_env(canon_dir, &mut env_map)?;
                serve_lake_env(&mut env_map)?;
                return Ok(Some((env_map, true)));
            }
        }
    }
    let mut env_map = spawn_lake_env(canon_dir)?;
    if !env_map.is_empty() {
        if let Ok(bytes) = serde_json::to_vec(&env_map) {
            let _ = crate::shm_cache::atomic_write_shm(&shm_env_path, &bytes);
        }
        sanitize_toolchain_env(canon_dir, &mut env_map)?;
        serve_lake_env(&mut env_map)?;
        return Ok(Some((env_map, true)));
    }
    Ok(None)
}

/// Ignore executable/PATH values from cached or project-provided Lake environments.
pub(crate) fn resolve_lean_bin(project: &Path) -> Result<String> {
    Ok(
        crate::module_builder::ToolchainExecutables::resolve(project, &detect_toolchain(project))?
            .lean
            .to_string_lossy()
            .into_owned(),
    )
}

pub(super) fn sanitize_toolchain_env(project: &Path, env: &mut HashMap<String, String>) -> Result<()> {
    crate::module_builder::ToolchainExecutables::resolve(project, &detect_toolchain(project))?
        .apply_env(env);
    Ok(())
}

pub(crate) fn collect_project_lean_lib_dirs(project_dir: &Path) -> Vec<PathBuf> {
    if project_dir.as_os_str().is_empty() {
        return Vec::new();
    }
    let mut dirs = Vec::new();
    let mut push = |p: PathBuf| {
        if !dirs.contains(&p) {
            dirs.push(p);
        }
    };
    let root_pkg = crate::module_builder::resolve_package_config(project_dir, false).ok();
    push(
        root_pkg
            .as_ref()
            .map(|c| c.build_root().join(&c.lean_lib_dir))
            .unwrap_or_else(|| project_dir.join(".lake/build/lib/lean")),
    );
    push(project_dir.join(".lake/build/lib/lean"));
    if let Ok((_, manifest_pkgs, manifest_hash_opt)) =
        crate::module_builder::parse_lake_manifest(project_dir, false)
    {
        for mp in manifest_pkgs {
            let pkg_root = mp.dir.canonicalize().unwrap_or(mp.dir);
            push(crate::module_builder::resolve_package_lean_lib_dir(
                &pkg_root,
                mp.config_file.as_deref(),
            ));
        }
        if manifest_hash_opt.is_none() {
            let pkgs_rel = root_pkg
                .as_ref()
                .map(|c| c.packages_dir.as_path())
                .unwrap_or_else(|| Path::new(".lake/packages"));
            if let Ok(entries) = fs::read_dir(project_dir.join(pkgs_rel)) {
                let mut pkg_dirs: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
                pkg_dirs.sort();
                for pkg_dir in pkg_dirs {
                    let lib = crate::module_builder::resolve_package_lean_lib_dir(&pkg_dir, None);
                    if lib.is_dir() {
                        push_scanned(&mut push, lib);
                    }
                }
            }
        }
    }
    if let Ok(entries) = fs::read_dir(project_dir.join(".lake/packages")) {
        let mut pkg_libs: Vec<PathBuf> = entries
            .flatten()
            .map(|e| crate::module_builder::resolve_package_lean_lib_dir(&e.path(), None))
            .filter(|p| p.is_dir())
            .collect();
        pkg_libs.sort();
        for p in pkg_libs {
            push_scanned(&mut push, p);
        }
    }
    dirs
}

/// The separators that fragment an entry of `var` at consumption time: Lean splits
/// `LEAN_PATH` (and `LEAN_SRC_PATH`) on `:`; the dynamic loader splits `LD_LIBRARY_PATH` on
/// `:` AND `;` (glibc's ld.so treats both as separators).
fn path_list_separators(var: &str) -> &'static [char] {
    if var == "LD_LIBRARY_PATH" {
        &[':', ';']
    } else {
        &[':']
    }
}

/// A scanned dir is usable as a path-list ENTRY only when its string form carries none of
/// the variable's separators: a legal-on-Linux `we:ird` package dir would otherwise join
/// into the variable and split back out as fragments — one of them relative — failing the
/// spawn's own absolute backstop (or the cache-form check on a cached copy, or the loader
/// itself for `;` on LD) and taking the WHOLE resolve down, exactly the one-stray-dir
/// breakage the scan skip exists to prevent.
fn scanned_entry_no_separator(s: String, var: &'static str) -> Result<String> {
    if let Some(sep) = s.chars().find(|c| path_list_separators(var).contains(c)) {
        anyhow::bail!(
            "the path contains `{sep}`, a {var} list separator, so it cannot be a list entry"
        );
    }
    Ok(s)
}

/// The DECLARED-dir counterpart of `scanned_entry_no_separator`: the project's own dirs and
/// manifest packages fail HARD with the real cause, up front, instead of surfacing far
/// downstream as "must be absolute: `<fragment the user never wrote>`". A declared
/// dependency that cannot be a list entry is a real error, where a scan-only stray is
/// skipped.
fn ensure_entry_has_no_separator(s: &str, dir: &Path, var: &str) -> Result<()> {
    if let Some(sep) = s.chars().find(|c| path_list_separators(var).contains(c)) {
        anyhow::bail!(
            "`{}` cannot be a {var} entry: its path contains `{sep}`, a {var} list \
             separator, so the search path built from it would fragment; use a path without \
             `{sep}`",
            dir.display()
        );
    }
    Ok(())
}

/// Warn once per path per process about a scanned `.lake/packages` dir that was skipped.
/// The scan runs in `spawn_lake_env`'s two collectors and again on every remote-path build,
/// so an unconditional eprintln repeats per stray dir per resolve (three prints per resolve,
/// re-printed on every remote check); and the skip's cause is the check's own error, not
/// always a non-UTF-8 name, so the message carries it instead of asserting one cause.
fn warn_scan_skip_once(lib: &Path, e: &anyhow::Error) {
    use std::collections::HashSet;
    use std::sync::{Mutex, OnceLock};
    static WARNED: OnceLock<Mutex<HashSet<PathBuf>>> = OnceLock::new();
    let warned = WARNED.get_or_init(|| Mutex::new(HashSet::new()));
    if warned
        .lock()
        .unwrap_or_else(|p| p.into_inner())
        .insert(lib.to_path_buf())
    {
        eprintln!(
            "[turbo-lean] warning: skipping an unusable dir under .lake/packages: `{}`: {e:#}",
            lib.display()
        );
    }
}

/// A dir found only by SCANNING `.lake/packages` (not named by the manifest) is skipped with
/// a warning when it fails THE SAME check the spawn runs on every pushed entry
/// (`path_to_utf8_lean_path_entry`: the path's own bytes, plus every ancestor and symlink
/// hop canonicalized): a leftover folder is not necessarily a dependency, and the downstream
/// conversion fails hard, so pushing anything that check would refuse — a non-UTF-8 NAME, or
/// a valid name symlinked into a non-UTF-8 dir alike — would let one stray dir break every
/// resolve. Manifest-listed packages are pushed unfiltered and still fail hard — they are
/// declared dependencies.
fn push_scanned(push: &mut impl FnMut(PathBuf), lib: PathBuf) {
    match crate::module_builder::path_to_utf8_lean_path_entry(&lib)
        .and_then(|s| scanned_entry_no_separator(s, "LEAN_PATH"))
    {
        Ok(_) => push(lib),
        Err(e) => warn_scan_skip_once(&lib, &e),
    }
}

pub(crate) fn try_resolve_remote_lean_path(
    canon_dir: &Path,
    env_vars: Option<&HashMap<String, String>>,
) -> Result<String> {
    let caller_lp = crate::module_builder::caller_lean_path_utf8()?;
    let mut parts = Vec::new();
    let mut push_part = |pb: PathBuf, require_exists: bool| -> Result<()> {
        if !require_exists || pb.exists() {
            let s = crate::module_builder::path_to_utf8_lean_path_entry(&pb)?;
            if !parts.contains(&s) {
                parts.push(s);
            }
        }
        Ok(())
    };
    for dir in collect_project_lean_lib_dirs(canon_dir) {
        push_part(dir, true)?;
    }
    let mut push_lp = |lp: &str, require_exists: bool| -> Result<()> {
        for path in crate::module_builder::split_lean_path_entries(std::ffi::OsStr::new(lp)) {
            push_part(crate::module_builder::anchor_lean_path_entry(path)?, require_exists)?;
        }
        Ok(())
    };
    if let Some(ref lp) = caller_lp {
        push_lp(lp, true)?;
    }
    if let Some(lp) = env_vars.and_then(|e| e.get("LEAN_PATH")) {
        push_lp(lp, false)?;
    }
    Ok(parts.join(":"))
}

pub(crate) fn resolve_remote_lean_path(
    canon_dir: &Path,
    env_vars: Option<&HashMap<String, String>>,
) -> String {
    try_resolve_remote_lean_path(canon_dir, env_vars)
        .unwrap_or_else(|_| crate::module_builder::INVALID_LEAN_PATH_SENTINEL.to_string())
}

#[cfg(test)]
pub(crate) fn compute_shard_key(toolchain: &str, shard: &splitter::TheoremShard) -> String {
    compute_shard_key_with_args(toolchain, shard, &[], None)
}

pub(crate) fn compute_shard_key_with_args(
    toolchain: &str,
    shard: &splitter::TheoremShard,
    lean_args: &[String],
    kernel_audit_digest: Option<&str>,
) -> String {
    let mut key_hasher = blake3::Hasher::new();
    // v10: the non-standard kernel-audit digest is bound into the key (roadmap G1a), so a verdict
    // from one kernel engine is never served to a run that selected another; the bump retires
    // rows a con-leche-only run cached under the standard-kernel domain.
    // The verifier provenance versions are bound too, so pre-replay receipts never match
    // and any later scanner/replay bump retires every older receipt.
    key_hasher.update(b"theorem-shard-v10:");
    key_hasher.update(crate::TURBO_LEAN_BUILD_EPOCH.as_bytes());
    key_hasher.update(b":");
    key_hasher.update(&crate::zygote::ZYGOTE_SCANNER_VERSION.to_le_bytes());
    key_hasher.update(&crate::zygote::ZYGOTE_REPLAY_VERSION.to_le_bytes());
    key_hasher.update(toolchain.as_bytes());
    key_hasher.update(b":");
    key_hasher.update(shard.prefix_env_hash.as_bytes());
    key_hasher.update(b":");
    key_hasher.update(shard.stmt_hash.as_bytes());
    key_hasher.update(b":");
    key_hasher.update(shard.proof_hash.as_bytes());
    if let Some(d) = kernel_audit_digest {
        key_hasher.update(b":kernel_audit:");
        key_hasher.update(d.as_bytes());
    }
    // A shard accepted under a wider axiom allowlist is no cache hit under the default one.
    let allowed = splitter::allowed_axioms();
    if allowed.len() > splitter::STANDARD_AXIOMS.len() {
        key_hasher.update(b":axioms:");
        key_hasher.update(allowed.join(",").as_bytes());
    }
    if let Some(ad) = crate::module_builder::effective_lean_args_digest(lean_args) {
        key_hasher.update(b":opts:");
        key_hasher.update(ad.as_bytes());
    }
    for (tag, env_key) in [
        ("csimp", "TURBO_LEAN_ALLOWED_CSIMP"),
        ("unsafe", "TURBO_LEAN_ALLOWED_UNSAFE"),
        ("impl_by", "TURBO_LEAN_ALLOWED_IMPLEMENTED_BY"),
        ("ffi", "TURBO_LEAN_ALLOWED_FFI"),
        ("ffi_cache_sources", crate::splitter::FFI_CACHE_SOURCES_ENV),
        ("host_effects", crate::splitter::TRUSTED_HOST_EFFECTS_ENV),
        ("trust_pure_elab", crate::splitter::TRUSTED_PURE_ELAB_ENV),
    ] {
        if let Ok(val) = std::env::var(env_key) {
            let trimmed = val.trim();
            if !trimmed.is_empty() {
                key_hasher.update(b":");
                key_hasher.update(tag.as_bytes());
                key_hasher.update(b":");
                key_hasher.update(trimmed.as_bytes());
            }
        }
    }
    key_hasher.finalize().to_hex().to_string()
}

pub(crate) fn par_map_indexed<T: Send, F: Fn(usize) -> T + Sync>(
    len: usize,
    min_parallel: usize,
    max_workers: usize,
    f: F,
) -> Vec<T> {
    if len < min_parallel {
        return (0..len).map(f).collect();
    }
    let workers = max_workers.min(len).max(1);
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    let f_ref = &f;
    let chunks: Vec<Vec<(usize, T)>> = std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(workers);
        for _ in 0..workers {
            let next_ref = &next_idx;
            handles.push(s.spawn(move || {
                let mut local = Vec::new();
                loop {
                    let i = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if i >= len {
                        break;
                    }
                    local.push((i, f_ref(i)));
                }
                local
            }));
        }
        handles
            .into_iter()
            .map(|h| h.join().unwrap_or_else(|p| std::panic::resume_unwind(p)))
            .collect()
    });
    let mut indexed: Vec<(usize, T)> = chunks.into_iter().flatten().collect();
    indexed.sort_unstable_by_key(|(i, _)| *i);
    indexed.into_iter().map(|(_, v)| v).collect()
}

/// Read `.lean` source files in parallel across worker threads while preserving input order.
pub(crate) fn read_lean_files_parallel(paths: &[PathBuf]) -> Vec<(PathBuf, String)> {
    let workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4);
    par_map_indexed(paths.len(), 8, workers, |i| {
        (
            paths[i].clone(),
            fs::read_to_string(&paths[i]).unwrap_or_default(),
        )
    })
}

/// Stat `.lean` files in parallel across worker threads while preserving input order.
pub(crate) fn stat_lean_files_parallel(paths: &[PathBuf]) -> Vec<Option<(String, i64, i64, i64)>> {
    let workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4);
    par_map_indexed(paths.len(), 16, workers, |i| {
        fs::metadata(&paths[i]).ok().map(|m| {
            let (ms, mn, sz) = TurboStore::extract_file_stat_tuple(&m);
            (paths[i].to_string_lossy().to_string(), ms, mn, sz)
        })
    })
}

#[allow(dead_code)]
pub(crate) fn parse_header_imports(src: &str) -> Vec<String> {
    crate::module_builder::parse_header_imports(src)
}

pub(crate) fn infer_project_dir_from_lean_file(path: &Path) -> PathBuf {
    let start_dir = if path.is_file() {
        path.parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."))
    } else if path.as_os_str().is_empty() {
        Path::new(".")
    } else {
        path
    };
    let mut cur = Some(start_dir);
    while let Some(dir) = cur {
        if dir.join("lakefile.lean").exists()
            || dir.join("lakefile.toml").exists()
            || dir.join("lake-manifest.json").exists()
            || dir.join("lean-toolchain").exists()
            || dir.join(".lake").is_dir()
        {
            return dir.to_path_buf();
        }
        cur = dir.parent().filter(|p| !p.as_os_str().is_empty());
    }
    start_dir.to_path_buf()
}

#[cfg(test)]
mod slice1b_leanpath_tests {
    use super::*;
    use crate::module_builder::{
        anchor_lean_path_str, caller_lean_path_utf8, resolve_import_site,
        resolve_olean_along_search_dirs, resolve_project_config, split_lean_path_entries,
        try_build_lean_search_path, try_trusted_lean_path_dirs, ImportSite, ScopedCallerEnvGuard,
    };

    /// `spawn_lake_env`'s project-dir normalization never returns a relative path: the
    /// entries it mints derive from this value, and a relative one would be cached raw and
    /// then rejected on every hit (the serve rule is absolute-only).
    #[test]
    fn absolute_project_dir_never_returns_relative() -> Result<()> {
        let _g = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let dir = std::env::temp_dir().join(format!(
            "s1b-absdir-{}-{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(&dir)?;
        let _cleanup = crate::pack::tests::RemoveOnDrop(dir.clone());
        let base = dir.canonicalize()?;
        // An existing dir canonicalizes.
        assert_eq!(absolute_project_dir(&base)?, base);
        // A missing relative path is absolutized against the cwd instead of passing through.
        let cwd_guard = crate::pack::tests::ScopedCwd::new()?;
        std::env::set_current_dir(&base)?;
        let out = absolute_project_dir(Path::new("no-such-proj"))?;
        assert!(out.is_absolute(), "got relative: {}", out.display());
        assert_eq!(out, base.join("no-such-proj"));
        // A missing ABSOLUTE path passes through as itself.
        assert_eq!(
            absolute_project_dir(&base.join("also-missing"))?,
            base.join("also-missing")
        );
        // A missing relative path under a DELETED cwd fails closed instead of minting a
        // relative project root.
        let doomed = base.join("doomed");
        fs::create_dir_all(&doomed)?;
        std::env::set_current_dir(&doomed)?;
        fs::remove_dir(&doomed)?;
        let err = absolute_project_dir(Path::new("no-such-proj"));
        drop(cwd_guard);
        assert!(
            format!("{:#}", err.expect_err("deleted cwd must fail closed"))
                .contains("no absolute Lake env can be built")
        );
        Ok(())
    }

    /// `try_build_lean_search_path` is the second `LD_LIBRARY_PATH` builder (module compiles
    /// run under it); it must agree with `spawn_lake_env` on non-UTF-8 paths: inherited
    /// entries are split, the valid ABSOLUTE ones kept, the non-UTF-8 and relative ones
    /// dropped with a warning (a relative entry, `.`/`lib`/a lone space, resolves against the
    /// loader's cwd, the hazard the split narrows), never the whole value silently emptied
    /// (the old `if let Ok(env::var(..))` shape).
    #[cfg(unix)]
    #[test]
    fn build_lean_search_path_keeps_valid_inherited_ld_entries_beside_non_utf8_ones() -> Result<()> {
        use std::os::unix::ffi::OsStrExt;
        // Bound before the env lock: `session_fixture_root` takes that lock on first use.
        let fixture_root = crate::pack::tests::session_fixture_root();
        let dir = fixture_root.join(format!("ld-inh-{}", crate::pack::next_tmp_id()));
        fs::create_dir_all(dir.join("keepme"))?;
        let _cleanup = crate::pack::tests::RemoveOnDrop(dir.clone());
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            dir.join("lakefile.toml"),
            "name = \"app\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\n",
        )?;
        fs::write(dir.join("App.lean"), "def appValue : Nat := 1\n")?;
        let dir = dir.canonicalize()?;
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _restore_lp = crate::pack::tests::ScopedEnvVar::unset("LEAN_PATH");
        let _restore_dm = crate::pack::tests::ScopedEnvVar::unset("TURBO_LEAN_DAEMON");
        let _restore_ld = crate::pack::tests::ScopedEnvVar::unset("LD_LIBRARY_PATH");
        if !crate::pack::tests::skip_unless_toolchain(&dir) {
            return Ok(());
        }
        let cfg = resolve_project_config(&dir)?;
        let (_, control_ld) = try_build_lean_search_path(&cfg, false)?;
        assert!(
            !control_ld.contains(char::REPLACEMENT_CHARACTER),
            "control: {control_ld}"
        );
        let keep_dir = dir.join("keepme");
        let mut inherited = keep_dir.as_os_str().as_bytes().to_vec();
        inherited.extend_from_slice(b":.:lib: :$ORIGIN/../lib:");
        inherited.extend_from_slice(dir.as_os_str().as_bytes());
        inherited.extend_from_slice(b"/inh_\xff");
        std::env::set_var("LD_LIBRARY_PATH", std::ffi::OsStr::from_bytes(&inherited));
        let (_, mixed_ld) = try_build_lean_search_path(&cfg, false)?;
        assert!(
            std::env::split_paths(&mixed_ld).any(|p| p == keep_dir),
            "the valid inherited entry must be kept: {mixed_ld}"
        );
        assert!(
            !mixed_ld.contains(char::REPLACEMENT_CHARACTER),
            "the non-UTF-8 inherited entry must be dropped, not converted: {mixed_ld}"
        );
        for rel in [".", "lib", " "] {
            assert!(
                !std::env::split_paths(&mixed_ld).any(|p| p == Path::new(rel)),
                "the relative inherited entry {rel:?} must be dropped: {mixed_ld}"
            );
        }
        assert!(
            mixed_ld.split(':').any(|s| s == "$ORIGIN/../lib"),
            "a loader-token inherited entry must be kept: {mixed_ld}"
        );
        // The untrusted builder ignores inherited values entirely, valid or not.
        let (_, untrusted_ld) = try_build_lean_search_path(&cfg, true)?;
        assert!(
            !std::env::split_paths(&untrusted_ld).any(|p| p == keep_dir),
            "untrusted builds must not take inherited entries: {untrusted_ld}"
        );
        Ok(())
    }

    #[test]
    fn end_to_end_lean_path_utf8_symlink_cwd_and_daemon_mcp_isolation() -> Result<()> {
        use std::os::unix::ffi::OsStrExt;
        let _g = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        // Drop guards, not trailing restore statements: a panicking assert inside the body
        // must not leak LEAN_PATH, TURBO_LEAN_DAEMON or the cwd into the tests that recover
        // the poisoned lock and run after this one.
        let _restore_lp = crate::pack::tests::ScopedEnvVar::unset("LEAN_PATH");
        let _restore_dm = crate::pack::tests::ScopedEnvVar::unset("TURBO_LEAN_DAEMON");
        let cwd_guard = crate::pack::tests::ScopedCwd::new()?;
        let dir = std::env::temp_dir().join(format!("s1b-lp-{}-{}", std::process::id(), crate::pack::next_tmp_id()));
        fs::create_dir_all(dir.join("app/shadow"))?;
        fs::create_dir_all(dir.join("caller/ext"))?;
        let base = dir.canonicalize()?;
        let (root, caller) = (base.join("app"), base.join("caller"));
        fs::write(root.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(root.join("lakefile.toml"), "name = \"app\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\n")?;
        fs::write(root.join("App.lean"), "import Std\ntheorem t : True := trivial\n")?;
        fs::write(root.join("shadow/Std.olean"), b"proj-rogue")?;
        fs::write(caller.join("ext/Std.olean"), b"caller-ext")?;
        let (decoy, shadow, lit, link_bad, hop2) = (base.join("s_\u{FFFD}"), base.join("shadow"), base.join(" literal "), base.join("link_bad"), base.join("hop2"));
        for d in [&decoy, &shadow, &lit] { fs::create_dir_all(d)?; fs::write(d.join("Std.olean"), b"rogue")?; }
        let mut raw = base.as_os_str().as_bytes().to_vec();
        raw.extend_from_slice(b"/s_\xff");
        let raw_pb = PathBuf::from(std::ffi::OsStr::from_bytes(&raw));
        fs::create_dir_all(&raw_pb)?;
        std::os::unix::fs::symlink(&raw_pb, &link_bad)?;
        std::os::unix::fs::symlink(&link_bad, &hop2)?;
        let res = (|| -> Result<()> {
            let cfg = resolve_project_config(&root)?;
            let mut store = TurboStore::open(Some(&base.join("store")))?;
            let sym_lp = std::ffi::OsString::from(format!("{}:{}", hop2.display(), shadow.display()));
            for bad_lp in [std::ffi::OsStr::from_bytes(&raw).to_os_string(), sym_lp] {
                std::env::set_var("LEAN_PATH", &bad_lp);
                for msg in [
                    format!("{:#}", try_trusted_lean_path_dirs(&cfg).err().expect("a non-UTF-8 LEAN_PATH entry was accepted")),
                    format!("{:#}", try_build_lean_search_path(&cfg, false).err().expect("a non-UTF-8 LEAN_PATH entry was accepted")),
                    format!("{:#}", try_resolve_remote_lean_path(&root, None).err().expect("a non-UTF-8 LEAN_PATH entry was accepted")),
                ] {
                    assert!(msg.contains("non-UTF8 LEAN_PATH is unsupported"), "{msg}");
                }
                let mut ev = HashMap::from([("LEAN_PATH".into(), "keep".into())]);
                merge_caller_lean_path(&mut ev);
                assert!(ev["LEAN_PATH"].contains('\0') && resolve_remote_lean_path(&root, None).contains('\0'));
                assert!(crate::zygote::try_resolve_zygote_context(&cfg.toolchain, &format!("{}:{}", link_bad.display(), shadow.display()), &HashMap::new(), &cfg.lean_bin, "Std").is_err());
                assert!(anchor_lean_path_str(&format!("{}:{}", link_bad.display(), shadow.display()), Some(&caller)).is_err());
                assert!(matches!(resolve_import_site(&cfg, "Std"), ImportSite::Unresolved));
                assert!(crate::check::run_check_command_with_options(&mut store, false, true, root.join("App.lean"), None, root.clone(), None, false, None, true, false).is_err());
                assert!(crate::lake_build::run_build_command_with_diagnostics_and_audit(&mut store, true, vec![], root.clone(), "trusted".into(), 1, true, None, true).is_err());
            }
            // BF-S1-2 + BF-S1b-2: caller cwd vs project_dir anchoring & daemon relative rejection
            std::env::set_current_dir(&caller)?;
            std::env::set_var("LEAN_PATH", "shadow");
            assert!(try_trusted_lean_path_dirs(&cfg)?.is_empty() && matches!(resolve_import_site(&cfg, "Std"), ImportSite::Toolchain));
            assert_eq!(anchor_lean_path_str("shadow", Some(&caller))?, caller.join("shadow").display().to_string());
            assert!(anchor_lean_path_str("shadow", None).is_err());
            std::env::set_var("LEAN_PATH", "ext");
            assert_eq!(try_trusted_lean_path_dirs(&cfg)?, vec![caller.join("ext")]);
            assert!(matches!(resolve_import_site(&cfg, "Std"), ImportSite::Prebuilt(p) if p == caller.join("ext/Std.olean")));
            // BF-S1b-1: daemon mode ignores ambient std::env LEAN_PATH while ScopedCallerEnvGuard forwards MCP caller LEAN_PATH
            std::env::set_var("TURBO_LEAN_DAEMON", "1");
            std::env::set_var("LEAN_PATH", &shadow);
            assert_eq!(caller_lean_path_utf8()?, None);
            assert!(crate::zygote::try_resolve_zygote_context(&cfg.toolchain, "ext", &HashMap::new(), &cfg.lean_bin, "Std").is_err());
            let with_cwd = HashMap::from([("TURBO_LEAN_CALLER_CWD".into(), caller.display().to_string())]);
            let zctx = crate::zygote::try_resolve_zygote_context(&cfg.toolchain, "ext", &with_cwd, &cfg.lean_bin, "Std")?;
            assert!(zctx.lean_path.contains(&caller.join("ext").display().to_string()) && !zctx.lean_path.contains(&shadow.display().to_string()));
            {
                let _mcp_guard = ScopedCallerEnvGuard::new(crate::module_builder::ScopedCallerEnv {
                    lean_path: Some("ext".into()),
                    ld_library_path: None,
                    lean_stack_size_kb: None,
                    caller_cwd: Some(caller.clone()),
                });
                assert_eq!(caller_lean_path_utf8()?, Some(caller.join("ext").display().to_string()));
                assert_eq!(try_trusted_lean_path_dirs(&cfg)?, vec![caller.join("ext")]);
            }
            std::env::remove_var("TURBO_LEAN_DAEMON");
            std::env::set_current_dir(cwd_guard.original())?;
            // BF-W1: whitespace preservation
            std::env::set_var("LEAN_PATH", format!(" {} ", shadow.display()));
            assert!(try_trusted_lean_path_dirs(&cfg)?.is_empty());
            let (lp, _) = try_build_lean_search_path(&cfg, false)?;
            let dirs: Vec<_> = split_lean_path_entries(std::ffi::OsStr::new(&lp)).collect();
            assert!(!dirs.contains(&shadow) && resolve_olean_along_search_dirs(&dirs, "Std") == Some(cfg.toolchain_lib_lean.join("Std.olean")));
            std::env::set_var("LEAN_PATH", &lit);
            assert_eq!(try_trusted_lean_path_dirs(&cfg)?, vec![lit.clone()]);
            assert_eq!(crate::pack::resolve_server_lean_env_and_bin(&store, &cfg.toolchain, "")?.0.get("LEAN_PATH").map(String::as_str), Some(""));
            std::env::set_var("LEAN_PATH", &shadow);
            assert!(!crate::zygote::try_resolve_zygote_context(&cfg.toolchain, "", &HashMap::from([("LEAN_PATH".into(), String::new())]), &cfg.lean_bin, "Std")?.lean_path.contains(&shadow.display().to_string()));
            fs::create_dir_all(root.join(".lake/build/lib/lean"))?;
            assert!(try_resolve_remote_lean_path(&root, None)?.starts_with(&format!("{}:", root.join(".lake/build/lib/lean").display())));
            Ok(())
        })();
        drop(cwd_guard);
        let _ = fs::remove_dir_all(&base);
        res
    }
}
