//! Parallel prefetch of the import closure that the import refresh walks visit (#791).
//!
//! The walks (`ensure_project_imports_fresh` with its dependency Lake-trace walk, then
//! `ensure_imported_oleans_replayed`) visit the closure one module at a time, reading source
//! analyses and per-file artifact hashes through stat-keyed memos of the current memo window. This
//! fills those memos first, on worker threads, once per project root and memo window. It writes
//! only the process memos and shm cache entries a walk would write, under the rules a walk stores
//! them under, and drops every result and error: an entry is used only while a fresh stat still
//! matches, so a rewritten file is read again, and an unreadable one is left to the walk, which
//! fails as it does today. Each entry is what the walk would compute from the same bytes, so no
//! freshness decision changes.

use super::*;

/// What one prefetch did. `workers == 0` means it did not run.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ImportPrefetchReport {
    pub(crate) workers: usize,
    /// Distinct non-toolchain module names visited.
    pub(crate) modules: usize,
    /// The largest level. Under two, every level ran on the calling thread.
    pub(crate) widest: usize,
}

/// Worker cap when `TURBO_LEAN_JOBS` is unset (the external `.olean` digest pool uses the same).
const DEFAULT_IMPORT_PREFETCH_WORKERS: usize = 8;

/// The project roots prefetched in the current memo window (older windows are dropped).
static PREFETCHED_ROOTS: Mutex<Vec<(u64, PathBuf)>> = Mutex::new(Vec::new());

/// `TURBO_LEAN_JOBS` (which `check --jobs` exports) when set, capped at the host's CPUs; else the
/// host's CPUs capped at [`DEFAULT_IMPORT_PREFETCH_WORKERS`]. `1` turns the prefetch off.
pub(crate) fn import_prefetch_workers() -> usize {
    let cpus = std::thread::available_parallelism().map_or(1, |n| n.get());
    let jobs = std::env::var("TURBO_LEAN_JOBS").ok().and_then(|v| v.trim().parse::<usize>().ok());
    let jobs = jobs.filter(|&n| n > 0);
    jobs.map_or(cpus.min(DEFAULT_IMPORT_PREFETCH_WORKERS), |j| j.min(cpus)).max(1)
}

/// Warm the memos for the import closure of `targets` in `project_dir` with `workers` threads,
/// level by level from the targets' header imports. Toolchain modules are not visited. A repeat
/// call for the same root in the same memo window does nothing.
pub(crate) fn prefetch_import_closure(
    project_dir: &Path,
    targets: &[PathBuf],
    workers: usize,
) -> ImportPrefetchReport {
    if workers < 2 || !first_prefetch_in_window(project_dir) {
        return ImportPrefetchReport::default();
    }
    let Ok(cfg) = resolve_project_config(project_dir) else {
        return ImportPrefetchReport::default();
    };
    // The search directories `ensure_imported_oleans_replayed` resolves `.olean`s along.
    let (lean_path, _) = build_lean_search_path(&cfg, false);
    let mut dirs: Vec<PathBuf> = std::env::split_paths(&lean_path).collect();
    if !cfg.toolchain_lib_lean.as_os_str().is_empty() && !dirs.contains(&cfg.toolchain_lib_lean) {
        dirs.push(cfg.toolchain_lib_lean.clone());
    }
    // A target edited inside the stat trust window would not be stored, and the walk would
    // analyze it again, so only its header is read then.
    let now = crate::zygote::wall_clock_ns();
    let mut frontier: Vec<String> = targets
        .iter()
        .flat_map(|t| match path_regular_stat_sig_nofollow(t) {
            Some(sig) if olean_stat_sig_trusted_at(&sig, now) => {
                load_source_analysis_cached(t).map(|a| a.header.imports.clone()).unwrap_or_default()
            }
            _ => fs::read_to_string(t).map(|s| parse_header_imports(&s)).unwrap_or_default(),
        })
        .collect();
    // Worker threads start outside the caller's untrusted-verification scope (a thread-local),
    // so each one re-enters it.
    let bypass = crate::shm_cache::is_untrusted_shm_bypass_active();
    let (mut seen, mut modules, mut widest) = (HashSet::new(), 0, 0);
    loop {
        frontier.retain(|m| !is_builtin_toolchain_prefix_name(m) && seen.insert(m.clone()));
        if frontier.is_empty() {
            break;
        }
        modules += frontier.len();
        widest = widest.max(frontier.len());
        let level = &frontier;
        let next = lake_build::par_map_indexed(level.len(), 2, workers, |i| {
            let _bypass = bypass.then(crate::shm_cache::enter_untrusted_shm_bypass);
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                prefetch_module(&cfg, &dirs, &level[i])
            }))
            .unwrap_or_default()
        });
        frontier = next.into_iter().flatten().collect();
    }
    ImportPrefetchReport { workers, modules, widest }
}

/// Record `root` as prefetched in the current memo window; `false` if it already was there, or
/// if the record cannot be read.
fn first_prefetch_in_window(root: &Path) -> bool {
    let window = current_memo_window();
    let Ok(mut done) = PREFETCHED_ROOTS.lock() else {
        return false;
    };
    done.retain(|(w, _)| *w == window);
    let first = !done.iter().any(|(_, r)| r == root);
    if first {
        done.push((window, root.to_path_buf()));
    }
    first
}

/// Warm what the walks read for `module` (its source analysis, its `.olean` with parsed imports,
/// and the companion files hashed beside it) and return the module's imports for the next level.
fn prefetch_module(cfg: &ProjectConfig, dirs: &[PathBuf], module: &str) -> Vec<String> {
    let mut next = Vec::new();
    let spec = resolve_module_in_package(&cfg.root_pkg, true, module).or_else(|| {
        match resolve_import_site(cfg, module) {
            ImportSite::Module(spec) => Some(*spec),
            _ => None,
        }
    });
    if let Some(analysis) = spec.and_then(|s| load_source_analysis_cached(&s.src_path).ok()) {
        next.extend(analysis.header.imports.iter().cloned());
    }
    let Some(olean) = resolve_olean_along_search_dirs(dirs, module) else {
        return next;
    };
    if is_verified_toolchain_olean_file(&cfg.toolchain_lib_lean, Some(&cfg.lean_githash), &olean) {
        return next;
    }
    // As `read_olean_binary_imports_cached` decides it.
    let allow_shm = !crate::shm_cache::is_untrusted_shm_bypass_active();
    if let Ok(entry) = hash_single_artifact_file_cached(&olean, true, allow_shm) {
        if let Some((imports, _)) = entry.olean_imports {
            next.extend(imports.into_iter().map(|i| i.module));
        }
    }
    for (_, companion) in olean_artifact_paths(&olean).into_iter().skip(1) {
        if companion.is_file() {
            let _ = hash_single_artifact_file_cached(&companion, false, allow_shm);
        }
    }
    next
}
