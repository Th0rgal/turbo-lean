//! Parallel prefetch of the import closure that the import refresh walks visit (#791).
//!
//! The walks (`ensure_project_imports_fresh` with its dependency Lake-trace walk, then
//! `ensure_imported_oleans_replayed`) visit the closure one module at a time, reading source
//! analyses and per-file artifact hashes through stat-keyed memos of the current memo window. This
//! fills those memos first, on worker threads, once the refresh's Lake input check has passed. It
//! reads each file the way the walks read it, within the trust domain of the call, and drops every
//! result and error: an entry is used only while a fresh stat still matches, so a rewritten file
//! is read again, and an unreadable one is left to the walk, which fails as it does today. Each
//! entry is what the walk would compute from the same bytes, so no freshness decision changes.
//!
//! The `.olean` is read lock-free, as the walks read it for its imports. Its companions are read
//! only through the walks' own miss path (`resolve_artifact_bundle_hashes`, with its stamp check)
//! under the package's shared publication flock. Without the prefetch, a companion with no entry
//! sends the walk to that path under that flock; with it, every companion entry the walk finds was
//! read the same way. The prefetch adds no companion read the serial walk would not have made
//! under the flock, and no other consistency guarantee.
//!
//! Before that, a worker looks every companion up the way the walks' fast path does, lock-free: a
//! stat that follows no link, then the stat-keyed per-file entry. When each one has an entry for
//! its current stat, or is an optional companion that is absent, the miss path would read nothing,
//! so the worker takes no flock and reads no companion bytes, only those entries. Any other
//! answer, an error included, takes the flock. The lookup only decides whether to warm: were it
//! ever to disagree with the walks' own, the cost would be a flock taken for nothing, or a
//! companion left cold that the walk then reads under its own locks.
//!
//! A worker that needs the flock takes it itself and hands it to the miss path, so the process-wide
//! publication mutex the walk takes there is never taken here. The flock alone keeps this
//! process's publishers out: each takes the package's exclusive flock on its own open of the
//! package directory before it writes, and `flock(2)` keeps separate opens apart even within one
//! process. A worker that waits on one package's flock holds nothing another worker or request
//! waits on. An `.olean` outside a `.lake/build` tree has no package flock, so its companions are
//! left to the walk.
//!
//! A panic in one module is caught on its worker, and leaves no lock poisoned: the memo locks are
//! held only around map reads and writes, never while bytes are parsed, the visited record shrugs
//! off poisoning, and the flock is released when its guard drops on the way out. The walk meets the
//! same file through its own error path. Without the catch, `par_map_indexed` would re-raise the
//! panic in a check that might never have read that file, and a failed thread spawn, which panics
//! outside it, is caught once per call.

use super::*;
use crate::zygote::OleanFileStatSig;

mod memo;
use std::sync::atomic::AtomicUsize;
use std::sync::PoisonError;

/// What one prefetch did. `workers == 0` means it visited nothing.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ImportPrefetchReport {
    pub(crate) workers: usize,
    /// Distinct non-toolchain modules visited, leaving out those an earlier call read for the same
    /// root in the same memo window and whose `.olean` has not changed since.
    pub(crate) modules: usize,
    /// The largest level. Under two, every level ran on the calling thread.
    pub(crate) widest: usize,
}

/// Most prefetch workers per call (the external `.olean` digest pool uses the same).
const MAX_IMPORT_PREFETCH_WORKERS: usize = 8;

/// Memory per worker for the memory governor: a worker holds one artifact file at a time.
const IMPORT_PREFETCH_WORKER_MB: u64 = 512;

/// A module whose `.olean` a call read: that file, its stat, and the module's imports.
type ReadModule = (PathBuf, OleanFileStatSig, Vec<String>);

/// For a project root in a memo window, the modules whose `.olean` a call read.
type Visited = (u64, PathBuf, HashMap<String, ReadModule>);

/// What every prefetch read; only the current windows are kept.
static PREFETCHED: Mutex<Vec<Visited>> = Mutex::new(Vec::new());

/// Prefetch worker threads leased in this process (see [`lease_prefetch_workers`]).
static PREFETCH_WORKERS_LEASED: AtomicUsize = AtomicUsize::new(0);

#[cfg(test)]
pub(crate) static PREFETCH_PANIC_AT: Mutex<Option<(PathBuf, String)>> = Mutex::new(None);

fn host_cpus() -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get())
}

/// `jobs` (`--jobs`), else `TURBO_LEAN_JOBS` (which `check --jobs` also exports), else what the
/// memory governor recommends; at most [`MAX_IMPORT_PREFETCH_WORKERS`] and the host's CPUs. `1`
/// turns the prefetch off.
pub(crate) fn import_prefetch_workers(jobs: Option<usize>) -> usize {
    let env = std::env::var("TURBO_LEAN_JOBS").ok().and_then(|v| v.trim().parse::<usize>().ok());
    let wanted = jobs.filter(|&n| n > 0).or(env.filter(|&n| n > 0)).unwrap_or_else(|| {
        crate::shm_cache::MemoryBudgetGovernor::detect().recommended_parallel_workers(IMPORT_PREFETCH_WORKER_MB)
    });
    wanted.min(MAX_IMPORT_PREFETCH_WORKERS).min(host_cpus()).max(1)
}

/// Prefetch workers held by one call, returned on drop.
pub(crate) struct PrefetchWorkerLease<'a> {
    leased: &'a AtomicUsize,
    pub(crate) workers: usize,
}

impl Drop for PrefetchWorkerLease<'_> {
    fn drop(&mut self) {
        self.leased.fetch_sub(self.workers, Ordering::SeqCst);
    }
}

/// Up to `want` of the `cap` workers not yet leased in `leased`; none when fewer than two are free.
pub(super) fn lease_from(leased: &AtomicUsize, cap: usize, want: usize) -> PrefetchWorkerLease<'_> {
    // Take `want` first and give back what is over the budget: a concurrent caller then sees at
    // least the workers held, so together they never hold more than `cap`.
    let free = want.min(cap.saturating_sub(leased.fetch_add(want, Ordering::SeqCst)));
    let workers = if free < 2 { 0 } else { free };
    leased.fetch_sub(want - workers, Ordering::SeqCst);
    PrefetchWorkerLease { leased, workers }
}

/// Up to `want` prefetch workers from one budget per process, the host's CPUs. A daemon serves up
/// to 64 requests at once, each with its own memo window; drawing from one budget keeps their
/// prefetches together at the host's CPUs, and a request that finds fewer than two free runs its
/// walk without one, as before #791.
pub(crate) fn lease_prefetch_workers(want: usize) -> PrefetchWorkerLease<'static> {
    lease_from(&PREFETCH_WORKERS_LEASED, host_cpus(), want)
}

/// The prefetch of an import refresh with `jobs` workers (see [`import_prefetch_workers`]), leased
/// from the process budget. Its time is the `import_prefetch` phase, and
/// `TURBO_LEAN_PROFILE_PHASES=1` prints its report. A thread the OS will not create (a pids or
/// `RLIMIT_NPROC` limit) panics on this thread, outside the per-module catch; the call then stops
/// and reports nothing, and the refresh, which spawned no thread here before #791, goes on. The
/// pinned-dependency memo (`memo`) is put back first and what this call read is recorded after.
pub(crate) fn prefetch_import_closure_for_refresh(
    project_dir: &Path,
    targets: &[PathBuf],
    jobs: Option<usize>,
) -> ImportPrefetchReport {
    prefetch_with_memo(project_dir, targets, jobs, false)
}

/// For `impact` and `ci-verify`: put the memo back, and prefetch from every project source only
/// when the memo is cold (missing, discarded, or holding a changed `.olean`).
pub(crate) fn warm_import_closure_when_cold(project_dir: &Path) -> ImportPrefetchReport {
    let root = project_dir
        .canonicalize()
        .unwrap_or_else(|_| project_dir.to_path_buf());
    let targets = crate::lake_build::collect_lean_files(&root);
    prefetch_with_memo(&root, &targets, None, true)
}

fn prefetch_with_memo(
    project_dir: &Path,
    targets: &[PathBuf],
    jobs: Option<usize>,
    only_cold: bool,
) -> ImportPrefetchReport {
    let started = Instant::now();
    let seeded = std::panic::catch_unwind(|| memo::seed(project_dir)).unwrap_or_default();
    let warm = seeded.seeded > 0 && seeded.stale == 0 && !seeded.invalidated;
    let report = if only_cold && warm {
        ImportPrefetchReport::default()
    } else {
        let lease = lease_prefetch_workers(import_prefetch_workers(jobs));
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            prefetch_import_closure(project_dir, targets, lease.workers)
        }))
        .unwrap_or_default()
    };
    if report.workers > 0 {
        let _ =
            std::panic::catch_unwind(|| memo::save(project_dir, memo::read_for_root(project_dir)));
    }
    if report.workers > 0 || seeded.seeded > 0 {
        crate::phase_timing::record_active_span_since("import_prefetch", started);
        if std::env::var("TURBO_LEAN_PROFILE_PHASES").is_ok_and(|v| matches!(v.trim(), "1" | "true" | "yes")) {
            eprintln!("[turbo-lean][profile] import_prefetch: {report:?} memo={seeded:?} ms={}", started.elapsed().as_millis());
        }
    }
    report
}

/// Warm the memos for the import closure of `targets` in `project_dir` with `workers` threads,
/// level by level from the targets' header imports. Toolchain modules are not visited, nor modules
/// an earlier call read for the same root in the same memo window whose `.olean` is unchanged.
pub(crate) fn prefetch_import_closure(
    project_dir: &Path,
    targets: &[PathBuf],
    workers: usize,
) -> ImportPrefetchReport {
    if workers < 2 {
        return ImportPrefetchReport::default();
    }
    // Under untrusted verification the configuration and the search path follow the untrusted
    // rules (packages outside the checkout or a trusted packages dir rejected, no ambient
    // `LEAN_PATH`), and each worker re-enters the shm bypass.
    let untrusted = crate::shm_cache::is_untrusted_shm_bypass_active();
    let window = current_memo_window();
    let Ok(cfg) = resolve_project_config_with_trust(project_dir, untrusted) else {
        return ImportPrefetchReport::default();
    };
    let dirs = olean_search_dirs(&build_lean_search_path(&cfg, untrusted).0, &cfg.toolchain_lib_lean);
    let scope = crate::shm_cache::ThreadShmScope::capture();
    let now = crate::zygote::wall_clock_ns();
    let firsts = on_workers(workers, scope, targets.len(), |i| target_imports(&targets[i], now));
    let mut frontier: Vec<String> = firsts.into_iter().flatten().flatten().collect();
    let (mut seen, mut modules, mut widest) = (HashSet::new(), 0, 0);
    loop {
        // A module an earlier call read is not read again, but what it imported is reached.
        let mut level = Vec::new();
        while !frontier.is_empty() {
            frontier.retain(|m| seen.insert(m.clone()));
            let through = drop_visited(window, project_dir, &mut frontier);
            level.append(&mut frontier);
            frontier = through;
        }
        if level.is_empty() {
            break;
        }
        widest = widest.max(level.len());
        let fetched = on_workers(workers, scope, level.len(), |i| prefetch_module(&cfg, &dirs, &level[i]));
        let mut read = Vec::new();
        for (module, got) in level.into_iter().zip(fetched) {
            // A panicked module counts as visited, and is not recorded: a later call tries again.
            let Some(got) = got else {
                modules += 1;
                continue;
            };
            modules += usize::from(!got.toolchain);
            if let Some((olean, sig)) = got.olean {
                read.push((module, (olean, sig, got.imports.clone())));
            }
            frontier.extend(got.imports);
        }
        record_visited(window, project_dir, read);
    }
    if modules == 0 {
        return ImportPrefetchReport::default();
    }
    ImportPrefetchReport { workers, modules, widest }
}

/// `f(0..len)` on up to `workers` threads, each inside the caller's shm scope (a spawned thread
/// starts outside it), with a panic in one item caught as `None`.
fn on_workers<T: Send>(
    workers: usize,
    scope: crate::shm_cache::ThreadShmScope,
    len: usize,
    f: impl Fn(usize) -> T + Sync,
) -> Vec<Option<T>> {
    lake_build::par_map_indexed(len, 2, workers, |i| {
        let _scope = scope.enter();
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f(i))).ok()
    })
}

/// A target's header imports. A target edited inside the stat trust window would not be stored,
/// and the walk would analyze it again, so only its header is read then, through a stat-bound
/// `O_NOFOLLOW` read. A link, FIFO, device, directory or missing target is not read at all.
fn target_imports(target: &Path, now: i128) -> Vec<String> {
    match path_regular_stat_sig_nofollow(target) {
        Some(sig) if olean_stat_sig_trusted_at(&sig, now) => {
            load_source_analysis_cached(target).map(|a| a.header.imports.clone()).unwrap_or_default()
        }
        Some(_) => read_regular_file_bound_stat(target)
            .ok()
            .and_then(|(_, bytes, _)| String::from_utf8(bytes).ok())
            .map(|s| parse_header_imports(&s))
            .unwrap_or_default(),
        None => Vec::new(),
    }
}

/// The visited record of `root` in memo window `window` in `done`, created when missing. Records
/// of windows other than `window` and the current one are dropped first.
fn visited_of<'a>(done: &'a mut Vec<Visited>, window: u64, root: &Path) -> &'a mut HashMap<String, ReadModule> {
    let current = current_memo_window();
    done.retain(|(w, _, _)| *w == window || *w == current);
    let at = done.iter().position(|(w, r, _)| *w == window && r == root).unwrap_or_else(|| {
        done.push((window, root.to_path_buf(), HashMap::new()));
        done.len() - 1
    });
    &mut done[at].2
}

/// Drop from `modules` those an earlier call in `window` read for `root` whose `.olean` still has
/// the stat it had then (a rebuilt one is visited again), and return what they imported then, so
/// that a module below them that the earlier call could not read is still reached.
fn drop_visited(window: u64, root: &Path, modules: &mut Vec<String>) -> Vec<String> {
    // Never held while a file is read, so a panic cannot leave it poisoned mid-update.
    let read: Vec<_> = {
        let mut done = PREFETCHED.lock().unwrap_or_else(PoisonError::into_inner);
        let visited = visited_of(&mut done, window, root);
        modules.iter().map(|m| visited.get(m).cloned()).collect()
    };
    let (mut read, mut through) = (read.into_iter(), Vec::new());
    modules.retain(|_| match read.next().flatten() {
        Some((olean, sig, imports)) if path_regular_stat_sig_nofollow(&olean) == Some(sig) => {
            through.extend(imports);
            false
        }
        _ => true,
    });
    through
}

/// Record `read` (each module with the `.olean` read for it, that file's stat and the module's
/// imports) for `root` in `window`.
fn record_visited(window: u64, root: &Path, read: Vec<(String, ReadModule)>) {
    if !read.is_empty() {
        let mut done = PREFETCHED.lock().unwrap_or_else(PoisonError::into_inner);
        visited_of(&mut done, window, root).extend(read);
    }
}

/// What prefetching one module found.
struct Fetched {
    /// Its imports, for the next level.
    imports: Vec<String>,
    /// The `.olean` read for it (every companion read too, or found with an entry) and that file's
    /// stat. `None` when no `.olean` was found or one could not be read, so a later call tries again.
    olean: Option<(PathBuf, OleanFileStatSig)>,
    /// It resolves as a toolchain module, which the walks skip too.
    toolchain: bool,
}

/// Warm what the walks read for `module`: its source analysis, its `.olean` with parsed imports,
/// and the companions beside it.
fn prefetch_module(cfg: &ProjectConfig, dirs: &[PathBuf], module: &str) -> Fetched {
    let mut fetched = Fetched { imports: Vec::new(), olean: None, toolchain: false };
    let spec = match resolve_module_in_package(&cfg.root_pkg, true, module) {
        Some(spec) => Some(spec),
        // A name in `Init`/`Std`/`Lean`/`Lake` is not reserved: the walks skip a module only once
        // it resolves as a toolchain module, and so does this.
        None => match resolve_import_site(cfg, module) {
            ImportSite::Toolchain => {
                fetched.toolchain = true;
                return fetched;
            }
            ImportSite::Module(spec) => Some(*spec),
            _ => None,
        },
    };
    if let Some(analysis) = spec.and_then(|s| load_source_analysis_cached(&s.src_path).ok()) {
        fetched.imports.extend(analysis.header.imports.iter().cloned());
    }
    let Some(olean) = resolve_olean_along_search_dirs(dirs, module) else {
        return fetched;
    };
    if is_verified_toolchain_olean_file(&cfg.toolchain_lib_lean, Some(&cfg.lean_githash), &olean) {
        fetched.toolchain = true;
        return fetched;
    }
    let allow_shm = artifact_hash_shm_allowed();
    let Ok(entry) = hash_single_artifact_file_cached(&olean, true, allow_shm) else {
        return fetched;
    };
    let Some((imports, _)) = entry.olean_imports else {
        return fetched;
    };
    fetched.imports.extend(imports.into_iter().map(|i| i.module));
    // The companions only through the walks' miss path, under the package's shared flock taken
    // here and not the process-wide mutex (see the module doc).
    let Some(pkg_root) = infer_pkg_root_from_artifact_path(&olean) else {
        return fetched;
    };
    let specs: Vec<_> = olean_artifact_paths(&olean).into_iter().map(|(tag, p)| (tag, p, tag == "olean")).collect();
    if companions_cached(&specs, allow_shm) {
        fetched.olean = Some((olean, entry.stat));
        return fetched;
    }
    let Ok(flock) = acquire_publish_flock_mode(&pkg_root, false, true) else {
        return fetched;
    };
    #[cfg(test)]
    {
        let at = PREFETCH_PANIC_AT.lock().unwrap_or_else(PoisonError::into_inner).clone();
        if at.is_some_and(|(root, m)| root == cfg.root_pkg.pkg_root && m == module) {
            panic!("injected prefetch panic at `{module}` under its package's flock");
        }
    }
    if resolve_artifact_bundle_hashes(&olean, &specs, false, false, true, Some(&flock), false, allow_shm).is_ok() {
        fetched.olean = Some((olean, entry.stat));
    }
    fetched
}

/// Whether every file of `specs` has a per-file hash entry for its current stat, looked up as the
/// walks' fast path looks it up, lock-free (an absent optional companion needs none). Any other
/// answer, a stat error or a file that is not regular included, is `false`, and the caller takes
/// the flock as before.
fn companions_cached(specs: &[(&'static str, PathBuf, bool)], allow_shm: bool) -> bool {
    specs.iter().all(|(_, path, required)| match fs::symlink_metadata(path) {
        Ok(meta) if meta.file_type().is_file() => {
            lookup_cached_artifact_file_hash(path, OleanFileStatSig::from_meta(&meta), false, allow_shm).is_some()
        }
        Ok(_) => false,
        Err(e) => !*required && e.kind() == std::io::ErrorKind::NotFound,
    })
}
