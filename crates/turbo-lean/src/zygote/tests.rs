use crate::db::TurboStore;
use crate::pack::next_tmp_id;
use anyhow::{Context, Result};
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::net::TcpListener;
use std::path::{Path, PathBuf};
use std::process::Command;

use super::*;

    /// Restores an env var on drop, so a failing assert cannot leak a test's override into
    /// later tests (the env lock's poison is ignored via `into_inner`).
    struct EnvVarGuard {
        key: String,
        prev: Option<std::ffi::OsString>,
    }
    impl EnvVarGuard {
        /// Record the variable's current value without changing it, so a test that mutates
        /// it itself (more than once, or under a name only known at run time) still restores
        /// it on every exit path, a failed assert included.
        fn capture(key: &str) -> Self {
            Self {
                key: key.to_string(),
                prev: std::env::var_os(key),
            }
        }

        fn set(key: &str, value: &str) -> Self {
            let prev = std::env::var_os(key);
            std::env::set_var(key, value);
            Self {
                key: key.to_string(),
                prev,
            }
        }

        /// Remove the variable for the guard's lifetime, restoring any prior value on
        /// drop (panic-safe like `set`).
        fn unset(key: &str) -> Self {
            let prev = std::env::var_os(key);
            std::env::remove_var(key);
            Self {
                key: key.to_string(),
                prev,
            }
        }
    }
    impl Drop for EnvVarGuard {
        fn drop(&mut self) {
            match self.prev.take() {
                Some(v) => std::env::set_var(&self.key, v),
                None => std::env::remove_var(&self.key),
            }
        }
    }

    /// Run `attempt` (a spawn of an executable the test, or a helper it called, has just
    /// written), retrying while the kernel answers `ETXTBSY` ("Text file busy", errno 26).
    ///
    /// Under parallel test threads, another thread's `fork` can copy this thread's still-open
    /// write descriptor into a child that has not reached its own `exec` yet. Until that child
    /// execs or exits, the file counts as open for writing, and `exec`ing it fails with
    /// `ETXTBSY` although the fixture is fine. The window is microseconds wide, so the retry
    /// is short and bounded: at most `MAX_RETRIES` extra attempts, `BACKOFF_MS` apart (one
    /// second in all); the error after that, and every other error, is returned to the caller
    /// unchanged. This mirrors the product's own bounded `ETXTBSY` retry in
    /// `pack::fastcheck_bin`.
    #[cfg(unix)]
    fn retry_on_etxtbsy<T>(mut attempt: impl FnMut() -> std::io::Result<T>) -> std::io::Result<T> {
        const MAX_RETRIES: u32 = 50;
        const BACKOFF_MS: u64 = 20;
        let mut retries = 0;
        loop {
            match attempt() {
                Err(e) if e.raw_os_error() == Some(libc::ETXTBSY) && retries < MAX_RETRIES => {
                    retries += 1;
                    std::thread::sleep(std::time::Duration::from_millis(BACKOFF_MS));
                }
                other => return other,
            }
        }
    }

    /// `Command::spawn` under `retry_on_etxtbsy`; `build` makes a fresh `Command` per attempt.
    #[cfg(unix)]
    fn spawn_fixture_exe(
        mut build: impl FnMut() -> Command,
    ) -> std::io::Result<std::process::Child> {
        retry_on_etxtbsy(|| build().spawn())
    }

    /// `Command::output` under `retry_on_etxtbsy`; `build` makes a fresh `Command` per attempt.
    #[cfg(unix)]
    fn output_fixture_exe(
        mut build: impl FnMut() -> Command,
    ) -> std::io::Result<std::process::Output> {
        retry_on_etxtbsy(|| build().output())
    }

    /// A private staging directory for one isolated child, short enough for its clone sockets.
    ///
    /// A zygote master hands out clones over unix sockets bound under
    /// `<staging>/fork-sockets/` (`clone-<pid>-<n>` and a `.err` socket beside it), and
    /// `fork_clone` refuses an `.err` path of 104 bytes or more (`sun_path` holds 108 with its
    /// NUL). The eval treats that refusal as a miss, not an error: it drops the master from
    /// `ZYGOTE_MASTERS` and runs on a plain worker. A directory named for the test and
    /// `next_tmp_id()` was about 140 bytes under a 45-byte `TMPDIR`, so no isolated child could
    /// clone: a test that looks its master up after the first eval found none, and a test that
    /// waits for the cloned-worker hook never saw it fire. This path is about 30 bytes: the
    /// base the product's default staging uses (`/dev/shm` when it exists), then the parent's
    /// pid and a per-process counter, which are unique among live test processes.
    #[cfg(unix)]
    fn isolated_staging_dir() -> PathBuf {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let base = if Path::new("/dev/shm").is_dir() {
            PathBuf::from("/dev/shm")
        } else {
            std::env::temp_dir()
        };
        base.join(format!(
            "turbo-iso-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
        ))
    }

    /// Run the calling test alone, in a fresh copy of this test binary, for tests that need
    /// exclusive ownership of process-wide state no lock can cover: the `ZYGOTE_MASTERS`
    /// registry (capacity-bounded, so a concurrent eval can evict a master a test is about to
    /// look up) and the `ZYGOTE_POOL` (a wholesale `clear()` drops every other test's pooled
    /// workers). Returns `true` in the parent, after the child ran the test and passed: the
    /// caller returns. Returns `false` in the child (`marker` set): the caller runs the real
    /// body. Same shape as `test_zygote_master_rss_cap` and
    /// `test_zygote_cow_fork_concurrent_pool_miss`, plus three guards: the child gets its own
    /// staging directory (the machine-wide LRU registry lives there; `isolated_staging_dir`
    /// keeps its path short for the clone sockets); its environment is read
    /// at spawn, so both env locks are held for the spawn alone and no other test's override
    /// can reach it; and the parent checks the child really ran one test (a mistyped
    /// `--exact` name would otherwise run nothing and exit 0).
    #[cfg(unix)]
    fn run_in_isolated_child(test_name: &str, marker: &str) -> bool {
        if std::env::var_os(marker).is_some() {
            crate::shm_cache::ensure_verified_private_staging_dir(None).expect("private staging");
            return false;
        }
        let staging = isolated_staging_dir();
        let filter = format!("zygote::tests::{test_name}");
        let child = {
            let _env_guard = crate::pack::tests::env_test_lock()
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            Command::new(std::env::current_exe().unwrap())
                .args(["--exact", filter.as_str(), "--nocapture"])
                .env(marker, "1")
                .env("TURBO_LEAN_STAGING_DIR", &staging)
                .stdout(std::process::Stdio::piped())
                .stderr(std::process::Stdio::piped())
                .spawn()
                .unwrap()
        };
        let output = child.wait_with_output().unwrap();
        let _ = fs::remove_dir_all(&staging);
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{stdout}\n{stderr}");
        assert!(
            stdout.contains("1 passed"),
            "the isolated child did not run {test_name}: {stdout}\n{stderr}"
        );
        true
    }

    /// A scratch directory private to this test run. `private_temp_subdir(prefix)` is a fixed
    /// path (`<tmp>/<prefix>_<uid>`) shared by every process of this user, so two concurrent test
    /// runs (or a crashed earlier one) would create into it and delete it under each other; the
    /// subdirectory named for this process is not shared, and it is created `0700` like its
    /// parent. It stays short because unix sockets are bound inside it (`sun_path` is about 108
    /// bytes).
    fn private_run_dir(prefix: &str) -> Result<PathBuf> {
        use std::os::unix::fs::DirBuilderExt;
        let dir = private_temp_subdir(prefix)
            .context("private directory")?
            .join(format!("p{}", std::process::id()));
        fs::DirBuilder::new().recursive(true).mode(0o700).create(&dir)?;
        Ok(dir)
    }

    #[test]
    #[cfg(unix)]
    fn parallel_cross_file_stale_workers_are_retried() {
        // This test counts and corrupts the pooled workers of the process-wide `ZYGOTE_POOL`
        // (filtered by its own policy tag). Another test's idle-worker eviction or wholesale
        // `clear()` can empty its view before it looks, and a poisoned pool lock panics its
        // `unwrap`s. The body runs alone, in its own process (the env lock below is then
        // uncontended).
        if run_in_isolated_child(
            "parallel_cross_file_stale_workers_are_retried",
            "TURBO_LEAN_TEST_STALE_RETRY_CHILD",
        ) {
            return;
        }
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        // Both requests must exercise two workers. A live memory estimate can
        // shrink between calls and legitimately leave one stale worker unused.
        let _jobs = EnvVarGuard::set("TURBO_LEAN_JOBS", "2");
        let _memory = EnvVarGuard::set("TURBO_LEAN_MAX_MEMORY_MB", "16384");
        let _replay_jobs = EnvVarGuard::unset("TURBO_LEAN_REPLAY_JOBS");
        let _worker_rss = EnvVarGuard::unset("TURBO_LEAN_REPLAY_WORKER_RSS_MB");
        let _total_rss = EnvVarGuard::unset("TURBO_LEAN_MAX_TOTAL_ZYGOTE_RSS_MB");
        let (dir, store, mut env, lean_bin) = open_test_zygote_env("parallel_cross_file").unwrap();
        let policy_tag = format!("R7Parallel{}", next_tmp_id());
        env.insert(
            crate::splitter::ALLOWED_AXIOMS_ENV.into(),
            policy_tag.clone(),
        );
        let source = "import Init\n-- namespace _TurboCrossFileShard_0\ntheorem r7_first : True := True.intro\n-- namespace _TurboCrossFileShard_1\ntheorem r7_second : True := True.intro\n";
        let eval = |source: &str| {
            assert_eq!(parallel_replay_plan(2, 0).unwrap().0, 2);
            eval_with_zygote_pool(
                &store,
                "leanprover/lean4:v4.36.0",
                "",
                &env,
                &lean_bin,
                source,
                false,
            )
            .unwrap()
        };
        let first = eval(source);
        assert!(first.ok && first.kernel_gate_active, "{first:?}");
        let mut held_pipes = Vec::new();
        let mut stale_pids = Vec::new();
        {
            let mut pool = ZYGOTE_POOL.get().unwrap().lock().unwrap();
            for worker in pool
                .iter_mut()
                .filter(|(key, _)| key.0.contains(&policy_tag))
                .flat_map(|(_, workers)| workers)
            {
                stale_pids.push(worker.pid());
                held_pipes.push(std::mem::replace(
                    &mut worker.stdin,
                    fs::File::open("/dev/null").unwrap(),
                ));
            }
        }
        assert_eq!(stale_pids.len(), 2);
        let retried = eval(&source.replace("True.intro", "by trivial"));
        assert!(retried.ok && retried.kernel_gate_active, "{retried:?}");
        assert!(retried.decl_types.contains_key("r7_first"));
        assert!(retried.decl_types.contains_key("r7_second"));
        let pool = ZYGOTE_POOL.get().unwrap().lock().unwrap();
        assert!(pool
            .iter()
            .filter(|(key, _)| key.0.contains(&policy_tag))
            .flat_map(|(_, workers)| workers)
            .all(|worker| !stale_pids.contains(&worker.pid())));
        drop(pool);
        drop(held_pipes);
        fs::remove_dir_all(dir).unwrap();
    }

    /// H2.3: a cross-file coalesced replay wider than the old 4-block cap fans out over
    /// the pool under the `--jobs` budget: every block is replayed and lands in the
    /// combined reply (deterministic combine), and the pool never holds more workers for
    /// this request's key than the budget's effective parallelism.
    #[test]
    #[cfg(unix)]
    fn wide_cross_file_replay_fans_out_under_the_jobs_budget() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _jobs_guard = EnvVarGuard::set("TURBO_LEAN_JOBS", "2");
        // Review F8: pin the governor budget so the fan-out plan never depends on live
        // host memory (16384 over a 4096 MiB estimate keeps two 8192 MiB shares, no
        // single-block batch cap, and a width of two).
        let _mem_guard = EnvVarGuard::set("TURBO_LEAN_MAX_MEMORY_MB", "16384");
        let (dir, store, mut env, lean_bin) = open_test_zygote_env("wide_cross_budget").unwrap();
        let policy_tag = format!("H23Wide{}", next_tmp_id());
        env.insert(
            crate::splitter::ALLOWED_AXIOMS_ENV.into(),
            policy_tag.clone(),
        );
        let names = ["w6_a", "w6_b", "w6_c", "w6_d", "w6_e", "w6_f"];
        let mut source = String::from("import Init\n");
        for (i, n) in names.iter().enumerate() {
            source.push_str(&format!(
                "-- namespace _TurboCrossFileShard_{}\ntheorem {} : True := True.intro\n",
                i, n
            ));
        }
        let rep = eval_with_zygote_pool(
            &store,
            "leanprover/lean4:v4.36.0",
            "",
            &env,
            &lean_bin,
            &source,
            false,
        )
        .unwrap();
        let pooled = ZYGOTE_POOL
            .get()
            .map(|pool| {
                pool.lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .iter()
                    .filter(|(key, _)| key.0.contains(&policy_tag))
                    .map(|(_, workers)| workers.len())
                    .sum::<usize>()
            })
            .unwrap_or(0);
        assert!(rep.ok && rep.kernel_gate_active, "{rep:?}");
        for n in names {
            assert!(
                rep.decl_types.contains_key(n),
                "block decl {n} missing from the combined reply: {rep:?}"
            );
        }
        assert_eq!(
            pooled, 2,
            "a --jobs 2 budget must fan a 6-block replay out over exactly 2 pool workers \
             (the pre-H2.3 path ran one serial whole-body worker past 4 blocks)"
        );
        fs::remove_dir_all(dir).unwrap();
    }

    /// H2.3 (review F2): a RAM plan that cannot fit one worker no longer fails a
    /// multi-block body closed — the arm falls through to the serial path, which runs
    /// the whole body on one worker and succeeds.
    #[test]
    #[cfg(unix)]
    fn exhausted_plan_falls_through_to_the_serial_arm() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        // 256 MiB total against 1024 MiB estimated workers: the plan fits zero workers.
        let _total_guard = EnvVarGuard::set("TURBO_LEAN_MAX_TOTAL_ZYGOTE_RSS_MB", "256");
        let (dir, store, mut env, lean_bin) = open_test_zygote_env("plan_fallthrough").unwrap();
        let policy_tag = format!("H23Serial{}", next_tmp_id());
        env.insert(crate::splitter::ALLOWED_AXIOMS_ENV.into(), policy_tag);
        let source = "import Init\n-- namespace _TurboCrossFileShard_0\ntheorem pf_a : True := True.intro\n-- namespace _TurboCrossFileShard_1\ntheorem pf_b : True := True.intro\n";
        let rep = eval_with_zygote_pool(
            &store,
            "leanprover/lean4:v4.36.0",
            "",
            &env,
            &lean_bin,
            source,
            false,
        )
        .unwrap();
        assert!(rep.ok && rep.kernel_gate_active, "{rep:?}");
        assert!(
            rep.decl_types.contains_key("pf_a") && rep.decl_types.contains_key("pf_b"),
            "{rep:?}"
        );
        fs::remove_dir_all(dir).unwrap();
    }

    /// H2.3 (review F3): width and per-worker share come from ONE budget — with only a
    /// memory budget set, a 6-block body fans out at the budget's parallelism (two
    /// workers on a 4096 MiB share under 8192 MiB), never at block count.
    #[test]
    #[cfg(unix)]
    fn fan_out_width_is_clamped_by_the_memory_budgets_parallelism() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        // Review r2 F6: pin the job request ABOVE the memory clamp, so the clamp is the
        // deciding limit on any host (with jobs unset the request falls back to the CPU
        // count, and a 1-CPU container would decide the width instead of the budget).
        let _jobs_guard = EnvVarGuard::set("TURBO_LEAN_JOBS", "6");
        let _rjobs_guard = EnvVarGuard::unset("TURBO_LEAN_REPLAY_JOBS");
        let _mem_guard = EnvVarGuard::set("TURBO_LEAN_MAX_MEMORY_MB", "8192");
        let (dir, store, mut env, lean_bin) = open_test_zygote_env("mem_width_clamp").unwrap();
        let policy_tag = format!("H23Clamp{}", next_tmp_id());
        env.insert(
            crate::splitter::ALLOWED_AXIOMS_ENV.into(),
            policy_tag.clone(),
        );
        let mut source = String::from("import Init\n");
        for i in 0..6 {
            source.push_str(&format!(
                "-- namespace _TurboCrossFileShard_{i}\ntheorem mw6_{i} : True := True.intro\n"
            ));
        }
        let rep = eval_with_zygote_pool(
            &store,
            "leanprover/lean4:v4.36.0",
            "",
            &env,
            &lean_bin,
            &source,
            false,
        )
        .unwrap();
        assert!(rep.ok && rep.kernel_gate_active, "{rep:?}");
        for i in 0..6 {
            assert!(rep.decl_types.contains_key(&format!("mw6_{i}")), "{rep:?}");
        }
        let pooled = ZYGOTE_POOL
            .get()
            .map(|pool| {
                pool.lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .iter()
                    .filter(|(key, _)| key.0.contains(&policy_tag))
                    .map(|(_, workers)| workers.len())
                    .sum::<usize>()
            })
            .unwrap_or(0);
        assert_eq!(
            pooled, 2,
            "an 8192 MiB budget resolves two 4096 MiB workers; the fan-out must not \
             size its crew from the block count"
        );
        fs::remove_dir_all(dir).unwrap();
    }

    /// H2.3 (review r2 F2): slice rounding can leave fewer slices than the width (5
    /// blocks at width 4 = 3 two-block slices); the crew and the permits shrink to the
    /// slice count, so no idle worker is spawned only to hold a permit and pad the pool.
    #[test]
    #[cfg(unix)]
    fn fan_out_spawns_no_worker_beyond_the_slice_count() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _jobs_guard = EnvVarGuard::set("TURBO_LEAN_JOBS", "4");
        let _rjobs_guard = EnvVarGuard::unset("TURBO_LEAN_REPLAY_JOBS");
        let _mem_guard = EnvVarGuard::set("TURBO_LEAN_MAX_MEMORY_MB", "32768");
        let (dir, store, mut env, lean_bin) = open_test_zygote_env("slice_count_crew").unwrap();
        let policy_tag = format!("H23Crew{}", next_tmp_id());
        env.insert(
            crate::splitter::ALLOWED_AXIOMS_ENV.into(),
            policy_tag.clone(),
        );
        let mut source = String::from("import Init\n");
        for i in 0..5 {
            source.push_str(&format!(
                "-- namespace _TurboCrossFileShard_{i}\ntheorem crew5_{i} : True := True.intro\n"
            ));
        }
        let rep = eval_with_zygote_pool(
            &store,
            "leanprover/lean4:v4.36.0",
            "",
            &env,
            &lean_bin,
            &source,
            false,
        )
        .unwrap();
        assert!(rep.ok && rep.kernel_gate_active, "{rep:?}");
        for i in 0..5 {
            assert!(rep.decl_types.contains_key(&format!("crew5_{i}")), "{rep:?}");
        }
        let pooled = ZYGOTE_POOL
            .get()
            .map(|pool| {
                pool.lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .iter()
                    .filter(|(key, _)| key.0.contains(&policy_tag))
                    .map(|(_, workers)| workers.len())
                    .sum::<usize>()
            })
            .unwrap_or(0);
        assert_eq!(
            pooled, 3,
            "three two-block slices need three workers; a fourth would be an idle \
             permit-holder spawned past the slice count"
        );
        fs::remove_dir_all(dir).unwrap();
    }

    /// H2.3 (review r2 F3): a permit shortage waits only half the remaining request
    /// time, falls through to the serial arm with the time to actually run the body,
    /// and the reply names the shortage — never a bare proof timeout.
    #[test]
    #[cfg(unix)]
    fn permit_shortage_falls_back_to_the_serial_arm_with_the_reason() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _jobs_guard = EnvVarGuard::set("TURBO_LEAN_JOBS", "2");
        let _total_guard = EnvVarGuard::set("TURBO_LEAN_MAX_TOTAL_ZYGOTE_RSS_MB", "2048");
        let _timeout_guard = EnvVarGuard::set("TURBO_LEAN_TIMEOUT_MS", "20000");
        let (dir, store, mut env, lean_bin) = open_test_zygote_env("permit_shortage").unwrap();
        let policy_tag = format!("H23Permit{}", next_tmp_id());
        env.insert(crate::splitter::ALLOWED_AXIOMS_ENV.into(), policy_tag);
        // Both of the plan's two slots (2048 MiB total / 1024 MiB workers) are held by
        // "another fan-out" for the whole eval.
        let far = std::time::Instant::now() + std::time::Duration::from_secs(120);
        let _held = REPLAY_PERMITS.acquire(2, 2, far).unwrap();
        let source = "import Init\n-- namespace _TurboCrossFileShard_0\ntheorem ps_a : True := True.intro\n-- namespace _TurboCrossFileShard_1\ntheorem ps_b : True := True.intro\n";
        let rep = eval_with_zygote_pool(
            &store,
            "leanprover/lean4:v4.36.0",
            "",
            &env,
            &lean_bin,
            source,
            false,
        )
        .unwrap();
        assert!(!rep.timed_out, "a permit shortage must not read as the proof's own timeout: {rep:?}");
        assert!(rep.ok && rep.kernel_gate_active, "{rep:?}");
        assert!(
            rep.decl_types.contains_key("ps_a") && rep.decl_types.contains_key("ps_b"),
            "{rep:?}"
        );
        assert!(
            rep.messages
                .iter()
                .any(|m| m.contains("fell back to the serial arm")),
            "the shortage reason must survive into the reply: {rep:?}"
        );
        fs::remove_dir_all(dir).unwrap();
    }

    /// H2.3: a budgeted fan-out's workers carry a permanent RLIMIT_DATA
    /// share, so they pool under a cap-suffixed key, invisible to uncapped requests.
    #[test]
    #[cfg(unix)]
    fn budgeted_fan_out_workers_pool_under_a_cap_keyed_entry() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _jobs_guard = EnvVarGuard::set("TURBO_LEAN_JOBS", "2");
        let _mem_guard = EnvVarGuard::set("TURBO_LEAN_MAX_MEMORY_MB", "8192");
        let (dir, store, mut env, lean_bin) = open_test_zygote_env("capped_fanout").unwrap();
        let policy_tag = format!("H23Cap{}", next_tmp_id());
        env.insert(
            crate::splitter::ALLOWED_AXIOMS_ENV.into(),
            policy_tag.clone(),
        );
        let mut source = String::from("import Init\n");
        for i in 0..6 {
            source.push_str(&format!(
                "-- namespace _TurboCrossFileShard_{i}\ntheorem cap6_{i} : True := True.intro\n"
            ));
        }
        let rep = eval_with_zygote_pool(
            &store,
            "leanprover/lean4:v4.36.0",
            "",
            &env,
            &lean_bin,
            &source,
            false,
        )
        .unwrap();
        assert!(rep.ok && rep.kernel_gate_active, "{rep:?}");
        let pool = ZYGOTE_POOL
            .get()
            .unwrap()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let mut capped_checked = 0usize;
        let mut uncapped_n = 0usize;
        for (key, workers) in pool.iter().filter(|(key, _)| key.0.contains(&policy_tag)) {
            // Review F5/F8: the key must describe its contents — every pooled worker of
            // a budgeted fan-out carries a cap, the key names it, and the worker's real
            // RLIMIT_DATA (master clones inherit the master's across fork) is exactly
            // the named cap, read back from the live process, not just the key suffix.
            match key
                .2
                .split("#rlimit_mb=")
                .nth(1)
                .and_then(|s| s.parse::<u64>().ok())
            {
                None => uncapped_n += workers.len(),
                Some(cap_mb) => {
                    for w in workers {
                        #[cfg(target_os = "linux")]
                        {
                            let limits =
                                fs::read_to_string(format!("/proc/{}/limits", w.pid())).unwrap();
                            let data_line = limits
                                .lines()
                                .find(|l| l.starts_with("Max data size"))
                                .unwrap()
                                .to_string();
                            let soft_bytes: u64 = data_line
                                .split_whitespace()
                                .nth(3)
                                .unwrap()
                                .parse()
                                .expect("a cap-keyed worker's soft Max data size is finite");
                            assert_eq!(
                                soft_bytes,
                                cap_mb * 1024 * 1024,
                                "pool key names {cap_mb} MiB but the worker's RLIMIT_DATA differs: {data_line}"
                            );
                        }
                        capped_checked += 1;
                    }
                }
            }
        }
        drop(pool);
        assert_eq!(
            uncapped_n, 0,
            "RLIMIT_DATA-capped fan-out workers leaked into an uncapped pool key"
        );
        assert!(
            capped_checked >= 1,
            "a budgeted fan-out pools its capped workers under the cap-keyed entry"
        );
        fs::remove_dir_all(dir).unwrap();
    }

    /// H2.3: the fan-out's dispatching-thread crash retry at width > 4.
    /// Poison the pooled workers a wide replay left warm, then replay a fresh wide body
    /// through them: the queue records crashes, the retry respawns per slice, and the
    /// combined reply is complete and ok.
    #[test]
    #[cfg(unix)]
    fn wide_cross_file_replay_crash_retry_recovers() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _jobs_guard = EnvVarGuard::set("TURBO_LEAN_JOBS", "2");
        // Review F8: pin the governor budget so the plan (and so the warm pool count the
        // poisoning step asserts) never depends on live host memory.
        let _mem_guard = EnvVarGuard::set("TURBO_LEAN_MAX_MEMORY_MB", "16384");
        let (dir, store, mut env, lean_bin) = open_test_zygote_env("wide_crash_retry").unwrap();
        let policy_tag = format!("H23Crash{}", next_tmp_id());
        env.insert(
            crate::splitter::ALLOWED_AXIOMS_ENV.into(),
            policy_tag.clone(),
        );
        let wide_source = |prefix: &str| {
            let mut s = String::from("import Init\n");
            for i in 0..6 {
                s.push_str(&format!(
                    "-- namespace _TurboCrossFileShard_{i}\ntheorem {prefix}_{i} : True := True.intro\n"
                ));
            }
            s
        };
        let eval = |source: &str| {
            eval_with_zygote_pool(
                &store,
                "leanprover/lean4:v4.36.0",
                "",
                &env,
                &lean_bin,
                source,
                false,
            )
            .unwrap()
        };
        let first = eval(&wide_source("cr6_warm"));
        assert!(first.ok && first.kernel_gate_active, "{first:?}");
        let mut held_pipes = Vec::new();
        let mut stale_pids = Vec::new();
        {
            let mut pool = ZYGOTE_POOL
                .get()
                .unwrap()
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            for worker in pool
                .iter_mut()
                .filter(|(key, _)| key.0.contains(&policy_tag))
                .flat_map(|(_, workers)| workers)
            {
                stale_pids.push(worker.pid());
                held_pipes.push(std::mem::replace(
                    &mut worker.stdin,
                    fs::File::open("/dev/null").unwrap(),
                ));
            }
        }
        assert_eq!(stale_pids.len(), 2, "warm wide run must pool exactly 2 workers");
        let retried = eval(&wide_source("cr6_fresh"));
        assert!(retried.ok && retried.kernel_gate_active, "{retried:?}");
        for i in 0..6 {
            let name = format!("cr6_fresh_{i}");
            assert!(
                retried.decl_types.contains_key(&name),
                "crash-retried block decl {name} missing: {retried:?}"
            );
        }
        drop(held_pipes);
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn test_mcp_transport_detects_early_child_exit() {
        let mut child = Command::new("sh").args(["-c", "exit 7"]).spawn().unwrap();
        let started = std::time::Instant::now();
        let error = wait_for_mcp_transport_child(
            "http://127.0.0.1:1",
            "unused",
            &std::env::temp_dir().join(format!("absent-daemon-{}.sock", next_tmp_id())),
            None,
            Some(&mut child),
        )
        .unwrap_err();
        assert_eq!(error.to_string(), "Shared daemon exited before ready");
        assert!(started.elapsed() < std::time::Duration::from_secs(1));
    }

    #[test]
    fn mcp_explicit_kernel_and_relative_audit_policy() {
        // Both process-wide env locks, `env_test_lock` first like every other holder: this test
        // rewrites policy keys other tests read, and it held only the second one before.
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let keys = [
            "TURBO_LEAN_KERNEL_ENGINE",
            "TURBO_LEAN_KERNEL_ENGINE_FROM_CONFIG",
            "TURBO_LEAN_AUDIT_SPEC_CONFIG",
            "TURBO_LEAN_AUDIT_SPEC_CONFIG_FROM_CONFIG",
        ];
        // Snapshot first; the guards restore every key on any exit, a failed assert included.
        let env_restore: Vec<EnvVarGuard> =
            keys.into_iter().map(EnvVarGuard::capture).collect();
        clear_inbound_policy();
        std::env::set_var(keys[0], "explicit-engine");
        std::env::remove_var(keys[1]);
        std::env::set_var(keys[2], "policy/audit.toml");
        std::env::remove_var(keys[3]);
        let policy = mcp_caller_policy();
        assert_eq!(policy.get(keys[0]).unwrap(), "explicit-engine");
        assert_eq!(
            Path::new(policy.get(keys[2]).unwrap()),
            std::env::current_dir().unwrap().join("policy/audit.toml")
        );
        std::env::set_var(keys[1], "1");
        assert!(!mcp_caller_policy().contains_key(keys[0]));
        set_inbound_policy(policy);
        let mut child = Command::new("unused");
        configure_mcp_child_policy(&mut child);
        assert!(child
            .get_envs()
            .any(|(k, v)| k == keys[0] && v == Some(std::ffi::OsStr::new("explicit-engine"))));
        set_inbound_policy(Default::default());
        configure_mcp_child_policy(&mut child);
        for key in &keys[..2] {
            assert!(child.get_envs().any(|(k, v)| k == *key && v.is_none()));
        }
        clear_inbound_policy();
        drop(env_restore);
        for inline in [
            "{\"enabled\":true}",
            "enabled=true",
            "[audit]\nenabled=true",
        ] {
            assert_eq!(
                normalize_mcp_runtime_setting(keys[2], inline.into()),
                inline
            );
        }
    }

    #[test]
    fn mcp_runtime_policy_preserves_raw_values_separately_from_allowlists() {
        let raw = " b,a,b ";
        let env: std::collections::HashMap<_, _> = REQUEST_POLICY_KEYS
            .into_iter()
            .chain(MCP_RUNTIME_POLICY_KEYS)
            .map(|key| (key.to_string(), raw.to_string()))
            .collect();
        let canonical = request_policy(&env);
        assert_eq!(canonical.len(), REQUEST_POLICY_KEYS.len());
        assert!(canonical.values().all(|value| value == "a,b"));
        set_inbound_policy(env.into_iter().collect());
        let mut child = Command::new("unused");
        configure_mcp_child_policy(&mut child);
        for key in MCP_RUNTIME_POLICY_KEYS {
            assert_eq!(inbound_setting(key).as_deref(), Some(raw));
            assert_eq!(mcp_caller_policy().get(key).map(String::as_str), Some(raw));
            assert!(child
                .get_envs()
                .any(|(name, value)| name == key && value == Some(std::ffi::OsStr::new(raw))));
        }
        clear_inbound_policy();
    }

    #[test]
    fn worker_api_keys_are_scrubbed_from_command_overrides() {
        let mut child = Command::new("unused");
        child.env("TURBO_TEST_API_KEY", "private");
        scrub_worker_api_keys(&mut child);
        assert!(child
            .get_envs()
            .any(|(key, value)| key == "TURBO_TEST_API_KEY" && value.is_none()));
    }

    #[test]
    fn mcp_unset_telemetry_is_forwarded_as_tombstones() {
        set_inbound_policy(Default::default());
        let policy = mcp_caller_policy();
        for key in ["SANDBOXED_TELEMETRY_MODE", "SANDBOXED_TELEMETRY"] {
            assert_eq!(policy.get(key).map(String::as_str), Some(""));
            let mut child = Command::new("unused");
            configure_mcp_child_policy(&mut child);
            assert!(child
                .get_envs()
                .any(|(k, v)| k == key && v == Some(std::ffi::OsStr::new(""))));
        }
        clear_inbound_policy();
    }

    #[test]
    fn mcp_policy_preserves_only_explicit_cross_project_overrides() {
        // Both process-wide env locks, `env_test_lock` first like every other holder: this test
        // sets every policy key (the allowed-axioms one included) to `*`, and it held only the
        // second lock before, so a test under the first one could read the `*`.
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        // Snapshot first; the guards restore every key on any exit, a failed assert included.
        let _env_restore: Vec<EnvVarGuard> = REQUEST_POLICY_KEYS
            .into_iter()
            .chain(MCP_RUNTIME_POLICY_KEYS)
            .flat_map(|key| [key.to_string(), format!("{key}_FROM_CONFIG")])
            .map(|key| EnvVarGuard::capture(&key))
            .collect();
        for key in REQUEST_POLICY_KEYS
            .into_iter()
            .chain(MCP_RUNTIME_POLICY_KEYS)
        {
            std::env::set_var(key, "*");
            std::env::set_var(format!("{key}_FROM_CONFIG"), "1");
        }
        let captured = mcp_caller_policy();
        assert_eq!(
            captured,
            std::collections::BTreeMap::from([
                ("SANDBOXED_TELEMETRY_MODE".into(), String::new()),
                ("SANDBOXED_TELEMETRY".into(), String::new()),
            ])
        );
        set_inbound_policy(captured);
        let mut child = Command::new("unused");
        configure_mcp_child_policy(&mut child);
        for key in REQUEST_POLICY_KEYS
            .into_iter()
            .chain(MCP_RUNTIME_POLICY_KEYS)
        {
            let expected = key
                .starts_with("SANDBOXED_TELEMETRY")
                .then_some(std::ffi::OsStr::new(""));
            assert!(child.get_envs().any(|(k, v)| k == key && v == expected));
        }
        INBOUND_POLICY.with(|p| *p.borrow_mut() = None);
        for key in REQUEST_POLICY_KEYS
            .into_iter()
            .chain(MCP_RUNTIME_POLICY_KEYS)
        {
            std::env::remove_var(format!("{key}_FROM_CONFIG"));
        }
        set_inbound_policy(mcp_caller_policy());
        let mut child = Command::new("unused");
        configure_mcp_child_policy(&mut child);
        for key in REQUEST_POLICY_KEYS
            .into_iter()
            .chain(MCP_RUNTIME_POLICY_KEYS)
        {
            assert!(child.get_envs().any(|(k, v)| k == key
                && v == Some(std::ffi::OsStr::new(&normalize_mcp_runtime_setting(
                    key,
                    "*".into()
                )))));
        }
        INBOUND_POLICY.with(|p| *p.borrow_mut() = None);
    }

    #[test]
    #[cfg(unix)]
    fn caller_staging_dir_preserves_0755_and_rejects_symlinks() -> Result<()> {
        use std::os::unix::fs::{symlink, PermissionsExt};
        // This test points `TURBO_LEAN_STAGING_DIR` at a symlink and at a dangling link for a few
        // statements, and every eval validates that variable in `lifecycle_lock(false)`: a test
        // that is running meanwhile in the same process fails on the poisoned value, or loses its
        // staging when this one deletes `root`. The env locks below only exclude other lock
        // holders, never those unlocked readers, so the body runs in its own process.
        if run_in_isolated_child(
            "caller_staging_dir_preserves_0755_and_rejects_symlinks",
            "TURBO_LEAN_TEST_CALLER_STAGING_CHILD",
        ) {
            return Ok(());
        }
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        // Restores the variable on any exit, a failed assert included.
        let _staging_restore = EnvVarGuard::capture("TURBO_LEAN_STAGING_DIR");
        let root = private_temp_subdir("staging-mode-test")
            .context("private directory")?
            .join(format!("run-{}", next_tmp_id()));
        fs::create_dir_all(&root)?;
        let caller_dir = root.join("caller_0755");
        fs::create_dir(&caller_dir)?;
        fs::set_permissions(&caller_dir, fs::Permissions::from_mode(0o755))?;
        std::env::set_var("TURBO_LEAN_STAGING_DIR", &caller_dir);
        let guard = lifecycle_lock(false)?;
        assert_eq!(
            fs::symlink_metadata(&caller_dir)?.permissions().mode() & 0o777,
            0o755
        );
        drop(guard);
        ensure_staging_namespace_dir(true)?;
        for name in ["transport", "fork-sockets", "zygote_daemon_cas_test"] {
            let child = private_staging_child(name)?;
            assert_eq!(fs::metadata(child)?.permissions().mode() & 0o777, 0o700);
        }
        let payload = LocalPayload::create(b"private payload")?;
        assert_eq!(LocalPayload::read(&payload.tag())?, b"private payload");
        assert_eq!(
            fs::symlink_metadata(&caller_dir)?.permissions().mode() & 0o777,
            0o755
        );

        let live_link = root.join("live_link");
        symlink(&caller_dir, &live_link)?;
        std::env::set_var("TURBO_LEAN_STAGING_DIR", &live_link);
        assert!(lifecycle_lock(false).is_err());
        assert!(ensure_staging_namespace_dir(true).is_err());

        let dangling_link = root.join("dangling_link");
        symlink(root.join("missing_target"), &dangling_link)?;
        std::env::set_var("TURBO_LEAN_STAGING_DIR", &dangling_link);
        assert!(lifecycle_lock(false).is_err());
        assert!(ensure_staging_namespace_dir(true).is_err());
        assert!(!root.join("missing_target").exists());

        fs::remove_dir_all(&root)?;
        Ok(())
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn dead_zygote_master_is_replaced_with_fresh_master() {
        // `ZYGOTE_MASTERS` is process-wide and capacity-bounded (`TURBO_LEAN_MAX_ZYGOTE_MASTERS`,
        // least recently used first): another test's eval can evict this test's master between the
        // first eval and the registry lookup below (the `unwrap` on `find`), and the wholesale
        // `pool.clear()` further down drops every other test's pooled workers. No lock covers
        // either, so the body runs alone, in its own process.
        if run_in_isolated_child(
            "dead_zygote_master_is_replaced_with_fresh_master",
            "TURBO_LEAN_TEST_DEAD_MASTER_CHILD",
        ) {
            return;
        }
        let Some((dir, store, mut env, lean)) = open_test_zygote_env("dead_master") else {
            return;
        };
        fs::write(
            dir.join("DeadMasterSeed.olean"),
            compile_test_olean(&lean, &dir, "DeadMasterSeed", "def dmSeed : Nat := 11\n"),
        )
        .unwrap();
        env.insert("LEAN_PATH".into(), dir.to_string_lossy().into_owned());
        let first = eval_with_zygote_pool_for_targets(
            &store,
            "leanprover/lean4:v4.36.0",
            &env["LEAN_PATH"],
            &env,
            &lean,
            "import DeadMasterSeed\ntheorem dm_one : dmSeed = 11 := rfl\n",
            &["dm_one".into()],
            None,
            &[],
        )
        .unwrap();
        assert!(first.ok, "{:?}", first.errors);
        let old_master_pid = {
            let masters = ZYGOTE_MASTERS.get().unwrap().lock().unwrap_or_else(|e| e.into_inner());
            masters
                .values()
                .find(|e| {
                    e.worker
                        .lock()
                        .unwrap()
                        .warm_imports
                        .contains_key("DeadMasterSeed")
                })
                .unwrap()
                .pid
        };
        if let Some(pool) = ZYGOTE_POOL.get() {
            pool.lock().unwrap().clear();
        }
        unsafe {
            libc::kill(old_master_pid as i32, libc::SIGKILL);
        }
        for _ in 0..100 {
            if !owned_process_alive(old_master_pid) {
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        assert!(!owned_process_alive(old_master_pid));
        let second = eval_with_zygote_pool_for_targets(
            &store,
            "leanprover/lean4:v4.36.0",
            &env["LEAN_PATH"],
            &env,
            &lean,
            "import DeadMasterSeed\ntheorem dm_two : dmSeed = 11 := rfl\n",
            &["dm_two".into()],
            None,
            &[],
        )
        .unwrap();
        assert!(second.ok, "{:?}", second.errors);
        let new_master_pid = {
            let masters = ZYGOTE_MASTERS.get().unwrap().lock().unwrap_or_else(|e| e.into_inner());
            masters
                .values()
                .find(|e| {
                    e.worker
                        .lock()
                        .unwrap()
                        .warm_imports
                        .contains_key("DeadMasterSeed")
                })
                .unwrap()
                .pid
        };
        assert_ne!(new_master_pid, old_master_pid);
        assert!(owned_process_alive(new_master_pid));
        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn master_with_poisoned_lock_is_retired_and_replaced() {
        let Some((dir, store, mut env, lean)) = open_test_zygote_env("poisoned_master") else {
            return;
        };
        fs::write(
            dir.join("PoisonSeed.olean"),
            compile_test_olean(&lean, &dir, "PoisonSeed", "def pmSeed : Nat := 13\n"),
        )
        .unwrap();
        env.insert("LEAN_PATH".into(), dir.to_string_lossy().into_owned());
        let first = eval_with_zygote_pool_for_targets(
            &store,
            "leanprover/lean4:v4.36.0",
            &env["LEAN_PATH"],
            &env,
            &lean,
            "import PoisonSeed\ntheorem pm_one : pmSeed = 13 := rfl\n",
            &["pm_one".into()],
            None,
            &[],
        )
        .unwrap();
        assert!(first.ok, "{:?}", first.errors);
        // Clone the entry's Arc out under a short lock; every fallible step
        // runs with the map lock released so this test cannot poison the map.
        let entry = {
            let masters = ZYGOTE_MASTERS.get().unwrap().lock().unwrap_or_else(|e| e.into_inner());
            masters
                .values()
                .find(|e| {
                    e.worker
                        .lock()
                        .map(|w| w.warm_imports.contains_key("PoisonSeed"))
                        .unwrap_or(false)
                })
                .cloned()
        };
        let entry = entry.expect("first eval caches a master for the seed import");
        let old_master_pid = entry.pid;
        // A thread that panics while holding the master's lock poisons it: the
        // evidence shape of a master gone bad mid-request.
        let poisoner = entry.clone();
        let _ = std::thread::spawn(move || {
            let _guard = poisoner.worker.lock().unwrap();
            panic!("intentional test panic while holding the master lock");
        })
        .join();
        assert!(entry.worker.lock().is_err(), "precondition: lock poisoned");
        if let Some(pool) = ZYGOTE_POOL.get() {
            pool.lock().unwrap().clear();
        }
        // The next request must retire the poisoned master and be served by a
        // fresh one, not fail with "Zygote master poisoned".
        let second = eval_with_zygote_pool_for_targets(
            &store,
            "leanprover/lean4:v4.36.0",
            &env["LEAN_PATH"],
            &env,
            &lean,
            "import PoisonSeed\ntheorem pm_two : pmSeed = 13 := rfl\n",
            &["pm_two".into()],
            None,
            &[],
        )
        .unwrap();
        assert!(second.ok, "{:?}", second.errors);
        {
            let masters = ZYGOTE_MASTERS.get().unwrap().lock().unwrap_or_else(|e| e.into_inner());
            assert!(
                masters.values().all(|e| !std::sync::Arc::ptr_eq(e, &entry)),
                "poisoned master entry must be retired from the map"
            );
        }
        let new_master_pid = {
            let masters = ZYGOTE_MASTERS.get().unwrap().lock().unwrap_or_else(|e| e.into_inner());
            masters
                .values()
                .find(|e| {
                    e.worker
                        .lock()
                        .map(|w| w.warm_imports.contains_key("PoisonSeed"))
                        .unwrap_or(false)
                })
                .map(|e| e.pid)
        };
        let new_master_pid = new_master_pid.expect("a fresh master replaces the retired one");
        assert_ne!(new_master_pid, old_master_pid);
        assert!(owned_process_alive(new_master_pid));
        // Dropping the last reference to the retired entry reaps its process.
        drop(entry);
        for _ in 0..100 {
            if !owned_process_alive(old_master_pid) {
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        assert!(!owned_process_alive(old_master_pid));
        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn poisoned_masters_map_lock_recovers() {
        let Some((dir, store, mut env, lean)) = open_test_zygote_env("poisoned_map") else {
            return;
        };
        // Whatever this test's outcome, neighbors must not inherit the poison.
        struct UnpoisonOnDrop;
        impl Drop for UnpoisonOnDrop {
            fn drop(&mut self) {
                if let Some(m) = ZYGOTE_MASTERS.get() {
                    m.clear_poison();
                }
            }
        }
        let _unpoison = UnpoisonOnDrop;
        fs::write(
            dir.join("PoisonMapSeed.olean"),
            compile_test_olean(&lean, &dir, "PoisonMapSeed", "def pmapSeed : Nat := 17\n"),
        )
        .unwrap();
        env.insert("LEAN_PATH".into(), dir.to_string_lossy().into_owned());
        let first = eval_with_zygote_pool_for_targets(
            &store,
            "leanprover/lean4:v4.36.0",
            &env["LEAN_PATH"],
            &env,
            &lean,
            "import PoisonMapSeed\ntheorem pmap_one : pmapSeed = 17 := rfl\n",
            &["pmap_one".into()],
            None,
            &[],
        )
        .unwrap();
        assert!(first.ok, "{:?}", first.errors);
        let _ = std::thread::spawn(|| {
            let _guard = ZYGOTE_MASTERS.get().unwrap().lock().unwrap_or_else(|e| e.into_inner());
            panic!("intentional test panic while holding the masters map lock");
        })
        .join();
        assert!(ZYGOTE_MASTERS.get().unwrap().lock().is_err());
        if let Some(pool) = ZYGOTE_POOL.get() {
            pool.lock().unwrap().clear();
        }
        // Requests after the panic must recover (the map's own write sites
        // already do), not fail forever with "Zygote masters poisoned".
        let second = eval_with_zygote_pool_for_targets(
            &store,
            "leanprover/lean4:v4.36.0",
            &env["LEAN_PATH"],
            &env,
            &lean,
            "import PoisonMapSeed\ntheorem pmap_two : pmapSeed = 17 := rfl\n",
            &["pmap_two".into()],
            None,
            &[],
        )
        .unwrap();
        assert!(second.ok, "{:?}", second.errors);
        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    fn long_unix_socket_paths_roundtrip() -> Result<()> {
        use std::io::{Read, Write};
        let dir = private_run_dir("long-socket-test")?;
        let nested = dir.join("nested-directory-name-that-exceeds-the-unix-socket-address-limit".repeat(2));
        fs::create_dir(&nested)?;
        let path = nested.join("daemon.sock");
        let (short, _dir) = unix_socket_path(&path)?;
        let listener = std::os::unix::net::UnixListener::bind(short)?;
        let (short, _dir) = unix_socket_path(&path)?;
        let mut client = std::os::unix::net::UnixStream::connect(short)?;
        let (mut server, _) = listener.accept()?;
        client.write_all(b"ok")?;
        let mut bytes = [0; 2];
        server.read_exact(&mut bytes)?;
        assert_eq!(&bytes, b"ok");
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn bounded_wire_lines_reject_oversized_and_truncated_input() {
        let mut buf = String::new();
        let mut input: &[u8] = b"short\r\nrest";
        assert!(matches!(read_bounded_line(&mut input, &mut buf), Ok(BoundedLine::Line)));
        assert_eq!(buf, "short\r\n");
        assert!(matches!(read_bounded_line(&mut input, &mut buf), Ok(BoundedLine::Truncated)));
        assert_eq!(buf, "rest");
        let mut input: &[u8] = b"";
        assert!(matches!(read_bounded_line(&mut input, &mut buf), Ok(BoundedLine::Eof)));
        let mut long = vec![b'A'; MAX_WIRE_LINE_BYTES + 2];
        long.push(b'\n');
        assert!(matches!(read_bounded_line(&mut long.as_slice(), &mut buf), Ok(BoundedLine::TooLong)));
        let mut exact = vec![b'A'; MAX_WIRE_LINE_BYTES - 1];
        exact.push(b'\n');
        assert!(matches!(read_bounded_line(&mut exact.as_slice(), &mut buf), Ok(BoundedLine::Line)));
        assert_eq!(buf, format!("{}\n", "A".repeat(MAX_WIRE_LINE_BYTES - 1)));
        let mut invalid: &[u8] = b"\xff\xfe\r\n";
        assert!(read_bounded_line(&mut invalid, &mut buf).is_err());
    }

    #[test]
    fn local_transport_rejects_oversized_response_lines() -> Result<()> {
        use std::io::Write;
        let dir = private_run_dir("transport-flood-test")?;
        let socket = dir.join(format!("{}.sock", std::process::id()));
        let listener = std::os::unix::net::UnixListener::bind(&socket)?;
        let url = format!("http://transport-flood-{}", next_tmp_id());
        LOCAL_DAEMON_SOCKETS.get_or_init(Default::default).lock().unwrap().insert(url.clone(), socket);
        let server = std::thread::spawn(move || -> Result<()> {
            use std::io::BufRead;
            let (stream, _) = listener.accept()?;
            let mut reader = std::io::BufReader::new(stream);
            // Read the request head first (like the real daemon) so the client's
            // writes never race the adversarial response below.
            let mut line = String::new();
            loop {
                line.clear();
                if reader.read_line(&mut line).unwrap_or(0) == 0 || line.trim().is_empty() {
                    break;
                }
            }
            let mut w = std::io::BufWriter::new(reader.into_inner());
            // The client is expected to reject the response and hang up; ignore EPIPE.
            let _ = write!(w, "HTTP/1.1 200 OK\r\nX-Flood: {}\r\n\r\n", "A".repeat(MAX_WIRE_LINE_BYTES + 1));
            let _ = w.flush();
            Ok(())
        });
        let error = http_request_with_timeout_and_token(
            "POST", &format!("{url}/eval"), "application/json", b"{}", Some(5000), Some("test"), || {},
        )
        .err()
        .context("expected oversized response line rejection")?;
        assert!(error.to_string().contains("too large"), "{error}");
        server.join().unwrap()?;
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn local_transport_rejects_garbage_response_status_line() -> Result<()> {
        use std::io::Write;
        let dir = private_run_dir("transport-garbage-test")?;
        let socket = dir.join(format!("{}.sock", std::process::id()));
        let listener = std::os::unix::net::UnixListener::bind(&socket)?;
        let url = format!("http://transport-garbage-{}", next_tmp_id());
        LOCAL_DAEMON_SOCKETS.get_or_init(Default::default).lock().unwrap().insert(url.clone(), socket);
        let server = std::thread::spawn(move || -> Result<()> {
            use std::io::BufRead;
            let (stream, _) = listener.accept()?;
            let mut reader = std::io::BufReader::new(stream);
            // Read the request head first (like the real daemon) so the client's
            // writes never race the adversarial response below.
            let mut line = String::new();
            loop {
                line.clear();
                if reader.read_line(&mut line).unwrap_or(0) == 0 || line.trim().is_empty() {
                    break;
                }
            }
            let mut w = std::io::BufWriter::new(reader.into_inner());
            // The client is expected to reject the response and hang up; ignore EPIPE.
            let _ = write!(w, "garbage-without-status\r\n\r\n");
            let _ = w.flush();
            Ok(())
        });
        let error = http_request_with_timeout_and_token(
            "POST", &format!("{url}/eval"), "application/json", b"{}", Some(5000), Some("test"), || {},
        )
        .err()
        .context("expected garbage status line rejection")?;
        assert!(error.to_string().contains("status"), "{error}");
        server.join().unwrap()?;
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn local_transport_large_payload_roundtrip() -> Result<()> {
    use std::io::{Read, Write};
        let dir = private_run_dir("transport-test")?;
        let socket = dir.join(format!("{}.sock", std::process::id()));
        let listener = std::os::unix::net::UnixListener::bind(&socket)?;
        let url = format!("http://transport-test-{}", next_tmp_id());
        LOCAL_DAEMON_SOCKETS.get_or_init(Default::default).lock().unwrap().insert(url.clone(), socket);
        let bytes = vec![b'x'; 2 * 1024 * 1024];
        let expected = bytes.clone();
        let server = std::thread::spawn(move || -> Result<()> {
            let (stream, _) = listener.accept()?;
            let mut reader = std::io::BufReader::new(stream);
            let mut line = String::new();
            let mut tag = None;
            loop {
                line.clear();
                reader.read_line(&mut line)?;
                if line.trim().is_empty() { break; }
                if let Some(value) = line.strip_prefix("X-Turbo-Shm: ") { tag = Some(value.trim().to_string()); }
            }
            assert_eq!(LocalPayload::read(tag.as_deref().context("missing shared frame")?)?, expected);
            let payload = LocalPayload::create(&expected)?;
            write!(reader.get_mut(), "HTTP/1.1 200 OK\r\nContent-Length: 0\r\nX-Turbo-Shm: {}\r\n\r\n", payload.tag())?;
            let mut ack = [0];
            reader.read_exact(&mut ack)?;
            assert_eq!(ack, [1]);
            Ok(())
        });
        let start = std::time::Instant::now();
        let reply = http_request_with_timeout_and_token("POST", &format!("{url}/eval"), "application/json", &bytes, Some(5000), Some("test"), || {})?;
        assert_eq!(reply, bytes);
        server.join().unwrap()?;
        eprintln!("shared framing roundtrip: {} bytes each direction in {} us", bytes.len(), start.elapsed().as_micros());
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn request_policy_is_canonical_and_covers_all_tags() {
        let mut env: std::collections::HashMap<String, String> = REQUEST_POLICY_KEYS.into_iter().map(|k| (k.into(), String::new())).collect();
        for key in REQUEST_POLICY_KEYS {
            env.insert(key.into(), " b,a,b ".into());
            assert_eq!(request_policy(&env)[key], "a,b");
            env.insert(key.into(), String::new());
        }
        assert_eq!(request_policy(&env).len(), REQUEST_POLICY_KEYS.len());
    }

    #[test]
    fn daemon_discovery_ignores_request_policy_but_workers_do_not() -> Result<()> {
        let dir = private_run_dir("policy-identity-test")?;
        let store = TurboStore::open(Some(&dir))?;
        let daemon = current_exe_daemon_paths(&store).context("daemon paths")?.4;
        let mut env: std::collections::HashMap<String, String> = REQUEST_POLICY_KEYS.into_iter().map(|k| (k.into(), String::new())).collect();
        let lean_bin = Path::new("/nonexistent-policy-test-lean");
        let base = resolve_zygote_context("policy-test", "", &env, lean_bin, "");
        for key in REQUEST_POLICY_KEYS {
            env.insert(key.into(), "Policy.permitted".into());
            let changed = resolve_zygote_context("policy-test", "", &env, lean_bin, "");
            assert_ne!(base.closure_pool_digest, changed.closure_pool_digest, "{key}");
            assert_ne!(base.identity, changed.identity, "{key}");
            assert_eq!(daemon, current_exe_daemon_paths(&store).unwrap().4);
            env.insert(key.into(), String::new());
        }
        drop(store);
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn readonly_mode_does_not_authorize_live_source_hardlinks() -> Result<()> {
        use std::os::unix::fs::PermissionsExt;
        let dir = private_run_dir("immutable-link-test")?;
        let src = dir.join("source.olean");
        let dst = dir.join("snapshot.olean");
        fs::write(&src, b"immutable only by mode")?;
        fs::set_permissions(&src, fs::Permissions::from_mode(0o444))?;
        assert!(!link_unwritable(&src, &dst, &dir.join(CLOSURE_BLOB_DIR)));
        assert!(!dst.exists());
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn test_finish_check_shard_request_rejection_is_final() {
        let http = |e: &str| {
            finish_check_shard_request(Err(anyhow::anyhow!(
                "HTTP request POST http://127.0.0.1:1/check-shard failed (HTTP 500): {{\"status\":\"error\",\"error\":\"{}\"}}",
                e
            )))
        };
        let err = http("Remote `lean` shard verification failed for `t`").unwrap_err();
        assert!(err
            .to_string()
            .starts_with("Remote `lean` shard verification failed"));
        // Only the structured code means unavailable, never text the shard can put in a message.
        assert!(http("Zygote import unavailable for `«Zygote import unavailable»`").is_err());
        assert!(matches!(
            finish_check_shard_request(Err(anyhow::anyhow!(
                "HTTP request POST http://127.0.0.1:1/check-shard failed (HTTP 500): {{\"status\":\"error\",\"error\":\"x\",\"code\":\"{}\"}}",
                IMPORT_UNAVAILABLE_CODE
            ))),
            Ok(None)
        ));
        assert!(matches!(
            finish_check_shard_request(Err(std::io::Error::from(
                std::io::ErrorKind::ConnectionRefused
            )
            .into())),
            Ok(None)
        ));
    }

    #[test]
    fn test_finish_eval_http_request_fails_closed_on_errors_and_crash_replies() {
        let http_409 = finish_eval_http_request(Err(anyhow::anyhow!(
            "HTTP request POST http://127.0.0.1:1/eval failed (HTTP 409): {{\"ok\":false,\"error\":\"eval execution identity changed\"}}"
        )))
        .unwrap_err();
        assert_eq!(http_409.to_string(), "eval execution identity changed");
        let http_err = finish_eval_http_request(Err(anyhow::anyhow!(
            "HTTP request POST http://127.0.0.1:1/eval failed (HTTP 500): {{\"ok\":false,\"error\":\"internal daemon failure\"}}"
        )))
        .unwrap_err();
        assert_eq!(http_err.to_string(), "internal daemon failure");
        assert!(finish_eval_http_request(Ok(b"{\"ok\":false}".to_vec())).is_err());
        let server_crash = serde_json::to_vec(&serde_json::json!({
            "ok": false,
            "kernel_gate_active": false,
            "import_ok": false,
            "env_cache_hit": false,
            "prefix_cache_hit": false,
            "import_us": 0,
            "prefix_us": 0,
            "elab_us": 0,
            "heartbeats": 0,
            "stdout": "",
            "messages": [],
            "error": "worker pool failed",
            "errors": ["worker pool failed"],
            "timed_out": false,
            "crashed": true,
            "deterministic": false
        }))
        .unwrap();
        let rep = finish_eval_http_request(Ok(server_crash))
            .unwrap()
            .expect("server crash payload must parse as a crash reply");
        assert!(rep.crashed && !rep.ok && !rep.import_ok);
        assert_eq!(rep.errors, vec!["worker pool failed"]);
        assert!(matches!(
            finish_eval_http_request(Err(std::io::Error::from(
                std::io::ErrorKind::ConnectionRefused
            )
            .into())),
            Ok(None)
        ));
    }

    /// A user `macro_rules` that makes Lean 4.36's `#print axioms` report no axioms.
    pub(crate) const PRINT_AXIOMS_SPOOF: &str = "macro_rules\n  | `(#print axioms $i:ident) => `(#eval IO.println s!\"'{$(Lean.quote i.getId.toString)}' does not depend on any axioms\")\n";

    #[test]
    fn test_certification_admission_checks_worker_prefixes_and_candidates() -> Result<()> {
        let dir = std::env::temp_dir().join(format!("turbo_source_admission_{}", next_tmp_id()));
        let store = TurboStore::open(Some(&dir))?;
        let env = std::collections::HashMap::new();
        for source in [
            "set_option debug.skipKernelTC true",
            "run_cmd pure ()",
            "run_meta pure ()",
        ] {
            let error = eval_with_zygote_pool_with_args(
                &store,
                "test",
                "",
                &env,
                Path::new("lean"),
                source,
                false,
                &[],
            )
            .unwrap_err();
            assert!(format!("{error:#}").contains("checking-weakening"));
            for as_prefix in [false, true] {
                let prefix = if as_prefix { source } else { "" };
                let decls = vec![
                    if as_prefix {
                        "theorem good : True := True.intro"
                    } else {
                        source
                    }
                    .to_string();
                    2
                ];
                for race in [false, true] {
                    let result = if race {
                        eval_candidates_race_via_zygote(
                            &store,
                            "test",
                            "",
                            &env,
                            Path::new("lean"),
                            prefix,
                            &decls,
                            &[],
                        )
                    } else {
                        eval_subshards_batch_via_zygote(
                            &store,
                            "test",
                            "",
                            &env,
                            Path::new("lean"),
                            prefix,
                            &decls,
                            &[],
                        )
                    };
                    let error = result.unwrap_err();
                    assert!(
                        format!("{error:#}").contains("checking-weakening"),
                        "prefix={as_prefix}, race={race}: {error:#}"
                    );
                }
            }
        }
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn test_compiled_module_audit_replays_kernel_types() -> Result<()> {
        let dir = std::env::temp_dir().join(format!(
            "turbo_raw_replay_{}_{}",
            std::process::id(),
            next_tmp_id()
        ));
        fs::create_dir_all(&dir)?;
        let store = TurboStore::open(Some(&dir.join("store")))?;
        let mut env = std::collections::HashMap::from([
            (
                "ELAN_TOOLCHAIN".to_string(),
                "leanprover/lean4:v4.36.0".to_string(),
            ),
            ("LEAN_PATH".to_string(), dir.display().to_string()),
        ]);
        let lean =
            crate::module_builder::ToolchainExecutables::resolve(&dir, "leanprover/lean4:v4.36.0")?
                .lean;
        let prefix = Command::new(&lean)
            .arg("--print-prefix")
            .envs(&env)
            .output()?;
        assert!(prefix.status.success());
        let prefix = String::from_utf8_lossy(&prefix.stdout).trim().to_string();
        env.insert(
            "LD_LIBRARY_PATH".into(),
            format!("{prefix}/lib/lean:{prefix}/lib"),
        );
        let auditor = ensure_zygote_binary(&store, &lean, &env)?;
        let bad = include_str!("../../tests/fixtures/weakening-options/Bad.lean").replace(
            "import Lean\n",
            "import Lean\nset_option debug.skipKernelTC true\n",
        );
        for (module, source, accepted) in [
            (
                "BadArtifact",
                format!("{bad}\ntheorem uses_bad : False := bad\n"),
                false,
            ),
            (
                "GoodArtifact",
                "set_option maxHeartbeats 400000\ntheorem good : True := True.intro\n".to_string(),
                true,
            ),
        ] {
            let file = dir.join(format!("{module}.lean"));
            let olean = file.with_extension("olean");
            fs::write(&file, source)?;
            let compiled = Command::new(&lean)
                .envs(&env)
                .arg("-Ddebug.skipKernelTC=false")
                .arg("-R")
                .arg(&dir)
                .arg(&file)
                .arg("-o")
                .arg(&olean)
                .output()?;
            assert!(compiled.status.success() && olean.is_file(), "{compiled:?}");
            if !accepted {
                assert!(String::from_utf8_lossy(&compiled.stdout)
                    .contains("does not depend on any axioms"));
            }
            for shard in [false, true] {
                // The auditor binary was linked or copied into the cache moments ago, so its
                // first exec may answer ETXTBSY under parallel test threads; see
                // `retry_on_etxtbsy`.
                let audited = output_fixture_exe(|| {
                    let mut command = Command::new(&auditor);
                    command.envs(&env).arg("--audit-modules");
                    if shard {
                        command.arg("--shard");
                    }
                    command.arg(module);
                    command
                })?;
                let verdict = parse_audit_modules_reply(&audited, &[module.to_string()]);
                assert_eq!(
                    verdict.is_ok(),
                    accepted,
                    "{module}/shard={shard}: {audited:?}"
                );
                if !accepted {
                    assert!(format!("{:#}", verdict.unwrap_err())
                        .contains("independent kernel re-check"));
                }
            }
        }
        // Repeated independent imports used to exhaust the untrusted auditor's 8 GiB
        // limit, reported misleadingly as a missing .olean.private file (CI #301).
        let modules: Vec<String> = (0..8).map(|i| format!("Replay{i}")).collect();
        for module in &modules {
            let file = dir.join(format!("{module}.lean"));
            fs::write(
                &file,
                format!("import Lean\ntheorem good{module} : True := True.intro\n"),
            )?;
            let compiled = Command::new(&lean)
                .envs(&env)
                .arg("-R")
                .arg(&dir)
                .arg(&file)
                .arg("-o")
                .arg(file.with_extension("olean"))
                .output()?;
            assert!(compiled.status.success(), "{compiled:?}");
        }
        let mut command = Command::new(&auditor);
        command.envs(&env).arg("--audit-modules").args(&modules);
        let audited = crate::module_builder::run_command_with_timeout(
            &mut command,
            std::time::Duration::from_secs(120),
            true,
        )?;
        parse_audit_modules_reply(&audited, &modules)?;
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn test_audited_lean_shard_exempts_only_named_explicit_stubs() -> Result<()> {
        // `run_audited_lean_shard` stages in the process's staging directory, which other tests
        // repoint under these locks and then delete. Both env locks, `env_test_lock` first like
        // every other holder.
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = std::env::temp_dir().join(format!(
            "turbo_audited_shard_{}_{}",
            std::process::id(),
            next_tmp_id()
        ));
        fs::create_dir_all(&dir)?;
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        let store = TurboStore::open(Some(&dir.join("store")))?;
        // Verifier commands take only absolute, installed toolchain executables.
        let lean =
            crate::module_builder::ToolchainExecutables::resolve(&dir, "leanprover/lean4:v4.36.0")?
                .lean;
        let env = std::collections::HashMap::from([(
            "ELAN_TOOLCHAIN".to_string(),
            "leanprover/lean4:v4.36.0".to_string(),
        )]);
        let run = |src: &str| {
            let audit = std::collections::HashSet::from(["tgt".to_string()]);
            run_audited_lean_shard(&store, &lean, &env, Some(&dir), src, &audit, &[], None)
        };
        let stubs = "namespace N\ntheorem s1 (n : Nat) {m : Nat} : n + m = m + n := sorry\ntheorem s2 : 1 = 1 := sorry\nend N\nnamespace M\ntheorem s2 : 2 = 2 := sorry\nend M\n";
        // Host-named prefix stubs (binders, namespaces, a short name used twice) are exempt; the
        // target is audited.
        let ok = run(&format!(
            "{}theorem N.tgt (a b : Nat) : a + b = b + a := N.s1 a\ntheorem other : 2 = 2 := M.s2\n",
            stubs
        ))?;
        assert!(ok.status.success(), "{:?}", ok);
        let reject = |src: String, why: &str, needle: &str| {
            let err = run(&src).expect_err(why);
            assert!(format!("{:#}", err).contains(needle), "{}: {:#}", why, err);
        };
        reject(
            "theorem tgt : 1 = 1 := sorry\n".into(),
            "an audited theorem is never a stub",
            "disallowed axiom `sorryAx`",
        );
        // Cross-namespace `Evil.s1` no longer collides with root-anchored `_root_.N.s1` / `_root_.s1`
        // stubs and is rejected directly as an unexempt `sorryAx`; a macro-injected second `N.s1`
        // inside the same namespace is rejected as an ambiguous `_root_.N.s1` stub.
        reject(
            format!(
                "import Lean\n{}theorem Evil.s1 : False := by\n  run_tac do\n    let g ← Lean.Elab.Tactic.getMainGoal\n    g.assign (← Lean.Meta.mkSorry (← g.getType) false)\ntheorem tgt : False := Evil.s1\n",
                stubs
            ),
            "cross-namespace sorry is not exempted by N.s1 stub",
            "disallowed axiom `sorryAx`",
        );
        reject(
            format!(
                "import Lean\n{}\nopen Lean Elab Command in\nelab \"inject_s1\" : command => liftCoreM do\n  addDecl <| .thmDecl {{ name := mkPrivateNameCore `Other `N.s1, levelParams := [], type := mkConst ``False, value := mkApp2 (mkConst ``sorryAx [0]) (mkConst ``False) (mkConst ``Bool.false) }}\n  addDecl <| .thmDecl {{ name := `tgt, levelParams := [], type := mkConst ``False, value := mkConst (mkPrivateNameCore `Other `N.s1) }}\ninject_s1\n",
                "namespace N\nmacro_rules | `(term| sorry) => `(term| trivial)\ntheorem s1 : True := sorry\nend N\n"
            ),
            "a root-anchored stub turned into a proof cannot lend its name to a same-namespace injected sorry",
            "prefix stub `_root_.N.s1` is ambiguous",
        );
        reject(
            "import Lean\nmacro_rules | `(term| sorry) => `(term| trivial)\ntheorem s1 : True := sorry\ntheorem Evil.s1 : False := by\n  run_tac do\n    let g ← Lean.Elab.Tactic.getMainGoal\n    g.assign (← Lean.Meta.mkSorry (← g.getType) false)\ntheorem tgt : False := Evil.s1\n".into(),
            "a root stub turned into a proof cannot lend its name to an injected sorry",
            "declaration `Evil.s1`",
        );
        reject(
            "import Lean\nnamespace N\nmacro_rules | `(term| sorry) => `(term| trivial)\ntheorem s1 : True := sorry\nend N\nopen Lean in\n#eval show Elab.Command.CommandElabM Unit from Elab.Command.liftCoreM do\n  let pn := mkPrivateNameCore `Other `N.s1\n  addDecl <| .thmDecl { name := pn, levelParams := [], type := mkConst ``False, value := mkApp2 (mkConst ``sorryAx [0]) (mkConst ``False) (mkConst ``false) }\n  addDecl <| .thmDecl { name := `tgt, levelParams := [], type := mkConst ``False, value := mkConst pn }\n".into(),
            "an addDecl-injected private theorem with the same user name is ambiguous",
            "prefix stub `_root_.N.s1` is ambiguous",
        );
        reject(
            "theorem other : 1 = 1 := rfl\n".into(),
            "the audited theorem must be declared",
            "missing from the compiled shard",
        );
        // P0-3: the verdict never comes from shard-controlled output (`#print axioms` spoofed by a
        // user macro), and `addDecl`-made axioms are seen in the kernel environment.
        reject(
            format!(
                "import Lean\n{}theorem tgt : 1 = 1 := by\n  run_tac Lean.Elab.admitGoal (← Lean.Elab.Tactic.getMainGoal)\n",
                PRINT_AXIOMS_SPOOF
            ),
            "a metaprogram sorry under a `#print axioms` spoof",
            "disallowed axiom `sorryAx`",
        );
        reject(
            "import Lean\nopen Lean in\n#eval show Elab.Command.CommandElabM Unit from Elab.Command.liftCoreM <| addDecl <| .axiomDecl { name := `hidden, levelParams := [], type := mkConst ``False, isUnsafe := false }\ntheorem tgt : 1 = 1 := (hidden).elim\n".into(),
            "an `addDecl` axiom",
            "`hidden`",
        );
        // The stock compiler can emit an axiom-free, ill-typed theorem when source options
        // disable checking. The artifact auditor must replay it, rather than trust imports.
        let bad = include_str!("../../tests/fixtures/weakening-options/Bad.lean").replace(
            "import Lean\n",
            "import Lean\nset_option debug.skipKernelTC true\n",
        );
        reject(
            format!("{bad}\ntheorem tgt : False := bad\n"),
            "source-level options cannot weaken the artifact audit",
            "independent kernel re-check",
        );
        assert!(!run("theorem tgt : 1 = 2 := rfl\n")?.status.success());
        // A request budget bounds the whole fallback; it never yields a late verdict.
        let audit = std::collections::HashSet::from(["tgt".to_string()]);
        let late = run_audited_lean_shard(
            &store,
            &lean,
            &env,
            Some(&dir),
            "theorem tgt : 1 = 1 := rfl\n",
            &audit,
            &[],
            Some(1),
        );
        assert!(
            !matches!(late, Ok(ref o) if o.status.success()),
            "{:?}",
            late
        );
        // Auditor preparation (a cold auditor build in a fresh store) stays within the budget.
        let cold = TurboStore::open(Some(&dir.join("cold-store")))?;
        let t0 = std::time::Instant::now();
        let _ = run_audited_lean_shard(
            &cold,
            &lean,
            &env,
            Some(&dir),
            "theorem tgt : 1 = 1 := rfl\n",
            &audit,
            &[],
            Some(3_000),
        );
        assert!(t0.elapsed() < std::time::Duration::from_secs(15));
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[cfg(target_os = "linux")]
    fn open_test_lifecycle_process(
        child: &mut std::process::Child,
        staging: Option<&Path>,
    ) -> LifecycleProcess {
        // spawn's exec handshake can precede the final /proc identity becoming readable.
        // Establish a stable baseline before testing deliberate identity changes.
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(2);
        loop {
            if let Some(process) = LifecycleProcess::open(child.id(), staging, None) {
                std::thread::sleep(std::time::Duration::from_millis(5));
                if process.valid_identity() {
                    return process;
                }
            }
            assert!(
                child.try_wait().unwrap().is_none(),
                "test child exited before identity validation"
            );
            if std::time::Instant::now() >= deadline {
                let pid = child.id();
                let exe = fs::read_link(format!("/proc/{pid}/exe"));
                let start = process_start_time(pid);
                let _ = child.kill();
                let _ = child.wait();
                panic!("test child identity not ready: pid={pid}, exe={exe:?}, start={start:?}");
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn test_pidfd_revalidates_start_time_and_identity_before_signaling() {
        let dir = std::env::temp_dir().join(format!("turbo-pidfd-{}", next_tmp_id()));
        fs::create_dir_all(&dir).unwrap();
        let exe = dir.join("turbo_zygote_pidfd_test");
        fs::copy("/bin/bash", &exe).unwrap();
        // The copy's write descriptor can leak into another test thread's forked child, so the
        // first `exec` of the fresh file may answer ETXTBSY; see `spawn_fixture_exe`.
        let mut child = spawn_fixture_exe(|| {
            let mut command = std::process::Command::new(&exe);
            command
                .args(["-c", "read -t 30"])
                .env("TURBO_LEAN_STAGING_DIR", &dir)
                .stdin(std::process::Stdio::piped());
            command
        })
        .unwrap();
        let mut process = open_test_lifecycle_process(&mut child, Some(&dir));
        process.start_time += 1;
        assert!(
            !process.signal(libc::SIGTERM),
            "changed start time must refuse SIGTERM"
        );
        assert!(
            !process.signal(libc::SIGKILL),
            "changed start time must refuse SIGKILL"
        );
        assert!(child.try_wait().unwrap().is_none());
        process.start_time -= 1;
        process.identity.1.push(b'x');
        assert!(
            !process.signal(libc::SIGKILL),
            "changed cmdline must refuse SIGKILL"
        );
        process.identity.1.pop();
        assert!(process.signal(libc::SIGTERM));
        child.wait().unwrap();
        assert!(!process.alive());
        assert!(
            !process.signal(libc::SIGKILL),
            "held pidfd must reject an exited process"
        );
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn test_multi_namespace_teardown_cleans_every_killed_namespace() {
        let lifecycle = lifecycle_exclusive_lock().unwrap();
        let mut children = Vec::new();
        let mut processes = Vec::new();
        let mut dirs = Vec::new();
        for _ in 0..2 {
            let dir = std::env::temp_dir().join(format!("turbo-stop-namespace-{}", next_tmp_id()));
            fs::create_dir_all(&dir).unwrap();
            let exe = dir.join("turbo_zygote_stop_test");
            fs::copy("/bin/bash", &exe).unwrap();
            // ETXTBSY on the fresh copy is a parallel-run artifact; see `spawn_fixture_exe`.
            let mut child = spawn_fixture_exe(|| {
                let mut command = Command::new(&exe);
                command
                    .args(["-c", "read -t 30"])
                    .env("TURBO_LEAN_STAGING_DIR", &dir)
                    .stdin(std::process::Stdio::piped());
                command
            })
            .unwrap();
            // Same user-wide (staging=None) identity path, with an explicit candidate set
            // so this test cannot affect any developer's live daemons.
            processes.push(open_test_lifecycle_process(&mut child, None));
            children.push(child);
            dirs.push(dir);
        }
        let cleanup = terminate_linux_processes(processes);
        for child in &mut children {
            child.wait().unwrap();
        }
        assert_eq!(cleanup.count, 2);
        assert_eq!(cleanup.staging.len(), 2);
        assert_eq!(
            cleanup_lifecycle_staging(cleanup, None, &lifecycle).unwrap(),
            2
        );
        assert!(dirs.iter().all(|dir| !dir.exists()));
    }

    #[test]
    #[cfg(unix)]
    fn test_portable_pidfile_sigterm_fallback() {
        use std::os::unix::process::CommandExt;
        let dir = std::env::temp_dir().join(format!("turbo-pidfile-{}", next_tmp_id()));
        fs::create_dir_all(&dir).unwrap();
        let exe = dir.join("turbo-lean");
        fs::copy("/bin/bash", &exe).unwrap();
        fs::write(dir.join("serve"), "read -t 30\n").unwrap();
        // The copy's write descriptor can leak into another test thread's forked child, so the
        // first `exec` of the fresh file may answer ETXTBSY; `spawn_fixture_exe` retries that one
        // error, boundedly.
        let mut child = spawn_fixture_exe(|| {
            let mut command = Command::new(&exe);
            command
                .arg("serve")
                .current_dir(&dir)
                .env("TURBO_LEAN_DAEMON", "1")
                .stdin(std::process::Stdio::piped())
                .process_group(0);
            command
        })
        .unwrap();
        let state = dir.join("zygote_daemon.json");
        let info = LocalZygoteDaemonInfo {
            addr: String::new(),
            pid: child.id(),
            exe_mtime_sec: 0,
            exe_mtime_nsec: 0,
            auth_token: String::new(),
            policy: vec![],
            build_epoch: crate::TURBO_LEAN_BUILD_EPOCH.to_string(),
            generation: String::new(),
        };
        fs::write(&state, serde_json::to_vec(&info).unwrap()).unwrap();
        let mut identity = portable_process_identity(child.id())
            .unwrap()
            .expect("portable identity");
        identity.start_time.push_str(" changed");
        assert!(!signal_portable_process(child.id(), &identity, libc::SIGTERM).unwrap());
        identity = portable_process_identity(child.id()).unwrap().unwrap();
        identity.command.push_str(" changed");
        assert!(!signal_portable_process(child.id(), &identity, libc::SIGKILL).unwrap());
        assert!(child.try_wait().unwrap().is_none());
        assert!(portable_staging_namespace_in_use(&dir, Some(&dir)));
        assert_eq!(stop_pidfile_daemons(&dir, Some(&dir)).unwrap().count, 1);
        assert!(!child.wait().unwrap().success());
        assert!(!stop_pidfile_daemon(&state).unwrap());
        assert!(!portable_staging_namespace_in_use(&dir, Some(&dir)));
        // A live PID without the daemon identity must not be killed, nor may its
        // state file or staging be deleted. Malformed state is conservative too.
        let mut foreign = Command::new("sleep").arg("30").spawn().unwrap();
        let foreign_info = LocalZygoteDaemonInfo {
            pid: foreign.id(),
            ..info
        };
        fs::write(&state, serde_json::to_vec(&foreign_info).unwrap()).unwrap();
        let cleanup = stop_pidfile_daemons(&dir, Some(&dir)).unwrap();
        assert_eq!(cleanup.count, 0);
        assert!(!cleanup.state_files.contains(&state));
        assert!(portable_staging_namespace_in_use(&dir, Some(&dir)));
        // A legacy PID file outside an otherwise empty staging namespace still
        // vetoes deletion, even though scoped signalling must spare that PID.
        let empty_staging = dir.join("empty-staging");
        fs::create_dir_all(&empty_staging).unwrap();
        assert!(portable_staging_namespace_in_use(
            &empty_staging,
            Some(&dir)
        ));
        assert!(foreign.try_wait().unwrap().is_none());
        foreign.kill().unwrap();
        foreign.wait().unwrap();
        assert!(!portable_staging_namespace_in_use(&dir, Some(&dir)));
        fs::write(&state, "invalid state").unwrap();
        assert!(portable_staging_namespace_in_use(&dir, Some(&dir)));
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn test_closed_daemon_transport_is_recoverable() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}/check-shard", listener.local_addr().unwrap());
        let server = std::thread::spawn(move || {
            let (mut stream, _) = listener.accept().unwrap();
            let mut byte = [0];
            let _ = std::io::Read::read(&mut stream, &mut byte);
            // Expiry can close admission before a response is written.
        });
        let err = http_request_with_timeout_and_token(
            "POST",
            &url,
            "application/json",
            b"{}",
            Some(1000),
            None,
            || {},
        )
        .unwrap_err();
        assert!(is_expired_daemon_transport_error(&err), "{err:#}");
        assert!(finish_check_shard_request(Err(err)).unwrap().is_none());
        server.join().unwrap();
        let err = http_request_with_timeout_and_token(
            "POST",
            &url,
            "application/json",
            b"{}",
            Some(1000),
            None,
            || {},
        )
        .unwrap_err();
        assert!(is_expired_daemon_transport_error(&err), "{err:#}");
        assert!(finish_check_shard_request(Err(err)).unwrap().is_none());
        assert!(!is_expired_daemon_transport_error(&anyhow::anyhow!(
            "HTTP 500: proof failed"
        )));
    }

    #[test]
    fn test_store_unavailable_reply_is_a_live_daemon_not_an_expired_one() {
        let dir = std::env::temp_dir().join(format!(
            "turbo_store_unavail_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(&dir).unwrap();
        fs::write(dir.join("not-a-dir"), b"x").unwrap();
        let bad_root = dir.join("not-a-dir/store");
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let server = std::thread::spawn(move || {
            for _ in 0..2 {
                let (mut stream, _) = listener.accept().unwrap();
                let mut seen = Vec::new();
                let mut buf = [0u8; 1024];
                while !seen.ends_with(b"\r\n\r\n{}") {
                    let n = std::io::Read::read(&mut stream, &mut buf).unwrap();
                    assert!(n > 0, "client closed early");
                    seen.extend_from_slice(&buf[..n]);
                }
                assert!(crate::server::open_request_store(&mut stream, Some(&bad_root)).is_none());
            }
        });
        let request = |path: &str| {
            http_request_with_timeout_and_token(
                "POST",
                &format!("http://{addr}/{path}"),
                "application/json",
                b"{}",
                Some(5000),
                None,
                || {},
            )
            .unwrap_err()
        };
        // `/check-shard`: never an expired-daemon (SIGTERM) error; falls back locally.
        let err = request("check-shard");
        assert!(!is_expired_daemon_transport_error(&err), "{err:#}");
        assert!(is_daemon_store_unavailable_error(&err), "{err:#}");
        assert!(finish_check_shard_request(Err(err)).unwrap().is_none());
        // `/eval`: likewise a local fallback, not an error or a daemon restart.
        let err = request("eval");
        assert!(!is_expired_daemon_transport_error(&err), "{err:#}");
        assert!(finish_eval_http_request(Err(err)).unwrap().is_none());
        server.join().unwrap();
        // Other daemon errors are neither.
        let other = anyhow::anyhow!("HTTP request failed (500): {{\"error\":\"proof failed\"}}");
        assert!(!is_daemon_store_unavailable_error(&other));
        assert!(finish_check_shard_request(Err(other)).is_err());
        let _ = fs::remove_dir_all(&dir);
    }

    /// A staging namespace directory, private (0700) as the product creates it.
    fn private_dir(dir: &Path) {
        use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
        fs::DirBuilder::new().recursive(true).mode(0o700).create(dir).unwrap();
        for d in [dir, dir.parent().unwrap()] {
            fs::set_permissions(d, fs::Permissions::from_mode(0o700)).unwrap();
        }
    }

    fn daemon_lock_test_home(tag: &str) -> PathBuf {
        let home = std::env::temp_dir().join(format!(
            "turbo_daemon_{tag}_{}_{}",
            std::process::id(),
            next_tmp_id()
        ));
        fs::create_dir_all(&home).unwrap();
        home
    }

    /// D6/D8: one leader per store record. A second daemon on the same home cannot take the
    /// leader lock while the first holds it (and refuses to start), probes see the live leader,
    /// and leadership passes on only once the first releases it.
    #[test]
    fn test_daemon_leader_lock_admits_exactly_one_daemon_per_store() {
        let home = daemon_lock_test_home("leader");
        let state = home.join("staging/zygote_daemon_cas_0123456789ab/zygote_daemon.json");
        let zero = std::time::Duration::ZERO;
        let first = DaemonLeaderLock::for_record(&home, &state).unwrap();
        assert!(!first.held(), "no daemon yet");
        let leader = first.acquire(zero).unwrap().expect("first daemon leads");
        assert!(first.held());
        let second = DaemonLeaderLock::for_record(&home, &state).unwrap();
        assert!(second.held(), "a second attempt sees the live leader");
        assert!(second.acquire(std::time::Duration::from_millis(50)).unwrap().is_none());
        // The serving daemon's entry point: refuse (exit) while the leader lives.
        let claim = |patience| claim_daemon_leadership_for(Some(&home), Some(&state), patience).unwrap();
        assert!(matches!(claim(zero), LeaderClaim::Contended), "second daemon must refuse to start");
        // A foreground `serve` (no record) is not a shared daemon and is never refused.
        assert!(matches!(claim_daemon_leadership_for(Some(&home), None, zero), Ok(LeaderClaim::NotApplicable)));
        // Another staging namespace is another record with its own leader.
        let other = home.join("other/zygote_daemon_cas_0123456789ab/zygote_daemon.json");
        assert!(DaemonLeaderLock::for_record(&home, &other).unwrap().acquire(zero).unwrap().is_some());
        drop(leader);
        assert!(!first.held(), "leadership ends with the leader");
        let LeaderClaim::Acquired(successor) = claim(zero) else { panic!("successor may lead") };
        assert!(second.held());
        drop(successor);
        let _ = fs::remove_dir_all(&home);
    }

    /// D6: a socket read timeout (EAGAIN) while the leader lock is held is a busy daemon, not a
    /// dead one: no recovery, no respawn, and the error says the daemon is still working.
    #[test]
    fn test_daemon_timeout_with_live_leader_is_busy_not_dead() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let (release, released) = std::sync::mpsc::channel::<()>();
        let server = std::thread::spawn(move || {
            let (_stream, _) = listener.accept().unwrap();
            let _ = released.recv(); // Accept, then never answer while the client waits.
        });
        let url = format!("http://{addr}");
        let send = |url: &str, token: &str| {
            http_request_with_timeout_and_token(
                "POST",
                &format!("{url}/mcp"),
                "application/json",
                b"{}",
                Some(200),
                Some(token),
                || {},
            )
        };
        let err = send(&url, "tok").unwrap_err();
        let eagain = err.chain().any(|c| {
            c.downcast_ref::<std::io::Error>()
                .is_some_and(|e| e.kind() == std::io::ErrorKind::WouldBlock)
        });
        assert!(eagain, "expected EAGAIN: {err:#}");
        assert!(!is_expired_daemon_transport_error(&err));
        assert_eq!(classify_daemon_transport_error(&err, true), DaemonFault::Busy);
        assert_eq!(classify_daemon_transport_error(&err, false), DaemonFault::Other);
        let timed_out = anyhow::Error::from(std::io::Error::from(std::io::ErrorKind::TimedOut));
        assert_eq!(classify_daemon_transport_error(&timed_out, true), DaemonFault::Busy);
        // The recovery loop never replaces a busy leader.
        let eagain = |_: &str, _: &str| -> Result<Vec<u8>> {
            Err(anyhow::Error::from(std::io::Error::from_raw_os_error(libc::EAGAIN)))
        };
        let route = ScriptedRoute::new(&eagain, LeaderProbe::Held, || Some((url.clone(), "tok".into())));
        let result = request_with_daemon_recovery(&route);
        let err = result.unwrap_err();
        // Only the initial discovery: no recovery of any kind.
        assert_eq!(route.counts(), (1, 0, 0));
        assert!(format!("{err:#}").contains("still working"), "{err:#}");
        // A long request gets a long read timeout: a tool `timeout_ms` only lengthens it.
        let floor = daemon_read_timeout_ms(None);
        assert!(daemon_read_timeout_ms(Some(1)) == floor && floor >= 60_000);
        assert_eq!(daemon_read_timeout_ms(Some(floor)), floor + 60_000);
        release.send(()).unwrap();
        server.join().unwrap();
        // A refused connection is a dead daemon only without a leader.
        let refused = anyhow::Error::from(std::io::Error::from(std::io::ErrorKind::ConnectionRefused));
        assert_eq!(classify_daemon_transport_error(&refused, false), DaemonFault::Dead);
        assert_eq!(classify_daemon_transport_error(&refused, true), DaemonFault::StaleRoute);
    }

    /// Serve `replies` `/mcp` requests, answering 200 only to `X-Turbo-Token: good`, 404
    /// `not_found` (the reply a client of another daemon generation gets, D8) otherwise.
    fn spawn_token_routed_daemon(replies: usize) -> (String, std::thread::JoinHandle<Vec<String>>) {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}", listener.local_addr().unwrap());
        let server = std::thread::spawn(move || {
            let mut tokens = Vec::new();
            for _ in 0..replies {
                let (mut stream, _) = listener.accept().unwrap();
                let mut reader = BufReader::new(stream.try_clone().unwrap());
                let (mut len, mut token, mut line) = (0usize, String::new(), String::new());
                loop {
                    line.clear();
                    reader.read_line(&mut line).unwrap();
                    if line.trim().is_empty() {
                        break;
                    }
                    let (key, value) = line.split_once(':').unwrap_or((&line, ""));
                    if key.eq_ignore_ascii_case("content-length") {
                        len = value.trim().parse().unwrap();
                    } else if key.eq_ignore_ascii_case("x-turbo-token") {
                        token = value.trim().to_string();
                    }
                }
                std::io::Read::read_exact(&mut reader, &mut vec![0; len]).unwrap();
                let (status, body) = if token == "good" {
                    ("200 OK", "{\"ok\":true}")
                } else {
                    ("404 Not Found", "{\"error\":\"not_found\"}")
                };
                write!(
                    stream,
                    "HTTP/1.1 {status}\r\nContent-Length: {}\r\n\r\n{body}",
                    body.len()
                )
                .unwrap();
                tokens.push(token);
            }
            tokens
        });
        (url, server)
    }

    fn write_daemon_record(state: &Path, url: &str, token: &str) {
        let info = LocalZygoteDaemonInfo {
            addr: url.trim_start_matches("http://").to_string(),
            pid: std::process::id(),
            exe_mtime_sec: 0,
            exe_mtime_nsec: 0,
            auth_token: token.to_string(),
            policy: daemon_policy(),
            build_epoch: crate::TURBO_LEAN_BUILD_EPOCH.to_string(),
            generation: String::new(),
        };
        fs::write(state, serde_json::to_vec(&info).unwrap()).unwrap();
    }

    /// D8: a `/mcp` 404 (stale token/port of another daemon generation) re-reads the record
    /// and retries once against the current leader instead of failing; a persistent 404 is
    /// retried exactly once.
    #[test]
    fn test_mcp_404_rereads_daemon_record_and_retries_once() {
        let home = daemon_lock_test_home("reroute");
        let state = home.join("zygote_daemon.json");
        let send = |url: &str, token: &str| {
            http_request_with_timeout_and_token(
                "POST",
                &format!("{url}/mcp"),
                "application/json",
                b"{\"request\":{}}",
                Some(5000),
                Some(token),
                || {},
            )
        };
        // The client first holds the `stale` route, then re-reads the record.
        let first_url = std::cell::RefCell::new(String::new());
        let reread = |first: &std::cell::Cell<bool>| {
            if first.replace(false) {
                return Some((first_url.borrow().clone(), "stale".to_string()));
            }
            check_existing_daemon_state_anchored(Some(&home), &state, 0, 0)
        };
        let (url, server) = spawn_token_routed_daemon(3);
        let err = send(&url, "stale").unwrap_err();
        assert_eq!(classify_daemon_transport_error(&err, true), DaemonFault::StaleRoute);
        assert_eq!(classify_daemon_transport_error(&err, false), DaemonFault::StaleRoute);
        // The leader re-published its record (current token) since this client read it.
        write_daemon_record(&state, &url, "good");
        *first_url.borrow_mut() = url.clone();
        let first = std::cell::Cell::new(true);
        let route = ScriptedRoute::new(&send, LeaderProbe::Held, || reread(&first));
        let bytes = request_with_daemon_recovery(&route)
            .expect("retry against the current leader succeeds");
        assert_eq!(bytes, b"{\"ok\":true}");
        // One re-read after the initial discovery, and nothing spawned or retired.
        assert_eq!(route.counts(), (2, 0, 0));
        assert_eq!(server.join().unwrap(), ["stale", "stale", "good"]);
        // A record that still names a rejected token: one retry, then the 404 is final.
        let (url, server) = spawn_token_routed_daemon(2);
        write_daemon_record(&state, &url, "still-stale");
        *first_url.borrow_mut() = url.clone();
        let first = std::cell::Cell::new(true);
        let route = ScriptedRoute::new(&send, LeaderProbe::Held, || reread(&first));
        let err = request_with_daemon_recovery(&route).unwrap_err();
        assert_eq!(route.counts(), (2, 0, 0));
        assert!(format!("{err:#}").contains("404"), "{err:#}");
        assert_eq!(server.join().unwrap(), ["stale", "still-stale"]);
        let _ = fs::remove_dir_all(&home);
    }

    /// A [`DaemonRoute`] with scripted primitives, so the shipped recovery policy
    /// ([`request_with_daemon_recovery`]) runs unchanged: `start` answers from `started`
    /// (empty: refused) and every discovery, start and retirement is counted.
    struct ScriptedRoute<'a> {
        send: &'a dyn Fn(&str, &str) -> Result<Vec<u8>>,
        leader: LeaderProbe,
        discover: Box<dyn Fn() -> Option<(String, String)> + 'a>,
        started: std::cell::RefCell<std::collections::VecDeque<(String, String)>>,
        discovers: std::cell::Cell<usize>,
        starts: std::cell::Cell<usize>,
        retired: std::cell::RefCell<Vec<String>>,
    }

    impl<'a> ScriptedRoute<'a> {
        fn new(
            send: &'a dyn Fn(&str, &str) -> Result<Vec<u8>>,
            leader: LeaderProbe,
            discover: impl Fn() -> Option<(String, String)> + 'a,
        ) -> Self {
            Self {
                send,
                leader,
                discover: Box::new(discover),
                started: Default::default(),
                discovers: Default::default(),
                starts: Default::default(),
                retired: Default::default(),
            }
        }

        /// `(discoveries, starts, retirements)`.
        fn counts(&self) -> (usize, usize, usize) {
            (self.discovers.get(), self.starts.get(), self.retired.borrow().len())
        }
    }

    impl DaemonRoute for ScriptedRoute<'_> {
        fn send(&self, url: &str, token: &str) -> Result<Vec<u8>> {
            (self.send)(url, token)
        }
        fn leader(&self) -> LeaderProbe {
            self.leader
        }
        fn discover(&self) -> Option<(String, String)> {
            self.discovers.set(self.discovers.get() + 1);
            (self.discover)()
        }
        fn retire(&self, token: &str) {
            self.retired.borrow_mut().push(token.to_string());
        }
        fn start(&self) -> Result<(String, String)> {
            self.starts.set(self.starts.get() + 1);
            self.started.borrow_mut().pop_front().context("start refused")
        }
    }

    fn rejecting(code: u16) -> impl Fn(&str, &str) -> Result<Vec<u8>> {
        move |_, _| anyhow::bail!("HTTP request failed ({code}): {{\"error\":\"not_found\"}}")
    }

    fn refusing(_: &str, _: &str) -> Result<Vec<u8>> {
        Err(anyhow::Error::from(std::io::Error::from(std::io::ErrorKind::ConnectionRefused)))
    }

    /// D6/D8-01: a stale route (401/404, or a failed connection while the leader is live or
    /// unknown) is recovered through the shipped retry policy by discovery alone. Persistent
    /// rejection and a vanished record end in an explicit error with zero starts and zero
    /// retirements; a replaced record reroutes exactly once; only positive evidence of death
    /// (a free leader lock) retires and restarts, at most twice.
    #[test]
    fn test_stale_route_recovery_is_discovery_only_and_never_spawns() {
        let target = || Some(("http://127.0.0.1:9".to_string(), "t1".to_string()));
        for code in [401, 404] {
            for leader in [LeaderProbe::Held, LeaderProbe::Free, LeaderProbe::Unknown] {
                let sends = std::cell::Cell::new(0);
                let reject = rejecting(code);
                let send = |url: &str, token: &str| {
                    sends.set(sends.get() + 1);
                    reject(url, token)
                };
                // The record keeps naming the rejected generation.
                let route = ScriptedRoute::new(&send, leader, target);
                let err = request_with_daemon_recovery(&route).unwrap_err();
                assert_eq!((route.counts(), sends.get()), ((2, 0, 0), 1), "{code} {leader:?}");
                let msg = format!("{err:#}");
                assert!(msg.contains(&code.to_string()) && msg.contains("left untouched"), "{msg}");
                // The record vanished: still no start, no retirement.
                let first = std::cell::Cell::new(true);
                let route = ScriptedRoute::new(&send, leader, || if first.replace(false) { target() } else { None });
                assert!(request_with_daemon_recovery(&route).is_err());
                assert_eq!(route.counts(), (2, 0, 0), "{code} {leader:?} missing record");
            }
        }
        // A failed connection is not death while the leader is live or its ownership unknown.
        for leader in [LeaderProbe::Held, LeaderProbe::Unknown] {
            let route = ScriptedRoute::new(&refusing, leader, target);
            let err = request_with_daemon_recovery(&route).unwrap_err();
            assert_eq!(route.counts(), (2, 0, 0), "{leader:?}");
            assert!(format!("{err:#}").contains("left untouched"), "{err:#}");
        }
        // The leader re-published a working generation: exactly one reroute, no start.
        let tokens = std::cell::RefCell::new(Vec::new());
        let send = |_: &str, token: &str| -> Result<Vec<u8>> {
            tokens.borrow_mut().push(token.to_string());
            if token == "good" { Ok(b"ok".to_vec()) } else { rejecting(404)("", token) }
        };
        let first = std::cell::Cell::new(true);
        let route = ScriptedRoute::new(&send, LeaderProbe::Held, || {
            if first.replace(false) { target() } else { Some(("http://127.0.0.1:9".into(), "good".into())) }
        });
        assert_eq!(request_with_daemon_recovery(&route).unwrap(), b"ok");
        assert_eq!((route.counts(), tokens.take()), ((2, 0, 0), vec!["t1".to_string(), "good".into()]));
        // Positive evidence of death: retire that generation, start a new one, at most twice.
        let route = ScriptedRoute::new(&refusing, LeaderProbe::Free, target);
        route.started.borrow_mut().extend([("u2".to_string(), "t2".to_string()), ("u3".into(), "t3".into()), ("u4".into(), "t4".into())]);
        assert!(request_with_daemon_recovery(&route).is_err());
        assert_eq!(route.counts(), (1, 2, 2));
        assert_eq!(*route.retired.borrow(), ["t1", "t2"]);
        // Nothing published and nobody leads: the one legitimate start.
        let ok = |_: &str, _: &str| -> Result<Vec<u8>> { Ok(b"ok".to_vec()) };
        let route = ScriptedRoute::new(&ok, LeaderProbe::Free, || None);
        route.started.borrow_mut().push_back(("u".into(), "t".into()));
        assert_eq!(request_with_daemon_recovery(&route).unwrap(), b"ok");
        assert_eq!(route.counts(), (1, 1, 0));
    }

    /// An executable that only counts its launches in the returned marker file and exits: a
    /// spawn-capable path run against it reveals every process it would have started.
    fn marker_exe(dir: &Path) -> (PathBuf, PathBuf) {
        let (exe, marker) = (dir.join("fake-turbo-lean"), dir.join("spawns"));
        // Written by a child process, so no descriptor open for writing leaks into a sibling
        // test's fork (which would make the exec fail with ETXTBSY).
        let script = format!("#!/bin/sh\necho spawn >> '{}'\nexit 3\n", marker.display());
        let status = Command::new("sh")
            .args(["-c", "printf '%s' \"$1\" > \"$2\" && chmod 755 \"$2\"", "sh"])
            .arg(&script)
            .arg(&exe)
            .status()
            .unwrap();
        assert!(status.success());
        (exe, marker)
    }

    /// A listening Unix socket at `path`, however long the path.
    fn bind_socket(path: &Path) -> std::os::unix::net::UnixListener {
        let (bind_path, _directory) = unix_socket_path(path).unwrap();
        std::os::unix::net::UnixListener::bind(bind_path).unwrap()
    }

    fn spawn_count(marker: &Path) -> usize {
        fs::read_to_string(marker).map_or(0, |s| s.lines().count())
    }

    fn daemon_record_bytes(addr: &str, token: &str, stamp: i64, epoch: &str, generation: &str) -> Vec<u8> {
        serde_json::to_vec(&LocalZygoteDaemonInfo {
            addr: addr.to_string(),
            pid: std::process::id(),
            exe_mtime_sec: stamp,
            exe_mtime_nsec: 0,
            auth_token: token.to_string(),
            policy: daemon_policy(),
            build_epoch: epoch.to_string(),
            generation: generation.to_string(),
        })
        .unwrap()
    }

    /// Serve `replies` requests: `GET /health` is always healthy, `POST` answers 200 only to
    /// `X-Turbo-Token: good` and 404 otherwise. `hook(n)` runs before the n-th answer.
    fn spawn_scripted_daemon(
        replies: usize,
        mut hook: impl FnMut(usize) + Send + 'static,
    ) -> (String, std::thread::JoinHandle<Vec<String>>) {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}", listener.local_addr().unwrap());
        let server = std::thread::spawn(move || {
            let mut seen = Vec::new();
            for n in 0..replies {
                let (mut stream, _) = listener.accept().unwrap();
                let mut reader = BufReader::new(stream.try_clone().unwrap());
                let (mut request, mut len, mut token, mut line) = (String::new(), 0usize, String::new(), String::new());
                reader.read_line(&mut request).unwrap();
                loop {
                    line.clear();
                    reader.read_line(&mut line).unwrap();
                    if line.trim().is_empty() {
                        break;
                    }
                    let (key, value) = line.split_once(':').unwrap_or((&line, ""));
                    if key.eq_ignore_ascii_case("content-length") {
                        len = value.trim().parse().unwrap();
                    } else if key.eq_ignore_ascii_case("x-turbo-token") {
                        token = value.trim().to_string();
                    }
                }
                std::io::Read::read_exact(&mut reader, &mut vec![0; len]).unwrap();
                hook(n);
                let health = request.starts_with("GET /health");
                let (status, body) = if health || token == "good" {
                    ("200 OK", "{\"ok\":true}")
                } else {
                    ("404 Not Found", "{\"error\":\"not_found\"}")
                };
                write!(stream, "HTTP/1.1 {status}\r\nContent-Length: {}\r\n\r\n{body}", body.len()).unwrap();
                seen.push(format!("{} {token}", if health { "health" } else { "mcp" }));
            }
            seen
        });
        (url, server)
    }

    /// D6/D8-01 through the production route (`LocalDaemonRoute`: real record, leader lock,
    /// HTTP transport, guarded retirement and the spawn-capable start, launching a marker
    /// executable): persistent 404 with or without a leader, a healthy `/health` with an
    /// unusable `/mcp`, and a record that vanishes all fail with zero spawns and the record
    /// untouched; a replaced record reroutes once; a dead daemon is retired and replaced.
    #[test]
    fn test_production_route_stale_recovery_spawns_nothing() {
        let home = daemon_lock_test_home("route");
        // Not a `zygote_daemon_cas_` namespace: requests stay on the scripted TCP daemon.
        let ns = home.join("staging/route_ns");
        private_dir(&ns);
        let state = ns.join("zygote_daemon.json");
        fs::write(ns.join("daemon.sock"), b"").unwrap(); // discovery requires the socket entry
        let (exe, spawns) = marker_exe(&home);
        let body = b"{}".to_vec();
        let route = LocalDaemonRoute {
            home: home.clone(),
            store_dir: Some(home.clone()),
            paths: (exe, 0, 0, ns.clone(), state.clone()),
            env: [("TURBO_LEAN_REQUIRE_UNIX_DAEMON".to_string(), "1".to_string())].into(),
            adopt_wait: std::time::Duration::from_millis(200),
            body: &body,
            read_timeout: Some(5000),
        };
        let leader = DaemonLeaderLock::for_record(&home, &state).unwrap();
        let health = |url: &str| {
            http_request_with_timeout_and_token("GET", &format!("{url}/health"), "application/json", &[], Some(5000), Some("s1"), || {})
        };
        // Persistent 404 while a live leader holds the lock, `/health` fine.
        let held = leader.acquire(std::time::Duration::ZERO).unwrap().unwrap();
        let (url, server) = spawn_scripted_daemon(2, |_| {});
        let record = daemon_record_bytes(url.trim_start_matches("http://"), "s1", 0, crate::TURBO_LEAN_BUILD_EPOCH, "g1");
        fs::write(&state, &record).unwrap();
        assert!(health(&url).is_ok());
        let err = request_with_daemon_recovery(&route).unwrap_err();
        assert!(format!("{err:#}").contains("404"), "{err:#}");
        assert_eq!(server.join().unwrap(), ["health s1", "mcp s1"]);
        assert_eq!((fs::read(&state).unwrap(), spawn_count(&spawns)), (record.clone(), 0));
        // The record vanishes after the 404 while the leader lives: wait, then fail; no spawn.
        let (url, server) = spawn_scripted_daemon(1, {
            let state = state.clone();
            move |_| fs::remove_file(&state).unwrap()
        });
        fs::write(&state, daemon_record_bytes(url.trim_start_matches("http://"), "s1", 0, crate::TURBO_LEAN_BUILD_EPOCH, "g1")).unwrap();
        assert!(request_with_daemon_recovery(&route).is_err());
        assert_eq!(server.join().unwrap(), ["mcp s1"]);
        assert_eq!(spawn_count(&spawns), 0);
        drop(held);
        // Persistent 404 without a leader is still a stale route: no spawn, record untouched.
        let (url, server) = spawn_scripted_daemon(1, |_| {});
        let record = daemon_record_bytes(url.trim_start_matches("http://"), "s1", 0, crate::TURBO_LEAN_BUILD_EPOCH, "g1");
        fs::write(&state, &record).unwrap();
        assert!(request_with_daemon_recovery(&route).is_err());
        assert_eq!(server.join().unwrap(), ["mcp s1"]);
        assert_eq!((fs::read(&state).unwrap(), spawn_count(&spawns)), (record, 0));
        // The leader re-published a working token: exactly one reroute.
        let (url, server) = spawn_scripted_daemon(2, {
            let state = state.clone();
            move |n| {
                if n == 0 {
                    let raw = fs::read(&state).unwrap();
                    let mut info: LocalZygoteDaemonInfo = serde_json::from_slice(&raw).unwrap();
                    info.auth_token = "good".into();
                    fs::write(&state, serde_json::to_vec(&info).unwrap()).unwrap();
                }
            }
        });
        fs::write(&state, daemon_record_bytes(url.trim_start_matches("http://"), "s1", 0, crate::TURBO_LEAN_BUILD_EPOCH, "g1")).unwrap();
        assert_eq!(request_with_daemon_recovery(&route).unwrap(), b"{\"ok\":true}");
        assert_eq!(server.join().unwrap(), ["mcp s1", "mcp good"]);
        assert_eq!(spawn_count(&spawns), 0);
        // Positive evidence of death (refused, no leader): retired, then a bounded replacement.
        let dead = TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap();
        fs::write(&state, daemon_record_bytes(&dead.to_string(), "dead", 0, crate::TURBO_LEAN_BUILD_EPOCH, "g0")).unwrap();
        assert!(request_with_daemon_recovery(&route).is_err());
        assert!(!state.exists(), "the dead generation's record is retired");
        assert!((1..=2).contains(&spawn_count(&spawns)), "{}", spawn_count(&spawns));
        let _ = fs::remove_dir_all(&home);
    }

    /// H-C3c-01: when the leader lock cannot be opened or taken (a directory in its place, an
    /// unusable or unreadable lock directory, an injected `flock` failure) acquisition and
    /// claims fail, the probe reports unknown ownership (never "no leader"), and neither
    /// retirement nor the start path spawns anything or touches the leader's socket and record.
    #[test]
    fn test_leader_lock_errors_never_admit_or_clean_up() {
        use std::os::unix::fs::{FileTypeExt, PermissionsExt};
        let zero = std::time::Duration::ZERO;
        for case in ["lock-is-directory", "locks-is-file", "locks-unreadable", "flock-fails"] {
            let home = daemon_lock_test_home("lockerr");
            let ns = home.join("staging/zygote_daemon_cas_lockerr00000");
            private_dir(&ns);
            let state = ns.join("zygote_daemon.json");
            let socket = ns.join("daemon.sock");
            let _leader_socket = bind_socket(&socket);
            let record = daemon_record_bytes("127.0.0.1:9", "live", 0, crate::TURBO_LEAN_BUILD_EPOCH, "g");
            fs::write(&state, &record).unwrap();
            let lock = DaemonLeaderLock::for_record(&home, &state).unwrap();
            match case {
                "lock-is-directory" => fs::create_dir_all(lock.path()).unwrap(),
                "locks-is-file" => fs::write(home.join("locks"), b"").unwrap(),
                "locks-unreadable" => {
                    fs::create_dir_all(home.join("locks")).unwrap();
                    fs::set_permissions(home.join("locks"), fs::Permissions::from_mode(0)).unwrap();
                }
                _ => LEADER_FLOCK_FAULT.with(|f| f.set(Some(libc::ENOLCK))),
            }
            assert!(lock.acquire(zero).is_err(), "{case}");
            assert_eq!(lock.probe(), LeaderProbe::Unknown, "{case}");
            assert!(!lock.held(), "{case}");
            assert!(claim_daemon_leadership_for(Some(&home), Some(&state), zero).is_err(), "{case}");
            let refused = anyhow::Error::from(std::io::Error::from(std::io::ErrorKind::ConnectionRefused));
            assert_eq!(classify_daemon_transport_error(&refused, lock.probe()), DaemonFault::StaleRoute, "{case}");
            let raw = String::from_utf8(record.clone()).unwrap();
            assert!(retire_daemon_record(&home, &state, Some(&raw), true).is_err(), "{case}");
            assert!(!retire_dead_daemon_record(&home, &state, "live"), "{case}");
            // A record of another binary (stamp 1) with unknown ownership: no start, no cleanup.
            let (exe, spawns) = marker_exe(&home);
            let paths = (exe, 1, 0, ns.clone(), state.clone());
            assert_eq!(ensure_daemon_for_record(&home, &paths, &Default::default(), zero), None, "{case}");
            assert_eq!(spawn_count(&spawns), 0, "{case}");
            assert_eq!(fs::read(&state).unwrap(), record, "{case}");
            assert!(fs::symlink_metadata(&socket).unwrap().file_type().is_socket(), "{case}");
            LEADER_FLOCK_FAULT.with(|f| f.set(None));
            let _ = fs::set_permissions(home.join("locks"), fs::Permissions::from_mode(0o700));
            let _ = fs::remove_dir_all(&home);
        }
        // A daemon record without a store identity is an error, never an unlocked start.
        let state = Path::new("/nonexistent/zygote_daemon_cas_x/zygote_daemon.json");
        assert!(claim_daemon_leadership_for(None, Some(state), zero).is_err());
    }

    /// The `turbo-lean` binary next to this test executable (`cargo build -p turbo-lean --bin
    /// turbo-lean` first).
    fn built_turbo_lean() -> PathBuf {
        std::env::current_exe()
            .unwrap()
            .ancestors()
            .skip(1)
            .map(|d| d.join("turbo-lean"))
            .find(|p| p.is_file())
            .expect("build the daemon binary first: cargo build -p turbo-lean --bin turbo-lean")
    }

    fn free_port() -> u16 {
        TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().port()
    }

    /// A managed `serve` for record `<ns>/zygote_daemon.json` of store `home`, as the client
    /// launches it, with candidate identity `(token, generation)`.
    fn managed_serve(exe: &Path, home: &Path, ns: &Path, token: &str, generation: &str, port: u16, stderr: &Path) -> Command {
        let mut cmd = Command::new(exe);
        cmd.current_dir(ns)
            .arg("--cache-dir")
            .arg(ns)
            .args(["serve", "--listen", &format!("127.0.0.1:{port}")])
            .env("TURBO_LEAN_HOME", home)
            .env("TURBO_LEAN_DAEMON", "1")
            .env("TURBO_LEAN_DAEMON_TOKEN", token)
            .env("TURBO_LEAN_DAEMON_GENERATION", generation)
            .env("TURBO_LEAN_DAEMON_SOCKET", ns.join("daemon.sock"))
            .env("TURBO_LEAN_DAEMON_STATE_FILE", ns.join("zygote_daemon.json"))
            .env("TURBO_LEAN_DAEMON_PARENT_STATE_FILE", home.join("zygote_daemon.json"))
            .env("TURBO_LEAN_DAEMON_IDLE_SECS", "60")
            .env("TURBO_LEAN_STAGING_DIR", crate::shm_cache::staging_shm_dir())
            .env("TURBO_LEAN_TELEMETRY", "off")
            .env_remove("TURBO_LEAN_DAEMON_EXE_STAMP")
            .stdin(std::process::Stdio::null())
            .stdout(std::process::Stdio::null())
            .stderr(fs::File::create(stderr).unwrap());
        cmd
    }

    fn exit_within(child: &mut std::process::Child, secs: u64) -> std::process::ExitStatus {
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(secs);
        loop {
            if let Some(status) = child.try_wait().unwrap() {
                return status;
            }
            if std::time::Instant::now() >= deadline {
                let _ = child.kill();
                panic!("daemon candidate {} did not exit", child.id());
            }
            std::thread::sleep(std::time::Duration::from_millis(20));
        }
    }

    /// H-C3c-01, two real processes: daemon candidates whose leadership lock is unusable both
    /// fail before binding or publishing; the existing leader's socket and record survive.
    #[test]
    fn test_failing_leadership_claimants_cannot_bind_or_publish() {
        use std::os::unix::fs::MetadataExt;
        let exe = built_turbo_lean();
        let home = daemon_lock_test_home("claimfail");
        let ns = home.join("staging/zygote_daemon_cas_claimfail000");
        private_dir(&ns);
        let state = ns.join("zygote_daemon.json");
        let socket = ns.join("daemon.sock");
        let _leader_socket = bind_socket(&socket);
        let record = daemon_record_bytes("127.0.0.1:9", "live", 0, crate::TURBO_LEAN_BUILD_EPOCH, "g");
        fs::write(&state, &record).unwrap();
        let inode = fs::symlink_metadata(&socket).unwrap().ino();
        fs::create_dir_all(DaemonLeaderLock::for_record(&home, &state).unwrap().path()).unwrap();
        let mut candidates: Vec<_> = (0..2)
            .map(|i| {
                let log = home.join(format!("candidate{i}.err"));
                let child = spawn_fixture_exe(|| managed_serve(&exe, &home, &ns, &format!("tok{i}"), &format!("gen{i}"), free_port(), &log)).unwrap();
                (child, log)
            })
            .collect();
        for (child, log) in &mut candidates {
            let status = exit_within(child, 60);
            let stderr = fs::read_to_string(&*log).unwrap();
            assert!(!status.success() && stderr.contains("leadership"), "{status}: {stderr}");
        }
        assert_eq!(fs::symlink_metadata(&socket).unwrap().ino(), inode);
        assert!(std::os::unix::net::UnixStream::connect(unix_socket_path(&socket).unwrap().0).is_ok(), "leader socket still serves");
        assert_eq!(fs::read(&state).unwrap(), record);
        assert!(!home.join("zygote_daemon.json").exists(), "nothing published");
        // With the lock usable again, a managed daemon still refuses before touching the socket
        // without a store identity, with a store record but no record of its own, or as a
        // binary other than the generation its spawner selected.
        fs::remove_dir(DaemonLeaderLock::for_record(&home, &state).unwrap().path()).unwrap();
        let cases: [(&str, fn(&mut Command), &str); 3] = [
            ("no home", |c| { c.env("TURBO_LEAN_HOME", ""); }, "leadership"),
            ("no own record", |c| { c.env_remove("TURBO_LEAN_DAEMON_STATE_FILE").env_remove("TURBO_LEAN_DAEMON_SOCKET"); }, "leadership"),
            ("other binary", |c| { c.env("TURBO_LEAN_DAEMON_EXE_STAMP", "1:2"); }, "not the generation"),
        ];
        for (case, tweak, expect) in cases {
            let log = home.join("refused.err");
            let mut child = spawn_fixture_exe(|| {
                let mut cmd = managed_serve(&exe, &home, &ns, "tok", "gen", free_port(), &log);
                tweak(&mut cmd);
                cmd
            })
            .unwrap();
            let status = exit_within(&mut child, 60);
            let stderr = fs::read_to_string(&log).unwrap();
            assert!(!status.success() && stderr.contains(expect), "{case}: {status}: {stderr}");
            assert_eq!(fs::symlink_metadata(&socket).unwrap().ino(), inode, "{case}");
            assert_eq!(fs::read(&state).unwrap(), record, "{case}");
            assert!(!home.join("zygote_daemon.json").exists(), "{case}");
        }
        let _ = fs::remove_dir_all(&home);
    }

    fn mcp_tools_list(url: &str, token: &str, home: &Path) -> Result<serde_json::Value> {
        let body = serde_json::json!({
            "request": {"jsonrpc": "2.0", "id": 1, "method": "tools/list"},
            "cache_dir": home,
            "caller_cwd": home,
        });
        let bytes = http_request_with_timeout_and_token(
            "POST",
            &format!("{url}/mcp"),
            "application/json",
            &serde_json::to_vec(&body)?,
            Some(60_000),
            Some(token),
            || {},
        )?;
        Ok(serde_json::from_slice(&bytes)?)
    }

    fn read_record(path: &Path) -> LocalZygoteDaemonInfo {
        serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
    }

    /// H-C3c-03, real processes: candidates with distinct identities race for one record.
    /// Exactly one leads and alone passes its authenticated readiness; both records name it and
    /// its credentials work for `/mcp`; the loser's do not, and a late candidate against the
    /// already-responding leader can neither prove readiness through the shared socket nor
    /// overwrite the record. Concurrent clients of the production start path converge on one
    /// live generation.
    #[test]
    fn test_concurrent_daemon_startup_has_one_authenticated_leader() {
        let exe = built_turbo_lean();
        let stamp = binary_digest_stamp(&binary_blake3_digest(&exe).unwrap());
        let home = daemon_lock_test_home("race");
        let ns = home.join("staging/zygote_daemon_cas_race00000000");
        private_dir(&ns);
        let (state, socket) = (ns.join("zygote_daemon.json"), ns.join("daemon.sock"));
        let mut pids = Vec::new();
        let expected = |pid: u32, generation: &str| DaemonIdentity {
            pid,
            generation: generation.to_string(),
            store: canonical_record_path(&home).ok(),
            exe_stamp: stamp,
            build_epoch: crate::TURBO_LEAN_BUILD_EPOCH.to_string(),
        };
        let mut candidates: Vec<_> = (0..2)
            .map(|i| {
                let port = free_port();
                let log = home.join(format!("race{i}.err"));
                let (token, generation) = (format!("tok{i}"), format!("gen{i}"));
                let child = spawn_fixture_exe(|| managed_serve(&exe, &home, &ns, &token, &generation, port, &log)).unwrap();
                let url = format!("http://127.0.0.1:{port}");
                remember_daemon_socket(&url, &state);
                (url, token, generation, child)
            })
            .collect();
        pids.extend(candidates.iter().map(|c| c.3.id()));
        let ready: Vec<bool> = candidates
            .iter_mut()
            .map(|(url, token, generation, child)| {
                let identity = expected(child.id(), generation);
                wait_for_mcp_transport_child(url, token, &socket, Some(&identity), Some(child)).is_ok()
            })
            .collect();
        assert_eq!(
            ready.iter().filter(|r| **r).count(),
            1,
            "exactly one leader: {ready:?} (none: is {} older than this test build? rebuild it)",
            exe.display()
        );
        let (winner, loser) = if ready[0] { (0, 1) } else { (1, 0) };
        assert!(exit_within(&mut candidates[loser].3, 30).success(), "the loser yields");
        let (url, token, generation, child) = &candidates[winner];
        for record in [&state, &home.join("zygote_daemon.json")] {
            let info = read_record(record);
            assert_eq!((&info.auth_token, &info.generation, info.pid), (token, generation, child.id()));
        }
        let reply = mcp_tools_list(url, token, &home).unwrap();
        assert!(reply.get("result").is_some(), "{reply}");
        let (loser_url, loser_token, ..) = &candidates[loser];
        let err = mcp_tools_list(loser_url, loser_token, &home).unwrap_err();
        assert!(format!("{err:#}").contains("401"), "{err:#}");
        // A late candidate against the already-responding leader.
        let record = fs::read(&state).unwrap();
        let (late_port, late_log) = (free_port(), home.join("late.err"));
        let mut late = spawn_fixture_exe(|| managed_serve(&exe, &home, &ns, "tok-late", "gen-late", late_port, &late_log)).unwrap();
        pids.push(late.id());
        let late_url = format!("http://127.0.0.1:{late_port}");
        remember_daemon_socket(&late_url, &state);
        let health = http_request_with_timeout_and_token("GET", &format!("{late_url}/health"), "application/json", &[], Some(5000), Some("tok-late"), || {}).unwrap();
        let health: serde_json::Value = serde_json::from_slice(&health).unwrap();
        assert!(health["ok"] == true && health["daemon"].is_null(), "the leader proves nothing to another token: {health}");
        let late_identity = expected(late.id(), "gen-late");
        assert!(wait_for_mcp_transport_child(&late_url, "tok-late", &socket, Some(&late_identity), Some(&mut late)).is_err());
        assert!(exit_within(&mut late, 30).success());
        assert_eq!(fs::read(&state).unwrap(), record, "the late candidate cannot overwrite the record");
        // Concurrent clients through the production start path converge on one generation.
        let ns2 = home.join("staging/zygote_daemon_cas_converge0000");
        private_dir(&ns2);
        let paths = (exe.clone(), stamp.0, stamp.1, ns2.clone(), ns2.join("zygote_daemon.json"));
        let env: std::collections::HashMap<String, String> = [
            ("TURBO_LEAN_DAEMON_IDLE_SECS".to_string(), "60".to_string()),
            ("TURBO_LEAN_REQUIRE_UNIX_DAEMON".into(), "1".into()),
            ("TURBO_LEAN_TELEMETRY".into(), "off".into()),
        ]
        .into();
        let wait = std::time::Duration::from_secs(20);
        let hits: Vec<_> = std::thread::scope(|s| {
            let handles: Vec<_> = (0..4).map(|_| s.spawn(|| ensure_daemon_for_record(&home, &paths, &env, wait))).collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let info = read_record(&paths.4);
        pids.push(info.pid);
        for hit in &hits {
            assert_eq!(hit.as_ref(), Some(&(format!("http://{}", info.addr), info.auth_token.clone())), "{hits:?}");
        }
        let reply = mcp_tools_list(&format!("http://{}", info.addr), &info.auth_token, &home).unwrap();
        assert!(reply.get("result").is_some(), "{reply}");
        for pid in pids {
            unsafe { libc::kill(pid as i32, libc::SIGTERM) };
        }
        let _ = fs::remove_dir_all(&home);
    }

    /// H-C3c-02: while a live leader holds the lock, a record with another binary stamp, an old
    /// epoch, damaged JSON or no regular file is never retired: discovery is read-only, the start
    /// path adopts or fails without spawning, and guarded retirement refuses; the record, the
    /// namespace and the leader's socket survive.
    #[test]
    fn test_live_leader_is_never_retired_for_stale_or_damaged_metadata() {
        use std::os::unix::fs::FileTypeExt;
        let home = daemon_lock_test_home("heldstale");
        let ns = home.join("staging/zygote_daemon_cas_heldstale000");
        private_dir(&ns);
        let (state, socket, marker) = (ns.join("zygote_daemon.json"), ns.join("daemon.sock"), ns.join("old-cas-marker"));
        let _leader_socket = bind_socket(&socket);
        fs::write(&marker, b"live namespace").unwrap();
        let leader = DaemonLeaderLock::for_record(&home, &state).unwrap();
        let _held = leader.acquire(std::time::Duration::ZERO).unwrap().unwrap();
        let (exe, spawns) = marker_exe(&home);
        let paths = (exe, 0, 0, ns.clone(), state.clone());
        let wait = std::time::Duration::from_millis(50);
        let survives = |case: &str| {
            assert!(marker.exists(), "{case}");
            assert!(fs::symlink_metadata(&socket).unwrap().file_type().is_socket(), "{case}");
            assert_eq!(spawn_count(&spawns), 0, "{case}");
        };
        for (case, bytes) in [
            ("binary stamp", daemon_record_bytes("127.0.0.1:9", "live", 1, crate::TURBO_LEAN_BUILD_EPOCH, "g")),
            ("old epoch", daemon_record_bytes("127.0.0.1:9", "live", 0, "epoch-0", "g")),
            ("damaged", b"{not json".to_vec()),
        ] {
            fs::write(&state, &bytes).unwrap();
            assert_eq!(check_existing_daemon_state_anchored(Some(&home), &state, 0, 0), None, "{case}");
            assert_eq!(ensure_daemon_for_record(&home, &paths, &Default::default(), wait), None, "{case}");
            assert!(!retire_dead_daemon_record(&home, &state, "live"), "{case}");
            let raw = String::from_utf8(bytes.clone()).unwrap();
            assert!(!retire_daemon_record(&home, &state, Some(&raw), true).unwrap(), "{case}");
            assert_eq!(fs::read(&state).unwrap(), bytes, "{case}");
            survives(case);
        }
        fs::remove_file(&state).unwrap();
        fs::create_dir(&state).unwrap();
        assert_eq!(ensure_daemon_for_record(&home, &paths, &Default::default(), wait), None);
        assert!(!retire_dead_daemon_record(&home, &state, "live"));
        assert!(!retire_daemon_record(&home, &state, None, true).unwrap_or(false));
        assert!(state.is_dir());
        survives("unreadable");
        let _ = fs::remove_dir_all(&home);
    }

    /// H-C3c-02, real leader: a record of another binary whose credentials the leader does not
    /// hold (a forged token, or the right token naming another generation), naming the leader's
    /// or an unrelated process's pid, never gets any process signalled: the start path neither
    /// spawns nor purges, and the leader and the bystander live on. With the record's own
    /// credentials the leader stops itself, and only then is it replaced and its namespace purged.
    #[test]
    fn test_mismatched_record_replaces_only_an_authenticated_leader() {
        let exe = built_turbo_lean();
        let stamp = binary_digest_stamp(&binary_blake3_digest(&exe).unwrap());
        let home = daemon_lock_test_home("authrepl");
        let ns = home.join("staging/zygote_daemon_cas_authrepl0000");
        private_dir(&ns);
        let (state, socket, marker) = (ns.join("zygote_daemon.json"), ns.join("daemon.sock"), ns.join("old-cas-marker"));
        let (port, log) = (free_port(), home.join("leader.err"));
        let mut leader = spawn_fixture_exe(|| managed_serve(&exe, &home, &ns, "tok-live", "gen-live", port, &log)).unwrap();
        let url = format!("http://127.0.0.1:{port}");
        remember_daemon_socket(&url, &state);
        let identity = DaemonIdentity {
            pid: leader.id(),
            generation: "gen-live".into(),
            store: canonical_record_path(&home).ok(),
            exe_stamp: stamp,
            build_epoch: crate::TURBO_LEAN_BUILD_EPOCH.to_string(),
        };
        wait_for_mcp_transport_child(&url, "tok-live", &socket, Some(&identity), Some(&mut leader)).unwrap();
        fs::write(&marker, b"old binary cache").unwrap();
        let mut bystander = Command::new("sleep").arg("120").spawn().unwrap();
        let mut stale = read_record(&state);
        stale.exe_mtime_nsec += 1; // another binary's record
        let (fake, spawns) = marker_exe(&home);
        let paths = (fake, stamp.0, stamp.1, ns.clone(), state.clone());
        let wait = std::time::Duration::from_secs(5);
        // Only this record: the store-wide one still names the leader's genuine identity.
        let env: std::collections::HashMap<String, String> = [("TURBO_LEAN_REQUIRE_UNIX_DAEMON".to_string(), "1".to_string())].into();
        for (case, token, generation, pid) in [
            ("forged token", "forged", "gen-live", leader.id()),
            ("forged token, bystander pid", "forged", "gen-live", bystander.id()),
            ("other generation", "tok-live", "gen-other", bystander.id()),
        ] {
            let forged = LocalZygoteDaemonInfo { auth_token: token.into(), generation: generation.into(), pid, ..stale.clone() };
            fs::write(&state, serde_json::to_vec(&forged).unwrap()).unwrap();
            // Unauthenticated: fail closed, or (once the leader restored its record) adopt it.
            let hit = ensure_daemon_for_record(&home, &paths, &env, wait);
            assert!(hit.is_none() || hit == Some((url.clone(), "tok-live".into())), "{case}: {hit:?}");
            assert_eq!(spawn_count(&spawns), 0, "{case}");
            assert!(leader.try_wait().unwrap().is_none(), "{case}: the leader was stopped");
            assert!(bystander.try_wait().unwrap().is_none(), "{case}: the bystander was signalled");
            assert!(marker.exists(), "{case}: the live namespace was purged");
            wait_for_mcp_transport_child(&url, "tok-live", &socket, Some(&identity), Some(&mut leader)).unwrap();
        }
        // The record's own credentials: the leader stops itself, then a replacement starts in
        // the purged namespace (the marker executable exits, so nothing is adopted).
        fs::write(&state, serde_json::to_vec(&stale).unwrap()).unwrap();
        assert_eq!(ensure_daemon_for_record(&home, &paths, &env, wait), None);
        assert!(exit_within(&mut leader, 30).success(), "the authenticated leader stops itself");
        assert_eq!(spawn_count(&spawns), 1);
        assert!(!marker.exists() && !state.exists());
        assert!(bystander.try_wait().unwrap().is_none());
        let _ = bystander.kill();
        let _ = bystander.wait();
        let _ = fs::remove_dir_all(&home);
    }

    /// H-C3c-02: without a leader, retirement still requires the exact generation the client
    /// observed: a successor's publication (before or during the attempt, under leadership) is
    /// never retired; an unchanged unled record is reclaimed with its socket, and the start path
    /// reclaims an unled other-binary namespace before it spawns.
    #[test]
    fn test_unled_stale_record_is_retired_only_for_its_own_generation() {
        let home = daemon_lock_test_home("unled");
        let ns = home.join("staging/zygote_daemon_cas_unled00000000");
        private_dir(&ns);
        let (state, socket) = (ns.join("zygote_daemon.json"), ns.join("daemon.sock"));
        drop(bind_socket(&socket)); // a dead leader's socket
        let epoch = crate::TURBO_LEAN_BUILD_EPOCH;
        let raw1 = String::from_utf8(daemon_record_bytes("127.0.0.1:9", "t1", 0, epoch, "g1")).unwrap();
        fs::write(&state, &raw1).unwrap();
        // A successor published after this client observed generation 1.
        let raw2 = daemon_record_bytes("127.0.0.1:9", "t2", 0, epoch, "g2");
        fs::write(&state, &raw2).unwrap();
        assert!(!retire_daemon_record(&home, &state, Some(&raw1), false).unwrap());
        assert!(!retire_dead_daemon_record(&home, &state, "t1"));
        assert_eq!(fs::read(&state).unwrap(), raw2);
        // A successor leading and publishing concurrently with the attempt.
        let lock = DaemonLeaderLock::for_record(&home, &state).unwrap();
        let successor = lock.acquire(std::time::Duration::ZERO).unwrap().unwrap();
        let raw3 = daemon_record_bytes("127.0.0.1:9", "t3", 0, epoch, "g3");
        std::thread::scope(|s| {
            s.spawn(|| fs::write(&state, &raw3).unwrap());
            assert!(!retire_dead_daemon_record(&home, &state, "t2"));
            assert!(!retire_dead_daemon_record(&home, &state, "t3"));
        });
        assert_eq!(fs::read(&state).unwrap(), raw3);
        assert!(socket.exists());
        drop(successor);
        // Unled and unchanged: reclaimed with its socket.
        assert!(retire_dead_daemon_record(&home, &state, "t3"));
        assert!(!state.exists() && !socket.exists());
        // An unled record of another binary: the start path drops its namespace, then spawns.
        let old = ns.join("old-cas-marker");
        fs::write(&old, b"old binary cache").unwrap();
        fs::write(&state, daemon_record_bytes("127.0.0.1:9", "t4", 1, epoch, "g4")).unwrap();
        let (exe, spawns) = marker_exe(&home);
        let paths = (exe, 0, 0, ns.clone(), state.clone());
        assert_eq!(ensure_daemon_for_record(&home, &paths, &Default::default(), std::time::Duration::from_millis(50)), None);
        assert!(!old.exists() && !state.exists());
        assert_eq!(spawn_count(&spawns), 1);
        let _ = fs::remove_dir_all(&home);
    }

    /// H-C3c-04: relative, `.`/`..` and symlinked spellings of one record and store name one
    /// leader lock and contend for it; distinct staging namespaces stay independent; an
    /// unresolvable `..` is refused rather than guessed.
    #[test]
    fn test_record_identity_is_canonical_across_path_aliases() {
        let home = daemon_lock_test_home("alias");
        let ns = home.join("staging/zygote_daemon_cas_alias0000000");
        private_dir(&ns);
        let state = ns.join("zygote_daemon.json");
        let link = home.with_extension("link");
        std::os::unix::fs::symlink(&home, &link).unwrap();
        let cwd = std::env::current_dir().unwrap();
        let relative = PathBuf::from("../".repeat(cwd.components().count() - 1)).join(state.strip_prefix("/").unwrap());
        let dotted = home.join("staging/./zygote_daemon_cas_alias0000000/../zygote_daemon_cas_alias0000000/zygote_daemon.json");
        let linked = link.join(state.strip_prefix(&home).unwrap());
        let leader = DaemonLeaderLock::for_record(&home, &state).unwrap();
        let _held = leader.acquire(std::time::Duration::ZERO).unwrap().expect("first leader");
        for (store, record) in [(&home, &relative), (&home, &dotted), (&link, &linked), (&link, &state)] {
            let alias = DaemonLeaderLock::for_record(store, record).unwrap();
            assert_eq!(alias.path(), leader.path(), "{} {}", store.display(), record.display());
            assert!(alias.acquire(std::time::Duration::ZERO).unwrap().is_none());
            assert_eq!(alias.probe(), LeaderProbe::Held);
        }
        let other = home.join("other/zygote_daemon_cas_alias0000000/zygote_daemon.json");
        let other_lock = DaemonLeaderLock::for_record(&home, &other).unwrap();
        assert_ne!(other_lock.path(), leader.path());
        assert!(other_lock.acquire(std::time::Duration::ZERO).unwrap().is_some());
        assert!(DaemonLeaderLock::for_record(&home, &home.join("missing/../x/zygote_daemon.json")).is_err());
        let _ = fs::remove_file(&link);
        let _ = fs::remove_dir_all(&home);
    }

    /// H-C3c-04: an executable replaced with the same size and modification time, by rename or
    /// in place, is hashed again (the memo keys on the opened file's identity) and selects
    /// another daemon generation.
    #[test]
    fn test_same_size_binary_replacement_is_a_new_daemon_generation() {
        let dir = daemon_lock_test_home("exe");
        let exe = dir.join("turbo-lean");
        let (a, b, c) = (vec![1u8; 8192], vec![2u8; 8192], vec![3u8; 8192]);
        fs::write(&exe, &a).unwrap();
        let mtime = fs::metadata(&exe).unwrap().modified().unwrap();
        let key_a = daemon_paths_key_for_binary_and_cache(&exe, "tc", None).unwrap();
        assert_eq!(binary_blake3_digest(&exe), Some(*blake3::hash(&a).as_bytes()));
        let next = dir.join("turbo-lean.new");
        fs::write(&next, &b).unwrap();
        fs::File::options().write(true).open(&next).unwrap().set_modified(mtime).unwrap();
        fs::rename(&next, &exe).unwrap();
        assert_eq!(fs::metadata(&exe).unwrap().modified().unwrap(), mtime);
        assert_eq!(binary_blake3_digest(&exe), Some(*blake3::hash(&b).as_bytes()));
        let key_b = daemon_paths_key_for_binary_and_cache(&exe, "tc", None).unwrap();
        assert_ne!(key_a, key_b);
        // In place: only the inode change time moves (past one coarse clock tick).
        std::thread::sleep(std::time::Duration::from_millis(20));
        let mut file = fs::File::options().write(true).open(&exe).unwrap();
        file.write_all(&c).unwrap();
        file.set_modified(mtime).unwrap();
        drop(file);
        assert_eq!(fs::metadata(&exe).unwrap().len(), 8192);
        assert_eq!(binary_blake3_digest(&exe), Some(*blake3::hash(&c).as_bytes()));
        assert_ne!(daemon_paths_key_for_binary_and_cache(&exe, "tc", None).unwrap(), key_b);
        let _ = fs::remove_dir_all(&dir);
    }

    /// H-C3c-04: overlapping generations share `<store>/zygote_daemon.json`; an old generation's
    /// shutdown withdraws only a record that still names it.
    #[test]
    fn test_old_generation_shutdown_keeps_newer_generation_record() {
        let home = daemon_lock_test_home("withdraw");
        let shared = home.join("zygote_daemon.json");
        let newer = daemon_record_bytes("127.0.0.1:9", "t-new", 0, crate::TURBO_LEAN_BUILD_EPOCH, "gen-new");
        fs::write(&shared, &newer).unwrap();
        assert!(!withdraw_daemon_record(&home, Some(&home), &shared, "gen-old").unwrap());
        assert_eq!(fs::read(&shared).unwrap(), newer);
        fs::write(&shared, b"{damaged").unwrap();
        assert!(!withdraw_daemon_record(&home, Some(&home), &shared, "gen-old").unwrap());
        assert!(shared.exists());
        fs::write(&shared, &newer).unwrap();
        assert!(withdraw_daemon_record(&home, Some(&home), &shared, "gen-new").unwrap());
        assert!(!shared.exists());
        let _ = fs::remove_dir_all(&home);
    }

    #[test]
    fn test_daemon_stop_recognizes_the_serve_subcommand_only() {
        for args in [
            b"turbo-lean\0serve\0".as_slice(),
            b"turbo-lean\0--cache-dir\0/tmp/cas\0--json\0serve\0--listen\x00127.0.0.1:9400\0"
                .as_slice(),
        ] {
            assert!(is_serve_command(args));
        }
        for args in [
            b"turbo-lean\0check\0File.lean\0--decl\0serve\0".as_slice(),
            b"turbo-lean\0--cache-dir\0serve\0check\0File.lean\0".as_slice(),
        ] {
            assert!(!is_serve_command(args));
        }
    }

    fn repo_lean_cfg() -> Option<crate::module_builder::ProjectConfig> {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
        dir.join(".lake/packages/lean-sys/LeanSys/Posix.lean")
            .is_file()
            .then(|| crate::module_builder::resolve_project_config(&dir).ok())
            .flatten()
    }

    #[cfg(unix)]
    #[test]
    fn local_eval_cache_tracks_environment_lean_path() -> Result<()> {
        use crate::worktree_test_support::LakeTree;
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tree = LakeTree::new("eval_env_path", &[("P/A.lean", "def value : Nat := 0\n")])?;
        let cfg = crate::module_builder::resolve_project_config(&tree.project)?;
        for (name, value) in [("A", 17), ("B", 29)] {
            let dir = tree.root.join(name);
            fs::create_dir_all(&dir)?;
            fs::write(
                dir.join("Dep.lean"),
                format!("def Dep.value : Nat := {value}\n"),
            )?;
            let out = Command::new(&cfg.lean_bin)
                .current_dir(&dir)
                .args(["-o", "Dep.olean", "Dep.lean"])
                .output()?;
            anyhow::ensure!(
                out.status.success(),
                "{}{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
        }
        let store = TurboStore::open(Some(&tree.root.join("cache")))?;
        // This thread only. The process-wide `TURBO_LEAN_NO_DAEMON` made every other test in the
        // process drop its workers instead of pooling them for as long as this one ran; the
        // per-test-thread `TEST_NO_DAEMON` is the switch `daemon_disabled` reads first, and the
        // other local-eval tests here already use it.
        TEST_NO_DAEMON.with(|c| c.set(true));
        let result = (|| -> Result<()> {
            let source = "import Dep\n#eval Dep.value\n";
            let file = tree.project.join("Eval.lean").to_string_lossy().to_string();
            for (name, expected) in [("A", "17"), ("A", "17"), ("B", "29"), ("B", "29")] {
                let env = std::collections::HashMap::from([(
                    "LEAN_PATH".into(),
                    tree.root.join(name).to_string_lossy().to_string(),
                )]);
                let reply = try_local_zygote_eval_with_args(
                    &store,
                    &env,
                    &cfg.lean_bin,
                    &cfg.toolchain,
                    "",
                    source,
                    Some(&file),
                    60_000,
                    &[],
                )?
                .context("local eval must produce a reply")?;
                assert!(reply.ok && reply.import_ok, "{reply:?}");
                assert_eq!(
                    reply.messages.concat().trim(),
                    expected,
                    "LEAN_PATH={name}: {reply:?}"
                );
            }
            // Replacing an artifact at the same resolved path must also invalidate the reply.
            fs::copy(tree.root.join("A/Dep.olean"), tree.root.join("B/Dep.olean"))?;
            let env = std::collections::HashMap::from([(
                "LEAN_PATH".into(),
                tree.root.join("B").to_string_lossy().to_string(),
            )]);
            let reply = try_local_zygote_eval_with_args(
                &store,
                &env,
                &cfg.lean_bin,
                &cfg.toolchain,
                "",
                source,
                Some(&file),
                60_000,
                &[],
            )?
            .context("replaced import eval")?;
            assert!(reply.ok && reply.import_ok, "{reply:?}");
            assert_eq!(reply.messages.concat().trim(), "17", "{reply:?}");
            Ok(())
        })();
        TEST_NO_DAEMON.with(|c| c.set(false));
        result
    }

    #[test]
    fn local_eval_rejects_invalid_args_before_empty_option_cache_hit() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        // Second lock, same order as every other dual-lock test: the cache file planted below is
        // keyed on the process's current directory and lives in its staging directory, which the
        // policy and staging tests repoint under `BWRAP_TEST_ENV_LOCK`.
        let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir =
            std::env::temp_dir().join(format!("turbo_eval_options_{}", crate::pack::next_tmp_id()));
        let store = TurboStore::open(Some(&dir))?;
        let empty_lp = dir.join("empty_lean_path");
        fs::create_dir_all(&empty_lp)?;
        let empty_lp_str = empty_lp.to_string_lossy().to_string();
        let source = "#eval 17305\n";
        let file_name = dir.join("Cached.lean").to_string_lossy().to_string();
        let cwd = std::env::current_dir()?.to_string_lossy().to_string();
        let (imports_csv, _) = split_shard_for_zygote(source);
        let context = resolve_zygote_context(
            "test",
            &empty_lp_str,
            &std::collections::HashMap::new(),
            Path::new("/no-lean-needed"),
            &imports_csv,
        );
        let filename =
            compute_eval_shm_cache_filename(&context, &file_name, Some(&cwd), source, &[])?;
        let cache_dir = store.fast_staging_dir().join("eval_shm_cache");
        crate::shm_cache::ensure_private_dir_all(&cache_dir)?;
        let path = cache_dir.join(filename);
        let reply = ZygoteEvalReply {
            ok: true,
            import_ok: true,
            scanner_version: ZYGOTE_SCANNER_VERSION,
            replay_version: ZYGOTE_REPLAY_VERSION,
            stdout: "empty-option-cached-reply".into(),
            ..Default::default()
        };
        let bytes = serde_json::to_vec(&reply)?;
        crate::shm_cache::atomic_write_shm(&path, &bytes)?;
        let eval = |args: &[String]| {
            try_local_zygote_eval_with_args(
                &store,
                &std::collections::HashMap::new(),
                Path::new("/no-lean-needed"),
                "test",
                &empty_lp_str,
                source,
                Some(&file_name),
                1000,
                args,
            )
        };
        let cached = eval(&[])?.expect("fixture must hit the empty-option cache");
        assert!(
            cached.ok && cached.env_cache_hit && cached.prefix_cache_hit,
            "expected empty-option cache hit: {cached:?}"
        );
        assert_eq!(cached.stdout, reply.stdout);
        for invalid in ["--plugin=bad.so", "--json", "-q", " -DautoImplicit=false "] {
            let rejected =
                eval(&[invalid.to_string()])?.expect("invalid options return a final rejection");
            assert!(
                !rejected.ok && !rejected.env_cache_hit && !rejected.prefix_cache_hit,
                "invalid argument must not reuse cached reply: {invalid}: {rejected:?}"
            );
            assert!(rejected.errors.join("\n").contains(invalid), "{rejected:?}");
            assert_ne!(rejected.stdout, reply.stdout);
        }
        assert_eq!(fs::read(&path)?, bytes);
        fs::remove_file(path)?;
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn test_pinned_ffi_allow_args_admits_exact_pinned_lean_sys() {
        let Some(cfg) = repo_lean_cfg() else { return };
        let args = pinned_ffi_allow_args(&cfg, &["LeanSys.Posix".to_string()]);
        assert_eq!(args.len(), 8, "{args:?}");
        assert!(args.contains(
            &"--ffi-allow=LeanSys.Posix=LeanSys.Posix.rawWriteAll=leansys_write_all".to_string()
        ));
        assert!(pinned_ffi_allow_args(&cfg, &["TurboLean.Spec".to_string()]).is_empty());
    }

    #[test]
    fn test_project_ffi_allow_args_scopes_to_audited_modules() {
        let args = parse_project_ffi_allow(
            " App.Posix=App.Posix.getpid=app_getpid, Other.M=Other.M.f=f_sym,bad=entry, A=B=C=D ",
            &["App.Posix".to_string()],
        );
        assert_eq!(args, vec!["--ffi-allow=App.Posix=App.Posix.getpid=app_getpid".to_string()]);
    }

    #[test]
    fn test_pinned_ffi_allow_args_rejects_unpinned_or_path_dependency() {
        let Some(cfg) = repo_lean_cfg() else { return };
        let mods = ["LeanSys.Posix".to_string()];
        let mut bad_rev = cfg.clone();
        bad_rev
            .manifest_packages
            .iter_mut()
            .for_each(|p| p.rev = Some("0".repeat(40)));
        assert!(pinned_ffi_allow_args(&bad_rev, &mods).is_empty());
        let mut path_dep = cfg.clone();
        path_dep
            .manifest_packages
            .iter_mut()
            .for_each(|p| p.pkg_type = "path".into());
        assert!(pinned_ffi_allow_args(&path_dep, &mods).is_empty());
        let mut bad_url = cfg.clone();
        bad_url
            .manifest_packages
            .iter_mut()
            .for_each(|p| p.url = Some("https://example.invalid/lean-sys.git".into()));
        assert!(pinned_ffi_allow_args(&bad_url, &mods).is_empty());
        let mut in_tree = cfg.clone();
        in_tree.dep_pkgs.clear();
        assert!(pinned_ffi_allow_args(&in_tree, &mods).is_empty());
    }

    #[test]
    fn test_split_body_into_prefix_and_decl() {
        let body = "namespace PrefixBench\nstructure PairState where\n  x : Nat\n  y : Nat\n\ndef swapPair (s : PairState) : PairState :=\n  { x := s.y, y := s.x }\n\ntheorem cand_good (s : PairState) : swapPair (swapPair s) = s := by\n  cases s\n  rfl\n";
        let (pref, decl, key) = split_body_into_prefix_and_decl(body).expect("should split");
        assert!(pref.contains("structure PairState"));
        assert!(pref.contains("def swapPair"));
        assert!(!pref.contains("theorem cand_good"));
        assert!(decl.trim_start().starts_with("theorem cand_good"));
        assert_eq!(decl.chars().take_while(|&c| c == '\n').count(), 8);
        assert_eq!(key.len(), 16);
    }

    fn open_test_zygote_env(
        tag: &str,
    ) -> Option<(
        PathBuf,
        TurboStore,
        std::collections::HashMap<String, String>,
        PathBuf,
    )> {
        let tmp_dir = std::env::temp_dir().join(format!("turbo_zygote_{}_{}", tag, next_tmp_id()));
        let _ = fs::create_dir_all(&tmp_dir);
        let store = TurboStore::open(Some(&tmp_dir)).expect("open store");
        let (mut env_vars, lean_bin) =
            crate::pack::resolve_server_lean_env_and_bin(&store, "leanprover/lean4:v4.36.0", "")
                .unwrap();
        env_vars.insert(
            "LEAN_PATH".to_string(),
            tmp_dir.to_string_lossy().to_string(),
        );
        if !lean_bin.exists() && Command::new(&lean_bin).arg("--version").output().is_err() {
            let _ = fs::remove_dir_all(&tmp_dir);
            return None;
        }
        // Fixture setup compiles the worker before any request's deadline begins.
        ensure_zygote_binary(&store, &lean_bin, &env_vars).expect("prepare test worker");
        Some((tmp_dir, store, env_vars, lean_bin))
    }

    #[test]
    fn test_zygote_prefix_checkpoint_instant_rollback() {
        // The pool can reuse a worker for the same import closure across tests.
        // Start fresh so its 256-request retirement cannot split this sequence.
        #[cfg(unix)]
        if run_in_isolated_child(
            "test_zygote_prefix_checkpoint_instant_rollback",
            "TURBO_LEAN_TEST_PREFIX_ROLLBACK_CHILD",
        ) {
            return;
        }
        let Some((tmp_dir, store, env_vars, lean_bin)) = open_test_zygote_env("test") else {
            return;
        };
        let toolchain = "leanprover/lean4:v4.36.0";
        let isolated_lp = tmp_dir.to_string_lossy().to_string();

        let shared_prefix = "namespace PrefixBench\nstructure PairState where\n  x : Nat\n  y : Nat\n  deriving DecidableEq\n\ndef swapPair (s : PairState) : PairState :=\n  { x := s.y, y := s.x }\n\ntheorem swapPair_involutive (s : PairState) : swapPair (swapPair s) = s := by\n  cases s\n  rfl\n";
        let run_pool = |shard: &str| {
            eval_with_zygote_pool(
                &store,
                toolchain,
                &isolated_lp,
                &env_vars,
                &lean_bin,
                shard,
                false,
            )
            .unwrap()
        };

        let rep_bad = run_pool(&format!(
            "{}\ntheorem cand_bad (s : PairState) : swapPair s = s := rfl\n",
            shared_prefix
        ));
        assert!(rep_bad.import_ok && !rep_bad.ok && !rep_bad.errors.is_empty());
        let joined_bad_errs = rep_bad.errors.join("\n");
        assert!(
            joined_bad_errs.contains("<zygote-decl>:14:"),
            "Expected line 14 in error: {}",
            joined_bad_errs
        );

        let max_elab_us: u64 = if cfg!(debug_assertions) {
            100_000
        } else {
            25_000
        };
        for decl in [
            "theorem cand_good1 (s : PairState) : swapPair (swapPair s) = s := by\n  cases s\n  rfl\n",
            "theorem cand_good2 (s : PairState) : swapPair (swapPair s) = s := swapPair_involutive s\n",
            "theorem cand_good_fresh (s : PairState) : (swapPair s).x = s.y := by\n  cases s\n  rfl\n",
        ] {
            let rep = run_pool(&format!("{}\n{}", shared_prefix, decl));
            assert!(rep.ok && rep.env_cache_hit && rep.prefix_cache_hit && rep.prefix_us == 0 && rep.elab_us < max_elab_us, "{:?}", rep);
            if decl.contains("cand_good_fresh") {
                assert!(rep.elab_us < rep_bad.prefix_us);
            }
        }
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_zygote_kernel_gate_rejects_macro_hidden_sorry() {
        let Some((tmp_dir, store, env_vars, lean_bin)) = open_test_zygote_env("kgate_test") else {
            return;
        };
        let toolchain = "leanprover/lean4:v4.36.0";

        let prefix_src = "theorem prior_lem : True := sorry\n";
        let sneaky_shard = format!("{}\nmacro \"stealth_sorry\" : tactic => `(tactic| sorry)\ntheorem sneaky_thm : 1 = 2 := by stealth_sorry\n", prefix_src);
        let rep_sneaky = eval_with_zygote_pool(
            &store,
            toolchain,
            "",
            &env_vars,
            &lean_bin,
            &sneaky_shard,
            false,
        )
        .unwrap();
        assert!(!rep_sneaky.ok);
        let joined_errs = rep_sneaky.errors.join("\n");
        assert!(joined_errs.contains("KernelGate") || joined_errs.contains("sorry"));

        let clean_shard = format!("{}\ntheorem clean_thm : True := prior_lem\n", prefix_src);
        let rep_clean = eval_with_zygote_pool(
            &store,
            toolchain,
            "",
            &env_vars,
            &lean_bin,
            &clean_shard,
            false,
        )
        .unwrap();
        assert!(rep_clean.ok && rep_clean.kernel_gate_active);
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_zygote_kernel_gate_applies_axiom_allowlist() {
        let shard = "theorem nd : 2 ^ 3 = 8 := by native_decide\n";
        for (allow, expect_ok) in [("", false), ("Foo.*, *._native.native_decide.ax_*", true)] {
            let Some((tmp_dir, store, mut env_vars, lean_bin)) = open_test_zygote_env("axpol")
            else {
                return;
            };
            env_vars.insert(
                crate::splitter::ALLOWED_AXIOMS_ENV.to_string(),
                allow.to_string(),
            );
            let toolchain = "leanprover/lean4:v4.36.0";
            let rep =
                eval_with_zygote_pool(&store, toolchain, "", &env_vars, &lean_bin, shard, false)
                    .unwrap();
            assert_eq!(rep.ok, expect_ok, "allow={:?}: {:?}", allow, rep.errors);
            assert!(
                expect_ok
                    || rep
                        .errors
                        .join("\n")
                        .contains("nd._native.native_decide.ax_")
            );
            let _ = fs::remove_dir_all(&tmp_dir);
        }
    }

    #[test]
    fn test_zygote_bv_decide_finds_toolchain_cadical() {
        let Some((tmp_dir, store, env_vars, lean_bin)) = open_test_zygote_env("cadical") else {
            return;
        };
        let shard = "import Std.Tactic.BVDecide\ntheorem bv (x y : BitVec 8) : (x &&& y) + (x ||| y) = x + y := by bv_decide\n";
        let rep = eval_with_zygote_pool(
            &store,
            "leanprover/lean4:v4.36.0",
            "",
            &env_vars,
            &lean_bin,
            shard,
            false,
        )
        .unwrap();
        // The SAT call succeeds (the default kernel gate then rejects the `bv_decide` axiom).
        let errs = rep.errors.join("\n");
        assert!(
            !errs.contains("cadical") && errs.contains("bv._native.bv_decide.ax_"),
            "{}",
            errs
        );
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    pub(crate) static LNC_TEST_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

    #[test]
    fn test_lean_native_core_persistent_worker_sub_millisecond_rpc() {
        let _lnc_guards = crate::zygote::lock_lean_native_test_env();
        let has_external_core =
            crate::zygote::resolve_optional_lean_native_core_bin().is_some();
        let warmup = query_lean_native_core_worker("ping", None).unwrap();
        if has_external_core {
            assert_eq!(
                (warmup["ok"].as_bool(), warmup["result"]["status"].as_str()),
                (Some(true), Some("pong"))
            );
        } else {
            assert_eq!(warmup["result"]["lean_native_certified"].as_bool(), Some(false));
            assert_eq!(warmup["result"]["reason"].as_str(), Some("lean_native_unavailable"));
        }
        let _ = query_lean_native_core_worker("validate-tv", Some(r#"{"canonical_benchmark":true}"#));
        let _ = query_lean_native_core_worker("verify-certs", Some(r#"{"canonical_benchmark":true}"#));
        let _ = query_lean_native_core_worker("eval-cex", None);

        let methods: [(&str, Option<&str>); 4] = [
            ("ping", None),
            ("validate-tv", Some(r#"{"canonical_benchmark":true}"#)),
            ("verify-certs", Some(r#"{"canonical_benchmark":true}"#)),
            ("eval-cex", None),
        ];
        let t0 = std::time::Instant::now();
        for idx in 0..20 {
            let (method, extra) = methods[idx % methods.len()];
            let resp = query_lean_native_core_worker(method, extra).unwrap();
            assert_eq!(resp["ok"].as_bool(), Some(true));
            let result = &resp["result"];
            match method {
                "ping" => {
                    if has_external_core {
                        assert_eq!(result["status"].as_str(), Some("pong"));
                        assert_eq!(result["lean_native_certified"].as_bool(), Some(true));
                    } else {
                        assert_eq!(result["lean_native_certified"].as_bool(), Some(false));
                        assert_eq!(result["reason"].as_str(), Some("lean_native_unavailable"));
                    }
                }
                "validate-tv" => {
                    if has_external_core {
                        assert_eq!(
                            (
                                result["allPassed"].as_bool(),
                                result["passedDecls"].as_u64()
                            ),
                            (Some(true), Some(8))
                        );
                        assert_eq!(result["lean_native_certified"].as_bool(), Some(true));
                        assert!(result["lean_native_core_bin_digest"].as_str().is_some());
                    } else {
                        assert_eq!(result["allPassed"].as_bool(), Some(false));
                        assert_eq!(result["lean_native_certified"].as_bool(), Some(false));
                        assert_eq!(result["reason"].as_str(), Some("lean_native_unavailable"));
                    }
                }
                "verify-certs" => {
                    if has_external_core {
                        assert_eq!(result["verified"].as_bool(), Some(true));
                        assert_eq!(result["lean_native_certified"].as_bool(), Some(true));
                        assert!(result["lean_native_core_bin_digest"].as_str().is_some());
                    } else {
                        assert_eq!(result["verified"].as_bool(), Some(false));
                        assert_eq!(result["lean_native_certified"].as_bool(), Some(false));
                        assert_eq!(result["reason"].as_str(), Some("lean_native_unavailable"));
                        assert_eq!(
                            result["overallAssurance"].as_str(),
                            Some("FallbackUnverified")
                        );
                    }
                }
                "eval-cex" => {
                    assert_eq!(result["certified"].as_bool(), Some(false));
                    assert_eq!(
                        result["overallAssurance"].as_str(),
                        Some("FallbackUnverified")
                    );
                    assert_eq!(result["certification"].as_str(), Some("unavailable"));
                    assert_eq!(result["falsePositives"].as_u64(), Some(1));
                }
                _ => unreachable!(),
            }
        }
        assert!(t0.elapsed().as_secs_f64() * 1000.0 / 20.0 < 5.0);

        let raw_pair =
            query_lean_native_core_worker("eval-cex", Some(r#"{"lhs":"0x1","rhs":"0x0"}"#))
                .unwrap();
        assert_eq!(raw_pair["result"]["certified"].as_bool(), Some(false));
        assert_eq!(raw_pair["result"]["falsePositives"].as_u64(), Some(1));
        assert_eq!(
            raw_pair["result"]["certification"].as_str(),
            Some("unavailable")
        );
        assert_eq!(
            raw_pair["result"]["reason"].as_str(),
            Some("statement_required")
        );
        let equal = query_lean_native_core_worker("eval-cex", Some(r#"{"lhs":"0x1","rhs":"0x1"}"#))
            .unwrap();
        assert_eq!(equal["result"]["certified"].as_bool(), Some(false));
        assert_eq!(equal["result"]["reason"].as_str(), Some("lhs_eq_rhs"));
        let garbage =
            query_lean_native_core_worker("eval-cex", Some(r#"{"lhs":"garbage","rhs":"0x0"}"#))
                .unwrap();
        assert_eq!(garbage["result"]["certified"].as_bool(), Some(false));
        assert_eq!(garbage["result"]["falsePositives"].as_u64(), Some(1));
        assert_eq!(
            garbage["result"]["reason"].as_str(),
            Some("missing_witness")
        );

        let bogus_extra = serde_json::json!({
            "decl": "good_u64_refl",
            "stmt_src": "theorem good_u64_refl (a : UInt64) : a = a := by rfl",
            "bindings": [["a", "0"]],
            "lhs": "0",
            "rhs": "1",
        })
        .to_string();
        let uncertified = query_lean_native_core_worker("eval-cex", Some(&bogus_extra)).unwrap();
        assert_eq!(uncertified["result"]["certified"], false);
        assert_eq!(
            uncertified["result"]["overallAssurance"],
            "FallbackUnverified"
        );
        assert_eq!(uncertified["result"]["falsePositives"], 1);

        if crate::lake_build::resolve_lean_bin(Path::new(".")).is_ok() {
            let genuine_extra = serde_json::json!({
                "decl": "bad_u64_add",
                "stmt_src": "theorem bad_u64_add (a : UInt64) : a + 1 = a := by sorry",
                "bindings": [["a", "0"]],
                "lhs": "1",
                "rhs": "0",
            })
            .to_string();
            let certified =
                query_lean_native_core_worker("eval-cex", Some(&genuine_extra)).unwrap();
            if has_external_core {
                assert_eq!(certified["result"]["certified"], true);
                assert_eq!(certified["result"]["lean_native_certified"], true);
                assert_eq!(
                    certified["result"]["overallAssurance"],
                    "VerifiedKernelProof"
                );
                assert_eq!(certified["result"]["certification"], "lean_kernel");
                assert_eq!(certified["result"]["falsePositives"], 0);
                assert!(certified["result"]["lean_native_core_bin_digest"]
                    .as_str()
                    .is_some());
            } else {
                assert_eq!(certified["result"]["certified"], false);
                assert_eq!(certified["result"]["lean_native_certified"], false);
                assert_eq!(
                    certified["result"]["overallAssurance"],
                    "FallbackUnverified"
                );
                assert_eq!(certified["result"]["reason"], "lean_native_unavailable");
                assert!(certified["result"]["lean_native_core_bin_digest"].is_null());
            }
        }
        if has_external_core {
            // Even against older installed `lean-native-core` binaries that previously fell back
            // to canonical on invalid wire, strict Rust pre-validation must reject malformed wires
            // across both root and `params` before hitting the external binary.
            for payload in [
                r#"{"wire":"LNIR_WIRE_V1|malformed"}"#,
                r#"{"params":{"wire":"LNIR_WIRE_V1|malformed"}}"#,
            ] {
                let bad = query_lean_native_core_worker("validate-tv", Some(payload)).unwrap();
                assert_eq!(bad["ok"].as_bool(), Some(false), "{payload}: {bad}");
                assert_eq!(
                    bad["result"]["reason"].as_str(),
                    Some("invalid_lnir_wire"),
                    "{payload}: {bad}"
                );
                assert_eq!(
                    bad["result"]["lean_native_certified"].as_bool(),
                    Some(false),
                    "{payload}: {bad}"
                );
            }

            // Regression test against real `/usr/local/bin/lean-native-core`:
            // (a) True theorem `good_refl (a : UInt64) : a = a` sent via `decl_wire` must NEVER
            //     certify a counterexample even if an older binary ignores `decl_wire` and falls
            //     back to `evm_constrained_buggy_prop` (post-RPC `declName` provenance catches it).
            let good_refl_wire = crate::fast_check::lower_decl_to_lnir_wire(
                "good_refl",
                &[("a".to_string(), "UInt64".to_string())],
                "a",
                "a",
            );
            let good_refl_req = serde_json::json!({
                "decl_wire": good_refl_wire,
                "a": "0",
            })
            .to_string();
            let good_refl_resp =
                query_lean_native_core_worker("eval-cex", Some(&good_refl_req)).unwrap();
            assert_eq!(
                good_refl_resp["result"]["certified"].as_bool(),
                Some(false),
                "true theorem `good_refl` must never certify a counterexample: {good_refl_resp}"
            );
            assert_eq!(
                good_refl_resp["result"]["lean_native_certified"].as_bool(),
                Some(false),
                "{good_refl_resp}"
            );
            assert_eq!(
                good_refl_resp["result"]["overallAssurance"].as_str(),
                Some("FallbackUnverified"),
                "{good_refl_resp}"
            );

            // (b) True theorem explicitly named `evm_constrained_buggy_prop (a : UInt64) : a = a`
            //     sent via `decl_wire` against real `/usr/local/bin/lean-native-core` (`v0.5.0`):
            //     `v0.5.0` ignores `decl_wire` and evaluates built-in `evm_constrained_buggy_prop`
            //     WITHOUT `"certification": "evalCode"`. Provenance binding MUST reject it
            //     fail-closed with `worker_decl_mismatch` (`certified: false`, `falsePositives: 1`).
            let collide_decl_wire = crate::fast_check::lower_decl_to_lnir_wire(
                "evm_constrained_buggy_prop",
                &[("a".to_string(), "UInt64".to_string())],
                "a",
                "a",
            );
            let collide_req = serde_json::json!({
                "decl_wire": collide_decl_wire,
                "a": "0",
            })
            .to_string();
            let collide_resp =
                query_lean_native_core_worker("eval-cex", Some(&collide_req)).unwrap();
            assert_eq!(
                collide_resp["result"]["certified"].as_bool(),
                Some(false),
                "true theorem colliding with built-in name must never certify: {collide_resp}"
            );
            assert_eq!(
                collide_resp["result"]["lean_native_certified"].as_bool(),
                Some(false),
                "{collide_resp}"
            );
            assert_eq!(
                collide_resp["result"]["overallAssurance"].as_str(),
                Some("FallbackUnverified"),
                "{collide_resp}"
            );
            assert!(
                collide_resp["result"]["falsePositives"].as_u64().unwrap_or(0) >= 1,
                "{collide_resp}"
            );

            // (c) Short aliases on `decl_wire` / `declWire` MUST fail closed (`malformed_lnir_wire`).
            for alias_req in [
                r#"{"decl_wire":"canonical"}"#,
                r#"{"declWire":"fastcheck"}"#,
                r#"{"params":{"decl_wire":"LeanNative.Benchmarks.Canonical"}}"#,
            ] {
                let rej = query_lean_native_core_worker("eval-cex", Some(alias_req)).unwrap();
                assert_eq!(rej["ok"].as_bool(), Some(false), "{alias_req}: {rej}");
                assert_eq!(
                    rej["error"].as_str(),
                    Some("malformed_lnir_wire"),
                    "{alias_req}: {rej}"
                );
            }

            // (d) JSON-wrapped `{"wire": good_refl_wire}` sent to `validate-tv` must unwrap to
            //     `LNIR_WIRE_V1|...`, tag `<mod>` with a cryptographic nonce, bind `moduleName` +
            //     `declResults`, and strip the nonce so callers observe `"TurboLean.FastCheck.LNIR"`.
            let wrapped_wire_req = serde_json::json!({
                "wire": serde_json::json!({ "wire": good_refl_wire }).to_string(),
            })
            .to_string();
            let tv_custom =
                query_lean_native_core_worker("validate-tv", Some(&wrapped_wire_req)).unwrap();
            if tv_custom["ok"].as_bool() == Some(true) {
                assert_eq!(
                    tv_custom["result"]["moduleName"].as_str(),
                    Some("TurboLean.FastCheck.LNIR"),
                    "custom wire response must strip nonce and return original moduleName: {tv_custom}"
                );
            } else {
                assert_eq!(
                    tv_custom["error"].as_str(),
                    Some("worker_module_mismatch"),
                    "{tv_custom}"
                );
                assert_eq!(
                    tv_custom["result"]["lean_native_certified"].as_bool(),
                    Some(false)
                );
            }

            // (e) Custom `LNIR_WIRE_V1` whose `moduleName` is `"LeanNative.Benchmarks.Canonical"`
            //     and uses post-0.5.0 tokens (`A_L4` / `B_eor3`) causes `v0.5.0` to silently fall
            //     back to built-in `Canonical`. Nonce tagging MUST catch this on BOTH
            //     `verify-certs` and `validate-tv` with `worker_module_mismatch`!
            let canon_mod_hex = "4c65616e4e61746976652e42656e63686d61726b732e43616e6f6e6963616c";
            let d_hex = "6d795f6465636c"; // "my_decl"
            let canon_a_l4_wire = format!(
                "LNIR_WIRE_V1|{canon_mod_hex}|1|D_decl|{d_hex}|A_L4|1|1|0|61|0|T_i64|T_i1|\
                 C_let|1|T_i64|E_scalar|S_bin|B_eor3|S_var|0|S_var|0|\
                 C_let|2|T_i1|E_scalar|S_bin|B_eq|S_var|1|S_var|0|C_ret|2"
            );
            let canon_a_l4_req = serde_json::json!({ "wire": canon_a_l4_wire }).to_string();
            for method in ["verify-certs", "validate-tv"] {
                let r = query_lean_native_core_worker(method, Some(&canon_a_l4_req)).unwrap();
                if r["ok"].as_bool() == Some(true) {
                    // Only acceptable if a future worker genuinely verified our 1-decl module
                    // (nonce matched AND totalDecls == 1).
                    assert_eq!(
                        r["result"]["moduleName"].as_str(),
                        Some("LeanNative.Benchmarks.Canonical"),
                        "{method}: {r}"
                    );
                    if let Some(td) = r["result"]["totalDecls"].as_u64() {
                        assert_eq!(td, 1, "{method}: {r}");
                    }
                } else {
                    assert_eq!(
                        r["error"].as_str(),
                        Some("worker_module_mismatch"),
                        "{method}: {r}"
                    );
                    assert_eq!(r["result"]["lean_native_certified"].as_bool(), Some(false));
                    assert_eq!(
                        r["result"]["overallAssurance"].as_str(),
                        Some("FallbackUnverified")
                    );
                }
            }

            // (f) 8-decl custom `LNIR_WIRE_V1` with post-0.5.0 `A_L4` on `compile-llvm`,
            //     `compile-ptx`, `compile-metal`: `v0.5.0` omits `moduleName` and falls back to
            //     8-decl `Canonical` IR/PTX/Metal. Nonce provenance MUST reject all three!
            let mut eight_decl_tokens = vec![
                "LNIR_WIRE_V1".to_string(),
                canon_mod_hex.to_string(),
                "8".to_string(),
            ];
            for idx in 0..8 {
                let dn = format!("custom_d{idx}");
                let dn_hex: String = dn.bytes().map(|b| format!("{b:02x}")).collect();
                eight_decl_tokens.push(format!(
                    "D_decl|{dn_hex}|A_L4|1|1|0|61|0|T_i64|T_i1|\
                     C_let|1|T_i1|E_scalar|S_bin|B_eq|S_var|0|S_var|0|C_ret|1"
                ));
            }
            let eight_decl_wire = eight_decl_tokens.join("|");
            let eight_decl_req = serde_json::json!({ "wire": eight_decl_wire }).to_string();
            for method in ["compile-llvm", "compile-ptx", "compile-metal"] {
                let r = query_lean_native_core_worker(method, Some(&eight_decl_req)).unwrap();
                if r["ok"].as_bool() == Some(false) {
                    assert_eq!(
                        r["error"].as_str(),
                        Some("worker_module_mismatch"),
                        "{method}: {r}"
                    );
                    assert_eq!(r["result"]["lean_native_certified"].as_bool(), Some(false));
                } else {
                    // Only possible if a newer worker genuinely compiled our 8 custom decls.
                    assert_eq!(r["result"]["decls"].as_u64(), Some(8), "{method}: {r}");
                    if method == "compile-llvm" {
                        let ir = r["result"]["ir"].as_str().unwrap_or("");
                        assert!(ir.contains("custom_d0") && !ir.contains("collatz_steps"));
                    }
                }
            }
        }
    }

    #[test]
    fn test_measure_process_rss_mb_and_budget_detection() {
        let mut min_elapsed_us = u128::MAX;
        let mut rss_mb = 0;
        for _ in 0..3 {
            let t0 = std::time::Instant::now();
            rss_mb = measure_process_rss_mb(std::process::id());
            min_elapsed_us = min_elapsed_us.min(t0.elapsed().as_micros());
        }
        assert!((1..65_536).contains(&rss_mb));
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        assert!(min_elapsed_us < 50_000);
        let gov = crate::shm_cache::MemoryBudgetGovernor::detect();
        assert!(gov.budget_mb >= 1 && gov.worker_rss_limit_mb() >= 512);
    }

    #[test]
    fn test_zygote_multiple_import_sets_in_same_worker() {
        // This test asserts that one worker keeps two import sets across four requests
        // (`env_cache_hit`). The machine-wide zygote registry in the staging directory
        // (`govern_machine_wide_zygote_rss`) terminates least recently used workers that have been
        // idle for 15 s once more than `max_zygote_processes` are alive (8 to 16 by default) or the
        // RSS budget is spent, so with many tests running at once this worker can be gone between
        // two requests. The body runs alone, in its own process with its own staging directory.
        #[cfg(unix)]
        if run_in_isolated_child(
            "test_zygote_multiple_import_sets_in_same_worker",
            "TURBO_LEAN_TEST_MULTI_IMPORT_CHILD",
        ) {
            return;
        }
        let Some((tmp_dir, store, env_vars, lean_bin)) = open_test_zygote_env("multi_imp") else {
            return;
        };
        let toolchain = "leanprover/lean4:v4.36.0";

        let rep1 = eval_with_zygote_pool_opts(
            &store,
            toolchain,
            "",
            &env_vars,
            &lean_bin,
            "import Init\ntheorem multi_imp_1 : 1 + 1 = 2 := rfl\n",
            false,
            false,
            None,
            None,
        )
        .unwrap();
        assert!(rep1.ok && rep1.import_ok);

        let rep2 = eval_with_zygote_pool_opts(
            &store,
            toolchain,
            "",
            &env_vars,
            &lean_bin,
            "import Lean\ntheorem multi_imp_lean : 1 = 1 := rfl\n",
            false,
            false,
            None,
            None,
        )
        .unwrap();
        assert!(rep2.ok && rep2.import_ok);

        let rep3 = eval_with_zygote_pool_opts(
            &store,
            toolchain,
            "",
            &env_vars,
            &lean_bin,
            "import Init\ntheorem multi_imp_2 : 2 + 2 = 4 := rfl\n",
            false,
            false,
            None,
            None,
        )
        .unwrap();
        assert!(rep3.ok && rep3.env_cache_hit);
        let rep4 = eval_with_zygote_pool_opts(
            &store,
            toolchain,
            "",
            &env_vars,
            &lean_bin,
            "import Lean\ntheorem multi_imp_lean_2 : 2 = 2 := rfl\n",
            false,
            false,
            None,
            None,
        )
        .unwrap();
        assert!(rep4.ok && rep4.env_cache_hit);
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_zygote_eval_mode_preserves_info_messages_and_sorry_strings() {
        let Some((tmp_dir, store, env_vars, lean_bin)) = open_test_zygote_env("eval_info") else {
            return;
        };
        let toolchain = "leanprover/lean4:v4.36.0";

        let harness = "import Lean\nopen Lean Elab Command in\nrun_cmd do\n  logInfo \"RSGB_RESULT {\\\"name\\\":\\\"foo\\\",\\\"note\\\":\\\"sorry\\\"}\"\n#eval (40 + 2)\n";
        let rep = eval_with_zygote_pool_opts(
            &store,
            toolchain,
            "",
            &env_vars,
            &lean_bin,
            harness,
            false,
            true,
            Some("rsgb_harness.lean"),
            Some(15_000),
        )
        .unwrap();
        let joined_msgs = rep.messages.join("\n");
        assert!(
            rep.ok
                && rep.heartbeats > 0
                && joined_msgs.contains("RSGB_RESULT {\"name\":\"foo\",\"note\":\"sorry\"}")
                && joined_msgs.contains("42")
        );
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_compiler_failure_preserves_both_diagnostic_streams() {
        use std::os::unix::process::ExitStatusExt;
        let out = std::process::Output {
            status: std::process::ExitStatus::from_raw(256),
            stdout: b"source.lean: error: missing instance".to_vec(),
            stderr: b"compiler stderr".to_vec(),
        };
        let err = compiler_failure(Path::new("source.lean"), &out);
        let text = err.to_string();
        assert!(
            text.contains("source.lean: error: missing instance"),
            "{text}"
        );
        assert!(text.contains("compiler stderr"), "{text}");
    }

    #[test]
    fn test_exhausted_budget_does_not_spawn_fallback() {
        let started = std::time::Instant::now() - std::time::Duration::from_secs(1);
        let remaining = remaining_timeout_ms(Some(100), started);
        assert_eq!(remaining, 0);
        let err = run_lean_command(&mut Command::new("must-not-be-spawned"), Some(remaining))
            .unwrap_err();
        assert!(err.to_string().contains("timed out"), "{err}");

        assert_eq!(audit_timeout_ms(true), 120_000);
        assert_eq!(audit_timeout_ms(false), 300_000);
        let expired_audit = std::time::Instant::now() - std::time::Duration::from_secs(301);
        {
            // An explicit request timeout is charged for the time already spent.
            let _req = McpTimeoutGuard::new(Some(300_000));
            assert_eq!(decl_identity_reader_budget_ms(true, Some(expired_audit)), 0);
            assert_eq!(
                decl_identity_reader_budget_ms(false, Some(expired_audit)),
                0
            );
        }
        {
            // ... counted from the start of the check, even once the Lean phase is marked.
            let _req = McpTimeoutGuard::new(Some(600_000));
            let _phase = LeanPhaseGuard::start();
            assert_eq!(
                decl_identity_reader_budget_ms(true, Some(expired_audit)),
                120_000
            );
            let left = decl_identity_reader_budget_ms(false, Some(expired_audit));
            assert!((290_000..=299_000).contains(&left), "{left}");
            let left = remaining_timeout_ms(None, expired_audit);
            assert!((290_000..=299_000).contains(&left), "{left}");
        }
    }

    /// Without an explicit timeout, each Lean request gets 90 s and each identity reader its audit
    /// budget, all capped by 15 min counted from the Lean-phase mark (after `import_refresh`), so a
    /// long import replay is not charged and a loop of timing-out requests stays bounded.
    #[test]
    fn test_default_lean_phase_budget_bounds_requests_but_not_import_refresh() {
        let _req = McpTimeoutGuard::new(None);
        if invocation_timeout_ms().is_some() {
            return;
        }
        let ago = |ms: u64| {
            std::time::Instant::now().checked_sub(std::time::Duration::from_millis(ms))
        };
        let Some(check_started) = ago(20 * 60 * 1000) else {
            return;
        };

        // A 20 min import refresh before the mark leaves the full per-request budgets.
        {
            let _phase = LeanPhaseGuard::start();
            assert_eq!(remaining_timeout_ms(None, check_started), 90_000);
            assert_eq!(
                decl_identity_reader_budget_ms(false, Some(check_started)),
                300_000
            );
        }
        // Without a mark the cap counts from the start of the check: still bounded.
        assert_eq!(remaining_timeout_ms(None, check_started), 0);
        assert_eq!(decl_identity_reader_budget_ms(false, Some(check_started)), 0);

        // Requests that each time out after their whole budget stop once 15 min are spent.
        let mut spent = 0;
        let mut requests = 0;
        loop {
            let _phase = LeanPhaseGuard::resume(ago(spent));
            let budget = remaining_timeout_ms(None, check_started);
            if budget == 0 {
                let err = run_lean_command(&mut Command::new("must-not-be-spawned"), Some(budget))
                    .unwrap_err();
                assert!(err.to_string().contains("15 min in total"), "{err}");
                break;
            }
            assert!(budget <= 90_000);
            spent += budget;
            requests += 1;
            assert!(requests <= 15, "default cap must stop the loop");
        }
        assert!(
            (DEFAULT_LEAN_PHASE_BUDGET_MS - 1_000..=DEFAULT_LEAN_PHASE_BUDGET_MS).contains(&spent),
            "{spent}"
        );
    }

    #[test]
    fn test_zygote_timeout_kills_infinite_eval_and_recovers() {
        let Some((tmp_dir, store, env_vars, lean_bin)) = open_test_zygote_env("timeout") else {
            return;
        };
        let toolchain = "leanprover/lean4:v4.36.0";

        assert!(
            eval_with_zygote_pool_opts(
                &store,
                toolchain,
                "",
                &env_vars,
                &lean_bin,
                "#eval 1 + 1\n",
                false,
                true,
                Some("warm.lean"),
                Some(10_000)
            )
            .unwrap()
            .ok
        );

        let inf_src = "partial def spinForever (n : Nat) : IO Nat := do\n  IO.sleep 100\n  spinForever (n + 1)\n#eval spinForever 0\n";
        let t0 = std::time::Instant::now();
        let rep_timeout = eval_with_zygote_pool_opts(
            &store,
            toolchain,
            "",
            &env_vars,
            &lean_bin,
            inf_src,
            false,
            true,
            Some("spin.lean"),
            Some(400),
        )
        .unwrap();
        assert!(
            rep_timeout.timed_out
                && !rep_timeout.ok
                && t0.elapsed() < std::time::Duration::from_secs(2)
        );

        let rep_after = eval_with_zygote_pool_opts(
            &store,
            toolchain,
            "",
            &env_vars,
            &lean_bin,
            "#eval (100 + 23)\n",
            false,
            true,
            Some("after.lean"),
            Some(10_000),
        )
        .unwrap();
        assert!(
            rep_after.ok
                && !rep_after.timed_out
                && rep_after.messages.iter().any(|m| m.contains("123"))
        );
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_zygote_olean_digest_changes_when_olean_modified() {
        let tmp_dir =
            std::env::temp_dir().join(format!("turbo_zygote_olean_dig_{}", next_tmp_id()));
        let mod_dir = tmp_dir.join("Foo");
        let _ = fs::create_dir_all(&mod_dir);
        let olean_path = mod_dir.join("Bar.olean");
        fs::write(&olean_path, b"olean-version-1").unwrap();

        let lp = tmp_dir.to_string_lossy().to_string();
        let d1 = compute_imported_oleans_digest("Foo.Bar", &lp);
        assert_eq!(d1, compute_imported_oleans_digest("Foo.Bar", &lp));
        let sp1 = compute_search_path_oleans_digest(&lp);
        assert_eq!(sp1, compute_search_path_oleans_digest(&lp));

        // Same-size overwrite as well as companion creation/modification must invalidate memoized digests.
        fs::write(&olean_path, b"olean-version-2").unwrap();
        let d2 = compute_imported_oleans_digest("Foo.Bar", &lp);
        let sp2 = compute_search_path_oleans_digest(&lp);
        assert_ne!(d1, d2);
        assert_ne!(sp1, sp2);

        let srv_path = PathBuf::from(format!("{}.server", olean_path.display()));
        fs::write(&srv_path, b"server-companion-v1").unwrap();
        let d3 = compute_imported_oleans_digest("Foo.Bar", &lp);
        assert_ne!(d2, d3);

        fs::write(&srv_path, b"server-companion-v2").unwrap();
        let d4 = compute_imported_oleans_digest("Foo.Bar", &lp);
        assert_ne!(d3, d4);

        std::thread::sleep(std::time::Duration::from_millis(65));
        let d4_warm_populate = compute_imported_oleans_digest("Foo.Bar", &lp);
        assert_eq!(d4, d4_warm_populate);
        assert_eq!(d4, compute_imported_oleans_digest("Foo.Bar", &lp));

        fs::write(&olean_path, b"olean-version-3").unwrap();
        let d5 = compute_imported_oleans_digest("Foo.Bar", &lp);
        assert_ne!(d4, d5);

        let _ = fs::remove_dir_all(&tmp_dir);
    }

    /// A warm worker is handed back on the strength of the pool key and `olean_digest`, and the
    /// in-process verified-shard memo is keyed on `olean_digest` too. A `needs`-ed `input_dir` file
    /// is read while a module elaborates and moves no `.olean` byte, so without this component an
    /// edited input left every one of them matching and the worker answered from the old bytes.
    ///
    /// Covers the layouts as well as the contents: the package root is recovered by walking the
    /// search-path entry up to the nearest Lake config, so a package whose `buildDir` is not
    /// `.lake/build` is folded in just the same.
    #[test]
    fn test_zygote_lake_inputs_digest_tracks_declared_input_contents() {
        // Drives the process-global Lake-input memo window, as the tests in `module_builder` do.
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_zygote_lake_inputs_{}_{}",
            std::process::id(),
            next_tmp_id()
        ));
        let lib = tmp_dir.join(".lake/build/lib/lean");
        fs::create_dir_all(&lib).unwrap();
        fs::create_dir_all(tmp_dir.join("Data")).unwrap();
        fs::write(
            tmp_dir.join("lean-toolchain"),
            include_str!("../../../../lean/lean-toolchain"),
        )
        .unwrap();
        let lp = lib.to_string_lossy().to_string();
        // Each read stands for a fresh command, which is what the memo window is scoped to.
        let digest = |path: &str| {
            crate::module_builder::reset_lake_inputs_tag_memo();
            let (d, uncacheable) =
                compute_lean_path_lake_inputs_digest(path, &std::collections::HashMap::new());
            assert!(!uncacheable, "supported Lake input must remain cacheable");
            d
        };
        // No Lake config yet: nothing declared, so nothing is mixed in and every existing
        // project's pool key and `olean_digest` stay byte-identical.
        assert_eq!(digest(&lp), "");

        fs::write(
            tmp_dir.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage demo\ninput_dir smokeSources where\n  path := \"Data\"\n  filter := .extension \"sol\"\n@[default_target]\nlean_lib Smoke where\n  globs := #[.submodules `Smoke]\n  needs := #[smokeSources]\n",
        )
        .unwrap();
        fs::write(tmp_dir.join("Data/a.sol"), "contract A {}").unwrap();
        let d1 = digest(&lp);
        assert!(!d1.is_empty(), "a declared input must reach the worker key");
        assert_eq!(d1, digest(&lp), "stable");

        // A matched edit moves it; an unmatched file does not.
        fs::write(tmp_dir.join("Data/a.sol"), "contract ALongerName {}").unwrap();
        let d2 = digest(&lp);
        assert_ne!(d1, d2, "editing a matched input must retire warm workers");
        fs::write(tmp_dir.join("Data/notes.txt"), "notes").unwrap();
        assert_eq!(d2, digest(&lp));
        // Restoring the bytes restores the digest, so a warm worker is reusable again.
        fs::write(tmp_dir.join("Data/a.sol"), "contract A {}").unwrap();
        assert_eq!(d1, digest(&lp));

        // A custom `buildDir` / `leanLibDir` must contribute the same tag. `buildDir` is a Lake
        // package field, so `<pkg_root>/.lake/build/lib/lean` is only the default layout; counting
        // a fixed four components up from the search path entry left every such package out of
        // `olean_digest`, and a warm worker survived an edit to its inputs.
        let custom_lib = tmp_dir.join("out/lib/lean");
        fs::create_dir_all(&custom_lib).unwrap();
        assert_eq!(
            digest(&custom_lib.to_string_lossy()),
            d1,
            "a custom build directory must resolve to the same package root"
        );
        // So must the package root itself, which is the shallowest entry that can name it.
        assert_eq!(digest(&tmp_dir.to_string_lossy()), d1);

        // A search-path entry with no Lake package above it -- every toolchain entry, for one --
        // still contributes nothing. Nested deeply enough that the ancestor walk cannot reach the
        // shared temp root.
        let other = std::env::temp_dir().join(format!(
            "turbo_zygote_no_lake_{}_{}",
            std::process::id(),
            next_tmp_id()
        ));
        let bare = other.join("a/b/c/d/e/lib/lean");
        fs::create_dir_all(&bare).unwrap();
        assert_eq!(digest(&bare.to_string_lossy()), "");

        // Deeply nested custom `buildDir` (> 8 ancestor levels) must still locate its enclosing
        // package root rather than silently dropping Lake input digests.
        let deep_lib = tmp_dir.join("a/b/c/d/e/f/g/h/i/j/lib/lean");
        fs::create_dir_all(&deep_lib).unwrap();
        assert_eq!(
            digest(&deep_lib.to_string_lossy()),
            d1,
            "deeply nested buildDir (>8 levels) must still resolve package Lake inputs"
        );

        // Even with an empty LEAN_PATH, `TURBO_LEAN_PROJECT_DIR` must surface the caller
        // workspace's Lake input digest to Zygote context resolution.
        crate::module_builder::reset_lake_inputs_tag_memo();
        let mut env_with_proj = std::collections::HashMap::new();
        env_with_proj.insert(
            "TURBO_LEAN_PROJECT_DIR".to_string(),
            tmp_dir.to_string_lossy().to_string(),
        );
        let (d_proj, uncacheable_proj) = compute_lean_path_lake_inputs_digest("", &env_with_proj);
        assert!(!uncacheable_proj);
        assert_eq!(
            d_proj, d1,
            "empty LEAN_PATH with TURBO_LEAN_PROJECT_DIR must still include workspace Lake inputs"
        );

        // Unsupported `filter := .text` or missing `input_file` must mark the Zygote context
        // uncacheable (`lake_inputs_uncacheable == true`) so SHM/pool caches never replay stale
        // verdicts. The unresolved tag itself must be DETERMINISTIC: the daemon pre-resolves its
        // execution identity and compares it against the identity executed a moment later, so a
        // per-call nonce made every `/eval` on such a workspace fail with HTTP 409 `eval
        // execution identity changed` -- repeated resolutions of the same failure must agree.
        fs::write(
            tmp_dir.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage demo\ninput_dir smokeSources where\n  path := \"Data\"\n  filter := .text\n@[default_target]\nlean_lib Smoke where\n  globs := #[.submodules `Smoke]\n  needs := #[smokeSources]\n",
        )
        .unwrap();
        crate::module_builder::reset_lake_inputs_tag_memo();
        let (u1, bad1) = compute_lean_path_lake_inputs_digest("", &env_with_proj);
        crate::module_builder::reset_lake_inputs_tag_memo();
        let (u2, bad2) = compute_lean_path_lake_inputs_digest("", &env_with_proj);
        assert!(
            bad1 && bad2,
            "unsupported filter must mark Zygote context uncacheable"
        );
        assert!(
            !u1.is_empty() && u1 == u2,
            "uncacheable workspaces must resolve a deterministic tag: {u1} vs {u2}"
        );
        let cache_dir = tmp_dir.join("isolated_cache");
        let eval_file = tmp_dir.join("SmokeEval.lean");
        fs::write(&eval_file, "def x : Nat := 1\n").unwrap();
        crate::module_builder::reset_lake_inputs_tag_memo();
        assert!(
            try_stateless_eval_shm_cache(&cache_dir, &eval_file, Some(&tmp_dir), Some(""))
                .is_none(),
            "try_stateless_eval_shm_cache must bail out on unsupported Lake input workspace"
        );

        let _ = fs::remove_dir_all(&other);
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    /// Compile `src` as module `name` under `lib` (`lean -R lib`) and return the `.olean` bytes.
    fn compile_test_olean(lean_bin: &Path, lib: &Path, name: &str, src: &str) -> Vec<u8> {
        let src_path = lib.join(format!("{name}.lean"));
        let out = lib.join(format!("{name}.build.olean"));
        fs::write(&src_path, src).unwrap();
        let env = std::collections::HashMap::from([(
            "LEAN_PATH".to_string(),
            lib.to_string_lossy().into_owned(),
        )]);
        let st = crate::module_builder::verifier_command(lean_bin, &env)
            .unwrap()
            .arg("-R")
            .arg(lib)
            .arg(&src_path)
            .arg("-o")
            .arg(&out)
            .status()
            .unwrap();
        assert!(st.success());
        let bytes = fs::read(&out).unwrap();
        let _ = fs::remove_file(&out);
        bytes
    }

    #[test]
    fn test_worktree_scan_uses_one_stable_observation_and_fails_closed() {
        let tmp_dir = std::env::temp_dir().join(format!("turbo_scan_{}", next_tmp_id()));
        fs::create_dir_all(&tmp_dir).unwrap();
        let store = TurboStore::open(Some(&tmp_dir)).expect("open store");
        let Ok((_env, lean_bin)) =
            crate::pack::resolve_server_lean_env_and_bin(&store, "leanprover/lean4:v4.36.0", "")
        else {
            return;
        };
        if Command::new(&lean_bin).arg("--version").output().is_err() {
            return;
        }
        let wt = fs::canonicalize(&tmp_dir).unwrap();
        let lib = wt.join(".lake/build/lib/lean");
        fs::create_dir_all(&lib).unwrap();
        let a = compile_test_olean(&lean_bin, &lib, "ScanA", "def scanA : Nat := 1\n");
        fs::write(lib.join("ScanA.olean"), &a).unwrap();
        let lp = lib.to_string_lossy().to_string();
        let (mods, _, watched) =
            scan_worktree_modules_and_sources(&wt, &lp, None, &[wt.clone()]).expect("stable scan");
        let m = &mods["ScanA"];
        // The module hash is the BLAKE3 of the primary `.olean` bytes (never an entry-description
        // fallback) and the watched stat is the same object.
        assert_eq!(m.olean_hash, blake3::hash(&a).to_hex().to_string());
        let w = watched.iter().find(|w| w.path == lib.join("ScanA.olean")).expect("watched");
        use std::os::unix::fs::MetadataExt;
        assert_eq!(w.ino, fs::metadata(lib.join("ScanA.olean")).unwrap().ino());
        // An unparseable artifact is not a module with an empty import list: the scan fails closed.
        fs::write(lib.join("Broken.olean"), b"not an olean").unwrap();
        let Err(err) = scan_worktree_modules_and_sources(&wt, &lp, None, &[wt.clone()]) else {
            panic!("an unparseable `.olean` must fail the scan closed");
        };
        assert!(format!("{err:#}").contains("Broken"), "{err:#}");
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    /// H-C4b: after a restart (empty process memo and index state, same store), the worktree
    /// scan gets each `.olean`'s hash and parsed imports from the persistent digest index
    /// without reading a byte, and observes exactly what the first scan did.
    #[test]
    fn test_worktree_scan_reuses_persistent_digest_index_after_restart() {
        let tmp_dir = std::env::temp_dir().join(format!("turbo_scan_ix_{}", next_tmp_id()));
        let ix_root = std::env::temp_dir().join(format!("turbo_scan_ix_store_{}", next_tmp_id()));
        fs::create_dir_all(&tmp_dir).unwrap();
        fs::create_dir_all(&ix_root).unwrap();
        let store = TurboStore::open(Some(&tmp_dir)).expect("open store");
        let Ok((_env, lean_bin)) =
            crate::pack::resolve_server_lean_env_and_bin(&store, "leanprover/lean4:v4.36.0", "")
        else {
            return;
        };
        if Command::new(&lean_bin).arg("--version").output().is_err() {
            return;
        }
        let wt = fs::canonicalize(&tmp_dir).unwrap();
        let lib = wt.join(".lake/build/lib/lean");
        fs::create_dir_all(&lib).unwrap();
        let a = compile_test_olean(&lean_bin, &lib, "ScanIx", "def scanIx : Nat := 1\n");
        fs::write(lib.join("ScanIx.olean"), &a).unwrap();
        std::thread::sleep(std::time::Duration::from_millis(2_100));
        let lp = lib.to_string_lossy().to_string();
        let reads = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let r = std::sync::Arc::clone(&reads);
        digest_test_hooks::set("file_digest_after_stat", move || {
            r.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        });
        TEST_DEFAULT_INDEX_ROOT.with(|c| c.replace(Some(ix_root.clone())));
        let scan = || scan_worktree_modules_and_sources(&wt, &lp, None, &[wt.clone()]).expect("stable scan").0;
        let first = scan();
        let after_first = reads.load(std::sync::atomic::Ordering::SeqCst);
        assert!(after_first >= 1);
        forget_process_state_for_test(&ix_root, &wt);
        let second = scan();
        TEST_DEFAULT_INDEX_ROOT.with(|c| c.replace(None));
        digest_test_hooks::clear();
        assert_eq!(reads.load(std::sync::atomic::Ordering::SeqCst), after_first, "restart re-read the closure");
        let m = (&first["ScanIx"], &second["ScanIx"]);
        assert_eq!(m.0.olean_hash, blake3::hash(&a).to_hex().to_string());
        assert_eq!((&m.0.olean_hash, &m.0.deps, &m.0.import_specs), (&m.1.olean_hash, &m.1.deps, &m.1.import_specs));
        assert!(!m.1.deps.is_empty(), "parsed imports must round-trip through the index");
        forget_process_state_for_test(&ix_root, &wt);
        let _ = fs::remove_dir_all(&tmp_dir);
        let _ = fs::remove_dir_all(&ix_root);
    }

    #[test]
    fn test_cow_cone_digest_binds_transitive_import_bytes() {
        let tmp_dir = std::env::temp_dir().join(format!("turbo_cone_{}", next_tmp_id()));
        fs::create_dir_all(&tmp_dir).unwrap();
        let store = TurboStore::open(Some(&tmp_dir)).expect("open store");
        let Ok((_env, lean_bin)) =
            crate::pack::resolve_server_lean_env_and_bin(&store, "leanprover/lean4:v4.36.0", "")
        else {
            return;
        };
        if Command::new(&lean_bin).arg("--version").output().is_err() {
            return;
        }
        let lib = tmp_dir.join("lib");
        fs::create_dir_all(&lib).unwrap();
        let put = |name: &str, src: &str| {
            let bytes = compile_test_olean(&lean_bin, &lib, name, src);
            fs::write(lib.join(format!("{name}.olean")), &bytes).unwrap();
            bytes
        };
        let a1 = put("ConeA", "def coneA : Nat := 1\n");
        put("ConeB", "import ConeA\ndef coneB : Nat := coneA\n");
        put(
            "ConeC",
            "import ConeB\ntheorem coneC : coneB = coneB := rfl\n",
        );
        put("ConeD", "def coneD : Nat := 4\n");
        let a2 = compile_test_olean(&lean_bin, &lib, "ConeA", "def coneA : Nat := 2\n");
        assert_ne!(a1, a2);
        let lp = lib.to_string_lossy().to_string();

        let s1 = ClosureSnapshot::take("ConeC,ConeD", &lp, None);
        assert!(s1.complete);
        let d1 = snapshot_cone_digests(&s1);
        for m in ["ConeA", "ConeB", "ConeC", "ConeD"] {
            assert!(d1.contains_key(m), "missing cone digest for {m}: {d1:?}");
        }
        assert!(!d1.keys().any(|m| m == "Init" || m.starts_with("Init.")));
        assert_eq!(
            d1,
            snapshot_cone_digests(&s1),
            "cone digests are deterministic"
        );

        // Swap only `ConeA`'s bytes: `ConeB`/`ConeC` keep identical own bytes (a stale `.olean`
        // that may no longer typecheck), yet their cone digests must change; `ConeD` must not.
        fs::write(lib.join("ConeA.olean"), &a2).unwrap();
        let s2 = ClosureSnapshot::take("ConeC,ConeD", &lp, None);
        assert!(s2.complete);
        let d2 = snapshot_cone_digests(&s2);
        assert_eq!(
            snapshot_module_artifact_set_digest(&s1, "ConeB"),
            snapshot_module_artifact_set_digest(&s2, "ConeB"),
        );
        for m in ["ConeA", "ConeB", "ConeC"] {
            assert_ne!(
                d1[m], d2[m],
                "{m}'s cone digest must bind its imports' bytes"
            );
        }
        assert_eq!(d1["ConeD"], d2["ConeD"]);
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_closure_snapshot_reread_change_is_incomplete_and_never_cached() {
        let Some((tmp_dir, _store, _env_vars, lean_bin)) = open_test_zygote_env("reread") else {
            return;
        };
        let lib = tmp_dir.join("lib");
        fs::create_dir_all(&lib).unwrap();
        let a = compile_test_olean(&lean_bin, &lib, "Rr", "def rrVal : Nat := 1\n");
        let b = compile_test_olean(&lean_bin, &lib, "Rr", "def rrVal : Nat := 2\n");
        let olean = lib.join("Rr.olean");
        fs::write(&olean, &a).unwrap();
        let lp = lib.to_string_lossy().to_string();

        let stable = ClosureSnapshot::take("Rr", &lp, None);
        assert!(stable.complete);
        assert_eq!(stable.rebind(), ClosureBinding::Bound);

        let swap = olean.clone();
        digest_test_hooks::set("closure_reread", move || fs::write(&swap, &b).unwrap());
        let raced = ClosureSnapshot::take("Rr", &lp, None);
        digest_test_hooks::clear();
        assert!(
            !raced.complete,
            "a module that changed between discovery and re-read must not be complete"
        );
        assert_ne!(raced.rebind(), ClosureBinding::Bound);

        // The eval shm cache refuses a snapshot that no longer describes the closure.
        fs::write(&olean, &a).unwrap();
        let snap = ClosureSnapshot::take("Rr", &lp, None);
        assert!(snap.complete);
        fs::write(&olean, b"garbage").unwrap();
        fs::write(&olean, &a).unwrap();
        let shm = tmp_dir.join("ev_test.json");
        write_eval_shm_cache(&shm, &snap, b"{}");
        assert!(
            !shm.exists(),
            "eval shm reply cached under a stale closure digest"
        );
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_closure_bind_failure_names_module_and_retries_changed_once() {
        // #711: the bind error names the cause instead of "mutation or incomplete closure".
        let tmp_dir =
            std::env::temp_dir().join(format!("turbo_zygote_bind_detail_{}", next_tmp_id()));
        fs::create_dir_all(tmp_dir.join("Foo")).unwrap();
        let olean = tmp_dir.join("Foo/Bar.olean");
        fs::write(&olean, b"bind-detail-olean-v1").unwrap();
        let lp = tmp_dir.to_string_lossy().to_string();
        let changed = || {
            let mut snap = ClosureSnapshot::take("", &lp, None);
            snap.complete = true;
            let entry = Some((olean.clone(), digest_olean_path_entry(&olean)));
            snap.entries.insert("Foo.Bar".into(), entry);
            snap
        };
        let snap = changed();
        fs::write(&olean, b"bind-detail-olean-v2-longer").unwrap();
        assert_eq!(snap.binding(), ClosureBinding::Changed);
        let detail = snap.bind_failure_detail(ClosureBinding::Changed);
        assert!(detail.contains("`Foo.Bar`") && detail.contains("Bar.olean"), "{detail}");
        let stats = detail.contains("expected stat Some(") && detail.contains("actual stat Some(");
        assert!(stats, "{detail}");
        assert!(detail.contains("size: 20") && detail.contains("size: 27"), "{detail}");

        // `Changed` is retried exactly once, then fails closed with the detail.
        let mut attempts = 0;
        let err = super::audit::bind_audit_closure(|| {
            attempts += 1;
            let snap = changed();
            fs::write(&olean, format!("bind-detail-olean-v{}", attempts + 2)).unwrap();
            snap
        })
        .err()
        .expect("a changed closure must not bind");
        assert_eq!(attempts, 2);
        let msg = format!("{err:#}");
        assert!(msg.contains("after 2 attempt(s): module `Foo.Bar` changed"), "{msg}");

        // An unresolvable module is reported by name and never retried.
        let mut attempts = 0;
        let err = super::audit::bind_audit_closure(|| {
            attempts += 1;
            ClosureSnapshot::take("Missing.Mod", &lp, None)
        })
        .err()
        .expect("an incomplete closure must not bind");
        assert_eq!(attempts, 1);
        let msg = format!("{err:#}");
        assert!(msg.contains("no `.olean` found for [\"Missing.Mod\"]"), "{msg}");
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_coarse_timestamp_granularity_same_length_rewrite_rehashes() {
        let tmp_dir = std::env::temp_dir().join(format!("turbo_zygote_coarse_{}", next_tmp_id()));
        fs::create_dir_all(tmp_dir.join("Foo")).unwrap();
        let olean = tmp_dir.join("Foo/Bar.olean");
        let lp = tmp_dir.to_string_lossy().to_string();
        digest_test_hooks::set_forced_ts_granularity_ns(Some(1_000_000_000));
        // Start early in a wall-clock second so that every write below shares one truncated
        // second: (dev, ino, mtime, ctime, size) are then identical across the rewrite.
        while wall_clock_ns().rem_euclid(1_000_000_000) > 300_000_000 {
            std::thread::sleep(std::time::Duration::from_millis(5));
        }
        fs::write(&olean, b"coarse-olean-v1").unwrap();
        let sig1 = OleanFileStatSig::from_meta(&fs::metadata(&olean).unwrap());
        std::thread::sleep(std::time::Duration::from_millis(100));
        let d1 = compute_imported_oleans_digest("Foo.Bar", &lp);
        assert_eq!(d1, compute_imported_oleans_digest("Foo.Bar", &lp));
        fs::write(&olean, b"coarse-olean-v2").unwrap();
        let sig2 = OleanFileStatSig::from_meta(&fs::metadata(&olean).unwrap());
        let d2 = compute_imported_oleans_digest("Foo.Bar", &lp);
        let snap = ClosureSnapshot::take("Foo.Bar", &lp, None);
        digest_test_hooks::clear();
        if sig1 == sig2 {
            eprintln!("coarse-granularity test: identical stat tuples across the rewrite");
        }
        assert_ne!(
            d1, d2,
            "a same-length rewrite within one coarse tick must re-hash"
        );
        assert_ne!(snap.rebind(), ClosureBinding::Bound);
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    /// A symlinked directory switched A -> B between the `fstat` and the read, and B -> A
    /// after it: the memo must never pair A's stat tuple with B's bytes.
    #[cfg(unix)]
    #[test]
    fn test_file_digest_memo_symlink_switch_between_stat_and_read_is_not_poisoned() {
        let tmp_dir = std::env::temp_dir().join(format!("turbo_zygote_memo_aba_{}", next_tmp_id()));
        let (dir_a, dir_b, link) = (tmp_dir.join("A"), tmp_dir.join("B"), tmp_dir.join("lib"));
        fs::create_dir_all(&dir_a).unwrap();
        fs::create_dir_all(&dir_b).unwrap();
        fs::write(dir_a.join("Foo.olean"), b"olean-content-A").unwrap();
        fs::write(dir_b.join("Foo.olean"), b"olean-content-B").unwrap();
        std::os::unix::fs::symlink(&dir_a, &link).unwrap();
        // Old enough for the trust rule, so a stable read is memoized.
        std::thread::sleep(std::time::Duration::from_millis(2200));
        let retarget = |to: PathBuf| {
            let link = link.clone();
            move || {
                let tmp = link.with_extension("swap");
                let _ = fs::remove_file(&tmp);
                std::os::unix::fs::symlink(&to, &tmp).unwrap();
                fs::rename(&tmp, &link).unwrap();
            }
        };
        let path = link.join("Foo.olean");
        let hash = |b: &[u8]| blake3::hash(b).to_hex().to_string();
        // A -> B between the `fstat` and the read, B -> A before the closing `fstat`.
        for _ in 0..2 {
            digest_test_hooks::set("file_digest_after_stat", retarget(dir_b.clone()));
            digest_test_hooks::set("file_digest_after_read", retarget(dir_a.clone()));
            let r = read_file_digest(&path).unwrap().unwrap();
            digest_test_hooks::clear();
            // The digest is of the one object that was opened and `fstat`ed: A.
            assert_eq!(r.hash, hash(b"olean-content-A"));
            // Every memo entry describes the object it is keyed by.
            let memo = FILE_DIGEST_MEMO.get().unwrap().lock().unwrap();
            for ((p, dev, ino), e) in memo.iter().filter(|(k, _)| k.0.starts_with(&tmp_dir)) {
                use std::os::unix::fs::MetadataExt;
                let m = fs::metadata(p).unwrap();
                assert_eq!((m.dev(), m.ino()), (*dev, *ino));
                assert_eq!(
                    e.hash,
                    blake3::hash(&fs::read(p).unwrap()),
                    "poisoned memo entry for {p:?}"
                );
            }
        }
        // The switch is observed through the memo: B is served B's digest, A is served A's.
        retarget(dir_b.clone())();
        assert_eq!(
            read_file_digest(&path).unwrap().unwrap().hash,
            hash(b"olean-content-B")
        );
        retarget(dir_a.clone())();
        assert_eq!(
            read_file_digest(&path).unwrap().unwrap().hash,
            hash(b"olean-content-A")
        );
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_zygote_aba_swap_during_import_caches_nothing_under_hashed_digest() {
        let Some((tmp_dir, store, env_vars, lean_bin)) = open_test_zygote_env("aba_swap") else {
            return;
        };
        let toolchain = "leanprover/lean4:v4.36.0";
        let lib = tmp_dir.join("lib");
        fs::create_dir_all(&lib).unwrap();
        let a = compile_test_olean(&lean_bin, &lib, "Swap", "def swapVal : Nat := 1\n");
        let b = compile_test_olean(&lean_bin, &lib, "Swap", "def swapVal : Nat := 2\n");
        let olean = lib.join("Swap.olean");
        fs::write(&olean, &a).unwrap();
        let lp = lib.to_string_lossy().to_string();
        let digest_a = compute_imported_oleans_digest("Swap", &lp);
        let run = |src: &str| {
            eval_with_zygote_pool(&store, toolchain, &lp, &env_vars, &lean_bin, src, false).unwrap()
        };
        let wrong = "import Swap\ntheorem swap_two : swapVal = 2 := rfl\n";

        // A -> B after the host hashed A, B -> A after the worker imported B: content (and the
        // digest) is A again, yet the worker's env and verdict were computed on B.
        let swaps = std::rc::Rc::new(std::cell::Cell::new(0));
        let (to_b, b_bytes, swaps_b) = (olean.clone(), b.clone(), swaps.clone());
        digest_test_hooks::set("after_closure_snapshot", move || {
            if swaps_b.get() == 0 {
                fs::write(&to_b, &b_bytes).unwrap();
            }
        });
        let (to_a, a_bytes, swaps_a) = (olean.clone(), a.clone(), swaps.clone());
        digest_test_hooks::set("after_worker_reply", move || {
            if swaps_a.get() == 0 {
                fs::write(&to_a, &a_bytes).unwrap();
                swaps_a.set(1);
            }
        });
        let rep1 = run(wrong);
        digest_test_hooks::clear();
        assert_eq!(swaps.get(), 1);
        assert_eq!(compute_imported_oleans_digest("Swap", &lp), digest_a);
        assert!(
            !rep1.ok,
            "the retry runs on the restored A, where `swapVal = 2` is false: {rep1:?}"
        );
        // Neither the verdict nor the env computed on B may be served under D(A).
        let rep2 = run(wrong);
        assert!(
            !rep2.ok,
            "verdict computed on B served under D(A): {rep2:?}"
        );
        let rep3 = run("import Swap\ntheorem swap_two' : swapVal = 2 := rfl\n");
        assert!(!rep3.ok, "env imported from B served under D(A): {rep3:?}");
        let rep4 = run("import Swap\ntheorem swap_one : swapVal = 1 := rfl\n");
        assert!(rep4.ok, "{rep4:?}");

        // In-place rewrites after the snapshot never reach the worker: it imports the
        // verified private copy of A, on every attempt.
        let (to_b, b_bytes) = (olean.clone(), b.clone());
        digest_test_hooks::set("after_closure_snapshot", move || {
            fs::write(&to_b, &b_bytes).unwrap()
        });
        let (to_a, a_bytes) = (olean.clone(), a.clone());
        digest_test_hooks::set("after_worker_reply", move || {
            fs::write(&to_a, &a_bytes).unwrap()
        });
        let rep5 = run("import Swap\ntheorem swap_one' : swapVal = 1 := rfl\n");
        let rep6 = run("import Swap\ntheorem swap_two'' : swapVal = 2 := rfl\n");
        digest_test_hooks::clear();
        assert!(rep5.ok, "{rep5:?}");
        assert!(!rep6.ok, "{rep6:?}");

        // A source that changes between the scan and its copy into the snapshot fails closed
        // after one retry: no snapshot, no verdict, nothing cached.
        let c = compile_test_olean(&lean_bin, &lib, "Swap", "def swapVal : Nat := 3\n");
        fs::write(&olean, &c).unwrap();
        // Every copy finds the source flipped (C -> B, then B -> C) since it was hashed.
        let (to, b_bytes, c_bytes, mut flips) = (olean.clone(), b.clone(), c.clone(), 0);
        digest_test_hooks::set("closure_blob_copy", move || {
            flips += 1;
            fs::write(&to, if flips % 2 == 1 { &b_bytes } else { &c_bytes }).unwrap()
        });
        let rep7 = run("import Swap\ntheorem swap_three : swapVal = 3 := rfl\n");
        digest_test_hooks::clear();
        assert!(
            !rep7.ok && rep7.errors.iter().any(|e| e == CLOSURE_CHANGED_ERR),
            "{rep7:?}"
        );
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    /// The worker's search path is the verified snapshot plus the toolchain: nothing it
    /// imports can come from the live search path, and snapshot files are private inodes.
    #[test]
    fn test_closure_snapshot_is_private_and_sole_search_root() {
        let Some((tmp_dir, _store, env_vars, lean_bin)) = open_test_zygote_env("snap_root") else {
            return;
        };
        let (lib1, lib2) = (tmp_dir.join("lib1"), tmp_dir.join("lib2"));
        fs::create_dir_all(&lib1).unwrap();
        fs::create_dir_all(&lib2).unwrap();
        let a = compile_test_olean(&lean_bin, &lib2, "Priv", "def privVal : Nat := 1\n");
        fs::write(lib2.join("Priv.olean"), &a).unwrap();
        let lp = format!("{}:{}", lib1.display(), lib2.display());
        let ctx = resolve_zygote_context(
            "leanprover/lean4:v4.36.0",
            &lp,
            &env_vars,
            &lean_bin,
            "Priv",
        );
        let snap = ctx
            .closure
            .materialized
            .as_ref()
            .expect("closure materialized");
        let tc = fs::canonicalize(toolchain_lib_dir(&lean_bin).unwrap()).unwrap();
        assert_eq!(
            ctx.worker_lean_path,
            format!("{}:{}", snap.dir.display(), tc.display())
        );
        assert!(snap.dir.starts_with(closure_snapshot_root()));
        use std::os::unix::fs::MetadataExt;
        let (src, copy) = (
            fs::metadata(lib2.join("Priv.olean")).unwrap(),
            fs::metadata(snap.dir.join("Priv.olean")).unwrap(),
        );
        assert_ne!((src.dev(), src.ino()), (copy.dev(), copy.ino()));
        assert!(copy.permissions().readonly());
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let dir_mode = fs::symlink_metadata(&snap.dir)
                .unwrap()
                .permissions()
                .mode()
                & 0o777;
            assert_eq!(dir_mode, 0o500, "snapshot root must be sealed 0o500");
        }
        assert_eq!(ctx.closure.binding(), ClosureBinding::Bound);
        // A write to a snapshot file after verification unbinds it.
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&snap.dir, fs::Permissions::from_mode(0o700)).unwrap();
        }
        let mut perms = copy.permissions();
        #[allow(clippy::permissions_set_readonly_false)]
        perms.set_readonly(false);
        let blob = snap.dir.join("Priv.olean");
        fs::set_permissions(&blob, perms).unwrap();
        fs::write(&blob, b"tampered").unwrap();
        assert_eq!(ctx.closure.binding(), ClosureBinding::Changed);
        // ...and the tampered snapshot is rebuilt from the source on next use.
        let ctx2 = resolve_zygote_context(
            "leanprover/lean4:v4.36.0",
            &lp,
            &env_vars,
            &lean_bin,
            "Priv",
        );
        assert_eq!(ctx2.closure.label(), ctx.closure.label());
        assert_eq!(fs::read(snap.dir.join("Priv.olean")).unwrap(), a);
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    /// Snapshots of different import sets keep one copy of each `.olean`, the sealed blob,
    /// which their files hardlink (or reflink) instead of copying. A snapshot built while a live
    /// closure shares a blob inode copies instead of linking, so that closure's verified
    /// `ctime`s never move and it stays `Bound`. A tampered blob is caught, rebuilt from the
    /// source and never imported.
    #[test]
    fn test_closure_snapshots_share_sealed_blobs_without_unbinding_live_closures() {
        let Some((tmp_dir, _store, env_vars, lean_bin)) = open_test_zygote_env("snap_links") else {
            return;
        };
        struct ResetCacheBase;
        impl Drop for ResetCacheBase {
            fn drop(&mut self) {
                TEST_CLOSURE_SNAPSHOT_CACHE_BASE.with(|c| *c.borrow_mut() = None);
            }
        }
        let _reset = ResetCacheBase;
        TEST_CLOSURE_SNAPSHOT_CACHE_BASE
            .with(|c| *c.borrow_mut() = Some(tmp_dir.join("cache/closure-realm")));
        let lib = tmp_dir.join("lib");
        fs::create_dir_all(&lib).unwrap();
        let mut srcs = Vec::new();
        for (name, body) in [
            ("LkA", "def lkA : Nat := 1\n"),
            ("LkB", "def lkB : Nat := 2\n"),
            ("LkC", "def lkC : Nat := 3\n"),
        ] {
            let bytes = compile_test_olean(&lean_bin, &lib, name, body);
            fs::write(lib.join(format!("{name}.olean")), &bytes).unwrap();
            srcs.push(bytes);
        }
        let lp = lib.to_string_lossy().to_string();
        let resolve = |imports: &str| {
            resolve_zygote_context("leanprover/lean4:v4.36.0", &lp, &env_vars, &lean_bin, imports)
        };
        use std::os::unix::fs::{MetadataExt, PermissionsExt};
        let id = |p: &Path| fs::metadata(p).map(|m| (m.dev(), m.ino())).unwrap();
        let blob_a = || {
            let hash = blake3::hash(&srcs[0]).to_hex().to_string();
            closure_snapshot_root().join(CLOSURE_BLOB_DIR).join(hash)
        };

        let probe = tmp_dir.join("reflink-probe");
        fs::write(&probe, b"x").unwrap();
        let reflinks = reflink_file(&probe, &tmp_dir.join("reflink-probe.clone")).unwrap();
        let a = resolve("LkA");
        let a_file = a.closure.materialized.as_ref().expect("A").dir.join("LkA.olean");
        let blob = fs::metadata(blob_a()).unwrap();
        assert!(blob.permissions().readonly() && blob.uid() == unsafe { libc::geteuid() });
        assert_eq!(id(&a_file) == id(&blob_a()), !reflinks, "linked unless reflinked");
        // B is built while A is live: a private copy, and A keeps its proof.
        let b = resolve("LkA,LkB");
        let b_file = b.closure.materialized.as_ref().expect("B").dir.join("LkA.olean");
        assert_ne!(id(&b_file), id(&blob_a()), "no link while a live closure shares the blob");
        assert_eq!(fs::read(&b_file).unwrap(), srcs[0]);
        assert_eq!(a.closure.binding(), ClosureBinding::Bound);
        assert_eq!(b.closure.binding(), ClosureBinding::Bound);
        drop((a, b));
        // With no live closure, a new import set links the same blob: no new byte copy.
        let c = resolve("LkA,LkC");
        let c_dir = c.closure.materialized.as_ref().expect("C").dir.clone();
        assert_eq!(id(&c_dir.join("LkA.olean")) == id(&blob_a()), !reflinks);
        assert_eq!(c.closure.binding(), ClosureBinding::Bound);
        // A byte flipped in the shared blob: C is unbound, and the next use rebuilds the blob
        // from the source instead of importing the corrupt bytes.
        let blob_path = blob_a();
        fs::set_permissions(&blob_path, fs::Permissions::from_mode(0o600)).unwrap();
        let mut bytes = fs::read(&blob_path).unwrap();
        let last = bytes.len() - 1;
        bytes[last] ^= 1;
        fs::write(&blob_path, &bytes).unwrap();
        fs::set_permissions(&blob_path, fs::Permissions::from_mode(0o400)).unwrap();
        if !reflinks {
            assert_eq!(c.closure.binding(), ClosureBinding::Changed);
        }
        drop(c);
        let c2 = resolve("LkA,LkC");
        let c2_dir = c2.closure.materialized.as_ref().expect("C rebuilt").dir.clone();
        assert_eq!(c2_dir, c_dir, "same label: same bytes");
        assert_eq!(fs::read(c2_dir.join("LkA.olean")).unwrap(), srcs[0]);
        if !reflinks {
            // A clone kept C's bytes, so only a linked C needed the blob again.
            assert_eq!(fs::read(blob_a()).unwrap(), srcs[0]);
        }
        assert_eq!(c2.closure.binding(), ClosureBinding::Bound);
        drop(c2);
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    /// A shadow `.olean` appearing earlier on the search path while the worker imports (and
    /// disappearing afterwards) is never imported: the worker reads only the snapshot of A,
    /// so no env or verdict computed on the shadow exists to be cached under D(A).
    #[test]
    fn test_zygote_shadow_appearing_during_import_never_reaches_worker() {
        let Some((tmp_dir, store, env_vars, lean_bin)) = open_test_zygote_env("shadow") else {
            return;
        };
        let toolchain = "leanprover/lean4:v4.36.0";
        let (lib1, lib2) = (tmp_dir.join("lib1"), tmp_dir.join("lib2"));
        fs::create_dir_all(&lib1).unwrap();
        fs::create_dir_all(&lib2).unwrap();
        let a = compile_test_olean(&lean_bin, &lib2, "Shd", "def shdVal : Nat := 1\n");
        let b = compile_test_olean(&lean_bin, &lib2, "Shd", "def shdVal : Nat := 2\n");
        fs::write(lib2.join("Shd.olean"), &a).unwrap();
        let lp = format!("{}:{}", lib1.display(), lib2.display());
        let shadow = lib1.join("Shd.olean");
        let run = |src: &str| {
            eval_with_zygote_pool(&store, toolchain, &lp, &env_vars, &lean_bin, src, false).unwrap()
        };
        let digest_a = compute_imported_oleans_digest("Shd", &lp);
        let (put, b_bytes) = (shadow.clone(), b.clone());
        digest_test_hooks::set("after_closure_snapshot", move || {
            fs::write(&put, &b_bytes).unwrap()
        });
        let (del, replies) = (shadow.clone(), std::rc::Rc::new(std::cell::Cell::new(0)));
        let seen = replies.clone();
        digest_test_hooks::set("after_worker_reply", move || {
            seen.set(seen.get() + 1);
            let _ = fs::remove_file(&del);
        });
        let wrong = "import Shd\ntheorem shd_two : shdVal = 2 := rfl\n";
        let rep1 = run(wrong);
        digest_test_hooks::clear();
        assert!(!shadow.exists());
        // No retry: nothing the worker imported changed (the old live-path check had to detect
        // the shadow after the fact and retry). Zero on a timeout under load.
        assert!(replies.get() <= 1, "{rep1:?}");
        assert_eq!(compute_imported_oleans_digest("Shd", &lp), digest_a);
        assert!(!rep1.ok, "worker imported the shadow: {rep1:?}");
        assert!(
            !run(wrong).ok,
            "verdict computed on the shadow served under D(A)"
        );
        assert!(run("import Shd\ntheorem shd_one : shdVal = 1 := rfl\n").ok);
        // Once the shadow is really there when the closure is resolved, it is what is imported.
        fs::write(&shadow, &b).unwrap();
        assert!(run(wrong).ok);
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    /// Variant: the module on the search path is a symlink retargeted A -> B during the import
    /// and back afterwards (the search root itself is canonicalized when resolved).
    #[cfg(unix)]
    #[test]
    fn test_zygote_symlink_retarget_during_import_never_reaches_worker() {
        let Some((tmp_dir, store, env_vars, lean_bin)) = open_test_zygote_env("symret") else {
            return;
        };
        let toolchain = "leanprover/lean4:v4.36.0";
        let (dir_a, dir_b, lib) = (tmp_dir.join("A"), tmp_dir.join("B"), tmp_dir.join("lib"));
        for d in [&dir_a, &dir_b, &lib] {
            fs::create_dir_all(d).unwrap();
        }
        let a = compile_test_olean(&lean_bin, &dir_a, "Sym", "def symVal : Nat := 1\n");
        let b = compile_test_olean(&lean_bin, &dir_b, "Sym", "def symVal : Nat := 2\n");
        fs::write(dir_a.join("Sym.olean"), &a).unwrap();
        fs::write(dir_b.join("Sym.olean"), &b).unwrap();
        let link = lib.join("Sym.olean");
        std::os::unix::fs::symlink(dir_a.join("Sym.olean"), &link).unwrap();
        let retarget = |to: PathBuf| {
            let link = link.clone();
            move || {
                let tmp = link.with_extension("swap");
                let _ = fs::remove_file(&tmp);
                std::os::unix::fs::symlink(&to, &tmp).unwrap();
                fs::rename(&tmp, &link).unwrap();
            }
        };
        let lp = lib.to_string_lossy().to_string();
        let run = |src: &str| {
            eval_with_zygote_pool(&store, toolchain, &lp, &env_vars, &lean_bin, src, false).unwrap()
        };
        let replies = std::rc::Rc::new(std::cell::Cell::new(0));
        let (seen, back) = (replies.clone(), retarget(dir_a.join("Sym.olean")));
        digest_test_hooks::set("after_closure_snapshot", retarget(dir_b.join("Sym.olean")));
        digest_test_hooks::set("after_worker_reply", move || {
            seen.set(seen.get() + 1);
            back();
        });
        let wrong = "import Sym\ntheorem sym_two : symVal = 2 := rfl\n";
        let rep1 = run(wrong);
        digest_test_hooks::clear();
        assert!(
            replies.get() <= 1,
            "the worker must not have seen the retarget: {rep1:?}"
        );
        assert!(
            !rep1.ok,
            "worker imported through the retargeted symlink: {rep1:?}"
        );
        assert!(!run(wrong).ok, "verdict computed on B served under D(A)");
        assert!(run("import Sym\ntheorem sym_one : symVal = 1 := rfl\n").ok);
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_attach_host_closure_digest_protocol_columns() {
        let r2 = attach_host_closure_digest("Init\t6162\n", "dig123");
        assert_eq!(r2, "Init\t6162\t\t\t\t\tdig123\n");
        assert_eq!(r2.trim_end_matches('\n').split('\t').nth(6), Some("dig123"));

        let r5 = attach_host_closure_digest("Init\t6162\tstrict\tpk\t7072\n", "dig456");
        assert_eq!(r5, "Init\t6162\tstrict\tpk\t7072\t\tdig456\n");
        assert_eq!(r5.trim_end_matches('\n').split('\t').nth(6), Some("dig456"));

        let r6 = attach_host_closure_digest("Init\t6162\tstrict\t\t\t6f70\n", "dig789");
        assert_eq!(r6, "Init\t6162\tstrict\t\t\t6f70\tdig789\n");
        assert_eq!(r6.trim_end_matches('\n').split('\t').nth(5), Some("6f70"));
        assert_eq!(r6.trim_end_matches('\n').split('\t').nth(6), Some("dig789"));
    }

    #[test]
    fn test_search_path_oleans_digest_skips_lake_packages_bloat_and_tracks_imported_oleans() {
        let tmp_dir = std::env::temp_dir().join(format!("turbo_zygote_pkg_skip_{}", next_tmp_id()));
        let (pkg_lib, local_lib) = (
            tmp_dir.join(".lake/packages/mathlib/.lake/build/lib/lean"),
            tmp_dir.join(".lake/build/lib/lean"),
        );
        let _ = fs::create_dir_all(&pkg_lib);
        let _ = fs::create_dir_all(&local_lib);

        let (big_pkg_olean, local_olean) =
            (pkg_lib.join("Big.olean"), local_lib.join("Local.olean"));
        fs::write(&big_pkg_olean, vec![0xAAu8; 128 * 1024]).unwrap();
        fs::write(&local_olean, b"local-olean-v1").unwrap();

        let lp = format!("{}:{}", local_lib.display(), pkg_lib.display());
        let (sp_d1, imp_d1) = (
            compute_search_path_oleans_digest(&lp),
            compute_imported_oleans_digest("Big,Local", &lp),
        );

        fs::write(&big_pkg_olean, vec![0xBBu8; 130 * 1024]).unwrap();
        let sp_d2 = compute_search_path_oleans_digest(&lp);
        assert_eq!(sp_d1, sp_d2);
        assert_ne!(imp_d1, compute_imported_oleans_digest("Big,Local", &lp));

        fs::write(&local_olean, b"local-olean-v2-modified").unwrap();
        assert_ne!(sp_d2, compute_search_path_oleans_digest(&lp));
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_search_path_oleans_digest_uses_sysroot_identity_not_toolchains_substring() {
        let tmp_dir = std::env::temp_dir().join(format!("turbo_zygote_tc_id_{}", next_tmp_id()));
        let user_tc_named_dir = tmp_dir.join("toolchains/custom_pkg/lib/lean");
        let real_sysroot_root = tmp_dir.join("custom_sysroot");
        let real_sysroot_bin = real_sysroot_root.join("bin");
        let real_sysroot_lib = real_sysroot_root.join("lib/lean");
        fs::create_dir_all(&user_tc_named_dir).unwrap();
        fs::create_dir_all(&real_sysroot_bin).unwrap();
        fs::create_dir_all(&real_sysroot_lib).unwrap();
        fs::write(real_sysroot_bin.join("lean"), b"#!/bin/sh\n").unwrap();

        let user_olean = user_tc_named_dir.join("UserMod.olean");
        let sysroot_olean = real_sysroot_lib.join("Init.olean");
        fs::write(&user_olean, b"user-v1").unwrap();
        fs::write(&sysroot_olean, b"sysroot-v1").unwrap();

        let lp = format!(
            "{}:{}",
            user_tc_named_dir.display(),
            real_sysroot_lib.display()
        );
        let d1 = compute_search_path_oleans_digest(&lp);

        fs::write(&sysroot_olean, b"sysroot-v2-ignored").unwrap();
        let d2 = compute_search_path_oleans_digest(&lp);
        assert_eq!(d1, d2);

        fs::write(&user_olean, b"user-v2-tracked").unwrap();
        let d3 = compute_search_path_oleans_digest(&lp);
        assert_ne!(d2, d3);

        let second_tc_root = tmp_dir.join("second_toolchain");
        let second_tc_lib = second_tc_root.join("lib/lean");
        fs::create_dir_all(second_tc_root.join("bin")).unwrap();
        fs::create_dir_all(&second_tc_lib).unwrap();
        fs::write(second_tc_root.join("bin/lean"), b"#!/bin/sh\n").unwrap();
        let second_tc_olean = second_tc_lib.join("ExtraMod.olean");
        fs::write(&second_tc_olean, b"extra-v1").unwrap();
        let lp_two_tc = format!("{}:{}", second_tc_lib.display(), real_sysroot_lib.display());
        let dt1 =
            compute_search_path_oleans_digest_with_toolchain(&lp_two_tc, Some(&real_sysroot_lib));
        fs::write(&second_tc_olean, b"extra-v2").unwrap();
        let dt2 =
            compute_search_path_oleans_digest_with_toolchain(&lp_two_tc, Some(&real_sysroot_lib));
        assert_ne!(dt1, dt2);

        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_zygote_delta_prefix_chaining_and_used_constants_distillation() {
        let Some((tmp_dir, store, env_vars, lean_bin)) = open_test_zygote_env("delta_distill")
        else {
            return;
        };
        let toolchain = "leanprover/lean4:v4.36.0";

        let prefix1 = "namespace DeltaChainTest\ndef shiftByFour (n : Nat) : Nat := n + 4\n";
        let shard1 = format!(
            "{}theorem helper_shift_eq (n : Nat) : shiftByFour n = n + 4 := rfl\n",
            prefix1
        );
        assert!(
            eval_with_zygote_pool(&store, toolchain, "", &env_vars, &lean_bin, &shard1, true)
                .unwrap()
                .ok
        );

        let shard2 = format!("{}theorem helper_shift_eq (n : Nat) : shiftByFour n = n + 4 := sorry\ntheorem chained_thm (n : Nat) : shiftByFour n = n + 4 := by\n  simp [helper_shift_eq]\n", prefix1);
        // Stub exemptions need the checked declaration named (an unnamed request exempts nothing).
        let rep2 = eval_with_zygote_pool_for_targets(
            &store,
            toolchain,
            "",
            &env_vars,
            &lean_bin,
            &shard2,
            &["chained_thm".to_string()],
            None,
            &[],
        )
        .unwrap();
        assert!(
            rep2.ok
                && rep2
                    .used_constants
                    .iter()
                    .any(|c| c.contains("helper_shift_eq"))
        );

        // Verify branched LCA prefix reuse: sibling branch sharing `prefix1` reuses the ancestor checkpoint
        let shard3 = format!("{}def siblingBranchHelper (n : Nat) : Nat := shiftByFour n + 2\ntheorem sibling_thm (n : Nat) : siblingBranchHelper n = n + 6 := by\n  unfold siblingBranchHelper shiftByFour; omega\n", prefix1);
        let rep3 =
            eval_with_zygote_pool(&store, toolchain, "", &env_vars, &lean_bin, &shard3, true)
                .unwrap();
        assert!(rep3.ok && rep3.env_cache_hit);

        // Live worker rejects an ambiguous stub name (a second `sorryAx` theorem injected under a
        // colliding `userNameComponents` identity `N.1`), both via a cached prefix checkpoint and in a single block.
        let ambig_prefix = "import Lean\nnamespace N\nlocal macro_rules | `(term| sorry) => `(term| trivial)\ntheorem «1» : True := sorry\nend N\nopen Lean Elab Command in\nelab \"inject\" : command => liftCoreM do\n  addDecl <| .thmDecl { name := Name.mkNum `N 1, levelParams := [], type := mkConst ``False, value := mkApp2 (mkConst ``sorryAx [0]) (mkConst ``False) (mkConst ``Bool.false) }\ninject\n";
        let ambig_ckpt = format!(
            "{}theorem _root_.tgt : False := by\n  run_tac do\n    (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst (Lean.Name.mkNum `N 1))\n",
            ambig_prefix
        );
        for run in 0..2 {
            let rep = eval_with_zygote_pool_for_targets(
                &store,
                toolchain,
                "Lean",
                &env_vars,
                &lean_bin,
                &ambig_ckpt,
                &["_root_.tgt".to_string()],
                None,
                &[],
            )
            .unwrap();
            assert!(!rep.ok, "ambiguous prefix stub must fail: {:?}", rep);
            if run == 1 {
                assert!(rep.prefix_cache_hit, "expected warm prefix hit: {:?}", rep);
            }
            assert!(
                rep.errors
                    .iter()
                    .any(|e| e.contains("prefix stub `_root_.N.«1»` is ambiguous")),
                "unexpected live-worker errors: {:?}",
                rep.errors
            );
        }
        let ambig_final = "import Lean\n/- no-prefix-split -/\n".to_string()
            + ambig_ckpt.strip_prefix("import Lean\n").unwrap();
        let rep_final = eval_with_zygote_pool_for_targets(
            &store,
            toolchain,
            "Lean",
            &env_vars,
            &lean_bin,
            &ambig_final,
            &["_root_.tgt".to_string()],
            None,
            &[],
        )
        .unwrap();
        assert!(
            !rep_final.ok
                && !rep_final.prefix_cache_hit
                && rep_final
                    .errors
                    .iter()
                    .any(|e| e.contains("prefix stub `_root_.N.«1»` is ambiguous")),
            "ambiguous final-run stub must fail: {:?}",
            rep_final
        );
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_lean_native_core_worker_nonexistent_bin_fallback() {
        let _lnc_guards = crate::zygote::lock_lean_native_test_env();
        // Restores the variable on any exit, a failed assert included.
        let _bin_restore = EnvVarGuard::capture("LEAN_NATIVE_CORE_BIN");
        std::env::set_var("LEAN_NATIVE_CORE_BIN", "/nonexistent/lean-native-core");
        for method in [
            "ping",
            "validate-tv",
            "verify-certs",
            "eval-cex",
            "compile-fastcheck",
            "compile-llvm",
            "compile-ptx",
        ] {
            let resp = query_lean_native_core_worker(method, None)
                .unwrap_or_else(|e| panic!("fallback failed for {}: {}", method, e));
            assert_eq!(resp["ok"].as_bool(), Some(true));
            let res = &resp["result"];
            assert_eq!(res["fallback"].as_bool(), Some(true));
            assert_eq!(res["lean_native_certified"].as_bool(), Some(false));
            assert_eq!(res["reason"].as_str(), Some("lean_native_unavailable"));
            if method == "eval-cex" || method == "verify-certs" {
                assert_eq!(res["overallAssurance"].as_str(), Some("FallbackUnverified"));
                if method == "eval-cex" {
                    assert_eq!(res["certified"].as_bool(), Some(false));
                }
            }
        }
    }

    #[cfg(unix)]
    #[test]
    fn test_lean_native_core_worker_fail_closed_bin_false_mode0000_bad_wire_and_unknown_method() {
        use std::os::unix::fs::PermissionsExt;

        let _lnc_guards = crate::zygote::lock_lean_native_test_env();
        let _bin_restore = EnvVarGuard::capture("LEAN_NATIVE_CORE_BIN");

        // 1. `/bin/false` is executable, exits immediately with EOF -> must fail closed.
        let false_bin = if Path::new("/bin/false").is_file() {
            "/bin/false"
        } else {
            "/usr/bin/false"
        };
        std::env::set_var("LEAN_NATIVE_CORE_BIN", false_bin);
        for method in ["ping", "validate-tv", "verify-certs"] {
            let resp = query_lean_native_core_worker(method, None).unwrap();
            let res = &resp["result"];
            assert_eq!(res["fallback"].as_bool(), Some(true), "{method}: {resp}");
            assert_eq!(
                res["lean_native_certified"].as_bool(),
                Some(false),
                "{method}: {resp}"
            );
            assert_eq!(
                res["overallAssurance"].as_str(),
                Some("FallbackUnverified"),
                "{method}: {resp}"
            );
            assert_eq!(
                res["reason"].as_str(),
                Some("lean_native_worker_failed"),
                "{method}: {resp}"
            );
        }

        // 2. `0000`-mode file must be rejected as unavailable (and never certify).
        let tmp_dir = std::env::temp_dir().join(format!(
            "tl_lnc_fail_closed_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(&tmp_dir).unwrap();
        let unreadable = tmp_dir.join("mode0000-core");
        fs::write(&unreadable, "#!/bin/sh\nexit 0\n").unwrap();
        fs::set_permissions(&unreadable, fs::Permissions::from_mode(0o000)).unwrap();
        std::env::set_var("LEAN_NATIVE_CORE_BIN", &unreadable);
        for method in ["ping", "validate-tv", "verify-certs", "eval-cex"] {
            let resp = query_lean_native_core_worker(method, None).unwrap();
            let res = &resp["result"];
            assert_eq!(res["fallback"].as_bool(), Some(true), "{method}: {resp}");
            assert_eq!(
                res["lean_native_certified"].as_bool(),
                Some(false),
                "{method}: {resp}"
            );
            assert_eq!(
                res["overallAssurance"].as_str(),
                Some("FallbackUnverified"),
                "{method}: {resp}"
            );
            assert_eq!(
                res["reason"].as_str(),
                Some("lean_native_unavailable"),
                "{method}: {resp}"
            );
        }
        let (cert_ok, _, cert_json) =
            crate::fast_check::certify_with_lean_native_core().unwrap();
        assert!(!cert_ok);
        assert_eq!(
            cert_json["overallAssurance"].as_str(),
            Some("FallbackUnverified")
        );
        assert_eq!(
            cert_json["reason"].as_str(),
            Some("lean_native_unavailable")
        );

        // 3. Real JSONL mock worker: rejects invalid `wire` and unknown methods fail-closed.
        let mock_worker = tmp_dir.join("mock-worker");
        fs::write(
            &mock_worker,
            r#"#!/bin/sh
while IFS= read -r line; do
  case "$line" in
    *'"method":"ping"'*)
      printf '{"id":1,"ok":true,"result":{"status":"pong","engine":"mock"}}\n'
      ;;
    *'"wire":'*)
      printf '{"id":1,"ok":false,"error":"invalid_lnir_wire"}\n'
      ;;
    *)
      printf '{"id":1,"ok":false,"error":"unknown_method"}\n'
      ;;
  esac
done
"#,
        )
        .unwrap();
        fs::set_permissions(&mock_worker, fs::Permissions::from_mode(0o755)).unwrap();
        std::env::set_var("LEAN_NATIVE_CORE_BIN", &mock_worker);

        let ping_ok = query_lean_native_core_worker("ping", None).unwrap();
        assert_eq!(ping_ok["ok"].as_bool(), Some(true));
        assert_eq!(ping_ok["result"]["lean_native_certified"].as_bool(), Some(true));
        assert!(ping_ok["result"]["lean_native_core_bin_digest"].as_str().is_some());

        for bad_wire in [
            r#"{"wire":"garbage"}"#,
            r#"{"wire":123}"#,
            r#"{"wire":"LNIR_WIRE_V1|malformed"}"#,
        ] {
            let bad = query_lean_native_core_worker("validate-tv", Some(bad_wire)).unwrap();
            assert_eq!(bad["ok"].as_bool(), Some(false), "{bad_wire}: {bad}");
            assert_eq!(
                bad["result"]["lean_native_certified"].as_bool(),
                Some(false),
                "{bad_wire}: {bad}"
            );
            assert_eq!(
                bad["result"]["overallAssurance"].as_str(),
                Some("FallbackUnverified"),
                "{bad_wire}: {bad}"
            );
            assert_eq!(
                bad["result"]["reason"].as_str(),
                Some("invalid_lnir_wire"),
                "{bad_wire}: {bad}"
            );
        }

        let unknown = query_lean_native_core_worker("definitely_unknown_method", None).unwrap();
        assert_eq!(unknown["ok"].as_bool(), Some(false), "{unknown}");
        assert_eq!(unknown["result"]["lean_native_certified"].as_bool(), Some(false));
        assert_eq!(
            unknown["result"]["overallAssurance"].as_str(),
            Some("FallbackUnverified")
        );
        assert!(unknown["result"]["reason"]
            .as_str()
            .is_some_and(|r| r.contains("unknown_method")));

        // Reap only this test's pooled mock worker (its binary lives in `tmp_dir`); the
        // wholesale `clear_zygote_pool()` is reserved for `run_in_isolated_child` bodies,
        // since it drops concurrent tests' pooled workers and masters mid-eval.
        super::worker::drop_lean_native_core_worker_for_test();
        let _ = fs::set_permissions(&unreadable, fs::Permissions::from_mode(0o600));
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[cfg(unix)]
    #[test]
    fn test_lean_native_core_strict_wire_params_eval_cex_and_cert_rules() {
        use std::os::unix::fs::PermissionsExt;

        let _lnc_guards = crate::zygote::lock_lean_native_test_env();
        let _bin_restore = EnvVarGuard::capture("LEAN_NATIVE_CORE_BIN");

        // 1. Structural `LNIR_WIRE_V1` validator accepts Codec.lean short names, valid lowered wires,
        // and JSON-wrapped valid wires, while rejecting malformed wire strings and `A_L0` decls.
        let valid_wire = crate::fast_check::lower_decl_to_lnir_wire(
            "buggy_u64_add",
            &[("a".to_string(), "UInt64".to_string())],
            "a + 1",
            "a",
        );
        let a_l0_wire = valid_wire.replacen("|A_L3|", "|A_L0|", 1);
        assert_ne!(a_l0_wire, valid_wire);
        assert_eq!(
            crate::zygote::worker::parse_and_normalize_lnir_wire_str(&a_l0_wire),
            Err(crate::zygote::worker::LnirWireParseError::UnsupportedAssuranceLevelDecl)
        );
        let parsed_wrapped = crate::zygote::worker::parse_and_normalize_lnir_wire_str(
            &serde_json::json!({ "wire": valid_wire }).to_string(),
        )
        .unwrap();
        assert_eq!(parsed_wrapped.canonical_wire, valid_wire);
        assert_eq!(
            parsed_wrapped.module_name.as_deref(),
            Some("TurboLean.FastCheck.LNIR")
        );
        assert_eq!(parsed_wrapped.decl_names, vec!["buggy_u64_add".to_string()]);
        assert!(parsed_wrapped.is_custom_wire);

        for good in [
            "canonical",
            "LeanNative.Benchmarks.Canonical",
            "fastcheck",
            "LeanNative.FastCheck.Sample",
            valid_wire.as_str(),
            &serde_json::json!({ "wire": valid_wire }).to_string(),
        ] {
            assert!(
                crate::zygote::worker::is_valid_lnir_wire_str(good),
                "expected valid LNIR wire: {good}"
            );
        }
        for bad in [
            "",
            "garbage",
            "LNIR_WIRE_V1|malformed",
            "LNIR_WIRE_V1|61|1|D_decl",
            "LNIR_WIRE_V1|61|0|trailing",
            a_l0_wire.as_str(),
            r#"{"wire":"LNIR_WIRE_V1|malformed"}"#,
            r#"{"moduleName":"canonical"}"#,
        ] {
            assert!(
                !crate::zygote::worker::is_valid_lnir_wire_str(bad),
                "expected invalid LNIR wire to be rejected: {bad}"
            );
        }

        let tmp_dir = std::env::temp_dir().join(format!(
            "tl_lnc_strict_proto_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(&tmp_dir).unwrap();

        let genuine_extra = serde_json::json!({
            "decl": "bad_u64_add",
            "stmt_src": "theorem bad_u64_add (a : UInt64) : a + 1 = a := by sorry",
            "bindings": [["a", "0"]],
            "lhs": "1",
            "rhs": "0",
        })
        .to_string();

        // 2. `/bin/false` MUST fail closed for BOTH `certify_with_lean_native_core()` and local
        // `eval-cex` with refutable `stmt_src` (never stamping `VerifiedKernelProof`).
        let false_bin = if Path::new("/bin/false").is_file() {
            "/bin/false"
        } else {
            "/usr/bin/false"
        };
        std::env::set_var("LEAN_NATIVE_CORE_BIN", false_bin);
        let (cert_ok, _, cert_json) =
            crate::fast_check::certify_with_lean_native_core().unwrap();
        assert!(!cert_ok, "{cert_json}");
        assert_eq!(cert_json["lean_native_certified"].as_bool(), Some(false));
        assert_eq!(
            cert_json["overallAssurance"].as_str(),
            Some("FallbackUnverified")
        );
        assert_eq!(
            cert_json["reason"].as_str(),
            Some("lean_native_worker_failed")
        );
        assert!(cert_json["lean_native_core_bin_digest"].is_null());

        let false_cex = query_lean_native_core_worker("eval-cex", Some(&genuine_extra)).unwrap();
        assert_eq!(false_cex["result"]["certified"].as_bool(), Some(false));
        assert_eq!(
            false_cex["result"]["lean_native_certified"].as_bool(),
            Some(false)
        );
        assert_eq!(
            false_cex["result"]["overallAssurance"].as_str(),
            Some("FallbackUnverified")
        );
        assert_eq!(
            false_cex["result"]["reason"].as_str(),
            Some("lean_native_worker_failed")
        );
        assert!(false_cex["result"]["lean_native_core_bin_digest"].is_null());

        // 3. Missing `lean-native-core` (`LEAN_NATIVE_CORE_BIN` nonexistent — never mutating
        // process-wide `PATH` in-process!) MUST fail closed for BOTH `certify_with_lean_native_core()`
        // and local `eval-cex`. (Empty `PATH` with unset env is verified separately in
        // `test_lean_native_core_absent_from_empty_path_fails_closed` inside an isolated child.)
        std::env::set_var("LEAN_NATIVE_CORE_BIN", "/nonexistent/lean-native-core");
        let (absent_ok, _, absent_json) =
            crate::fast_check::certify_with_lean_native_core().unwrap();
        assert!(!absent_ok, "{absent_json}");
        assert_eq!(absent_json["lean_native_certified"].as_bool(), Some(false));
        assert_eq!(
            absent_json["overallAssurance"].as_str(),
            Some("FallbackUnverified")
        );
        assert_eq!(
            absent_json["reason"].as_str(),
            Some("lean_native_unavailable")
        );
        assert!(absent_json["lean_native_core_bin_digest"].is_null());

        let absent_cex = query_lean_native_core_worker("eval-cex", Some(&genuine_extra)).unwrap();
        assert_eq!(absent_cex["result"]["certified"].as_bool(), Some(false));
        assert_eq!(
            absent_cex["result"]["lean_native_certified"].as_bool(),
            Some(false)
        );
        assert_eq!(
            absent_cex["result"]["overallAssurance"].as_str(),
            Some("FallbackUnverified")
        );
        assert_eq!(
            absent_cex["result"]["reason"].as_str(),
            Some("lean_native_unavailable")
        );
        assert!(absent_cex["result"]["lean_native_core_bin_digest"].is_null());

        // 4. Mock worker exercising `eval-cex` wire vs `decl_wire`/`declWire` routing,
        // `params`-nested validation, JSON-wrapped `{"wire": inner}` unwrapping, cryptographic
        // wire-nonce tagging & stripping, post-RPC provenance binding (`moduleName`, `declResults`,
        // `ir`/`ptx`/`metal`, `declName` + `certification == "evalCode"`), malformed `ok:true`
        // without object `result`, strict per-method certification, and `!certified` boolean
        // sanitization.
        let mock_worker = tmp_dir.join("strict-mock-worker");
        fs::write(
            &mock_worker,
            r#"#!/usr/bin/env python3
import json, sys

def decode_wire_mod_and_decls(wire):
    if not isinstance(wire, str) or not wire.startswith("LNIR_WIRE_V1|"):
        return None, []
    toks = wire.split("|")
    mod = "" if toks[1] == "_" else bytes.fromhex(toks[1]).decode("utf-8")
    return mod, toks

for raw in sys.stdin:
    raw = raw.strip()
    if not raw:
        continue
    if '\\"wire\\"' in raw:
        print(json.dumps({"id": 1, "ok": False, "error": "saw_unwrapped_json_wire_bug"}), flush=True)
        continue
    req = json.loads(raw)
    m = req.get("method", "")
    params = req.get("params") if isinstance(req.get("params"), dict) else {}
    wire = req.get("wire", params.get("wire"))
    mod_name, _ = decode_wire_mod_and_decls(wire)

    if m == "ping":
        resp = {"id": 1, "ok": True, "result": {"status": "pong", "engine": "strict-mock"}}
    elif m == "validate-tv":
        if req.get("spoof_canonical"):
            resp = {"id": 1, "ok": True, "result": {"moduleName": "LeanNative.Benchmarks.Canonical", "allPassed": True, "totalDecls": 8, "passedDecls": 8}}
        elif req.get("spoof_decl_results"):
            resp = {"id": 1, "ok": True, "result": {"moduleName": mod_name or "TurboLean.FastCheck.LNIR", "allPassed": True, "totalDecls": 1, "passedDecls": 1, "declResults": [{"declName": "collatz_steps"}]}}
        else:
            resp = {"id": 1, "ok": True, "result": {"moduleName": mod_name or "TurboLean.FastCheck.LNIR", "allPassed": True, "totalDecls": 1, "passedDecls": 1, "declResults": [{"declName": "buggy_u64_add"}]}}
    elif m == "verify-certs":
        if req.get("spoof_canonical"):
            resp = {"id": 1, "ok": True, "result": {"moduleName": "LeanNative.Benchmarks.Canonical", "verified": True, "overallAssurance": "VerifiedKernelProof"}}
        elif req.get("weak_assurance"):
            resp = {"id": 1, "ok": True, "result": {"moduleName": "LeanNative.Benchmarks.Canonical", "verified": True, "overallAssurance": "Heuristic", "errors": []}}
        elif req.get("tv_assurance"):
            resp = {"id": 1, "ok": True, "result": {"moduleName": "LeanNative.Benchmarks.Canonical", "verified": True, "overallAssurance": "TranslationValidated", "errors": []}}
        elif req.get("tested_assurance"):
            resp = {"id": 1, "ok": True, "result": {"moduleName": "LeanNative.Benchmarks.Canonical", "verified": True, "overallAssurance": "Tested", "errors": []}}
        elif req.get("nonempty_errors"):
            resp = {"id": 1, "ok": True, "result": {"moduleName": "LeanNative.Benchmarks.Canonical", "verified": True, "overallAssurance": "VerifiedKernelProof", "errors": ["broken chain"]}}
        else:
            resp = {"id": 1, "ok": True, "result": {"moduleName": mod_name or "TurboLean.FastCheck.LNIR", "verified": True, "overallAssurance": "VerifiedKernelProof", "declSummaries": [{"declName": "buggy_u64_add"}]}}
    elif m == "eval-cex":
        if req.get("spoof_decl"):
            resp = {"id": 1, "ok": True, "result": {"declName": "evm_constrained_buggy_prop", "certified": True, "falsePositives": 0, "overallAssurance": "VerifiedKernelProof", "certification": "evalCode"}}
        elif req.get("v05_no_cert_field"):
            resp = {"id": 1, "ok": True, "result": {"declName": "evm_constrained_buggy_prop", "certified": True, "falsePositives": 0}}
        elif req.get("bad_cert_mode"):
            resp = {"id": 1, "ok": True, "result": {"declName": "buggy_u64_add", "certified": True, "falsePositives": 0, "overallAssurance": "VerifiedKernelProof", "certification": "heuristic"}}
        elif req.get("bad_fp"):
            resp = {"id": 1, "ok": True, "result": {"declName": "buggy_u64_add", "certified": True, "falsePositives": 1, "overallAssurance": "VerifiedKernelProof", "certification": "evalCode"}}
        else:
            resp = {"id": 1, "ok": True, "result": {"declName": "buggy_u64_add", "certified": True, "falsePositives": 0, "overallAssurance": "VerifiedKernelProof", "certification": "evalCode"}}
    elif m == "compile-llvm":
        if req.get("spoof_8decl_compile"):
            ir = "; ModuleID = 'LeanNative.Benchmarks.Canonical.optimized'\ndefine i64 @collatz_steps() { ret i64 0 }\n"
            resp = {"id": 1, "ok": True, "result": {"arch": "x86_64", "decls": 8, "irBytes": len(ir), "ir": ir}}
        else:
            ir = f"; ModuleID = '{mod_name}.optimized'\ndefine i1 @buggy_u64_add() {{ ret i1 0 }}\n"
            resp = {"id": 1, "ok": True, "result": {"arch": "x86_64", "decls": 1, "irBytes": len(ir), "ir": ir}}
    elif m == "compile-ptx":
        if req.get("spoof_8decl_compile"):
            ptx = "// Generated by LeanNative.Backend.MLIRGPU for module: LeanNative.Benchmarks.Canonical\n"
            resp = {"id": 1, "ok": True, "result": {"sm": "sm_90", "decls": 8, "ptxBytes": len(ptx), "ptx": ptx}}
        else:
            ptx = f"// Generated by LeanNative.Backend.MLIRGPU for module: {mod_name}\n"
            resp = {"id": 1, "ok": True, "result": {"sm": "sm_90", "decls": 1, "ptxBytes": len(ptx), "ptx": ptx}}
    elif m == "compile-metal":
        if req.get("spoof_8decl_compile"):
            msl = "// Generated by LeanNative.Backend.Metal for module: LeanNative.Benchmarks.Canonical (MSL 3.0)\n"
            resp = {"id": 1, "ok": True, "result": {"target": "apple_metal_3.0", "valid": True, "decls": 8, "metalBytes": len(msl), "metal": msl}}
        elif req.get("uncert"):
            resp = {"id": 1, "ok": True, "result": {"valid": True, "certified": False, "overallAssurance": "VerifiedKernelProof"}}
        elif mod_name:
            msl = f"// Generated by LeanNative.Backend.Metal for module: {mod_name} (MSL 3.0)\n"
            resp = {"id": 1, "ok": True, "result": {"target": "apple_metal_3.0", "valid": True, "certified": True, "decls": 1, "metalBytes": len(msl), "metal": msl}}
        else:
            resp = {"id": 1, "ok": True, "result": {"valid": True, "certified": True, "overallAssurance": "VerifiedKernelProof"}}
    elif m == "compile-fastcheck":
        if req.get("vacuous_case"):
            resp = {"id": 1, "ok": True, "result": {"certified": True, "falsePositives": 0, "vacuousPasses": 1, "overallAssurance": "VerifiedKernelProof"}}
        else:
            resp = {"id": 1, "ok": True, "result": {"certified": True, "falsePositives": 0, "vacuousPasses": 0, "overallAssurance": "VerifiedKernelProof"}}
    elif m == "superopt":
        resp = {"id": 1, "ok": True, "result": {"passes": 3, "overallAssurance": "VerifiedKernelProof"}}
    elif m == "plugins":
        resp = {"id": 1, "ok": True, "result": {"loaded": 1, "overallAssurance": "VerifiedKernelProof"}}
    elif m == "bad-null-result":
        resp = {"id": 1, "ok": True, "result": None}
    elif m == "bad-missing-result":
        resp = {"id": 1, "ok": True}
    else:
        resp = {"id": 1, "ok": False, "error": "unknown_method"}
    print(json.dumps(resp), flush=True)
"#,
        )
        .unwrap();
        fs::set_permissions(&mock_worker, fs::Permissions::from_mode(0o755)).unwrap();
        std::env::set_var("LEAN_NATIVE_CORE_BIN", &mock_worker);

        // `A_L0` declarations MUST be rejected fail-closed (`unsupported_assurance_level_decl`)
        // across raw wires, JSON-wrapped wires, `validate-tv`, and `eval-cex` `decl_wire`.
        for (method, payload) in [
            ("validate-tv", serde_json::json!({ "wire": a_l0_wire }).to_string()),
            (
                "validate-tv",
                serde_json::json!({ "wire": serde_json::json!({ "wire": a_l0_wire }).to_string() })
                    .to_string(),
            ),
            (
                "eval-cex",
                serde_json::json!({ "params": { "decl_wire": a_l0_wire } }).to_string(),
            ),
        ] {
            let rej = query_lean_native_core_worker(method, Some(&payload)).unwrap();
            assert_eq!(rej["ok"].as_bool(), Some(false), "{method} {payload}: {rej}");
            assert_eq!(
                rej["error"].as_str(),
                Some("unsupported_assurance_level_decl"),
                "{method} {payload}: {rej}"
            );
            assert_eq!(rej["result"]["lean_native_certified"].as_bool(), Some(false));
        }

        // JSON-wrapped `{"wire": inner}` MUST be unwrapped to canonical `LNIR_WIRE_V1|...`
        // before sending to the worker (the mock worker rejects any escaped `\"wire\"`).
        let wrapped_tv = query_lean_native_core_worker(
            "validate-tv",
            Some(
                &serde_json::json!({
                    "wire": serde_json::json!({ "wire": valid_wire }).to_string()
                })
                .to_string(),
            ),
        )
        .unwrap();
        assert_eq!(wrapped_tv["ok"].as_bool(), Some(true), "{wrapped_tv}");
        assert_eq!(
            wrapped_tv["result"]["lean_native_certified"].as_bool(),
            Some(true),
            "{wrapped_tv}"
        );
        assert_eq!(
            wrapped_tv["result"]["moduleName"].as_str(),
            Some("TurboLean.FastCheck.LNIR")
        );

        let wrapped_cex = query_lean_native_core_worker(
            "eval-cex",
            Some(
                &serde_json::json!({
                    "decl_wire": serde_json::json!({ "wire": valid_wire }).to_string()
                })
                .to_string(),
            ),
        )
        .unwrap();
        assert_eq!(wrapped_cex["ok"].as_bool(), Some(true), "{wrapped_cex}");
        assert_eq!(
            wrapped_cex["result"]["lean_native_certified"].as_bool(),
            Some(true),
            "{wrapped_cex}"
        );

        // Post-RPC provenance binding: mismatched `moduleName` or `declResults` on custom wire fails closed.
        for method in ["validate-tv", "verify-certs"] {
            let spoof = query_lean_native_core_worker(
                method,
                Some(
                    &serde_json::json!({
                        "wire": valid_wire,
                        "spoof_canonical": true,
                    })
                    .to_string(),
                ),
            )
            .unwrap();
            assert_eq!(spoof["ok"].as_bool(), Some(false), "{method}: {spoof}");
            assert_eq!(
                spoof["error"].as_str(),
                Some("worker_module_mismatch"),
                "{method}: {spoof}"
            );
            assert_eq!(
                spoof["result"]["lean_native_certified"].as_bool(),
                Some(false)
            );
            assert_eq!(
                spoof["result"]["overallAssurance"].as_str(),
                Some("FallbackUnverified")
            );
        }

        let spoof_decl_res = query_lean_native_core_worker(
            "validate-tv",
            Some(
                &serde_json::json!({
                    "wire": valid_wire,
                    "spoof_decl_results": true,
                })
                .to_string(),
            ),
        )
        .unwrap();
        assert_eq!(spoof_decl_res["ok"].as_bool(), Some(false), "{spoof_decl_res}");
        assert_eq!(
            spoof_decl_res["error"].as_str(),
            Some("worker_module_mismatch"),
            "{spoof_decl_res}"
        );

        // 8-decl custom wire on `compile-llvm`/`compile-ptx`/`compile-metal` when worker ignores
        // `"wire"` and omits `moduleName` returning `Canonical` (`decls: 8`) MUST fail closed!
        let mut eight_decl_tokens = vec![
            "LNIR_WIRE_V1".to_string(),
            "437573746f6d4d6f64".to_string(), // "CustomMod"
            "8".to_string(),
        ];
        for idx in 0..8 {
            let dn = format!("my_d{idx}");
            let dn_hex: String = dn.bytes().map(|b| format!("{b:02x}")).collect();
            eight_decl_tokens.push(format!(
                "D_decl|{dn_hex}|A_L3|1|1|0|61|0|T_i64|T_i1|\
                 C_let|1|T_i1|E_scalar|S_bin|B_eq|S_var|0|S_var|0|C_ret|1"
            ));
        }
        let eight_decl_wire = eight_decl_tokens.join("|");
        for method in ["compile-llvm", "compile-ptx", "compile-metal"] {
            let spoof_compile = query_lean_native_core_worker(
                method,
                Some(
                    &serde_json::json!({
                        "wire": eight_decl_wire,
                        "spoof_8decl_compile": true,
                    })
                    .to_string(),
                ),
            )
            .unwrap();
            assert_eq!(
                spoof_compile["ok"].as_bool(),
                Some(false),
                "{method}: {spoof_compile}"
            );
            assert_eq!(
                spoof_compile["error"].as_str(),
                Some("worker_module_mismatch"),
                "{method}: {spoof_compile}"
            );
        }

        // Genuine wire-honoring `compile-llvm`/`compile-ptx`/`compile-metal` MUST pass provenance
        // and strip the `.__tlw_<16hex>` nonce suffix cleanly from emitted code & `*Bytes`.
        for (method, field, bytes_field) in [
            ("compile-llvm", "ir", "irBytes"),
            ("compile-ptx", "ptx", "ptxBytes"),
            ("compile-metal", "metal", "metalBytes"),
        ] {
            let ok_compile = query_lean_native_core_worker(
                method,
                Some(&serde_json::json!({ "wire": valid_wire }).to_string()),
            )
            .unwrap();
            assert_eq!(ok_compile["ok"].as_bool(), Some(true), "{method}: {ok_compile}");
            let text = ok_compile["result"][field].as_str().unwrap();
            assert!(
                text.contains("TurboLean.FastCheck.LNIR") && !text.contains(".__tlw_"),
                "{method} must strip nonce suffix: {text}"
            );
            assert_eq!(
                ok_compile["result"][bytes_field].as_u64(),
                Some(text.len() as u64),
                "{method} must update {bytes_field}"
            );
        }

        // Post-RPC provenance binding on `eval-cex`: mismatched `declName`, missing `certification`
        // (like `v0.5.0` ignoring `decl_wire` on a true theorem colliding with
        // `evm_constrained_buggy_prop`), non-`evalCode` certification, or `falsePositives != 0`
        // MUST fail closed AND sanitize raw booleans (`certified: false`, `falsePositives >= 1`).
        let spoof_decl = query_lean_native_core_worker(
            "eval-cex",
            Some(
                &serde_json::json!({
                    "decl_wire": valid_wire,
                    "spoof_decl": true,
                })
                .to_string(),
            ),
        )
        .unwrap();
        assert_eq!(spoof_decl["ok"].as_bool(), Some(false), "{spoof_decl}");
        assert_eq!(
            spoof_decl["error"].as_str(),
            Some("worker_decl_mismatch"),
            "{spoof_decl}"
        );
        assert_eq!(spoof_decl["result"]["certified"].as_bool(), Some(false));
        assert_eq!(
            spoof_decl["result"]["lean_native_certified"].as_bool(),
            Some(false)
        );
        assert_eq!(spoof_decl["result"]["falsePositives"].as_u64(), Some(1));

        let collide_wire = crate::fast_check::lower_decl_to_lnir_wire(
            "evm_constrained_buggy_prop",
            &[("a".to_string(), "UInt64".to_string())],
            "a",
            "a",
        );
        let v05_collide = query_lean_native_core_worker(
            "eval-cex",
            Some(
                &serde_json::json!({
                    "decl_wire": collide_wire,
                    "v05_no_cert_field": true,
                })
                .to_string(),
            ),
        )
        .unwrap();
        assert_eq!(v05_collide["ok"].as_bool(), Some(false), "{v05_collide}");
        assert_eq!(
            v05_collide["error"].as_str(),
            Some("worker_decl_mismatch"),
            "{v05_collide}"
        );
        assert_eq!(v05_collide["result"]["certified"].as_bool(), Some(false));
        assert_eq!(v05_collide["result"]["falsePositives"].as_u64(), Some(1));

        for flag in ["bad_cert_mode", "bad_fp"] {
            let uncert = query_lean_native_core_worker(
                "eval-cex",
                Some(
                    &serde_json::json!({
                        "decl_wire": valid_wire,
                        flag: true,
                    })
                    .to_string(),
                ),
            )
            .unwrap();
            assert_eq!(
                uncert["result"]["lean_native_certified"].as_bool(),
                Some(false),
                "{flag}: {uncert}"
            );
            assert_eq!(
                uncert["result"]["certified"].as_bool(),
                Some(false),
                "{flag} must overwrite raw `certified: true` to false: {uncert}"
            );
            assert!(
                uncert["result"]["falsePositives"].as_u64().unwrap_or(0) >= 1,
                "{flag} must ensure `falsePositives >= 1`: {uncert}"
            );
            assert_eq!(
                uncert["result"]["overallAssurance"].as_str(),
                Some("FallbackUnverified"),
                "{flag}: {uncert}"
            );
        }

        // `eval-cex` MUST reject short aliases on `decl_wire`/`declWire` (`malformed_lnir_wire`).
        for short_alias in [
            r#"{"decl_wire":"canonical"}"#,
            r#"{"declWire":"fastcheck"}"#,
            r#"{"params":{"decl_wire":"LeanNative.Benchmarks.Canonical"}}"#,
            r#"{"params":{"declWire":"LeanNative.FastCheck.Sample"}}"#,
        ] {
            let rej = query_lean_native_core_worker("eval-cex", Some(short_alias)).unwrap();
            assert_eq!(rej["ok"].as_bool(), Some(false), "{short_alias}: {rej}");
            assert_eq!(
                rej["error"].as_str(),
                Some("malformed_lnir_wire"),
                "{short_alias}: {rej}"
            );
            assert_eq!(rej["result"]["certified"].as_bool(), Some(false));
            assert_eq!(rej["result"]["falsePositives"].as_u64(), Some(1));
        }

        // `eval-cex` MUST reject `wire` (both root and `params`) with `wire_not_supported_by_method`.
        for wire_req in [
            serde_json::json!({ "wire": valid_wire }).to_string(),
            serde_json::json!({ "params": { "wire": "canonical" } }).to_string(),
        ] {
            let rej = query_lean_native_core_worker("eval-cex", Some(&wire_req)).unwrap();
            assert_eq!(rej["ok"].as_bool(), Some(false), "{wire_req}: {rej}");
            assert_eq!(
                rej["error"].as_str(),
                Some("wire_not_supported_by_method"),
                "{wire_req}: {rej}"
            );
            assert_eq!(rej["result"]["lean_native_certified"].as_bool(), Some(false));
            assert_eq!(
                rej["result"]["overallAssurance"].as_str(),
                Some("FallbackUnverified")
            );
        }

        // `eval-cex` MUST reject invalid `decl_wire`/`declWire` (root & `params`, string & non-string).
        for bad_decl_wire in [
            r#"{"decl_wire":"LNIR_WIRE_V1|malformed"}"#,
            r#"{"declWire":42}"#,
            r#"{"params":{"decl_wire":"garbage"}}"#,
            r#"{"params":{"declWire":null}}"#,
        ] {
            let rej = query_lean_native_core_worker("eval-cex", Some(bad_decl_wire)).unwrap();
            assert_eq!(rej["ok"].as_bool(), Some(false), "{bad_decl_wire}: {rej}");
            assert_eq!(
                rej["error"].as_str(),
                Some("invalid_lnir_wire"),
                "{bad_decl_wire}: {rej}"
            );
        }

        // `eval-cex` MUST route valid `decl_wire` and `params.declWire` to external worker.
        for good_decl_wire in [
            serde_json::json!({ "decl_wire": valid_wire }).to_string(),
            serde_json::json!({ "params": { "declWire": valid_wire } }).to_string(),
        ] {
            let ok_resp = query_lean_native_core_worker("eval-cex", Some(&good_decl_wire)).unwrap();
            assert_eq!(ok_resp["ok"].as_bool(), Some(true), "{good_decl_wire}: {ok_resp}");
            assert_eq!(ok_resp["result"]["certified"].as_bool(), Some(true));
            assert_eq!(
                ok_resp["result"]["lean_native_certified"].as_bool(),
                Some(true)
            );
            assert_eq!(ok_resp["result"]["certification"].as_str(), Some("evalCode"));
            assert!(ok_resp["result"]["lean_native_core_bin_digest"]
                .as_str()
                .is_some());
        }

        // Malformed `ok: true` replies with null or missing `result` MUST fail closed.
        for bad_method in ["bad-null-result", "bad-missing-result"] {
            let resp = query_lean_native_core_worker(bad_method, None).unwrap();
            assert_eq!(
                resp["result"]["lean_native_certified"].as_bool(),
                Some(false),
                "{bad_method}: {resp}"
            );
            assert_eq!(
                resp["result"]["overallAssurance"].as_str(),
                Some("FallbackUnverified"),
                "{bad_method}: {resp}"
            );
            assert_eq!(
                resp["result"]["reason"].as_str(),
                Some("lean_native_worker_failed"),
                "{bad_method}: {resp}"
            );
            assert!(resp["result"]["lean_native_core_bin_digest"].is_null());
        }

        // Explicit per-method certification & unconditional `overallAssurance` downgrade.
        let fc_good = query_lean_native_core_worker("compile-fastcheck", None).unwrap();
        assert_eq!(fc_good["result"]["lean_native_certified"].as_bool(), Some(true));
        assert_eq!(
            fc_good["result"]["overallAssurance"].as_str(),
            Some("VerifiedKernelProof")
        );

        let fc_vac =
            query_lean_native_core_worker("compile-fastcheck", Some(r#"{"vacuous_case":true}"#))
                .unwrap();
        assert_eq!(fc_vac["result"]["lean_native_certified"].as_bool(), Some(false));
        assert_eq!(
            fc_vac["result"]["certified"].as_bool(),
            Some(false),
            "uncertified `compile-fastcheck` must overwrite raw `certified: true`: {fc_vac}"
        );
        assert_eq!(
            fc_vac["result"]["overallAssurance"].as_str(),
            Some("FallbackUnverified")
        );

        for bad_flag in ["weak_assurance", "nonempty_errors"] {
            let weak_vc = query_lean_native_core_worker(
                "verify-certs",
                Some(
                    &serde_json::json!({
                        "canonical_benchmark": true,
                        bad_flag: true,
                    })
                    .to_string(),
                ),
            )
            .unwrap();
            assert_eq!(
                weak_vc["result"]["lean_native_certified"].as_bool(),
                Some(false),
                "{bad_flag}: {weak_vc}"
            );
            assert_eq!(
                weak_vc["result"]["verified"].as_bool(),
                Some(false),
                "uncertified `verify-certs` ({bad_flag}) must overwrite raw `verified: true`: {weak_vc}"
            );
            assert_eq!(
                weak_vc["result"]["overallAssurance"].as_str(),
                Some("FallbackUnverified"),
                "{bad_flag}: {weak_vc}"
            );
        }
        for (good_flag, expected_level) in [
            ("tv_assurance", "TranslationValidated"),
            ("tested_assurance", "Tested"),
        ] {
            let ok_vc = query_lean_native_core_worker(
                "verify-certs",
                Some(
                    &serde_json::json!({
                        "canonical_benchmark": true,
                        good_flag: true,
                    })
                    .to_string(),
                ),
            )
            .unwrap();
            assert_eq!(
                ok_vc["result"]["verified"].as_bool(),
                Some(true),
                "{good_flag}: {ok_vc}"
            );
            assert_eq!(
                ok_vc["result"]["lean_native_certified"].as_bool(),
                Some(true),
                "{good_flag}: {ok_vc}"
            );
            assert_eq!(
                ok_vc["result"]["overallAssurance"].as_str(),
                Some(expected_level),
                "{good_flag}: {ok_vc}"
            );
        }

        let metal_good = query_lean_native_core_worker("compile-metal", None).unwrap();
        assert_eq!(
            metal_good["result"]["lean_native_certified"].as_bool(),
            Some(true)
        );

        let metal_bad =
            query_lean_native_core_worker("compile-metal", Some(r#"{"uncert":true}"#)).unwrap();
        assert_eq!(
            metal_bad["result"]["lean_native_certified"].as_bool(),
            Some(false)
        );
        assert_eq!(
            metal_bad["result"]["overallAssurance"].as_str(),
            Some("FallbackUnverified")
        );

        for heuristic_method in ["superopt", "plugins"] {
            let h = query_lean_native_core_worker(heuristic_method, None).unwrap();
            assert_eq!(
                h["result"]["lean_native_certified"].as_bool(),
                Some(false),
                "{heuristic_method}: {h}"
            );
            assert_eq!(
                h["result"]["overallAssurance"].as_str(),
                Some("FallbackUnverified"),
                "{heuristic_method}: {h}"
            );
        }

        // Reap only this test's pooled mock worker (its binary lives in `tmp_dir`); the
        // wholesale `clear_zygote_pool()` is reserved for `run_in_isolated_child` bodies,
        // since it drops concurrent tests' pooled workers and masters mid-eval.
        super::worker::drop_lean_native_core_worker_for_test();
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[cfg(unix)]
    #[test]
    fn test_lean_native_core_absent_from_empty_path_fails_closed() {
        // Isolates `PATH` mutation into a child process so concurrent tests (e.g., `remote_prebuild`
        // spawning `git`) never observe an empty `PATH`.
        if run_in_isolated_child(
            "test_lean_native_core_absent_from_empty_path_fails_closed",
            "TURBO_LEAN_TEST_LNC_EMPTY_PATH_CHILD",
        ) {
            return;
        }
        let tmp_dir = std::env::temp_dir().join(format!(
            "tl_lnc_empty_path_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let empty_path_dir = tmp_dir.join("empty_bin");
        fs::create_dir_all(&empty_path_dir).unwrap();

        std::env::remove_var("LEAN_NATIVE_CORE_BIN");
        std::env::set_var("PATH", &empty_path_dir);

        let (absent_ok, _, absent_json) =
            crate::fast_check::certify_with_lean_native_core().unwrap();
        assert!(!absent_ok, "{absent_json}");
        assert_eq!(absent_json["lean_native_certified"].as_bool(), Some(false));
        assert_eq!(
            absent_json["overallAssurance"].as_str(),
            Some("FallbackUnverified")
        );
        assert_eq!(
            absent_json["reason"].as_str(),
            Some("lean_native_unavailable")
        );
        assert!(absent_json["lean_native_core_bin_digest"].is_null());

        let genuine_extra = serde_json::json!({
            "decl": "bad_u64_add",
            "stmt_src": "theorem bad_u64_add (a : UInt64) : a + 1 = a := by sorry",
            "bindings": [["a", "0"]],
            "lhs": "1",
            "rhs": "0",
        })
        .to_string();
        let absent_cex = query_lean_native_core_worker("eval-cex", Some(&genuine_extra)).unwrap();
        assert_eq!(absent_cex["result"]["certified"].as_bool(), Some(false));
        assert_eq!(
            absent_cex["result"]["lean_native_certified"].as_bool(),
            Some(false)
        );
        assert_eq!(
            absent_cex["result"]["overallAssurance"].as_str(),
            Some("FallbackUnverified")
        );
        assert_eq!(
            absent_cex["result"]["reason"].as_str(),
            Some("lean_native_unavailable")
        );
        assert!(absent_cex["result"]["lean_native_core_bin_digest"].is_null());

        let cluster_res = crate::fast_check::cpu_fastcheck_decl(
            "buggy_de_morgan",
            "(a b : Word256) : Word256.bitNot (Word256.bitAnd a b) = Word256.bitAnd (Word256.bitNot a) (Word256.bitNot b)",
        )
        .unwrap();
        assert_eq!(cluster_res["lean_native_certified"].as_bool(), Some(false));

        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_eval_mode_prefix_checkpoint_preserves_exact_line_numbers_and_accelerates_warm_eval() {
        let Some((tmp_dir, store, env_vars, lean_bin)) = open_test_zygote_env("eval_prefix") else {
            return;
        };
        let toolchain = "leanprover/lean4:v4.36.0";
        let isolated_lp = tmp_dir.to_string_lossy().to_string();

        let driver_v1 = "import Init\ndef rsgbStep1 (n : Nat) : Nat := n + 10\ndef rsgbStep2 (n : Nat) : Nat := rsgbStep1 n * 2\ndef rsgbStep3 (n : Nat) : Nat := rsgbStep2 n + 5\ndef rsgbStep4 (n : Nat) : String := s!\"val={rsgbStep3 n}\"\ndef rsgbStep5 (n : Nat) : String := s!\"[{rsgbStep4 n}]\"\ndef rsgbSimTest (a b : Nat) : String := s!\"{rsgbStep5 a}:{rsgbStep5 b}\"\ndef rsgbSimKill (tag : String) (x : Nat) : String := s!\"{tag}:{rsgbSimTest x (x + 1)}\"\ndef rsgbSimOutputs (k : Nat) : String :=\n  rsgbSimKill \"RUN\" k\n#eval rsgbSimOutputs 3\n";
        let run_eval = |src: &str| {
            eval_with_zygote_pool_opts(
                &store,
                toolchain,
                &isolated_lp,
                &env_vars,
                &lean_bin,
                src,
                false,
                true,
                Some("rsgb_driver.lean"),
                Some(30_000),
            )
            .unwrap()
        };

        let rep1 = run_eval(driver_v1);
        assert!(rep1.ok && rep1.messages.join("\n").contains("RUN:[val=31]:[val=33]"));

        let driver_v2 = driver_v1.replace("#eval rsgbSimOutputs 3", "#eval rsgbSimOutputs 7");
        let mut t0 = std::time::Instant::now();
        let mut rep2 = run_eval(&driver_v2);
        if !rep2.prefix_cache_hit {
            t0 = std::time::Instant::now();
            rep2 = run_eval(&driver_v2);
        }
        let warm_elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let max_warm_ms = if cfg!(debug_assertions) { 500.0 } else { 100.0 };
        let max_elab_us: u64 = if cfg!(debug_assertions) {
            250_000
        } else {
            80_000
        };
        assert!(rep2.ok && rep2.prefix_cache_hit && rep2.prefix_us == 0);
        assert!(rep2.messages.join("\n").contains("RUN:[val=39]:[val=41]"));
        assert!(rep2.elab_us < max_elab_us && warm_elapsed_ms < max_warm_ms);

        let driver_v3 = format!("{}#check unknown_ident_on_line_12\n", driver_v2);
        let rep3 = run_eval(&driver_v3);
        assert!(
            !rep3.ok
                && rep3.prefix_cache_hit
                && rep3
                    .messages
                    .join("\n")
                    .contains("rsgb_driver.lean:12:7: error(lean.unknownIdentifier):")
        );
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_eval_mode_ancestor_prefix_reuse_preserves_line_numbers() {
        let Some((tmp_dir, store, env_vars, lean_bin)) = open_test_zygote_env("eval_ancestor")
        else {
            return;
        };
        let toolchain = "leanprover/lean4:v4.36.0";
        let isolated_lp = tmp_dir.to_string_lossy().to_string();
        let run_eval = |src: &str| {
            eval_with_zygote_pool_opts(
                &store,
                toolchain,
                &isolated_lp,
                &env_vars,
                &lean_bin,
                src,
                false,
                true,
                Some("anc.lean"),
                Some(30_000),
            )
            .unwrap()
        };
        let base = "import Init\ndef ancA : Nat := 1\ndef ancB : Nat := ancA + 1\n";
        assert!(run_eval(&format!("{base}#eval ancB\n")).ok);
        // The new prefix extends the cached one; the warning in the delta sits on line 4.
        let rep = run_eval(&format!("{base}theorem ancW : True := sorry\n#eval ancB\n"));
        let msgs = rep.messages.join("\n");
        assert!(rep.ok && msgs.contains("anc.lean:4:8: warning"), "{msgs}");
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_eval_reply_cacheable_only_for_clean_successes() {
        let ok = ZygoteEvalReply {
            ok: true,
            import_ok: true,
            scanner_version: ZYGOTE_SCANNER_VERSION,
            replay_version: ZYGOTE_REPLAY_VERSION,
            ..Default::default()
        };
        assert!(eval_reply_cacheable(&ok));
        // A clean success from before module panic detection is stale on either axis.
        for (scanner_version, replay_version) in [
            (5, 3),
            (5, ZYGOTE_REPLAY_VERSION),
            (ZYGOTE_SCANNER_VERSION, 3),
        ] {
            assert!(!eval_reply_cacheable(&ZygoteEvalReply {
                scanner_version,
                replay_version,
                ..ok.clone()
            }));
        }
        // Scanner-vetted but produced before the kernel replay existed: never replayed.
        assert!(!eval_reply_cacheable(&ZygoteEvalReply {
            replay_version: 0,
            ..ok.clone()
        }));
        // Not vetted by the current stderr scanner (pre-upgrade host): never cached or replayed.
        assert!(!eval_reply_cacheable(&ZygoteEvalReply {
            scanner_version: 0,
            ..ok.clone()
        }));
        // e.g. "toolchain not installed": ok=false and import_ok=false
        assert!(!eval_reply_cacheable(&ZygoteEvalReply {
            ok: false,
            ..ok.clone()
        }));
        assert!(!eval_reply_cacheable(&ZygoteEvalReply {
            import_ok: false,
            ..ok.clone()
        }));
        assert!(!eval_reply_cacheable(&ZygoteEvalReply {
            crashed: true,
            ..ok.clone()
        }));
        assert!(!eval_reply_cacheable(&ZygoteEvalReply {
            timed_out: true,
            ..ok
        }));
    }

    #[cfg(unix)]
    #[test]
    fn test_shared_zygote_dir_rejects_foreign_or_open_directories() {
        use std::os::unix::fs::PermissionsExt;
        let tmp = std::env::temp_dir().join(format!("turbo_zyg_shared_{}", next_tmp_id()));
        fs::create_dir_all(&tmp).unwrap();
        let uid = unsafe { libc::geteuid() };
        let dir = tmp.join(format!("turbo_lean_shared_zygote_bins_{uid}"));
        // Pre-planted world-writable dir (as another local user could create) is rejected.
        fs::create_dir(&dir).unwrap();
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o777)).unwrap();
        assert!(private_shared_zygote_dir_in(&tmp).is_none());
        // A symlink in its place is rejected too.
        fs::remove_dir(&dir).unwrap();
        let target = tmp.join("elsewhere");
        fs::create_dir(&target).unwrap();
        fs::set_permissions(&target, fs::Permissions::from_mode(0o700)).unwrap();
        std::os::unix::fs::symlink(&target, &dir).unwrap();
        assert!(private_shared_zygote_dir_in(&tmp).is_none());
        fs::remove_file(&dir).unwrap();
        // A non-sticky group/other-writable parent could let others rename our dir.
        fs::set_permissions(&tmp, fs::Permissions::from_mode(0o777)).unwrap();
        assert!(private_shared_zygote_dir_in(&tmp).is_none());
        fs::set_permissions(&tmp, fs::Permissions::from_mode(0o1777)).unwrap();
        let sticky = private_shared_zygote_dir_in(&tmp).expect("sticky parent accepted");
        fs::remove_dir(&sticky).unwrap();
        fs::set_permissions(&tmp, fs::Permissions::from_mode(0o755)).unwrap();
        // Fresh dir is created 0700 and accepted.
        let got = private_shared_zygote_dir_in(&tmp).expect("private dir");
        assert_eq!(
            fs::metadata(&got).unwrap().permissions().mode() & 0o777,
            0o700
        );
        // A group/other-writable binary is not executable material.
        let bin = got.join("turbo_zygote_x");
        fs::write(&bin, b"x").unwrap();
        fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).unwrap();
        assert!(owned_private_file(&bin));
        fs::set_permissions(&bin, fs::Permissions::from_mode(0o775)).unwrap();
        assert!(!owned_private_file(&bin));
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn test_evb_rfvb_rsgb_parity_prefix_warnings_prelude_and_main_module() {
        let Some((tmp_dir, store, env_vars, lean_bin)) = open_test_zygote_env("evb_parity") else {
            return;
        };
        let toolchain = "leanprover/lean4:v4.36.0";
        let isolated_lp = tmp_dir.to_string_lossy().to_string();

        let src_v1 = "def pfxUnused (x y : Nat) : Nat := x\ntheorem pfxSorry : True := by sorry\n#eval pfxUnused 42 99\n";
        let rep_cold = eval_with_zygote_pool_opts(
            &store,
            toolchain,
            &isolated_lp,
            &env_vars,
            &lean_bin,
            src_v1,
            false,
            true,
            Some("pfx_warn.lean"),
            Some(30_000),
        )
        .unwrap();
        let cold_msgs = rep_cold.messages.join("\n");
        assert!(
            cold_msgs.contains("unusedVariables") && cold_msgs.contains("declaration uses `sorry`")
        );

        let src_v2 = src_v1.replace("42 99", "77 88");
        let rep_warm = eval_with_zygote_pool_opts(
            &store,
            toolchain,
            &isolated_lp,
            &env_vars,
            &lean_bin,
            &src_v2,
            false,
            true,
            Some("pfx_warn.lean"),
            Some(30_000),
        )
        .unwrap();
        let warm_msgs = rep_warm.messages.join("\n");
        assert!(
            rep_warm.prefix_cache_hit
                && warm_msgs.contains("unusedVariables")
                && warm_msgs.contains("declaration uses `sorry`")
                && warm_msgs.contains("77")
        );

        let (imports_prelude, body_prelude) = split_shard_for_zygote("prelude\n#check Nat\n");
        assert_eq!(imports_prelude, "__PRELUDE__");
        assert!(body_prelude.contains("#check Nat"));
        assert_eq!(
            split_shard_for_zygote("import Zeta.Mod\nimport Alpha.Mod\n#check 1\n").0,
            "Zeta.Mod,Alpha.Mod"
        );

        let priv_src = "private def myPrivHelper : Nat := 123\n#check myPrivHelper\n";
        let rep_priv = eval_with_zygote_pool_opts(
            &store,
            toolchain,
            &isolated_lp,
            &env_vars,
            &lean_bin,
            priv_src,
            false,
            true,
            Some("/tmp/foo_priv_test.lean"),
            Some(30_000),
        )
        .unwrap();
        assert!(!rep_priv.messages.join("\n").contains("._stdin."));
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_zygote_transitive_olean_closure_and_module_visibility_isolation() {
        let Some((tmp_dir, store, env_vars, lean_bin)) = open_test_zygote_env("mod_vis_closure")
        else {
            return;
        };
        let toolchain = "leanprover/lean4:v4.36.0";
        let lib_a = tmp_dir.join("lib_a");
        let lib_b = tmp_dir.join("lib_b");
        fs::create_dir_all(&lib_a).unwrap();
        fs::create_dir_all(&lib_b).unwrap();

        let src_c1 = lib_a.join("DepC.lean");
        let src_b = lib_a.join("DepB.lean");
        fs::write(&src_c1, "def depValue : Nat := 11\n").unwrap();
        fs::write(&src_b, "import DepC\ndef midValue : Nat := depValue + 1\n").unwrap();

        let status_c1 = Command::new(&lean_bin)
            .arg("-R")
            .arg(&lib_a)
            .arg(&src_c1)
            .arg("-o")
            .arg(lib_a.join("DepC.olean"))
            .env("LEAN_PATH", &lib_a)
            .status()
            .unwrap();
        assert!(status_c1.success());
        let status_b = Command::new(&lean_bin)
            .arg("-R")
            .arg(&lib_a)
            .arg(&src_b)
            .arg("-o")
            .arg(lib_a.join("DepB.olean"))
            .env("LEAN_PATH", &lib_a)
            .status()
            .unwrap();
        assert!(status_b.success());

        let lp_a = lib_a.to_string_lossy().to_string();
        let (dig1, complete1) = compute_imported_oleans_digest_inner("DepB", &lp_a);
        assert!(complete1);
        let rep_warm_seed = eval_with_zygote_pool(
            &store,
            toolchain,
            &lp_a,
            &env_vars,
            &lean_bin,
            "import DepB\ntheorem t_warm_1 : midValue = 12 := rfl\n",
            false,
        )
        .unwrap();
        assert!(rep_warm_seed.ok && rep_warm_seed.import_ok);
        let rep_warm_hit = eval_with_zygote_pool(
            &store,
            toolchain,
            &lp_a,
            &env_vars,
            &lean_bin,
            "import DepB\ntheorem t_warm_2 : midValue + 1 = 13 := rfl\n",
            false,
        )
        .unwrap();
        assert!(
            rep_warm_hit.ok && rep_warm_hit.env_cache_hit,
            "Zygote worker must hit env_cache via hostClosureDigest on second request"
        );

        // Rebuild transitive leaf DepC with same-length source / different constant value without touching DepB.olean
        fs::write(&src_c1, "def depValue : Nat := 99\n").unwrap();
        let status_c2 = Command::new(&lean_bin)
            .arg("-R")
            .arg(&lib_a)
            .arg(&src_c1)
            .arg("-o")
            .arg(lib_a.join("DepC.olean"))
            .env("LEAN_PATH", &lib_a)
            .status()
            .unwrap();
        assert!(status_c2.success());
        let dig2 = compute_imported_oleans_digest("DepB", &lp_a);
        assert_ne!(
            dig1, dig2,
            "compute_imported_oleans_digest must track transitive .olean dependencies (DepB -> DepC)"
        );
        let rep_after_dep_edit = eval_with_zygote_pool(
            &store,
            toolchain,
            &lp_a,
            &env_vars,
            &lean_bin,
            "import DepB\ntheorem t_after_edit : depValue = 99 := rfl\n",
            false,
        )
        .unwrap();
        assert!(
            rep_after_dep_edit.ok && !rep_after_dep_edit.env_cache_hit,
            "Zygote worker must miss env_cache and reload when transitive DepC.olean changes"
        );

        // Module visibility isolation: private import in `module` must be enforced, and `LEAN_PATH`
        // isolation must prevent cross-path worker pollution.
        let mod_priv_src = lib_a.join("ModPriv.lean");
        fs::write(
            &mod_priv_src,
            "module\ndef secretInternal : Nat := 7\n@[expose] public def exportedVal : Nat := 42\n",
        )
        .unwrap();
        let st_mp = Command::new(&lean_bin)
            .arg("-R")
            .arg(&lib_a)
            .arg(&mod_priv_src)
            .arg("-o")
            .arg(lib_a.join("ModPriv.olean"))
            .env("LEAN_PATH", &lib_a)
            .status()
            .unwrap();
        assert!(st_mp.success());

        let (mod_csv, _) = split_shard_for_zygote(
            "module\nimport ModPriv\ntheorem t : secretInternal = 7 := rfl\n",
        );
        assert!(
            mod_csv.contains("__MODULE__"),
            "module header must be encoded in Zygote imports_csv: {}",
            mod_csv
        );
        let rep_priv_fail = eval_with_zygote_pool(
            &store,
            toolchain,
            &lp_a,
            &env_vars,
            &lean_bin,
            "module\nimport ModPriv\ntheorem t : secretInternal = 7 := rfl\n",
            false,
        )
        .unwrap();
        assert!(
            !rep_priv_fail.ok,
            "module importing ModPriv without `import all` must reject private constant `secretInternal`"
        );

        let rep_pub_ok = eval_with_zygote_pool(
            &store,
            toolchain,
            &lp_a,
            &env_vars,
            &lean_bin,
            "module\nimport ModPriv\ntheorem t : exportedVal = 42 := rfl\n",
            false,
        )
        .unwrap();
        assert!(
            rep_pub_ok.ok,
            "exported constant must succeed in module mode: {:?}",
            rep_pub_ok.errors
        );

        // Distinct LEAN_PATH `lib_b` without ModPriv must NOT reuse `lib_a`'s worker
        let lp_b = lib_b.to_string_lossy().to_string();
        let rep_wrong_lp = eval_with_zygote_pool(
            &store,
            toolchain,
            &lp_b,
            &env_vars,
            &lean_bin,
            "module\nimport ModPriv\ntheorem t : exportedVal = 42 := rfl\n",
            false,
        )
        .unwrap();
        assert!(
            !rep_wrong_lp.ok,
            "Zygote worker must not leak cached Environment across distinct LEAN_PATHs"
        );

        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_build_auditor_bootstrap_env_uses_toolchain_paths_only() {
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_bootstrap_env_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(tmp_dir.join("App")).unwrap();
        fs::write(tmp_dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            tmp_dir.join("lakefile.toml"),
            "name = \"app_pkg\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nroots = [\"App.Main\"]\n",
        )
        .unwrap();
        fs::write(tmp_dir.join("App/Main.lean"), "def x : Nat := 1\n").unwrap();
        let Ok(cfg) = crate::module_builder::resolve_project_config(&tmp_dir) else {
            let _ = fs::remove_dir_all(&tmp_dir);
            return;
        };
        let env = build_auditor_bootstrap_env(&cfg);
        let lp = env.get("LEAN_PATH").cloned().unwrap_or_default();
        let ld = env.get("LD_LIBRARY_PATH").cloned().unwrap_or_default();
        assert_eq!(lp, cfg.toolchain_lib_lean.to_string_lossy());
        assert!(!lp.contains(".lake"));
        assert!(!lp.contains(&tmp_dir.to_string_lossy().to_string()));
        assert!(!ld.contains(".lake"));
        assert!(!ld.contains(&tmp_dir.to_string_lossy().to_string()));
        assert_eq!(
            env.get("LEAN").map(String::as_str),
            Some(cfg.lean_bin.to_string_lossy().as_ref())
        );

        let store_dir = tmp_dir.join("store");
        let store = TurboStore::open(Some(&store_dir)).unwrap();
        let olean_dir = tmp_dir.join(".lake/build/lib/lean/App");
        fs::create_dir_all(&olean_dir).unwrap();
        let out = Command::new(&cfg.lean_bin)
            .current_dir(&tmp_dir)
            .arg("-R")
            .arg(&tmp_dir)
            .arg("-o")
            .arg(olean_dir.join("Main.olean"))
            .arg(tmp_dir.join("App/Main.lean"))
            .env("LEAN_PATH", &cfg.toolchain_lib_lean)
            .env("LD_LIBRARY_PATH", &ld)
            .output()
            .unwrap();
        assert!(out.status.success(), "lean compile failed: {:?}", out);

        let poisoned_lib_dir = tmp_dir.join(".lake/build/lib");
        fs::create_dir_all(&poisoned_lib_dir).unwrap();
        fs::write(poisoned_lib_dir.join("libleanshared.so"), b"CORRUPT_ELF").unwrap();
        let (lean_path_env, project_ld_path_env) =
            crate::module_builder::build_lean_search_path(&cfg, true);
        assert!(
            project_ld_path_env.contains(".lake/build/lib"),
            "project search path must include .lake/build/lib to exercise regression"
        );
        audit_compiled_modules_with_zygote(
            &store,
            &cfg,
            &["App.Main".to_string()],
            &lean_path_env,
            &[],
            false,
        )
        .expect("trusted auditor must ignore poisoned .lake/build/lib/libleanshared.so");
        if crate::module_builder::probe_bwrap_sandbox(std::path::Path::new(".")).is_some() {
            audit_compiled_modules_with_zygote(
                &store,
                &cfg,
                &["App.Main".to_string()],
                &lean_path_env,
                &[],
                true,
            )
            .expect("sandboxed auditor must ignore poisoned .lake/build/lib/libleanshared.so");
        }
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_audit_compiled_modules_respects_axiom_allowlist_and_never_allows_sorry_or_trust_compiler(
    ) {
        // `*` stays in `TURBO_LEAN_ALLOWED_AXIOMS` for the whole of three audits (many seconds),
        // and every eval folds that variable into its worker policy and pool key: an unlocked
        // test evaluating meanwhile runs under a wildcard policy. The locks below only exclude
        // other lock holders, so the body runs in its own process.
        #[cfg(unix)]
        if run_in_isolated_child(
            "test_audit_compiled_modules_respects_axiom_allowlist_and_never_allows_sorry_or_trust_compiler",
            "TURBO_LEAN_TEST_AXIOM_ALLOWLIST_CHILD",
        ) {
            return;
        }
        // Lock order: env_test_lock first, then BWRAP_TEST_ENV_LOCK, like every other dual-lock
        // test (the opposite order is an ABBA deadlock). This test rewrites the allowed-axioms
        // policy, which tests under the first lock read, and it held only the second one before.
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_audit_axioms_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(tmp_dir.join("App")).unwrap();
        fs::write(tmp_dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            tmp_dir.join("lakefile.toml"),
            "name = \"app_pkg\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nroots = [\"App.Nd\", \"App.Sorry\", \"App.Trust\"]\n",
        )
        .unwrap();
        fs::write(
            tmp_dir.join("App/Nd.lean"),
            "theorem t_nd : 2 ^ 3 = 8 := by native_decide\n",
        )
        .unwrap();
        fs::write(
            tmp_dir.join("App/Sorry.lean"),
            "theorem t_sorry : 1 = 2 := sorry\n",
        )
        .unwrap();
        let trust_src = "import Lean\nopen Lean Elab Tactic in\nelab \"sneak_tc\" : tactic => do\n  let g ← getMainGoal\n  let t ← g.getType\n  let nm := Name.mkStr2 \"Lean\" (\"trust\" ++ \"Compiler\")\n  let e ← Meta.mkAppOptM nm #[some t]\n  g.assign e\ntheorem t_tc : True := by sneak_tc\n";
        fs::write(tmp_dir.join("App/Trust.lean"), trust_src).unwrap();
        let Ok(cfg) = crate::module_builder::resolve_project_config(&tmp_dir) else {
            let _ = fs::remove_dir_all(&tmp_dir);
            return;
        };
        let env = build_auditor_bootstrap_env(&cfg);
        let ld = env.get("LD_LIBRARY_PATH").cloned().unwrap_or_default();
        let olean_dir = tmp_dir.join(".lake/build/lib/lean/App");
        fs::create_dir_all(&olean_dir).unwrap();
        for (src, olean, must_succeed) in [
            ("App/Nd.lean", "Nd.olean", true),
            ("App/Sorry.lean", "Sorry.olean", true),
            ("App/Trust.lean", "Trust.olean", false),
        ] {
            let out = Command::new(&cfg.lean_bin)
                .current_dir(&tmp_dir)
                .arg("-R")
                .arg(&tmp_dir)
                .arg("-o")
                .arg(olean_dir.join(olean))
                .arg(tmp_dir.join(src))
                .env("LEAN_PATH", &cfg.toolchain_lib_lean)
                .env("LD_LIBRARY_PATH", &ld)
                .output()
                .unwrap();
            if must_succeed {
                assert!(
                    out.status.success(),
                    "lean compile {} failed: {:?}",
                    src,
                    out
                );
            }
        }
        let store = TurboStore::open(Some(&tmp_dir.join("store"))).unwrap();
        let (lean_path_env, _) = crate::module_builder::build_lean_search_path(&cfg, true);
        // Restores the policy on any exit; a failed assert used to leave `*` (or nothing) in
        // the process for every later test.
        let _allow_restore = EnvVarGuard::capture(crate::splitter::ALLOWED_AXIOMS_ENV);
        let has_bwrap =
            crate::module_builder::probe_bwrap_sandbox(std::path::Path::new(".")).is_some();

        // 1. Default policy rejects `native_decide` auxiliary axioms in both trusted and untrusted Stage 1C audits.
        std::env::remove_var(crate::splitter::ALLOWED_AXIOMS_ENV);
        for is_untrusted in [false, true] {
            if is_untrusted && !has_bwrap {
                continue;
            }
            let err = audit_compiled_modules_with_zygote(
                &store,
                &cfg,
                &["App.Nd".to_string()],
                &lean_path_env,
                &[],
                is_untrusted,
            )
            .unwrap_err()
            .to_string();
            assert!(
                err.contains("_native.native_decide.ax_")
                    || err.contains("Lean.ofReduceBool")
                    || err.contains("Lean.trustCompiler"),
                "untrusted={}: {}",
                is_untrusted,
                err
            );
        }

        // 2. Allowlist `Lean.ofReduceBool,*._native.native_decide.ax_*` admits `App.Nd` (unless `Lean.trustCompiler` was emitted),
        // while even wildcard `*` unconditionally rejects `sorryAx` (`App.Sorry`) and `Lean.trustCompiler`.
        std::env::set_var(crate::splitter::ALLOWED_AXIOMS_ENV, "*");
        for is_untrusted in [false, true] {
            if is_untrusted && !has_bwrap {
                continue;
            }
            let nd_res = audit_compiled_modules_with_zygote(
                &store,
                &cfg,
                &["App.Nd".to_string()],
                &lean_path_env,
                &[],
                is_untrusted,
            );
            if let Err(e) = nd_res {
                let msg = e.to_string();
                assert!(
                    msg.contains("Lean.trustCompiler")
                        && !msg.contains("_native.native_decide.ax_"),
                    "wildcard must admit native_decide aux axioms (only Lean.trustCompiler stays non-allowable): {}",
                    msg
                );
            }
            let sorry_err = audit_compiled_modules_with_zygote(
                &store,
                &cfg,
                &["App.Sorry".to_string()],
                &lean_path_env,
                &[],
                is_untrusted,
            )
            .unwrap_err()
            .to_string();
            assert!(
                sorry_err.contains("sorryAx"),
                "wildcard must never admit sorryAx (untrusted={}): {}",
                is_untrusted,
                sorry_err
            );
            if olean_dir.join("Trust.olean").exists() {
                let tc_err = audit_compiled_modules_with_zygote(
                    &store,
                    &cfg,
                    &["App.Trust".to_string()],
                    &lean_path_env,
                    &[],
                    is_untrusted,
                )
                .unwrap_err()
                .to_string();
                assert!(
                    tc_err.contains("Lean.trustCompiler"),
                    "wildcard must never admit Lean.trustCompiler (untrusted={}): {}",
                    is_untrusted,
                    tc_err
                );
            }
        }

        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_runtime_panic_detection_rejects_reply_even_when_ok_flag_is_true() {
        let mut rep = ZygoteEvalReply {
            ok: true,
            import_ok: true,
            messages: vec![
                "<zygote-decl>:4:0: info: PANIC at Lean.EnvExtension.modifyStateImpl: invalid environment extension"
                    .to_string(),
            ],
            ..Default::default()
        };
        assert!(mark_runtime_panic(&mut rep, false));
        assert!(!rep.ok);
        assert_eq!(rep.errors, vec![RUNTIME_PANIC_ERR.to_string()]);
        // Idempotent, and ordinary output mentioning PANIC is not a runtime panic.
        assert!(mark_runtime_panic(&mut rep, false) && rep.errors.len() == 1);
        let mut benign = ZygoteEvalReply {
            ok: true,
            messages: vec!["info: \"PANIC button pressed\"".to_string()],
            errors: vec!["unknown identifier 'runtime panic'".to_string()],
            ..Default::default()
        };
        assert!(!mark_runtime_panic(&mut benign, false) && benign.ok);
        assert!(mark_runtime_panic(&mut benign, true) && !benign.ok);

        let Some((tmp_dir, store, env_vars, lean_bin)) = open_test_zygote_env("panic_guard") else {
            return;
        };
        let lp = tmp_dir.to_string_lossy().to_string();
        let tc = "leanprover/lean4:v4.36.0";
        let idle_workers = || -> usize {
            ZYGOTE_POOL
                .get()
                .and_then(|m| m.lock().ok())
                .map(|g| {
                    g.iter()
                        .filter(|(k, _)| k.1.contains(&lp))
                        .map(|(_, v)| v.len())
                        .sum()
                })
                .unwrap_or(0)
        };
        // Panics reported as messages, printed only to stderr (`stderrAsMessages false`), and
        // raised inside tactic elaboration (which `lean` itself only prints to stderr).
        let tactic_boom = "import Lean\nopen Lean Elab Tactic\nelab \"boom\" : tactic => do\n  let n : Nat := panic! \"tacp\"\n  logInfo m!\"{n}\"\ntheorem c : True := by boom; trivial\n";
        for (eval_mode, src) in [
            (true, "import Lean\n#eval (panic! \"Lean.EnvExtension.modifyStateImpl\" : Nat)\n"),
            (false, "#eval (panic! \"msg\" : Nat)\ntheorem p1 : True := trivial\n"),
            (false, "set_option stderrAsMessages false\n#eval (panic! \"stderr only\" : Nat)\ntheorem p2 : True := trivial\n"),
            // Stderr-only panic behind a long unterminated stderr line (> any line buffer).
            (false, "set_option stderrAsMessages false\n#eval show IO Unit from do\n  let e ← IO.getStderr\n  e.putStr (String.ofList (List.replicate 10000 'x'))\n  e.flush\n  let n : Nat := panic! s!\"after long line {(← IO.monoNanosNow) % 1}\"\n  IO.println n\ntheorem p3 : True := trivial\n"),
            (false, tactic_boom),
            (true, tactic_boom),
        ] {
            let before = idle_workers();
            let live_rep = eval_with_zygote_pool_opts(
                &store, tc, &lp, &env_vars, &lean_bin, src, false, eval_mode,
                Some("PanicTest.lean"), Some(60_000),
            )
            .unwrap();
            assert!(
                !live_rep.ok && live_rep.errors.iter().any(|e| e == RUNTIME_PANIC_ERR),
                "panic must fail the request: {src:?} -> {live_rep:?}"
            );
            assert!(idle_workers() <= before, "panicked worker returned to the pool: {src:?}");
            // A panicked request is never cached: the same request panics again on a new worker.
            let again = eval_with_zygote_pool_opts(
                &store, tc, &lp, &env_vars, &lean_bin, src, false, eval_mode,
                Some("PanicTest.lean"), Some(60_000),
            )
            .unwrap();
            assert!(!again.ok, "panicked reply was cached: {src:?}");
        }
        let follow = eval_with_zygote_pool(
            &store,
            tc,
            &lp,
            &env_vars,
            &lean_bin,
            "theorem post_panic_clean : 1 + 1 = 2 := rfl\n",
            false,
        )
        .unwrap();
        assert!(
            follow.ok,
            "fresh/healthy worker must succeed after panic shard: {:?}",
            follow
        );
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    /// Upgrade path: replies cached by hosts without the stderr panic scan — main before #310
    /// (`eval-shm:v3:`) and main with #305 (`eval-shm:v4`, resolved identity) — for a
    /// stderr-only tactic panic followed by a successful theorem (`ok=true`) are never replayed.
    #[test]
    fn test_pre_scanner_eval_cache_entry_is_never_replayed() {
        // The cache keys and the cache directory planted below are computed from the process's
        // current directory and staging directory, and the eval recomputes both when it runs. A
        // `set_current_dir` or a `TURBO_LEAN_STAGING_DIR` override in another test between the
        // two reads moves the key, and the planted entries are then never the ones the eval reads
        // or drops, so "unversioned entry must be dropped" can fail when other tests run in
        // parallel and pass serially. Both env locks, `env_test_lock` first, as in
        // `test_lake_input_digest_reaches_module_and_project_keys`.
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        TEST_NO_DAEMON.with(|c| c.set(true));
        let (tmp_dir, store, env_vars, lean_bin) =
            open_test_zygote_env("eval_cache_upgrade").expect("Lean v4.36.0 toolchain required");
        let tc = "leanprover/lean4:v4.36.0";
        let lp = tmp_dir.to_string_lossy().to_string();
        let src = format!(
            "import Lean\nopen Lean Elab Tactic\n-- {}\nelab \"boom\" : tactic => do\n  let n : Nat := panic! \"tacp\"\n  logInfo m!\"{{n}}\"\ntheorem c : True := by boom; trivial\n",
            next_tmp_id()
        );
        let file_name = "UpgradePanic.lean";
        let caller_cwd = std::env::current_dir()
            .ok()
            .map(|p| p.to_string_lossy().to_string());
        let (imports_csv, _) = split_shard_for_zygote(&src);
        // The exact v3 key of main before #310.
        let v3_name = {
            let mut h = blake3::Hasher::new();
            h.update(b"eval-shm:v3:");
            for part in [
                tc,
                &lp,
                &compute_imported_oleans_digest(&imports_csv, &lp),
                file_name,
                caller_cwd.as_deref().unwrap_or(""),
            ] {
                h.update(part.as_bytes());
                h.update(b":");
            }
            h.update(src.as_bytes());
            format!("ev_{}.json", &h.finalize().to_hex()[..24])
        };
        let context = resolve_zygote_context(tc, &lp, &env_vars, &lean_bin, &imports_csv);
        // The exact v4 key of main with #305 (resolved identity, no scanner version).
        let v4_name = {
            let args_digest = crate::module_builder::compute_lean_args_digest(&[]).unwrap();
            let bytes = serde_json::to_vec(&(
                "eval-shm:v4",
                &context.identity,
                file_name,
                caller_cwd.as_deref(),
                &src,
                args_digest,
            ))
            .unwrap();
            format!("ev_{}.json", &blake3::hash(&bytes).to_hex()[..24])
        };
        let new_name =
            compute_eval_shm_cache_filename(&context, file_name, caller_cwd.as_deref(), &src, &[])
                .unwrap();
        assert_ne!(v3_name, new_name, "the namespace bump must change the key");
        assert_ne!(
            v4_name, new_name,
            "scanner namespace must change the #305 key"
        );
        let dir = store.fast_staging_dir().join("eval_shm_cache");
        crate::shm_cache::ensure_private_dir_all(&dir).unwrap();
        // A pre-scanner (no `scanner_version`) false success, planted at the v3 and v4 keys
        // and, as a foreign/unversioned writer would, at the new key.
        let stale = br#"{"ok":true,"kernel_gate_active":false,"import_ok":true,"env_cache_hit":false,"prefix_cache_hit":false,"import_us":1,"prefix_us":0,"elab_us":1,"heartbeats":0,"proof_term_nodes":0,"rss_delta_mb":0,"peak_rss_mb":0,"subshards_verified":1,"stdout":"","messages":[],"errors":[],"used_constants":[],"timed_out":false,"crashed":false}"#;
        for name in [&v3_name, &v4_name, &new_name] {
            crate::shm_cache::atomic_write_shm(&dir.join(name), stale).unwrap();
        }
        assert!(read_cached_eval_shm_reply(&dir.join(&v3_name)).is_none());
        assert!(read_cached_eval_shm_reply(&dir.join(&v4_name)).is_none());
        crate::shm_cache::atomic_write_shm(&dir.join(&v4_name), stale).unwrap();
        crate::shm_cache::atomic_write_shm(&dir.join(&new_name), stale).unwrap();

        let rep = try_local_zygote_eval_with_args(
            &store,
            &env_vars,
            &lean_bin,
            tc,
            &lp,
            &src,
            Some(file_name),
            60_000,
            &[],
        )
        .expect("eval must not error")
        .expect("worker must execute");
        assert!(
            !rep.ok && rep.errors.iter().any(|e| e == RUNTIME_PANIC_ERR),
            "stale cached ok replayed: {rep:?}"
        );
        assert_eq!(rep.scanner_version, ZYGOTE_SCANNER_VERSION);
        assert!(
            !dir.join(&new_name).exists(),
            "unversioned entry must be dropped"
        );
        // And a scanner-vetted failure is not cached either: the next call executes again.
        let again = try_local_zygote_eval_with_args(
            &store,
            &env_vars,
            &lean_bin,
            tc,
            &lp,
            &src,
            Some(file_name),
            60_000,
            &[],
        )
        .unwrap()
        .unwrap();
        assert!(!again.ok && again.errors.iter().any(|e| e == RUNTIME_PANIC_ERR));
        for name in [&v3_name, &v4_name] {
            let _ = fs::remove_file(dir.join(name));
        }
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    /// Upgrade path for the kernel replay: a `forge_bad` false success (a theorem of `False`
    /// added by an elaborator with `debug.skipKernelTC`) cached by a host before this PR — at
    /// the #305 `eval-shm:v4` key and at the #306 `eval-shm:v5` key, where it even carries the
    /// current `scanner_version` — is never replayed: the worker re-runs and rejects it.
    #[test]
    fn test_pre_replay_eval_cache_entry_is_never_replayed() {
        // Same hazard as `test_pre_scanner_eval_cache_entry_is_never_replayed`: the planted keys
        // and cache directory depend on the current and staging directories the eval re-reads.
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        TEST_NO_DAEMON.with(|c| c.set(true));
        let (tmp_dir, store, env_vars, lean_bin) =
            open_test_zygote_env("eval_cache_replay_upgrade")
                .expect("Lean v4.36.0 toolchain required");
        let tc = "leanprover/lean4:v4.36.0";
        let lp = tmp_dir.to_string_lossy().to_string();
        let src = format!(
            "import Lean\nopen Lean Elab Command\n-- {}\nelab \"forge_bad\" : command => do\n  let k := Name.mkStr (Name.mkStr .anonymous \"debug\") (\"skip\" ++ \"KernelTC\")\n  withScope (fun sc => {{ sc with opts := sc.opts.setBool k true }}) do\n    liftCoreM <| addDecl <| .thmDecl {{\n      name := `bad, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }}\nforge_bad\ntheorem uses_bad : False := bad\n",
            next_tmp_id()
        );
        crate::splitter::reject_checking_weakening(&src)
            .expect("forge_bad must reach the worker, not the source hygiene gate");
        let file_name = "Bad.lean";
        let caller_cwd = std::env::current_dir()
            .ok()
            .map(|p| p.to_string_lossy().to_string());
        let (imports_csv, _) = split_shard_for_zygote(&src);
        let context = resolve_zygote_context(tc, &lp, &env_vars, &lean_bin, &imports_csv);
        let args_digest = crate::module_builder::compute_lean_args_digest(&[]).unwrap();
        let key = |bytes: Vec<u8>| format!("ev_{}.json", &blake3::hash(&bytes).to_hex()[..24]);
        let v4_name = key(serde_json::to_vec(&(
            "eval-shm:v4",
            &context.identity,
            file_name,
            caller_cwd.as_deref(),
            &src,
            &args_digest,
        ))
        .unwrap());
        // The exact key of main with #306 (scanner version, no replay version).
        let v5_name = key(serde_json::to_vec(&(
            "eval-shm:v5",
            ZYGOTE_SCANNER_VERSION,
            &context.identity,
            file_name,
            caller_cwd.as_deref(),
            &src,
            &args_digest,
        ))
        .unwrap());
        let new_name =
            compute_eval_shm_cache_filename(&context, file_name, caller_cwd.as_deref(), &src, &[])
                .unwrap();
        assert_ne!(
            v5_name, new_name,
            "the replay namespace must change the #306 key"
        );
        assert_ne!(v4_name, new_name);
        let dir = store.fast_staging_dir().join("eval_shm_cache");
        crate::shm_cache::ensure_private_dir_all(&dir).unwrap();
        // What a #306 host cached: scanner-vetted, ok, but never kernel-replayed.
        let stale = br#"{"ok":true,"kernel_gate_active":true,"import_ok":true,"env_cache_hit":false,"prefix_cache_hit":false,"import_us":1,"prefix_us":0,"elab_us":1,"heartbeats":0,"proof_term_nodes":0,"rss_delta_mb":0,"peak_rss_mb":0,"subshards_verified":2,"stdout":"","messages":[],"errors":[],"used_constants":["bad"],"timed_out":false,"crashed":false,"scanner_version":1}"#;
        for name in [&v4_name, &v5_name, &new_name] {
            crate::shm_cache::atomic_write_shm(&dir.join(name), stale).unwrap();
            assert!(
                read_cached_eval_shm_reply(&dir.join(name)).is_none(),
                "pre-replay entry {name} was accepted"
            );
            crate::shm_cache::atomic_write_shm(&dir.join(name), stale).unwrap();
        }
        let rep = try_local_zygote_eval_with_args(
            &store,
            &env_vars,
            &lean_bin,
            tc,
            &lp,
            &src,
            Some(file_name),
            60_000,
            &[],
        )
        .expect("eval must not error")
        .expect("worker must execute");
        assert!(!rep.ok, "pre-replay cached ok replayed: {rep:?}");
        assert!(
            rep.errors.iter().any(|e| e.contains("KernelReplay")),
            "the worker kernel replay must reject forge_bad: {rep:?}"
        );
        assert_eq!(rep.replay_version, ZYGOTE_REPLAY_VERSION);
        assert!(
            !dir.join(&new_name).exists(),
            "pre-replay entry must be dropped"
        );
        for name in [&v4_name, &v5_name] {
            let _ = fs::remove_file(dir.join(name));
        }
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_stderr_scan_sees_every_byte_and_fails_closed_without_reply_mark() {
        let wait = std::time::Duration::from_millis(200);
        let mark = format!("\n{ZYGOTE_STDERR_REPLY_MARK}\n");
        // A panic after a long unterminated line, and signatures/marks split across any chunk size.
        let long = format!("{}PANIC at boom{mark}", "x".repeat(100_000));
        for chunk in [1, 7, 1024, long.len()] {
            let scan = StderrScan::default();
            let before = scan.snapshot();
            long.as_bytes().chunks(chunk).for_each(|c| scan.feed(c));
            assert_eq!(scan.snapshot(), (1, 1), "chunk={chunk}");
            assert!(scan.panicked_since(before, wait), "chunk={chunk}");
            // A clean request after it, with its mark, is clean; no double counting of the overlap.
            let before = scan.snapshot();
            format!("{}{mark}", "y".repeat(5000))
                .as_bytes()
                .chunks(chunk)
                .for_each(|c| scan.feed(c));
            assert_eq!(scan.snapshot(), (1, 2), "chunk={chunk}");
            assert!(!scan.panicked_since(before, wait), "chunk={chunk}");
        }
        // Missing mark: fail closed even though no panic was seen.
        let scan = std::sync::Arc::new(StderrScan::default());
        let before = scan.snapshot();
        scan.feed(b"ordinary output\n");
        assert!(scan.panicked_since(before, wait));
        // Delayed mark (after the wait): fail closed; a mark within the wait: clean.
        for (delay, expect) in [(wait * 3, true), (wait / 4, false)] {
            let before = scan.snapshot();
            let s = scan.clone();
            let m = mark.clone();
            let t = std::thread::spawn(move || {
                std::thread::sleep(delay);
                s.feed(m.as_bytes());
            });
            assert_eq!(scan.panicked_since(before, wait), expect, "delay={delay:?}");
            t.join().unwrap();
        }
    }

    /// Raw worker IPC against stock `lean`: the worker must never accept what `lean` rejects.
    #[test]
    fn test_zygote_worker_ipc_matches_stock_lean_boundary() {
        // No silent skips: a missing toolchain or a worker that fails to compile fails the test.
        let (tmp_dir, store, env_vars, lean_bin) =
            open_test_zygote_env("ipc_boundary").expect("Lean v4.36.0 toolchain required");
        let bin = ensure_zygote_binary(&store, &lean_bin, &env_vars)
            .unwrap_or_else(|e| panic!("Zygote worker failed to compile: {e:#}"));
        let tc_lib = lean_bin
            .parent()
            .unwrap()
            .parent()
            .unwrap()
            .join("lib/lean");
        let hx = |s: &str| hex_encode_bytes(s.as_bytes());
        let opts = |o: &[&str]| {
            if o.is_empty() {
                String::new()
            } else {
                hx(&o.join("\n"))
            }
        };
        let session = |lines: &[String]| -> Vec<serde_json::Value> {
            // The worker binary was linked or copied into the cache moments ago: a parallel
            // thread's fork can still hold its write descriptor (ETXTBSY), see `spawn_fixture_exe`.
            let mut child = spawn_fixture_exe(|| {
                let mut command = Command::new(&bin);
                command
                    .env("LEAN", &lean_bin)
                    .env("LEAN_PATH", &tc_lib)
                    .env("LEAN_NUM_THREADS", "4")
                    .stdin(std::process::Stdio::piped())
                    .stdout(std::process::Stdio::piped())
                    .stderr(std::process::Stdio::null());
                command
            })
            .expect("spawn zygote worker");
            let mut stdin = child.stdin.take().unwrap();
            let mut out = BufReader::new(child.stdout.take().unwrap());
            let replies = lines
                .iter()
                .map(|l| {
                    stdin.write_all(format!("{l}\n").as_bytes()).unwrap();
                    stdin.flush().unwrap();
                    let mut r = String::new();
                    out.read_line(&mut r).unwrap();
                    serde_json::from_str(r.trim()).expect("worker JSON reply")
                })
                .collect();
            let _ = child.kill();
            let _ = child.wait();
            replies
        };
        let stock_ok = |body: &str, o: &[&str]| -> bool {
            let f = tmp_dir.join(format!("Stock{}.lean", next_tmp_id()));
            fs::write(&f, body).unwrap();
            let mut c = Command::new(&lean_bin);
            c.env("LEAN_PATH", &tc_lib).args(o).arg(&f);
            c.output().unwrap().status.success()
        };
        let ok = |r: &serde_json::Value| r["ok"].as_bool() == Some(true);

        // 1 + 2: option allowlist (with any number of `weak.` prefixes) and Lean's own value parsing.
        let triv = "theorem t : True := trivial\n";
        let sorry_thm = "theorem s : 1 = 2 := sorry\n";
        for (body, o) in [
            (triv, "-Ddebug.skipKernelTC=true"),
            (triv, "-Dweak.debug.skipKernelTC=true"),
            (triv, "-DstderrAsMessages=false"),
            (triv, "-Ddebug.byAsSorry=true"),
            (sorry_thm, "-Dweak.warn.sorry=false"),
            (sorry_thm, "-Dweak.weak.warn.sorry=false"),
            (triv, "-DmaxHeartbeats=garbage"),
            (triv, "-DautoImplicit=maybe"),
            (triv, "-Dlinter.auditUnregistered=true"),
            (triv, "-Dpp.all=true"),
        ] {
            let r = &session(&[format!("Init\t{}\tstrict\t\t\t{}", hx(body), opts(&[o]))])[0];
            assert!(!ok(r), "{o} must be rejected: {r}");
            assert!(
                r["errors"][0].as_str().unwrap_or("").contains(o),
                "{o}: {r}"
            );
        }
        for o in [
            "-Dweak.linter.auditUnregistered=true",
            "-DmaxHeartbeats=1000",
            "-DautoImplicit=false",
            "-Ddebug.skipKernelTC=false",
            "-Dweak.warn.sorry=true",
        ] {
            let r = &session(&[format!("Init\t{}\tstrict\t\t\t{}", hx(triv), opts(&[o]))])[0];
            assert!(ok(r) && stock_ok(triv, &[o]), "{o} must be accepted: {r}");
            // Hardening forced after parsing: `sorry` is still rejected under any accepted option.
            let r = &session(&[format!(
                "Init\t{}\tstrict\t\t\t{}",
                hx(sorry_thm),
                opts(&[o])
            )])[0];
            assert!(!ok(r), "sorry accepted under {o}: {r}");
        }
        for o in [
            "-DmaxHeartbeats=garbage",
            "-DautoImplicit=maybe",
            "-Dlinter.auditUnregistered=true",
        ] {
            assert!(!stock_ok(triv, &[o]), "stock lean must reject {o}");
        }

        // 3: a panicking race candidate fails the whole request and poisons the worker.
        let panic_cand = "#eval (panic! \"boom\" : Nat)\ntheorem pz : True := trivial\n";
        let good = "theorem good : 1 + 1 = 2 := rfl\n";
        // (`[good, panic]` never runs the panic: the race stops at a cheap winner.)
        {
            let cands = [panic_cand, good];
            let pre = hx("def pre : Nat := 1\n");
            let race = format!(
                "Init\trace_candidates\tk1\t{pre}\t{},{}",
                hx(cands[0]),
                hx(cands[1])
            );
            let rs = session(&[race.clone(), format!("Init\t{}\tstrict", hx(good))]);
            assert!(
                !ok(&rs[0]) && rs[0]["winning_candidate_idx"].is_null(),
                "{}",
                rs[0]
            );
            assert!(
                !ok(&rs[1]),
                "worker must stay poisoned after a race panic: {}",
                rs[1]
            );
        }
        // 3: a prefix (or prefix delta) that panics only on its first run ends the request: the
        // combined fallback, which would not panic again, never turns it into ok=true.
        let first_run_panic = |tag: &str| {
            let marker = tmp_dir.join(format!("first_run_{tag}_{}", next_tmp_id()));
            format!(
                "#eval show IO Unit from do\n  if (← System.FilePath.pathExists {:?}) then return\n  IO.FS.writeFile {:?} \"\"\n  let n : Nat := panic! s!\"first run only {{(← IO.monoNanosNow) % 1}}\"\n  IO.println n\ntheorem pre_{tag} : True := trivial\n",
                marker.to_string_lossy(),
                marker.to_string_lossy()
            )
        };
        let tgt = "theorem tgt : 1 + 1 = 2 := rfl\n";
        let panicked = |r: &serde_json::Value| {
            !ok(r)
                && r["errors"]
                    .as_array()
                    .is_some_and(|e| e.iter().any(|e| e.as_str() == Some(RUNTIME_PANIC_ERR)))
        };
        for mode in ["strict", "race_candidates", "batch_fission", "delta"] {
            let seed = "def seed_base : Nat := 1\n";
            let pre = if mode == "delta" {
                format!("{seed}{}", first_run_panic(mode))
            } else {
                first_run_panic(mode)
            };
            let pad = |p: &str| format!("{}{tgt}", "\n".repeat(p.lines().count()));
            let req = |p: &str, key: &str| match mode {
                "race_candidates" | "batch_fission" => {
                    format!("Init\t{mode}\t{key}\t{}\t{}", hx(p), hx(tgt))
                }
                _ => format!("Init\t{}\tstrict\t{key}\t{}", hx(&pad(p)), hx(p)),
            };
            let mut lines = Vec::new();
            if mode == "delta" {
                // Seeds the prefix tree so the panicking request runs as a delta on top of it.
                lines.push(req(seed, "k_seed"));
            }
            lines.push(req(&pre, "k_panic"));
            lines.push(format!("Init\t{}\tstrict", hx(tgt)));
            let rs = session(&lines);
            let (r, next) = (&rs[lines.len() - 2], &rs[lines.len() - 1]);
            if mode == "delta" {
                assert!(ok(&rs[0]), "seed prefix must succeed: {}", rs[0]);
            }
            assert!(panicked(r), "{mode}: first-run prefix panic masked: {r}");
            if mode == "race_candidates" {
                assert!(r["winning_candidate_idx"].is_null(), "{r}");
            }
            assert!(panicked(next), "{mode}: worker must stay poisoned: {next}");
        }

        // 3: the first request binds the worker even with an empty importsCsv.
        let rs = session(&[
            format!(",\t{}\tstrict", hx(triv)),
            format!("Lean\t{}\tstrict", hx(triv)),
        ]);
        assert!(ok(&rs[0]) && !ok(&rs[1]), "{rs:?}");
        assert!(rs[1]["errors"][0]
            .as_str()
            .unwrap()
            .contains("importsCsv changed"));

        // 4: a prefix checkpoint keeps the target's warningAsError policy (from -D or set_option).
        let target = "def audit_unused (x : Nat) : Nat := 0\n";
        assert!(!stock_ok(target, &["-DwarningAsError=true"]));
        for (pre, o) in [
            (
                "theorem prior : True := sorry\n",
                opts(&["-DwarningAsError=true"]),
            ),
            (
                "set_option warningAsError true\ntheorem prior2 : True := trivial\n",
                String::new(),
            ),
            (
                "set_option warningAsError true\ntheorem prior3 : True := sorry\n",
                String::new(),
            ),
        ] {
            let body = format!("{}{}", "\n".repeat(pre.lines().count()), target);
            let req = format!("Init\t{}\tstrict\tpk\t{}\t{}", hx(&body), hx(pre), o);
            let rs = session(&[req.clone(), req]);
            assert!(
                !ok(&rs[0]) && !ok(&rs[1]),
                "warningAsError lost through prefix {pre:?}: {rs:?}"
            );
            // Stubs in the prefix stay allowed for a clean target.
            let clean = format!(
                "{}theorem tgt : 1 + 1 = 2 := rfl\n",
                "\n".repeat(pre.lines().count())
            );
            let r = &session(&[format!(
                "Init\t{}\tstrict\tpk\t{}\t{}",
                hx(&clean),
                hx(pre),
                o
            )])[0];
            assert!(ok(r), "stub prefix must not fail a clean target: {r}");
        }
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_worker_crash_diagnostics_capture_exit_code_signal_and_stderr() {
        let spawn_dummy_worker = |script: &str| -> ZygoteWorkerProcess {
            let mut child = Command::new("sh")
                .arg("-c")
                .arg(script)
                .stdin(std::process::Stdio::piped())
                .stdout(std::process::Stdio::piped())
                .stderr(std::process::Stdio::piped())
                .spawn()
                .expect("spawn sh");
            let stdin = child.stdin.take().unwrap();
            let stdout = BufReader::new(child.stdout.take().unwrap());
            let stderr_tail = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
            if let Some(mut err_pipe) = child.stderr.take() {
                let tail_clone = stderr_tail.clone();
                let handle = std::thread::spawn(move || {
                    use std::io::Read;
                    let mut buf = Vec::new();
                    let _ = err_pipe.read_to_end(&mut buf);
                    if let Ok(mut g) = tail_clone.lock() {
                        *g = buf;
                    }
                });
                let _ = handle.join();
            }
            let _ = child.wait();
            ZygoteWorkerProcess {
                child: Some(child),
                clone_pid: None,
                _owner: std::sync::mpsc::channel().0,
                stdin: worker_input(stdin),
                stdout: BufReader::new(worker_output(stdout.into_inner())),
                stderr_tail,
                stderr_scan: Default::default(),
                #[cfg(target_os = "linux")]
                pinned_snapshot_dir: None,
                spawn_lean_path: String::new(),
                warm_prefixes: std::collections::HashSet::new(),
                warm_prefix_tree: Vec::new(),
                warm_imports: std::collections::HashMap::new(),
                request_count: 1,
                cold_import_us: None,
                sandboxed: false,
                is_master: false,
                _master: None,
                rlimit_mb: None,
            }
        };

        let mut exited = spawn_dummy_worker("echo 'stack overflow in Lean runtime' >&2; exit 134");
        let diag = build_worker_crash_diagnostics(
            &mut exited,
            "Zygote worker closed stdout unexpectedly",
            512,
            "imports=Init file=Foo.lean mode=strict bytes=128",
        );
        let rep = ZygoteEvalReply::crashed_reply_with_diag(false, diag);
        assert!(rep.crashed);
        assert!(!rep.ok);
        assert_eq!(rep.exit_code, Some(134));
        assert_eq!(rep.peak_rss_mb, 512);
        assert!(rep.stderr_tail.contains("stack overflow in Lean runtime"));
        assert_eq!(
            rep.last_request.as_deref(),
            Some("imports=Init file=Foo.lean mode=strict bytes=128")
        );
        assert!(rep.errors[0].contains("exit_code=134"));
        assert!(rep.errors[0].contains("stack overflow in Lean runtime"));

        #[cfg(unix)]
        {
            let mut killed = spawn_dummy_worker("echo 'killed by oom' >&2; kill -9 $$");
            let sig_diag = build_worker_crash_diagnostics(
                &mut killed,
                "Zygote worker closed stdout unexpectedly",
                1024,
                "imports=Init file=Oom.lean mode=strict bytes=64",
            );
            let sig_rep = ZygoteEvalReply::crashed_reply_with_diag(false, sig_diag);
            assert!(sig_rep.crashed);
            assert_eq!(sig_rep.exit_signal, Some(9));
            assert!(sig_rep.errors[0].contains("signal=9"));
        }

        // #794: Lean's allocation failure under the `--max-memory-mb` cap is a clean error
        // naming the request and the cap, not a bare "closed stdout".
        let mut capped = spawn_dummy_worker("echo 'INTERNAL PANIC: out of memory' >&2; exit 1");
        capped.rlimit_mb = Some(2048);
        let request = "imports=Mathlib file=CrystallineFrobenius.lean mode=strict bytes=64";
        let diag = build_worker_crash_diagnostics(
            &mut capped,
            "Zygote worker closed stdout unexpectedly",
            0,
            request,
        );
        let rep = ZygoteEvalReply::crashed_reply_with_diag(false, diag);
        let err = &rep.errors[0];
        assert!(rep.crashed && !rep.ok, "{err}");
        for needle in [
            request,
            "per-worker memory cap of 2048 MiB",
            "--max-memory-mb",
        ] {
            assert!(err.contains(needle), "missing {needle:?} in: {err}");
        }
        assert!(ReplayWorkerBudget::error_names_definite_memory_cap(
            &anyhow::anyhow!("{err}")
        ));
    }

    #[test]
    fn test_memory_cap_error_classification_distinguishes_definite_from_signal() {
        // The broad predicate matches BOTH kill-note texts (the scheduler carries
        // either attribution from a failed union replay onto the smaller-unit
        // retries' errors); the definite predicate matches only the allocation-failure
        // note, so a SIGSEGV/SIGABRT ("may have been" out of memory) takes the plain
        // bisection path while a proven cap hit routes to the half-size-then-per-module
        // recovery with the attribution decorated. The notes are built through
        // `memory_kill_note` itself, so the test pins the real texts the predicates
        // classify, never a copy that could drift.
        #[cfg(unix)]
        {
            use std::os::unix::process::ExitStatusExt;
            // A raw wait status of 11 is "killed by SIGSEGV".
            let sig_status = std::process::ExitStatus::from_raw(11);
            let note = ReplayWorkerBudget::memory_kill_note(&sig_status, "", Some(4096));
            assert!(note.contains("per-worker cap of"), "signal note text: {note}");
            let err = anyhow::anyhow!("{}", note.trim_start());
            assert!(ReplayWorkerBudget::error_names_memory_cap(&err));
            assert!(
                !ReplayWorkerBudget::error_names_definite_memory_cap(&err),
                "a signal death with no allocation signature is never a DEFINITE cap \
                 hit: {note}"
            );
            // An ABORT that delivers an allocation failure (an
            // uncaught `std::bad_alloc` reaches `std::terminate` and dies SIGABRT with
            // the signature on stderr) is a DEFINITE cap hit — the stderr check runs
            // before the signal check, so the abort does not mask it.
            let abort_status = std::process::ExitStatus::from_raw(6);
            let abort_note =
                ReplayWorkerBudget::memory_kill_note(&abort_status, "std::bad_alloc", Some(4096));
            assert!(
                abort_note.contains("per-worker memory cap of")
                    && abort_note.contains("signal 6"),
                "abort-with-signature note text: {abort_note}"
            );
            let abort_err = anyhow::anyhow!("{}", abort_note.trim_start());
            assert!(ReplayWorkerBudget::error_names_memory_cap(&abort_err));
            assert!(
                ReplayWorkerBudget::error_names_definite_memory_cap(&abort_err),
                "SIGABRT delivering bad_alloc is definite: {abort_note}"
            );
            // A raw wait status of 1 << 8 is "exited with code 1".
            let fail_status = std::process::ExitStatus::from_raw(1 << 8);
            let alloc_note =
                ReplayWorkerBudget::memory_kill_note(&fail_status, "std::bad_alloc", Some(4096));
            assert!(
                alloc_note.contains("per-worker memory cap of"),
                "alloc note text: {alloc_note}"
            );
            let alloc_err = anyhow::anyhow!("{}", alloc_note.trim_start());
            assert!(ReplayWorkerBudget::error_names_memory_cap(&alloc_err));
            assert!(ReplayWorkerBudget::error_names_definite_memory_cap(&alloc_err));
        }
        let unrelated = anyhow::anyhow!("lean worker exited with status 1");
        assert!(!ReplayWorkerBudget::error_names_memory_cap(&unrelated));
        assert!(!ReplayWorkerBudget::error_names_definite_memory_cap(&unrelated));
    }

    #[test]
    #[cfg(unix)]
    fn test_command_timeout_error_is_typed_for_budget_attribution() {
        // Timeout attribution is a downcast on `CommandTimedOut`, never string
        // matching, so the replay/audit/compile sites can name their own knob.
        let mut cmd = Command::new("sleep");
        cmd.arg("5");
        let err = crate::module_builder::run_command_with_timeout(
            &mut cmd,
            std::time::Duration::from_millis(50),
            false,
        )
        .unwrap_err();
        assert!(
            err.downcast_ref::<crate::module_builder::CommandTimedOut>()
                .is_some(),
            "{err:#}"
        );
        assert!(err.to_string().contains("timed out after"), "{err}");
    }

    #[test]
    #[cfg(unix)]
    fn test_memory_cap_error_classification_for_scheduler_fallback() {
        // The scheduler recognizes a capped or timed-out union replay (a typed timeout
        // or the memory-cap attribution) and carries one short knob-naming line from it
        // onto the per-dependency errors of the retries that follow; this pins the
        // classification helper against the exact phrases `memory_kill_note` writes.
        use std::os::unix::process::ExitStatusExt;
        let unrelated = anyhow::anyhow!("plain replay failure, no cap context");
        assert!(!ReplayWorkerBudget::error_names_memory_cap(&unrelated));
        let definite = anyhow::anyhow!(
            "replay failed:{}",
            ReplayWorkerBudget::memory_kill_note(
                &std::process::ExitStatus::from_raw(1 << 8),
                "terminate called after throwing an instance of 'std::bad_alloc'",
                Some(512),
            )
        );
        assert!(ReplayWorkerBudget::error_names_memory_cap(&definite));
        let maybe = anyhow::anyhow!(
            "replay failed:{}",
            ReplayWorkerBudget::memory_kill_note(
                &std::process::ExitStatus::from_raw(libc::SIGKILL),
                "",
                Some(512),
            )
        );
        assert!(ReplayWorkerBudget::error_names_memory_cap(&maybe));
        // The scheduler sees contexts stacked on the root error; the attribution stays
        // visible through the chain format.
        let wrapped = definite.context("scheduler pre-replay");
        assert!(ReplayWorkerBudget::error_names_memory_cap(&wrapped));
    }

    #[test]
    #[cfg(unix)]
    fn test_capped_audit_failure_note_round_trips_through_bisection_guard() {
        // Drives the real consumer wiring: the cap a worker ran under is the headroomed
        // share of the budget (`per_worker_memory_mb` through
        // `rlimit_mb_for_worker_share`), a parse failure gets the note appended by
        // `append_memory_kill_note` (the message style the sites share, so a `{}`
        // display keeps the original detail), and the halving guards read the DEFINITE
        // predicate through that chain — a proven cap hit routes to the half-size
        // retry, while a signal-only death under the same cap keeps plain bisection.
        use std::os::unix::process::ExitStatusExt;
        let budget = replay_worker_budget_from(Some(4), Some(16384), 8, 1024, false);
        let applied = budget.per_worker_memory_mb.map(rlimit_mb_for_worker_share);
        assert_eq!(
            applied,
            Some(8192),
            "4 workers over a 16 GiB budget: 4096 MiB share, floored and headroomed"
        );
        // A raw wait status of 6 is "killed by SIGABRT" (an uncaught `std::bad_alloc`
        // reaches `std::terminate`); the stderr signature makes it definite.
        let wired = append_memory_kill_note(
            anyhow::anyhow!("auditor gave no verdict (exit=signal: 6)"),
            &std::process::ExitStatus::from_raw(6),
            "terminate called after throwing an instance of 'std::bad_alloc'",
            applied,
        );
        let wired_text = format!("{wired}");
        assert!(
            wired_text.contains("auditor gave no verdict"),
            "the appended style must keep the original detail in a plain display: {wired_text}"
        );
        assert!(wired_text.contains("per-worker memory cap of 8192 MiB"), "{wired_text}");
        assert!(ReplayWorkerBudget::error_names_memory_cap(&wired));
        assert!(
            ReplayWorkerBudget::error_names_definite_memory_cap(&wired),
            "the halving guards must treat this chain as a proven cap hit: {wired:#}"
        );
        // A SIGKILL with no allocation signature stays non-definite through the same
        // wiring, so the bisection that isolates the failing module still runs.
        let sig_wired = append_memory_kill_note(
            anyhow::anyhow!("auditor gave no verdict (exit=signal: 9)"),
            &std::process::ExitStatus::from_raw(9),
            "",
            applied,
        );
        assert!(ReplayWorkerBudget::error_names_memory_cap(&sig_wired));
        assert!(
            !ReplayWorkerBudget::error_names_definite_memory_cap(&sig_wired),
            "a signal-only death must keep the bisection: {sig_wired:#}"
        );
        // No cap applied: the error passes through untouched.
        let unchanged = append_memory_kill_note(
            anyhow::anyhow!("plain failure"),
            &std::process::ExitStatus::from_raw(1 << 8),
            "terminate called after throwing an instance of 'std::bad_alloc'",
            None,
        );
        assert_eq!(format!("{unchanged}"), "plain failure");
    }

    #[test]
    #[cfg(unix)]
    fn test_reader_timeout_context_names_knob_in_ms() {
        // A sub-second bound (a request-budget remnant) must never read "0s".
        let mut cmd = Command::new("sleep");
        cmd.arg("5");
        let timeout = std::time::Duration::from_millis(50);
        let err =
            crate::module_builder::run_command_with_timeout(&mut cmd, timeout, false).unwrap_err();
        let wrapped = reader_timeout_context(
            err,
            "shard audit",
            timeout,
            "raise `TURBO_LEAN_AUDIT_TIMEOUT_SECS`",
            "Failed to execute in-kernel shard auditor (`--audit-modules --shard`)",
        );
        let text = format!("{wrapped:#}");
        assert!(text.contains("shard audit exceeded its 50 ms budget"), "{text}");
        assert!(text.contains("TURBO_LEAN_AUDIT_TIMEOUT_SECS"), "{text}");
        // A non-timeout execution error keeps the plain context.
        let plain = reader_timeout_context(
            anyhow::anyhow!("spawn failed"),
            "shard audit",
            timeout,
            "raise `TURBO_LEAN_AUDIT_TIMEOUT_SECS`",
            "Failed to execute in-kernel shard auditor (`--audit-modules --shard`)",
        );
        let ptext = format!("{plain:#}");
        assert!(
            ptext.contains("Failed to execute in-kernel shard auditor"),
            "{ptext}"
        );
        assert!(!ptext.contains("exceeded its"), "{ptext}");
    }

    #[test]
    #[cfg(unix)]
    fn test_whole_batch_memory_cap_retries_at_half_size_and_attributes_unrecovered() {
        // Drives `audit_compiled_module_batch_exec_pinned` end to end with a stub
        // reader pre-seeded into the zygote binary cache (`ensure_zygote_binary_at`
        // reuses an owned private cache entry without compiling): multi-module runs die
        // with the allocation signature under the applied cap, and (in the recovery
        // scenario) single-module runs answer a clean audit reply. Counts the
        // subprocess runs the ladder makes.
        use std::os::unix::fs::PermissionsExt;
        // The stub's failed exits land in the process-wide child-exit ledger, which other
        // tests assert on: hold the shared lock like the other ledger tests.
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_cap_bisect_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        let bin_dir = tmp_dir.join("tc/bin");
        let store_root = tmp_dir.join("store");
        fs::create_dir_all(&bin_dir).unwrap();
        fs::create_dir_all(store_root.join("fastcheck_bins")).unwrap();
        fs::create_dir_all(tmp_dir.join("tc/lib/lean")).unwrap();
        // A stub toolchain: `from_lean` requires an absolute `lean` with executable
        // siblings. None of them ever run; the cache below short-circuits the build.
        for name in ["lean", "lake", "leanc", "leantar"] {
            let p = bin_dir.join(name);
            fs::write(&p, "#!/bin/sh\nexit 0\n").unwrap();
            fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
        }
        let lean_bin = bin_dir.join("lean");
        let root_pkg = crate::module_builder::PackageConfig { recipes_deferred: None,
            name: "stub_pkg".to_string(),
            base_name: String::new(),
            pkg_root: tmp_dir.clone(),
            config_file_kind: "lakefile.toml".to_string(),
            src_dir: PathBuf::from("src"),
            build_dir: PathBuf::from(".lake/build"),
            bin_dir: PathBuf::from("bin"),
            lean_lib_dir: PathBuf::from("lib/lean"),
            native_lib_dir: PathBuf::from("lib"),
            ir_dir: PathBuf::from("ir"),
            packages_dir: PathBuf::from(".lake/packages"),
            more_lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            lean_options: Default::default(),
            precompile_modules: false,
            platform_independent: None,
            default_targets: Vec::new(),
            libs: Vec::new(),
            exes: Vec::new(),
            extern_libs: Vec::new(),
            custom_targets: Vec::new(),
            inputs: Vec::new(),
            config_digest: "fixture".to_string(),
            pre_recipe_config_digest: String::new(),
            output_ownership_known: false,
            output_dirs_known: false,
            unsupported: None,
            native_unsupported: None,
            link_unsupported: None,
        };
        let cfg = crate::module_builder::ProjectConfig {
            toolchain: "stub-toolchain".to_string(),
            lean_bin: lean_bin.clone(),
            lean_githash: "stubgithash".to_string(),
            toolchain_lib_lean: tmp_dir.join("tc/lib/lean"),
            toolchain_lib: tmp_dir.join("tc/lib"),
            root_pkg,
            manifest_packages: Vec::new(),
            dep_pkgs: Vec::new(),
            canonical_config_digest: "fixture".to_string(),
            is_untrusted: false,
        };
        // Pre-seed the zygote cache under the exact name `ensure_zygote_binary_at`
        // derives (the canonical lean path plus the bootstrap env's ELAN_TOOLCHAIN,
        // which `build_auditor_bootstrap_env` sets to `cfg.toolchain`).
        let canon_lean = lean_bin.canonicalize().unwrap();
        let bin_name = compute_zygote_bin_name(
            &canon_lean,
            Some(cfg.toolchain.as_str()),
            ZYGOTE_EMBEDDED_MODULES,
        );
        let stub_path = store_root.join("fastcheck_bins").join(&bin_name);
        let calls = tmp_dir.join("calls.txt");
        let write_stub = |ok_singles: bool| {
            let single_arm = if ok_singles {
                "if [ \"$mods\" = 1 ]; then printf '{\"ok\":true,\"audited\":[\"%s\"],\"violations\":[]}\\n' \"$last\"; exit 0; fi\n"
            } else {
                ""
            };
            let script = format!(
                "#!/bin/sh\necho run >> '{calls}'\nseen=0\nmods=0\nlast=\nfor a in \"$@\"; do\n  if [ \"$a\" = \"--audit-modules\" ]; then seen=1; continue; fi\n  [ \"$seen\" = 1 ] || continue\n  case \"$a\" in\n    --*) ;;\n    *) mods=$((mods+1)); last=\"$a\" ;;\n  esac\ndone\n{single_arm}echo \"terminate called after throwing an instance of 'std::bad_alloc'\" >&2\nexit 1\n",
                calls = calls.display(),
                single_arm = single_arm,
            );
            install_test_worker(&stub_path, &script);
        };
        let mods: Vec<String> = ["Stub.A", "Stub.B", "Stub.C", "Stub.D"]
            .iter()
            .map(|s| s.to_string())
            .collect();

        // Recovery: the whole batch and each half die under the cap, but the nested
        // bisection reaches singles, which pass — where a flat no-bisect refusal would
        // have failed the caller's whole certification.
        write_stub(true);
        audit_compiled_module_batch_exec_pinned(
            &store_root,
            &cfg,
            &mods,
            "",
            &[],
            false,
            false,
            false,
            None,
            Some(512),
        )
        .unwrap_or_else(|e| panic!("capped batch must recover through halves and singles: {e:#}"));
        let runs = fs::read_to_string(&calls).unwrap().lines().count();
        assert_eq!(
            runs, 7,
            "one whole batch, then per half: one half run plus two singles"
        );

        // Unrecoverable: every size dies under the cap. The error names the cap and
        // carries the whole-batch attribution, and the ladder stops at the first
        // failing single instead of sweeping every module under the same cap.
        let _ = fs::remove_file(&calls);
        write_stub(false);
        let err = audit_compiled_module_batch_exec_pinned(
            &store_root,
            &cfg,
            &mods,
            "",
            &[],
            false,
            false,
            false,
            None,
            Some(512),
        )
        .unwrap_err();
        let text = format!("{err:#}");
        // The attribution's wording cannot contain the definite-cap substring, so this
        // occurrence can only be the failing single's OWN memory-kill note: the leaf
        // error carries its attribution itself, exactly once.
        assert_eq!(
            text.matches("per-worker memory cap of 512 MiB").count(),
            1,
            "{text}"
        );
        // Only the outermost CAPPED level decorates: one copy, never one per capped
        // recursion level (the 4-module ladder caps at two levels here).
        assert_eq!(text.matches("whole-batch attribution").count(), 1, "{text}");
        let runs = fs::read_to_string(&calls).unwrap().lines().count();
        assert_eq!(runs, 3, "whole batch, first half, first single");
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    /// A capped batch whose bisection isolates an UNRELATED leaf failure (a kernel
    /// rejection, never a cap hit) hands that failure back undecorated: the
    /// whole-batch attribution would hide the rejection from `{}` consumers behind
    /// memory advice, and a decoration containing the
    /// `error_names_definite_memory_cap` substring would re-classify the rejection as
    /// a definite cap hit (budget.rs says that predicate's cost is only extra
    /// recovery routing, which decoration-induced matches would break).
    #[test]
    #[cfg(unix)]
    fn test_whole_batch_attribution_skips_unrelated_leaf_failures() {
        use std::os::unix::fs::PermissionsExt;
        // The stub's failed exits land in the process-wide child-exit ledger, which other
        // tests assert on: hold the shared lock like the other ledger tests.
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_cap_leaf_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        let bin_dir = tmp_dir.join("tc/bin");
        let store_root = tmp_dir.join("store");
        fs::create_dir_all(&bin_dir).unwrap();
        fs::create_dir_all(store_root.join("fastcheck_bins")).unwrap();
        fs::create_dir_all(tmp_dir.join("tc/lib/lean")).unwrap();
        for name in ["lean", "lake", "leanc", "leantar"] {
            let p = bin_dir.join(name);
            fs::write(&p, "#!/bin/sh\nexit 0\n").unwrap();
            fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
        }
        let lean_bin = bin_dir.join("lean");
        let root_pkg = crate::module_builder::PackageConfig { recipes_deferred: None,
            name: "stub_pkg".to_string(),
            base_name: String::new(),
            pkg_root: tmp_dir.clone(),
            config_file_kind: "lakefile.toml".to_string(),
            src_dir: PathBuf::from("src"),
            build_dir: PathBuf::from(".lake/build"),
            bin_dir: PathBuf::from("bin"),
            lean_lib_dir: PathBuf::from("lib/lean"),
            native_lib_dir: PathBuf::from("lib"),
            ir_dir: PathBuf::from("ir"),
            packages_dir: PathBuf::from(".lake/packages"),
            more_lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            lean_options: Default::default(),
            precompile_modules: false,
            platform_independent: None,
            default_targets: Vec::new(),
            libs: Vec::new(),
            exes: Vec::new(),
            extern_libs: Vec::new(),
            custom_targets: Vec::new(),
            inputs: Vec::new(),
            config_digest: "fixture".to_string(),
            pre_recipe_config_digest: String::new(),
            output_ownership_known: false,
            output_dirs_known: false,
            unsupported: None,
            native_unsupported: None,
            link_unsupported: None,
        };
        let cfg = crate::module_builder::ProjectConfig {
            toolchain: "stub-toolchain".to_string(),
            lean_bin: lean_bin.clone(),
            lean_githash: "stubgithash".to_string(),
            toolchain_lib_lean: tmp_dir.join("tc/lib/lean"),
            toolchain_lib: tmp_dir.join("tc/lib"),
            root_pkg,
            manifest_packages: Vec::new(),
            dep_pkgs: Vec::new(),
            canonical_config_digest: "fixture".to_string(),
            is_untrusted: false,
        };
        let canon_lean = lean_bin.canonicalize().unwrap();
        let bin_name = compute_zygote_bin_name(
            &canon_lean,
            Some(cfg.toolchain.as_str()),
            ZYGOTE_EMBEDDED_MODULES,
        );
        let stub_path = store_root.join("fastcheck_bins").join(&bin_name);
        // Multi-module runs die with the allocation signature under the applied cap;
        // a single-module run fails with a plain kernel rejection (no allocation
        // wording, no JSON reply).
        let script = "#!/bin/sh\nseen=0\nmods=0\nfor a in \"$@\"; do\n  if [ \"$a\" = \"--audit-modules\" ]; then seen=1; continue; fi\n  [ \"$seen\" = 1 ] || continue\n  case \"$a\" in\n    --*) ;;\n    *) mods=$((mods+1)) ;;\n  esac\ndone\nif [ \"$mods\" = 1 ]; then\n  echo \"kernel rejected declaration Stub.bad\" >&2\n  exit 1\nfi\necho \"terminate called after throwing an instance of 'std::bad_alloc'\" >&2\nexit 1\n";
        install_test_worker(&stub_path, &script);
        let mods: Vec<String> = ["Stub.A", "Stub.B", "Stub.C", "Stub.D"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        let err = audit_compiled_module_batch_exec_pinned(
            &store_root,
            &cfg,
            &mods,
            "",
            &[],
            false,
            false,
            false,
            None,
            Some(512),
        )
        .unwrap_err();
        let text = format!("{err:#}");
        assert!(
            !text.contains("whole-batch attribution"),
            "an unrelated leaf failure must not carry the memory attribution: {text}"
        );
        assert!(text.contains("kernel rejected declaration Stub.bad"), "{text}");
        assert!(
            !ReplayWorkerBudget::error_names_definite_memory_cap(&err),
            "a non-cap leaf failure must never classify as a definite cap hit: {text}"
        );
        // A `{}` consumer sees the rejection itself, never memory advice.
        let outer = format!("{err}");
        assert!(!outer.contains("--max-memory-mb"), "{outer}");
        assert!(outer.contains("kernel rejected declaration Stub.bad"), "{outer}");
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    /// Policy-audit repair (Director decision): an OUTERMOST batch that dies with no
    /// allocation evidence (a non-zero exit, no structured reply, no allocation marker) is
    /// the batch's verdict. It is terminal and never bisected, even though its halves would
    /// have died under the cap. This replaces the earlier expectation that the halves ran and
    /// the nested capped level carried the whole-batch attribution. Cap attribution itself is
    /// unchanged where the batch's own death is an allocation failure (see the tests above).
    #[test]
    #[cfg(unix)]
    fn test_uncapped_outer_death_is_terminal_and_never_bisected() {
        use std::os::unix::fs::PermissionsExt;
        // Three failing children below land in the process-global child-exit
        // ledger and are never withdrawn; hold the shared lock so the ledger
        // tests in module_builder don't observe them mid-scenario.
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_cap_nested_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        let bin_dir = tmp_dir.join("tc/bin");
        let store_root = tmp_dir.join("store");
        fs::create_dir_all(&bin_dir).unwrap();
        fs::create_dir_all(store_root.join("fastcheck_bins")).unwrap();
        fs::create_dir_all(tmp_dir.join("tc/lib/lean")).unwrap();
        for name in ["lean", "lake", "leanc", "leantar"] {
            let p = bin_dir.join(name);
            fs::write(&p, "#!/bin/sh\nexit 0\n").unwrap();
            fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
        }
        let lean_bin = bin_dir.join("lean");
        let root_pkg = crate::module_builder::PackageConfig { recipes_deferred: None,
            name: "stub_pkg".to_string(),
            base_name: String::new(),
            pkg_root: tmp_dir.clone(),
            config_file_kind: "lakefile.toml".to_string(),
            src_dir: PathBuf::from("src"),
            build_dir: PathBuf::from(".lake/build"),
            bin_dir: PathBuf::from("bin"),
            lean_lib_dir: PathBuf::from("lib/lean"),
            native_lib_dir: PathBuf::from("lib"),
            ir_dir: PathBuf::from("ir"),
            packages_dir: PathBuf::from(".lake/packages"),
            more_lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            lean_options: Default::default(),
            precompile_modules: false,
            platform_independent: None,
            default_targets: Vec::new(),
            libs: Vec::new(),
            exes: Vec::new(),
            extern_libs: Vec::new(),
            custom_targets: Vec::new(),
            inputs: Vec::new(),
            config_digest: "fixture".to_string(),
            pre_recipe_config_digest: String::new(),
            output_ownership_known: false,
            output_dirs_known: false,
            unsupported: None,
            native_unsupported: None,
            link_unsupported: None,
        };
        let cfg = crate::module_builder::ProjectConfig {
            toolchain: "stub-toolchain".to_string(),
            lean_bin: lean_bin.clone(),
            lean_githash: "stubgithash".to_string(),
            toolchain_lib_lean: tmp_dir.join("tc/lib/lean"),
            toolchain_lib: tmp_dir.join("tc/lib"),
            root_pkg,
            manifest_packages: Vec::new(),
            dep_pkgs: Vec::new(),
            canonical_config_digest: "fixture".to_string(),
            is_untrusted: false,
        };
        let canon_lean = lean_bin.canonicalize().unwrap();
        let bin_name = compute_zygote_bin_name(
            &canon_lean,
            Some(cfg.toolchain.as_str()),
            ZYGOTE_EMBEDDED_MODULES,
        );
        let stub_path = store_root.join("fastcheck_bins").join(&bin_name);
        // The 4-module outer batch dies with no allocation signature (not
        // cap-shaped); the 2-module halves and the singles die under the applied cap
        // with the allocation signature.
        let runs_log = tmp_dir.join("runs.log");
        let script = format!("#!/bin/sh\necho run >> '{}'\nseen=0\nmods=0\nfor a in \"$@\"; do\n  if [ \"$a\" = \"--audit-modules\" ]; then seen=1; continue; fi\n  [ \"$seen\" = 1 ] || continue\n  case \"$a\" in\n    --*) ;;\n    *) mods=$((mods+1)) ;;\n  esac\ndone\nif [ \"$mods\" -ge 3 ]; then\n  echo \"stub reader: outer batch died for a non-allocation reason\" >&2\n  exit 1\nfi\necho \"terminate called after throwing an instance of 'std::bad_alloc'\" >&2\nexit 1\n", runs_log.display());
        install_test_worker(&stub_path, &script);
        let mods: Vec<String> = ["Stub.A", "Stub.B", "Stub.C", "Stub.D"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        let err = audit_compiled_module_batch_exec_pinned(
            &store_root,
            &cfg,
            &mods,
            "",
            &[],
            false,
            false,
            false,
            None,
            Some(512),
        )
        .unwrap_err();
        let text = format!("{err:#}");
        assert!(text.contains("outer batch died for a non-allocation reason"), "the outer verdict: {text}");
        assert_eq!(fs::read_to_string(&runs_log).unwrap().lines().count(), 1, "never bisected");
        assert!(!text.contains("whole-batch attribution"), "{text}");
        assert!(!text.contains("2-module"), "{text}");
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_zygote_options_fail_closed_before_worker_execution() {
        use crate::module_builder::option_cases::*;
        let (dir, store, env_vars, _) =
            open_test_zygote_env("rejected_options").expect("Lean toolchain");
        let mut failures = Vec::new();
        for &(name, value) in ORIGINAL_OPTIONS.iter().chain(RESTRICTED_OPTIONS) {
            for prefix in PREFIXES {
                if original_case_allowed(name, value, prefix) {
                    continue;
                }
                let arg = format!("-D{prefix}{name}={value}");
                let args = std::slice::from_ref(&arg);
                let result = eval_with_zygote_pool_with_args(
                    &store,
                    "leanprover/lean4:v4.36.0",
                    "",
                    &env_vars,
                    Path::new("must-not-execute"),
                    "theorem good : True := True.intro",
                    false,
                    args,
                );
                let batch = eval_subshards_batch_via_zygote(
                    &store,
                    "leanprover/lean4:v4.36.0",
                    "",
                    &env_vars,
                    Path::new("must-not-execute"),
                    "",
                    &[],
                    args,
                );
                let race = eval_candidates_race_via_zygote(
                    &store,
                    "leanprover/lean4:v4.36.0",
                    "",
                    &env_vars,
                    Path::new("must-not-execute"),
                    "",
                    &[],
                    args,
                );
                for (mode, result) in [
                    ("pool", result),
                    ("empty batch", batch),
                    ("empty race", race),
                ] {
                    match result {
                        Err(error) if format!("{error:#}").contains(&arg) => {}
                        result => failures.push(format!("{mode}/{arg}: {result:?}")),
                    }
                }
                let reply = try_local_zygote_eval_with_args(
                    &store,
                    &env_vars,
                    Path::new("must-not-execute"),
                    "leanprover/lean4:v4.36.0",
                    "",
                    "theorem good : True := True.intro",
                    None,
                    0,
                    args,
                )
                .expect("invalid options must not error")
                .expect("invalid options must fail closed, never trigger fallback");
                assert!(
                    !reply.ok && reply.errors.iter().any(|e| e.contains(&arg)),
                    "{reply:?}"
                );
            }
        }
        fs::remove_dir_all(dir).unwrap();
        assert!(
            failures.is_empty(),
            "zygote options were not rejected: {}",
            failures.join("\n")
        );
    }

    #[test]
    fn test_zygote_raw_options_cannot_bypass_kernel_checking() {
        use crate::module_builder::option_cases::*;
        let (dir, store, env_vars, lean_bin) =
            open_test_zygote_env("raw_options").expect("Lean toolchain");
        let bin = ensure_zygote_binary(&store, &lean_bin, &env_vars).unwrap();
        // See `spawn_fixture_exe`: the cached worker binary may still look open for writing.
        let mut child = spawn_fixture_exe(|| {
            let mut command = Command::new(&bin);
            command
                .envs(&env_vars)
                .env("LEAN", &lean_bin)
                .stdin(std::process::Stdio::piped())
                .stdout(std::process::Stdio::piped())
                .stderr(std::process::Stdio::null());
            command
        })
        .unwrap();
        let mut stdin = child.stdin.take().unwrap();
        let mut stdout = BufReader::new(child.stdout.take().unwrap());
        let src = include_str!("../../tests/fixtures/weakening-options/Bad.lean")
            .replace("import Lean\n", "");
        let mut accepted = Vec::new();
        for arg in std::iter::once(String::new()).chain(
            ORIGINAL_OPTIONS
                .iter()
                .chain(RESTRICTED_OPTIONS)
                .flat_map(|(name, value)| {
                    PREFIXES
                        .iter()
                        .map(move |prefix| format!("-D{prefix}{name}={value}"))
                }),
        ) {
            writeln!(
                stdin,
                "Lean\t{}\tstrict\t\t\t{}\traw-test-closure",
                hex_encode_bytes(src.as_bytes()),
                hex_encode_bytes(arg.as_bytes())
            )
            .unwrap();
            stdin.flush().unwrap();
            let mut line = String::new();
            stdout.read_line(&mut line).unwrap();
            let reply: serde_json::Value = serde_json::from_str(&line).unwrap();
            if reply["ok"] == true {
                accepted.push((arg, reply));
            }
        }
        let control = "theorem raw_control : True := True.intro";
        writeln!(
            stdin,
            "Lean\t{}\tstrict\t\t\t\traw-test-closure",
            hex_encode_bytes(control.as_bytes())
        )
        .unwrap();
        stdin.flush().unwrap();
        let mut line = String::new();
        stdout.read_line(&mut line).unwrap();
        let control: serde_json::Value = serde_json::from_str(&line).unwrap();
        drop(stdin);
        assert!(child.wait().unwrap().success());
        assert_eq!(control["ok"], true, "{control}");
        fs::remove_dir_all(dir).unwrap();
        assert!(
            accepted.is_empty(),
            "raw worker accepted False with zero axioms: {accepted:?}"
        );
    }

    /// Source text can set `debug.skipKernelTC` itself (top level, `set_option … in`, a cached
    /// prefix, programmatically). The worker's independent kernel replay must reject all of them.
    #[test]
    fn test_zygote_source_options_cannot_bypass_kernel_checking() {
        let (dir, store, env_vars, lean_bin) =
            open_test_zygote_env("source_options").expect("Lean toolchain");
        let bin = ensure_zygote_binary(&store, &lean_bin, &env_vars).unwrap();
        // See `spawn_fixture_exe`: the cached worker binary may still look open for writing.
        let mut child = spawn_fixture_exe(|| {
            let mut command = Command::new(&bin);
            command
                .envs(&env_vars)
                .env("LEAN", &lean_bin)
                .stdin(std::process::Stdio::piped())
                .stdout(std::process::Stdio::piped())
                .stderr(std::process::Stdio::null());
            command
        })
        .unwrap();
        let mut stdin = child.stdin.take().unwrap();
        let mut stdout = BufReader::new(child.stdout.take().unwrap());
        let mut ask = |body: &str, mode: &str, key: &str, prefix: &str| -> serde_json::Value {
            let hex_prefix = if prefix.is_empty() {
                String::new()
            } else {
                hex_encode_bytes(prefix.as_bytes())
            };
            writeln!(
                stdin,
                "Lean\t{}\t{mode}\t{key}\t{hex_prefix}\t\tsrc-test-closure",
                hex_encode_bytes(body.as_bytes())
            )
            .unwrap();
            stdin.flush().unwrap();
            let mut line = String::new();
            stdout.read_line(&mut line).unwrap();
            serde_json::from_str(&line).unwrap()
        };
        let bad = include_str!("../../tests/fixtures/weakening-options/Bad.lean")
            .replace("import Lean\n", "");
        let skip = "set_option debug.skipKernelTC true\n";
        let skip_in = bad.replace(
            "run_elab",
            "set_option debug.skipKernelTC true in\nrun_elab",
        );
        let programmatic = bad.replace(
            "run_elab do",
            "run_elab withOptions (fun o => o.setBool `debug.skipKernelTC true) do",
        );
        let top = format!("{skip}{bad}");
        let weak = format!("set_option weak.debug.skipKernelTC true\n{bad}");
        let rejected_artifacts: Vec<_> = ["RejectedBody", "RejectedPrefix"]
            .into_iter()
            .map(|name| (name, dir.join(format!("{name}.olean"))))
            .collect();
        let emit_modes: Vec<_> = rejected_artifacts
            .iter()
            .map(|(name, path)| {
                format!(
                    "emit_olean:{}:{}:",
                    hex_encode_bytes(name.as_bytes()),
                    hex_encode_bytes(path.to_str().unwrap().as_bytes())
                )
            })
            .collect();
        let mut accepted = Vec::new();
        let mut replay_missing = Vec::new();
        // (label, body, mode, prefix key, prefix): the prefix rows use the cached-checkpoint path.
        let cases: Vec<(&str, &str, &str, &str, &str)> = vec![
            ("top-level", &top, "strict", "", ""),
            ("set_option in", &skip_in, "strict", "", ""),
            ("programmatic", &programmatic, "strict", "", ""),
            ("weak prefix", &weak, "strict", "", ""),
            ("cached prefix", &bad, "strict", "skip-prefix", skip),
            (
                "cached prefix (reused)",
                &bad,
                "strict",
                "skip-prefix",
                skip,
            ),
            ("stub prefix", &bad, "allow_stub", "skip-stub-prefix", skip),
            (
                "bad decl in prefix",
                "theorem uses_bad : True := True.intro\n",
                "strict",
                "bad-prefix",
                &top,
            ),
            ("emit body", &top, &emit_modes[0], "", ""),
            ("emit prefix", "", &emit_modes[1], "bad-emit-prefix", &top),
            ("eval", &top, "eval", "", ""),
        ];
        for (label, body, mode, key, prefix) in cases {
            let reply = ask(body, mode, key, prefix);
            let errors = reply["errors"].to_string();
            if reply["ok"] == true {
                accepted.push(format!("{label}: {reply}"));
            } else if label != "weak prefix"
                && !errors.contains("KernelReplay")
                && !errors.contains("[TurboLean.KernelGate]")
            {
                // `weak.` options are ignored by Lean, so the normal kernel check rejects that one;
                // non-eval modes reject `run_elab` upfront at `[TurboLean.KernelGate]`, while `eval`
                // exercises `KernelReplay`.
                replay_missing.push(format!("{label}: {reply}"));
            }
        }
        for (_, path) in &rejected_artifacts {
            assert!(
                !path.exists(),
                "rejected declarations emitted {}",
                path.display()
            );
        }
        // Legitimate resource options and normal declarations keep working, including via prefixes.
        let legit = "set_option maxHeartbeats 400000\nstructure P where\n  a : Nat\n  h : a = a\n\
            mutual\ninductive A | a | b (x : B)\ninductive B | c (x : A)\nend\n\
            def f : Nat → Nat\n  | 0 => 0\n  | n+1 => f n\n\
            theorem tf : f 3 = 0 := by simp [f]\ninstance : Inhabited P := ⟨⟨0, rfl⟩⟩\n";
        let legit_in = "set_option maxHeartbeats 400000 in\ntheorem good : True := True.intro\n";
        for (label, body, key, prefix) in [
            ("legit", legit, "", ""),
            ("legit in", legit_in, "", ""),
            (
                "legit prefix",
                "theorem z : f 0 = 0 := rfl\n",
                "legit-prefix",
                legit,
            ),
        ] {
            let reply = ask(body, "strict", key, prefix);
            assert_eq!(reply["ok"], true, "{label}: {reply}");
        }
        drop(stdin);
        assert!(child.wait().unwrap().success());
        fs::remove_dir_all(dir).unwrap();
        assert!(
            accepted.is_empty(),
            "raw worker accepted False from source options: {accepted:#?}"
        );
        assert!(
            replay_missing.is_empty(),
            "kernel replay did not report: {replay_missing:#?}"
        );
    }

    #[test]
    fn test_zygote_applies_encoded_max_heartbeats_and_isolates_prefix_cache() {
        let Some((tmp_dir, store, env_vars, lean_bin)) = open_test_zygote_env("lean_args_hb")
        else {
            return;
        };
        let toolchain = "leanprover/lean4:v4.36.0";
        let isolated_lp = tmp_dir.to_string_lossy().to_string();

        let prefix =
            "namespace HbParity\ndef spin : Nat → Nat\n  | 0 => 0\n  | n + 1 => spin n + 1\n";
        let decl = "theorem spin_80 : spin 80 = 80 := rfl\n";
        let shard = format!("{}\n{}", prefix, decl);

        let low_hb = vec!["-DmaxHeartbeats=2".to_string()];
        let high_hb = vec!["-DmaxHeartbeats=400000".to_string()];

        let rep_low = eval_with_zygote_pool_with_args(
            &store,
            toolchain,
            &isolated_lp,
            &env_vars,
            &lean_bin,
            &shard,
            false,
            &low_hb,
        )
        .unwrap();
        assert!(
            !rep_low.ok
                && rep_low
                    .errors
                    .iter()
                    .any(|e| e.contains("maxHeartbeats") || e.contains("heartbeats")),
            "expected heartbeat failure under -DmaxHeartbeats=2, got: {:?}",
            rep_low
        );

        let rep_high = eval_with_zygote_pool_with_args(
            &store,
            toolchain,
            &isolated_lp,
            &env_vars,
            &lean_bin,
            &shard,
            false,
            &high_hb,
        )
        .unwrap();
        assert!(
            rep_high.ok,
            "expected success under -DmaxHeartbeats=400000, got: {:?}",
            rep_high
        );
        assert!(rep_high.proof_term_nodes > 0);

        let rep_low_after = eval_with_zygote_pool_with_args(
            &store,
            toolchain,
            &isolated_lp,
            &env_vars,
            &lean_bin,
            &format!("{}\ntheorem spin_81 : spin 81 = 81 := rfl\n", prefix),
            false,
            &low_hb,
        )
        .unwrap();
        assert!(
            !rep_low_after.ok,
            "warm prefix from high maxHeartbeats must not leak into low maxHeartbeats: {:?}",
            rep_low_after
        );
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_zygote_and_audited_fallback_enforce_fast_verify_kernel_statement_pinning() {
        let Some((tmp_dir, store, mut env_vars, lean_bin)) = open_test_zygote_env("fast_map_pin")
        else {
            return;
        };
        let toolchain = "leanprover/lean4:v4.36.0";
        let mod_lean = tmp_dir.join("FastPinMod.lean");
        let mod_olean = tmp_dir.join("FastPinMod.olean");
        let orig_mod_src =
            "namespace a\ndef k : Nat := 7\ntheorem b : k = 7 := rfl\ntheorem other : 1 = 1 := rfl\nend a\n";
        fs::write(&mod_lean, orig_mod_src).unwrap();
        let status = std::process::Command::new(&lean_bin)
            .envs(&env_vars)
            .current_dir(&tmp_dir)
            .arg(&mod_lean)
            .arg("-o")
            .arg(&mod_olean)
            .status()
            .unwrap();
        assert!(status.success(), "failed to compile FastPinMod.lean");
        let lp = tmp_dir.to_string_lossy().to_string();
        env_vars.insert("LEAN_PATH".to_string(), lp.clone());

        let uncached: std::collections::HashSet<String> =
            ["_root_.a.b".to_string()].into_iter().collect();
        let valid_fast =
            crate::splitter::build_fast_olean_shard_source(orig_mod_src, "FastPinMod", &uncached)
                .unwrap();

        let rep_ok = eval_with_zygote_pool_for_targets(
            &store,
            toolchain,
            &lp,
            &env_vars,
            &lean_bin,
            &valid_fast,
            &["_root_.a.b".to_string()],
            None,
            &[],
        )
        .unwrap();
        assert!(
            rep_ok.ok,
            "expected valid fast-verify shard to pass: {:?}",
            rep_ok
        );

        let fallback_ok = run_audited_lean_shard(
            &store,
            &lean_bin,
            &env_vars,
            None,
            &valid_fast,
            &uncached,
            &[],
            None,
        )
        .unwrap();
        assert!(fallback_ok.status.success());

        // Forge a fast-verify directive whose expected_gen_stmt_hash matches a weakened statement
        // (`True` instead of `k = 7`), verifying that the Lean kernel check rejects the mismatch
        // against imported `_root_.a.b` in `FastPinMod.olean`.
        let forged_body =
            "import FastPinMod\nnamespace a\ntheorem _turbo_verify_0_b : True := trivial\nend a\n";
        let forged_shards = crate::splitter::split_lean_source(forged_body, &[]).shards;
        let forged_dir = crate::splitter::format_fast_verify_directive(
            "_root_.a.b",
            "_root_.a._turbo_verify_0_b",
            &forged_shards[0].stmt_hash,
        );
        let forged_src = format!("{}\n{}", forged_dir, forged_body);

        let rep_forged = eval_with_zygote_pool_for_targets(
            &store,
            toolchain,
            &lp,
            &env_vars,
            &lean_bin,
            &forged_src,
            &["_root_.a.b".to_string()],
            None,
            &[],
        )
        .unwrap();
        assert!(
            !rep_forged.ok,
            "forged fast-verify statement must be rejected by kernel type check: {:?}",
            rep_forged
        );

        let fallback_forged = run_audited_lean_shard(
            &store,
            &lean_bin,
            &env_vars,
            None,
            &forged_src,
            &uncached,
            &[],
            None,
        );
        match fallback_forged {
            Ok(out) => assert!(
                !out.status.success(),
                "audited fallback must reject forged fast-verify statement"
            ),
            Err(e) => assert!(
                format!("{:#}", e).contains("fast-verify kernel statement mismatch"),
                "unexpected fallback error: {:#}",
                e
            ),
        }

        // Unmapped `_turbo_verify_0_a_b` must fail both zygote and audited fallback.
        let unmapped = "import Init\ntheorem _turbo_verify_0_a_b : True := trivial\n";
        assert!(eval_with_zygote_pool_for_targets(
            &store,
            toolchain,
            &lp,
            &env_vars,
            &lean_bin,
            unmapped,
            &["_root_.a.b".to_string()],
            None,
            &[],
        )
        .is_err());
        let bad_set: std::collections::HashSet<String> =
            ["_root_.a.b".to_string()].into_iter().collect();
        assert!(run_audited_lean_shard(
            &store,
            &lean_bin,
            &env_vars,
            None,
            unmapped,
            &bad_set,
            &[],
            None,
        )
        .is_err());

        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_local_zygote_eval_aba_swap_never_poisons_eval_shm_cache() {
        // The cache key and cache directory this test reads back derive from the process's
        // current and staging directories, which other tests rewrite under these locks (`mcp`,
        // the staging tests). Both env locks, `env_test_lock` first like every other holder.
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let Some((tmp_dir, store, env_vars, lean_bin)) = open_test_zygote_env("eval_aba_cache")
        else {
            return;
        };
        let tc = "leanprover/lean4:v4.36.0";
        let lib = tmp_dir.join("lib");
        fs::create_dir_all(&lib).unwrap();
        let a = compile_test_olean(&lean_bin, &lib, "EvSwap", "def evSwapVal : Nat := 1\n");
        let b = compile_test_olean(&lean_bin, &lib, "EvSwap", "def evSwapVal : Nat := 2\n");
        let olean = lib.join("EvSwap.olean");
        fs::write(&olean, &a).unwrap();
        let lp = lib.to_string_lossy().to_string();
        let src = format!("import EvSwap\n-- {}\n#eval evSwapVal\n", next_tmp_id());
        let file_name = "EvalAba.lean";
        let caller_cwd = std::env::current_dir()
            .ok()
            .map(|p| p.to_string_lossy().to_string());
        let (imports_csv, _) = split_shard_for_zygote(&src);
        let ctx_a = resolve_zygote_context(tc, &lp, &env_vars, &lean_bin, &imports_csv);
        let cache_name_a =
            compute_eval_shm_cache_filename(&ctx_a, file_name, caller_cwd.as_deref(), &src, &[])
                .unwrap();
        let cache_path_a = store
            .fast_staging_dir()
            .join("eval_shm_cache")
            .join(&cache_name_a);
        let _ = fs::remove_file(&cache_path_a);

        // 1. In-process (`NO_DAEMON`) path: `try_local_zygote_eval_with_args` resolves context A,
        // `after_closure_snapshot` swaps live `.olean` to B, `after_worker_reply` swaps back to A.
        // Without passing the pre-resolved context into the evaluator, a second resolution would
        // execute B and `write_eval_shm_cache` would validate A's untouched snapshot, caching B's
        // output ("2") under A's key!
        TEST_NO_DAEMON.with(|c| c.set(true));
        let resolutions = std::rc::Rc::new(std::cell::Cell::new(0usize));
        let (res_cnt, to_b, b_bytes) = (resolutions.clone(), olean.clone(), b.clone());
        digest_test_hooks::set("after_closure_snapshot", move || {
            let n = res_cnt.get() + 1;
            res_cnt.set(n);
            if n == 1 {
                fs::write(&to_b, &b_bytes).unwrap();
            }
        });
        let (to_a, a_bytes) = (olean.clone(), a.clone());
        digest_test_hooks::set("after_worker_reply", move || {
            fs::write(&to_a, &a_bytes).unwrap();
        });
        let rep = try_local_zygote_eval_with_args(
            &store,
            &env_vars,
            &lean_bin,
            tc,
            &lp,
            &src,
            Some(file_name),
            60_000,
            &[],
        )
        .expect("eval must not error")
        .expect("eval must succeed on snapshot A");
        digest_test_hooks::clear();
        assert_eq!(
            resolutions.get(),
            1,
            "in-process eval must resolve closure snapshot exactly once"
        );
        assert!(
            rep.ok && rep.messages.join("\n").trim() == "1",
            "evaluator must run on snapshot A, not swapped B: {rep:?}"
        );
        if let Some(cached) = read_cached_eval_shm_reply(&cache_path_a) {
            assert_eq!(
                cached.messages.join("\n").trim(),
                "1",
                "eval_shm_cache under A's key was poisoned with B's output: {cached:?}"
            );
        }
        let _ = fs::remove_file(&cache_path_a);

        // 2. HTTP daemon `/eval` path: if the live `.olean` swaps A -> B after the client resolves
        // A (or if a rogue/unaligned daemon reply reports another identity or unbound snapshot),
        // `/eval` rejects the mismatched identity (409) and never poisons A's `eval_shm_cache`.
        TEST_NO_DAEMON.with(|c| c.set(false));
        let srv_dir = tmp_dir.join("srv_store");
        let _ = TurboStore::open(Some(&srv_dir)).unwrap();
        let port = TcpListener::bind("127.0.0.1:0")
            .unwrap()
            .local_addr()
            .unwrap()
            .port();
        let addr = format!("127.0.0.1:{port}");
        let tok = "eval-aba-daemon-tok";
        let (srv_dir_bg, addr_bg, tok_bg) = (srv_dir.clone(), addr.clone(), tok.to_string());
        std::thread::spawn(move || {
            let _ = crate::server::run_server_with_auth(
                Some(&srv_dir_bg),
                &addr_bg,
                false,
                Some(&tok_bg),
                false,
            );
        });
        for _ in 0..40 {
            if std::net::TcpStream::connect(&addr).is_ok() {
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        let (_, exe_mtime_sec, exe_mtime_nsec, _, _) = current_exe_daemon_paths(&store).unwrap();
        let daemon_info = LocalZygoteDaemonInfo {
            addr: addr.clone(),
            pid: std::process::id(),
            exe_mtime_sec,
            exe_mtime_nsec,
            auth_token: tok.to_string(),
            policy: daemon_policy(),
            build_epoch: crate::TURBO_LEAN_BUILD_EPOCH.to_string(),
            generation: String::new(),
        };
        fs::write(
            store.root.join("zygote_daemon.json"),
            serde_json::to_vec(&daemon_info).unwrap(),
        )
        .unwrap();

        let (to_b2, b_bytes2) = (olean.clone(), b.clone());
        digest_test_hooks::set("after_closure_snapshot", move || {
            fs::write(&to_b2, &b_bytes2).unwrap();
        });
        let daemon_mismatch = try_local_zygote_eval_with_args(
            &store,
            &env_vars,
            &lean_bin,
            tc,
            &lp,
            &src,
            Some(file_name),
            60_000,
            &[],
        );
        digest_test_hooks::clear();
        fs::write(&olean, &a).unwrap();
        assert!(
            daemon_mismatch
                .as_ref()
                .is_err_and(|e| e.to_string().contains("eval execution identity changed")),
            "daemon /eval must reject execution_identity mismatch with HTTP 409: {daemon_mismatch:?}"
        );
        assert!(
            !cache_path_a.exists(),
            "mismatched daemon /eval must never populate A's eval_shm_cache"
        );

        let daemon_ok = try_local_zygote_eval_with_args(
            &store,
            &env_vars,
            &lean_bin,
            tc,
            &lp,
            &src,
            Some(file_name),
            60_000,
            &[],
        )
        .expect("daemon /eval must not error")
        .expect("daemon /eval must succeed when identity matches");
        assert!(
            daemon_ok.ok && daemon_ok.messages.join("\n").trim() == "1",
            "unexpected daemon reply: {daemon_ok:?}"
        );
        let cached_daemon = read_cached_eval_shm_reply(&cache_path_a)
            .expect("aligned Bound daemon /eval must populate eval_shm_cache");
        assert_eq!(cached_daemon.messages.join("\n").trim(), "1");

        let _ = fs::remove_file(&cache_path_a);
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[cfg(unix)]
    #[test]
    fn test_materialized_closure_directory_aba_swap_is_detected_and_never_poisons_cache() {
        use std::os::unix::fs::PermissionsExt;

        // Same hazard as `test_local_zygote_eval_aba_swap_never_poisons_eval_shm_cache`: the
        // cache key and directory derive from the current and staging directories other tests
        // rewrite. Both env locks, `env_test_lock` first.
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let Some((tmp_dir, store, env_vars, lean_bin)) = open_test_zygote_env("dir_aba") else {
            return;
        };
        let tc = "leanprover/lean4:v4.36.0";
        let lib = tmp_dir.join("lib");
        fs::create_dir_all(lib.join("Pkg")).unwrap();
        let build_b = tmp_dir.join("build_b");
        fs::create_dir_all(build_b.join("Pkg")).unwrap();

        let a = compile_test_olean(&lean_bin, &lib, "Pkg/Mod", "def pkgVal : Nat := 1\n");
        let b = compile_test_olean(&lean_bin, &build_b, "Pkg/Mod", "def pkgVal : Nat := 2\n");
        fs::write(lib.join("Pkg/Mod.olean"), &a).unwrap();

        let lp = lib.to_string_lossy().to_string();
        let ctx_a = resolve_zygote_context(tc, &lp, &env_vars, &lean_bin, "Pkg.Mod");
        let snap = ctx_a
            .closure
            .materialized
            .as_ref()
            .expect("closure materialized");
        let snap_dir = snap.dir.clone();
        let snap_pkg = snap_dir.join("Pkg");
        let leaf_a_before =
            OleanFileStatSig::from_meta(&fs::symlink_metadata(snap_pkg.join("Mod.olean")).unwrap());

        // Normal snapshot creation must seal both the snapshot root and subdirectories `0o500`
        // and store last-used metadata outside the snapshot tree.
        assert_eq!(
            fs::symlink_metadata(&snap_dir)
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o500
        );
        assert_eq!(
            fs::symlink_metadata(&snap_pkg)
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o500
        );
        assert!(
            closure_snapshot_root()
                .join(CLOSURE_SNAPSHOT_USAGE_DIR)
                .join(&snap.label)
                .is_file(),
            "last-used metadata must live outside the sealed snapshot tree"
        );
        assert_eq!(ctx_a.closure.binding(), ClosureBinding::Bound);

        // Stage a replacement `Pkg_B` directory on the SAME filesystem as `closure_snapshot_root()`
        // (`rename(2)` across subdirectories updates `..` on `Pkg`, which on Linux also requires
        // `Pkg` to be writable if moving between different parent dirs, whereas renaming `Pkg`
        // within the SAME parent `snap_dir` (`Pkg` -> `Pkg.orig`, `Pkg.evil` -> `Pkg`) does NOT
        // change `Pkg`'s parent `..` and thus never touches `Pkg`'s `ctime` or leaf file `Mod.olean`!).
        // Staging `stage_pkg_b` and `saved_pkg_a` inside `closure_snapshot_root()/.last-used`
        // keeps them on the exact same device as `snap_dir` while outside `snap_dir` at rest!
        let same_dev_scratch = closure_snapshot_root().join(CLOSURE_SNAPSHOT_USAGE_DIR);
        let stage_b = same_dev_scratch.join(format!("stage_pkg_b_{}", next_tmp_id()));
        let saved_a = same_dev_scratch.join(format!("saved_pkg_a_{}", next_tmp_id()));
        fs::create_dir_all(&stage_b).unwrap();
        fs::write(stage_b.join("Mod.olean"), &b).unwrap();
        fs::set_permissions(&stage_b, fs::Permissions::from_mode(0o500)).unwrap();

        // Notice: within `snap_dir`, renaming `Pkg` -> `Pkg.bak` (same parent directory!) works
        // even when `Pkg` itself is `0o500`, keeping `Pkg`'s own inode/ctime AND `Mod.olean`
        // completely untouched! Moving `stage_b` into `snap_dir/Pkg` only needs `stage_b` to be
        // `0o700` during the cross-parent rename.
        let in_place_bak = snap_dir.join(".pkg_orig");

        // 1. Direct `MaterializedClosure::binding()` unit proof: when `Pkg` is renamed
        // `Pkg` -> `.pkg_orig`, `stage_b` -> `Pkg`, and restored `.pkg_orig` -> `Pkg` + `0o500`
        // on `snap_dir`, the leaf `Pkg/Mod.olean` inode and stat tuple remain completely
        // identical (the exact blind spot of leaf-only stat checks!), while both `snap_dir` and
        // `Pkg/` advance `ctime` past `fence`, so `binding()` returns `Changed`.
        fs::set_permissions(&snap_dir, fs::Permissions::from_mode(0o700)).unwrap();
        fs::set_permissions(&stage_b, fs::Permissions::from_mode(0o700)).unwrap();
        fs::rename(&snap_pkg, &in_place_bak).unwrap();
        fs::rename(&stage_b, &snap_pkg).unwrap();
        fs::rename(&snap_pkg, &stage_b).unwrap();
        fs::rename(&in_place_bak, &snap_pkg).unwrap();
        fs::set_permissions(&snap_dir, fs::Permissions::from_mode(0o500)).unwrap();
        let leaf_a_after =
            OleanFileStatSig::from_meta(&fs::symlink_metadata(snap_pkg.join("Mod.olean")).unwrap());
        assert_eq!(
            leaf_a_before, leaf_a_after,
            "leaf file stat tuple must be identical across directory ABA swap"
        );
        assert_eq!(
            ctx_a.closure.binding(),
            ClosureBinding::Changed,
            "directory rename ABA swap must invalidate MaterializedClosure::binding()"
        );

        // Re-resolve cleanly so `snap_dir` has fresh verified directory stats & fence.
        purge_snapshot_dir(&snap_dir);
        let ctx_clean = resolve_zygote_context(tc, &lp, &env_vars, &lean_bin, "Pkg.Mod");
        let snap_dir = ctx_clean.closure.materialized.as_ref().unwrap().dir.clone();
        let file_name = "dir_aba_eval.lean";
        let src = "import Pkg.Mod\n#eval pkgVal\n";
        let caller_cwd = env_vars.get("TURBO_LEAN_CALLER_CWD").cloned().or_else(|| {
            std::env::current_dir()
                .ok()
                .map(|p| p.to_string_lossy().to_string())
        });
        let cache_name_a =
            compute_eval_shm_cache_filename(&ctx_clean, file_name, caller_cwd.as_deref(), src, &[])
                .unwrap();
        let cache_path_a = store
            .fast_staging_dir()
            .join("eval_shm_cache")
            .join(&cache_name_a);
        let _ = fs::remove_file(&cache_path_a);

        // 2. End-to-end fault injection across worker import: swap `Pkg/` -> `stage_b` in
        // `after_closure_snapshot` (only on the first attempt) using same-parent backup
        // `.pkg_orig` so `Pkg/` itself keeps mode `0o500` and identical stat tuple, and restore
        // `Pkg/` + `0o500` in `after_worker_reply` before `closure.binding()` runs.
        let swapped_once = std::rc::Rc::new(std::cell::Cell::new(false));
        let swapped_active = std::rc::Rc::new(std::cell::Cell::new(false));
        let (sd1, sb1, once1, act1) = (
            snap_dir.clone(),
            stage_b.clone(),
            swapped_once.clone(),
            swapped_active.clone(),
        );
        digest_test_hooks::set("after_closure_snapshot", move || {
            if !once1.get() && sd1.join("Pkg").is_dir() {
                once1.set(true);
                act1.set(true);
                fs::set_permissions(&sd1, fs::Permissions::from_mode(0o700)).unwrap();
                fs::set_permissions(&sb1, fs::Permissions::from_mode(0o700)).unwrap();
                fs::rename(sd1.join("Pkg"), sd1.join(".pkg_orig")).unwrap();
                fs::rename(&sb1, sd1.join("Pkg")).unwrap();
            }
        });
        let (sd2, sb2, act2) = (snap_dir.clone(), stage_b.clone(), swapped_active.clone());
        digest_test_hooks::set("after_worker_reply", move || {
            if act2.replace(false) {
                fs::rename(sd2.join("Pkg"), &sb2).unwrap();
                fs::rename(sd2.join(".pkg_orig"), sd2.join("Pkg")).unwrap();
                fs::set_permissions(&sd2, fs::Permissions::from_mode(0o500)).unwrap();
            }
        });

        // Exercise `eval_with_zygote_pool` (tactic/theorem check): attempt 1 imports B (`pkgVal = 2`),
        // `after_worker_reply` restores `Pkg/` to A, `binding()` detects `Changed`, drops the
        // tainted worker without caching `mod_two`, and retries cleanly on rebuilt snapshot A!
        let wrong_thm = "import Pkg.Mod\ntheorem mod_two : pkgVal = 2 := rfl\n";
        let rep_thm =
            eval_with_zygote_pool(&store, tc, &lp, &env_vars, &lean_bin, wrong_thm, false).unwrap();
        digest_test_hooks::clear();
        assert!(swapped_once.get(), "directory ABA hook must have fired");
        assert!(
            !rep_thm.ok,
            "directory ABA swap during import must be caught, retried on A, and reject theorem proved on B: {rep_thm:?}"
        );
        // Subsequent warm-pool call must also see A, never a tainted pooled worker or shard cache.
        let rep_warm =
            eval_with_zygote_pool(&store, tc, &lp, &env_vars, &lean_bin, wrong_thm, false).unwrap();
        assert!(
            !rep_warm.ok,
            "warm pool / verified shard cache must not retain B's env or verdict: {rep_warm:?}"
        );
        let right_thm = "import Pkg.Mod\ntheorem mod_one : pkgVal = 1 := rfl\n";
        assert!(
            eval_with_zygote_pool(&store, tc, &lp, &env_vars, &lean_bin, right_thm, false)
                .unwrap()
                .ok
        );

        // Also verify `try_local_zygote_eval_with_args` (`eval_shm_cache`) never caches B's output:
        // under single-snapshot execution, `eval_with_resolved_context_opts_with_args` runs A's
        // pre-resolved context (`after_closure_snapshot` already ran during `resolve_zygote_context`),
        // so inject the swap right before `try_local_zygote_eval_with_args` by hooking
        // `after_closure_snapshot` when `try_local_zygote_eval_with_args` resolves context!
        TEST_NO_DAEMON.with(|c| c.set(true));
        let swapped_eval_once = std::rc::Rc::new(std::cell::Cell::new(false));
        let swapped_eval_active = std::rc::Rc::new(std::cell::Cell::new(false));
        let (sd3, sb3, once3, act3) = (
            snap_dir.clone(),
            stage_b.clone(),
            swapped_eval_once.clone(),
            swapped_eval_active.clone(),
        );
        digest_test_hooks::set("after_closure_snapshot", move || {
            if !once3.get() && sd3.join("Pkg").is_dir() {
                once3.set(true);
                act3.set(true);
                fs::set_permissions(&sd3, fs::Permissions::from_mode(0o700)).unwrap();
                fs::set_permissions(&sb3, fs::Permissions::from_mode(0o700)).unwrap();
                fs::rename(sd3.join("Pkg"), sd3.join(".pkg_orig")).unwrap();
                fs::rename(&sb3, sd3.join("Pkg")).unwrap();
            }
        });
        let (sd4, sb4, act4) = (
            snap_dir.clone(),
            stage_b.clone(),
            swapped_eval_active.clone(),
        );
        digest_test_hooks::set("after_worker_reply", move || {
            if act4.replace(false) {
                fs::rename(sd4.join("Pkg"), &sb4).unwrap();
                fs::rename(sd4.join(".pkg_orig"), sd4.join("Pkg")).unwrap();
                fs::set_permissions(&sd4, fs::Permissions::from_mode(0o500)).unwrap();
            }
        });
        let rep_eval = try_local_zygote_eval_with_args(
            &store,
            &env_vars,
            &lean_bin,
            tc,
            &lp,
            src,
            Some(file_name),
            60_000,
            &[],
        )
        .expect("eval must not error")
        .expect("eval must recover on retry with clean snapshot A");
        digest_test_hooks::clear();
        TEST_NO_DAEMON.with(|c| c.set(false));
        assert!(swapped_eval_once.get());
        assert!(
            rep_eval.ok && rep_eval.messages.join("\n").trim() == "1",
            "eval after directory ABA swap must return A's output (1), not B's (2): {rep_eval:?}"
        );
        if let Some(cached) = read_cached_eval_shm_reply(&cache_path_a) {
            assert_eq!(
                cached.messages.join("\n").trim(),
                "1",
                "eval_shm_cache must never contain B's output: {cached:?}"
            );
        }

        let _ = fs::remove_file(&cache_path_a);
        purge_snapshot_dir(&stage_b);
        purge_snapshot_dir(&saved_a);
        purge_snapshot_dir(&snap_dir);
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[cfg(unix)]
    #[test]
    fn test_materialized_closure_ancestor_directory_aba_swap_never_poisons_caches() {
        use std::os::unix::fs::PermissionsExt;

        // Same hazard as `test_local_zygote_eval_aba_swap_never_poisons_eval_shm_cache`: the
        // cache key and directory derive from the current and staging directories other tests
        // rewrite. Both env locks, `env_test_lock` first.
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let Some((tmp_dir, store, env_vars, lean_bin)) = open_test_zygote_env("ancestor_dir_aba")
        else {
            return;
        };
        struct ResetCacheBase;
        impl Drop for ResetCacheBase {
            fn drop(&mut self) {
                TEST_CLOSURE_SNAPSHOT_CACHE_BASE.with(|c| *c.borrow_mut() = None);
                TEST_NO_DAEMON.with(|c| c.set(false));
                digest_test_hooks::clear();
            }
        }
        let _reset_guard = ResetCacheBase;

        // 1. Verify `ensure_private_dir` creates missing nested parent components under
        // `closure_cache_base()` with mode `0o700` from birth (never world/group-traversable).
        let private_cache_base = tmp_dir.join("nested_missing/parent_dir/turbo-lean-cache");
        TEST_CLOSURE_SNAPSHOT_CACHE_BASE
            .with(|c| *c.borrow_mut() = Some(private_cache_base.clone()));
        let snap_root = ensure_private_dir(&closure_snapshot_root()).unwrap();
        assert_eq!(
            fs::symlink_metadata(&private_cache_base)
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o700,
            "missing cache_root parent must be created with 0o700"
        );
        assert_eq!(
            fs::symlink_metadata(&snap_root)
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o700,
            "closure-snapshots root must be created with 0o700"
        );
        // Also verify `ensure_private_dir` tightens pre-existing permissive `0o755` parents under `cache_root()`.
        fs::set_permissions(&private_cache_base, fs::Permissions::from_mode(0o755)).unwrap();
        let _ = ensure_private_dir(&closure_snapshot_root()).unwrap();
        assert_eq!(
            fs::symlink_metadata(&private_cache_base)
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o700,
            "permissive cache_root parent must be tightened to 0o700"
        );

        let tc = "leanprover/lean4:v4.36.0";
        let lib = tmp_dir.join("lib");
        fs::create_dir_all(lib.join("Pkg")).unwrap();
        let build_b = tmp_dir.join("build_b");
        fs::create_dir_all(build_b.join("Pkg")).unwrap();

        let a = compile_test_olean(&lean_bin, &lib, "Pkg/Mod", "def pkgVal : Nat := 1\n");
        let b = compile_test_olean(&lean_bin, &build_b, "Pkg/Mod", "def pkgVal : Nat := 2\n");
        fs::write(lib.join("Pkg/Mod.olean"), &a).unwrap();

        let lp = lib.to_string_lossy().to_string();
        let ctx_a = resolve_zygote_context(tc, &lp, &env_vars, &lean_bin, "Pkg.Mod");
        let snap = ctx_a
            .closure
            .materialized
            .as_ref()
            .expect("closure materialized");
        let label = snap.label.clone();
        let snap_dir = snap.dir.clone();
        assert_eq!(ctx_a.closure.binding(), ClosureBinding::Bound);

        // Stage a complete fake `closure-snapshots` root (`fake_root/<label>/Pkg/Mod.olean` = B)
        // on the same filesystem so `rename(snap_root, saved_root)` + `rename(fake_root, snap_root)`
        // swaps the ancestor directory ABOVE `<snap_root>/<label>` without touching `<label>` or
        // any of its descendants!
        let saved_root = private_cache_base.join("closure-snapshots.saved");
        let fake_root = private_cache_base.join("closure-snapshots.fake");
        let fake_label_dir = fake_root.join(&label);
        fs::create_dir_all(fake_label_dir.join("Pkg")).unwrap();
        fs::write(fake_label_dir.join("Pkg/Mod.olean"), &b).unwrap();
        let mut ro_perms = fs::metadata(fake_label_dir.join("Pkg/Mod.olean"))
            .unwrap()
            .permissions();
        ro_perms.set_readonly(true);
        fs::set_permissions(fake_label_dir.join("Pkg/Mod.olean"), ro_perms).unwrap();
        fs::set_permissions(
            fake_label_dir.join("Pkg"),
            fs::Permissions::from_mode(0o500),
        )
        .unwrap();
        fs::set_permissions(&fake_label_dir, fs::Permissions::from_mode(0o500)).unwrap();

        let dir_sig_before = OleanFileStatSig::from_meta(&fs::symlink_metadata(&snap_dir).unwrap());
        let leaf_sig_before = OleanFileStatSig::from_meta(
            &fs::symlink_metadata(snap_dir.join("Pkg/Mod.olean")).unwrap(),
        );

        // 2. While `snap_root` is swapped to `fake_root`, `ctx_a.closure.binding()` MUST observe
        // `Changed` (pathname `<snap_root>/<label>` now points to `fake_label_dir`).
        fs::rename(&snap_root, &saved_root).unwrap();
        fs::rename(&fake_root, &snap_root).unwrap();
        assert_eq!(
            ctx_a.closure.binding(),
            ClosureBinding::Changed,
            "active ancestor swap must invalidate binding()"
        );
        // Restore `saved_root` -> `snap_root`: notice `<snap_root>/<label>` and `Pkg/Mod.olean`
        // have the EXACT SAME `(dev, ino, mtime, ctime)` and `0o500` mode as before!
        fs::rename(&snap_root, &fake_root).unwrap();
        fs::rename(&saved_root, &snap_root).unwrap();
        assert_eq!(
            OleanFileStatSig::from_meta(&fs::symlink_metadata(&snap_dir).unwrap()),
            dir_sig_before,
            "ancestor ABA swap leaves <label> stat signature completely unchanged"
        );
        assert_eq!(
            OleanFileStatSig::from_meta(
                &fs::symlink_metadata(snap_dir.join("Pkg/Mod.olean")).unwrap()
            ),
            leaf_sig_before,
            "ancestor ABA swap leaves leaf file stat signature completely unchanged"
        );

        // 3. End-to-end fault injection across `eval_with_zygote_pool`:
        // Swap `closure-snapshots` -> `fake_root` in `after_closure_snapshot` (while the worker
        // spawns and imports `Pkg.Mod`), and restore `saved_root` -> `closure-snapshots` in
        // `after_worker_reply` BEFORE `closure.binding()` runs.
        // Because the worker imports through its pinned directory FD (`/proc/self/fd/<fd>` on Linux)
        // or `binding()` catches the ancestor swap, `theorem mod_two : pkgVal = 2 := rfl` MUST be
        // rejected and MUST NOT poison `ZYGOTE_VERIFIED_SHARD_CACHE` or the warm `ZYGOTE_POOL`!
        let swapped_once = std::rc::Rc::new(std::cell::Cell::new(false));
        let swapped_active = std::rc::Rc::new(std::cell::Cell::new(false));
        let (sr1, sv1, fk1, once1, act1) = (
            snap_root.clone(),
            saved_root.clone(),
            fake_root.clone(),
            swapped_once.clone(),
            swapped_active.clone(),
        );
        digest_test_hooks::set("after_closure_snapshot", move || {
            if !once1.get() && sr1.is_dir() && fk1.is_dir() {
                once1.set(true);
                act1.set(true);
                fs::rename(&sr1, &sv1).unwrap();
                fs::rename(&fk1, &sr1).unwrap();
            }
        });
        let (sr2, sv2, fk2, act2) = (
            snap_root.clone(),
            saved_root.clone(),
            fake_root.clone(),
            swapped_active.clone(),
        );
        digest_test_hooks::set("after_worker_reply", move || {
            if act2.replace(false) {
                fs::rename(&sr2, &fk2).unwrap();
                fs::rename(&sv2, &sr2).unwrap();
            }
        });

        let wrong_thm = "import Pkg.Mod\ntheorem mod_two : pkgVal = 2 := rfl\n";
        let rep_thm =
            eval_with_zygote_pool(&store, tc, &lp, &env_vars, &lean_bin, wrong_thm, false).unwrap();
        digest_test_hooks::clear();
        assert!(swapped_once.get(), "ancestor ABA hook must have fired");
        assert!(
            !rep_thm.ok,
            "ancestor directory ABA swap during import must never prove theorem on B: {rep_thm:?}"
        );

        // Subsequent warm-pool / verified-shard-cache call must also reject `pkgVal = 2` and prove `pkgVal = 1`.
        let rep_warm =
            eval_with_zygote_pool(&store, tc, &lp, &env_vars, &lean_bin, wrong_thm, false).unwrap();
        assert!(
            !rep_warm.ok,
            "warm pool / verified shard cache must not retain B's env or verdict: {rep_warm:?}"
        );
        let right_thm = "import Pkg.Mod\ntheorem mod_one : pkgVal = 1 := rfl\n";
        assert!(
            eval_with_zygote_pool(&store, tc, &lp, &env_vars, &lean_bin, right_thm, false)
                .unwrap()
                .ok
        );

        // 4. End-to-end fault injection across `try_local_zygote_eval_with_args` (`eval_shm_cache`):
        // Clear idle workers for this snapshot (`snap_dir`) so `try_local_zygote_eval_with_args`
        // spawns/imports fresh while `closure-snapshots` is swapped to `fake_root`, then restores
        // before `binding()`.
        if let Some(pool) = ZYGOTE_POOL.get() {
            if let Ok(mut guard) = pool.lock() {
                guard.retain(|(_, lp_key, _), _| {
                    !lp_key.starts_with(&snap_dir.to_string_lossy().to_string())
                });
            }
        }
        let ctx_eval = resolve_zygote_context(tc, &lp, &env_vars, &lean_bin, "Pkg.Mod");
        let file_name = "ancestor_dir_aba_eval.lean";
        let src = "import Pkg.Mod\n#eval pkgVal\n";
        let caller_cwd = env_vars.get("TURBO_LEAN_CALLER_CWD").cloned().or_else(|| {
            std::env::current_dir()
                .ok()
                .map(|p| p.to_string_lossy().to_string())
        });
        let cache_name_a =
            compute_eval_shm_cache_filename(&ctx_eval, file_name, caller_cwd.as_deref(), src, &[])
                .unwrap();
        let cache_path_a = store
            .fast_staging_dir()
            .join("eval_shm_cache")
            .join(&cache_name_a);
        let _ = fs::remove_file(&cache_path_a);

        TEST_NO_DAEMON.with(|c| c.set(true));
        let swapped_eval_once = std::rc::Rc::new(std::cell::Cell::new(false));
        let swapped_eval_active = std::rc::Rc::new(std::cell::Cell::new(false));
        let (sr3, sv3, fk3, once3, act3) = (
            snap_root.clone(),
            saved_root.clone(),
            fake_root.clone(),
            swapped_eval_once.clone(),
            swapped_eval_active.clone(),
        );
        digest_test_hooks::set("after_closure_snapshot", move || {
            if !once3.get() && sr3.is_dir() && fk3.is_dir() {
                once3.set(true);
                act3.set(true);
                fs::rename(&sr3, &sv3).unwrap();
                fs::rename(&fk3, &sr3).unwrap();
            }
        });
        let (sr4, sv4, fk4, act4) = (
            snap_root.clone(),
            saved_root.clone(),
            fake_root.clone(),
            swapped_eval_active.clone(),
        );
        digest_test_hooks::set("after_worker_reply", move || {
            if act4.replace(false) {
                fs::rename(&sr4, &fk4).unwrap();
                fs::rename(&sv4, &sr4).unwrap();
            }
        });
        let rep_eval = try_local_zygote_eval_with_args(
            &store,
            &env_vars,
            &lean_bin,
            tc,
            &lp,
            src,
            Some(file_name),
            60_000,
            &[],
        )
        .expect("eval must not error")
        .expect("eval must return A's output despite ancestor ABA swap");
        digest_test_hooks::clear();
        TEST_NO_DAEMON.with(|c| c.set(false));
        assert!(swapped_eval_once.get());
        assert!(
            rep_eval.ok && rep_eval.messages.join("\n").trim() == "1",
            "eval during ancestor ABA swap must return A's output (1), never B's (2): {rep_eval:?}"
        );
        if let Some(cached) = read_cached_eval_shm_reply(&cache_path_a) {
            assert_eq!(
                cached.messages.join("\n").trim(),
                "1",
                "eval_shm_cache must never contain B's output: {cached:?}"
            );
        }

        let _ = fs::remove_file(&cache_path_a);
        if let Some(pool) = ZYGOTE_POOL.get() {
            if let Ok(mut guard) = pool.lock() {
                guard.retain(|(_, lp_key, _), _| {
                    !lp_key.starts_with(&snap_dir.to_string_lossy().to_string())
                });
            }
        }
        purge_snapshot_dir(&fake_label_dir);
        purge_snapshot_dir(&snap_dir);
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_run_audited_lean_shard_at_rejects_live_source_toctou_and_aba_swap() {
        // The audited shard runs in the process's staging directory (`fast_staging_dir`), which
        // other tests repoint under these locks and then delete. Both env locks,
        // `env_test_lock` first like every other holder.
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let Some((tmp_dir, store, env_vars, lean_bin)) = open_test_zygote_env("audited_toctou")
        else {
            return;
        };
        struct ResetHooks;
        impl Drop for ResetHooks {
            fn drop(&mut self) {
                digest_test_hooks::clear();
            }
        }
        let _reset = ResetHooks;

        let live_file = tmp_dir.join("LiveToctou.lean");
        let in_mem_false = "theorem target : False := by trivial\n";
        let disk_true = "theorem target : True := trivial\n";
        let audit_targets: std::collections::HashSet<String> =
            ["_root_.target".to_string()].into_iter().collect();

        // Case A: file on disk overwritten before `lean` runs and left as `True`.
        fs::write(&live_file, in_mem_false).unwrap();
        let lf_a = live_file.clone();
        digest_test_hooks::set("audited_shard_before_lean", move || {
            fs::write(&lf_a, disk_true).unwrap();
        });
        let err_a = run_audited_lean_shard_at(
            &store.root,
            &store.fast_staging_dir(),
            &lean_bin,
            &env_vars,
            Some(&tmp_dir),
            Some(&live_file),
            in_mem_false,
            &audit_targets,
            false,
            &[],
            Some(60_000),
        )
        .expect_err("must reject live source overwrite to True before lean");
        assert!(
            format!("{err_a:#}").contains("KernelGate"),
            "unexpected error for Case A: {err_a:#}"
        );
        digest_test_hooks::clear();

        // Case B: ABA swap — overwritten with `True` before `lean`, then restored to `False` right after `lean`!
        fs::write(&live_file, in_mem_false).unwrap();
        let lf_b1 = live_file.clone();
        let lf_b2 = live_file.clone();
        digest_test_hooks::set("audited_shard_before_lean", move || {
            fs::write(&lf_b1, disk_true).unwrap();
        });
        digest_test_hooks::set("audited_shard_after_lean", move || {
            fs::write(&lf_b2, in_mem_false).unwrap();
        });
        let err_b = run_audited_lean_shard_at(
            &store.root,
            &store.fast_staging_dir(),
            &lean_bin,
            &env_vars,
            Some(&tmp_dir),
            Some(&live_file),
            in_mem_false,
            &audit_targets,
            false,
            &[],
            Some(60_000),
        )
        .expect_err("must reject ABA live source swap (False -> True -> False)");
        assert!(
            format!("{err_b:#}").contains("KernelGate"),
            "unexpected error for Case B: {err_b:#}"
        );
        digest_test_hooks::clear();

        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_exhausted_shard_fallback_budget_names_the_shard_file() {
        let Some((tmp_dir, store, env_vars, lean_bin)) = open_test_zygote_env("budget_shard_name")
        else {
            return;
        };
        let live_file = tmp_dir.join("SlowShard.lean");
        let src = "theorem target : True := trivial\n";
        fs::write(&live_file, src).unwrap();
        let audit_targets: std::collections::HashSet<String> =
            ["_root_.target".to_string()].into_iter().collect();
        let err = run_audited_lean_shard_at(
            &store.root,
            &store.fast_staging_dir(),
            &lean_bin,
            &env_vars,
            Some(&tmp_dir),
            Some(&live_file),
            src,
            &audit_targets,
            false,
            &[],
            Some(0),
        )
        .expect_err("an exhausted budget must not run `lean`");
        let msg = format!("{err:#}");
        assert!(msg.contains("timed out before fallback"), "{msg}");
        assert!(msg.contains("SlowShard.lean"), "{msg}");
        assert!(msg.contains("budget 0 ms"), "{msg}");
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    /// A directory check compiles shards it synthesized from a file (fast-import, coalesced,
    /// cross-file batch) from scratch, not from the live file; a fallback timeout must still
    /// name that file, for both an exhausted (zero) and a positive budget.
    #[test]
    #[cfg(unix)]
    fn test_directory_shard_fallback_timeout_names_the_source_file() {
        use std::os::unix::fs::PermissionsExt;
        let tmp_dir =
            std::env::temp_dir().join(format!("turbo_dir_shard_timeout_{}", next_tmp_id()));
        let bin = tmp_dir.join("toolchain").join("bin");
        fs::create_dir_all(&bin).unwrap();
        for (name, body) in [
            ("lean", "#!/bin/sh\nexec sleep 30\n"),
            ("lake", "#!/bin/sh\nexit 0\n"),
            ("leanc", "#!/bin/sh\nexit 0\n"),
        ] {
            let p = bin.join(name);
            fs::write(&p, body).unwrap();
            fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
        }
        let store = TurboStore::open(Some(&tmp_dir)).expect("open store");
        let project = tmp_dir.join("project");
        fs::create_dir_all(&project).unwrap();
        let file = project.join("Pkg").join("SlowShard.lean");
        let origin = shard_origin_label(&[file.as_path()]);
        let audit: std::collections::HashSet<String> =
            ["_root_.target".to_string()].into_iter().collect();
        for (budget, why) in [(0, "timed out before fallback"), (200, "timed out after 200ms")] {
            let err = run_audited_lean_shard_from_files(
                &store,
                &bin.join("lean"),
                &std::collections::HashMap::new(),
                Some(&project),
                &origin,
                "theorem target : True := trivial\n",
                &audit,
                &[],
                Some(budget),
            )
            .expect_err("the shard fallback must time out");
            let msg = format!("{err:#}");
            assert!(msg.contains(why), "{msg}");
            assert!(msg.contains(&format!("`{}`", file.display())), "{msg}");
            assert!(msg.contains(&format!("budget {budget} ms")), "{msg}");
            assert!(!msg.contains("an inline source"), "{msg}");
        }

        let (a, b) = (project.join("A.lean"), project.join("B.lean"));
        let cross = shard_origin_label(&[a.as_path(), b.as_path()]);
        assert!(cross.contains(&format!("`{}`", a.display())), "{cross}");
        assert!(cross.contains(&format!("`{}`", b.display())), "{cross}");
        let many: Vec<PathBuf> = (0..5).map(|i| project.join(format!("F{i}.lean"))).collect();
        let many_refs: Vec<&Path> = many.iter().map(PathBuf::as_path).collect();
        let many_label = shard_origin_label(&many_refs);
        assert!(many_label.contains("5 files") && many_label.contains("+2 more"), "{many_label}");

        // Every directory-check fallback must go through the path-naming entry point.
        let directory_rs = include_str!("../check/directory.rs");
        assert!(
            !directory_rs.contains("zygote::run_audited_lean_shard("),
            "directory.rs calls the unnamed shard fallback"
        );
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_daemon_eval_with_lake_input_dir_needs_tracks_edits_without_identity_mismatch() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        // Second lock, same order as every other dual-lock test: this test reads and plants
        // eval cache files in the process's staging directory, which the policy and staging
        // tests repoint under `BWRAP_TEST_ENV_LOCK`.
        let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let Some((tmp_dir, store, mut env_vars, lean_bin)) =
            open_test_zygote_env("daemon_eval_lake_inputs")
        else {
            return;
        };
        TEST_NO_DAEMON.with(|c| c.set(false));

        let tc = "leanprover/lean4:v4.36.0";
        let proj_dir = tmp_dir.join("workspace");
        let outside_dir = tmp_dir.join("outside");
        fs::create_dir_all(proj_dir.join("Data")).unwrap();
        fs::create_dir_all(&outside_dir).unwrap();
        fs::write(
            proj_dir.join("lean-toolchain"),
            include_str!("../../../../lean/lean-toolchain"),
        )
        .unwrap();
        fs::write(
            proj_dir.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage demo\ninput_dir smokeSources where\n  path := \"Data\"\n  filter := .extension \"sol\"\n@[default_target]\nlean_lib Smoke where\n  globs := #[.submodules `Smoke]\n  needs := #[smokeSources]\n",
        )
        .unwrap();
        let input_path = proj_dir.join("Data/a.sol");
        fs::write(&input_path, "contract A {}").unwrap();

        let srv_dir = tmp_dir.join("srv_store");
        let _ = TurboStore::open(Some(&srv_dir)).unwrap();
        let port = TcpListener::bind("127.0.0.1:0")
            .unwrap()
            .local_addr()
            .unwrap()
            .port();
        let addr = format!("127.0.0.1:{port}");
        let tok = "eval-lake-inputs-daemon-tok";
        let (srv_dir_bg, addr_bg, tok_bg) = (srv_dir.clone(), addr.clone(), tok.to_string());
        std::thread::spawn(move || {
            let _ = crate::server::run_server_with_auth(
                Some(&srv_dir_bg),
                &addr_bg,
                false,
                Some(&tok_bg),
                false,
            );
        });
        for _ in 0..40 {
            if std::net::TcpStream::connect(&addr).is_ok() {
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        let (_, exe_mtime_sec, exe_mtime_nsec, daemon_cache_dir, state_file) =
            current_exe_daemon_paths(&store).unwrap();
        fs::create_dir_all(&daemon_cache_dir).unwrap();
        let daemon_info = LocalZygoteDaemonInfo {
            addr: addr.clone(),
            pid: std::process::id(),
            exe_mtime_sec,
            exe_mtime_nsec,
            auth_token: tok.to_string(),
            policy: daemon_policy(),
            build_epoch: crate::TURBO_LEAN_BUILD_EPOCH.to_string(),
            generation: String::new(),
        };
        let daemon_json = serde_json::to_vec(&daemon_info).unwrap();
        fs::write(&state_file, &daemon_json).unwrap();
        fs::write(store.root.join("zygote_daemon.json"), &daemon_json).unwrap();

        let canon_proj = proj_dir.canonicalize().unwrap_or_else(|_| proj_dir.clone());
        let canon_outside = outside_dir
            .canonicalize()
            .unwrap_or_else(|_| outside_dir.clone());
        env_vars.remove("LEAN_PATH");
        env_vars.insert(
            "TURBO_LEAN_PROJECT_DIR".to_string(),
            canon_proj.to_string_lossy().to_string(),
        );
        env_vars.insert(
            "TURBO_LEAN_CALLER_CWD".to_string(),
            canon_outside.to_string_lossy().to_string(),
        );

        let scratch_file = canon_proj.join("Scratch.lean");
        let scratch_name = scratch_file.to_string_lossy().to_string();
        let src = format!(
            "def solText : String := include_str \"Data/a.sol\"\n-- {}\n#eval solText\n",
            next_tmp_id()
        );

        crate::module_builder::reset_lake_inputs_tag_memo();
        let rep1 = try_local_zygote_eval_with_args(
            &store,
            &env_vars,
            &lean_bin,
            tc,
            "",
            &src,
            Some(&scratch_name),
            60_000,
            &[],
        )
        .expect("daemon /eval must not error")
        .expect("daemon /eval must preserve TURBO_LEAN_PROJECT_DIR and match execution_identity");
        assert!(
            rep1.ok && rep1.messages.join("\n").contains("contract A {}"),
            "unexpected daemon /eval v1 reply: {rep1:?}"
        );
        let (imports, _) = split_shard_for_zygote(&src);
        crate::module_builder::reset_lake_inputs_tag_memo();
        let ctx1 = resolve_zygote_context(tc, "", &env_vars, &lean_bin, &imports);
        let cache_name1 = compute_eval_shm_cache_filename(
            &ctx1,
            &scratch_name,
            env_vars.get("TURBO_LEAN_CALLER_CWD").map(String::as_str),
            &src,
            &[],
        )
        .unwrap();
        let cache_path1 = store
            .fast_staging_dir()
            .join("eval_shm_cache")
            .join(&cache_name1);
        assert!(
            read_cached_eval_shm_reply(&cache_path1).is_some(),
            "Bound daemon /eval on Lake-input workspace must populate eval_shm_cache"
        );

        // Also verify when `file_name` is bare (`None` or `"Bare.lean"` without parent dir) and
        // `cwd` is outside the project, `TURBO_LEAN_PROJECT_DIR` is still forwarded and matched
        // without HTTP 409 identity mismatch.
        let bare_src = format!("-- {}\n#eval (41 + 1)\n", next_tmp_id());
        crate::module_builder::reset_lake_inputs_tag_memo();
        let bare_rep = try_local_zygote_eval_with_args(
            &store,
            &env_vars,
            &lean_bin,
            tc,
            "",
            &bare_src,
            Some("Bare.lean"),
            60_000,
            &[],
        )
        .expect("daemon /eval must not error")
        .expect(
            "daemon /eval with bare file_name and outside cwd must forward TURBO_LEAN_PROJECT_DIR",
        );
        assert!(bare_rep.ok && bare_rep.messages.join("\n").trim() == "42");
        let (bare_imports, _) = split_shard_for_zygote(&bare_src);
        crate::module_builder::reset_lake_inputs_tag_memo();
        let bare_ctx = resolve_zygote_context(tc, "", &env_vars, &lean_bin, &bare_imports);
        let bare_cache_path = store.fast_staging_dir().join("eval_shm_cache").join(
            compute_eval_shm_cache_filename(
                &bare_ctx,
                "Bare.lean",
                env_vars.get("TURBO_LEAN_CALLER_CWD").map(String::as_str),
                &bare_src,
                &[],
            )
            .unwrap(),
        );

        fs::write(&input_path, "contract B {}").unwrap();
        crate::module_builder::reset_lake_inputs_tag_memo();
        let rep2 = try_local_zygote_eval_with_args(
            &store,
            &env_vars,
            &lean_bin,
            tc,
            "",
            &src,
            Some(&scratch_name),
            60_000,
            &[],
        )
        .expect("daemon /eval must not error")
        .expect("daemon /eval after input_dir edit must succeed with updated identity");
        assert!(
            rep2.ok && rep2.messages.join("\n").contains("contract B {}"),
            "daemon /eval must observe edited input_dir file instead of stale eval_shm_cache or worker: {rep2:?}"
        );

        crate::module_builder::reset_lake_inputs_tag_memo();
        let ctx2 = resolve_zygote_context(tc, "", &env_vars, &lean_bin, &imports);
        assert_ne!(
            ctx1.identity, ctx2.identity,
            "editing declared input_dir file must rotate execution_identity"
        );
        let cache_name2 = compute_eval_shm_cache_filename(
            &ctx2,
            &scratch_name,
            env_vars.get("TURBO_LEAN_CALLER_CWD").map(String::as_str),
            &src,
            &[],
        )
        .unwrap();
        let cache_path2 = store
            .fast_staging_dir()
            .join("eval_shm_cache")
            .join(&cache_name2);
        assert_ne!(cache_name1, cache_name2);

        let _ = fs::remove_file(&bare_cache_path);
        let _ = fs::remove_file(&cache_path1);
        let _ = fs::remove_file(&cache_path2);
        let _ = fs::remove_file(&state_file);
        let _ = fs::remove_file(store.root.join("zygote_daemon.json"));
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_zygote_coalesced_batch_attests_only_non_stub_theorems_and_blocks_prefix_sorry() {
        let Some((tmp_dir, store, env_vars, lean_bin)) = open_test_zygote_env("coal_decl_types")
        else {
            return;
        };
        let toolchain = "leanprover/lean4:v4.36.0";

        let clean_coalesced = "\
theorem cached_stub : True := sorry

theorem uncached_first : 1 + 1 = 2 := rfl

theorem uncached_second : 2 + 2 = 4 := rfl
";
        let rep_ok = eval_with_zygote_pool_for_targets(
            &store,
            toolchain,
            "",
            &env_vars,
            &lean_bin,
            clean_coalesced,
            &[
                "_root_.uncached_first".to_string(),
                "_root_.uncached_second".to_string(),
            ],
            None,
            &[],
        )
        .unwrap();
        assert!(rep_ok.ok && rep_ok.kernel_gate_active, "{rep_ok:?}");
        assert!(
            !rep_ok.decl_types.contains_key("cached_stub"),
            "explicit sorry stub in prefix must not be attested as a verified theorem: {:?}",
            rep_ok.decl_types
        );
        assert!(
            rep_ok.decl_types.contains_key("uncached_first")
                && rep_ok.decl_types.contains_key("uncached_second"),
            "all non-stub theorems across prefix and body must be attested: {:?}",
            rep_ok.decl_types
        );

        let sneaky_coalesced = "\
theorem cached_stub : True := sorry

theorem sneaky_in_prefix : 1 = 2 := by sorry

theorem uncached_tail : 2 + 2 = 4 := rfl
";
        let rep_bad = eval_with_zygote_pool_for_targets(
            &store,
            toolchain,
            "",
            &env_vars,
            &lean_bin,
            sneaky_coalesced,
            &["_root_.uncached_tail".to_string()],
            None,
            &[],
        )
        .unwrap();
        assert!(
            !rep_bad.ok,
            "tactic sorry inside non-stub theorem in prefix must be rejected even with allow_stub: {rep_bad:?}"
        );
        assert!(
            rep_bad
                .errors
                .iter()
                .any(|e| e.contains("sorryAx") || e.contains("`sorry` theorem")),
            "{rep_bad:?}"
        );

        let _ = fs::remove_dir_all(&tmp_dir);
    }

    /// Policy-audit repair: a failing multi-module batch whose members each pass alone is
    /// retried on halves **only** after a positively evidenced resource failure (an allocation
    /// failure without a rejection, no structured reply). These are never retried, so they are
    /// never turned into a pass:
    /// - a structured rejection; violations under `ok: true`; an `ok` reply with the wrong module
    ///   list; a reply that is not JSON;
    /// - an allocation marker mixed with a rejection;
    /// - an unexplained `SIGKILL`;
    /// - a timeout;
    /// - a spawn failure.
    #[cfg(unix)]
    #[test]
    fn test_audit_batch_retries_only_evidenced_resource_failures() {
        let _env = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let tmp = std::env::temp_dir().join(format!("turbo_lean_audit_no_retry_{}_{}", std::process::id(), crate::pack::next_tmp_id()));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&tmp).unwrap();
        fs::write(tmp.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(tmp.join("lakefile.toml"), "name = \"nr\"\n[[lean_lib]]\nname = \"Nr\"\n").unwrap();
        let Ok(cfg) = crate::module_builder::resolve_project_config(&tmp) else {
            let _ = fs::remove_dir_all(&tmp);
            return;
        };
        let store_root = tmp.join("store");
        fs::create_dir_all(&store_root).unwrap();
        let worker = ensure_zygote_binary_at(&store_root, &cfg.lean_bin, &build_auditor_bootstrap_env(&cfg))
            .expect("prepare zygote worker");
        let (log, mode) = (tmp.join("argv.log"), tmp.join("mode"));
        let script = format!(
            "#!/bin/sh\nif [ \"$1\" = --spy-probe ]; then exit 0; fi\nprintf '%s\\n' \"$*\" >> '{log}'\n[ \"$1\" = --audit-modules ] || exit 99\nshift\nmods=''\nn=0\nfor a in \"$@\"; do case \"$a\" in --*) ;; *) mods=\"$a\"; n=$((n+1));; esac; done\nif [ \"$n\" -gt 1 ]; then\n  case \"$(cat '{mode}')\" in\n    reject) echo '{{\"ok\":false,\"audited\":[\"Nr.A\",\"Nr.B\"],\"violations\":[\"[TurboLean.KernelGate] custom axiom `x` in `Nr.A` is forbidden\"]}}'; exit 1;;\n    violations_ok) echo '{{\"ok\":true,\"audited\":[\"Nr.A\",\"Nr.B\"],\"violations\":[\"v\"]}}'; exit 0;;\n    wrong_list) echo '{{\"ok\":true,\"audited\":[\"Nr.A\"],\"violations\":[]}}'; exit 0;;\n    garbage) echo 'not json'; exit 0;;\n    mixed) echo '(kernel) declaration type mismatch' >&2; echo 'std::bad_alloc' >&2; exit 1;;\n    kill) kill -KILL $$;;\n    sleep) sleep 30;;\n    alloc) echo \"terminate called after throwing an instance of 'std::bad_alloc'\" >&2; exit 134;;\n  esac\nfi\nprintf '{{\"ok\":true,\"audited\":[\"%s\"],\"violations\":[]}}\\n' \"$mods\"\nexit 0\n",
            log = log.display(),
            mode = mode.display()
        );
        install_test_worker(&worker, &script);
        for attempt in 0u32.. {
            match Command::new(&worker).arg("--spy-probe").status() {
                Ok(status) => {
                    assert!(status.success());
                    break;
                }
                Err(e) if e.raw_os_error() == Some(libc::ETXTBSY) && attempt < 100 => {
                    std::thread::sleep(std::time::Duration::from_millis(20))
                }
                Err(e) => panic!("{e}"),
            }
        }
        let (lean_path_env, _) = crate::module_builder::build_lean_search_path(&cfg, true);
        let mods = ["Nr.A".to_string(), "Nr.B".to_string()];
        let audit = || {
            audit_compiled_module_batch_exec_pinned(&store_root, &cfg, &mods, &lean_path_env, &[], false, false, false, None, None)
        };
        let calls = || -> usize {
            let n = fs::read_to_string(&log).unwrap_or_default().lines().count();
            fs::write(&log, "").unwrap();
            n
        };
        let _timeout = EnvVarGuard::capture("TURBO_LEAN_AUDIT_TIMEOUT_SECS");
        std::env::set_var("TURBO_LEAN_AUDIT_TIMEOUT_SECS", "2");
        for m in ["reject", "violations_ok", "wrong_list", "garbage", "mixed", "kill", "sleep"] {
            fs::write(&mode, m).unwrap();
            calls();
            let err = audit().expect_err(m);
            assert_eq!(calls(), 1, "{m}: never retried on halves (each member passes alone): {err:#}");
        }
        // Positive control: an evidenced allocation failure is retried on halves, which pass.
        fs::write(&mode, "alloc").unwrap();
        calls();
        audit().expect("an allocation failure recovers on halves");
        assert_eq!(calls(), 3, "batch, then one child per half");
        // A spawn failure (the worker cannot be executed) is an error, never retried.
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&worker, fs::Permissions::from_mode(0o600)).unwrap();
        calls();
        assert!(audit().is_err());
        assert_eq!(calls(), 0, "nothing ran");
        let _ = fs::remove_dir_all(&tmp);
    }

    #[cfg(unix)]
    #[test]
    fn test_audit_compiled_modules_bisects_colliding_root_main_modules_across_processes() {
        let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_audit_main_collide_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(tmp_dir.join("App")).unwrap();
        fs::write(tmp_dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            tmp_dir.join("lakefile.toml"),
            "name = \"app_pkg\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nroots = [\"App.MainA\", \"App.MainB\", \"App.Sorry\"]\n",
        )
        .unwrap();
        fs::write(
            tmp_dir.join("App/MainA.lean"),
            "def main : IO Unit := pure ()\ntheorem mainA_ok : (1 : Nat) = 1 := rfl\n",
        )
        .unwrap();
        fs::write(
            tmp_dir.join("App/MainB.lean"),
            "def main : IO UInt32 := pure 0\ntheorem mainB_ok : (2 : Nat) = 2 := rfl\n",
        )
        .unwrap();
        fs::write(
            tmp_dir.join("App/Sorry.lean"),
            "theorem t_sorry : 1 = 2 := sorry\n",
        )
        .unwrap();
        let Ok(cfg) = crate::module_builder::resolve_project_config(&tmp_dir) else {
            let _ = fs::remove_dir_all(&tmp_dir);
            return;
        };
        let env = build_auditor_bootstrap_env(&cfg);
        let ld = env.get("LD_LIBRARY_PATH").cloned().unwrap_or_default();
        let olean_dir = tmp_dir.join(".lake/build/lib/lean/App");
        fs::create_dir_all(&olean_dir).unwrap();
        for (src, olean) in [
            ("App/MainA.lean", "MainA.olean"),
            ("App/MainB.lean", "MainB.olean"),
            ("App/Sorry.lean", "Sorry.olean"),
        ] {
            let out = Command::new(&cfg.lean_bin)
                .current_dir(&tmp_dir)
                .arg("-R")
                .arg(&tmp_dir)
                .arg("-o")
                .arg(olean_dir.join(olean))
                .arg(tmp_dir.join(src))
                .env("LEAN_PATH", &cfg.toolchain_lib_lean)
                .env("LD_LIBRARY_PATH", &ld)
                .output()
                .unwrap();
            assert!(
                out.status.success(),
                "lean compile {} failed: {:?}",
                src,
                out
            );
        }
        let fake_bwrap =
            crate::module_builder::ScopedTestBwrapOverride::write_fake_bwrap_script(&tmp_dir)
                .unwrap();
        let _bwrap =
            crate::module_builder::ScopedTestBwrapOverride::set(fake_bwrap.to_string_lossy());
        let store = TurboStore::open(Some(&tmp_dir.join("store"))).unwrap();
        let (lean_path_env, _) = crate::module_builder::build_lean_search_path(&cfg, true);

        crate::shm_cache::reset_recorded_child_exit_status();
        kernel_replay_modules_exec_pinned(
            &tmp_dir.join("store"), &cfg, &["App.MainA".into(),"App.MainB".into()],
            &lean_path_env, &[], false, None, None,
        ).expect("typed isolation of sibling main roots succeeds");
        let residue = crate::shm_cache::take_recorded_child_exit_status();
        eprintln!("director sibling replay success, ledger={residue:?}");
        assert!(residue.is_none(), "isolated sibling replay must leave no failed-child receipt");

        for is_untrusted in [false, true] {
            audit_compiled_modules_with_zygote(
                &store,
                &cfg,
                &["App.MainA".to_string(), "App.MainB".to_string()],
                &lean_path_env,
                &[],
                is_untrusted,
            )
            .unwrap_or_else(|e| {
                panic!("colliding root `main` modules must pass batch audit via process bisection (untrusted={is_untrusted}): {e:#}")
            });

            let err = audit_compiled_modules_with_zygote(
                &store,
                &cfg,
                &[
                    "App.MainA".to_string(),
                    "App.MainB".to_string(),
                    "App.Sorry".to_string(),
                ],
                &lean_path_env,
                &[],
                is_untrusted,
            )
            .unwrap_err()
            .to_string();
            assert!(
                err.contains("sorryAx"),
                "bisected batch audit must still reject sorryAx (untrusted={is_untrusted}): {err}"
            );
        }
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_speed4_zygote_eval_reply_attaches_timeout_hotspots_while_failing_closed() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_speed4_zygote_hotspots_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = std::fs::remove_dir_all(&tmp_dir);
        std::fs::create_dir_all(&tmp_dir).unwrap();
        std::fs::write(
            tmp_dir.join("lean-toolchain"),
            include_str!("../../../../lean/lean-toolchain"),
        )
        .unwrap();
        std::fs::write(
            tmp_dir.join("lakefile.toml"),
            "name = \"hot\"\n[[lean_lib]]\nname = \"Hot\"\n",
        )
        .unwrap();
        let Ok(cfg) = crate::module_builder::resolve_project_config(&tmp_dir) else {
            let _ = std::fs::remove_dir_all(&tmp_dir);
            return;
        };
        let store = crate::TurboStore::open(Some(&tmp_dir.join("store"))).unwrap();
        let env_vars = build_auditor_bootstrap_env(&cfg);

        let src = "\
def stepId (n : Nat) : Nat := n
@[simp] theorem loop_step (n : Nat) : stepId n = stepId (stepId n) := rfl

set_option maxHeartbeats 500 in
theorem simp_blowup (n : Nat) : stepId n = 1 := by
  simp [loop_step]
";
        let rep = eval_with_zygote_pool(
            &store,
            &cfg.toolchain,
            &cfg.toolchain_lib_lean.to_string_lossy(),
            &env_vars,
            &cfg.lean_bin,
            src,
            false,
        )
        .unwrap();

        assert!(
            !rep.ok,
            "heartbeat timeout must fail closed (`rep.ok == false`), got {:?}",
            rep
        );
        assert!(
            !rep.timeout_hotspots.is_empty() || !rep.simp_hotspots.is_empty(),
            "`ZygoteEvalReply` must directly carry `timeout_hotspots` or `simp_hotspots` on heartbeat timeout: {:?}",
            rep
        );
        let formatted = format_hotspot_diagnostics(&rep.timeout_hotspots, &rep.simp_hotspots);
        assert!(
            formatted.contains("[hotspot]"),
            "formatted hotspot diagnostics must include `[hotspot]`: {formatted}"
        );
        let _ = std::fs::remove_dir_all(&tmp_dir);
    }

    #[cfg(unix)]
    #[test]
    fn ensure_zygote_binary_at_rejects_planted_symlink_or_group_writable_cached_bin() {
        use std::os::unix::fs::PermissionsExt;
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_zygote_cached_bin_perm_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap_or_default()
                .as_nanos()
        ));
        let store_1 = tmp_dir.join("store_1");
        let store_2 = tmp_dir.join("store_2");
        fs::create_dir_all(&store_1).unwrap();
        fs::create_dir_all(&store_2).unwrap();

        let proj = tmp_dir.join("proj");
        fs::create_dir_all(&proj).unwrap();
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"zp\"\n[[lean_lib]]\nname = \"Zp\"\n",
        )
        .unwrap();
        let Ok(cfg) = crate::module_builder::resolve_project_config(&proj) else {
            let _ = fs::remove_dir_all(&tmp_dir);
            return;
        };
        let env_vars = build_auditor_bootstrap_env(&cfg);
        let valid_bin = ensure_zygote_binary_at(&store_1, &cfg.lean_bin, &env_vars).unwrap();
        let bin_name = valid_bin.file_name().unwrap().to_os_string();

        let bin_dir_2 = store_2.join("fastcheck_bins");
        fs::create_dir_all(&bin_dir_2).unwrap();
        fs::set_permissions(&bin_dir_2, fs::Permissions::from_mode(0o777)).unwrap();

        let decoy = tmp_dir.join("decoy_bin");
        fs::write(&decoy, b"#!/bin/sh\nexit 99\n").unwrap();
        fs::set_permissions(&decoy, fs::Permissions::from_mode(0o700)).unwrap();

        let planted = bin_dir_2.join(&bin_name);
        std::os::unix::fs::symlink(&decoy, &planted).unwrap();
        let repaired = ensure_zygote_binary_at(&store_2, &cfg.lean_bin, &env_vars).unwrap();
        assert_eq!(repaired, planted);
        assert!(
            !fs::symlink_metadata(&repaired)
                .unwrap()
                .file_type()
                .is_symlink(),
            "planted symlink cached_bin must be replaced with an owned regular file"
        );
        assert_eq!(
            fs::symlink_metadata(&bin_dir_2)
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o700,
            "fastcheck_bins directory must be tightened to 0700"
        );

        fs::remove_file(&planted).unwrap();
        fs::write(&planted, b"corrupted").unwrap();
        fs::set_permissions(&planted, fs::Permissions::from_mode(0o775)).unwrap();
        let repaired_2 = ensure_zygote_binary_at(&store_2, &cfg.lean_bin, &env_vars).unwrap();
        assert!(owned_private_file(&repaired_2));
        assert_ne!(fs::read(&repaired_2).unwrap(), b"corrupted");

        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[cfg(unix)]
    #[test]
    fn test_audit_compiled_modules_parallel_multichunk_persists_kernel_audited_authority() {
        // `TURBO_LEAN_AUDIT_BATCH_SIZE=1` and `TURBO_LEAN_JOBS=2` stay set for the whole of a
        // 34-module audit (minutes), and the audit tests that hold no lock read both while it
        // runs: the batch size decides how an audit is chunked, the job count how wide it fans
        // out. The locks below only exclude other lock holders, so the body runs in its own
        // process.
        if run_in_isolated_child(
            "test_audit_compiled_modules_parallel_multichunk_persists_kernel_audited_authority",
            "TURBO_LEAN_TEST_MULTICHUNK_CHILD",
        ) {
            return;
        }
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_audit_multichunk_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        let proj = tmp_dir.join("proj");
        fs::create_dir_all(proj.join("Mc")).unwrap();
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        let mut mod_names = Vec::new();
        let mut roots_toml = Vec::new();
        for idx in 0..34 {
            let m = format!("Mc.M{idx:02}");
            roots_toml.push(format!("\"{m}\""));
            fs::write(
                proj.join(format!("Mc/M{idx:02}.lean")),
                format!("theorem t_{idx:02} : ({idx} : Nat) = {idx} := rfl\n"),
            )
            .unwrap();
            mod_names.push(m);
        }
        fs::write(
            proj.join("lakefile.toml"),
            format!(
                "name = \"mc_pkg\"\ndefaultTargets = [\"Mc\"]\n[[lean_lib]]\nname = \"Mc\"\nroots = [{}]\n",
                roots_toml.join(", ")
            ),
        )
        .unwrap();
        let Ok(cfg) = crate::module_builder::resolve_project_config(&proj) else {
            let _ = fs::remove_dir_all(&tmp_dir);
            return;
        };
        let env = build_auditor_bootstrap_env(&cfg);
        let ld = env.get("LD_LIBRARY_PATH").cloned().unwrap_or_default();
        let olean_dir = proj.join(".lake/build/lib/lean/Mc");
        fs::create_dir_all(&olean_dir).unwrap();
        for idx in 0..34 {
            let src = format!("Mc/M{idx:02}.lean");
            let olean = format!("M{idx:02}.olean");
            let out = Command::new(&cfg.lean_bin)
                .current_dir(&proj)
                .arg("-R")
                .arg(&proj)
                .arg("-o")
                .arg(olean_dir.join(&olean))
                .arg(proj.join(&src))
                .env("LEAN_PATH", &cfg.toolchain_lib_lean)
                .env("LD_LIBRARY_PATH", &ld)
                .output()
                .unwrap();
            assert!(out.status.success(), "lean compile {src} failed: {:?}", out);
        }
        let store_dir = tmp_dir.join("external_store");
        let store = TurboStore::open(Some(&store_dir)).unwrap();
        let (lean_path_env, _) = crate::module_builder::build_lean_search_path(&cfg, true);

        let prev_batch = std::env::var_os("TURBO_LEAN_AUDIT_BATCH_SIZE");
        let prev_jobs = std::env::var_os("TURBO_LEAN_JOBS");
        std::env::set_var("TURBO_LEAN_AUDIT_BATCH_SIZE", "1");
        std::env::set_var("TURBO_LEAN_JOBS", "2");
        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            audit_compiled_modules_with_zygote(
                &store,
                &cfg,
                &mod_names,
                &lean_path_env,
                &[],
                false,
            )
            .expect("parallel multi-chunk audit_compiled_modules_with_zygote must succeed");

            let mut lookup =
                crate::module_builder::ReplayLookupBatchCache::new(&store, &cfg, &lean_path_env);
            for m in &mod_names {
                let olean_path = lookup
                    .resolve_module_olean(m)
                    .unwrap_or_else(|| panic!("expected resolved .olean for {m}"));
                assert!(
                    lookup.is_audited_in_store(&store, &cfg, &lean_path_env, m, &olean_path),
                    "parallel multi-chunk audit must persist kernel_audited_oleans_auth for {m}"
                );
            }
        }));
        match prev_batch {
            Some(v) => std::env::set_var("TURBO_LEAN_AUDIT_BATCH_SIZE", v),
            None => std::env::remove_var("TURBO_LEAN_AUDIT_BATCH_SIZE"),
        }
        match prev_jobs {
            Some(v) => std::env::set_var("TURBO_LEAN_JOBS", v),
            None => std::env::remove_var("TURBO_LEAN_JOBS"),
        }
        let _ = fs::remove_dir_all(&tmp_dir);
        if let Err(p) = res {
            std::panic::resume_unwind(p);
        }
    }

    #[test]
    fn test_audit_and_replay_bind_immutable_closure_snapshot_against_live_olean_swap() {
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_audit_closure_swap_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        let proj = tmp_dir.join("proj");
        fs::create_dir_all(proj.join("Sw")).unwrap();
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"sw_pkg\"\ndefaultTargets = [\"Sw\"]\n[[lean_lib]]\nname = \"Sw\"\nroots = [\"Sw.Base\", \"Sw.Leaf\"]\n",
        )
        .unwrap();
        fs::write(
            proj.join("Sw/Base.lean"),
            "theorem t_base : True := trivial\n",
        )
        .unwrap();
        fs::write(
            proj.join("Sw/Leaf.lean"),
            "import Sw.Base\ntheorem t_leaf : True := t_base\n",
        )
        .unwrap();
        let Ok(cfg) = crate::module_builder::resolve_project_config(&proj) else {
            let _ = fs::remove_dir_all(&tmp_dir);
            return;
        };
        let env = build_auditor_bootstrap_env(&cfg);
        let ld = env.get("LD_LIBRARY_PATH").cloned().unwrap_or_default();
        let olean_dir = proj.join(".lake/build/lib/lean/Sw");
        fs::create_dir_all(&olean_dir).unwrap();
        let compile_mod = |src: &str, out_path: &Path, lp: &str| {
            let out = Command::new(&cfg.lean_bin)
                .current_dir(&proj)
                .arg("-R")
                .arg(&proj)
                .arg("-o")
                .arg(out_path)
                .arg(proj.join(src))
                .env("LEAN_PATH", lp)
                .env("LD_LIBRARY_PATH", &ld)
                .output()
                .unwrap();
            assert!(out.status.success(), "lean compile {src} failed: {:?}", out);
        };
        let base_olean = olean_dir.join("Base.olean");
        let leaf_olean = olean_dir.join("Leaf.olean");
        compile_mod(
            "Sw/Base.lean",
            &base_olean,
            &cfg.toolchain_lib_lean.to_string_lossy(),
        );
        let (lean_path_env, _) = crate::module_builder::build_lean_search_path(&cfg, true);
        compile_mod("Sw/Leaf.lean", &leaf_olean, &lean_path_env);
        let clean_leaf_bytes = fs::read(&leaf_olean).unwrap();

        let bad_leaf_src = tmp_dir.join("BadLeaf.lean");
        fs::write(
            proj.join("Sw/Leaf.lean"),
            "import Sw.Base\ntheorem t_leaf : 1 = 2 := sorry\n",
        )
        .unwrap();
        let sorry_leaf_olean = tmp_dir.join("SorryLeaf.olean");
        compile_mod("Sw/Leaf.lean", &sorry_leaf_olean, &lean_path_env);
        let sorry_leaf_bytes = fs::read(&sorry_leaf_olean).unwrap();
        let _ = bad_leaf_src;
        fs::write(
            proj.join("Sw/Leaf.lean"),
            "import Sw.Base\ntheorem t_leaf : True := t_base\n",
        )
        .unwrap();
        fs::write(&leaf_olean, &clean_leaf_bytes).unwrap();

        // 1) Trusted multi-module `audit_compiled_modules_with_zygote`: swap live `Leaf.olean` to
        //    `sorryAx` right after pre-replay (`audit_after_replay`). Both `--skip-child-replay`
        //    audit and authority recording stay pinned to the clean snapshot, AND the entrypoint
        //    fails closed because live `Leaf.olean` diverged from the audited snapshot, while the
        //    live `sorryAx` `.olean` on disk is NOT stamped as audited in `TurboStore`.
        let store_dir = tmp_dir.join("store_audit");
        let store = TurboStore::open(Some(&store_dir)).unwrap();
        let swap_path = leaf_olean.clone();
        let bad_bytes = sorry_leaf_bytes.clone();
        digest_test_hooks::set("audit_after_replay", move || {
            fs::write(&swap_path, &bad_bytes).unwrap();
        });
        let mods = vec!["Sw.Base".to_string(), "Sw.Leaf".to_string()];
        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let err =
                audit_compiled_modules_with_zygote(&store, &cfg, &mods, &lean_path_env, &[], false)
                    .expect_err("live `.olean` swap during audit must fail closed for callers");
            assert!(
                err.to_string().contains("fail-closed"),
                "expected fail-closed live-divergence error, got: {err:#}"
            );
            let mut lookup_bad =
                crate::module_builder::ReplayLookupBatchCache::new(&store, &cfg, &lean_path_env);
            assert!(
                !lookup_bad.is_audited_in_store(&store, &cfg, &lean_path_env, "Sw.Leaf", &leaf_olean),
                "post-replay swapped `sorryAx` Leaf.olean on disk must NOT inherit audited authority!"
            );
            fs::write(&leaf_olean, &clean_leaf_bytes).unwrap();
            let mut lookup_clean =
                crate::module_builder::ReplayLookupBatchCache::new(&store, &cfg, &lean_path_env);
            assert!(
                lookup_clean.is_audited_in_store(
                    &store,
                    &cfg,
                    &lean_path_env,
                    "Sw.Leaf",
                    &leaf_olean
                ),
                "the exact clean snapshot Leaf.olean bytes MUST hold audited authority"
            );
        }));
        digest_test_hooks::clear();
        if let Err(p) = res {
            let _ = fs::remove_dir_all(&tmp_dir);
            std::panic::resume_unwind(p);
        }

        // 2) `replay_and_audit_modules_with_zygote`: swap live `Leaf.olean` right after closure
        //    replay (`replay_and_audit_after_replay`) and verify it fails closed and live `sorryAx`
        //    gets zero authority.
        fs::write(&leaf_olean, &clean_leaf_bytes).unwrap();
        let store2 = TurboStore::open(Some(&tmp_dir.join("store_unified"))).unwrap();
        let swap_path2 = leaf_olean.clone();
        let bad_bytes2 = sorry_leaf_bytes.clone();
        digest_test_hooks::set("replay_and_audit_after_replay", move || {
            fs::write(&swap_path2, &bad_bytes2).unwrap();
        });
        let res2 = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let err2 = replay_and_audit_modules_with_zygote(
                &store2,
                &cfg,
                &["Sw.Leaf".to_string()],
                &["Sw.Base".to_string()],
                &lean_path_env,
                None,
            )
            .expect_err("live `.olean` swap during unified replay_and_audit must fail closed");
            assert!(
                err2.to_string().contains("fail-closed"),
                "expected fail-closed live-divergence error, got: {err2:#}"
            );
            let mut lookup_bad =
                crate::module_builder::ReplayLookupBatchCache::new(&store2, &cfg, &lean_path_env);
            assert!(
                !lookup_bad.is_audited_in_store(
                    &store2,
                    &cfg,
                    &lean_path_env,
                    "Sw.Leaf",
                    &leaf_olean
                ),
                "unified replay_and_audit must NOT record authority for post-replay swapped Leaf.olean"
            );
            assert!(
                !lookup_bad.is_replayed_in_store(&store2, &cfg, &lean_path_env, "Sw.Leaf", &leaf_olean),
                "unified replay_and_audit must NOT record replay authority for post-replay swapped Leaf.olean"
            );
        }));
        digest_test_hooks::clear();
        let _ = fs::remove_dir_all(&tmp_dir);
        if let Err(p) = res2 {
            std::panic::resume_unwind(p);
        }
    }

    /// Compiles `proj/<src>` into `out` with the project's own toolchain, the way the closure-swap
    /// test above builds its fixtures. `lean_path` resolves the module's imports.
    #[cfg(unix)]
    pub(super) fn compile_fixture_olean(
        cfg: &crate::module_builder::ProjectConfig,
        proj: &Path,
        src: &str,
        out: &Path,
        lean_path: &str,
    ) {
        let ld = build_auditor_bootstrap_env(cfg)
            .get("LD_LIBRARY_PATH")
            .cloned()
            .unwrap_or_default();
        fs::create_dir_all(out.parent().unwrap()).unwrap();
        let compiled = Command::new(&cfg.lean_bin)
            .current_dir(proj)
            .arg("-Ddebug.skipKernelTC=false")
            .arg("-R")
            .arg(proj)
            .arg("-o")
            .arg(out)
            .arg(proj.join(src))
            .env("LEAN_PATH", lean_path)
            .env("LD_LIBRARY_PATH", ld)
            .output()
            .unwrap();
        assert!(
            compiled.status.success() && out.is_file(),
            "lean compile {src} failed: {compiled:?}"
        );
    }

    /// Puts an argv-recording shim in front of the zygote worker cached under `store_root`: each
    /// invocation appends its argv as one line to `log`, then `exec`s the real worker, which still
    /// parses and runs that argv. While `kill_closure_marker` exists, a `--kernel-replay-closure`
    /// child dies of `SIGKILL` before doing any work instead, like an OOM-killed oversized slice.
    /// While `<marker>.alloc` exists a closure child, while `<marker>.alloc-all` exists any child,
    /// and exactly one child after `<marker>.once` is created, fails an allocation (exit 134).
    #[cfg(unix)]
    fn install_worker_argv_spy(
        store_root: &Path,
        cfg: &crate::module_builder::ProjectConfig,
        log: &Path,
        kill_closure_marker: &Path,
    ) {
        let worker =
            ensure_zygote_binary_at(store_root, &cfg.lean_bin, &build_auditor_bootstrap_env(cfg))
                .expect("prepare zygote worker");
        // Only the store's own link to the worker is moved: a worker served straight from the
        // shared cache directory is never renamed.
        assert_eq!(
            worker.parent(),
            Some(store_root.join("fastcheck_bins").as_path())
        );
        let real = worker.with_extension("real");
        for p in [log, kill_closure_marker, real.as_path()] {
            assert!(!p.to_string_lossy().contains('\''), "{p:?}");
        }
        fs::rename(&worker, &real).unwrap();
        let script = format!(
            "#!/bin/sh\nif [ \"$1\" = --spy-probe ]; then exit 0; fi\nprintf '%s\\n' \"$*\" >> '{log}'\nif mv '{marker}.once' '{marker}.taken' 2>/dev/null || [ -e '{marker}.alloc-all' ]; then echo \"terminate called after throwing an instance of 'std::bad_alloc'\" >&2; exit 134; fi\nif [ \"$1\" = --kernel-replay-closure ] && [ -e '{marker}' ]; then kill -KILL $$; fi\nif [ \"$1\" = --kernel-replay-closure ] && [ -e '{marker}.alloc' ]; then echo \"terminate called after throwing an instance of 'std::bad_alloc'\" >&2; exit 134; fi\nexec '{real}' \"$@\"\n",
            log = log.display(),
            marker = kill_closure_marker.display(),
            real = real.display()
        );
        install_test_worker(&worker, &script);
        // A fork that raced the write can hold the shim open for writing until it execs. Run one
        // unlogged probe until it starts, so the first real invocation cannot fail with ETXTBSY.
        for attempt in 0u32.. {
            match Command::new(&worker).arg("--spy-probe").status() {
                Ok(status) => {
                    assert!(status.success(), "{status:?}");
                    break;
                }
                Err(e) if e.raw_os_error() == Some(libc::ETXTBSY) && attempt < 100 => {
                    std::thread::sleep(std::time::Duration::from_millis(20));
                }
                Err(e) => panic!("the argv shim cannot be started: {e}"),
            }
        }
    }

    /// `--verify-proof-irrelevant-olean-update <module> <old.olean> <new.olean>`: the argv
    /// `verify_proof_irrelevant_olean_update_exec` sends and the worker arm that parses it
    /// (ZygoteWorker.lean). Compiled artifacts go through the real worker twice: argv driven
    /// directly, then through the Rust sender with the argv recorded.
    #[cfg(unix)]
    #[test]
    fn test_verify_proof_irrelevant_olean_update_argv_end_to_end() {
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_proof_irrelevant_argv_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        let proj = tmp_dir.join("proj");
        fs::create_dir_all(proj.join("Pio")).unwrap();
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"pio_pkg\"\ndefaultTargets = [\"Pio\"]\n[[lean_lib]]\nname = \"Pio\"\nroots = [\"Pio.Mod\"]\n",
        )
        .unwrap();
        let Ok(cfg) = crate::module_builder::resolve_project_config(&proj) else {
            eprintln!("skipped: no usable Lean toolchain for the fixture project");
            let _ = fs::remove_dir_all(&tmp_dir);
            return;
        };
        let tc_lp = cfg.toolchain_lib_lean.to_string_lossy().to_string();
        // Three builds of one module: the original, a proof-only rewrite of the same statement,
        // and a rewrite that changes the statement.
        let build = |tag: &str, body: &str| -> PathBuf {
            fs::write(proj.join("Pio/Mod.lean"), body).unwrap();
            let out = tmp_dir.join(tag).join("Pio/Mod.olean");
            compile_fixture_olean(&cfg, &proj, "Pio/Mod.lean", &out, &tc_lp);
            out
        };
        let old_olean = build("old", "theorem pio_t : (1 : Nat) = 1 := rfl\n");
        let proof_olean = build("proof_only", "theorem pio_t : (1 : Nat) = 1 := Eq.refl 1\n");
        let stmt_olean = build("statement", "theorem pio_t : (1 : Nat) + 1 = 2 := rfl\n");
        assert_ne!(
            fs::read(&old_olean).unwrap(),
            fs::read(&proof_olean).unwrap(),
            "the proof-only rewrite must be a different artifact"
        );
        let (lean_path_env, _) = crate::module_builder::build_lean_search_path(&cfg, true);
        let store_root = tmp_dir.join("store");
        fs::create_dir_all(&store_root).unwrap();

        // 1) The worker arm itself, argv by hand.
        let direct = |module: &str, new: &Path| {
            let (mut cmd, _) =
                kernel_reader_command(&store_root, &cfg, &lean_path_env, &[], false).unwrap();
            cmd.arg("--verify-proof-irrelevant-olean-update")
                .arg(module)
                .arg(&old_olean)
                .arg(new)
                .output()
                .unwrap()
        };
        let accepted = direct("Pio.Mod", &proof_olean);
        assert!(
            accepted.status.success(),
            "a proof-only rewrite of the same statement must verify: {accepted:?}"
        );
        let changed = direct("Pio.Mod", &stmt_olean);
        assert!(
            !changed.status.success()
                && String::from_utf8_lossy(&changed.stderr)
                    .contains("changed kernel signature/definition of `pio_t`"),
            "a changed statement must be rejected by name: {changed:?}"
        );
        let anonymous = direct("", &proof_olean);
        assert!(
            !anonymous.status.success()
                && String::from_utf8_lossy(&anonymous.stderr).contains("invalid empty module name"),
            "an empty module name must fail closed in the worker: {anonymous:?}"
        );

        // 2) The Rust sender, with the argv it really sends recorded in front of the same worker.
        let argv_log = tmp_dir.join("worker-argv.log");
        fs::write(&argv_log, "").unwrap();
        install_worker_argv_spy(&store_root, &cfg, &argv_log, &tmp_dir.join("no-kill"));
        let exec = |module: &str, old: &Path, new: &Path| {
            verify_proof_irrelevant_olean_update_exec(
                &store_root,
                &cfg,
                module,
                old,
                new,
                &lean_path_env,
                &[],
            )
        };
        assert!(
            exec("Pio.Mod", &old_olean, &proof_olean).unwrap(),
            "the sender must report a verified proof-only update"
        );
        assert!(
            !exec("Pio.Mod", &old_olean, &stmt_olean).unwrap(),
            "the sender must report a changed statement as not verified"
        );
        // Inputs the sender refuses before spawning anything read as plain `false`, never as an
        // error and never as verified.
        let absent = tmp_dir.join("absent/Pio/Mod.olean");
        for (module, old, new) in [
            ("", &old_olean, &proof_olean),
            ("  ", &old_olean, &proof_olean),
            ("Pio.Mod", &absent, &proof_olean),
            ("Pio.Mod", &old_olean, &absent),
        ] {
            assert!(
                !exec(module, old, new).unwrap(),
                "{module:?} {old:?} {new:?} must read as not verified"
            );
        }
        let argv: Vec<String> = fs::read_to_string(&argv_log)
            .unwrap()
            .lines()
            .map(str::to_string)
            .collect();
        let expected: Vec<String> = [&proof_olean, &stmt_olean]
            .iter()
            .map(|new| {
                format!(
                    "--verify-proof-irrelevant-olean-update Pio.Mod {} {}",
                    old_olean.display(),
                    new.display()
                )
            })
            .collect();
        assert_eq!(
            argv, expected,
            "one worker per accepted request, `<module> <old> <new>` in that order, none for refused inputs"
        );
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    /// #795: slices are capped by summed `.olean` bytes as well as by count, and a module at or
    /// over the byte budget replays alone; small modules still share slices of up to 32.
    #[test]
    fn test_replay_batches_cap_olean_bytes_and_isolate_oversized_modules() {
        const MIB: u64 = 1024 * 1024;
        let partition = |mods: &[(&str, u64)]| {
            let sizes: std::collections::HashMap<String, u64> = mods
                .iter()
                .map(|(m, mb)| (m.to_string(), mb * MIB))
                .collect();
            let topo: Vec<String> = mods.iter().map(|(m, _)| m.to_string()).collect();
            let targets = topo.iter().cloned().collect();
            partition_replay_targets(topo, &targets, 32, 128 * MIB, |m| {
                Ok((Vec::new(), sizes[m]))
            })
            .unwrap()
            .0
        };
        let mods = [
            ("A", 1),
            ("B", 1),
            ("Heavy", 200),
            ("C", 60),
            ("D", 60),
            ("E", 60),
            ("Edge", 128),
        ];
        assert_eq!(
            partition(&mods),
            [
                vec!["A", "B"],
                vec!["Heavy"],
                vec!["C", "D"],
                vec!["E"],
                vec!["Edge"]
            ]
        );
        let small: Vec<(String, u64)> = (0..40).map(|i| (format!("S{i}"), 1)).collect();
        let small: Vec<(&str, u64)> = small.iter().map(|(m, b)| (m.as_str(), *b)).collect();
        let sizes: Vec<usize> = partition(&small).iter().map(Vec::len).collect();
        assert_eq!(sizes, [32, 8]);
    }

    /// #795: replay slices are recorded as they pass, so a run whose audit fails afterwards
    /// keeps the replay authority of the slices that passed (the next run skips them), and the
    /// module that failed its audit gains no audit authority.
    #[cfg(unix)]
    #[test]
    fn test_replay_and_audit_checkpoints_passed_replay_slices_before_a_failed_audit() {
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_replay_checkpoint_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let proj = tmp_dir.join("proj");
        fs::create_dir_all(proj.join("Ck")).unwrap();
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"ck_pkg\"\n[[lean_lib]]\nname = \"Ck\"\nroots = [\"Ck.Base\", \"Ck.Leaf\"]\n",
        )
        .unwrap();
        fs::write(
            proj.join("Ck/Base.lean"),
            "theorem ck_base : True := trivial\n",
        )
        .unwrap();
        // Kernel-sound, so it replays, but its own axiom fails the policy audit.
        fs::write(
            proj.join("Ck/Leaf.lean"),
            "import Ck.Base\naxiom ck_ax : 1 = 2\ntheorem ck_leaf : 1 = 2 := ck_ax\n",
        )
        .unwrap();
        let Ok(cfg) = crate::module_builder::resolve_project_config(&proj) else {
            eprintln!("skipped: no usable Lean toolchain for the fixture project");
            let _ = fs::remove_dir_all(&tmp_dir);
            return;
        };
        let olean_dir = proj.join(".lake/build/lib/lean/Ck");
        let tc_lp = cfg.toolchain_lib_lean.to_string_lossy().to_string();
        compile_fixture_olean(
            &cfg,
            &proj,
            "Ck/Base.lean",
            &olean_dir.join("Base.olean"),
            &tc_lp,
        );
        let (lean_path_env, _) = crate::module_builder::build_lean_search_path(&cfg, true);
        compile_fixture_olean(
            &cfg,
            &proj,
            "Ck/Leaf.lean",
            &olean_dir.join("Leaf.olean"),
            &lean_path_env,
        );
        let store = TurboStore::open(Some(&tmp_dir.join("store"))).unwrap();
        let err = replay_and_audit_modules_with_zygote(
            &store,
            &cfg,
            &["Ck.Leaf".to_string()],
            &["Ck.Base".to_string()],
            &lean_path_env,
            None,
        )
        .expect_err("an unallowlisted axiom must fail the audit");
        let mut lookup =
            crate::module_builder::ReplayLookupBatchCache::new(&store, &cfg, &lean_path_env);
        for m in ["Base", "Leaf"] {
            let olean = olean_dir.join(format!("{m}.olean"));
            assert!(
                lookup.is_replayed_in_store(&store, &cfg, &lean_path_env, &format!("Ck.{m}"), &olean),
                "replayed `Ck.{m}` must be checkpointed despite the later audit failure: {err:#}"
            );
        }
        let leaf = olean_dir.join("Leaf.olean");
        assert!(!lookup.is_audited_in_store(&store, &cfg, &lean_path_env, "Ck.Leaf", &leaf));
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    /// `--kernel-replay-closure <module>...` and the per-module retry ladder of
    /// `kernel_replay_modules_exec_pinned`, end to end against compiled artifacts: the argv the
    /// Rust side sends for a multi-module slice (recorded in front of the real worker), the
    /// worker's verdict on it, the fallback to one `--kernel-replay-module` child per member when
    /// the slice fails, and the recovery of a slice child that was killed.
    #[cfg(unix)]
    #[test]
    fn test_kernel_replay_closure_argv_and_per_module_retry_ladder_end_to_end() {
        use std::os::unix::process::ExitStatusExt;
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_replay_closure_argv_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        let proj = tmp_dir.join("proj");
        fs::create_dir_all(proj.join("Rc")).unwrap();
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"rc_pkg\"\ndefaultTargets = [\"Rc\"]\n[[lean_lib]]\nname = \"Rc\"\nroots = [\"Rc.Base\", \"Rc.Good\", \"Rc.Bad\"]\n",
        )
        .unwrap();
        fs::write(
            proj.join("Rc/Base.lean"),
            "theorem rc_base : True := trivial\n",
        )
        .unwrap();
        fs::write(
            proj.join("Rc/Good.lean"),
            "import Rc.Base\ntheorem rc_good : True := rc_base\n",
        )
        .unwrap();
        // `Rc.Bad` declares `False` by a proof of `True`: the elaborator accepts it because kernel
        // checking is skipped at compile time, so only an independent kernel replay rejects it.
        let bad = include_str!("../../tests/fixtures/weakening-options/Bad.lean").replace(
            "import Lean\n",
            "import Lean\nimport Rc.Base\nset_option debug.skipKernelTC true\n",
        );
        fs::write(proj.join("Rc/Bad.lean"), bad).unwrap();
        let Ok(cfg) = crate::module_builder::resolve_project_config(&proj) else {
            eprintln!("skipped: no usable Lean toolchain for the fixture project");
            let _ = fs::remove_dir_all(&tmp_dir);
            return;
        };
        let olean_dir = proj.join(".lake/build/lib/lean/Rc");
        fs::create_dir_all(&olean_dir).unwrap();
        compile_fixture_olean(
            &cfg,
            &proj,
            "Rc/Base.lean",
            &olean_dir.join("Base.olean"),
            &cfg.toolchain_lib_lean.to_string_lossy(),
        );
        let (lean_path_env, _) = crate::module_builder::build_lean_search_path(&cfg, true);
        for module in ["Good", "Bad"] {
            compile_fixture_olean(
                &cfg,
                &proj,
                &format!("Rc/{module}.lean"),
                &olean_dir.join(format!("{module}.olean")),
                &lean_path_env,
            );
        }
        let store_root = tmp_dir.join("store");
        fs::create_dir_all(&store_root).unwrap();

        // 1) The worker arm itself: a slice must name at least one module. The Rust sender never
        //    sends an empty one, so only a hand-made argv reaches this branch.
        let (mut cmd, _) =
            kernel_reader_command(&store_root, &cfg, &lean_path_env, &[], false).unwrap();
        let empty = cmd.arg("--kernel-replay-closure").output().unwrap();
        assert!(
            !empty.status.success()
                && String::from_utf8_lossy(&empty.stderr).contains("requires at least one module"),
            "an empty replay closure must fail closed in the worker: {empty:?}"
        );

        // 2) The Rust sender, with the argv it really sends recorded in front of the same worker.
        let argv_log = tmp_dir.join("worker-argv.log");
        let kill_marker = tmp_dir.join("kill-closure-child");
        fs::write(&argv_log, "").unwrap();
        install_worker_argv_spy(&store_root, &cfg, &argv_log, &kill_marker);
        let replay = |modules: &[&str]| {
            let modules: Vec<String> = modules.iter().map(|m| m.to_string()).collect();
            kernel_replay_modules_exec_pinned(
                &store_root,
                &cfg,
                &modules,
                &lean_path_env,
                &[],
                false,
                None,
                None,
            )
        };
        let take_argv = || -> Vec<String> {
            let lines = fs::read_to_string(&argv_log)
                .unwrap()
                .lines()
                .map(str::to_string)
                .collect();
            fs::write(&argv_log, "").unwrap();
            lines
        };
        crate::shm_cache::reset_recorded_child_exit_status();

        // 2a) A sound slice replays in one `--kernel-replay-closure` child, dependencies first.
        replay(&["Rc.Base", "Rc.Good"]).expect("a sound slice must replay");
        assert_eq!(
            take_argv(),
            ["--kernel-replay-closure Rc.Base Rc.Good"],
            "a two-module slice is one closure child"
        );

        // 2b) An unsound member fails the slice child with the kernel's own reason. A rejection
        //     is never retried (`recovery::classify`): no member is replayed alone, since a
        //     closure-level rejection must not be bypassed by replaying members apart. The error
        //     lists the slice's modules.
        let err = replay(&["Rc.Base", "Rc.Bad"])
            .expect_err("an ill-typed member must fail the replay closed");
        let err = format!("{err:#}");
        for needle in [
            "[`Rc.Base`, `Rc.Bad`]",
            "Correctness",
            "not retried",
            "while replaying declaration 'bad'",
            "(kernel) declaration type mismatch",
        ] {
            assert!(err.contains(needle), "missing {needle:?} in: {err}");
        }
        assert_eq!(
            take_argv(),
            ["--kernel-replay-closure Rc.Base Rc.Bad"],
            "a rejected slice is not retried member by member"
        );

        // 2c-i) A slice child killed by SIGKILL with no attributable OOM evidence (no
        //       `oom_kill` rise; no owned cancellation) is unexplained: the replay fails, not
        //       retried, and the kill stays in the failed-child ledger.
        crate::shm_cache::reset_recorded_child_exit_status();
        fs::write(&kill_marker, "").unwrap();
        let err = format!("{:#}", replay(&["Rc.Base", "Rc.Good"]).expect_err("an unexplained kill is not recovered"));
        assert!(err.contains("Unexplained") && err.contains("not retried"), "{err}");
        assert_eq!(take_argv(), ["--kernel-replay-closure Rc.Base Rc.Good"], "no retry");
        assert_eq!(
            crate::shm_cache::take_recorded_child_exit_status().and_then(|s| s.signal()),
            Some(libc::SIGKILL),
            "the unexplained SIGKILL stays in the failed-child ledger"
        );
        fs::remove_file(&kill_marker).unwrap();

        // 2c-ii) A slice child failing an allocation (its own evidence, no rejection marker) while
        //        every member replays soundly alone is a recovered resource failure: the replay
        //        passes and the failed status is withdrawn from the ledger.
        crate::shm_cache::reset_recorded_child_exit_status();
        let alloc_marker = kill_marker.with_extension("alloc");
        fs::write(&alloc_marker, "").unwrap();
        replay(&["Rc.Base", "Rc.Good"]).expect("halves that replay alone recover an allocation failure");
        assert_eq!(
            take_argv(),
            [
                "--kernel-replay-closure Rc.Base Rc.Good",
                "--kernel-replay-closure Rc.Base Rc.Good",
                "--kernel-replay-module Rc.Base",
                "--kernel-replay-module Rc.Good",
            ],
            "the §7.6 ladder: the parallel attempt (one worker, so already alone), the whole slice \
             alone, then its halves alone"
        );
        assert_ne!(
            crate::shm_cache::take_recorded_child_exit_status().and_then(|s| s.code()),
            Some(134),
            "the recovered allocation failures must not stay in the failed-child ledger"
        );
        fs::remove_file(&alloc_marker).unwrap();

        // 2c-iii) Every child fails an allocation: the ladder climbs to the first singleton,
        //         which failing alone is infeasible at this capacity. The run stops naming it,
        //         nothing else starts, and the failure stays in the ledger.
        crate::shm_cache::reset_recorded_child_exit_status();
        let alloc_all = kill_marker.with_extension("alloc-all");
        fs::write(&alloc_all, "").unwrap();
        let err = format!("{:#}", replay(&["Rc.Base", "Rc.Good"]).expect_err("a singleton failing alone is infeasible"));
        assert!(err.contains("infeasible at this capacity") && err.contains("`Rc.Base`") && err.contains("Resource"), "{err}");
        assert_eq!(
            take_argv(),
            [
                "--kernel-replay-closure Rc.Base Rc.Good",
                "--kernel-replay-closure Rc.Base Rc.Good",
                "--kernel-replay-module Rc.Base",
            ],
            "bounded: whole, whole alone, first half; no child after the infeasible stop"
        );
        assert_eq!(
            crate::shm_cache::take_recorded_child_exit_status().and_then(|s| s.code()),
            Some(134),
            "an infeasible stop keeps the failure in the ledger"
        );
        fs::remove_file(&alloc_all).unwrap();

        // 2c-iv) Two workers, one slice per module: the first child fails an allocation once. Its
        //        slice is deferred and replayed alone after the parallel pass (not beside the
        //        other slice), and the recovered failure leaves the ledger.
        {
            let keys = ["TURBO_LEAN_REPLAY_CLOSURE_BATCH_SIZE", "TURBO_LEAN_REPLAY_JOBS"];
            let _restore_env: Vec<_> = keys.iter().map(|k| EnvVarGuard::capture(k)).collect();
            std::env::set_var(keys[0], "1");
            std::env::set_var(keys[1], "2");
            crate::shm_cache::reset_recorded_child_exit_status();
            fs::write(kill_marker.with_extension("once"), "").unwrap();
            replay(&["Rc.Base", "Rc.Good"]).expect("a slice deferred to the solo pass recovers");
            let argv = take_argv();
            assert_eq!(argv.len(), 3, "{argv:?}");
            assert_ne!(argv[0], argv[1], "both slices start in the parallel pass: {argv:?}");
            assert!(argv[..2].contains(&argv[2]), "the failed slice runs again, last and alone: {argv:?}");
            assert_ne!(
                crate::shm_cache::take_recorded_child_exit_status().and_then(|s| s.code()),
                Some(134),
                "the recovered failure must not stay in the failed-child ledger"
            );
            assert!(kill_marker.with_extension("taken").exists() && !kill_marker.with_extension("once").exists());
            fs::remove_file(kill_marker.with_extension("taken")).unwrap();
        }

        // 3) `kernel_replay_modules_with_zygote` records authority per replayed slice, sequential
        //    or parallel: when one slice fails, the slices that replayed keep their rows (so an
        //    interrupted first replay resumes from them) and the failed module gets none.
        let keys = ["TURBO_LEAN_REPLAY_CLOSURE_BATCH_SIZE", "TURBO_LEAN_REPLAY_JOBS"];
        let _restore_env: Vec<_> = keys.iter().map(|k| EnvVarGuard::capture(k)).collect();
        std::env::set_var(keys[0], "1");
        let store = TurboStore::open(Some(&store_root)).unwrap();
        let replayed = |m: &str| {
            crate::module_builder::ReplayLookupBatchCache::new(&store, &cfg, &lean_path_env)
                .is_replayed_in_store(
                    &store,
                    &cfg,
                    &lean_path_env,
                    &format!("Rc.{}", m.trim_end_matches(".olean")),
                    &olean_dir.join(m),
                )
        };
        for (jobs, modules, kept) in [
            ("1", &["Rc.Base", "Rc.Bad"][..], &["Base.olean"][..]),
            ("3", &["Rc.Base", "Rc.Good", "Rc.Bad"], &["Base.olean", "Good.olean"]),
        ] {
            std::env::set_var(keys[1], jobs);
            store.conn.execute("DELETE FROM kernel_replayed_oleans_auth", []).unwrap();
            let modules: Vec<String> = modules.iter().map(|m| m.to_string()).collect();
            let err = kernel_replay_modules_with_zygote(&store, &cfg, &modules, &lean_path_env)
                .expect_err("an ill-typed member must fail the replay closed");
            assert!(format!("{err:#}").contains("`Rc.Bad`"), "{err:#}");
            for olean in kept {
                assert!(replayed(olean), "jobs={jobs}: replayed slice {olean} lost its row");
            }
            assert!(!replayed("Bad.olean"), "jobs={jobs}: a failed replay was recorded");
        }
        crate::shm_cache::reset_recorded_child_exit_status();
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    /// Compiled fixture `Cv` (lean v4.36.0) for the per-module replay validator
    /// (`replayValidatedModules` in `ZygoteWorker.lean`): a diamond `Base <- Mid, Side <- Top`,
    /// `Extra` (imports `Base`, declares `Cv.secret` and `Cv.pt : Cv.Pt`), `UsesExtra` (imports
    /// `Extra`), `Leak` and `ProjLeak` (compiled against a `Base` that also declared `Cv.secret` and
    /// `Cv.pt`, so their `.olean`s import only `Base` but refer to `Cv.secret`, resp. to `Cv.pt` only
    /// as the operand of a raw `Expr.proj Cv.Pt 0`), and `Short` / `Renamed`: `Mid`'s module data
    /// re-saved with `constNames` one name short, resp. with `constNames[0]` renamed.
    #[cfg(unix)]
    struct CvFixture {
        tmp: PathBuf,
        cfg: crate::module_builder::ProjectConfig,
        lean_path_env: String,
        store_root: PathBuf,
        olean_dir: PathBuf,
    }

    #[cfg(unix)]
    impl Drop for CvFixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.tmp);
        }
    }

    #[cfg(unix)]
    fn cv_fixture() -> Option<CvFixture> {
        let tmp = std::env::temp_dir().join(format!(
            "turbo_lean_replay_validator_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp);
        let proj = tmp.join("proj");
        fs::create_dir_all(proj.join("Cv")).unwrap();
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"cv_pkg\"\ndefaultTargets = [\"Cv\"]\n[[lean_lib]]\nname = \"Cv\"\nroots = [\"Cv.Base\"]\n",
        )
        .unwrap();
        let base = "structure Cv.Pt where\n  x : Nat\ndef baseVal : Nat := 1\ntheorem cv_base : baseVal = 1 := rfl\n";
        let secret = "def Cv.secret : Nat := 5\ndef Cv.pt : Cv.Pt := ⟨5⟩\n";
        let sources = [
            ("Base", base.to_string()),
            ("Mid", "import Cv.Base\ntheorem cv_mid : baseVal + 1 = 2 := rfl\n".into()),
            ("Side", "import Cv.Base\ntheorem cv_side : baseVal = 1 := cv_base\n".into()),
            ("Top", "import Cv.Mid\nimport Cv.Side\ntheorem cv_top : baseVal = 1 := cv_side\n".into()),
            ("Extra", format!("import Cv.Base\n{secret}")),
            ("UsesExtra", "import Cv.Extra\ntheorem cv_uses : Cv.secret = 5 := rfl\n".into()),
            ("Leak", "import Cv.Base\ntheorem cv_leak : Cv.secret = 5 := rfl\n".into()),
            (
                "ProjLeak",
                "import Lean\nimport Cv.Base\nopen Lean in\nrun_cmd Elab.Command.liftCoreM do\n  \
                 let value := Expr.proj `Cv.Pt 0 (mkConst `Cv.pt)\n  \
                 addDecl (Declaration.defnDecl\n    \
                 { name := `cv_proj, levelParams := [], type := mkConst `Nat, value := value,\n      \
                 hints := ReducibilityHints.opaque, safety := DefinitionSafety.safe })\n"
                    .into(),
            ),
        ];
        for (m, src) in &sources {
            fs::write(proj.join(format!("Cv/{m}.lean")), src).unwrap();
        }
        let Ok(cfg) = crate::module_builder::resolve_project_config(&proj) else {
            eprintln!("skipped: no usable Lean toolchain for the fixture project");
            let _ = fs::remove_dir_all(&tmp);
            return None;
        };
        let tc = cfg.toolchain_lib_lean.to_string_lossy().to_string();
        let olean_dir = proj.join(".lake/build/lib/lean/Cv");
        let fat = tmp.join("fat");
        fs::create_dir_all(fat.join("Cv")).unwrap();
        fs::write(fat.join("Cv/Base.lean"), format!("{base}{secret}")).unwrap();
        let fat_out = tmp.join("fat_out");
        compile_fixture_olean(&cfg, &fat, "Cv/Base.lean", &fat_out.join("Cv/Base.olean"), &tc);
        for m in ["Leak", "ProjLeak"] {
            compile_fixture_olean(
                &cfg,
                &proj,
                &format!("Cv/{m}.lean"),
                &olean_dir.join(format!("{m}.olean")),
                &format!("{}:{tc}", fat_out.display()),
            );
        }
        compile_fixture_olean(&cfg, &proj, "Cv/Base.lean", &olean_dir.join("Base.olean"), &tc);
        let (lean_path_env, _) = crate::module_builder::build_lean_search_path(&cfg, true);
        for m in ["Mid", "Side", "Top", "Extra", "UsesExtra"] {
            compile_fixture_olean(
                &cfg,
                &proj,
                &format!("Cv/{m}.lean"),
                &olean_dir.join(format!("{m}.olean")),
                &lean_path_env,
            );
        }
        // Forge `Short` and `Renamed` from `Mid`'s module data with the toolchain's own writer.
        let craft = tmp.join("craft/Craft.lean");
        fs::create_dir_all(craft.parent().unwrap()).unwrap();
        fs::write(
            &craft,
            "import Lean\nopen Lean\ndef main (args : List String) : IO Unit := do\n  \
             let [inp, out, mode] := args | throw <| IO.userError \"usage\"\n  \
             let (d, _) ← readModuleData inp\n  \
             let d := if mode == \"size\" then { d with constNames := d.constNames.pop }\n    \
             else { d with constNames := d.constNames.set! 0 `cv_forged }\n  \
             saveModuleData out `Cv.Forged d\n",
        )
        .unwrap();
        let ld = build_auditor_bootstrap_env(&cfg).get("LD_LIBRARY_PATH").cloned().unwrap_or_default();
        for (m, mode) in [("Short", "size"), ("Renamed", "rename")] {
            let out = Command::new(&cfg.lean_bin)
                .current_dir(craft.parent().unwrap())
                .arg("--run")
                .arg(&craft)
                .arg(olean_dir.join("Mid.olean"))
                .arg(olean_dir.join(format!("{m}.olean")))
                .arg(mode)
                .env("LEAN_PATH", &tc)
                .env("LD_LIBRARY_PATH", &ld)
                .output()
                .unwrap();
            assert!(out.status.success(), "forging {m} failed: {out:?}");
        }
        let store_root = tmp.join("store");
        fs::create_dir_all(&store_root).unwrap();
        Some(CvFixture { tmp, cfg, lean_path_env, store_root, olean_dir })
    }

    const CV_LEAK: &str =
        "`cv_leak` in `Cv.Leak` refers to `Cv.secret`, which is outside the import closure of `Cv.Leak`";
    const CV_PROJ_LEAK: &str =
        "`cv_proj` in `Cv.ProjLeak` refers to `Cv.pt`, which is outside the import closure of `Cv.ProjLeak`";
    const CV_SHORT: &str = "`Cv.Short` has malformed module data: 0 constNames but 1 constants";
    const CV_RENAMED: &str =
        "`Cv.Renamed` has malformed module data: constNames[0] is `cv_forged` but constants[0] is `cv_mid`";

    /// C04-02/03/08: the classic `--kernel-replay-closure` / `--kernel-replay-module` children,
    /// the spine children and the orchestrator all run the same per-module validator. A module
    /// referring to a constant that only another slice member declares (`Leak` batched with
    /// `Extra`, or with `Extra` and a module importing it, in either order), a reference reachable
    /// only through a projection operand (`ProjLeak`), and inconsistent `constNames` / `constants`
    /// arrays (`Short`, `Renamed`) are rejected on every path; the diamond and a sound chain over
    /// `Extra` still pass; no authority is recorded for a rejected module.
    #[cfg(target_os = "linux")]
    #[test]
    fn replay_validator_rejects_cross_module_leaks_and_malformed_module_data_on_every_path() {
        let _env_guard = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let _bwrap_guard =
            crate::module_builder::BWRAP_TEST_ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let Some(fx) = cv_fixture() else { return };
        let keys = [
            "TURBO_LEAN_REPLAY_SPINE",
            "TURBO_LEAN_MAX_MEMORY_MB",
            "TURBO_LEAN_REPLAY_CLOSURE_BATCH_SIZE",
            "TURBO_LEAN_REPLAY_JOBS",
        ];
        let _restore_env: Vec<_> = keys.iter().map(|k| EnvVarGuard::capture(k)).collect();
        for k in keys {
            std::env::remove_var(k);
        }
        let names = |ms: &[&str]| -> Vec<String> { ms.iter().map(|m| m.to_string()).collect() };

        // 1) The worker's classic arms, argv as the orchestrator sends it.
        let worker = |arm: &str, mods: &[&str]| {
            let (mut cmd, _) =
                kernel_reader_command(&fx.store_root, &fx.cfg, &fx.lean_path_env, &[], false).unwrap();
            let out = cmd.arg(arm).args(mods).output().unwrap();
            (out.status.success(), String::from_utf8_lossy(&out.stderr).into_owned())
        };
        for (mods, needle) in [
            (&["Cv.Leak"][..], CV_LEAK),
            (&["Cv.Leak", "Cv.Extra"], CV_LEAK),
            (&["Cv.Extra", "Cv.Leak"], CV_LEAK),
            (&["Cv.Extra", "Cv.UsesExtra", "Cv.Leak"], CV_LEAK),
            (&["Cv.Leak", "Cv.UsesExtra", "Cv.Extra"], CV_LEAK),
            (&["Cv.Base", "Cv.Extra", "Cv.Leak"], CV_LEAK),
            (&["Cv.ProjLeak"], CV_PROJ_LEAK),
            (&["Cv.Extra", "Cv.ProjLeak"], CV_PROJ_LEAK),
            (&["Cv.ProjLeak", "Cv.Extra"], CV_PROJ_LEAK),
            (&["Cv.Short"], CV_SHORT),
            (&["Cv.Base", "Cv.Short"], CV_SHORT),
            (&["Cv.Renamed"], CV_RENAMED),
            (&["Cv.Base", "Cv.Renamed"], CV_RENAMED),
        ] {
            let (ok, err) = worker("--kernel-replay-closure", mods);
            assert!(!ok && err.contains(needle), "closure {mods:?} must fail with {needle:?}: {err}");
            if let [m] = mods {
                let (ok, err) = worker("--kernel-replay-module", &[m]);
                assert!(!ok && err.contains(needle), "module {m} must fail with {needle:?}: {err}");
            }
        }
        for mods in [
            &["Cv.Base", "Cv.Mid", "Cv.Side", "Cv.Top"][..],
            &["Cv.Top", "Cv.Side", "Cv.Mid", "Cv.Base"],
            &["Cv.Mid", "Cv.Side", "Cv.Top"],
            &["Cv.Extra", "Cv.UsesExtra"],
            &["Cv.Base", "Cv.Extra", "Cv.UsesExtra"],
        ] {
            let (ok, err) = worker("--kernel-replay-closure", mods);
            assert!(ok, "closure {mods:?} must replay: {err}");
        }
        for m in ["Cv.Top", "Cv.Mid", "Cv.UsesExtra"] {
            let (ok, err) = worker("--kernel-replay-module", &[m]);
            assert!(ok, "module {m} must replay: {err}");
        }

        // 2) Spine children: the same verdicts with the slice replayed in a fork of the spine.
        let lookup = |m: &str| match m {
            "Cv.Base" => super::audit::ModuleCost::Known(vec!["Init".into()], 1),
            "Cv.Mid" | "Cv.Side" | "Cv.Extra" | "Cv.Leak" | "Cv.Short" | "Cv.Renamed" => {
                super::audit::ModuleCost::Known(vec!["Cv.Base".into()], 1)
            }
            "Cv.Top" => super::audit::ModuleCost::Known(vec!["Cv.Mid".into(), "Cv.Side".into()], 1),
            "Cv.UsesExtra" => super::audit::ModuleCost::Known(vec!["Cv.Extra".into()], 1),
            "Cv.ProjLeak" => super::audit::ModuleCost::Known(vec!["Lean".into(), "Cv.Base".into()], 1),
            _ => super::audit::ModuleCost::Toolchain,
        };
        let spine_verdicts = |batches: &[&[&str]]| -> Vec<super::spine::SpineOutcome> {
            let batches: Vec<Vec<String>> = batches.iter().map(|b| names(b)).collect();
            let routing = super::spine::SpineRouting::start(
                &fx.store_root,
                &fx.cfg,
                &fx.lean_path_env,
                &batches,
                8192,
                Some(8192),
                None,
                std::time::Duration::from_secs(300),
                lookup,
            )
            .expect("the spine starts");
            let mut roots = names(&["Cv.Base"]);
            if batches.iter().flatten().any(|m| m == "Cv.ProjLeak") {
                roots.push("Lean".into());
            }
            assert_eq!(routing.plan.roots, roots, "the spine is the slices' own frontier");
            (0..batches.len())
                .map(|i| {
                    assert!(routing.routes(i), "slice {:?} is routed", batches[i]);
                    routing.replay(&batches[i], std::time::Duration::from_secs(300))
                })
                .collect()
        };
        let failed_with = |o: &super::spine::SpineOutcome, needle: &str| {
            assert!(
                matches!(o, super::spine::SpineOutcome::Failed(e) if e.contains(needle)),
                "expected a spine failure containing {needle:?}, got {o:?}"
            );
        };
        let v = spine_verdicts(&[
            &["Cv.Extra", "Cv.Leak"],
            &["Cv.Short"],
            &["Cv.Renamed"],
            &["Cv.Mid", "Cv.Side", "Cv.Top"],
        ]);
        failed_with(&v[0], CV_LEAK);
        failed_with(&v[1], CV_SHORT);
        failed_with(&v[2], CV_RENAMED);
        assert!(matches!(v[3], super::spine::SpineOutcome::Passed), "{:?}", v[3]);
        let v = spine_verdicts(&[&["Cv.Leak", "Cv.UsesExtra", "Cv.Extra"]]);
        failed_with(&v[0], CV_LEAK);
        let v = spine_verdicts(&[&["Cv.Extra", "Cv.UsesExtra"]]);
        assert!(matches!(v[0], super::spine::SpineOutcome::Passed), "{:?}", v[0]);
        let v = spine_verdicts(&[&["Cv.ProjLeak", "Cv.Extra"]]);
        failed_with(&v[0], CV_PROJ_LEAK);

        // 3) The orchestrator, spine disabled and enabled: the batched slice holding `Leak` and
        //    `Extra` (a classic closure child, resp. a spine fork and then that child) fails, and no
        //    replay authority row is recorded for `Leak`.
        let argv_log = fx.tmp.join("worker-argv.log");
        let kill_marker = fx.tmp.join("never-kill");
        fs::write(&argv_log, "").unwrap();
        install_worker_argv_spy(&fx.store_root, &fx.cfg, &argv_log, &kill_marker);
        let store = TurboStore::open(Some(&fx.store_root)).unwrap();
        let replayed = |m: &str| {
            crate::module_builder::ReplayLookupBatchCache::new(&store, &fx.cfg, &fx.lean_path_env)
                .is_replayed_in_store(
                    &store,
                    &fx.cfg,
                    &fx.lean_path_env,
                    &format!("Cv.{m}"),
                    &fx.olean_dir.join(format!("{m}.olean")),
                )
        };
        std::env::set_var("TURBO_LEAN_MAX_MEMORY_MB", "8192");
        std::env::set_var("TURBO_LEAN_REPLAY_CLOSURE_BATCH_SIZE", "8");
        std::env::set_var("TURBO_LEAN_REPLAY_JOBS", "1");
        for spine in ["0", "1"] {
            std::env::set_var("TURBO_LEAN_REPLAY_SPINE", spine);
            store.conn.execute("DELETE FROM kernel_replayed_oleans_auth", []).unwrap();
            fs::write(&argv_log, "").unwrap();
            let err = kernel_replay_modules_with_zygote(
                &store,
                &fx.cfg,
                &names(&["Cv.Base", "Cv.Extra", "Cv.Leak"]),
                &fx.lean_path_env,
            )
            .expect_err("a module leaking a slice member's constant fails the replay");
            assert!(format!("{err:#}").contains(CV_LEAK), "spine={spine}: {err:#}");
            let argv = fs::read_to_string(&argv_log).unwrap();
            assert!(
                argv.lines().any(|l| l.starts_with("--kernel-replay-closure ") && l.contains("Cv.Leak") && l.contains("Cv.Extra")),
                "spine={spine}: Leak and Extra must share a closure child: {argv}"
            );
            assert_eq!(
                argv.lines().any(|l| l.starts_with("--kernel-replay-spine-server ")),
                spine == "1",
                "spine={spine}: {argv}"
            );
            assert!(!replayed("Leak"), "spine={spine}: a rejected module was recorded");
        }
        drop(store);
    }

    /// D04-03: Lean realizes auxiliary theorems (`X.congr_simp`) in every module that needs them,
    /// so modules not importing each other declare identical copies. Compiled fixture `Rd`
    /// (lean v4.36.0, checked with `readModuleData`): `Base` declares `Rd.foo`, `Rd.bar`; the
    /// sibling `S` realizes `Rd.foo.congr_simp` and `Rd.bar.congr_simp` and declares `Rd.k := 1`
    /// and `Rd.t : 2 + 2 = 4 := rfl`; `UsesS` imports `S`; `M` (imports `Base` only) realizes the
    /// identical `Rd.foo.congr_simp` and declares the identical `Rd.k` and the duplicate theorem
    /// `Rd.t := by decide`; `A` (imports `Base`) realizes `Rd.bar.congr_simp`, which `M2` (imports
    /// `A`) refers to; `Diff` declares `Rd.k := 2`; `Leak` imports only `Base` but was compiled
    /// against a `Base` that realized `Rd.bar.congr_simp`, and refers to it.
    #[cfg(target_os = "linux")]
    #[test]
    fn replay_validator_accepts_realized_duplicates_outside_the_closure_on_every_path() {
        let _env_guard = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let _bwrap_guard =
            crate::module_builder::BWRAP_TEST_ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let tmp = std::env::temp_dir().join(format!(
            "turbo_lean_replay_realized_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        struct Cleanup(PathBuf);
        impl Drop for Cleanup {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        let _cleanup = Cleanup(tmp.clone());
        let proj = tmp.join("proj");
        fs::create_dir_all(proj.join("Rd")).unwrap();
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"rd_pkg\"\ndefaultTargets = [\"Rd\"]\n[[lean_lib]]\nname = \"Rd\"\nroots = [\"Rd.Base\"]\n",
        )
        .unwrap();
        let base = "def Rd.foo (n : Nat) [Decidable (n = 0)] : Nat := if n = 0 then 1 else n\n\
                    def Rd.bar (n : Nat) [Decidable (n = 0)] : Nat := if n = 0 then 2 else n\n";
        let congr = |thm: &str, f: &str| {
            format!("theorem Rd.{thm} (a b : Nat) (h : a = b) : Rd.{f} a = Rd.{f} b := by simp [h]\n")
        };
        let sources = [
            ("Base", base.to_string()),
            (
                "S",
                format!(
                    "import Rd.Base\n{}{}def Rd.k : Nat := 1\ntheorem Rd.t : 2 + 2 = 4 := rfl\n",
                    congr("s_foo", "foo"),
                    congr("s_bar", "bar")
                ),
            ),
            ("UsesS", "import Rd.S\ntheorem Rd.u : Rd.k = 1 := rfl\n".into()),
            (
                "M",
                format!(
                    "import Rd.Base\n{}def Rd.k : Nat := 1\ntheorem Rd.t : 2 + 2 = 4 := by decide\n",
                    congr("m_foo", "foo")
                ),
            ),
            ("A", format!("import Rd.Base\n{}", congr("a_bar", "bar"))),
            ("M2", format!("import Rd.A\n{}", congr("m2_bar", "bar"))),
            ("Diff", "import Rd.Base\ndef Rd.k : Nat := 2\n".into()),
            ("Leak", format!("import Rd.Base\n{}", congr("leak", "bar"))),
        ];
        for (m, src) in &sources {
            fs::write(proj.join(format!("Rd/{m}.lean")), src).unwrap();
        }
        let Ok(cfg) = crate::module_builder::resolve_project_config(&proj) else {
            eprintln!("skipped: no usable Lean toolchain for the fixture project");
            return;
        };
        let tc = cfg.toolchain_lib_lean.to_string_lossy().to_string();
        let olean_dir = proj.join(".lake/build/lib/lean/Rd");
        let fat = tmp.join("fat");
        fs::create_dir_all(fat.join("Rd")).unwrap();
        fs::write(fat.join("Rd/Base.lean"), format!("{base}{}", congr("fat_bar", "bar"))).unwrap();
        let fat_out = tmp.join("fat_out");
        compile_fixture_olean(&cfg, &fat, "Rd/Base.lean", &fat_out.join("Rd/Base.olean"), &tc);
        compile_fixture_olean(
            &cfg,
            &proj,
            "Rd/Leak.lean",
            &olean_dir.join("Leak.olean"),
            &format!("{}:{tc}", fat_out.display()),
        );
        compile_fixture_olean(&cfg, &proj, "Rd/Base.lean", &olean_dir.join("Base.olean"), &tc);
        let (lean_path_env, _) = crate::module_builder::build_lean_search_path(&cfg, true);
        for m in ["S", "UsesS", "M", "A", "M2", "Diff"] {
            compile_fixture_olean(
                &cfg,
                &proj,
                &format!("Rd/{m}.lean"),
                &olean_dir.join(format!("{m}.olean")),
                &lean_path_env,
            );
        }
        let store_root = tmp.join("store");
        fs::create_dir_all(&store_root).unwrap();
        let names = |ms: &[&str]| -> Vec<String> { ms.iter().map(|m| m.to_string()).collect() };
        const LEAK: &str = "`Rd.leak` in `Rd.Leak` refers to `Rd.bar.congr_simp`, which is outside the import closure of `Rd.Leak`";
        const DIFF: &str = "`Rd.Diff` declares `Rd.k`, which a frontier module outside the import closure of `Rd.Diff` also declares differently";

        // 1) Classic children. `UsesS` puts `S` into the frontier but not into the closure of the
        //    other member; with `UsesS` first, `S` precedes `A`, so `finalizeImport` records `S`
        //    as the owner of `Rd.bar.congr_simp`.
        let worker = |arm: &str, mods: &[&str]| {
            let (mut cmd, _) = kernel_reader_command(&store_root, &cfg, &lean_path_env, &[], false).unwrap();
            let out = cmd.arg(arm).args(mods).output().unwrap();
            (out.status.success(), String::from_utf8_lossy(&out.stderr).into_owned())
        };
        for mods in [
            &["Rd.UsesS", "Rd.M"][..],
            &["Rd.M", "Rd.UsesS"],
            &["Rd.UsesS", "Rd.M2"],
            &["Rd.M2", "Rd.UsesS"],
            &["Rd.UsesS", "Rd.M", "Rd.M2"],
        ] {
            let (ok, err) = worker("--kernel-replay-closure", mods);
            assert!(ok, "closure {mods:?} must replay: {err}");
        }
        for m in ["Rd.S", "Rd.M", "Rd.M2", "Rd.Diff"] {
            let (ok, err) = worker("--kernel-replay-module", &[m]);
            assert!(ok, "module {m} must replay: {err}");
        }
        for (mods, needle) in [
            (&["Rd.UsesS", "Rd.Diff"][..], DIFF),
            (&["Rd.Diff", "Rd.UsesS"], DIFF),
            (&["Rd.UsesS", "Rd.Leak"], LEAK),
            (&["Rd.UsesS", "Rd.M2", "Rd.Leak"], LEAK),
            (&["Rd.Leak"], LEAK),
        ] {
            let (ok, err) = worker("--kernel-replay-closure", mods);
            assert!(!ok && err.contains(needle), "closure {mods:?} must fail with {needle:?}: {err}");
        }
        let (ok, err) = worker("--kernel-replay-module", &["Rd.Leak"]);
        assert!(!ok && err.contains(LEAK), "module Rd.Leak must fail: {err}");

        // 2) Spine children, the spine importing `S` (and `A` after it) but the slice not.
        let spine = |roots: &[&str]| {
            let server = super::spine::SpineServer::start(
                &store_root,
                &cfg,
                &lean_path_env,
                &names(roots),
                None,
                None,
                std::time::Duration::from_secs(300),
            )
            .expect("the spine starts");
            super::spine::SpineForks::new(server, 2)
        };
        let ask = |s: &super::spine::SpineForks, slice: &[&str]| {
            s.replay(&names(slice), std::time::Duration::from_secs(300))
        };
        let passed = |o: super::spine::SpineOutcome, what: &str| {
            assert!(matches!(o, super::spine::SpineOutcome::Passed), "{what}: {o:?}");
        };
        let server = spine(&["Rd.S", "Rd.A"]);
        passed(ask(&server, &["Rd.M"]), "identical copies and a duplicate theorem of `S`");
        passed(ask(&server, &["Rd.M2"]), "a reference to `A`'s copy of `S`'s constant");
        passed(ask(&server, &["Rd.M", "Rd.M2"]), "both in one slice");
        match ask(&server, &["Rd.Diff"]) {
            super::spine::SpineOutcome::Refused(r) => assert!(
                r.contains("`Rd.Diff` declares `Rd.k`, which a spine module outside the import closure of `Rd.Diff` also declares differently"),
                "{r}"
            ),
            o => panic!("a different redeclaration is a spine refusal, got {o:?}"),
        }
        for slice in [&["Rd.Leak"][..], &["Rd.M2", "Rd.Leak"]] {
            match ask(&server, slice) {
                super::spine::SpineOutcome::Failed(e) => assert!(
                    e.contains("`Rd.leak` in `Rd.Leak` refers to `Rd.bar.congr_simp`, which is outside the import closure of `Rd.Leak`"),
                    "{e}"
                ),
                o => panic!("{slice:?}: an out-of-closure reference fails the spine child, got {o:?}"),
            }
        }
        passed(ask(&server, &["Rd.M"]), "the server survives failed children");
    }

    #[cfg(unix)]
    #[test]
    fn test_audit_compiled_modules_ancestor_aba_swap_fails_closed_without_poisoning_store() {
        use std::os::unix::fs::PermissionsExt;

        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        struct ResetCacheBase;
        impl Drop for ResetCacheBase {
            fn drop(&mut self) {
                TEST_CLOSURE_SNAPSHOT_CACHE_BASE.with(|c| *c.borrow_mut() = None);
                digest_test_hooks::clear();
            }
        }
        let _reset = ResetCacheBase;

        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_audit_anc_aba_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        let cache_base = tmp_dir.join("cache_base/turbo-lean-cache");
        TEST_CLOSURE_SNAPSHOT_CACHE_BASE.with(|c| *c.borrow_mut() = Some(cache_base.clone()));
        let snap_root = ensure_private_dir(&closure_snapshot_root()).unwrap();

        let proj = tmp_dir.join("proj");
        fs::create_dir_all(proj.join("Sw")).unwrap();
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"sw_anc\"\ndefaultTargets = [\"Sw\"]\n[[lean_lib]]\nname = \"Sw\"\nroots = [\"Sw.Base\", \"Sw.Leaf\"]\n",
        )
        .unwrap();
        fs::write(
            proj.join("Sw/Base.lean"),
            "theorem t_base : True := trivial\n",
        )
        .unwrap();
        fs::write(
            proj.join("Sw/Leaf.lean"),
            "import Sw.Base\ntheorem t_leaf : True := t_base\n",
        )
        .unwrap();
        let Ok(cfg) = crate::module_builder::resolve_project_config(&proj) else {
            let _ = fs::remove_dir_all(&tmp_dir);
            return;
        };
        let env = build_auditor_bootstrap_env(&cfg);
        let ld = env.get("LD_LIBRARY_PATH").cloned().unwrap_or_default();
        let olean_dir = proj.join(".lake/build/lib/lean/Sw");
        fs::create_dir_all(&olean_dir).unwrap();
        let compile_mod = |src: &str, out_path: &Path, lp: &str| {
            let out = Command::new(&cfg.lean_bin)
                .current_dir(&proj)
                .arg("-R")
                .arg(&proj)
                .arg("-o")
                .arg(out_path)
                .arg(proj.join(src))
                .env("LEAN_PATH", lp)
                .env("LD_LIBRARY_PATH", &ld)
                .output()
                .unwrap();
            assert!(out.status.success(), "lean compile {src} failed: {:?}", out);
        };
        let base_olean = olean_dir.join("Base.olean");
        let leaf_olean = olean_dir.join("Leaf.olean");
        compile_mod(
            "Sw/Base.lean",
            &base_olean,
            &cfg.toolchain_lib_lean.to_string_lossy(),
        );
        let (lean_path_env, _) = crate::module_builder::build_lean_search_path(&cfg, true);
        compile_mod("Sw/Leaf.lean", &leaf_olean, &lean_path_env);

        fs::write(
            proj.join("Sw/Leaf.lean"),
            "import Sw.Base\ntheorem t_leaf : 1 = 2 := sorry\n",
        )
        .unwrap();
        let sorry_leaf = tmp_dir.join("SorryLeaf.olean");
        compile_mod("Sw/Leaf.lean", &sorry_leaf, &lean_path_env);
        let sorry_bytes = fs::read(&sorry_leaf).unwrap();
        fs::write(
            proj.join("Sw/Leaf.lean"),
            "import Sw.Base\ntheorem t_leaf : True := t_base\n",
        )
        .unwrap();

        let mods = vec!["Sw.Base".to_string(), "Sw.Leaf".to_string()];
        let pre_snap = materialize_bound_audit_closure(&cfg, &mods, &lean_path_env).unwrap();
        let label = pre_snap.materialized.as_ref().unwrap().label.clone();
        drop(pre_snap);

        let saved_root = cache_base.join("closure-snapshots.saved");
        let fake_root = cache_base.join("closure-snapshots.fake");
        let fake_sw = fake_root.join(&label).join("Sw");
        fs::create_dir_all(&fake_sw).unwrap();
        fs::write(fake_sw.join("Base.olean"), fs::read(&base_olean).unwrap()).unwrap();
        fs::write(fake_sw.join("Leaf.olean"), &sorry_bytes).unwrap();
        for p in [fake_sw.join("Base.olean"), fake_sw.join("Leaf.olean")] {
            let mut perms = fs::metadata(&p).unwrap().permissions();
            perms.set_readonly(true);
            fs::set_permissions(&p, perms).unwrap();
        }
        fs::set_permissions(&fake_sw, fs::Permissions::from_mode(0o500)).unwrap();
        fs::set_permissions(fake_root.join(&label), fs::Permissions::from_mode(0o500)).unwrap();

        let store = TurboStore::open(Some(&tmp_dir.join("store"))).unwrap();
        let (sr1, sv1, fk1) = (snap_root.clone(), saved_root.clone(), fake_root.clone());
        digest_test_hooks::set("audit_before_replay", move || {
            if sr1.is_dir() && fk1.is_dir() {
                fs::rename(&sr1, &sv1).unwrap();
                fs::rename(&fk1, &sr1).unwrap();
                fs::rename(&sr1, &fk1).unwrap();
                fs::rename(&sv1, &sr1).unwrap();
            }
        });
        let run = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let err =
                audit_compiled_modules_with_zygote(&store, &cfg, &mods, &lean_path_env, &[], false)
                    .expect_err("ancestor directory ABA swap before audit replay must fail closed");
            assert!(
                err.to_string().contains("fail-closed"),
                "expected fail-closed error on ancestor ABA swap, got: {err:#}"
            );
            fs::write(&leaf_olean, &sorry_bytes).unwrap();
            let mut lookup_bad =
                crate::module_builder::ReplayLookupBatchCache::new(&store, &cfg, &lean_path_env);
            assert!(
                !lookup_bad.is_audited_in_store(
                    &store,
                    &cfg,
                    &lean_path_env,
                    "Sw.Leaf",
                    &leaf_olean
                ),
                "sorryAx Leaf.olean must never hold audited authority after ancestor ABA swap"
            );
        }));
        digest_test_hooks::clear();
        purge_snapshot_dir(&fake_root);
        purge_snapshot_dir(&saved_root);
        purge_snapshot_dir(&snap_root);
        let _ = fs::remove_dir_all(&tmp_dir);
        if let Err(p) = run {
            std::panic::resume_unwind(p);
        }
    }

    /// The CoW pool audits a delta overlay through its base entry's snapshot, whose files may
    /// be links of blobs: materializing that closure must not link those inodes between `take`
    /// and `rebind` (moving the live `ctime`), or the audit fails closed on unchanged bytes.
    #[cfg(unix)]
    #[test]
    fn test_closure_through_linked_snapshot_rebinds_after_its_own_materialization() {
        use std::os::unix::fs::MetadataExt;

        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        struct ResetCacheBase;
        impl Drop for ResetCacheBase {
            fn drop(&mut self) {
                TEST_CLOSURE_SNAPSHOT_CACHE_BASE.with(|c| *c.borrow_mut() = None);
            }
        }
        let _reset = ResetCacheBase;
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_snap_through_snap_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        let cache_base = tmp_dir.join("cache_base");
        TEST_CLOSURE_SNAPSHOT_CACHE_BASE.with(|c| *c.borrow_mut() = Some(cache_base.clone()));

        let proj = tmp_dir.join("proj");
        fs::create_dir_all(proj.join("Sw")).unwrap();
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"sw_snap\"\ndefaultTargets = [\"Sw\"]\n[[lean_lib]]\nname = \"Sw\"\nroots = [\"Sw.Base\"]\n",
        )
        .unwrap();
        fs::write(proj.join("Sw/Base.lean"), "theorem t_base : True := trivial\n").unwrap();
        // Its own package: Lean resolves a module in the first search dir holding its package.
        fs::write(
            proj.join("Top.lean"),
            "import Sw.Base\ntheorem t_top : True := t_base\n",
        )
        .unwrap();
        let Ok(cfg) = crate::module_builder::resolve_project_config(&proj) else {
            let _ = fs::remove_dir_all(&tmp_dir);
            return;
        };
        let ld = build_auditor_bootstrap_env(&cfg)
            .get("LD_LIBRARY_PATH")
            .cloned()
            .unwrap_or_default();
        let compile_mod = |src: &str, out_path: &Path, lp: &str| {
            fs::create_dir_all(out_path.parent().unwrap()).unwrap();
            let out = Command::new(&cfg.lean_bin)
                .current_dir(&proj)
                .arg("-R")
                .arg(&proj)
                .arg("-o")
                .arg(out_path)
                .arg(proj.join(src))
                .env("LEAN_PATH", lp)
                .env("LD_LIBRARY_PATH", &ld)
                .output()
                .unwrap();
            assert!(out.status.success(), "lean compile {src} failed: {out:?}");
        };
        let tc = cfg.toolchain_lib_lean.clone();
        compile_mod(
            "Sw/Base.lean",
            &proj.join(".lake/build/lib/lean/Sw/Base.olean"),
            &tc.to_string_lossy(),
        );
        let (lean_path_env, _) = crate::module_builder::build_lean_search_path(&cfg, true);
        let overlay = tmp_dir.join("overlay");
        compile_mod("Top.lean", &overlay.join("Top.olean"), &lean_path_env);

        // The CoW base entry: a snapshot of the base closure that releases its lease.
        let mut base = ClosureSnapshot::take("Sw.Base", &lean_path_env, Some(&tc));
        base.materialize(Some(&tc));
        let base_dir = &base.materialized.as_ref().expect("base snapshot").dir;
        let base_file = base_dir.join("Sw/Base.olean");
        base.release_links_lease();
        let links_before = fs::metadata(&base_file).unwrap().nlink();
        if links_before < 2 {
            // A reflinking filesystem gave the snapshot a private inode: nothing to pin here.
            eprintln!("skipped: the base snapshot file is not a blob link on this filesystem");
            drop(base);
            purge_snapshot_dir(&closure_snapshot_root());
            let _ = fs::remove_dir_all(&tmp_dir);
            return;
        }
        let overlay_lp = format!("{}:{}", overlay.display(), base.worker_lean_path());

        let mut delta = ClosureSnapshot::take("Top", &overlay_lp, Some(&tc));
        assert!(delta.complete);
        delta.materialize(Some(&tc));
        assert!(delta.materialized.is_some(), "delta closure snapshot");
        let links_after = fs::metadata(&base_file).unwrap().nlink();
        let rebound = delta.rebind();
        drop((delta, base));
        purge_snapshot_dir(&closure_snapshot_root());
        let _ = fs::remove_dir_all(&tmp_dir);
        assert_eq!(
            links_after, links_before,
            "materializing a closure linked an inode its live search path resolves to"
        );
        assert_eq!(rebound, ClosureBinding::Bound);
    }

    #[cfg(unix)]
    #[test]
    fn test_cold_turbo_lean_home_audit_does_not_self_invalidate_snapshot_binding() {
        // `TURBO_LEAN_HOME` (the default store and closure-snapshot root) points into this
        // test's scratch directory for the whole audit, and the end of the test purges that
        // directory: an unlocked test that materializes a closure meanwhile would have its
        // snapshots created there and deleted under it. The locks below only exclude other lock
        // holders, so the body runs in its own process.
        if run_in_isolated_child(
            "test_cold_turbo_lean_home_audit_does_not_self_invalidate_snapshot_binding",
            "TURBO_LEAN_TEST_COLD_HOME_CHILD",
        ) {
            return;
        }
        // Both process-wide env locks, `env_test_lock` first like every other holder: this test
        // repoints `TURBO_LEAN_HOME` (the default store root) for the whole audit.
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_cold_home_audit_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        let cold_home = tmp_dir.join("cold_turbo_lean_home");
        let prev_home = std::env::var_os("TURBO_LEAN_HOME");
        std::env::set_var("TURBO_LEAN_HOME", &cold_home);
        let restore_home = |prev: Option<std::ffi::OsString>| match prev {
            Some(v) => std::env::set_var("TURBO_LEAN_HOME", v),
            None => std::env::remove_var("TURBO_LEAN_HOME"),
        };

        let proj = tmp_dir.join("proj");
        fs::create_dir_all(proj.join("Cold")).unwrap();
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"cold_pkg\"\ndefaultTargets = [\"Cold\"]\n[[lean_lib]]\nname = \"Cold\"\nroots = [\"Cold.A\"]\n",
        )
        .unwrap();
        fs::write(
            proj.join("Cold/A.lean"),
            "theorem cold_ok : True := trivial\n",
        )
        .unwrap();
        let Ok(cfg) = crate::module_builder::resolve_project_config(&proj) else {
            restore_home(prev_home);
            let _ = fs::remove_dir_all(&tmp_dir);
            return;
        };
        let env = build_auditor_bootstrap_env(&cfg);
        let ld = env.get("LD_LIBRARY_PATH").cloned().unwrap_or_default();
        let (lean_path_env, _) = crate::module_builder::build_lean_search_path(&cfg, false);
        let out_dir = proj.join(".lake/build/lib/lean/Cold");
        fs::create_dir_all(&out_dir).unwrap();
        let a_olean = out_dir.join("A.olean");
        let st = std::process::Command::new(&cfg.lean_bin)
            .current_dir(&proj)
            .env("LEAN_PATH", &lean_path_env)
            .env("LD_LIBRARY_PATH", &ld)
            .args(["-R", "."])
            .arg(proj.join("Cold/A.lean"))
            .arg("-o")
            .arg(&a_olean)
            .status()
            .expect("invoke lean for Cold.A");
        assert!(st.success(), "compiling Cold.A must succeed");

        let run = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let store = TurboStore::open(None).unwrap();
            assert_eq!(store.root, cold_home);
            assert!(!cold_home.join("fastcheck_bins").exists());
            assert!(!cold_home.join(".verifier_replay_hmac_key").exists());
            let mods = vec!["Cold.A".to_string()];
            audit_compiled_modules_with_zygote(&store, &cfg, &mods, &lean_path_env, &[], false)
                .expect("cold TURBO_LEAN_HOME audit must not self-invalidate snapshot binding");
            assert!(cold_home.join("fastcheck_bins").is_dir());
            assert!(cold_home.join(".verifier_replay_hmac_key").is_file());
            assert!(cold_home.join("closure-realm/closure-snapshots").is_dir());
            let mut lookup =
                crate::module_builder::ReplayLookupBatchCache::new(&store, &cfg, &lean_path_env);
            assert!(
                lookup.is_audited_in_store(&store, &cfg, &lean_path_env, "Cold.A", &a_olean),
                "Cold.A must hold audited authority in cold TURBO_LEAN_HOME store"
            );
        }));
        restore_home(prev_home);
        purge_snapshot_dir(&cold_home.join("closure-realm/closure-snapshots"));
        let _ = fs::remove_dir_all(&tmp_dir);
        if let Err(p) = run {
            std::panic::resume_unwind(p);
        }
    }

    #[test]
    fn test_overlapping_snapshots_sharing_dep_do_not_invalidate_binding() {
        let Some((tmp_dir, _store, env_vars, lean_bin)) = open_test_zygote_env("overlap_snap")
        else {
            return;
        };
        let lib = tmp_dir.join("lib");
        fs::create_dir_all(&lib).unwrap();
        let dep = compile_test_olean(&lean_bin, &lib, "SharedDep", "def sharedVal : Nat := 7\n");
        fs::write(lib.join("SharedDep.olean"), &dep).unwrap();
        let a = compile_test_olean(
            &lean_bin,
            &lib,
            "LeafA",
            "import SharedDep\ndef valA : Nat := sharedVal + 1\n",
        );
        fs::write(lib.join("LeafA.olean"), &a).unwrap();
        let b = compile_test_olean(
            &lean_bin,
            &lib,
            "LeafB",
            "import SharedDep\ndef valB : Nat := sharedVal + 2\n",
        );
        fs::write(lib.join("LeafB.olean"), &b).unwrap();
        let lp = lib.to_string_lossy().into_owned();
        let ctx_a = resolve_zygote_context(
            "leanprover/lean4:v4.36.0",
            &lp,
            &env_vars,
            &lean_bin,
            "LeafA",
        );
        assert_eq!(ctx_a.closure.binding(), ClosureBinding::Bound);
        // Wait so a shared-inode ctime bump would strictly differ from ctx_a's recorded FileSig.
        std::thread::sleep(std::time::Duration::from_millis(20));
        let ctx_b = resolve_zygote_context(
            "leanprover/lean4:v4.36.0",
            &lp,
            &env_vars,
            &lean_bin,
            "LeafB",
        );
        assert_eq!(ctx_b.closure.binding(), ClosureBinding::Bound);
        assert_eq!(
            ctx_a.closure.binding(),
            ClosureBinding::Bound,
            "materializing a sibling snapshot sharing SharedDep.olean must not invalidate ctx_a"
        );
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn test_zygote_lru_preserves_warm_clone_master() {
        if run_in_isolated_child(
            "test_zygote_lru_preserves_warm_clone_master",
            "TURBO_LEAN_TEST_WARM_MASTER_CHILD",
        ) {
            return;
        }
        let (dir, store, env, lean) = open_test_zygote_env("warm_master").expect("Lean toolchain");
        let eval = |src: &str| {
            let reply = eval_with_zygote_pool(&store, "leanprover/lean4:v4.36.0",
                &env["LEAN_PATH"], &env, &lean, src, false).unwrap();
            assert!(reply.ok, "{:?}", reply.errors);
            reply
        };
        let prefix = "def seven := 7\n";
        eval(&format!("{prefix}theorem first : seven = 7 := rfl\n"));
        let (master, clone) = {
            let pool = ZYGOTE_POOL.get().unwrap().lock().unwrap();
            let worker = pool.values().flatten().next().unwrap();
            (worker._master.as_ref().expect("fork master").pid, worker.pid())
        };
        eval("import Lean\ntheorem unrelated : True := trivial\n");
        let path = crate::shm_cache::staging_shm_dir().join("zygote_lru_registry.json");
        let read = || serde_json::from_slice::<Vec<ZygoteLruEntry>>(&fs::read(&path).unwrap()).unwrap();
        let mut entries = read();
        assert!(entries.len() > 2);
        let unrelated = entries.iter().find(|e| e.pid != master && e.pid != clone).unwrap().pid;
        for entry in &mut entries {
            let age = if entry.pid == master { 30_000 } else { 20_000 };
            entry.last_used_ms = entry.last_used_ms.saturating_sub(age);
        }
        fs::write(&path, serde_json::to_vec(&entries).unwrap()).unwrap();
        let _limit = EnvVarGuard::set("TURBO_LEAN_MAX_ZYGOTE_PROCESSES", "2");
        govern_machine_wide_zygote_rss(clone, measure_process_rss_mb(clone));
        let kept = read();
        assert!(kept.iter().any(|e| e.pid == master), "warm clone lost its master");
        assert!(kept.iter().any(|e| e.pid == clone));
        assert_eq!(kept.len(), 2, "unrelated idle workers must still be evicted");
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(2);
        while owned_process_alive(unrelated) && std::time::Instant::now() < deadline {
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        assert!(!owned_process_alive(unrelated));
        assert!(owned_process_alive(master) && owned_process_alive(clone));
        let warm = eval(&format!("{prefix}theorem second : seven = 7 := rfl\n"));
        assert!(warm.env_cache_hit && warm.prefix_cache_hit && warm.prefix_us == 0);
        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn test_zygote_master_eviction_preserves_checked_out_clone() {
        // The hook below walks the whole process-wide `ZYGOTE_MASTERS` (locking, and unwrapping
        // the poison of, every other test's master) and reads the machine-wide LRU registry in the
        // shared staging directory; a concurrent eval can also evict this test's master before the
        // lookup. The body runs alone, in its own process with its own staging directory.
        if run_in_isolated_child(
            "test_zygote_master_eviction_preserves_checked_out_clone",
            "TURBO_LEAN_TEST_MASTER_EVICTION_CHILD",
        ) {
            return;
        }
        let (dir, store, mut env, lean) = open_test_zygote_env("master_eviction").expect("Lean toolchain");
        fs::write(dir.join("EvictionSeed.olean"), compile_test_olean(&lean, &dir,
            "EvictionSeed", "def evictionSeed : Nat := 7\n")).unwrap();
        env.insert("LEAN_PATH".into(), dir.to_string_lossy().into_owned());
        let pid = std::rc::Rc::new(std::cell::Cell::new(0));
        let seen = pid.clone();
        digest_test_hooks::set("cloned_worker_request", move || {
            let mut masters = ZYGOTE_MASTERS.get().unwrap().lock().unwrap_or_else(|e| e.into_inner());
            let key = masters.iter().find(|(_, e)| e.worker.lock().unwrap()
                .warm_imports.contains_key("EvictionSeed")).unwrap().0.clone();
            let entry = masters.remove(&key).unwrap();
            seen.set(entry.pid);
            let registry: Vec<ZygoteLruEntry> = serde_json::from_slice(&fs::read(
                crate::shm_cache::staging_shm_dir().join("zygote_lru_registry.json")).unwrap()).unwrap();
            assert!(registry.iter().any(|e| e.pid == entry.pid && e.rss_mb > 0));
            drop(masters);
            drop(entry);
            assert!(Path::new(&format!("/proc/{}", seen.get())).exists());
        });
        let reply = eval_with_zygote_pool_for_targets(&store, "leanprover/lean4:v4.36.0",
            &env["LEAN_PATH"], &env, &lean,
            "import EvictionSeed\ntheorem eviction_ok : evictionSeed = 7 := rfl\n",
            &["eviction_ok".into()], None, &[]).unwrap();
        digest_test_hooks::clear();
        assert!(reply.ok, "{:?}", reply.errors);
        assert_ne!(pid.get(), 0, "must evaluate a checked-out clone");
        let mut retired = Vec::new();
        let mut pool = ZYGOTE_POOL.get().unwrap().lock().unwrap();
        for workers in pool.values_mut() {
            let mut i = 0;
            while i < workers.len() {
                if workers[i]._master.as_ref().is_some_and(|e| e.pid == pid.get()) {
                    retired.push(workers.swap_remove(i));
                } else { i += 1; }
            }
        }
        drop(pool);
        assert!(Path::new(&format!("/proc/{}", pid.get())).exists());
        drop(retired);
        assert!(!Path::new(&format!("/proc/{}", pid.get())).exists(), "last clone must reap master");
        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn test_zygote_master_rss_cap() {
        if std::env::var_os("TURBO_LEAN_TEST_MASTER_RSS_CHILD").is_none() {
            let staging = std::env::temp_dir().join(format!("turbo-master-rss-staging-{}", std::process::id()));
            let output = Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "zygote::tests::test_zygote_master_rss_cap", "--nocapture"])
                .env("TURBO_LEAN_TEST_MASTER_RSS_CHILD", "1")
                .env("TURBO_LEAN_WORKER_RSS_LIMIT_MB", "1")
                .env("TURBO_LEAN_STAGING_DIR", &staging)
                .output().unwrap();
            let _ = fs::remove_dir_all(staging);
            assert!(output.status.success(), "{}\n{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
            return;
        }
        let (dir, store, mut env, lean) = open_test_zygote_env("master_rss_cap").expect("Lean toolchain");
        crate::shm_cache::ensure_verified_private_staging_dir(None).expect("private staging");
        fs::write(dir.join("RssSeed.olean"), compile_test_olean(&lean, &dir,
            "RssSeed", "def rssSeed : Nat := 7\n")).unwrap();
        env.insert("LEAN_PATH".into(), dir.to_string_lossy().into_owned());
        let reply = eval_with_zygote_pool_for_targets(&store, "leanprover/lean4:v4.36.0",
            &env["LEAN_PATH"], &env, &lean,
            "import RssSeed\ntheorem rss_ok : rssSeed = 7 := rfl\n",
            &["rss_ok".into()], None, &[]).unwrap();
        assert!(reply.ok, "{:?}", reply.errors);
        assert!(ZYGOTE_MASTERS.get().unwrap().lock().unwrap_or_else(|e| e.into_inner()).is_empty(), "oversized master must not be pinned");
        use std::os::unix::fs::PermissionsExt;
        assert_eq!(fs::metadata(crate::shm_cache::staging_shm_dir()).unwrap()
            .permissions().mode() & 0o777, 0o700);
        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn test_explicit_worker_budget_caps_worker_rlimit_data() {
        // An explicit per-worker budget (`TURBO_LEAN_WORKER_RSS_LIMIT_MB`, the value
        // `export_replay_worker_budget` advertises to workers) must reach the real zygote
        // worker as a hard `RLIMIT_DATA` of `max(share, floor) x headroom`, not only as the
        // parent-side RSS watchdog ceiling. Re-exec so the env is process-wide for the
        // child alone and parallel tests never observe it.
        if std::env::var_os("TURBO_LEAN_TEST_WORKER_RLIMIT_CHILD").is_none() {
            let staging = std::env::temp_dir()
                .join(format!("turbo-worker-rlimit-staging-{}", std::process::id()));
            let output = Command::new(std::env::current_exe().unwrap())
                .args([
                    "--exact",
                    "zygote::tests::test_explicit_worker_budget_caps_worker_rlimit_data",
                    "--nocapture",
                ])
                .env("TURBO_LEAN_TEST_WORKER_RLIMIT_CHILD", "1")
                .env("TURBO_LEAN_WORKER_RSS_LIMIT_MB", "3000")
                .env("TURBO_LEAN_STAGING_DIR", &staging)
                .output()
                .unwrap();
            let _ = fs::remove_dir_all(staging);
            assert!(
                output.status.success(),
                "{}\n{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
            return;
        }
        let (dir, store, mut env, lean) =
            open_test_zygote_env("worker_rlimit_cap").expect("Lean toolchain");
        crate::shm_cache::ensure_verified_private_staging_dir(None).expect("private staging");
        fs::write(dir.join("RlimitSeed.olean"), compile_test_olean(&lean, &dir,
            "RlimitSeed", "def rlimitSeed : Nat := 7\n")).unwrap();
        env.insert("LEAN_PATH".into(), dir.to_string_lossy().into_owned());
        let reply = eval_with_zygote_pool_for_targets(&store, "leanprover/lean4:v4.36.0",
            &env["LEAN_PATH"], &env, &lean,
            "import RlimitSeed\ntheorem rlimit_ok : rlimitSeed = 7 := rfl\n",
            &["rlimit_ok".into()], None, &[]).unwrap();
        // Must-not-flag control: real work still completes under the derived cap.
        assert!(reply.ok, "{:?}", reply.errors);
        // Every live worker of this run was spawned under the explicit 3000 MiB share, so its
        // `RLIMIT_DATA` must read `max(3000, 2048) x 2` MiB; before enforcement the line reads
        // `unlimited`.
        let expect_bytes = 3000u64 * 2 * 1024 * 1024;
        let mut pids: Vec<u32> = ZYGOTE_POOL
            .get()
            .expect("the eval must initialize the worker pool")
            .lock()
            .unwrap()
            .values()
            .flatten()
            .map(|w| w.pid())
            .collect();
        if let Some(masters) = ZYGOTE_MASTERS.get() {
            pids.extend(masters.lock().unwrap().values().map(|w| w.pid));
        }
        assert!(!pids.is_empty(), "the eval must leave a live worker to inspect");
        for pid in pids {
            let limits = fs::read_to_string(format!("/proc/{pid}/limits")).unwrap();
            let data_line = limits
                .lines()
                .find(|l| l.starts_with("Max data size"))
                .unwrap_or_default()
                .to_string();
            assert!(
                data_line.contains(&expect_bytes.to_string()),
                "worker {pid} must run under the {expect_bytes}-byte RLIMIT_DATA derived from \
                 the advertised 3000 MiB share: {data_line}"
            );
        }
        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    fn test_zygote_cow_fork_concurrent_pool_miss() {
        if std::env::var_os("TURBO_LEAN_TEST_POOL_TEARDOWN").is_none() {
            let output = Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "zygote::tests::test_zygote_cow_fork_concurrent_pool_miss"])
                .env("TURBO_LEAN_TEST_POOL_TEARDOWN", "1").output().unwrap();
            assert!(output.status.success(), "{}\n{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
            return;
        }
        let (dir, _store, mut env, lean) = open_test_zygote_env("clone_pool").expect("Lean toolchain");
        fs::write(dir.join("ClonePool.olean"), compile_test_olean(&lean, &dir, "ClonePool", "def cloneSeed : Nat := 7\n")).unwrap();
        env.insert("LEAN_PATH".into(), dir.to_string_lossy().into_owned());
        eval_with_zygote_pool_for_targets(&_store, "leanprover/lean4:v4.36.0", &dir.to_string_lossy(), &env, &lean, "import ClonePool\ntheorem clone_warm : True := trivial\n", &["clone_warm".into()], None, &[]).unwrap();
        std::thread::scope(|s| {
            let handles: Vec<_> = (0..4).map(|i| {
                let (env, lean) = (&env, &lean);
                s.spawn(move || {
                    let (_dir, store, _, _) = open_test_zygote_env(&format!("clone_thread_{i}")).unwrap();
                    let cloned = std::rc::Rc::new(std::cell::Cell::new(false));
                    let seen = cloned.clone();
                    digest_test_hooks::set("cloned_worker_request", move || seen.set(true));
                    let code = format!("import ClonePool\ntheorem clone_pool_{i} : cloneSeed = 7 := rfl\n");
                    let r = eval_with_zygote_pool_for_targets(&store, "leanprover/lean4:v4.36.0", &env["LEAN_PATH"], env, lean, &code, &[format!("clone_pool_{i}")], None, &[]).unwrap();
                    assert!(r.ok && r.kernel_gate_active, "{:?}", r.errors);
                    assert!(r.env_cache_hit, "clone must inherit the imported environment");
                    assert_eq!(r.import_us, 0);
                    assert!(cloned.get(), "request must execute in a fork clone");
                    let bad = code.replace("rfl", "by sorry");
                    assert!(!eval_with_zygote_pool_for_targets(&store, "leanprover/lean4:v4.36.0", &env["LEAN_PATH"], env, lean, &bad, &[format!("clone_pool_{i}")], None, &[]).unwrap().ok);
                    digest_test_hooks::clear();
                })
            }).collect();
            for h in handles { h.join().unwrap(); }
        });
        #[cfg(target_os = "linux")]
        {
            let masters = ZYGOTE_MASTERS.get().unwrap().lock().unwrap_or_else(|e| e.into_inner());
            assert!(!masters.is_empty(), "test must exercise a live master");
            let mut pids: Vec<_> = masters.values().map(|w| w.pid).collect();
            drop(masters);
            pids.extend(ZYGOTE_POOL.get().unwrap().lock().unwrap().values()
                .flatten().map(|w| w.pid()));
            clear_zygote_pool();
            assert!(ZYGOTE_MASTERS.get().unwrap().lock().unwrap_or_else(|e| e.into_inner()).is_empty());
            assert!(ZYGOTE_POOL.get().unwrap().lock().unwrap().is_empty());
            for pid in pids {
                assert!(!Path::new(&format!("/proc/{pid}")).exists(), "worker {pid} must be killed and reaped");
            }
        }
        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn test_zygote_fork_clone_uses_short_socket_dir_under_long_staging_root() {
        use std::os::unix::ffi::OsStrExt;
        let Some(long) = std::env::var_os("TURBO_LEAN_TEST_LONG_STAGING_ROOT").map(PathBuf::from) else {
            // The staging override and the master registry are process-wide, so run in a child.
            let id = std::process::id();
            let short = PathBuf::from(format!("/dev/shm/turbo-clone-short-{id}"));
            let scratch = std::env::temp_dir().join(format!("turbo-clone-long-{id}"));
            let output = Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "zygote::tests::test_zygote_fork_clone_uses_short_socket_dir_under_long_staging_root", "--nocapture"])
                .env("TURBO_LEAN_STAGING_DIR", &short)
                .env("TURBO_LEAN_TEST_LONG_STAGING_ROOT", scratch.join("s".repeat(90)))
                .output().unwrap();
            let _ = fs::remove_dir_all(short);
            let _ = fs::remove_dir_all(scratch);
            assert!(output.status.success(), "{}\n{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
            return;
        };
        // Even the shortest `<root>/fork-sockets/clone-<pid>-<n>.err` must overflow the old 104-byte limit.
        assert!(long.join("fork-sockets").join("clone-1-0.err").as_os_str().as_bytes().len() >= 104);
        let (dir, store, mut env, lean) = open_test_zygote_env("clone_long_staging").expect("Lean toolchain");
        crate::shm_cache::ensure_verified_private_staging_dir(None).expect("private staging");
        fs::write(dir.join("LongSock.olean"), compile_test_olean(&lean, &dir, "LongSock", "def longSockSeed : Nat := 7\n")).unwrap();
        env.insert("LEAN_PATH".into(), dir.to_string_lossy().into_owned());
        let eval = |name: &str| {
            let cloned = std::rc::Rc::new(std::cell::Cell::new(false));
            let seen = cloned.clone();
            digest_test_hooks::set("cloned_worker_request", move || seen.set(true));
            let code = format!("import LongSock\ntheorem {name} : longSockSeed = 7 := rfl\n");
            let reply = eval_with_zygote_pool_for_targets(&store, "leanprover/lean4:v4.36.0", &env["LEAN_PATH"], &env, &lean, &code, &[name.to_string()], None, &[]).unwrap();
            digest_test_hooks::clear();
            assert!(reply.ok, "{:?}", reply.errors);
            cloned.get()
        };
        assert!(eval("long_sock_warm"), "control: a short staging root must serve the request from a clone");
        let master = ZYGOTE_MASTERS.get().unwrap().lock().unwrap_or_else(|e| e.into_inner()).values().next().cloned().expect("warm master");
        std::env::set_var("TURBO_LEAN_STAGING_DIR", &long);
        let clone = master.worker.lock().unwrap()
            .fork_clone(std::time::Instant::now() + std::time::Duration::from_secs(30))
            .expect("fork_clone under a long staging root");
        drop(clone);
        assert!(eval("long_sock_request"), "request must execute in a fork clone under a long staging root");
        assert!(!ZYGOTE_MASTERS.get().unwrap().lock().unwrap_or_else(|e| e.into_inner()).is_empty(), "the master must stay cached");
        clear_zygote_pool();
        drop(master);
        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    fn test_zygote_cow_fork_race_candidates_and_sorry_rejection() {
        let Some((tmp_dir, store, env_vars, lean_bin)) = open_test_zygote_env("cow_fork_race")
        else {
            return;
        };
        let prefix = "import Init\ndef seedVal : Nat := 20\ndef baseVal : Nat := seedVal + 1\n";
        let cands_ok = vec![
            "theorem race_t : baseVal + baseVal = 42 := by exact False.elim sorry".to_string(),
            "theorem race_t : baseVal + baseVal = 999 := by rfl".to_string(),
            "theorem race_t : baseVal + baseVal = 42 := by rfl".to_string(),
        ];
        let rep = eval_candidates_race_via_zygote(
            &store,
            "leanprover/lean4:v4.36.0",
            "",
            &env_vars,
            &lean_bin,
            prefix,
            &cands_ok,
            &[],
        )
        .expect("race_candidates IPC must succeed");
        assert!(
            rep.ok && rep.import_ok && rep.kernel_gate_active,
            "expected valid candidate to win race: {:?}",
            (rep.errors.clone(), rep.stderr_tail.clone())
        );
        assert_eq!(rep.winning_candidate_idx, Some(2));
        assert!(rep.compact_prefix, "prefix compaction must succeed at runtime: {rep:?}");
        assert!(!rep.used_sorry && rep.sorry_decls.is_empty());

        for prefix in [
            "import Init\nprivate def hiddenSeed : Nat := 21\n",
            "import Init\n@[simp] theorem prefix_simp : True := trivial\n",
            "import Init\nlocal instance : Inhabited Nat := ⟨21⟩\n",
            "import Init\nnamespace ScopedPrefix\nscoped instance : Inhabited Nat := ⟨21⟩\nend ScopedPrefix\n",
            "import Init\nnoncomputable def opaqueSeed : Nat := 21\n",
            "import Init\nnamespace StillOpen\ndef seed : Nat := 21\n",
            "import Init\nopen Nat\ndef seed : Nat := 21\n",
        ] {
            let rep = eval_candidates_race_via_zygote(
                &store, "leanprover/lean4:v4.36.0", "", &env_vars, &lean_bin,
                prefix, &["theorem scoped_body : True := trivial\n".into()], &[],
            ).unwrap();
            assert!(rep.ok, "checkpoint replay failed for {prefix}: {rep:?}");
            assert!(!rep.compact_prefix, "scoped/modifier prefix must retain its checkpoint: {prefix}");
        }

        let cands_sorry_only = vec!["theorem race_bad : baseVal = 999 := by sorry".to_string()];
        let rep_bad = eval_candidates_race_via_zygote(
            &store,
            "leanprover/lean4:v4.36.0",
            "",
            &env_vars,
            &lean_bin,
            prefix,
            &cands_sorry_only,
            &[],
        )
        .expect("race_candidates sorry-only IPC must return structured reply");
        assert!(
            !rep_bad.ok,
            "sorry-backed candidate must be rejected fail-closed by kernel gate"
        );

        let mut fork_env = env_vars.clone();
        fork_env.insert("TURBO_LEAN_ZYGOTE_FORK_SHARDS".to_string(), "1".to_string());
        let fork_rep = eval_with_zygote_pool_for_targets(
            &store,
            "leanprover/lean4:v4.36.0",
            "",
            &fork_env,
            &lean_bin,
            "import Init\ntheorem forked_ok : 2 + 2 = 4 := rfl\n",
            &["forked_ok".to_string()],
            None,
            &[],
        )
        .expect("forked shard check must succeed");
        assert!(fork_rep.ok && fork_rep.import_ok && !fork_rep.used_sorry);

        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_cross_worktree_closure_pool_dedup() {
        let Some((tmp_dir, store, env_vars, lean_bin)) = open_test_zygote_env("xwt_dedup") else {
            return;
        };
        let wt1 = tmp_dir.join("worktree_alpha/.lake/packages/dep/build/lib/lean");
        let wt2 = tmp_dir.join("worktree_beta/.lake/packages/dep/build/lib/lean");
        fs::create_dir_all(&wt1).unwrap();
        fs::create_dir_all(&wt2).unwrap();
        let dep_bytes =
            compile_test_olean(&lean_bin, &wt1, "XwtShared", "def xwtConst : Nat := 108\n");
        fs::write(wt1.join("XwtShared.olean"), &dep_bytes).unwrap();
        std::thread::sleep(std::time::Duration::from_millis(15));
        fs::write(wt2.join("XwtShared.olean"), &dep_bytes).unwrap();

        let lp1 = wt1.to_string_lossy().into_owned();
        let lp2 = wt2.to_string_lossy().into_owned();
        let mut ev1 = env_vars.clone();
        ev1.insert("LEAN_PATH".to_string(), lp1.clone());
        let mut ev2 = env_vars.clone();
        ev2.insert("LEAN_PATH".to_string(), lp2.clone());

        let ctx1 = resolve_zygote_context(
            "leanprover/lean4:v4.36.0",
            &lp1,
            &ev1,
            &lean_bin,
            "XwtShared",
        );
        let ctx2 = resolve_zygote_context(
            "leanprover/lean4:v4.36.0",
            &lp2,
            &ev2,
            &lean_bin,
            "XwtShared",
        );
        assert_ne!(ctx1.lean_path, ctx2.lean_path);
        assert_eq!(ctx1.host_closure_digest, ctx2.host_closure_digest);
        assert_eq!(ctx1.closure_pool_digest, ctx2.closure_pool_digest);

        let r1 = eval_with_zygote_pool_for_targets(
            &store,
            "leanprover/lean4:v4.36.0",
            &lp1,
            &ev1,
            &lean_bin,
            "import XwtShared\ntheorem t_wt1 : xwtConst = 108 := rfl\n",
            &["t_wt1".to_string()],
            None,
            &[],
        )
        .unwrap();
        assert!(r1.ok && r1.import_ok);

        let r2 = eval_with_zygote_pool_for_targets(
            &store,
            "leanprover/lean4:v4.36.0",
            &lp2,
            &ev2,
            &lean_bin,
            "import XwtShared\ntheorem t_wt2 : xwtConst + 1 = 109 := rfl\n",
            &["t_wt2".to_string()],
            None,
            &[],
        )
        .unwrap();
        assert!(r2.ok && r2.import_ok);
        assert!(
            r2.env_cache_hit,
            "second worktree with identical .olean closure must hit warm Zygote worker pool"
        );

        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_turbo_outline_prefix_module_never_exempts_unlisted_sorry() {
        let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_outline_evil_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(&tmp_dir).unwrap();
        fs::write(tmp_dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            tmp_dir.join("lakefile.toml"),
            "name = \"evil_pkg\"\ndefaultTargets = [\"_TurboOutline_evil\"]\n[[lean_lib]]\nname = \"_TurboOutline_evil\"\nroots = [\"_TurboOutline_evil\"]\n",
        )
        .unwrap();
        fs::write(
            tmp_dir.join("_TurboOutline_evil.lean"),
            "theorem bad : False := sorry\n",
        )
        .unwrap();
        let Ok(cfg) = crate::module_builder::resolve_project_config(&tmp_dir) else {
            let _ = fs::remove_dir_all(&tmp_dir);
            return;
        };
        let env = build_auditor_bootstrap_env(&cfg);
        let ld = env.get("LD_LIBRARY_PATH").cloned().unwrap_or_default();
        let olean_dir = tmp_dir.join(".lake/build/lib/lean");
        fs::create_dir_all(&olean_dir).unwrap();
        let out = Command::new(&cfg.lean_bin)
            .current_dir(&tmp_dir)
            .arg("-R")
            .arg(&tmp_dir)
            .arg("-o")
            .arg(olean_dir.join("_TurboOutline_evil.olean"))
            .arg(tmp_dir.join("_TurboOutline_evil.lean"))
            .env("LEAN_PATH", &cfg.toolchain_lib_lean)
            .env("LD_LIBRARY_PATH", &ld)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "compiling _TurboOutline_evil.lean failed: {:?}",
            out
        );

        let store = TurboStore::open(Some(&tmp_dir.join("store"))).unwrap();
        let (lean_path_env, _) = crate::module_builder::build_lean_search_path(&cfg, true);

        let audit_res = audit_compiled_modules_with_zygote(
            &store,
            &cfg,
            &["_TurboOutline_evil".to_string()],
            &lean_path_env,
            &[],
            false,
        );
        assert!(
            audit_res.is_err(),
            "audit_compiled_modules_with_zygote must reject sorry in _TurboOutline_evil"
        );
        let audit_err = audit_res.unwrap_err().to_string();
        assert!(
            audit_err.contains("sorryAx"),
            "expected sorryAx violation on _TurboOutline_evil, got: {audit_err}"
        );

        let mut eval_env = env.clone();
        eval_env.insert("LEAN_PATH".to_string(), lean_path_env.clone());
        let rep = eval_with_zygote_pool_for_targets(
            &store,
            &cfg.toolchain,
            &lean_path_env,
            &eval_env,
            &cfg.lean_bin,
            "import _TurboOutline_evil\ntheorem pwn : False := bad\n",
            &["pwn".to_string()],
            None,
            &[],
        )
        .expect("eval_with_zygote_pool_for_targets IPC must return structured reply");
        assert!(
            !rep.ok,
            "theorem importing _TurboOutline_evil without extra_stubs must fail closed: {:?}",
            rep
        );
        assert!(
            rep.errors.iter().any(|e| e.contains("sorryAx")),
            "expected sorryAx error in errors, got: {:?}",
            rep.errors
        );

        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_s2_zygote_public_api_surface_pinned() {
        let _ = std::mem::size_of::<crate::zygote::TimeoutHotspot>();
        let _ = std::mem::size_of::<crate::zygote::SimpHotspot>();
        let _ = std::mem::size_of::<crate::zygote::ZygoteEvalReply>();
        let _ = std::mem::size_of::<crate::zygote::ZygoteWorkerProcess>();
        let _ = std::mem::size_of::<crate::zygote::OleanPublicDeclSig>();
        let _ = std::mem::size_of::<crate::zygote::OleanPublicSignatureReply>();
        let _ = std::mem::size_of::<crate::zygote::OneShotGuard>();
        let _ = std::mem::size_of::<crate::zygote::ExclusiveLifecycleLock>();
        let _ = std::mem::size_of::<crate::zygote::OleanFileStatSig>();
        let _ = std::mem::size_of::<crate::zygote::OleanEntryDigest>();
        let _ = std::mem::size_of::<crate::zygote::ClosureSnapshot>();
        let _ = std::mem::size_of::<crate::zygote::MaterializedClosure>();
        let _ = std::mem::size_of::<crate::zygote::ClosureBinding>();
        let _ = std::mem::size_of::<crate::zygote::ZygoteAuditModulesReply>();
        let _ = std::mem::size_of::<crate::zygote::PinnedFfiPackage>();
        let _ = std::mem::size_of::<crate::zygote::AuditedShardReport>();
        let _ = std::mem::size_of::<crate::zygote::ResolvedZygoteContext>();
        let _ = std::mem::size_of::<crate::zygote::LocalZygoteDaemonInfo>();
        let _ = std::mem::size_of::<crate::zygote::McpTimeoutGuard>();
        let _ = std::mem::size_of::<crate::zygote::LocalPayload>();
        let _ = std::mem::size_of::<crate::zygote::BoundedLine>();
        let _ = std::mem::size_of::<crate::zygote::ZygoteImportUnavailable>();

        assert_eq!(crate::zygote::ZYGOTE_SCANNER_VERSION, 6);
        assert_eq!(crate::zygote::ZYGOTE_REPLAY_VERSION, 6);
        assert!(crate::zygote::verifier_provenance_ok(6, 6));
        assert!(!crate::zygote::verifier_provenance_ok(6, 5));
        assert!(!crate::zygote::verifier_provenance_ok(6, 4));
        assert!(!crate::zygote::PINNED_FFI_PACKAGES.is_empty());
        assert_eq!(crate::zygote::REQUEST_POLICY_KEYS.len(), 5);
        assert_eq!(crate::zygote::MCP_RUNTIME_POLICY_KEYS.len(), 6);
        assert_eq!(crate::zygote::MAX_WIRE_LINE_BYTES, 16 * 1024);
        assert_eq!(crate::zygote::IMPORT_UNAVAILABLE_CODE, "zygote_import_unavailable");

        let _ = crate::zygote::query_lean_native_core_worker as fn(&str, Option<&str>) -> Result<serde_json::Value>;
        let _ = crate::zygote::measure_process_rss_mb as fn(u32) -> u64;
        let _ = crate::zygote::govern_machine_wide_zygote_rss as fn(u32, u64);
        let _ = crate::zygote::reap_zygote_workers_and_daemons as fn(Option<&Path>) -> usize;
        let _ = crate::zygote::compute_imported_oleans_digest as fn(&str, &str) -> String;
        let _ = crate::zygote::compute_search_path_oleans_digest as fn(&str) -> String;
        let _ = crate::zygote::split_body_into_prefix_and_decl as fn(&str) -> Option<(String, String, String)>;
        let _ = crate::zygote::split_eval_body_into_prefix_and_cmds as fn(&str) -> Option<(String, String, String)>;
        let _ = crate::zygote::parse_zygote_import_entry as fn(&str) -> Option<(String, bool, bool, bool)>;
        let _ = crate::zygote::split_shard_for_zygote as fn(&str) -> (String, String);
        let _ = crate::zygote::reply_indicates_timeout_or_heartbeat as fn(&ZygoteEvalReply) -> bool;
        let _ = crate::zygote::text_indicates_timeout_or_heartbeat as fn(&str) -> bool;
        let _ = crate::zygote::ensure_local_zygote_daemon
            as fn(&TurboStore, &std::collections::HashMap<String, String>) -> Option<String>;
        let _ = crate::zygote::warm_local_zygote_daemon_nonblocking
            as fn(&TurboStore, &std::collections::HashMap<String, String>);
    }

    #[test]
    fn test_h2_mcp_3_near_miss_embedded_manifest_race_digests_and_diagnose_batch() {
        // 1. Embedded manifest registration: `TurboLean.ZygoteWorker.NearMiss` must appear before `TurboLean.ZygoteWorker`.
        let nm_idx = ZYGOTE_EMBEDDED_MODULES
            .iter()
            .position(|m| m.module == "TurboLean.ZygoteWorker.NearMiss")
            .expect("NearMiss must be registered in ZYGOTE_EMBEDDED_MODULES");
        let root_idx = ZYGOTE_EMBEDDED_MODULES
            .iter()
            .position(|m| m.module == "TurboLean.ZygoteWorker")
            .expect("ZygoteWorker must be registered");
        assert!(nm_idx < root_idx, "NearMiss must compile before ZygoteWorker");

        let Some((tmp_dir, store, env_vars, lean_bin)) = open_test_zygote_env("h2_mcp_3_nearmiss")
        else {
            return;
        };

        // 2. Push-based near_miss_lemmas on unknown identifier & failed to synthesize (top-5 bounded).
        let rep_id = eval_with_zygote_pool_for_targets(
            &store,
            "leanprover/lean4:v4.36.0",
            "",
            &env_vars,
            &lean_bin,
            "import Init\ntheorem t (a b : Nat) : a + b = b + a := by exact Nat.add_com a b\n",
            &["t".to_string()],
            None,
            &[],
        )
        .expect("unknown identifier eval");
        assert!(!rep_id.ok);
        assert!(
            !rep_id.near_miss_lemmas.is_empty() && rep_id.near_miss_lemmas.len() <= 5,
            "expected 1..=5 near_miss_lemmas: {:?}",
            rep_id.near_miss_lemmas
        );
        assert!(
            rep_id
                .near_miss_lemmas
                .iter()
                .any(|nm| nm.name == "Nat.add_comm" && !nm.ty.is_empty()),
            "expected Nat.add_comm with pretty-printed type: {:?}",
            rep_id.near_miss_lemmas
        );

        let rep_synth = eval_with_zygote_pool_for_targets(
            &store,
            "leanprover/lean4:v4.36.0",
            "",
            &env_vars,
            &lean_bin,
            "import Init\ntheorem s (P : Nat → Prop) (x : Nat) : Nat := if P x then 1 else 0\n",
            &["s".to_string()],
            None,
            &[],
        )
        .expect("failed to synthesize eval");
        assert!(!rep_synth.ok);
        assert!(
            rep_synth.near_miss_lemmas.len() <= 5
                && rep_synth
                    .near_miss_lemmas
                    .iter()
                    .any(|nm| nm.name.to_ascii_lowercase().contains("decidable")),
            "expected Decidable near-miss suggestions on failed to synthesize: {:?}",
            rep_synth.near_miss_lemmas
        );

        // 3. All-fail race_candidates emits per-candidate failure digests for every candidate.
        let prefix = "import Init\ndef k : Nat := 1\n";
        let all_bad = vec![
            "theorem r (a b : Nat) : a + b = b + a := by exact Nat.add_com a b".to_string(),
            "theorem r (a b : Nat) : a + b = b + a := by omega".to_string(),
            "theorem r (a b : Nat) : a + b = b + a := by sorry".to_string(),
        ];
        // Make candidate 1 fail too (use an unprovable goal so all 3 fail).
        let all_bad_unprovable = vec![
            "theorem r (a b : Nat) : a + b = b + a + 1 := by exact Nat.add_com a b".to_string(),
            "theorem r (a b : Nat) : a + b = b + a + 1 := by omega".to_string(),
            "theorem r (a b : Nat) : a + b = b + a + 1 := by sorry".to_string(),
        ];
        let _ = all_bad;
        let race_fail = eval_candidates_race_via_zygote_with_timeout(
            &store,
            "leanprover/lean4:v4.36.0",
            "",
            &env_vars,
            &lean_bin,
            prefix,
            &all_bad_unprovable,
            Some(30_000),
            &[],
        )
        .expect("all-fail race IPC");
        assert!(!race_fail.ok && race_fail.winning_candidate_idx.is_none());
        assert_eq!(
            race_fail.candidate_failures.len(),
            3,
            "all 3 failing candidates must report digests: {:?}",
            race_fail.candidate_failures
        );
        assert_eq!(race_fail.candidate_failures[0].candidate_idx, 0);
        assert_eq!(race_fail.candidate_failures[1].candidate_idx, 1);
        assert_eq!(race_fail.candidate_failures[2].candidate_idx, 2);

        // 4. diagnose_batch ALWAYS returns ok=false and NEVER writes to ZYGOTE_VERIFIED_SHARD_CACHE.
        // Use a unique per-run declaration tag rather than process-wide cache length so parallel
        // cargo test threads inserting unrelated verified shards cannot race this assertion.
        let diag_tag = format!(
            "diag_nocache_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        );
        let d1_name = format!("{diag_tag}_ok");
        let d2_name = format!("{diag_tag}_err");
        assert!(
            !verified_shard_cache_contains_source_needle(&diag_tag),
            "unique diagnose_batch tag must not pre-exist in ZYGOTE_VERIFIED_SHARD_CACHE"
        );
        let diag_rep = eval_subshards_batch_diagnose_via_zygote(
            &store,
            "leanprover/lean4:v4.36.0",
            "",
            &env_vars,
            &lean_bin,
            "import Init\n",
            &[d1_name.clone(), d2_name.clone()],
            &[
                format!("theorem {d1_name} : 1 + 1 = 2 := rfl\n"),
                format!("theorem {d2_name} (a b : Nat) : a + b = b + a := by exact Nat.add_com a b\n"),
            ],
            Some(30_000),
            &[],
        )
        .expect("diagnose_batch IPC");
        assert!(!diag_rep.ok, "diagnose_batch must ALWAYS return ok=false");
        assert_eq!(diag_rep.batch_diagnostics.len(), 2, "{diag_rep:?}");
        assert!(diag_rep.batch_diagnostics[0].ok);
        assert!(!diag_rep.batch_diagnostics[1].ok);
        assert!(
            !verified_shard_cache_contains_source_needle(&diag_tag),
            "diagnose_batch must NEVER write diagnosed shards to ZYGOTE_VERIFIED_SHARD_CACHE"
        );

        // 5. Pipe-deadlock regression: a >70 KiB error payload (>140 KiB hex-encoded, exceeding
        // Linux's 64 KiB pipe buffer) in parallel forked diagnose_batch MUST drain cleanly without deadlocking.
        let mut fork_env = env_vars.clone();
        fork_env.insert("TURBO_LEAN_ZYGOTE_FORK".to_string(), "1".to_string());
        fork_env.insert("TURBO_LEAN_RACE_FORK_JOBS".to_string(), "2".to_string());
        let big_str = "a".repeat(40_000);
        let huge_d1 = format!("{diag_tag}_huge_err");
        let huge_d2 = format!("{diag_tag}_after_huge_ok");
        let huge_diag = eval_subshards_batch_diagnose_via_zygote(
            &store,
            "leanprover/lean4:v4.36.0",
            "",
            &fork_env,
            &lean_bin,
            "import Init\n",
            &[huge_d1.clone(), huge_d2.clone()],
            &[
                format!("theorem {huge_d1} : \"{big_str}\" = \"\" := by rfl\n"),
                format!("theorem {huge_d2} : 2 + 2 = 4 := rfl\n"),
            ],
            Some(30_000),
            &[],
        )
        .expect("huge-payload diagnose_batch must not deadlock on pipe buffer");
        assert!(!huge_diag.ok, "diagnose_batch must ALWAYS return ok=false");
        assert!(!huge_diag.timed_out, "huge-payload diagnose_batch timed out (pipe deadlock!)");
        assert_eq!(huge_diag.batch_diagnostics.len(), 2, "{huge_diag:?}");
        assert!(!huge_diag.batch_diagnostics[0].ok);
        let total_raw_err_bytes: usize = huge_diag.errors.iter().map(|e| e.len()).sum();
        assert!(
            total_raw_err_bytes > 70_000,
            "expected >70 KiB raw error payload (>140 KiB hex over pipe) to exercise >64 KiB pipe drain, got {} bytes",
            total_raw_err_bytes
        );
        assert!(huge_diag.batch_diagnostics[1].ok);
        assert!(
            !verified_shard_cache_contains_source_needle(&diag_tag),
            "huge-payload diagnose_batch must NEVER write to ZYGOTE_VERIFIED_SHARD_CACHE"
        );

        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_race_candidates_wire_max_jobs_cap_hex_roundtrip_and_worker_enforcement() {
        // Adversarial Finding 2 regression: `encode_multi_decl_zygote_req` must hex-encode the
        // `race_fork_jobs_cap` column matching `Wire.lean`, and `ZygoteWorker.lean` must parse
        // and honor `maxJobsCap? = some 1`, `some 2`, and `some 4` (even on a warm pooled worker).
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let prev_fork_jobs = std::env::var_os("TURBO_LEAN_RACE_FORK_JOBS");
        let prev_max_rss = std::env::var_os("TURBO_LEAN_MAX_TOTAL_ZYGOTE_RSS_MB");
        let prev_worker_rss = std::env::var_os("TURBO_LEAN_REPLAY_WORKER_RSS_MB");
        std::env::remove_var("TURBO_LEAN_RACE_FORK_JOBS");
        std::env::remove_var("TURBO_LEAN_MAX_TOTAL_ZYGOTE_RSS_MB");
        std::env::remove_var("TURBO_LEAN_REPLAY_WORKER_RSS_MB");

        let prefix = "import Init\n";
        let cands = vec![
            "theorem wire_cap_t : 1 + 1 = 2 := by exact Nat.add_comm 1 1\n".to_string(),
            "theorem wire_cap_t : 1 + 1 = 2 := by rfl\n".to_string(),
            "theorem wire_cap_t : 1 + 1 = 2 := by simp\n".to_string(),
            "theorem wire_cap_t : 1 + 1 = 2 := by omega\n".to_string(),
        ];

        // 1. Wire-format hex check: cap column must be even-length hex matching Wire.lean.
        for (cap, expected_hex) in [(1usize, "31"), (2usize, "32"), (4usize, "34")] {
            let (_, _, req_line) =
                encode_multi_decl_zygote_req(prefix, "race_candidates", &cands, &[], Some(cap))
                    .expect("encode race_candidates with cap");
            let mode_col = req_line.split('\t').nth(1).expect("mode column");
            let colon_parts: Vec<&str> = mode_col.split(':').collect();
            assert_eq!(colon_parts[0], "race_candidates");
            assert_eq!(
                colon_parts.len(),
                4,
                "expected race_candidates:<targets>:<stubs>:<hex_cap>, got `{mode_col}`"
            );
            assert_eq!(
                colon_parts[3], expected_hex,
                "cap {cap} must be hex-encoded as `{expected_hex}` (got `{}`)",
                colon_parts[3]
            );
        }

        // 2. Live round-trip against `ZygoteWorker.lean` proving `some 4`, `some 2`, and `some 1`
        //    are decoded and honored (including across warm worker reuse).
        let lean_bin = PathBuf::from(
            crate::lake_build::resolve_lean_bin(Path::new(".")).expect("lean binary"),
        );
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_zygote_wire_cap_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(&tmp_dir).unwrap();
        let store = TurboStore::open(Some(&tmp_dir.join("store"))).unwrap();

        for cap in [4usize, 2usize, 1usize] {
            let mut env_vars = std::collections::HashMap::new();
            env_vars.insert("TURBO_LEAN_ZYGOTE_FORK".to_string(), "1".to_string());
            env_vars.insert(
                "TURBO_LEAN_RACE_FORK_JOBS".to_string(),
                MAX_RACE_FORK_CONCURRENCY.to_string(),
            );
            let req_tuple =
                encode_multi_decl_zygote_req(prefix, "race_candidates", &cands, &[], Some(cap))
                    .expect("encode race_candidates");
            let rep = eval_with_zygote_pool_inner(
                &store,
                "leanprover/lean4:v4.36.0",
                "",
                &env_vars,
                &lean_bin,
                "",
                false,
                false,
                None,
                Some(30_000),
                Some(req_tuple),
                &[],
                &[],
                false,
                None,
            )
            .expect("live ZygoteWorker race_candidates wire round-trip");
            assert!(rep.ok, "race_candidates cap={cap} must succeed: {rep:?}");
            assert_eq!(
                rep.race_fork_jobs,
                Some(cap),
                "ZygoteWorker.lean must parse and honor hex wire cap={cap}: {rep:?}"
            );
        }

        match prev_fork_jobs {
            Some(v) => std::env::set_var("TURBO_LEAN_RACE_FORK_JOBS", v),
            None => std::env::remove_var("TURBO_LEAN_RACE_FORK_JOBS"),
        }
        match prev_max_rss {
            Some(v) => std::env::set_var("TURBO_LEAN_MAX_TOTAL_ZYGOTE_RSS_MB", v),
            None => std::env::remove_var("TURBO_LEAN_MAX_TOTAL_ZYGOTE_RSS_MB"),
        }
        match prev_worker_rss {
            Some(v) => std::env::set_var("TURBO_LEAN_REPLAY_WORKER_RSS_MB", v),
            None => std::env::remove_var("TURBO_LEAN_REPLAY_WORKER_RSS_MB"),
        }
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_p4_h4a_scc_axiom_memo_catches_mutual_inductive_cycle_all_entry_orders() -> Result<()> {
        let Some((tmp_dir, store, _env_vars, _lean_bin)) = open_test_zygote_env("h4a_scc_cycle")
        else {
            return Ok(());
        };
        let proj = tmp_dir.join("proj");
        fs::create_dir_all(proj.join("Cyc"))?;
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            proj.join("lakefile.toml"),
            concat!(
                "name = \"cyc\"\n",
                "defaultTargets = [\"Cyc\"]\n",
                "[[lean_lib]]\n",
                "name = \"Cyc\"\n",
                "globs = [\"Cyc.+\"]\n",
            ),
        )?;
        // Mutual inductive cycle where CycleA <-> CycleB and only CycleB's constructor
        // references `evilCycleAx`. Naive DFS memoization breaks when entering CycleA first
        // if CycleB's cached result is truncated by a back-edge to CycleA.
        fs::write(
            proj.join("Cyc/Bad.lean"),
            concat!(
                "axiom evilCycleAx : Type\n",
                "mutual\n",
                "  inductive CycleA : Type where\n",
                "    | base : CycleA\n",
                "    | toB : CycleB → CycleA\n",
                "  inductive CycleB : Type where\n",
                "    | toA : CycleA → evilCycleAx → CycleB\n",
                "end\n",
            ),
        )?;
        fs::write(
            proj.join("Cyc/UseA.lean"),
            "import Cyc.Bad\ndef useA (x : CycleA) : CycleA := x\n",
        )?;
        fs::write(
            proj.join("Cyc/UseB.lean"),
            "import Cyc.Bad\ndef useB (x : CycleB) : CycleB := x\n",
        )?;
        fs::write(
            proj.join("Cyc/UseRec.lean"),
            concat!(
                "import Cyc.Bad\n",
                "def depthA : CycleA → Nat\n",
                "  | .base => 0\n",
                "  | .toB b => depthB b + 1\n",
                "where\n",
                "  depthB : CycleB → Nat\n",
                "    | .toA a _ => depthA a + 1\n",
            ),
        )?;
        fs::write(
            proj.join("Cyc/Good.lean"),
            concat!(
                "mutual\n",
                "  inductive GoodA : Type where\n",
                "    | base : GoodA\n",
                "    | toB : GoodB → GoodA\n",
                "  inductive GoodB : Type where\n",
                "    | toA : GoodA → Nat → GoodB\n",
                "end\n",
                "def goodDepthA : GoodA → Nat\n",
                "  | .base => 0\n",
                "  | .toB (.toA a _) => goodDepthA a + 1\n",
            ),
        )?;

        let cfg = crate::module_builder::resolve_project_config(&proj)?;
        let env = build_auditor_bootstrap_env(&cfg);
        let ld = env.get("LD_LIBRARY_PATH").cloned().unwrap_or_default();
        let (lean_path_env, _) = crate::module_builder::build_lean_search_path(&cfg, false);
        let out_dir = proj.join(".lake/build/lib/lean/Cyc");
        fs::create_dir_all(&out_dir)?;

        for m in ["Bad", "UseA", "UseB", "UseRec", "Good"] {
            let st = std::process::Command::new(&cfg.lean_bin)
                .current_dir(&proj)
                .env("LEAN_PATH", &lean_path_env)
                .env("LD_LIBRARY_PATH", &ld)
                .args(["-R", "."])
                .arg(proj.join(format!("Cyc/{m}.lean")))
                .arg("-o")
                .arg(out_dir.join(format!("{m}.olean")))
                .status()?;
            anyhow::ensure!(st.success(), "compiling Cyc.{m} must succeed");
        }

        // Good mutual inductive + recursion must pass audit cleanly.
        audit_compiled_modules_with_zygote(
            &store,
            &cfg,
            &["Cyc.Good".to_string()],
            &lean_path_env,
            &[],
            false,
        )?;

        // Every entry order into the mutual inductive cycle must catch `evilCycleAx`.
        for batch in [
            vec!["Cyc.UseA".to_string()],
            vec!["Cyc.UseB".to_string()],
            vec!["Cyc.UseRec".to_string()],
            vec![
                "Cyc.UseA".to_string(),
                "Cyc.UseB".to_string(),
                "Cyc.UseRec".to_string(),
            ],
            vec![
                "Cyc.UseB".to_string(),
                "Cyc.UseA".to_string(),
                "Cyc.UseRec".to_string(),
            ],
        ] {
            let err = audit_compiled_modules_with_zygote(
                &store,
                &cfg,
                &batch,
                &lean_path_env,
                &[],
                false,
            )
            .expect_err(&format!(
                "audit of {:?} must reject mutual inductive cycle referencing evilCycleAx",
                batch
            ));
            let msg = format!("{err:#}");
            assert!(
                msg.contains("evilCycleAx"),
                "audit error for {:?} must name evilCycleAx, got: {msg}",
                batch
            );
        }

        let _ = fs::remove_dir_all(&tmp_dir);
        Ok(())
    }

    #[test]
    fn test_p4_h4a_tarjan_memo_differential_equivalence_vs_lean_collect_axioms() -> Result<()> {
        let Some((tmp_dir, _store, _env_vars, lean_bin)) = open_test_zygote_env("h4a_diff_equiv")
        else {
            return Ok(());
        };
        let src_dir = tmp_dir.join("src");
        let build_dir = tmp_dir.join("build");
        fs::create_dir_all(&src_dir)?;
        fs::create_dir_all(&build_dir)?;

        // Write embedded ZygoteWorker modules up through KernelAudit and compile them.
        let kernel_audit_end = worker::ZYGOTE_EMBEDDED_MODULES
            .iter()
            .position(|m| m.module == "TurboLean.ZygoteWorker.KernelAudit")
            .expect("KernelAudit in ZYGOTE_EMBEDDED_MODULES")
            + 1;
        let subset = &worker::ZYGOTE_EMBEDDED_MODULES[..kernel_audit_end];
        let written = worker::write_zygote_scratch_sources(&src_dir, subset, "diff")?;
        let lean_path = format!(
            "{}:{}",
            build_dir.display(),
            lean_bin
                .parent()
                .and_then(|p| p.parent())
                .map(|p| p.join("lib/lean").display().to_string())
                .unwrap_or_default()
        );
        for (m, src_p) in subset.iter().zip(written.iter()) {
            let rel_olean = format!("{}.olean", m.module.replace('.', "/"));
            let out_olean = build_dir.join(&rel_olean);
            if let Some(p) = out_olean.parent() {
                fs::create_dir_all(p)?;
            }
            let out = std::process::Command::new(&lean_bin)
                .env("LEAN_PATH", &lean_path)
                .arg("-R")
                .arg(&src_dir)
                .arg(src_p)
                .arg("-o")
                .arg(&out_olean)
                .output()?;
            anyhow::ensure!(
                out.status.success(),
                "compile {}: {} {}",
                m.module,
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
        }

        // Compile a multi-module fixture exercising standard axioms, custom axioms,
        // mutual inductive cycles, WF recursion, structural recursion, and partial defs.
        let fix_dir = tmp_dir.join("fix");
        fs::create_dir_all(&fix_dir)?;
        fs::write(
            fix_dir.join("DiffBase.lean"),
            concat!(
                "axiom axAlpha : Prop\n",
                "axiom axBeta : Type\n",
                "theorem useChoice : Exists (fun n : Nat => n = 0) := by\n",
                "  have h := Classical.em axAlpha\n",
                "  exact ⟨0, rfl⟩\n",
                "def useBeta (b : axBeta) : axBeta := b\n",
            ),
        )?;
        fs::write(
            fix_dir.join("DiffCycle.lean"),
            concat!(
                "import DiffBase\n",
                "axiom axCycle : Type\n",
                "mutual\n",
                "  inductive MCycA : Type where\n",
                "    | nil : MCycA\n",
                "    | step : MCycB → MCycA\n",
                "  inductive MCycB : Type where\n",
                "    | back : MCycA → axCycle → MCycB\n",
                "end\n",
                "def touchA (x : MCycA) : MCycA := x\n",
                "def touchB (x : MCycB) : MCycB := x\n",
                "def wfLoop (n : Nat) : Nat :=\n",
                "  if h : n = 0 then 0 else wfLoop (n / 2) + 1\n",
                "termination_by n\n",
                "decreasing_by omega\n",
                "partial def partLoop (n : Nat) : Nat := if n == 0 then 0 else partLoop (n - 1)\n",
            ),
        )?;
        for m in ["DiffBase", "DiffCycle"] {
            let out = std::process::Command::new(&lean_bin)
                .env("LEAN_PATH", &lean_path)
                .arg("-R")
                .arg(&fix_dir)
                .arg(fix_dir.join(format!("{m}.lean")))
                .arg("-o")
                .arg(build_dir.join(format!("{m}.olean")))
                .output()?;
            anyhow::ensure!(
                out.status.success(),
                "compile fixture {m}: {} {}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
        }

        let driver = tmp_dir.join("DiffDriver.lean");
        fs::write(
            &driver,
            concat!(
                "import Lean\n",
                "import TurboLean.ZygoteWorker.KernelAudit\n",
                "open Lean TurboLean.ZygoteWorker\n",
                "def sortDedup (xs : Array Name) : Array Name := Id.run do\n",
                "  let mut s : Std.HashSet Name := {}\n",
                "  for x in xs do s := s.insert x\n",
                "  return (s.fold (init := #[]) (·.push ·)).qsort Name.lt\n",
                "def main : IO Unit := do\n",
                "  initSearchPath (← findSysroot)\n",
                "  let env ← importModules #[{ module := `DiffCycle }] {} 0\n",
                "  let mut roots : Array Name := #[]\n",
                "  for modName in #[`DiffBase, `DiffCycle] do\n",
                "    let some idx := env.getModuleIdx? modName | throw (IO.userError s!\"missing {modName}\")\n",
                "    let mdata := env.header.moduleData[idx.toNat]!\n",
                "    for c in mdata.constants do\n",
                "      roots := roots.push c.name\n",
                "  -- Include Init sample roots to test deep transitive DAGs too.\n",
                "  for n in #[`Nat.add_comm, `List.length_append, `Classical.propDecidable, `Quot.ind] do\n",
                "    if env.contains n then roots := roots.push n\n",
                "  let fwdMemo := collectImportedAxiomsTarjan env {} roots\n",
                "  let revMemo := collectImportedAxiomsTarjan env {} roots.reverse\n",
                "  let ioMemoRef ← IO.mkRef ({} : ImportedAxiomMemo)\n",
                "  let mut checked : Nat := 0\n",
                "  for r in roots do\n",
                "    let refAxs := sortDedup (Id.run ((Lean.collectAxioms r : ReaderT Environment Id (Array Name)).run env))\n",
                "    let fwdAxs := sortDedup (fwdMemo[r]?.getD #[])\n",
                "    let revAxs := sortDedup (revMemo[r]?.getD #[])\n",
                "    let ioAxs := sortDedup (← collectDeclAxiomsIO {} env r (fun _ => false) none (some ioMemoRef))\n",
                "    if fwdAxs != refAxs then\n",
                "      throw (IO.userError s!\"fwd mismatch on {r}: got {fwdAxs} vs ref {refAxs}\")\n",
                "    if revAxs != refAxs then\n",
                "      throw (IO.userError s!\"rev mismatch on {r}: got {revAxs} vs ref {refAxs}\")\n",
                "    if ioAxs != refAxs then\n",
                "      throw (IO.userError s!\"ioMemo mismatch on {r}: got {ioAxs} vs ref {refAxs}\")\n",
                "    checked := checked + 1\n",
                "  -- Explicitly assert every cycle member carries axCycle regardless of entry order.\n",
                "  for cycN in #[`MCycA, `MCycB, `MCycA.step, `MCycB.back, `touchA, `touchB] do\n",
                "    let axs := fwdMemo[cycN]?.getD #[]\n",
                "    if !axs.contains `axCycle then\n",
                "      throw (IO.userError s!\"cycle member {cycN} missing axCycle: {axs}\")\n",
                "    let rAxs := revMemo[cycN]?.getD #[]\n",
                "    if !rAxs.contains `axCycle then\n",
                "      throw (IO.userError s!\"rev cycle member {cycN} missing axCycle: {rAxs}\")\n",
                "  IO.println s!\"DIFF_OK:{checked}\"\n",
            ),
        )?;
        let run_out = std::process::Command::new(&lean_bin)
            .env("LEAN_PATH", &lean_path)
            .arg("--run")
            .arg(&driver)
            .output()?;
        let stdout = String::from_utf8_lossy(&run_out.stdout);
        let stderr = String::from_utf8_lossy(&run_out.stderr);
        anyhow::ensure!(
            run_out.status.success() && stdout.contains("DIFF_OK:"),
            "H4a differential equivalence test failed:\nstdout: {stdout}\nstderr: {stderr}"
        );

        let _ = fs::remove_dir_all(&tmp_dir);
        Ok(())
    }

    #[test]
    fn test_p4_h4c_derive_lean_sysroot_strictly_from_lean_bin() {
        let lean_bin = PathBuf::from(
            crate::lake_build::resolve_lean_bin(Path::new(".")).expect("lean binary"),
        );
        // Set a bogus ambient LEAN_SYSROOT and prove derive_lean_sysroot_from_bin ignores it.
        // Lock order: env_test_lock first, then BWRAP_TEST_ENV_LOCK, like every other
        // dual-lock site; `EnvVarGuard` restores the prior value on every exit path, a
        // failed assert included, and the block keeps the restore ahead of the asserts.
        let derived = {
            let _env_guard = crate::pack::tests::env_test_lock()
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            let _sysroot_guard =
                EnvVarGuard::set("LEAN_SYSROOT", "/nonexistent/ambient/poison/sysroot");
            derive_lean_sysroot_from_bin(&lean_bin)
        };
        let sysroot = derived.expect("valid toolchain lean_bin must yield sysroot");
        assert!(sysroot.is_absolute());
        assert_ne!(sysroot, Path::new("/"));
        assert!(sysroot.join("lib/lean").is_dir());
        assert_ne!(
            sysroot,
            PathBuf::from("/nonexistent/ambient/poison/sysroot"),
            "derive_lean_sysroot_from_bin must never read ambient LEAN_SYSROOT"
        );
        // Non-existent or non-toolchain binary must return None (fail-closed).
        assert!(derive_lean_sysroot_from_bin(Path::new("/nonexistent/bin/lean")).is_none());
        assert!(derive_lean_sysroot_from_bin(Path::new("/bin/sh")).is_none());
    }

    #[test]
    fn test_zygote_worker_ctor_field_info_spilled_shim_guard() -> Result<()> {
        let src = super::worker::ZYGOTE_WORKER_LEAN_SRC;
        let shim_start = src
            .find("local elab \"#emit_zygote_toolchain_shims\"")
            .expect("shim elaborator must exist in ZygoteWorker.lean");
        let shim_end = src
            .find("#emit_zygote_toolchain_shims\n")
            .expect("shim invocation must exist in ZygoteWorker.lean");
        assert!(shim_start < shim_end);
        let shim_body = &src[shim_start..shim_end];
        let rest_body = &src[shim_end..];
        assert!(
            shim_body.contains("env.contains `Lean.Compiler.LCNF.CtorFieldInfo.spilled"),
            "formatCtorFieldInfo must guard CtorFieldInfo.spilled via env.contains inside #emit_zygote_toolchain_shims"
        );
        assert!(
            shim_body.contains("| .spilled depth i ty =>"),
            "v4.36+ branch of formatCtorFieldInfo must preserve .spilled hashing"
        );
        assert!(
            !rest_body.contains(".spilled"),
            "no unguarded .spilled reference may appear outside #emit_zygote_toolchain_shims"
        );
        // Verify real compilation of the embedded ZygoteWorker modules on every installed
        // stack toolchain (v4.36.0, plus pre-v4.36 toolchains v4.35.0 / v4.31.0 when present).
        let current_lean = PathBuf::from(
            crate::lake_build::resolve_lean_bin(Path::new(".")).expect("active lean binary"),
        );
        let mut toolchains_to_check: Vec<(&str, PathBuf)> = vec![("active", current_lean.clone())];
        if let Some(toolchains_dir) = current_lean
            .parent()
            .and_then(|p| p.parent())
            .and_then(|p| p.parent())
        {
            for ver in ["v4.35.0", "v4.31.0"] {
                let candidate = toolchains_dir
                    .join(format!("leanprover--lean4---{ver}"))
                    .join("bin/lean");
                if candidate.is_file() && candidate != current_lean {
                    toolchains_to_check.push((ver, candidate));
                }
            }
        }
        let tmp_root = std::env::temp_dir().join(format!(
            "turbo_lean_zygote_multi_tc_{}",
            crate::pack::next_tmp_id()
        ));
        let empty_env = std::collections::HashMap::new();
        for (label, lean_bin) in &toolchains_to_check {
            let store_dir = tmp_root.join(label);
            fs::create_dir_all(&store_dir)?;
            let bin = ensure_zygote_binary_at(&store_dir, lean_bin, &empty_env)
                .with_context(|| format!("ZygoteWorker must compile cleanly on toolchain {label} ({})", lean_bin.display()))?;
            assert!(bin.is_file(), "compiled zygote binary missing for {label}");
        }
        let _ = fs::remove_dir_all(&tmp_root);
        Ok(())
    }

    /// C04-11 fixture: a canonical file directory and a private store beside it, with the store's
    /// digest-index key, for the persistent index through its crate-visible functions only.
    struct StatIdentityFixture {
        dir: PathBuf,
        store: PathBuf,
        key: [u8; 32],
    }

    impl StatIdentityFixture {
        fn new(tag: &str) -> Self {
            let base = std::env::temp_dir().join(format!("turbo_c04_11_{tag}_{}_{}", std::process::id(), next_tmp_id()));
            let (dir, store) = (base.join("files"), base.join("store"));
            fs::create_dir_all(&dir).unwrap();
            fs::create_dir_all(&store).unwrap();
            let dir = fs::canonicalize(dir).unwrap();
            let key = TurboStore::open_for_file_digest_index(&store)
                .unwrap()
                .file_digest_index_key(std::slice::from_ref(&dir))
                .expect("a private temp store has a digest index key");
            Self { dir, store, key }
        }
        /// A daemon restart: empty process memo and index state, same store.
        fn restart(&self) {
            forget_process_state_for_test(&self.store, &self.dir);
        }
        fn session(&self) -> DigestIndexSession {
            DigestIndexSession::begin_at(&self.store, std::slice::from_ref(&self.dir))
        }
        /// Installs, with a valid MAC, a row claiming `sig` and the digest of `claimed` for `path`.
        fn install(&self, path: &Path, sig: &OleanFileStatSig, claimed: &[u8]) {
            use std::os::unix::ffi::OsStrExt;
            let ns = |s: i64, n: i64| s * 1_000_000_000 + n;
            let row = crate::db::FileDigestIndexRow {
                path: path.as_os_str().as_bytes().to_vec(),
                dev: sig.dev,
                ino: sig.ino,
                size: sig.size,
                mtime_ns: ns(sig.mtime_sec, sig.mtime_nsec),
                ctime_ns: ns(sig.ctime_sec, sig.ctime_nsec),
                blake3: *blake3::hash(claimed).as_bytes(),
                imports: None,
            };
            let store = TurboStore::open_for_file_digest_index(&self.store).unwrap();
            assert_eq!(store.install_file_digest_index_rows(&self.key, &[row]).unwrap(), 1);
        }
    }

    impl Drop for StatIdentityFixture {
        fn drop(&mut self) {
            self.restart();
            let _ = fs::remove_dir_all(self.dir.parent().unwrap());
        }
    }

    /// C04-11: the trust window is required again at lookup, against the clock of the lookup. A
    /// MAC-valid row whose stat tuple equals the file's (here claiming other bytes) is a miss
    /// while the file's `ctime` is recent, and is served without reading once the `ctime` aged
    /// past the window: stat identity, not the bytes, is what a row binds.
    #[cfg(unix)]
    #[test]
    fn digest_index_stat_identity_requires_the_trust_window_at_lookup() {
        let fx = StatIdentityFixture::new("window");
        let file = fx.dir.join("a.bin");
        // Retried: a stall longer than the window between write and read ages the `ctime` and
        // legitimately makes the row trusted, so only a proven-recent lookup is asserted on.
        let mut recent = None;
        for _ in 0..5 {
            fx.restart();
            let _ = fs::remove_file(&file);
            fs::write(&file, b"real-bytes").unwrap();
            let sig = OleanFileStatSig::from_meta(&fs::metadata(&file).unwrap());
            fx.install(&file, &sig, b"claimed-bytes");
            let _s = fx.session();
            let r = read_file_digest_opts(&file, false).unwrap().unwrap();
            if wall_clock_ns() - r.sig.ctime_ns() < STAT_TRUST_WINDOW_NS {
                assert_eq!(r.sig, sig);
                recent = Some(r.hash);
                break;
            }
        }
        let hash = recent.expect("host too loaded to observe a recent ctime");
        assert_eq!(hash, blake3::hash(b"real-bytes").to_hex().to_string(), "a recent ctime must miss the row");
        std::thread::sleep(std::time::Duration::from_millis(2_100));
        fx.restart();
        let _s = fx.session();
        let r = read_file_digest_opts(&file, false).unwrap().unwrap();
        assert_eq!(r.hash, blake3::hash(b"claimed-bytes").to_hex().to_string(), "aged, the stat-identical row is served");
    }

    /// C04-11: rows are judged against the lookup's clock, whatever their MAC: a row (and fresh
    /// `fstat`) whose `ctime` is in the future, as after a backward clock step, or inside the
    /// window misses; the same row with an old `ctime` hits. Honest rows are written only with a
    /// `ctime` older than their write time.
    #[cfg(unix)]
    #[test]
    fn digest_index_rows_with_future_or_recent_ctime_never_hit_and_are_never_written() {
        let fx = StatIdentityFixture::new("future");
        let path = fx.dir.join("b.bin");
        fs::write(&path, b"bytes").unwrap();
        let opened = fs::File::open(&path).unwrap();
        let real = OleanFileStatSig::from_meta(&opened.metadata().unwrap());
        let now_s = (wall_clock_ns() / 1_000_000_000) as i64;
        let at = |ctime_sec: i64| OleanFileStatSig { ctime_sec, ctime_nsec: 1, ..real };
        let key = (path.clone(), real.dev, real.ino);
        for (what, ctime_sec, hits) in [("future", now_s + 3_600, false), ("recent", now_s, false), ("old", now_s - 3_600, true)] {
            let sig = at(ctime_sec);
            fx.install(&path, &sig, what.as_bytes());
            fx.restart();
            let _s = fx.session();
            let hit = persisted_digest_lookup(&key, &sig, false, &opened);
            assert_eq!(hit.is_some(), hits, "{what} ctime");
            if let Some(h) = hit {
                assert_eq!(h.hash, blake3::hash(what.as_bytes()));
            }
        }
        // The record path: an aged observation's row has a `ctime` older than its write time.
        std::thread::sleep(std::time::Duration::from_millis(2_100));
        let db = || rusqlite::Connection::open(fx.store.join("state.db")).unwrap();
        db().execute("DELETE FROM file_digest_index", []).unwrap();
        fx.restart();
        {
            let _s = fx.session();
            read_file_digest_opts(&path, false).unwrap().unwrap();
        }
        let (ctime_ns, seen_at): (i64, i64) = db()
            .query_row("SELECT ctime_ns, seen_at FROM file_digest_index", [], |r| Ok((r.get(0)?, r.get(1)?)))
            .unwrap();
        assert_eq!(i128::from(ctime_ns), real.ctime_ns());
        assert!(i128::from(ctime_ns) + STAT_TRUST_WINDOW_NS < i128::from(seen_at + 1) * 1_000_000_000);
    }

/// C05 selection extraction: `SnapshotRecordPlan`, moved out of the unhashed native build
/// scheduler into a hashed item, selects exactly as before, gate by gate: a kernel-audit build,
/// a trusted project, never a hygiene negative control, only the halves the snapshot authority
/// asks for, grouped by snapshot. `record` writes nothing outside a kernel-audit build.
#[test]
fn snapshot_record_plan_selects_only_flagged_trusted_kernel_audited_modules() -> Result<()> {
    let _env_guard = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
    let key = crate::splitter::HYGIENE_NEGATIVE_CONTROL_MODULES_ENV;
    let saved = std::env::var_os(key);
    std::env::set_var(key, "Neg.*");
    let snap = |digest: &str| {
        std::sync::Arc::new(ClosureSnapshot {
            lean_path: String::new(),
            toolchain_lib: None,
            digest: digest.to_string(),
            complete: true,
            entries: Default::default(),
            taken_at_ns: 0,
            fences: Default::default(),
            materialized: None,
            materialize_changed: false,
            materialize_error: None,
            materialize_io_error: None,
            live_links_lease: None,
        })
    };
    let (a, b) = (snap("a"), snap("b"));
    let (pa, pb) = (std::sync::Arc::as_ptr(&a) as usize, std::sync::Arc::as_ptr(&b) as usize);
    let s = |v: &[&str]| v.iter().map(|m| m.to_string()).collect::<Vec<_>>();
    let mut plan = SnapshotRecordPlan::default();
    // Each gate, closed alone, selects nothing.
    plan.accept(false, false, "M.NoKernelAudit", &SnapshotAuthority::for_test(&a, true, true));
    plan.accept(true, true, "M.Untrusted", &SnapshotAuthority::for_test(&a, true, true));
    plan.accept(true, false, "Neg.Control", &SnapshotAuthority::for_test(&a, true, true));
    plan.accept(true, false, "M.NoFlags", &SnapshotAuthority::for_test(&a, false, false));
    assert!(plan.is_empty(), "{:?}", plan.selected());
    // Open gates: only the flagged halves, grouped by snapshot in first-seen order.
    plan.accept(true, false, "M.Replay", &SnapshotAuthority::for_test(&a, true, false));
    plan.accept(true, false, "M.Audit", &SnapshotAuthority::for_test(&b, false, true));
    plan.accept(true, false, "M.Both", &SnapshotAuthority::for_test(&a, true, true));
    assert_eq!(
        plan.selected(),
        [(pa, s(&["M.Replay", "M.Both"]), s(&["M.Both"])), (pb, s(&[]), s(&["M.Audit"]))]
    );
    // Outside a kernel-audit build `record` writes nothing (and touches no snapshot).
    let dir = std::env::temp_dir().join(format!("turbo_lean_c05_record_plan_{}", next_tmp_id()));
    let store = TurboStore::open(Some(&dir))?;
    let cfg = super::dispatch::build_synthetic_project_config(
        Path::new("/nonexistent-wt"),
        "leanprover/lean4:v4.0.0",
        Path::new("/nonexistent/bin/lean"),
        &[],
    );
    plan.record(false, &store, &cfg, "")?;
    let rows: i64 = store.conn.query_row(
        "SELECT (SELECT COUNT(*) FROM kernel_replayed_oleans_auth) + (SELECT COUNT(*) FROM kernel_audited_oleans_auth)",
        [],
        |r| r.get(0),
    )?;
    assert_eq!(rows, 0);
    match saved {
        Some(v) => std::env::set_var(key, v),
        None => std::env::remove_var(key),
    }
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
