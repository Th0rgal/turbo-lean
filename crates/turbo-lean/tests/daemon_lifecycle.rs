//! Real CLI/Lean lifecycle tests. Each fixture has a private HOME, CAS, and shm namespace.
#![cfg(target_os = "linux")]

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

const BIN: &str = env!("CARGO_BIN_EXE_turbo-lean");
// Each server prewarms real Lean environments. Bound peak memory on shared/CI machines.
static LIFECYCLE_TEST_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

// Direct writes keep acceptance evidence visible in the default CI test logs.
fn evidence(message: String) {
    writeln!(std::io::stdout().lock(), "{message}").unwrap();
}

fn wait_until(
    child: &mut std::process::Child,
    deadline: Instant,
) -> std::io::Result<std::process::ExitStatus> {
    loop {
        if let Some(status) = child.try_wait()? {
            return Ok(status);
        }
        if Instant::now() >= deadline {
            return Err(std::io::Error::new(
                std::io::ErrorKind::TimedOut,
                "child deadline exceeded",
            ));
        }
        std::thread::sleep(Duration::from_millis(20));
    }
}

fn wait_child(
    child: &mut std::process::Child,
    timeout: Duration,
) -> std::io::Result<std::process::ExitStatus> {
    let result = wait_until(child, Instant::now() + timeout);
    if result.is_err() {
        let _ = child.kill();
        // Reaping is bounded too: a broken kernel/child must not hang panic cleanup.
        let _ = wait_until(child, Instant::now() + Duration::from_secs(2));
    }
    result
}

struct ChildGuard(std::process::Child);
impl Drop for ChildGuard {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = wait_child(&mut self.0, Duration::from_secs(2));
    }
}

/// Replace the cached worker binary `path` with `script` (a new inode, never the shared one)
/// and seal it the way a real build does, so turbo-lean runs it instead of rebuilding.
fn install_worker_shim(path: &Path, script: &str) {
    use std::os::unix::fs::PermissionsExt;
    let tmp = path.with_extension("shim_tmp");
    fs::write(&tmp, script).unwrap();
    fs::set_permissions(&tmp, fs::Permissions::from_mode(0o700)).unwrap();
    fs::rename(&tmp, path).unwrap();
    let mut seal = path.as_os_str().to_os_string();
    seal.push(".blake3");
    fs::write(&seal, blake3::hash(script.as_bytes()).to_hex().as_str()).unwrap();
    fs::set_permissions(&seal, fs::Permissions::from_mode(0o600)).unwrap();
}

/// `cmd` run under `umask <mask>` (through `sh`), with the same environment and directory.
fn with_umask(cmd: &Command, mask: &str) -> Command {
    let mut wrapped = Command::new("sh");
    wrapped
        .arg("-c")
        .arg(format!("umask {mask}; exec \"$0\" \"$@\""))
        .arg(cmd.get_program())
        .args(cmd.get_args());
    for (key, value) in cmd.get_envs() {
        match value {
            Some(value) => wrapped.env(key, value),
            None => wrapped.env_remove(key),
        };
    }
    if let Some(dir) = cmd.get_current_dir() {
        wrapped.current_dir(dir);
    }
    wrapped
}

/// A cached worker binary (`turbo_zygote_<key>`, not its seal or a renamed copy).
fn is_worker_bin(name: &str) -> bool {
    name.starts_with("turbo_zygote_") && !name.contains('.')
}

#[test]
fn child_wait_deadline_kills_and_reaps() {
    let mut child = ChildGuard(Command::new("sleep").arg("30").spawn().unwrap());
    let start = Instant::now();
    let err = wait_child(&mut child.0, Duration::from_millis(50)).unwrap_err();
    assert_eq!(err.kind(), std::io::ErrorKind::TimedOut);
    assert!(child.0.try_wait().unwrap().is_some());
    assert!(start.elapsed() < Duration::from_secs(1));
}

struct Fixture {
    root: PathBuf,
    staging: PathBuf,
}

impl Fixture {
    fn new() -> Self {
        let tag = format!(
            "{}-{}",
            std::process::id(),
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        );
        let root = std::env::temp_dir().join(format!("turbo-lifecycle-{tag}"));
        let staging = Path::new("/dev/shm").join(format!("turbo-lifecycle-{tag}"));
        fs::create_dir_all(root.join("home")).unwrap();
        fs::create_dir_all(&staging).unwrap();
        // Private whatever the umask: turbo-lean refuses a group/other-writable staging dir.
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&staging, fs::Permissions::from_mode(0o700)).unwrap();
        }
        fs::write(root.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            root.join("lakefile.toml"),
            "name = \"lifecycle\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        fs::write(
            root.join("Quick.lean"),
            "import Lean\ntheorem quick : True := by trivial\n",
        )
        .unwrap();
        Self { root, staging }
    }

    fn command(&self) -> Command {
        let mut cmd = Command::new(BIN);
        cmd.current_dir(&self.root)
            .env("HOME", self.root.join("home"))
            .env("TURBO_LEAN_HOME", self.root.join("cas"))
            .env("TURBO_LEAN_STAGING_DIR", &self.staging)
            .env("TURBO_LEAN_TELEMETRY", "off")
            .env("LEAN_NATIVE_TELEMETRY", "off")
            .env("LEAN_NUM_THREADS", "4")
            .env_remove("TURBO_LEAN_NO_DAEMON")
            .env_remove("TURBO_LEAN_DAEMON")
            .env_remove("TURBO_LEAN_DAEMON_STATE_FILE")
            .env_remove("TURBO_LEAN_DAEMON_IDLE_SECS")
            .env_remove("TURBO_LEAN_TIMEOUT_MS");
        // HOME is deliberately temporary, but Lean must use the installed toolchain.
        let elan = std::env::var_os("ELAN_HOME")
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from(std::env::var_os("HOME").unwrap()).join(".elan"));
        cmd.env("ELAN_HOME", elan);
        cmd
    }

    fn run(&self, mut cmd: Command) -> Output {
        let log = self.root.join("command.log");
        let file = fs::File::create(&log).unwrap();
        cmd.stdout(file.try_clone().unwrap()).stderr(file);
        let mut child = ChildGuard(cmd.spawn().unwrap());
        let status = wait_child(&mut child.0, Duration::from_secs(120))
            .unwrap_or_else(|e| panic!("CLI deadline: {e}: {}", fs::read_to_string(&log).unwrap()));
        Output {
            status,
            stdout: fs::read(&log).unwrap(),
            stderr: Vec::new(),
        }
    }

    fn check(&self, name: &str) -> Command {
        let mut cmd = self.command();
        cmd.args(["check", name, "--project-dir", ".", "--json"]);
        cmd
    }

    fn warm(&self) {
        let out = self.run(self.check("Quick.lean"));
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stdout)
        );
        self.wait_for(Duration::from_secs(10), || self.pids().len() >= 2);
    }

    fn pids(&self) -> Vec<u32> {
        let marker = format!("TURBO_LEAN_STAGING_DIR={}", self.staging.display());
        fs::read_dir("/proc")
            .unwrap()
            .flatten()
            .filter_map(|e| {
                let pid = e.file_name().to_str()?.parse::<u32>().ok()?;
                let env = fs::read(e.path().join("environ")).ok()?;
                if !env.split(|b| *b == 0).any(|v| {
                    v == marker.as_bytes() || v.starts_with(format!("{marker}-oneshot-").as_bytes())
                }) {
                    return None;
                }
                let exe = fs::read_link(e.path().join("exe")).ok()?;
                let name = exe.file_name()?.to_str()?;
                (name.starts_with("turbo_zygote_")
                    || name == "turbo-zygote"
                    || name == "turbo-lean"
                    || name == "lean")
                    .then_some(pid)
            })
            .collect()
    }

    fn one_shot_dirs(&self) -> Vec<PathBuf> {
        let prefix = format!(
            "{}-oneshot-",
            self.staging.file_name().unwrap().to_string_lossy()
        );
        fs::read_dir(self.staging.parent().unwrap())
            .unwrap()
            .flatten()
            .filter(|entry| entry.file_name().to_string_lossy().starts_with(&prefix))
            .map(|entry| entry.path())
            .collect()
    }

    fn wait_for(&self, timeout: Duration, condition: impl Fn() -> bool) {
        let start = Instant::now();
        while !condition() {
            assert!(
                start.elapsed() < timeout,
                "lifecycle deadline exceeded; pids={:?}, staging={}",
                self.pids(),
                self.staging.display()
            );
            std::thread::sleep(Duration::from_millis(50));
        }
    }

    fn stop(&self) {
        let mut cmd = self.command();
        cmd.args(["daemon", "stop"]);
        let out = self.run(cmd);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stdout)
        );
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        // Scope is always explicit, including on assertion failure.
        if let Ok(child) = self
            .command()
            .args(["daemon", "stop"])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
        {
            let mut child = ChildGuard(child);
            let _ = wait_child(&mut child.0, Duration::from_secs(10));
        }
        for dir in self.one_shot_dirs() {
            let _ = fs::remove_dir_all(dir);
        }
        let _ = fs::remove_dir_all(&self.root);
        let _ = fs::remove_dir_all(&self.staging);
    }
}

#[test]
fn check_no_daemon_leaves_no_processes_or_staging() {
    let _serial = LIFECYCLE_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let f = Fixture::new();
    for flag in [true, false] {
        let name = if flag { "quick_flag" } else { "quick_env" };
        fs::write(
            f.root.join("Quick.lean"),
            format!("import Lean\ntheorem {name} : True := by trivial\n"),
        )
        .unwrap();
        let mut cmd = f.check("Quick.lean");
        cmd.args(["--decl", name]);
        if flag {
            cmd.arg("--no-daemon");
        } else {
            cmd.env("TURBO_LEAN_NO_DAEMON", "1");
        }
        let out = f.run(cmd);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stdout)
        );
        f.wait_for(Duration::from_secs(3), || f.pids().is_empty());
        assert_eq!(fs::read_dir(&f.staging).unwrap().count(), 0);
        assert!(
            f.one_shot_dirs().is_empty(),
            "private sibling staging leaked: {:?}",
            f.one_shot_dirs()
        );
        evidence(format!(
            "no-daemon (flag={flag}): 0 PIDs, 0 staging entries"
        ));
    }
    // Expiring an existing daemon must not remove a concurrent one-shot's files.
    fs::write(
        f.root.join("turbo-lean.toml"),
        "[zygote]\nidle_ttl_secs = 1\n",
    )
    .unwrap();
    fs::write(
        f.root.join("Quick.lean"),
        "import Lean\ntheorem warm_after_oneshot : True := by trivial\n",
    )
    .unwrap();
    f.warm();
    fs::write(f.root.join("OneShot.lean"), "#eval IO.sleep 2000\n").unwrap();
    let mut cmd = f.command();
    cmd.args([
        "eval",
        "OneShot.lean",
        "--project-dir",
        ".",
        "--no-daemon",
        "--timeout-ms",
        "15000",
    ]);
    let out = f.run(cmd);
    assert!(
        out.status.success(),
        "daemon TTL removed one-shot staging: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    f.wait_for(Duration::from_secs(5), || f.pids().is_empty());
    assert!(!f.staging.exists());
    assert!(
        f.one_shot_dirs().is_empty(),
        "private sibling staging leaked: {:?}",
        f.one_shot_dirs()
    );
    evidence("one-shot survived peer daemon TTL: 0 PIDs and private staging removed".to_string());
}

#[test]
fn daemon_stop_removes_workers_and_staging_in_its_namespace() {
    let _serial = LIFECYCLE_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let f = Fixture::new();
    let peer = Fixture::new();
    f.warm();
    peer.warm();
    let peer_pids = peer.pids();
    fs::write(f.staging.join("owned-staging"), "staging").unwrap();
    f.stop();
    f.wait_for(Duration::from_secs(3), || f.pids().is_empty());
    assert!(!f.staging.exists());
    assert_eq!(peer.pids(), peer_pids, "stop killed another namespace");
    f.stop(); // idempotent
    evidence("daemon stop: 0 PIDs, staging removed, peer namespace survived".to_string());
}

#[test]
fn idle_ttl_exits_and_cleans_staging() {
    let _serial = LIFECYCLE_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let f = Fixture::new();
    fs::write(
        f.root.join("turbo-lean.toml"),
        "[zygote]\nidle_ttl_secs = 5\n",
    )
    .unwrap();
    f.warm();
    fs::write(f.root.join("Active.lean"), "#eval IO.sleep 6000\n").unwrap();
    let mut cmd = f.command();
    cmd.args([
        "eval",
        "Active.lean",
        "--project-dir",
        ".",
        "--timeout-ms",
        "15000",
    ]);
    let out = f.run(cmd);
    assert!(
        out.status.success(),
        "idle TTL interrupted an active request: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    assert!(!f.pids().is_empty());
    let start = Instant::now();
    f.wait_for(Duration::from_secs(15), || {
        f.pids().is_empty() && !f.staging.exists()
    });
    evidence(format!(
        "idle_ttl_secs=5: 0 PIDs and staging removed in {:?}",
        start.elapsed()
    ));
}

#[test]
fn check_timeout_reaches_existing_daemon_without_restart() {
    let _serial = LIFECYCLE_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let f = Fixture::new();
    fs::write(
        f.root.join("turbo-lean.toml"),
        "[zygote]\ntimeout_secs = 60\n",
    )
    .unwrap();
    f.warm();
    let server_pids: Vec<_> = f
        .pids()
        .into_iter()
        .filter(|pid| {
            fs::read_link(format!("/proc/{pid}/exe"))
                .unwrap()
                .file_name()
                .unwrap()
                == "turbo-lean"
        })
        .collect();
    assert_eq!(server_pids.len(), 1);
    // A closed decidable theorem whose reduction exceeds the one-second deadline.
    for decl in [false, true] {
        let name = if decl { "slow_decl" } else { "slow" };
        fs::write(f.root.join("Slow.lean"), format!("import Lean\nset_option maxRecDepth 10000000\nset_option maxHeartbeats 0\ntheorem {name} : (List.range 1000000).length = 1000000 := by decide\n")).unwrap();
        let mut cmd = f.check("Slow.lean");
        cmd.args(["--timeout", "1"])
            .env("TURBO_LEAN_TIMEOUT_MS", "60000"); // explicit CLI flag must win
        if decl {
            cmd.args(["--decl", name]);
        }
        let start = Instant::now();
        let out = f.run(cmd);
        let elapsed = start.elapsed();
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(
            !out.status.success(),
            "slow theorem unexpectedly passed: {text}"
        );
        assert!(text.contains("timed out"), "{text}");
        assert!(
            (Duration::from_millis(800)..Duration::from_secs(10)).contains(&elapsed),
            "timeout took {elapsed:?}: {text}"
        );
        for pid in &server_pids {
            assert!(
                Path::new(&format!("/proc/{pid}/exe")).exists(),
                "daemon restarted"
            );
        }
        evidence(format!("existing-daemon check --timeout 1 (decl={decl}): timed out in {elapsed:?}; server PID unchanged"));
    }
    fs::write(
        f.root.join("Fresh.lean"),
        "import Lean\ntheorem fresh : 2 + 2 = 4 := by decide\n",
    )
    .unwrap();
    let out = f.run(f.check("Fresh.lean"));
    assert!(
        out.status.success(),
        "daemon unusable after timeout: {}",
        String::from_utf8_lossy(&out.stdout)
    );
}

#[test]
fn warm_daemon_late_crash_retry_shares_eval_deadline() {
    use std::io::Read;
    let _serial = LIFECYCLE_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let f = Fixture::new();
    f.warm();
    let state: serde_json::Value =
        serde_json::from_slice(&fs::read(f.root.join("cas/zygote_daemon.json")).unwrap()).unwrap();
    let eval = |source: &str, timeout_ms: u64| {
        let mut stream = std::net::TcpStream::connect(state["addr"].as_str().unwrap()).unwrap();
        stream
            .set_read_timeout(Some(Duration::from_secs(5)))
            .unwrap();
        stream
            .set_write_timeout(Some(Duration::from_secs(5)))
            .unwrap();
        let body = serde_json::json!({"source": source, "timeout_ms": timeout_ms}).to_string();
        write!(stream, "POST /eval HTTP/1.1\r\nHost: localhost\r\nX-Turbo-Token: {}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
            state["auth_token"].as_str().unwrap(), body.len(), body).unwrap();
        let mut response = String::new();
        stream.read_to_string(&mut response).unwrap();
        serde_json::from_str::<serde_json::Value>(response.split_once("\r\n\r\n").unwrap().1)
            .unwrap()
    };
    assert_eq!(eval("#eval (0 : Nat)", 10_000)["ok"], true);
    let start = Instant::now();
    let reply = eval("#eval (do IO.sleep 800; IO.Process.exit 1 : IO Unit)", 1000);
    let elapsed = start.elapsed();
    assert_eq!(reply["timed_out"], true, "{reply}");
    assert_eq!(reply["crashed"], false, "{reply}");
    assert!(
        elapsed < Duration::from_millis(1250),
        "late crash replay exceeded shared deadline: {elapsed:?}: {reply}"
    );
    evidence(format!(
        "late crash + replay: timeout_ms=1000, timed_out=true in {elapsed:?}"
    ));
}

#[test]
// Scheduler-dependent integration smoke test; exact admission/expiry transitions are
// covered by server::tests::admission_and_expiry_share_one_state_machine.
fn expiry_boundary_checks_succeed_smoke() {
    let _serial = LIFECYCLE_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let f = Fixture::new();
    fs::write(
        f.root.join("turbo-lean.toml"),
        "[zygote]\nidle_ttl_secs = 1\n",
    )
    .unwrap();
    f.warm();
    for (i, delay_ms) in [950, 1000, 1050].into_iter().enumerate() {
        std::thread::sleep(Duration::from_millis(delay_ms));
        let name = format!("boundary_{i}");
        fs::write(
            f.root.join("Boundary.lean"),
            format!("import Lean\ntheorem {name} : True := by trivial\n"),
        )
        .unwrap();
        let mut cmd = f.check("Boundary.lean");
        cmd.args(["--decl", &name]);
        let out = f.run(cmd);
        assert!(
            out.status.success(),
            "request at TTL boundary failed: {}",
            String::from_utf8_lossy(&out.stdout)
        );
    }
    f.wait_for(Duration::from_secs(10), || {
        f.pids().is_empty() && !f.staging.exists()
    });
    assert!(!f.root.join("cas/zygote_daemon.json").exists());
    evidence(
        "expiry-boundary check: requests before, at and after TTL succeeded; discovery withdrawn"
            .into(),
    );
}

#[test]
fn unavailable_zygote_fallback_obeys_check_timeout_and_reaps_lean() {
    let _serial = LIFECYCLE_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let f = Fixture::new();
    let mut seed = f.check("Quick.lean");
    seed.args(["--decl", "quick", "--no-daemon"]);
    let out = f.run(seed);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stdout)
    );
    let mut replaced = 0;
    let marker = f.root.join("import-unavailable");
    // Inject an import-unavailable reply at the worker protocol boundary. Stock Lean
    // still checks the real slow source below; never modify a shared cached inode.
    let bins: Vec<_> = fs::read_dir(f.root.join("cas/fastcheck_bins"))
        .unwrap()
        .flatten()
        .collect();
    for entry in bins {
        if is_worker_bin(&entry.file_name().to_string_lossy()) {
            // Only the worker protocol is unavailable: trusted `.olean` reader modes
            // (identity readout, audits) still run the real binary.
            let real = entry.path().with_extension("real");
            fs::rename(entry.path(), &real).unwrap();
            install_worker_shim(
                &entry.path(),
                &format!(
                    r#"#!/bin/sh
case "$1" in --*) exec '{}' "$@";; esac
while IFS= read -r request; do
  echo unavailable >> '{}'
  printf '\n[TurboLean.ZygoteWorker] reply\n' >&2
  echo '{{"ok":false,"import_ok":false,"env_cache_hit":false,"import_us":0,"elab_us":0,"errors":["import unavailable"]}}'
done
"#,
                    real.display(),
                    marker.display()
                ),
            );
            replaced += 1;
        }
    }
    assert!(replaced > 0, "seed did not cache a worker");
    for decl in [false, true] {
        // Allow environment discovery and declaration identity elaboration to
        // reach the injected worker, then deterministically outlast the budget
        // inside the stock Lean fallback rather than relying on proof speed.
        fs::write(f.root.join("Fallback.lean"), "import Lean\ntheorem fallback_slow : True := by\n  run_tac do IO.sleep 30000\n  trivial\n").unwrap();
        let mut cmd = f.check("Fallback.lean");
        cmd.args(["--timeout", "5", "--no-daemon"]);
        if decl {
            cmd.args(["--decl", "fallback_slow"]);
        }
        let start = Instant::now();
        let out = f.run(cmd);
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(
            !out.status.success() && text.contains("timed out"),
            "{text}"
        );
        assert!(
            start.elapsed() < Duration::from_secs(15),
            "fallback exceeded bound: {text}"
        );
        f.wait_for(Duration::from_secs(3), || f.pids().is_empty());
        evidence(format!(
            "import-unavailable fallback --timeout 5 (decl={decl}): {:?}, 0 Lean PIDs",
            start.elapsed()
        ));
    }
    assert!(
        marker.exists(),
        "unavailable-import worker was not exercised"
    );
}

#[test]
fn eval_first_startup_honours_project_idle_ttl() {
    let _serial = LIFECYCLE_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let f = Fixture::new();
    fs::write(
        f.root.join("turbo-lean.toml"),
        "[zygote]\nidle_ttl_secs = 2\n",
    )
    .unwrap();
    fs::create_dir_all(f.root.join("nested")).unwrap();
    for explicit_project in [false, true] {
        fs::write(
            f.root.join("nested/EvalFirst.lean"),
            format!("#eval {}\n", if explicit_project { 43 } else { 42 }),
        )
        .unwrap();
        let mut cmd = f.command();
        cmd.args(["eval", "nested/EvalFirst.lean"]);
        if explicit_project {
            cmd.args(["--project-dir", "."]);
        }
        let out = f.run(cmd);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stdout)
        );
        assert!(!f.pids().is_empty(), "eval did not start a daemon");
        f.wait_for(Duration::from_secs(10), || {
            f.pids().is_empty() && !f.staging.exists()
        });
        evidence(format!("eval-first idle_ttl_secs=2 (explicit_project={explicit_project}): 0 PIDs and staging removed"));
    }
}

#[test]
fn lifecycle_lock_serializes_startup_and_staging_removal() {
    use std::os::fd::AsRawFd;
    let _serial = LIFECYCLE_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let f = Fixture::new();
    let lock = fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .read(true)
        .write(true)
        .open(format!("/tmp/turbo-lean-lifecycle-{}.lock", unsafe {
            libc::geteuid()
        }))
        .unwrap();
    assert_eq!(unsafe { libc::flock(lock.as_raw_fd(), libc::LOCK_EX) }, 0);
    fs::remove_dir_all(&f.staging).unwrap();
    let mut startup = ChildGuard(
        f.check("Quick.lean")
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap(),
    );
    std::thread::sleep(Duration::from_millis(300));
    assert!(
        startup.0.try_wait().unwrap().is_none(),
        "startup did not wait for teardown lock"
    );
    assert!(
        !f.staging.exists(),
        "startup prepared staging without the lifecycle lock"
    );
    assert_eq!(unsafe { libc::flock(lock.as_raw_fd(), libc::LOCK_UN) }, 0);
    assert!(wait_child(&mut startup.0, Duration::from_secs(120))
        .unwrap()
        .success());
    assert!(f.staging.exists());
    assert_eq!(unsafe { libc::flock(lock.as_raw_fd(), libc::LOCK_SH) }, 0);
    let mut stop = ChildGuard(
        f.command()
            .args(["daemon", "stop"])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap(),
    );
    std::thread::sleep(Duration::from_millis(300));
    assert!(
        stop.0.try_wait().unwrap().is_none(),
        "teardown did not wait for staging preparation"
    );
    assert!(f.staging.exists());
    assert_eq!(unsafe { libc::flock(lock.as_raw_fd(), libc::LOCK_UN) }, 0);
    assert!(wait_child(&mut stop.0, Duration::from_secs(10))
        .unwrap()
        .success());
    assert!(!f.staging.exists());
    assert!(f.pids().is_empty());
    evidence("lifecycle flock: startup and staging removal waited for conflicting holders".into());
}

#[test]
fn daemon_stop_spares_auditors_and_foreground_serve() {
    let _serial = LIFECYCLE_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let f = Fixture::new();
    f.warm();
    let audit_bin = f.root.join("turbo_zygote_audit_fixture");
    fs::copy("/bin/bash", &audit_bin).unwrap();
    let mut audit = ChildGuard(
        Command::new(audit_bin)
            .args(["-c", "read -t 90", "--audit-modules"])
            .env("TURBO_LEAN_STAGING_DIR", &f.staging)
            .stdin(Stdio::piped())
            .spawn()
            .unwrap(),
    );
    let port = std::net::TcpListener::bind("127.0.0.1:0")
        .unwrap()
        .local_addr()
        .unwrap()
        .port();
    let addr = format!("127.0.0.1:{port}");
    let mut foreground = ChildGuard(
        f.command()
            .args(["serve", "--listen", &addr])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap(),
    );
    f.wait_for(Duration::from_secs(30), || {
        std::net::TcpStream::connect(&addr).is_ok()
    });
    let mut stop = f.command();
    stop.args(["daemon", "stop"]);
    let out = f.run(stop);
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "{text}");
    assert!(
        audit.0.try_wait().unwrap().is_none(),
        "stop killed --audit-modules"
    );
    assert!(
        foreground.0.try_wait().unwrap().is_none(),
        "stop killed foreground serve"
    );
    assert!(
        f.staging.exists() && text.contains("Retained staging"),
        "{text}"
    );
    drop(audit);
    drop(foreground);
    f.stop();
    assert!(!f.staging.exists());
    evidence(
        "daemon stop: audit worker and foreground serve survived; retained namespace reported"
            .into(),
    );
}

#[test]
fn no_daemon_env_uses_relaxed_booleans() {
    let _serial = LIFECYCLE_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let f = Fixture::new();
    for (i, value) in ["0", "false", "true", "yes"].into_iter().enumerate() {
        let name = format!("boolean_{i}");
        fs::write(
            f.root.join("Boolean.lean"),
            format!("import Lean\ntheorem {name} : True := by trivial\n"),
        )
        .unwrap();
        let mut cmd = f.check("Boolean.lean");
        cmd.args(["--decl", &name])
            .env("TURBO_LEAN_NO_DAEMON", value);
        let out = f.run(cmd);
        assert!(
            out.status.success(),
            "{value}: {}",
            String::from_utf8_lossy(&out.stdout)
        );
        if i < 2 {
            assert!(f.pids().len() >= 2, "{value} disabled the daemon");
            f.stop();
        } else {
            f.wait_for(Duration::from_secs(3), || f.pids().is_empty());
        }
        evidence(format!(
            "TURBO_LEAN_NO_DAEMON={value}: daemon_allowed={}",
            i < 2
        ));
    }
}

#[test]
fn crashed_zygote_worker_fails_closed_without_stock_lean_fallback() {
    use std::os::unix::fs::PermissionsExt;
    let _serial = LIFECYCLE_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let f = Fixture::new();
    let private_tmp = PathBuf::from(format!("/tmp/turbo-crash-tmp-{}", std::process::id()));
    let _ = fs::remove_dir_all(&private_tmp);
    fs::create_dir_all(&private_tmp).unwrap();
    fs::set_permissions(&private_tmp, fs::Permissions::from_mode(0o700)).unwrap();
    struct RemoveDirOnDrop(PathBuf);
    impl Drop for RemoveDirOnDrop {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    let _private_tmp_guard = RemoveDirOnDrop(private_tmp.clone());
    let mut seed = f.check("Quick.lean");
    seed.env("TMPDIR", &private_tmp);
    seed.args(["--decl", "quick", "--no-daemon"]);
    assert!(f.run(seed).status.success());
    for elan_tc in [None, Some("leanprover/lean4:v4.36.0")] {
        let mut seed_eval = f.command();
        seed_eval.env("TMPDIR", &private_tmp);
        if let Some(tc) = elan_tc {
            seed_eval.env("ELAN_TOOLCHAIN", tc);
        } else {
            seed_eval.env_remove("ELAN_TOOLCHAIN");
        }
        seed_eval.args([
            "eval",
            "Quick.lean",
            "--project-dir",
            ".",
            "--no-daemon",
            "--lean-path",
            "",
        ]);
        assert!(f.run(seed_eval).status.success());
    }
    let marker = f.root.join("worker-crashed");
    let count_crashes = || {
        fs::read_to_string(&marker)
            .map(|s| s.lines().count())
            .unwrap_or(0)
    };
    let poison_fastcheck_bins = |dir: &Path| -> usize {
        let mut n = 0;
        if let Ok(entries) = fs::read_dir(dir) {
            for entry in entries.flatten() {
                if is_worker_bin(&entry.file_name().to_string_lossy()) {
                    install_worker_shim(
                        &entry.path(),
                        &format!("#!/bin/sh\necho crash >> '{}'\nexit 1\n", marker.display()),
                    );
                    n += 1;
                }
            }
        }
        n
    };
    let poison_all_zygote_bins = || -> usize {
        let mut total = poison_fastcheck_bins(&f.root.join("cas/fastcheck_bins"));
        for dir_root in [&private_tmp, &f.staging] {
            if let Ok(entries) = fs::read_dir(dir_root) {
                for entry in entries.flatten() {
                    let name = entry.file_name();
                    let name = name.to_string_lossy();
                    if name.starts_with("zygote_daemon_cas_") {
                        total += poison_fastcheck_bins(&entry.path().join("fastcheck_bins"));
                    } else if name.starts_with("turbo_lean_shared_zygote_bins_") {
                        total += poison_fastcheck_bins(&entry.path());
                    }
                }
            }
        }
        total
    };
    fs::write(
        f.root.join("SeedEval.lean"),
        "def seed_val : Nat := 0\n#eval IO.println seed_val\n",
    )
    .unwrap();
    for _ in 0..2 {
        let mut daemon_seed = f.command();
        daemon_seed.env("TMPDIR", &private_tmp);
        daemon_seed.args(["eval", "SeedEval.lean", "--project-dir", "."]);
        assert!(f.run(daemon_seed).status.success());
    }
    f.stop();
    let replaced = poison_all_zygote_bins();
    assert!(replaced > 0, "seed did not cache a worker");
    let port = std::net::TcpListener::bind("127.0.0.1:0")
        .unwrap()
        .local_addr()
        .unwrap()
        .port();
    let addr = format!("127.0.0.1:{port}");
    let server = ChildGuard(
        f.command()
            .current_dir(f.root.join("home"))
            .env("TURBO_LEAN_DAEMON", "1")
            .env("TMPDIR", &private_tmp)
            .args([
                "--cache-dir",
                f.root.join("cas").to_str().unwrap(),
                "serve",
                "--listen",
                &addr,
                "--allow-unauthenticated-local",
            ])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap(),
    );
    f.wait_for(Duration::from_secs(30), || {
        std::net::TcpStream::connect(&addr).is_ok()
    });
    fs::write(
        f.root.join("CrashValid.lean"),
        "theorem valid_after_crash : 1 + 1 = 2 := rfl\n",
    )
    .unwrap();
    fs::write(
        f.root.join("CrashWholeFile.lean"),
        "def val_after_crash : Nat := 1\n#eval val_after_crash\n",
    )
    .unwrap();
    for remote in [false, true] {
        for decl in [true, false] {
            let before = count_crashes();
            let mut cmd = f.check("CrashValid.lean");
            cmd.env("TMPDIR", &private_tmp);
            cmd.arg("--no-daemon");
            if remote {
                cmd.args(["--remote-http", &format!("http://{addr}")]);
            }
            if decl {
                cmd.args(["--decl", "valid_after_crash"]);
            }
            let out = f.run(cmd);
            let text = String::from_utf8_lossy(&out.stdout);
            assert!(
                !out.status.success(),
                "worker crash fell back to stock lean (remote={remote}, decl={decl}): {text}"
            );
            assert!(
                count_crashes() > before,
                "crashing worker was not exercised (remote={remote}, decl={decl}): {text}"
            );
        }
    }
    use std::os::unix::fs::MetadataExt;
    let exe_meta = fs::metadata(BIN).unwrap();
    let state_json = serde_json::json!({
        "addr": addr,
        "pid": server.0.id(),
        "exe_mtime_sec": exe_meta.mtime(),
        "exe_mtime_nsec": exe_meta.mtime_nsec(),
        "auth_token": "",
        "policy": ["propext", "Quot.sound", "Classical.choice"]
    });
    for entry in fs::read_dir(&f.staging).unwrap().flatten() {
        if entry
            .file_name()
            .to_string_lossy()
            .starts_with("zygote_daemon_cas_")
        {
            let _ = fs::remove_file(entry.path().join("zygote_daemon.json"));
        }
    }
    fs::write(
        f.root.join("cas/zygote_daemon.json"),
        serde_json::to_vec(&state_json).unwrap(),
    )
    .unwrap();
    {
        let before = count_crashes();
        let mut cmd = f.check("CrashWholeFile.lean");
        cmd.env("TMPDIR", &private_tmp);
        let out = f.run(cmd);
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(
            !out.status.success(),
            "whole-file /eval worker crash fell back to stock lean: {text}"
        );
        assert!(
            count_crashes() > before,
            "whole-file /eval did not exercise crashing worker: {text}"
        );
    }
    for no_daemon in [true, false] {
        let before_eval = count_crashes();
        let mut eval_cmd = f.command();
        eval_cmd.env("TMPDIR", &private_tmp);
        eval_cmd.args(["eval", "CrashWholeFile.lean", "--project-dir", "."]);
        if no_daemon {
            eval_cmd.arg("--no-daemon");
        }
        let eval_out = f.run(eval_cmd);
        let eval_text = String::from_utf8_lossy(&eval_out.stdout);
        assert!(
            !eval_out.status.success(),
            "`turbo-lean eval` worker crash succeeded (no_daemon={no_daemon}): {eval_text}"
        );
        assert!(
            count_crashes() > before_eval,
            "`turbo-lean eval` did not exercise crashing worker (no_daemon={no_daemon}): {eval_text}"
        );
    }
    {
        let before_nd = count_crashes();
        let mut nd_check = f.check("CrashWholeFile.lean");
        nd_check.env("TMPDIR", &private_tmp);
        nd_check.arg("--no-daemon");
        let nd_out = f.run(nd_check);
        let nd_text = String::from_utf8_lossy(&nd_out.stdout);
        assert!(
            !nd_out.status.success(),
            "`check --no-daemon` auditor crash succeeded: {nd_text}"
        );
        assert!(
            count_crashes() > before_nd,
            "`check --no-daemon` did not exercise crashing auditor: {nd_text}"
        );
    }
    let _ = fs::remove_file(f.root.join("cas/zygote_daemon.json"));
    drop(server);
    f.stop();
    let before_auto = count_crashes();
    let mut auto_check = f.check("CrashWholeFile.lean");
    auto_check.env("TMPDIR", &private_tmp);
    let out_auto = f.run(auto_check);
    let text_auto = String::from_utf8_lossy(&out_auto.stdout);
    assert!(
        !out_auto.status.success(),
        "auto-daemon whole-file /eval worker crash fell back to stock lean: {text_auto}"
    );
    assert!(
        count_crashes() > before_auto,
        "auto-daemon whole-file /eval did not exercise crashing worker: {text_auto}"
    );
    let before_auto_eval = count_crashes();
    let mut auto_eval = f.command();
    auto_eval.env("TMPDIR", &private_tmp);
    auto_eval.args(["eval", "CrashWholeFile.lean", "--project-dir", "."]);
    let auto_eval_out = f.run(auto_eval);
    let auto_eval_text = String::from_utf8_lossy(&auto_eval_out.stdout);
    assert!(
        !auto_eval_out.status.success(),
        "auto-daemon `turbo-lean eval` worker crash succeeded: {auto_eval_text}"
    );
    assert!(
        count_crashes() > before_auto_eval,
        "auto-daemon `turbo-lean eval` did not exercise crashing worker: {auto_eval_text}"
    );
    f.stop();
    let _ = fs::remove_dir_all(&private_tmp);
    assert!(marker.exists(), "crashing worker was not exercised");
    evidence(
        "worker crash failed closed across remote/daemon and --no-daemon without fallback".into(),
    );
}

#[test]
fn decl_identity_probe_and_reader_share_timeout_budget() {
    let _serial = LIFECYCLE_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let f = Fixture::new();
    // 1. Probe compilation itself must obey `check --timeout` / `TURBO_LEAN_AUDIT_TIMEOUT_SECS`.
    fs::write(
        f.root.join("SlowProbe.lean"),
        "import Lean\nopen Lean Elab Command in\n#eval show CommandElabM Unit from do IO.sleep 30000\ntheorem slow_probe : True := by trivial\n",
    )
    .unwrap();
    let mut probe_cmd = f.check("SlowProbe.lean");
    probe_cmd.args(["--decl", "slow_probe", "--timeout", "2", "--no-daemon"]);
    let t_probe = Instant::now();
    let out_probe = f.run(probe_cmd);
    let text_probe = format!(
        "{}{}",
        String::from_utf8_lossy(&out_probe.stdout),
        String::from_utf8_lossy(&out_probe.stderr)
    );
    assert!(
        !out_probe.status.success() && text_probe.contains("timed out"),
        "{text_probe}"
    );
    assert!(
        t_probe.elapsed() < Duration::from_secs(12),
        "probe compile exceeded --timeout 2: {:?} {text_probe}",
        t_probe.elapsed()
    );
    f.wait_for(Duration::from_secs(3), || f.pids().is_empty());

    // 2. Seed the cached worker binary, then replace `--decl-identity` with a hung reader and
    // verify `TURBO_LEAN_AUDIT_TIMEOUT_SECS=2` terminates it fail-closed even without `--timeout`.
    fs::write(
        f.root.join("SeedId.lean"),
        "import Lean\ntheorem seed_id : True := by trivial\n",
    )
    .unwrap();
    let mut seed = f.check("SeedId.lean");
    seed.args(["--decl", "seed_id", "--no-daemon"]);
    assert!(f.run(seed).status.success(), "seed_id check failed");

    let mut wrapped = 0;
    let bins: Vec<_> = fs::read_dir(f.root.join("cas/fastcheck_bins"))
        .unwrap()
        .flatten()
        .collect();
    for entry in bins {
        let name = entry.file_name().to_string_lossy().into_owned();
        if is_worker_bin(&name) && entry.path().is_file() {
            let real = entry.path().with_extension("real_id");
            fs::rename(entry.path(), &real).unwrap();
            install_worker_shim(
                &entry.path(),
                &format!(
                    "#!/bin/sh\nif [ \"$1\" = \"--decl-identity\" ]; then sleep 30; exit 1; fi\nexec '{}' \"$@\"\n",
                    real.display()
                ),
            );
            wrapped += 1;
        }
    }
    assert!(wrapped > 0, "no cached zygote worker found");

    fs::write(
        f.root.join("HungReader.lean"),
        "import Lean\ntheorem hung_reader : True := by trivial\n",
    )
    .unwrap();
    let mut reader_cmd = f.check("HungReader.lean");
    reader_cmd
        .args(["--decl", "hung_reader", "--no-daemon"])
        .env("TURBO_LEAN_AUDIT_TIMEOUT_SECS", "2");
    let t_reader = Instant::now();
    let out_reader = f.run(reader_cmd);
    let text_reader = format!(
        "{}{}",
        String::from_utf8_lossy(&out_reader.stdout),
        String::from_utf8_lossy(&out_reader.stderr)
    );
    assert!(
        !out_reader.status.success() && text_reader.contains("timed out"),
        "{text_reader}"
    );
    assert!(
        t_reader.elapsed() < Duration::from_secs(12),
        "--decl-identity reader exceeded TURBO_LEAN_AUDIT_TIMEOUT_SECS=2: {:?} {text_reader}",
        t_reader.elapsed()
    );
    f.wait_for(Duration::from_secs(3), || f.pids().is_empty());
}

fn call_mcp(
    f: &Fixture,
    arguments: serde_json::Value,
    configure: impl Fn(&mut Command),
) -> serde_json::Value {
    let input = f.root.join("mcp-input.jsonl");
    fs::write(&input, format!("{}\n", serde_json::json!({"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": "turbo_audit_spec", "arguments": arguments}}))).unwrap();
    // A cold proof worker answers "retry shortly" after 30 s; retry like an agent would.
    for _ in 0..10 {
        let mut cmd = f.command();
        cmd.arg("mcp").stdin(fs::File::open(&input).unwrap());
        configure(&mut cmd);
        let output = f.run(cmd);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stdout)
        );
        // The log also holds the server's stderr (e.g. proof worker build progress).
        let reply = output
            .stdout
            .split(|b| *b == b'\n')
            .find(|line| line.starts_with(b"{"))
            .unwrap_or_else(|| panic!("{}", String::from_utf8_lossy(&output.stdout)));
        let rpc: serde_json::Value = serde_json::from_slice(reply).unwrap();
        let text = rpc
            .pointer("/result/content/0/text")
            .and_then(|v| v.as_str())
            .unwrap_or_else(|| panic!("{rpc}"));
        if !text.starts_with("TurboLean is compiling its proof worker") {
            return serde_json::from_str(text).unwrap();
        }
        assert_eq!(rpc["result"]["isError"], true, "{rpc}");
    }
    panic!("the proof worker never finished building");
}

/// `setup` starts the one-time proof worker build in a detached process and returns at once
/// (all under umask 002); `doctor` reports it; a check arriving meanwhile waits for that build outside its
/// `--timeout` budget (shorter than the build) and succeeds, and the worker ends up built.
#[test]
fn setup_starts_detached_worker_build_that_check_and_doctor_see() {
    use std::os::unix::fs::PermissionsExt;
    let _serial = LIFECYCLE_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let f = Fixture::new();
    // A private TMPDIR and CAS: no shared worker binary to reuse, so the build is cold.
    let tmp = f.root.join("tmp");
    fs::create_dir(&tmp).unwrap();
    fs::set_permissions(&tmp, fs::Permissions::from_mode(0o700)).unwrap();
    // Ubuntu's default umask (user-private groups): the worker, its seal and the stores must
    // still be accepted as private.
    let cmd = |args: &[&str]| {
        let mut cmd = f.command();
        cmd.env("TMPDIR", &tmp).args(args);
        with_umask(&cmd, "002")
    };
    let worker_status = || {
        let out = cmd(&["doctor", "--json", "--project-dir", "."])
            .output()
            .unwrap();
        let doc: serde_json::Value = serde_json::from_slice(&out.stdout)
            .unwrap_or_else(|e| panic!("{e}: {}", String::from_utf8_lossy(&out.stdout)));
        let checks = doc["checks"].as_array().cloned().unwrap_or_default();
        let worker = checks.iter().find(|c| c["name"] == "proof_worker");
        worker.unwrap_or_else(|| panic!("{doc}"))["detail"]
            .as_str()
            .unwrap()
            .to_string()
    };
    assert!(worker_status().starts_with("not built yet"));
    let wait_status = |prefix: &str| {
        let start = Instant::now();
        loop {
            let status = worker_status();
            if status.starts_with(prefix) {
                return;
            }
            assert!(start.elapsed() < Duration::from_secs(60), "{status}");
            std::thread::sleep(Duration::from_millis(200));
        }
    };

    let started = Instant::now();
    let setup = f.run(cmd(&[
        "setup",
        "--agent",
        "claude",
        "--scope",
        "project",
        "--project-dir",
        ".",
    ]));
    let setup_took = started.elapsed();
    let setup_out = String::from_utf8_lossy(&setup.stdout);
    assert!(setup.status.success(), "{setup_out}");
    assert!(
        setup_out.contains("Proof worker: building in the background for leanprover/lean4:v4.36.0"),
        "{setup_out}"
    );
    assert!(
        setup_took < Duration::from_secs(5),
        "setup waited for the build: {setup_took:?}"
    );
    evidence(format!("setup returned in {setup_took:?}"));

    wait_status("building for leanprover/lean4:v4.36.0");
    let started = Instant::now();
    let check = f.run(cmd(&[
        "check",
        "Quick.lean",
        "--project-dir",
        ".",
        "--json",
        "--timeout",
        "30",
    ]));
    let check_out = String::from_utf8_lossy(&check.stdout);
    assert!(check.status.success(), "{check_out}");
    assert!(
        check_out.contains("waiting for the proof worker build"),
        "{check_out}"
    );
    assert!(
        !check_out.contains("building the proof worker"),
        "{check_out}"
    );
    evidence(format!(
        "check --timeout 30 during the background build: {:?}",
        started.elapsed()
    ));

    assert!(worker_status().starts_with("built for leanprover/lean4:v4.36.0"));
    let log = fs::read_to_string(f.root.join("cas/fastcheck_bins/prewarm.log")).unwrap();
    assert!(log.contains("turbo-lean: proof worker ready"), "{log}");
    let again = f.run(cmd(&[
        "setup",
        "--agent",
        "claude",
        "--scope",
        "project",
        "--project-dir",
        ".",
    ]));
    assert!(String::from_utf8_lossy(&again.stdout).contains("Proof worker: already built"));
    f.stop();
}

#[test]
fn cold_mcp_uses_caller_workspace_and_explicit_project_before_caller_file() {
    use std::os::unix::fs::{MetadataExt, PermissionsExt};
    let _serial = LIFECYCLE_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let f = Fixture::new();
    fs::set_permissions(&f.staging, fs::Permissions::from_mode(0o755)).unwrap();
    let project = f.root.join("project");
    fs::create_dir(&project).unwrap();
    fs::write(project.join("lakefile.toml"), "name = \"project\"\n").unwrap();
    fs::write(
        project.join("Quick.lean"),
        "namespace Blocked\ntheorem probe : True := by trivial\nend Blocked\n",
    )
    .unwrap();
    fs::write(
        project.join("turbo-lean.toml"),
        "[audit_spec]\nforbid_namespaces = [\"Blocked\"]\n",
    )
    .unwrap();
    let first = call_mcp(&f, serde_json::json!({"file": "Quick.lean"}), |_| {});
    assert!(first.get("error").is_none(), "{first}");
    let state_path = f.root.join("cas/zygote_daemon.json");
    let first_state: serde_json::Value =
        serde_json::from_slice(&fs::read(&state_path).unwrap()).unwrap();
    let explicit = call_mcp(
        &f,
        serde_json::json!({"file": "Quick.lean", "project_dir": "project"}),
        |_| {},
    );
    assert!(
        explicit["forbidden_scope_decls"]
            .as_array()
            .is_some_and(|v| !v.is_empty()),
        "{explicit}"
    );
    let implicit = call_mcp(&f, serde_json::json!({"file": "Quick.lean"}), |cmd| {
        cmd.current_dir(&project);
    });
    assert!(
        implicit["forbidden_scope_decls"]
            .as_array()
            .is_some_and(|v| !v.is_empty()),
        "{implicit}"
    );
    let second_state: serde_json::Value =
        serde_json::from_slice(&fs::read(&state_path).unwrap()).unwrap();
    assert_eq!(first_state["pid"], second_state["pid"]);
    assert_eq!(fs::metadata(&f.staging).unwrap().mode() & 0o777, 0o755);
    let fallback = f.root.join("cas/staging/zygote_daemon_cas_orphan");
    fs::create_dir_all(&fallback).unwrap();
    f.stop();
    assert!(!fallback.exists());
}

#[test]
fn recorded_binary_identity_mismatch_replaces_daemon_and_cas() {
    let _serial = LIFECYCLE_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let f = Fixture::new();
    call_mcp(&f, serde_json::json!({"file": "Quick.lean"}), |_| {});
    let state = fs::read_dir(&f.staging)
        .unwrap()
        .flatten()
        .find(|entry| {
            entry
                .file_name()
                .to_string_lossy()
                .starts_with("zygote_daemon_cas_")
        })
        .unwrap()
        .path()
        .join("zygote_daemon.json");
    let mut info: serde_json::Value = serde_json::from_slice(&fs::read(&state).unwrap()).unwrap();
    let old_pid = info["pid"].clone();
    let marker = state.parent().unwrap().join("old-cas-marker");
    fs::write(&marker, b"old binary cache").unwrap();
    info["exe_mtime_nsec"] = serde_json::json!(info["exe_mtime_nsec"].as_i64().unwrap() + 1);
    fs::write(&state, serde_json::to_vec(&info).unwrap()).unwrap();
    call_mcp(&f, serde_json::json!({"file": "Quick.lean"}), |_| {});
    let replacement: serde_json::Value =
        serde_json::from_slice(&fs::read(&state).unwrap()).unwrap();
    assert_ne!(replacement["pid"], old_pid);
    assert!(!marker.exists());
    f.stop();
}

#[test]
fn shared_daemon_audit_override_is_request_local() {
    let _serial = LIFECYCLE_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let f = Fixture::new();
    fs::write(
        f.root.join("Quick.lean"),
        "namespace First\ntheorem probe : True := by trivial\nend First\n",
    )
    .unwrap();
    let first = call_mcp(&f, serde_json::json!({"file": "Quick.lean"}), |cmd| {
        cmd.env(
            "TURBO_LEAN_AUDIT_SPEC_CONFIG",
            "[audit_spec]\nforbid_namespaces = [\"First\"]\n",
        );
    });
    assert!(
        first["forbidden_scope_decls"]
            .as_array()
            .is_some_and(|v| !v.is_empty()),
        "{first}"
    );
    let state = f.root.join("cas/zygote_daemon.json");
    let before: serde_json::Value = serde_json::from_slice(&fs::read(&state).unwrap()).unwrap();
    let other = f.root.join("other");
    fs::create_dir(&other).unwrap();
    fs::write(other.join("lakefile.toml"), "name = \"other\"\n").unwrap();
    fs::copy(f.root.join("Quick.lean"), other.join("Quick.lean")).unwrap();
    let second = call_mcp(&f, serde_json::json!({"file": "Quick.lean"}), |cmd| {
        cmd.current_dir(&other)
            .env_remove("TURBO_LEAN_AUDIT_SPEC_CONFIG");
    });
    assert!(
        second["forbidden_scope_decls"]
            .as_array()
            .is_some_and(|v| v.is_empty()),
        "{second}"
    );
    let after: serde_json::Value = serde_json::from_slice(&fs::read(&state).unwrap()).unwrap();
    assert_eq!(before["pid"], after["pid"]);
    f.stop();
}

#[test]
fn daemon_mcp_sandbox_telemetry_opt_out_does_not_leak() {
    use std::os::unix::fs::PermissionsExt;
    let _serial = LIFECYCLE_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let f = Fixture::new();
    fs::set_permissions(&f.staging, fs::Permissions::from_mode(0o700)).unwrap();
    let events = f
        .root
        .join("home/.cache/turbo-lean/telemetry/turbo_lean_events.jsonl");
    let event_size = || fs::metadata(&events).map(|meta| meta.len()).unwrap_or(0);
    let state = f.root.join("cas/zygote_daemon.json");
    let mut daemon_pid = None;
    for key in ["SANDBOXED_TELEMETRY", "SANDBOXED_TELEMETRY_MODE"] {
        let before = event_size();
        let off = call_mcp(&f, serde_json::json!({"file": "Quick.lean"}), |cmd| {
            cmd.env_remove("TURBO_LEAN_TELEMETRY")
                .env_remove("SANDBOXED_TELEMETRY")
                .env_remove("SANDBOXED_TELEMETRY_MODE")
                .env(key, "off");
        });
        assert!(off.get("error").is_none(), "{off}");
        assert_eq!(event_size(), before, "{key}=off emitted telemetry");
        let info: serde_json::Value = serde_json::from_slice(&fs::read(&state).unwrap()).unwrap();
        let pid = info["pid"].as_u64().unwrap();
        assert_eq!(*daemon_pid.get_or_insert(pid), pid);
        let env = fs::read(format!("/proc/{pid}/environ")).unwrap();
        for scrubbed in ["SANDBOXED_TELEMETRY", "SANDBOXED_TELEMETRY_MODE"] {
            assert!(!env
                .split(|byte| *byte == 0)
                .any(|entry| entry.starts_with(format!("{scrubbed}=").as_bytes())));
        }
        let on = call_mcp(&f, serde_json::json!({"file": "Quick.lean"}), |cmd| {
            cmd.env_remove("TURBO_LEAN_TELEMETRY")
                .env_remove("SANDBOXED_TELEMETRY")
                .env_remove("SANDBOXED_TELEMETRY_MODE");
        });
        assert!(on.get("error").is_none(), "{on}");
        assert!(
            event_size() > before,
            "{key} opt-out leaked to the next request"
        );
        let after: serde_json::Value = serde_json::from_slice(&fs::read(&state).unwrap()).unwrap();
        assert_eq!(after["pid"], info["pid"]);
    }
    f.stop();
}
