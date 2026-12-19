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

/// The toolchain every fixture in this file pins (the fixture writer below writes it;
/// the ELAN cases name it too). Every test in this file requires it installed, the gate
/// tests included: a skip-on-missing arm would report `ok` from libtest with nothing run.
const FIXTURE_TOOLCHAIN: &str = "leanprover/lean4:v4.36.0";

/// A log with the warning lines removed — BOTH prefixes the binary emits
/// (`[turbo-lean] warning:` from the library's sinks, `turbo-lean: warning:` from the
/// CLI's own at `main.rs`) — for asserts that must read the GATE'S OWN lines: the heal
/// and skip warnings carry the same error texts the gates print (`non-UTF8 LEAN_PATH is
/// unsupported`, `cannot be a LEAN_PATH entry`, the path-list wording), so an unscoped
/// `contains()` can pass — or a `!contains()` fail — on a warning while the asserted
/// refusal never fired. The filter is LINE-keyed and relies on every warning sink
/// printing ONE line per warning (the sinks format their causes with `{e:#}`): a
/// multi-line `{e:?}`/`Caused by:` warning would leak its unprefixed cause lines through
/// this filter and could satisfy a gate assert. The gate's own anyhow report (the CLI's
/// `Result` main) IS multi-line, which is why the eval-gate asserts read the cause only
/// past the gate's context line.
fn non_warning_lines(log: &str) -> String {
    log.lines()
        .filter(|l| {
            let t = l.trim_start();
            !t.starts_with("[turbo-lean] warning:") && !t.starts_with("turbo-lean: warning:")
        })
        .collect::<Vec<_>>()
        .join("\n")
}

/// True when `needle` appears in `gated` AT OR AFTER the gate's own context line: the
/// gate's anyhow report prints its `Caused by:` chain below that line, and every warning
/// is one prefixed line (removed by `non_warning_lines`), so a cause found past the gate
/// line belongs to the gate's error block rather than to some earlier print.
fn in_gate_block(gated: &str, needle: &str) -> bool {
    gated
        .find("fail-closed eval gate")
        .is_some_and(|p| gated[p..].contains(needle))
}

/// Replace `lib` with a symlink to a sibling non-UTF-8 dir (`<root>/lib_\xff`) — the
/// poisoning both eval-gate tests apply: the resolver's UTF-8 gate rejects the project
/// on a cache hit and on a fresh spawn alike.
fn poison_lib_with_non_utf8_symlink(root: &Path, lib: &Path) {
    use std::os::unix::ffi::OsStrExt;
    let mut raw = root.as_os_str().as_bytes().to_vec();
    raw.extend_from_slice(b"/lib_\xff");
    let non_utf8 = PathBuf::from(std::ffi::OsStr::from_bytes(&raw));
    fs::create_dir_all(&non_utf8).unwrap();
    if lib.exists() {
        fs::remove_dir_all(lib).unwrap();
    }
    std::os::unix::fs::symlink(&non_utf8, lib).unwrap();
}

/// A fixture whose root carries NO Lake config, plus a `:`-carrying project dir under
/// it — the setup both colon-path pins share, so neither can rebind to a configured
/// ancestor inside the fixture under a root-walking derivation.
fn colon_fixture(dir_name: &str) -> (Fixture, PathBuf) {
    let f = Fixture::new();
    // `Fixture::new` plants the fixture kit's own `lakefile.toml` at the root — exactly
    // the configured ancestor both premises forbid — so it is shed here. The root's
    // `lean-toolchain` stays: toolchain discovery is not Lake-config binding, and the
    // builds still need it.
    fs::remove_file(f.root.join("lakefile.toml")).unwrap();
    let proj = f.root.join(dir_name);
    fs::create_dir_all(&proj).unwrap();
    (f, proj)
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
        fs::write(root.join("lean-toolchain"), format!("{FIXTURE_TOOLCHAIN}\n")).unwrap();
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

/// When `resolve_lake_env` fails for a project that has a Lake config (here: a cached env whose
/// `.lake/build/lib/lean` has since become a symlink to a non-UTF-8 dir), `eval` must fail
/// closed with the resolver's own error. Two phases run: the CALLER-SET cache HIT (the hit's
/// revalidation rejects and heals the seeded row — falling back would run Lean on the caller's
/// path alone and resolve `import App` against whatever it holds, a planted `App.olean` here),
/// then the no-caller FRESH-SPAWN floor on the healed-away cache. The no-caller cache-HIT
/// family is deliberately NOT re-run here: it is pinned at unit level by
/// `cached_lake_env_heals_a_symlinked_non_utf8_lib_entry`, where re-planting the row is cheap,
/// and an e2e re-seed would buy duplicate coverage for one more toolchain run. `--timeout-ms`
/// is non-zero so the stateless eval cache cannot answer before the env is resolved.
#[test]
fn eval_fails_closed_when_the_project_lake_env_does_not_resolve() {
    let _serial = LIFECYCLE_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let f = Fixture::new();
    fs::write(
        f.root.join("lakefile.toml"),
        "name = \"app\"\n[[lean_lib]]\nname = \"App\"\n",
    )
    .unwrap();
    fs::write(f.root.join("App.lean"), "def appValue : Nat := 1\n").unwrap();
    fs::write(f.root.join("F.lean"), "import App\n#eval appValue\n").unwrap();
    let lib = f.root.join(".lake/build/lib/lean");
    fs::create_dir_all(&lib).unwrap();
    fs::create_dir_all(f.root.join(".lake/packages")).unwrap();
    let ext = f.root.join("caller/ext");
    fs::create_dir_all(&ext).unwrap();
    let planted = ext.join("App.olean");
    fs::write(&planted, b"planted-caller-olean").unwrap();
    let eval = |lean_path: Option<&Path>| {
        let mut cmd = f.command();
        cmd.args([
            "eval",
            "F.lean",
            "--project-dir",
            ".",
            "--no-daemon",
            "--timeout-ms",
            "60000",
        ]);
        match lean_path {
            Some(lp) => {
                cmd.env("LEAN_PATH", lp);
            }
            None => {
                cmd.env_remove("LEAN_PATH");
            }
        }
        let out = f.run(cmd);
        (out.status, String::from_utf8_lossy(&out.stdout).into_owned())
    };
    // 1. Seed the Lake env cache (SQLite under TURBO_LEAN_HOME) with LEAN_PATH unset; the
    //    Lean outcome of this run does not matter, but the RESOLVE must succeed, or every
    //    later phase silently exercises only the fresh tier instead of a cache hit.
    let (seed_status, seed_log) = eval(None);
    assert!(
        !seed_log.contains("fail-closed eval gate"),
        "the seed eval did not resolve, so the cache was never seeded — either a resolve \
         defect, or a toolchain/environment failure (this file requires the fixture \
         toolchain installed; read the log before blaming the resolver): {seed_log}"
    );
    evidence(format!("lake env seed eval: {seed_status}"));
    // 2. The cached project lib entry becomes a symlink to a non-UTF-8 dir, so the next
    //    resolve (cache hit or fresh) is rejected by the UTF-8 gate.
    poison_lib_with_non_utf8_symlink(&f.root, &lib);
    // 3. Eval with the caller's LEAN_PATH set, against the still-seeded row: the HIT's
    //    revalidation rejects the poisoned project (the discarding warning proves the seed
    //    really seeded the SQLite row; the STAGING copy cannot be proven here, because a
    //    one-shot run leaves nothing in staging at exit — the contract
    //    check_no_daemon_leaves_no_processes_or_staging pins in this file — so the
    //    shared-memory heal arm is pinned in-process by the unit heal test instead), eval
    //    fails closed through its gate, and the planted olean on the caller's path is never
    //    touched — the original defect ran Lean against exactly that path from exactly this
    //    state.
    let (status, log) = eval(Some(ext.as_path()));
    // Matched by the STABLE SUFFIX, not `planted.display()`: a subprocess that prints
    // canonicalized paths (the fixture root under a symlinked TMPDIR) would break a
    // full-path compare while the file is the same.
    let planted_named = log.contains("caller/ext/App.olean");
    evidence(format!(
        "eval with caller LEAN_PATH after the env became unresolvable: {status}, planted olean named in output: {planted_named}"
    ));
    assert!(
        log.contains("discarding an invalid cached Lake env"),
        "the bad HIT must heal the SEEDED SQLite row (did the seed eval really seed?):\n{log}"
    );
    // Warning lines removed, and the cause read only past the gate's own context line
    // (`in_gate_block`): the heal warnings carry the same UTF-8 text, and the gate's
    // report is the one multi-line block left.
    let gated = non_warning_lines(&log);
    assert!(
        !status.success()
            && in_gate_block(&gated, "non-UTF8 LEAN_PATH is unsupported")
            && !planted_named,
        "eval must fail closed on the unresolvable CACHED env instead of running Lean with the caller's LEAN_PATH alone ({status}):\n{log}"
    );
    // 4. Eval with no caller LEAN_PATH: the SQLite row is healed away and no staging copy
    //    outlived the seed's one-shot exit, so this is the fresh-spawn floor rejecting the
    //    project with nothing cached and no caller set.
    let (status, log) = eval(None);
    evidence(format!(
        "eval with no caller LEAN_PATH after the env became unresolvable: {status}"
    ));
    let gated = non_warning_lines(&log);
    assert!(
        !status.success() && in_gate_block(&gated, "non-UTF8 LEAN_PATH is unsupported"),
        "eval must fail closed on the unresolvable project env with no caller LEAN_PATH set ({status}):\n{log}"
    );
    // Phase 3's heal must have STUCK: a discard warning in THIS phase means the delete left
    // the row behind (or re-materialized it) and the "heal" re-fires on every resolve — the
    // permanent-churn shape the compare-and-delete exists to prevent.
    assert!(
        !log.contains("discarding an invalid cached Lake env")
            && !log.contains("discarding an invalid shared-memory Lake env"),
        "phase 3's discard did not stick — a row is still being healed in phase 4:\n{log}"
    );
}

/// The fail-closed eval gate, its cost complement, and its named escape, on one broken
/// project. Phase 1: a file with a PROJECT import (`import App`) gates when the resolve
/// fails, and the error names `--lean-path` — the population that used to fall back
/// silently. Phase 2: a TOOLCHAIN-ONLY file (no explicit import; a module-less source
/// still imports Init implicitly) evaluates on the caller's path instead of gating, with
/// ONE warning line that says the env did not resolve and carries the resolver's cause —
/// its imports cannot resolve against the wrong search path, so refusing it would buy no
/// safety. Phase 3: `--lean-path` (the arm above the gate) evaluates the same file with NO
/// resolve and NO warning — the warning's absence is what tells the flag arm from phase
/// 2's fallback arm, since both exit 0 on this file.
#[test]
fn eval_gate_error_names_the_lean_path_escape() {
    let _serial = LIFECYCLE_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let f = Fixture::new();
    fs::write(
        f.root.join("lakefile.toml"),
        "name = \"app\"\n[[lean_lib]]\nname = \"App\"\n",
    )
    .unwrap();
    fs::write(f.root.join("App.lean"), "def appValue : Nat := 1\n").unwrap();
    fs::write(f.root.join("F.lean"), "import App\n#eval appValue\n").unwrap();
    fs::write(f.root.join("Core.lean"), "#eval 1 + 1\n").unwrap();
    fs::write(f.root.join("CoreImp.lean"), "import Init\n#eval 1 + 1\n").unwrap();
    // The resolve fails the way the gate test above breaks it: the project lib dir is a
    // symlink to a non-UTF-8 dir, which the UTF-8 gate rejects on a fresh spawn too.
    let lib = f.root.join(".lake/build/lib/lean");
    fs::create_dir_all(f.root.join(".lake/build/lib")).unwrap();
    fs::create_dir_all(f.root.join(".lake/packages")).unwrap();
    poison_lib_with_non_utf8_symlink(&f.root, &lib);
    let eval = |file: &str, lean_path: Option<&Path>| {
        let mut cmd = f.command();
        cmd.args([
            "eval",
            file,
            "--project-dir",
            ".",
            "--no-daemon",
            "--timeout-ms",
            "60000",
        ]);
        cmd.env_remove("LEAN_PATH");
        if let Some(lp) = lean_path {
            cmd.arg("--lean-path");
            cmd.arg(lp);
        }
        let out = f.run(cmd);
        (out.status, String::from_utf8_lossy(&out.stdout).into_owned())
    };
    // 1. The gate fires for the non-input-declaring project and its error names the escape.
    let (status, log) = eval("F.lean", None);
    evidence(format!("gate eval: {status}"));
    assert!(
        !status.success()
            && log.contains("fail-closed eval gate")
            && log.contains("pass --lean-path to evaluate against an explicit search path"),
        "the gate error must fire and name the --lean-path escape ({status}):\n{log}"
    );
    // 2. The cost complement: the toolchain-only file EVALUATES on the caller's path
    //    (empty here, LEAN_PATH removed) instead of gating, and the fallback is said out
    //    loud — one warning line naming the unresolved env and carrying the resolver's
    //    cause. The discriminating pair: the RAW log holds the UTF-8 cause (inside the
    //    warning), while the warning-stripped log holds neither it nor any gate block, so
    //    the cause was spoken by the warning and nowhere else. This phase RUNS Lean, so it
    //    needs the fixture toolchain installed, like every other test in this file.
    let (status, log) = eval("Core.lean", None);
    evidence(format!("toolchain-only fallback eval: {status}"));
    let gated = non_warning_lines(&log);
    assert!(
        status.success()
            && log.contains("did not resolve")
            && log.contains("on the caller's path, since its imports need only the toolchain")
            && log.contains("non-UTF8 LEAN_PATH is unsupported")
            && !gated.contains("fail-closed eval gate")
            && !gated.contains("non-UTF8 LEAN_PATH is unsupported"),
        "the toolchain-only file must evaluate on the caller's path with the one-line \
         warning naming the unresolved env, and must not gate ({status}):\n{log}"
    );
    // 2b. The SHADOW flank of the cost complement: toolchain-only is a property of what
    //     Lean would LOAD, not of an import's name. The fallback runs on the caller's
    //     LEAN_PATH verbatim, and Lean's search takes the first dir holding the module's
    //     root package — so a caller dir carrying a planted `Init.olean` must GATE, never
    //     evaluate over the shadow. The planted bytes are garbage on purpose: the gate
    //     refuses before any eval, so nothing ever loads them.
    let shadow_dir = f.root.join("shadow-lp");
    fs::create_dir_all(&shadow_dir).unwrap();
    fs::write(shadow_dir.join("Init.olean"), b"not an olean").unwrap();
    let eval_with_env_lp = |file: &str, lp_dir: &Path| {
        let mut cmd = f.command();
        cmd.args([
            "eval",
            file,
            "--project-dir",
            ".",
            "--no-daemon",
            "--timeout-ms",
            "60000",
        ]);
        cmd.env("LEAN_PATH", lp_dir);
        let out = f.run(cmd);
        (out.status, String::from_utf8_lossy(&out.stdout).into_owned())
    };
    let (status, log) = eval_with_env_lp("CoreImp.lean", shadow_dir.as_path());
    evidence(format!("shadowed toolchain-only eval: {status}"));
    assert!(
        !status.success()
            && log.contains("fail-closed eval gate")
            && !log.contains("on the caller's path, since its imports need only the toolchain"),
        "a caller dir shadowing a builtin import must gate, never evaluate over the \
         shadow ({status}):\n{log}"
    );
    // The implicit-import flank: an import-less file still implicitly imports Init
    // (the header parser pushes the implicit spec whenever `prelude` is absent), so
    // the SAME shadow must gate it too — a vacuous written-imports check would have
    // evaluated it over the planted olean.
    let (status, log) = eval_with_env_lp("Core.lean", shadow_dir.as_path());
    evidence(format!("shadowed implicit-Init eval: {status}"));
    assert!(
        !status.success()
            && log.contains("fail-closed eval gate")
            && !log.contains("on the caller's path, since its imports need only the toolchain"),
        "a caller dir shadowing the implicit Init must gate an import-less file \
         ({status}):\n{log}"
    );
    // 2c. The TRANSITIVE flank: Lean resolves the whole import CLOSURE through the
    //     served path, so a caller dir that merely CLAIMS a toolchain root package
    //     (an empty `Std/` subdir — no olean any written import names) must gate
    //     `import Lean`: the toolchain's own Lean.olean imports Std.* internally,
    //     and the claiming tree would win that search.
    let shadow_tree = f.root.join("shadow-tree");
    fs::create_dir_all(shadow_tree.join("Std")).unwrap();
    fs::write(f.root.join("CoreLean.lean"), "import Lean\n#eval 1 + 1\n").unwrap();
    let (status, log) = eval_with_env_lp("CoreLean.lean", shadow_tree.as_path());
    evidence(format!("transitive-shadow eval: {status}"));
    assert!(
        !status.success() && log.contains("fail-closed eval gate"),
        "a caller dir claiming a toolchain root package must gate the closure \
         ({status}):\n{log}"
    );
    // 2d. A workspace that DECLARES Lake file inputs gates even a toolchain-only
    //     file: declared inputs wire files into elaboration, the fallback would
    //     evaluate without them, and the remote arm already excludes such
    //     workspaces — the two arms must agree (the pre-gate code refused these
    //     unconditionally; the resolution-based gate must not widen them open).
    let declproj = f.root.join("declproj");
    fs::create_dir_all(declproj.join(".lake/build/lib")).unwrap();
    fs::create_dir_all(declproj.join(".lake/packages")).unwrap();
    fs::copy(f.root.join("lean-toolchain"), declproj.join("lean-toolchain")).unwrap();
    // The declaration must be the MODELED lakefile.lean form: the TOML parser reads no
    // `[[input_file]]` out on purpose (it fails closed), and the pre-gate inputs-tag
    // pass (`try_project_lake_inputs_tag`) must parse and digest this workspace
    // cleanly so the eval reaches the gate itself.
    fs::write(
        declproj.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\npackage decl\ninput_file seedInput where\n  \
         path := \"seed.txt\"\n  text := true\nlean_lib Decl where\n  \
         needs := #[seedInput]\n",
    )
    .unwrap();
    fs::write(declproj.join("seed.txt"), "x\n").unwrap();
    fs::write(declproj.join("Core3.lean"), "#eval 1 + 1\n").unwrap();
    poison_lib_with_non_utf8_symlink(&declproj, &declproj.join(".lake/build/lib/lean"));
    let mut cmd = f.command();
    cmd.args([
        "eval",
        "declproj/Core3.lean",
        "--project-dir",
        "declproj",
        "--no-daemon",
        "--timeout-ms",
        "60000",
    ]);
    cmd.env_remove("LEAN_PATH");
    let out = f.run(cmd);
    let (status, log) = (out.status, String::from_utf8_lossy(&out.stdout).into_owned());
    evidence(format!("declared-inputs toolchain-only eval: {status}"));
    assert!(
        !status.success()
            && log.contains("fail-closed eval gate")
            && log.contains("which declares Lake file inputs")
            && !log.contains("pass --lean-path"),
        "a declaring workspace must gate even a toolchain-only file, and its refusal \
         must NOT offer the --lean-path escape the flag arm refuses it ({status}):\n{log}"
    );
    // 2e. The flag arm AGREES with the hint's silence: --lean-path on the declaring
    //     workspace is refused by the arm itself (declared inputs are wired by the
    //     resolved Lake env, not a search path), so the pair closes the bypass the
    //     unconditional hint used to teach — phase 3 below proves the same flag still
    //     escapes for the NON-declaring population.
    let decl_lp = f.root.join("decl-lp");
    fs::create_dir_all(&decl_lp).unwrap();
    let mut cmd = f.command();
    cmd.args([
        "eval",
        "declproj/Core3.lean",
        "--project-dir",
        "declproj",
        "--no-daemon",
        "--timeout-ms",
        "60000",
    ]);
    cmd.env_remove("LEAN_PATH");
    cmd.arg("--lean-path");
    cmd.arg(&decl_lp);
    let out = f.run(cmd);
    let (status, log) = (out.status, String::from_utf8_lossy(&out.stdout).into_owned());
    evidence(format!("declared-inputs --lean-path eval: {status}"));
    assert!(
        !status.success()
            && log.contains("--lean-path cannot evaluate")
            && log.contains("declared inputs are wired by the resolved Lake environment"),
        "--lean-path on a declaring workspace must be refused by the flag arm \
         ({status}):\n{log}"
    );
    // 2f. The refusal keys on the PRECISE parse-level signal, so a SCAN false
    //     positive (the may-declare text scan matches comments and strings) neither
    //     refuses the flag nor mislabels the gate error: a workspace whose lakefile
    //     only MENTIONS `input_file` in a comment gates with the hint and WITHOUT the
    //     declaring claim, and `--lean-path` still escapes — the exact population a
    //     scan-keyed hard refusal stranded (broken env + refused flag = no route).
    let scanfp = f.root.join("scanfp");
    fs::create_dir_all(scanfp.join(".lake/build/lib")).unwrap();
    fs::create_dir_all(scanfp.join(".lake/packages")).unwrap();
    fs::copy(f.root.join("lean-toolchain"), scanfp.join("lean-toolchain")).unwrap();
    fs::write(
        scanfp.join("lakefile.toml"),
        "name = \"scanfp\"\n[[lean_lib]]\nname = \"Scanfp\"\n# input_file: named here in a comment only\n",
    )
    .unwrap();
    fs::write(scanfp.join("Core4.lean"), "#eval 1 + 1\n").unwrap();
    poison_lib_with_non_utf8_symlink(&scanfp, &scanfp.join(".lake/build/lib/lean"));
    let mut cmd = f.command();
    cmd.args([
        "eval",
        "scanfp/Core4.lean",
        "--project-dir",
        "scanfp",
        "--no-daemon",
        "--timeout-ms",
        "60000",
    ]);
    cmd.env_remove("LEAN_PATH");
    let out = f.run(cmd);
    let (status, log) = (out.status, String::from_utf8_lossy(&out.stdout).into_owned());
    evidence(format!("scan-false-positive gate eval: {status}"));
    assert!(
        !status.success()
            && log.contains("fail-closed eval gate")
            && !log.contains("which declares Lake file inputs")
            && log.contains("pass --lean-path"),
        "a scan-only match must gate WITHOUT the declaring claim and WITH the hint \
         ({status}):\n{log}"
    );
    let scanfp_lp = f.root.join("scanfp-lp");
    fs::create_dir_all(&scanfp_lp).unwrap();
    let mut cmd = f.command();
    cmd.args([
        "eval",
        "scanfp/Core4.lean",
        "--project-dir",
        "scanfp",
        "--no-daemon",
        "--timeout-ms",
        "60000",
    ]);
    cmd.env_remove("LEAN_PATH");
    cmd.arg("--lean-path");
    cmd.arg(&scanfp_lp);
    let out = f.run(cmd);
    let (status, log) = (out.status, String::from_utf8_lossy(&out.stdout).into_owned());
    evidence(format!("scan-false-positive --lean-path eval: {status}"));
    assert!(
        status.success() && !log.contains("--lean-path cannot evaluate"),
        "--lean-path must still escape a workspace the scan merely suspects \
         ({status}):\n{log}"
    );
    // The control pair: the same file under a caller LEAN_PATH holding only an EMPTY
    // dir still takes the fallback — the gate keys on the SHADOW, not on LEAN_PATH
    // being set or on the import being explicit.
    let clean_dir = f.root.join("clean-lp");
    fs::create_dir_all(&clean_dir).unwrap();
    let (status, log) = eval_with_env_lp("CoreImp.lean", clean_dir.as_path());
    evidence(format!("unshadowed toolchain-only eval: {status}"));
    assert!(
        status.success()
            && log.contains("on the caller's path, since its imports need only the toolchain"),
        "an explicit builtin import with no shadow must still take the fallback \
         ({status}):\n{log}"
    );
    // 3. The named escape works: the same file evaluates past the same broken project
    //    when --lean-path supplies an explicit search path — a DEDICATED EMPTY dir, not
    //    the poisoned fixture root, so the pass proves the flag's bypass rather than
    //    whatever the root happens to hold. The flag arm sits ABOVE the gate and resolves
    //    nothing, so beside phase 3's pass there is NO fallback warning and no swallowed
    //    resolver cause anywhere in the log: that absence is what tells this arm from
    //    phase 2's, whose pass carries the warning.
    let escape_lp = f.root.join("escape-lp");
    fs::create_dir_all(&escape_lp).unwrap();
    let (status, log) = eval("Core.lean", Some(escape_lp.as_path()));
    evidence(format!("escape eval: {status}"));
    let gated = non_warning_lines(&log);
    assert!(
        status.success()
            && !gated.contains("fail-closed eval gate")
            && !log.contains("on the caller's path, since its imports need only the toolchain")
            && !log.contains("non-UTF8 LEAN_PATH is unsupported"),
        "--lean-path must bypass the gate with no resolve underneath: no gate block, no \
         fallback warning, no resolver cause anywhere ({status}):\n{log}"
    );
}

/// The `:` rule belongs to the module search-path BUILDER for a configured project: a
/// `:`-carrying project path with an explicit target fails with the lake-entry rule's
/// NAMED error. WHICH layer refuses a separator path may move (an up-front derivation is
/// a legitimate future), so this pin asserts the module entry rule's text without
/// forbidding any other layer's — the entry-never-refuses property lives in
/// `colon_path_no_config_build_reaches_its_own_refusal`, the test that is red when
/// `run_build` derives its own dir fatally at the entry.
#[test]
fn colon_path_build_fails_on_the_module_entry_rule() {
    let _serial = LIFECYCLE_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    // The shared no-config-root setup: with the fixture kit's root `lakefile.toml` shed,
    // a root-walking derivation could not rebind `sep:proj` to a configured ancestor and
    // fail for a reason unrelated to the `:` rule this test pins.
    let (f, proj) = colon_fixture("sep:proj");
    fs::write(
        proj.join("lakefile.toml"),
        "name = \"app\"\n[[lean_lib]]\nname = \"App\"\n",
    )
    .unwrap();
    fs::write(proj.join("App.lean"), "def appValue : Nat := 1\n").unwrap();
    let mut cmd = f.command();
    cmd.args(["build", "--project-dir", "sep:proj", "App"]);
    cmd.env("TURBO_LEAN_NO_DAEMON", "1");
    cmd.env_remove("LEAN_PATH");
    let out = f.run(cmd);
    let log = String::from_utf8_lossy(&out.stdout).into_owned();
    evidence(format!("colon-path build: {}", out.status));
    // Non-warning lines only: `warn_declared_absent_skip_once` prints the SAME
    // "cannot be a LEAN_PATH entry" words for this very fixture (the project's own
    // declared lib dir is absent under a `:` path), so an unscoped contains() would pass
    // on the warning with the build's refusal never read.
    let gated = non_warning_lines(&log);
    assert!(
        !out.status.success() && gated.contains("cannot be a LEAN_PATH entry"),
        "a ':'-path module build must fail with the lake-entry rule's named error ({}):\n{log}",
        out.status
    );
}

/// The build's own dir derivation is NON-fatal whatever the path spelling: a NO-CONFIG
/// project under a `:`-carrying dir must reach the build's OWN refusal ("missing Lake
/// configuration for full build"), never the entry's path-list refusal — a cache-hit or
/// read-only build on such a path must finish, and this arm is the cheapest proof that the
/// entry refuses nothing. Red when `run_build` derives its own dir FATALLY at the entry
/// (an entry-point `absolute_project_dir?`), under which the entry text appears and the
/// config refusal is never reached.
#[test]
fn colon_path_no_config_build_reaches_its_own_refusal() {
    let _serial = LIFECYCLE_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let (f, proj) = colon_fixture("sep:cfgless");
    // Premise guard, scoped to what it can check: no ancestor INSIDE the fixture carries
    // a Lake config (the `take_while` stops at `f.root`), so a future root-WALKING
    // derivation (`find_project_root`-shaped) finds nothing to bind `sep:cfgless` to
    // within the fixture. Folders ABOVE the fixture root are the host's and unchecked —
    // a TMPDIR placed inside a Lake package would still rebind such a walk.
    for anc in proj.ancestors().take_while(|a| a.starts_with(&f.root)) {
        assert!(
            !anc.join("lakefile.toml").exists() && !anc.join("lakefile.lean").exists(),
            "fixture premise: a configured ancestor would rebind the no-config build: {}",
            anc.display()
        );
    }
    let mut cmd = f.command();
    cmd.args(["build", "--project-dir", "sep:cfgless"]);
    cmd.env("TURBO_LEAN_NO_DAEMON", "1");
    cmd.env_remove("LEAN_PATH");
    let out = f.run(cmd);
    let log = String::from_utf8_lossy(&out.stdout).into_owned();
    evidence(format!("no-config colon build: {}", out.status));
    // Non-warning lines only, in BOTH directions: a skip warning could carry separator
    // wording this test must not read as the entry refusing.
    let gated = non_warning_lines(&log);
    assert!(
        !out.status.success()
            && gated.contains("missing Lake configuration")
            && !gated.contains("a path-list separator"),
        "a no-config build must reach its own missing-config refusal, past the entry ({}):\n{log}",
        out.status
    );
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
    for elan_tc in [None, Some(FIXTURE_TOOLCHAIN)] {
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
