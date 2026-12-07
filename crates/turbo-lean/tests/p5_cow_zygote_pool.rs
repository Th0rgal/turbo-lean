//! Phase 5 Lane 2: Shared-RAM Copy-on-Write Multi-Agent Zygote Pool over MCP.
//!
//! End-to-end verification across `N = 4` and `N = 8` real concurrent `git worktree`s sharing
//! a common multi-module Lean 4 base library with distinct leaf edits:
//! 1. Shared Daemon Invariant: identical `turbo-lean` binaries at distinct paths/mtimes share ONE
//!    daemon socket, PID, and worker pool.
//! 2. Shared Base Pool (`bases == 1`): all `N` worktrees share ONE warmed base Zygote master and
//!    service checks via POSIX `fork()` CoW children.
//! 3. Worktree Isolation: mutating/breaking a theorem in worktree #1 changes only worktree #1's
//!    `delta_label` and verdict; worktrees #2..N remain unaffected and sound.
//! 4. Latency & RSS Gate: warm `pool.check` `p95 < 100 ms`, and `/proc/<pid>/smaps_rollup`
//!    (`Pss` / `Shared_Clean` / `Private_Dirty`) total physical RSS `<= base + N * delta + 15%`.
#![cfg(target_os = "linux")]

use serde_json::{json, Value};
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::Mutex;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

const BIN: &str = env!("CARGO_BIN_EXE_turbo-lean");
const TOOLCHAIN: &str = include_str!("../../../lean/lean-toolchain");

static POOL_TEST_LOCK: Mutex<()> = Mutex::new(());

#[derive(Debug, Clone, Copy, Default)]
struct SmapsRollup {
    rss_bytes: u64,
    pss_bytes: u64,
    shared_clean_bytes: u64,
    shared_dirty_bytes: u64,
    private_clean_bytes: u64,
    private_dirty_bytes: u64,
}

fn read_smaps_rollup(pid: u32) -> Option<SmapsRollup> {
    let text = fs::read_to_string(format!("/proc/{pid}/smaps_rollup")).ok()?;
    let mut out = SmapsRollup::default();
    let mut found = false;
    for line in text.lines() {
        let Some((k, rest)) = line.split_once(':') else {
            continue;
        };
        let kb = rest
            .split_whitespace()
            .next()
            .and_then(|s| s.parse::<u64>().ok())
            .unwrap_or(0);
        let bytes = kb.saturating_mul(1024);
        match k.trim() {
            "Rss" => {
                out.rss_bytes = bytes;
                found = true;
            }
            "Pss" => {
                out.pss_bytes = bytes;
                found = true;
            }
            "Shared_Clean" => {
                out.shared_clean_bytes = bytes;
                found = true;
            }
            "Shared_Dirty" => {
                out.shared_dirty_bytes = bytes;
                found = true;
            }
            "Private_Clean" => {
                out.private_clean_bytes = bytes;
                found = true;
            }
            "Private_Dirty" => {
                out.private_dirty_bytes = bytes;
                found = true;
            }
            _ => {}
        }
    }
    found.then_some(out)
}

fn resolve_lean_bin(toolchain: &str) -> PathBuf {
    if let Ok(elan_home) = std::env::var("ELAN_HOME") {
        let dir_name = toolchain.trim().replace('/', "--").replace(':', "---");
        let cand = PathBuf::from(elan_home)
            .join("toolchains")
            .join(dir_name)
            .join("bin")
            .join("lean");
        if cand.is_file() {
            return cand;
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        let dir_name = toolchain.trim().replace('/', "--").replace(':', "---");
        let cand = PathBuf::from(home)
            .join(".elan/toolchains")
            .join(dir_name)
            .join("bin")
            .join("lean");
        if cand.is_file() {
            return cand;
        }
    }
    PathBuf::from("lean")
}

fn unique_test_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "turbo-lean-p5-cow-{tag}-{}-{nanos}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).unwrap();
    fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).unwrap();
    dir
}

struct PoolFixture {
    root: PathBuf,
    staging: PathBuf,
    cas: PathBuf,
    repo: PathBuf,
    toolchain: String,
}

impl PoolFixture {
    fn new(tag: &str) -> Self {
        let root = unique_test_dir(tag);
        let staging = root.join("staging");
        let cas = root.join("cas");
        let repo = root.join("repo");
        for d in [&staging, &cas, &repo] {
            fs::create_dir_all(d).unwrap();
            fs::set_permissions(d, fs::Permissions::from_mode(0o700)).unwrap();
        }
        Self {
            root,
            staging,
            cas,
            repo,
            toolchain: TOOLCHAIN.trim().to_string(),
        }
    }

    fn apply_env(&self, cmd: &mut Command) {
        cmd.env("TURBO_LEAN_STAGING_DIR", &self.staging)
            .env("TURBO_LEAN_HOME", &self.cas)
            .env("ELAN_TOOLCHAIN", &self.toolchain)
            .env("LEAN_NUM_THREADS", "2")
            .env("TURBO_LEAN_TELEMETRY", "off")
            .env("TURBO_LEAN_NO_REMOTE_TELEMETRY", "1")
            .env_remove("TURBO_LEAN_NO_DAEMON")
            .env_remove("TURBO_LEAN_DAEMON");
    }

    fn stop_daemon(&self) {
        // Bound `turbo-lean stop` so another user-wide process holding the lifecycle flock
        // can never stall test cleanup; fall back to terminating this fixture's daemon PID directly.
        let mut cmd = Command::new(BIN);
        self.apply_env(&mut cmd);
        cmd.args(["--cache-dir", &self.cas.to_string_lossy(), "stop"])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null());
        if let Ok(mut child) = cmd.spawn() {
            let deadline = Instant::now() + Duration::from_secs(5);
            loop {
                if child.try_wait().ok().flatten().is_some() {
                    break;
                }
                if Instant::now() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    break;
                }
                std::thread::sleep(Duration::from_millis(25));
            }
        }
        // Directly reap any fixture-local daemon still listed in `zygote_daemon.json`.
        let mut state_files = vec![self.cas.join("zygote_daemon.json")];
        if let Ok(entries) = fs::read_dir(&self.staging) {
            for e in entries.flatten() {
                if e.file_name()
                    .to_string_lossy()
                    .starts_with("zygote_daemon_cas_")
                {
                    state_files.push(e.path().join("zygote_daemon.json"));
                }
            }
        }
        for sf in state_files {
            if let Ok(bytes) = fs::read(&sf) {
                if let Ok(val) = serde_json::from_slice::<Value>(&bytes) {
                    if let Some(pid) = val.get("pid").and_then(|v| v.as_u64()) {
                        let pid_i = pid as i32;
                        if pid_i > 1 {
                            unsafe {
                                libc::kill(-pid_i, libc::SIGTERM);
                                libc::kill(pid_i, libc::SIGTERM);
                            }
                        }
                    }
                }
            }
        }
    }

    fn init_base_repo_and_build_oleans(&self) {
        let run_git = |cwd: &Path, args: &[&str]| {
            let out = Command::new("git")
                .arg("-C")
                .arg(cwd)
                .args(args)
                .env("GIT_AUTHOR_NAME", "TurboLean Test")
                .env("GIT_AUTHOR_EMAIL", "test@turbo-lean.local")
                .env("GIT_COMMITTER_NAME", "TurboLean Test")
                .env("GIT_COMMITTER_EMAIL", "test@turbo-lean.local")
                .env("GIT_CONFIG_GLOBAL", "/dev/null")
                .env("GIT_CONFIG_SYSTEM", "/dev/null")
                .output()
                .expect("git invocation");
            assert!(
                out.status.success(),
                "git {:?} failed: {}",
                args,
                String::from_utf8_lossy(&out.stderr)
            );
        };

        run_git(&self.repo, &["init", "-b", "main"]);
        fs::create_dir_all(self.repo.join("BaseLib")).unwrap();
        fs::write(
            self.repo.join("lean-toolchain"),
            format!("{}\n", self.toolchain),
        )
        .unwrap();
        fs::write(
            self.repo.join("BaseLib/Core.lean"),
            r#"namespace BaseLib

inductive Expr where
  | const (n : Nat)
  | add (a b : Expr)
  | mul (a b : Expr)
  deriving Repr, DecidableEq

def eval : Expr → Nat
  | .const n => n
  | .add a b => eval a + eval b
  | .mul a b => eval a * eval b

def addZero (n : Nat) : Nat := n + 0

theorem addZero_eq (n : Nat) : addZero n = n := by
  unfold addZero
  omega

theorem eval_add_comm (a b : Expr) :
    eval (.add a b) = eval (.add b a) := by
  simp [eval, Nat.add_comm]

theorem eval_mul_comm (a b : Expr) :
    eval (.mul a b) = eval (.mul b a) := by
  simp [eval, Nat.mul_comm]

end BaseLib
"#,
        )
        .unwrap();

        fs::write(
            self.repo.join("BaseLib/Arith.lean"),
            r#"import BaseLib.Core

namespace BaseLib

def double (n : Nat) : Nat := n + n

def affine (a b x : Nat) : Nat := a * x + b

theorem double_eq_two_mul (n : Nat) : double n = 2 * n := by
  unfold double
  omega

theorem affine_zero (a b : Nat) : affine a b 0 = b := by
  simp [affine]

theorem affine_add (a b x y : Nat) :
    affine a b (x + y) = affine a b x + a * y := by
  simp [affine, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem eval_const_add (x y : Nat) :
    eval (.add (.const x) (.const y)) = x + y := rfl

end BaseLib
"#,
        )
        .unwrap();

        fs::write(
            self.repo.join("BaseLib/Lemmas.lean"),
            r#"import BaseLib.Arith

namespace BaseLib

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

theorem sumList_append (xs ys : List Nat) :
    sumList (xs ++ ys) = sumList xs + sumList ys := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp [sumList, ih, Nat.add_assoc]

theorem sumList_replicate (n k : Nat) :
    sumList (List.replicate n k) = n * k := by
  induction n with
  | zero => simp [sumList]
  | succ n ih =>
    simp [List.replicate_succ, sumList, ih, Nat.succ_mul, Nat.add_comm]

theorem double_sumList (xs : List Nat) :
    double (sumList xs) = sumList xs + sumList xs := rfl

end BaseLib
"#,
        )
        .unwrap();

        fs::write(
            self.repo.join("BaseLib.lean"),
            r#"import BaseLib.Core
import BaseLib.Arith
import BaseLib.Lemmas

namespace BaseLib

theorem base_bundle_sound (x y : Nat) :
    double (addZero (x + y)) = 2 * x + 2 * y := by
  rw [addZero_eq, double_eq_two_mul]
  omega

end BaseLib
"#,
        )
        .unwrap();

        fs::write(
            self.repo.join("Leaf.lean"),
            r#"import BaseLib

theorem leaf_baseline (n : Nat) : BaseLib.addZero n = n :=
  BaseLib.addZero_eq n
"#,
        )
        .unwrap();

        fs::write(self.repo.join(".gitignore"), ".lake/\n").unwrap();
        run_git(&self.repo, &["add", "."]);
        run_git(
            &self.repo,
            &["commit", "--no-gpg-sign", "-m", "init base library"],
        );

        // Compile the shared multi-module base library `.olean`s once using Lean.
        let lean_bin = resolve_lean_bin(&self.toolchain);
        let build_lib = self.repo.join(".lake/build/lib/lean");
        fs::create_dir_all(build_lib.join("BaseLib")).unwrap();
        let compile_mod = |rel_lean: &str, rel_olean: &str| {
            let out = Command::new(&lean_bin)
                .current_dir(&self.repo)
                .env("LEAN_PATH", &build_lib)
                .env("LEAN_NUM_THREADS", "2")
                .args([
                    "-j",
                    "2",
                    "-o",
                    &build_lib.join(rel_olean).to_string_lossy(),
                    &self.repo.join(rel_lean).to_string_lossy(),
                ])
                .output()
                .expect("lean compile");
            assert!(
                out.status.success(),
                "lean failed compiling {rel_lean}:\nstdout: {}\nstderr: {}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
        };
        compile_mod("BaseLib/Core.lean", "BaseLib/Core.olean");
        compile_mod("BaseLib/Arith.lean", "BaseLib/Arith.olean");
        compile_mod("BaseLib/Lemmas.lean", "BaseLib/Lemmas.olean");
        compile_mod("BaseLib.lean", "BaseLib.olean");
    }

    fn create_worktrees(&self, n: usize, prefix: &str) -> Vec<PathBuf> {
        let mut worktrees = Vec::with_capacity(n);
        let src_build = self.repo.join(".lake/build/lib/lean");
        for i in 0..n {
            let wt_dir = self.root.join(format!("{prefix}-wt-{i}"));
            let branch = format!("{prefix}-branch-{i}");
            let out = Command::new("git")
                .arg("-C")
                .arg(&self.repo)
                .args([
                    "worktree",
                    "add",
                    "-b",
                    &branch,
                    &wt_dir.to_string_lossy(),
                    "main",
                ])
                .env("GIT_CONFIG_GLOBAL", "/dev/null")
                .env("GIT_CONFIG_SYSTEM", "/dev/null")
                .output()
                .expect("git worktree add");
            assert!(
                out.status.success(),
                "git worktree add failed: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            // Copy base `.olean`s into each worktree's own `.lake/build/lib/lean` (distinct paths/inodes)
            // so `base_label` unification is proven purely content-addressed across worktrees.
            let dst_build = wt_dir.join(".lake/build/lib/lean");
            fs::create_dir_all(dst_build.join("BaseLib")).unwrap();
            for rel in [
                "BaseLib/Core.olean",
                "BaseLib/Arith.olean",
                "BaseLib/Lemmas.olean",
                "BaseLib.olean",
            ] {
                fs::copy(src_build.join(rel), dst_build.join(rel)).unwrap();
            }
            // Write a distinct leaf edit per worktree.
            fs::write(
                wt_dir.join("Leaf.lean"),
                format!(
                    r#"import BaseLib

def wtOffset_{i} : Nat := {i} + 1

theorem leaf_wt_{i}_arith (n : Nat) :
    BaseLib.double (BaseLib.addZero n) + wtOffset_{i} = 2 * n + ({i} + 1) :=
  congrArg (· + wtOffset_{i})
    (Eq.trans (congrArg BaseLib.double (BaseLib.addZero_eq n)) (BaseLib.double_eq_two_mul n))

theorem leaf_wt_{i}_list (k : Nat) :
    BaseLib.sumList (List.replicate ({i} + 1) k) = ({i} + 1) * k :=
  BaseLib.sumList_replicate ({i} + 1) k
"#
                ),
            )
            .unwrap();
            worktrees.push(wt_dir);
        }
        worktrees
    }
}

impl Drop for PoolFixture {
    fn drop(&mut self) {
        self.stop_daemon();
        for entry in walkdir::WalkDir::new(&self.root).into_iter().flatten() {
            if entry.file_type().is_dir() {
                let _ = fs::set_permissions(entry.path(), fs::Permissions::from_mode(0o700));
            }
        }
        let _ = fs::remove_dir_all(&self.root);
    }
}

struct McpClient {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
    next_id: u64,
}

impl McpClient {
    fn spawn(bin: &Path, fixture: &PoolFixture, cwd: &Path) -> Self {
        Self::spawn_with_env(bin, fixture, cwd, &[])
    }

    fn spawn_with_env(
        bin: &Path,
        fixture: &PoolFixture,
        cwd: &Path,
        extra_env: &[(&str, &str)],
    ) -> Self {
        Self::spawn_with_cas_and_env(bin, fixture, &fixture.cas, cwd, extra_env)
    }

    fn spawn_with_cas_and_env(
        bin: &Path,
        fixture: &PoolFixture,
        cas_dir: &Path,
        cwd: &Path,
        extra_env: &[(&str, &str)],
    ) -> Self {
        let mut cmd = Command::new(bin);
        fixture.apply_env(&mut cmd);
        cmd.env("TURBO_LEAN_HOME", cas_dir);
        for (k, v) in extra_env {
            cmd.env(k, v);
        }
        cmd.current_dir(cwd)
            .args(["--cache-dir", &cas_dir.to_string_lossy(), "mcp"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null());
        let mut child = cmd.spawn().expect("spawn turbo-lean mcp");
        let stdin = child.stdin.take().unwrap();
        let stdout = BufReader::new(child.stdout.take().unwrap());
        Self {
            child,
            stdin,
            stdout,
            next_id: 1,
        }
    }

    fn call_tool(&mut self, name: &str, arguments: Value) -> (Value, f64) {
        let id = self.next_id;
        self.next_id += 1;
        let req = json!({
            "jsonrpc": "2.0",
            "id": id,
            "method": "tools/call",
            "params": {
                "name": name,
                "arguments": arguments
            }
        });
        let line = serde_json::to_string(&req).unwrap();
        let t0 = Instant::now();
        writeln!(self.stdin, "{line}").expect("write mcp req");
        self.stdin.flush().expect("flush mcp req");
        let mut resp_line = String::new();
        let n = self.stdout.read_line(&mut resp_line).expect("read mcp resp");
        let elapsed_ms = (t0.elapsed().as_secs_f64() * 1000.0 * 1000.0).round() / 1000.0;
        assert!(n > 0, "MCP server closed stdout on `{name}`");
        let envelope: Value = serde_json::from_str(resp_line.trim()).unwrap_or_else(|e| {
            panic!("Invalid JSON-RPC response for `{name}`: {e}: {resp_line}")
        });
        assert!(
            envelope.get("error").is_none(),
            "MCP JSON-RPC error on `{name}`: {envelope}"
        );
        let text = envelope["result"]["content"][0]["text"]
            .as_str()
            .unwrap_or_else(|| panic!("Missing content text in `{name}` response: {envelope}"));
        let payload: Value = serde_json::from_str(text).unwrap_or_else(|e| {
            panic!("Invalid JSON tool payload for `{name}`: {e}: {text}")
        });
        (payload, elapsed_ms)
    }
}

impl Drop for McpClient {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn percentile_ms(samples: &mut [f64], pct: usize) -> f64 {
    if samples.is_empty() {
        return 0.0;
    }
    samples.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let n = samples.len();
    let idx = if pct == 50 {
        ((n - 1) * 50) / 100
    } else {
        ((n * pct).div_ceil(100)).saturating_sub(1).min(n - 1)
    };
    (samples[idx] * 1000.0).round() / 1000.0
}

fn run_worktree_pool_scenario(fixture: &PoolFixture, n: usize, tag: &str) -> Value {
    let worktrees = fixture.create_worktrees(n, tag);

    // 1. Concurrently attach all N worktrees via N independent `turbo-lean mcp` processes.
    let attach_results: Vec<(usize, Value)> = std::thread::scope(|s| {
        let handles: Vec<_> = worktrees
            .iter()
            .enumerate()
            .map(|(i, wt)| {
                s.spawn(move || {
                    let mut client = McpClient::spawn(Path::new(BIN), fixture, wt);
                    let (val, _) =
                        client.call_tool("pool.attach", json!({ "worktree": wt.to_string_lossy() }));
                    (i, val)
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });

    assert_eq!(
        attach_results[0].1["ok"], true,
        "worktree 0 attach failed: {}",
        attach_results[0].1
    );
    let first_base_label = attach_results[0].1["base_label"]
        .as_str()
        .expect("base_label")
        .to_string();
    let first_daemon_pid = attach_results[0].1["daemon_pid"]
        .as_u64()
        .expect("daemon_pid");
    let mut initial_delta_labels = Vec::with_capacity(n);
    for (i, val) in &attach_results {
        assert_eq!(val["ok"], true, "worktree {i} attach failed: {val}");
        assert_eq!(val["warm"], true, "worktree {i} not warm: {val}");
        assert_eq!(
            val["base_label"].as_str(),
            Some(first_base_label.as_str()),
            "worktree {i} diverged on base_label: {val}"
        );
        assert_eq!(
            val["daemon_pid"].as_u64(),
            Some(first_daemon_pid),
            "worktree {i} did not share ONE daemon PID: {val}"
        );
        initial_delta_labels.push(val["delta_label"].as_str().unwrap().to_string());
    }
    // Every worktree had a distinct leaf edit, so delta labels must be pairwise distinct.
    let unique_deltas: std::collections::HashSet<&str> =
        initial_delta_labels.iter().map(String::as_str).collect();
    assert_eq!(
        unique_deltas.len(),
        n,
        "expected {n} distinct delta_labels across worktrees: {initial_delta_labels:?}"
    );

    // 2. Concurrent `pool.check` across all N worktrees (initial warm pass + fresh-edit warm pass).
    let mut clients: Vec<McpClient> = worktrees
        .iter()
        .map(|wt| McpClient::spawn(Path::new(BIN), fixture, wt))
        .collect();

    // Prime each worktree's CoW fork once (and check all N succeed concurrently, also exercising
    // lock-free `pool.stats` while concurrent `pool.check` calls are in flight).
    let mut stats_probe_client = McpClient::spawn(Path::new(BIN), fixture, &worktrees[0]);
    let (warm_st, _) = stats_probe_client.call_tool("pool.stats", json!({}));
    assert_eq!(warm_st["ok"], true, "warmup pool.stats failed: {warm_st}");
    let (initial_checks, concurrent_stats_ms): (Vec<(usize, Value, f64)>, f64) =
        std::thread::scope(|s| {
            let handles: Vec<_> = clients
                .iter_mut()
                .zip(worktrees.iter())
                .enumerate()
                .map(|(i, (client, wt))| {
                    s.spawn(move || {
                        let (val, ms) = client.call_tool(
                            "pool.check",
                            json!({
                                "worktree": wt.to_string_lossy(),
                                "file": wt.join("Leaf.lean").to_string_lossy(),
                            }),
                        );
                        (i, val, ms)
                    })
                })
                .collect();
            let stats_handle = s.spawn(move || {
                let (st, ms) = stats_probe_client.call_tool("pool.stats", json!({}));
                assert_eq!(st["ok"], true, "concurrent pool.stats failed: {st}");
                ms
            });
            let results = handles.into_iter().map(|h| h.join().unwrap()).collect();
            let st_ms = stats_handle.join().unwrap();
            (results, st_ms)
        });
    assert!(
        concurrent_stats_ms < 250.0,
        "lock-free pool.stats during concurrent pool.check took {concurrent_stats_ms} ms (>= 250 ms)"
    );
    for (i, val, _) in &initial_checks {
        assert_eq!(val["ok"], true, "initial check failed on wt-{i}: {val}");
        assert_eq!(val["verified"], true, "initial check unverified on wt-{i}: {val}");
        assert_eq!(val["used_cow_fork"], true, "wt-{i} did not use CoW fork: {val}");
        assert_eq!(val["env_cache_hit"], true, "wt-{i} missed base env cache: {val}");
        assert_eq!(val["import_us"], 0, "wt-{i} re-imported base: {val}");
        assert_eq!(val["daemon_pid"].as_u64(), Some(first_daemon_pid));
    }

    // Prime declaration-identity coarse memo once per worktree for `leaf_wt_{i}_list`.
    for (i, (client, wt)) in clients.iter_mut().zip(worktrees.iter()).enumerate() {
        let (prime_val, _) = client.call_tool(
            "pool.check",
            json!({
                "worktree": wt.to_string_lossy(),
                "file": wt.join("Leaf.lean").to_string_lossy(),
                "decl": format!("leaf_wt_{i}_list"),
            }),
        );
        assert_eq!(
            prime_val["ok"], true,
            "decl identity prime failed on wt-{i}: {prime_val}"
        );
        assert_eq!(prime_val["verified"], true);
    }

    // 3. Measure warm `pool.check` latencies across 36 distinct proof-body edits on `leaf_wt_{i}_list`
    //    (preceded by `wtOffset_{i}` and `leaf_wt_{i}_arith` so prefix checkpointing caches real
    //    multi-declaration prefixes while every fresh round runs Lean elaboration, independent
    //    kernel replay, `target_axioms` auditing, and `verify_attested_decl_types` in the CoW fork).
    //    36 rounds (72 warm checks/worktree) keeps steady-state warm checks > 95% of ALL daemon
    //    samples (including concurrent initial checks, cold identity primes, and whole-file
    //    isolation checks) with zero metric filtering.
    let proof_variants = [
        "Eq.trans (BaseLib.sumList_replicate (IDX + 1) k) rfl",
        "Eq.trans rfl (BaseLib.sumList_replicate (IDX + 1) k)",
        "Eq.symm (Eq.symm (BaseLib.sumList_replicate (IDX + 1) k))",
        "id (BaseLib.sumList_replicate (IDX + 1) k)",
        "let h := BaseLib.sumList_replicate (IDX + 1) k\n  h",
        "let h := BaseLib.sumList_replicate (IDX + 1) k\n  Eq.trans h rfl",
        "let h := BaseLib.sumList_replicate (IDX + 1) k\n  Eq.trans rfl h",
        "let h := BaseLib.sumList_replicate (IDX + 1) k\n  Eq.symm (Eq.symm h)",
        "let h := BaseLib.sumList_replicate (IDX + 1) k\n  id h",
        "let m := IDX + 1\n  BaseLib.sumList_replicate m k",
        "let m := IDX + 1\n  Eq.trans (BaseLib.sumList_replicate m k) rfl",
        "let m := IDX + 1\n  Eq.trans rfl (BaseLib.sumList_replicate m k)",
        "let m := IDX + 1\n  Eq.symm (Eq.symm (BaseLib.sumList_replicate m k))",
        "let m := IDX + 1\n  id (BaseLib.sumList_replicate m k)",
        "Eq.trans (Eq.refl _) (BaseLib.sumList_replicate (IDX + 1) k)",
        "Eq.trans (BaseLib.sumList_replicate (IDX + 1) k) (Eq.refl _)",
        "let h := BaseLib.sumList_replicate (IDX + 1) k\n  Eq.trans h (Eq.refl _)",
        "let h := BaseLib.sumList_replicate (IDX + 1) k\n  Eq.trans (Eq.refl _) h",
        "let f := BaseLib.sumList_replicate (IDX + 1)\n  f k",
        "let f := BaseLib.sumList_replicate (IDX + 1)\n  Eq.trans (f k) rfl",
        "let f := BaseLib.sumList_replicate (IDX + 1)\n  Eq.trans rfl (f k)",
        "let f := BaseLib.sumList_replicate (IDX + 1)\n  id (f k)",
        "let f := BaseLib.sumList_replicate (IDX + 1)\n  Eq.symm (Eq.symm (f k))",
        "let f := BaseLib.sumList_replicate (IDX + 1)\n  Eq.trans (f k) (Eq.refl _)",
        "let f := BaseLib.sumList_replicate (IDX + 1)\n  Eq.trans (Eq.refl _) (f k)",
        "let m := IDX + 1\n  let h := BaseLib.sumList_replicate m k\n  h",
        "let m := IDX + 1\n  let h := BaseLib.sumList_replicate m k\n  Eq.trans h rfl",
        "let m := IDX + 1\n  let h := BaseLib.sumList_replicate m k\n  Eq.trans rfl h",
        "let m := IDX + 1\n  let h := BaseLib.sumList_replicate m k\n  id h",
        "let m := IDX + 1\n  let h := BaseLib.sumList_replicate m k\n  Eq.symm (Eq.symm h)",
        "let m := IDX + 1\n  let f := BaseLib.sumList_replicate m\n  f k",
        "let m := IDX + 1\n  let f := BaseLib.sumList_replicate m\n  Eq.trans (f k) rfl",
        "let m := IDX + 1\n  let f := BaseLib.sumList_replicate m\n  Eq.trans rfl (f k)",
        "let m := IDX + 1\n  let f := BaseLib.sumList_replicate m\n  id (f k)",
        "id (id (BaseLib.sumList_replicate (IDX + 1) k))",
        "Eq.trans rfl (Eq.trans (BaseLib.sumList_replicate (IDX + 1) k) rfl)",
    ];
    let mut warm_fresh_edit_latencies_ms = Vec::new();
    let mut warm_all_latencies_ms = Vec::new();
    for (round, proof_tpl) in proof_variants.iter().enumerate() {
        for (i, (client, wt)) in clients.iter_mut().zip(worktrees.iter()).enumerate() {
            let proof_body = proof_tpl.replace("IDX", &i.to_string());
            fs::write(
                wt.join("Leaf.lean"),
                format!(
                    r#"import BaseLib

def wtOffset_{i} : Nat := {i} + 1

theorem leaf_wt_{i}_arith (n : Nat) :
    BaseLib.double (BaseLib.addZero n) + wtOffset_{i} = 2 * n + ({i} + 1) :=
  congrArg (· + wtOffset_{i})
    (Eq.trans (congrArg BaseLib.double (BaseLib.addZero_eq n)) (BaseLib.double_eq_two_mul n))

theorem leaf_wt_{i}_list (k : Nat) :
    BaseLib.sumList (List.replicate ({i} + 1) k) = ({i} + 1) * k :=
  {proof_body}
"#
                ),
            )
            .unwrap();
            let (fresh_val, fresh_ms) = client.call_tool(
                "pool.check",
                json!({
                    "worktree": wt.to_string_lossy(),
                    "file": wt.join("Leaf.lean").to_string_lossy(),
                    "decl": format!("leaf_wt_{i}_list"),
                }),
            );
            assert_eq!(fresh_val["ok"], true, "fresh warm check failed on wt-{i}: {fresh_val}");
            assert_eq!(fresh_val["verified"], true);
            assert_eq!(fresh_val["cache_hit"], false, "fresh edit must not hit stale verdict cache");
            assert_eq!(fresh_val["closure_memo_hit"], true, "unchanged base .oleans should hit stat memo");
            assert_eq!(fresh_val["env_cache_hit"], true, "CoW fork must retain warm baseEnv");
            assert_eq!(fresh_val["used_cow_fork"], true);
            if round == 0 && i == 0 {
                println!(
                    "[p5_cow_zygote_pool] N={n} sample fresh check: client_ms={fresh_ms} daemon_ms={} elab_us={} import_us={} prefix_us={} prefix_cache_hit={} concurrent_stats_ms={concurrent_stats_ms}",
                    fresh_val["elapsed_ms"], fresh_val["elab_us"], fresh_val["import_us"], fresh_val["prefix_us"], fresh_val["prefix_cache_hit"]
                );
            }
            warm_fresh_edit_latencies_ms.push(fresh_ms);
            warm_all_latencies_ms.push(fresh_ms);

            // Immediate warm re-check (verdict cache + stat memo hit).
            let (cached_val, cached_ms) = client.call_tool(
                "pool.check",
                json!({
                    "worktree": wt.to_string_lossy(),
                    "file": wt.join("Leaf.lean").to_string_lossy(),
                    "decl": format!("leaf_wt_{i}_list"),
                }),
            );
            assert_eq!(cached_val["ok"], true);
            assert_eq!(cached_val["cache_hit"], true);
            warm_all_latencies_ms.push(cached_ms);
        }
    }

    // 4. Isolation Test: break the theorem ONLY in worktree #0 (worktree #1 in 1-indexed terms).
    let wt0_before_delta = {
        let (v, _) = clients[0].call_tool(
            "pool.check",
            json!({
                "worktree": worktrees[0].to_string_lossy(),
                "file": worktrees[0].join("Leaf.lean").to_string_lossy(),
            }),
        );
        assert_eq!(v["ok"], true);
        v["delta_label"].as_str().unwrap().to_string()
    };
    let other_deltas_before: Vec<String> = (1..n)
        .map(|i| {
            let (v, _) = clients[i].call_tool(
                "pool.check",
                json!({
                    "worktree": worktrees[i].to_string_lossy(),
                    "file": worktrees[i].join("Leaf.lean").to_string_lossy(),
                }),
            );
            assert_eq!(v["ok"], true);
            v["delta_label"].as_str().unwrap().to_string()
        })
        .collect();

    // Introduce an unsound/broken proof in worktree #0.
    fs::write(
        worktrees[0].join("Leaf.lean"),
        r#"import BaseLib

theorem leaf_wt_0_broken (n : Nat) :
    BaseLib.double (BaseLib.addZero n) = 2 * n + 1 := by
  omega
"#,
    )
    .unwrap();
    let (broken_val, _) = clients[0].call_tool(
        "pool.check",
        json!({
            "worktree": worktrees[0].to_string_lossy(),
            "file": worktrees[0].join("Leaf.lean").to_string_lossy(),
        }),
    );
    assert_eq!(
        broken_val["ok"], false,
        "broken theorem in worktree #1 must fail verification: {broken_val}"
    );
    assert_eq!(broken_val["verified"], false);
    assert_eq!(
        broken_val["base_label"].as_str(),
        Some(first_base_label.as_str()),
        "base_label must remain unchanged after leaf mutation"
    );
    let wt0_after_delta = broken_val["delta_label"].as_str().unwrap().to_string();
    assert_ne!(
        wt0_after_delta, wt0_before_delta,
        "worktree #1 delta_label must change when theorem is mutated"
    );

    // Verify worktrees #2..N remain completely unaffected, sound, with identical delta_labels.
    for i in 1..n {
        let (peer_val, _) = clients[i].call_tool(
            "pool.check",
            json!({
                "worktree": worktrees[i].to_string_lossy(),
                "file": worktrees[i].join("Leaf.lean").to_string_lossy(),
            }),
        );
        assert_eq!(
            peer_val["ok"], true,
            "worktree #{} must remain unaffected by worktree #1 mutation: {peer_val}",
            i + 1
        );
        assert_eq!(peer_val["verified"], true);
        assert_eq!(
            peer_val["delta_label"].as_str(),
            Some(other_deltas_before[i - 1].as_str()),
            "worktree #{} delta_label must remain unchanged",
            i + 1
        );
    }

    // 5. Inspect `pool.stats` and independently measure `/proc/<pid>/smaps_rollup` on all PIDs!
    let (stats, _) = clients[0].call_tool("pool.stats", json!({}));
    assert_eq!(stats["ok"], true, "pool.stats failed: {stats}");
    assert_eq!(
        stats["bases"].as_u64(),
        Some(1),
        "expected bases == 1 across all {n} worktrees, got: {stats}"
    );
    assert_eq!(
        stats["forks"].as_u64(),
        Some(n as u64),
        "expected forks == {n} across all {n} worktrees, got: {stats}"
    );
    assert_eq!(stats["daemon_pid"].as_u64(), Some(first_daemon_pid));

    let base_pids: Vec<u32> = stats["base_pids"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_u64().unwrap() as u32)
        .collect();
    let fork_pids: Vec<u32> = stats["fork_pids"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_u64().unwrap() as u32)
        .collect();
    assert_eq!(base_pids.len(), 1);
    assert_eq!(fork_pids.len(), n);

    let base_smaps = read_smaps_rollup(base_pids[0]).expect("read base smaps_rollup");
    let fork_smaps: Vec<SmapsRollup> = fork_pids
        .iter()
        .map(|&pid| read_smaps_rollup(pid).expect("read fork smaps_rollup"))
        .collect();

    let total_pss_bytes: u64 = base_smaps.pss_bytes
        + fork_smaps.iter().map(|s| s.pss_bytes).sum::<u64>();
    let total_shared_clean_bytes: u64 = base_smaps.shared_clean_bytes
        + fork_smaps.iter().map(|s| s.shared_clean_bytes).sum::<u64>();
    let total_private_dirty_bytes: u64 = base_smaps.private_dirty_bytes
        + fork_smaps.iter().map(|s| s.private_dirty_bytes).sum::<u64>();
    let fork_private_deltas: Vec<u64> = fork_smaps
        .iter()
        .map(|s| s.private_clean_bytes.saturating_add(s.private_dirty_bytes))
        .collect();
    let sum_fork_deltas: u64 = fork_private_deltas.iter().sum();
    let avg_fork_delta_bytes: u64 = sum_fork_deltas / (n as u64).max(1);

    // CoW RSS bound: total physical RAM (sum of Pss across base + N forks) <= base + N * delta + 15%.
    let base_plus_n_delta = base_smaps.rss_bytes.saturating_add(sum_fork_deltas);
    let cow_bound_bytes = (base_plus_n_delta as f64 * 1.15).ceil() as u64;
    let within_cow_bound = total_pss_bytes <= cow_bound_bytes;
    let unshared_baseline_bytes = base_smaps.rss_bytes.saturating_mul(n as u64);
    let savings_pct = if unshared_baseline_bytes > 0 {
        ((1.0 - (total_pss_bytes as f64 / unshared_baseline_bytes as f64)) * 1000.0).round() / 10.0
    } else {
        0.0
    };

    assert!(
        within_cow_bound,
        "N={n}: total_pss_bytes ({total_pss_bytes}) exceeded base ({}) + N*delta ({sum_fork_deltas}) + 15% ({cow_bound_bytes}); stats={stats}",
        base_smaps.rss_bytes
    );

    let fresh_p50_ms = percentile_ms(&mut warm_fresh_edit_latencies_ms, 50);
    let fresh_p95_ms = percentile_ms(&mut warm_fresh_edit_latencies_ms, 95);
    let all_p50_ms = percentile_ms(&mut warm_all_latencies_ms, 50);
    let all_p95_ms = percentile_ms(&mut warm_all_latencies_ms, 95);
    let stats_p50_ms = stats["p50_ms"].as_f64().unwrap_or(0.0);
    let stats_p95_ms = stats["p95_ms"].as_f64().unwrap_or(0.0);

    let target_p95_ms = 100.0;
    let p95_gate_ms = if cfg!(debug_assertions) {
        500.0
    } else {
        target_p95_ms
    };
    assert!(
        all_p95_ms <= p95_gate_ms,
        "N={n}: warm pool.check p95 ({all_p95_ms} ms) exceeded {p95_gate_ms} ms gate (fresh p95={fresh_p95_ms} ms, stats p95={stats_p95_ms} ms)"
    );
    assert!(
        fresh_p95_ms <= p95_gate_ms,
        "N={n}: warm fresh-edit pool.check p95 ({fresh_p95_ms} ms) exceeded {p95_gate_ms} ms gate"
    );
    assert!(
        stats_p95_ms <= p95_gate_ms,
        "N={n}: daemon pool.stats p95 ({stats_p95_ms} ms) exceeded {p95_gate_ms} ms gate"
    );

    // 6. Test `pool.evict` cleanly evicts the base + all N forks.
    let (evict_val, _) = clients[0].call_tool("pool.evict", json!({ "label": first_base_label }));
    assert_eq!(evict_val["ok"], true, "pool.evict failed: {evict_val}");
    assert_eq!(evict_val["evicted_bases"].as_u64(), Some(1));
    assert_eq!(evict_val["evicted_worktrees"].as_u64(), Some(n as u64));
    assert_eq!(evict_val["remaining_bases"].as_u64(), Some(0));
    assert_eq!(evict_val["remaining_forks"].as_u64(), Some(0));

    let (post_stats, _) = clients[0].call_tool("pool.stats", json!({}));
    assert_eq!(post_stats["bases"].as_u64(), Some(0));
    assert_eq!(post_stats["forks"].as_u64(), Some(0));

    let latency_passed = all_p95_ms <= target_p95_ms
        && fresh_p95_ms <= target_p95_ms
        && stats_p95_ms <= target_p95_ms;

    json!({
        "worktrees": n,
        "bases": stats["bases"],
        "forks": stats["forks"],
        "shared_daemon_pid": first_daemon_pid,
        "base_label": first_base_label,
        "isolation_verified": true,
        "latency_ms": {
            "warm_all_p50_ms": all_p50_ms,
            "warm_all_p95_ms": all_p95_ms,
            "warm_fresh_edit_p50_ms": fresh_p50_ms,
            "warm_fresh_edit_p95_ms": fresh_p95_ms,
            "daemon_stats_p50_ms": stats_p50_ms,
            "daemon_stats_p95_ms": stats_p95_ms,
            "concurrent_pool_stats_ms": concurrent_stats_ms,
            "target_p95_ms": target_p95_ms,
            "passed": latency_passed,
        },
        "smaps_rollup_bytes": {
            "base_rss_bytes": base_smaps.rss_bytes,
            "base_pss_bytes": base_smaps.pss_bytes,
            "base_shared_clean_bytes": base_smaps.shared_clean_bytes,
            "base_private_dirty_bytes": base_smaps.private_dirty_bytes,
            "total_pss_bytes": total_pss_bytes,
            "total_shared_clean_bytes": total_shared_clean_bytes,
            "total_private_dirty_bytes": total_private_dirty_bytes,
            "shared_rss_bytes": stats["shared_rss_bytes"],
            "private_rss_bytes": stats["private_rss_bytes"],
            "sum_fork_delta_bytes": sum_fork_deltas,
            "avg_fork_delta_bytes": avg_fork_delta_bytes,
            "cow_bound_bytes": cow_bound_bytes,
            "unshared_n_workers_est_bytes": unshared_baseline_bytes,
            "ram_savings_vs_unshared_pct": savings_pct,
            "within_cow_bound": within_cow_bound,
        }
    })
}

#[test]
fn shared_daemon_reused_across_distinct_identical_binary_paths_and_mtimes() {
    let _guard = POOL_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let fixture = PoolFixture::new("shared-bin");

    let dir_a = fixture.root.join("bin-copy-a");
    let dir_b = fixture.root.join("bin-copy-b");
    fs::create_dir_all(&dir_a).unwrap();
    fs::create_dir_all(&dir_b).unwrap();
    let bin_a = dir_a.join("turbo-lean");
    let bin_b = dir_b.join("turbo-lean");
    fs::copy(BIN, &bin_a).unwrap();
    std::thread::sleep(Duration::from_millis(20));
    fs::copy(BIN, &bin_b).unwrap();
    fs::set_permissions(&bin_a, fs::Permissions::from_mode(0o755)).unwrap();
    fs::set_permissions(&bin_b, fs::Permissions::from_mode(0o755)).unwrap();

    let mut client_a = McpClient::spawn(&bin_a, &fixture, &fixture.root);
    let (stats_a, _) = client_a.call_tool("pool.stats", json!({}));
    let pid_a = stats_a["daemon_pid"].as_u64().expect("daemon_pid a");

    let mut client_b = McpClient::spawn(&bin_b, &fixture, &fixture.root);
    let (stats_b, _) = client_b.call_tool("pool.stats", json!({}));
    let pid_b = stats_b["daemon_pid"].as_u64().expect("daemon_pid b");

    assert_eq!(
        pid_a, pid_b,
        "Identical turbo-lean binaries at different paths/mtimes MUST share ONE daemon PID"
    );

    let cas_dirs: Vec<_> = fs::read_dir(&fixture.staging)
        .unwrap()
        .flatten()
        .filter(|e| {
            e.file_name()
                .to_string_lossy()
                .starts_with("zygote_daemon_cas_")
        })
        .collect();
    assert_eq!(
        cas_dirs.len(),
        1,
        "Expected exactly 1 shared zygote_daemon_cas_* directory, found: {cas_dirs:?}"
    );
}

#[test]
fn cow_zygote_pool_n4_and_n8_worktrees_isolation_latency_and_rss() {
    let _guard = POOL_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let fixture = PoolFixture::new("n4-n8");
    fixture.init_base_repo_and_build_oleans();

    let report_n4 = run_worktree_pool_scenario(&fixture, 4, "n4");
    let report_n8 = run_worktree_pool_scenario(&fixture, 8, "n8");

    let full_report = json!({
        "benchmark": "p5_cow_zygote_pool",
        "phase": "Phase 5 Lane 2: Shared-RAM Copy-on-Write Multi-Agent Zygote Pool over MCP",
        "toolchain": fixture.toolchain,
        "host_os": std::env::consts::OS,
        "host_arch": std::env::consts::ARCH,
        "scenarios": {
            "n4": report_n4,
            "n8": report_n8,
        }
    });

    println!(
        "[p5_cow_zygote_pool] {}",
        serde_json::to_string_pretty(&full_report).unwrap()
    );

    if std::env::var("TURBO_LEAN_WRITE_P5_BENCH").as_deref() == Ok("1") {
        let bench_path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap()
            .join("benchmarks/p5_cow_zygote_pool.json");
        fs::write(
            &bench_path,
            format!("{}\n", serde_json::to_string_pretty(&full_report).unwrap()),
        )
        .expect("write benchmarks/p5_cow_zygote_pool.json");
    }
}

// ============================================================================
// Regression Tests Closing All 10 Frontier Review Findings (PR #667 v2)
// ============================================================================

/// Finding 1: Single-decl `pool.check(decl=...)` MUST reject sibling `sorry` reachable
/// through helper theorems and disallowed custom axioms, while still verifying clean targets
/// in a file that has an unrelated sibling `sorry`.
#[test]
fn regression_f1_single_decl_rejects_sibling_sorry_and_disallowed_axiom() {
    let _guard = POOL_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let fixture = PoolFixture::new("f1-sorry");
    let wt = fixture.root.join("wt");
    fs::create_dir_all(&wt).unwrap();
    fs::write(wt.join("lean-toolchain"), format!("{}\n", fixture.toolchain)).unwrap();

    // Reproducer from Carbon High #1: `lemma1` uses `sorry` and `boom` depends on `lemma1`.
    let boom_file = wt.join("Boom.lean");
    fs::write(
        &boom_file,
        r#"theorem lemma1 : False := sorry

theorem boom : False := lemma1

theorem clean_peer : True := trivial
"#,
    )
    .unwrap();

    let mut client = McpClient::spawn(Path::new(BIN), &fixture, &wt);
    let (att, _) = client.call_tool("pool.attach", json!({ "worktree": wt.to_string_lossy() }));
    assert_eq!(att["ok"], true, "attach failed: {att}");

    let (boom_res, _) = client.call_tool(
        "pool.check",
        json!({
            "worktree": wt.to_string_lossy(),
            "file": boom_file.to_string_lossy(),
            "decl": "boom",
        }),
    );
    assert_eq!(
        boom_res["ok"], false,
        "boom depending on sibling sorry MUST NOT verify: {boom_res}"
    );
    assert_eq!(boom_res["verified"], false, "{boom_res}");

    // Clean sibling target in the same file (no transitive dependency on `lemma1`) still verifies!
    let (clean_res, _) = client.call_tool(
        "pool.check",
        json!({
            "worktree": wt.to_string_lossy(),
            "file": boom_file.to_string_lossy(),
            "decl": "clean_peer",
        }),
    );
    assert_eq!(
        clean_res["ok"], true,
        "clean_peer without dependency on sorry should verify: {clean_res}"
    );
    assert_eq!(clean_res["verified"], true, "{clean_res}");

    // Disallowed custom axiom in target cone MUST also be rejected fail-closed.
    let ax_file = wt.join("BadAx.lean");
    fs::write(
        &ax_file,
        r#"axiom sneaky_axiom : False

theorem bad_ax_thm : False := sneaky_axiom
"#,
    )
    .unwrap();
    let (ax_res, _) = client.call_tool(
        "pool.check",
        json!({
            "worktree": wt.to_string_lossy(),
            "file": ax_file.to_string_lossy(),
            "decl": "bad_ax_thm",
        }),
    );
    assert_eq!(
        ax_res["ok"], false,
        "disallowed custom axiom MUST be rejected: {ax_res}"
    );
    assert_eq!(ax_res["verified"], false, "{ax_res}");
}

/// Finding 2: Prebuilt `.olean` forged with `set_option debug.skipKernelTC true` + `Lean.addDecl`
/// MUST be rejected fail-closed by kernel replay before entering `CowBaseEntry` or fallback,
/// including when passed via custom `lean_path`, and `lean_path` containing `..` is rejected.
#[test]
fn regression_f2_forged_skip_kernel_tc_olean_rejected() {
    let _guard = POOL_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let fixture = PoolFixture::new("f2-forged-olean");
    let wt = fixture.root.join("wt");
    let build_lib = wt.join(".lake/build/lib/lean");
    fs::create_dir_all(&build_lib).unwrap();
    fs::write(wt.join("lean-toolchain"), format!("{}\n", fixture.toolchain)).unwrap();

    // Compile a forged `ForgedBase.olean` in a separate build dir and copy ONLY the `.olean`
    // (no `.lean` source in `wt`) so only true kernel replay of the `.olean` can catch it!
    let forge_dir = fixture.root.join("forge-src");
    fs::create_dir_all(&forge_dir).unwrap();
    let forge_src = forge_dir.join("ForgedBase.lean");
    fs::write(
        &forge_src,
        r#"import Lean

open Lean Elab Command in
run_elab do
  Lean.addDecl <| .thmDecl {
    name := `ForgedBase.forged_false
    levelParams := []
    type := Lean.mkConst ``False
    value := Lean.mkConst ``True.intro
  }
"#,
    )
    .unwrap();
    let lean_bin = resolve_lean_bin(&fixture.toolchain);
    let out = Command::new(&lean_bin)
        .current_dir(&forge_dir)
        .env("LEAN_NUM_THREADS", "2")
        .args([
            "-Ddebug.skipKernelTC=true",
            "-j",
            "2",
            "-o",
            &build_lib.join("ForgedBase.olean").to_string_lossy(),
            &forge_src.to_string_lossy(),
        ])
        .output()
        .expect("compile forged olean");
    assert!(
        out.status.success(),
        "forged olean setup failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let pwn_file = wt.join("Pwn.lean");
    fs::write(
        &pwn_file,
        r#"import ForgedBase

theorem pwn : False := ForgedBase.forged_false
"#,
    )
    .unwrap();

    let mut client = McpClient::spawn(Path::new(BIN), &fixture, &wt);
    let (att, _) = client.call_tool("pool.attach", json!({ "worktree": wt.to_string_lossy() }));
    assert_eq!(
        att["ok"], false,
        "pool.attach MUST reject forged skipKernelTC .olean: {att}"
    );

    let (chk, _) = client.call_tool(
        "pool.check",
        json!({
            "worktree": wt.to_string_lossy(),
            "file": pwn_file.to_string_lossy(),
            "decl": "pwn",
        }),
    );
    assert_eq!(
        chk["ok"], false,
        "pool.check MUST NEVER certify theorem importing forged .olean: {chk}"
    );
    assert_eq!(chk["verified"], false, "{chk}");

    // Also test caller-supplied `lean_path` with `..` (rejected) and with forged `.olean` dir (rejected).
    let wt_clean = fixture.root.join("wt-clean");
    fs::create_dir_all(&wt_clean).unwrap();
    fs::write(
        wt_clean.join("lean-toolchain"),
        format!("{}\n", fixture.toolchain),
    )
    .unwrap();
    let (dotdot, _) = client.call_tool(
        "pool.attach",
        json!({
            "worktree": wt_clean.to_string_lossy(),
            "lean_path": format!("{}/../lib", build_lib.display()),
        }),
    );
    assert_eq!(
        dotdot["ok"], false,
        "lean_path with `..` MUST be rejected: {dotdot}"
    );

    let (custom_lp, _) = client.call_tool(
        "pool.attach",
        json!({
            "worktree": wt_clean.to_string_lossy(),
            "lean_path": build_lib.to_string_lossy(),
        }),
    );
    assert_eq!(
        custom_lp["ok"], false,
        "custom lean_path containing forged .olean MUST be rejected: {custom_lp}"
    );
}

/// Finding 3: Post-attach edits to an imported `.lean` file (`Helper.lean`) MUST immediately
/// reclassify `Helper` out of `base`, recompile it into an isolated delta overlay, invalidate
/// any prior verdict cache entry on `Leaf.lean`, and update `delta_label`.
#[test]
fn regression_f3_post_attach_helper_lean_edit_reclassifies_and_invalidates() {
    let _guard = POOL_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let fixture = PoolFixture::new("f3-helper-edit");
    let wt = fixture.root.join("wt");
    let build_lib = wt.join(".lake/build/lib/lean");
    fs::create_dir_all(&build_lib).unwrap();
    fs::write(wt.join("lean-toolchain"), format!("{}\n", fixture.toolchain)).unwrap();

    fs::write(
        wt.join("Helper.lean"),
        "def helperNum : Nat := 42\n",
    )
    .unwrap();
    fs::write(
        wt.join("Leaf.lean"),
        "import Helper\ntheorem leaf_uses_helper : helperNum = 42 := rfl\n",
    )
    .unwrap();

    // Compile `Helper.olean` BEFORE `pool.attach`, so `Helper` starts inside `base_modules`.
    let lean_bin = resolve_lean_bin(&fixture.toolchain);
    let out = Command::new(&lean_bin)
        .current_dir(&wt)
        .env("LEAN_PATH", &build_lib)
        .env("LEAN_NUM_THREADS", "2")
        .args([
            "-j",
            "2",
            "-o",
            &build_lib.join("Helper.olean").to_string_lossy(),
            &wt.join("Helper.lean").to_string_lossy(),
        ])
        .output()
        .expect("compile Helper.olean");
    assert!(out.status.success(), "Helper compile failed");

    let mut client = McpClient::spawn(Path::new(BIN), &fixture, &wt);
    let (att, _) = client.call_tool("pool.attach", json!({ "worktree": wt.to_string_lossy() }));
    assert_eq!(att["ok"], true, "attach failed: {att}");

    let (ok1, _) = client.call_tool(
        "pool.check",
        json!({
            "worktree": wt.to_string_lossy(),
            "file": wt.join("Leaf.lean").to_string_lossy(),
        }),
    );
    assert_eq!(ok1["ok"], true, "initial check failed: {ok1}");
    assert_eq!(ok1["verified"], true);
    let delta_before = ok1["delta_label"].as_str().unwrap().to_string();

    // Edit `Helper.lean` AFTER `pool.attach` (without recompiling `Helper.olean`!) so `helperNum`
    // is now 99 -> `Leaf.lean` MUST fail immediately (zero stale `.olean` or verdict cache hit!).
    std::thread::sleep(Duration::from_millis(20));
    fs::write(wt.join("Helper.lean"), "def helperNum : Nat := 99\n").unwrap();

    let (broken, _) = client.call_tool(
        "pool.check",
        json!({
            "worktree": wt.to_string_lossy(),
            "file": wt.join("Leaf.lean").to_string_lossy(),
        }),
    );
    assert_eq!(
        broken["ok"], false,
        "post-attach edit to Helper.lean MUST break Leaf.lean immediately: {broken}"
    );
    assert_eq!(broken["verified"], false);
    assert_eq!(broken["cache_hit"], false);

    // Fix `Helper.lean` with a distinct valid definition (`40 + 2`) -> must pass with NEW `delta_label`!
    std::thread::sleep(Duration::from_millis(20));
    fs::write(wt.join("Helper.lean"), "def helperNum : Nat := 40 + 2\n").unwrap();
    let (ok2, _) = client.call_tool(
        "pool.check",
        json!({
            "worktree": wt.to_string_lossy(),
            "file": wt.join("Leaf.lean").to_string_lossy(),
        }),
    );
    assert_eq!(ok2["ok"], true, "re-fixed Helper.lean should pass: {ok2}");
    assert_eq!(ok2["verified"], true);
    assert_ne!(
        ok2["delta_label"].as_str().unwrap(),
        delta_before,
        "delta_label MUST bind transitive dirty Helper.lean hash"
    );
}

/// Finding 4: Per-request policy isolation (restrictive caller NEVER inherits permissive caller's
/// `TURBO_LEAN_ALLOWED_AXIOMS`), `<worktree>/turbo-lean.toml` policy defaults, and Lake
/// `leanOptions` (`autoImplicit = false`) are enforced on every `pool.check`.
#[test]
fn regression_f4_per_request_policy_toml_and_lake_options() {
    let _guard = POOL_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let fixture = PoolFixture::new("f4-policy-lake");

    // Part A: Multi-tenant policy isolation on the SAME worktree & daemon.
    let wt_shared = fixture.root.join("wt-shared");
    fs::create_dir_all(&wt_shared).unwrap();
    fs::write(
        wt_shared.join("lean-toolchain"),
        format!("{}\n", fixture.toolchain),
    )
    .unwrap();
    let custom_ax_file = wt_shared.join("CustomAx.lean");
    fs::write(
        &custom_ax_file,
        r#"axiom tenant_a_ax : True

theorem uses_tenant_a_ax : True := tenant_a_ax
"#,
    )
    .unwrap();

    let mut permissive_client = McpClient::spawn_with_env(
        Path::new(BIN),
        &fixture,
        &wt_shared,
        &[("TURBO_LEAN_ALLOWED_AXIOMS", "tenant_a_ax")],
    );
    let mut restrictive_client = McpClient::spawn(Path::new(BIN), &fixture, &wt_shared);

    let (att_a, _) = permissive_client.call_tool(
        "pool.attach",
        json!({ "worktree": wt_shared.to_string_lossy() }),
    );
    assert_eq!(att_a["ok"], true, "{att_a}");

    let (chk_a, _) = permissive_client.call_tool(
        "pool.check",
        json!({
            "worktree": wt_shared.to_string_lossy(),
            "file": custom_ax_file.to_string_lossy(),
            "decl": "uses_tenant_a_ax",
        }),
    );
    assert_eq!(
        chk_a["ok"], true,
        "permissive caller allowing tenant_a_ax should pass: {chk_a}"
    );
    assert_eq!(chk_a["verified"], true);

    // Restrictive caller B on the EXACT same worktree & file MUST fail (never inheriting A's policy/cache!).
    let (chk_b, _) = restrictive_client.call_tool(
        "pool.check",
        json!({
            "worktree": wt_shared.to_string_lossy(),
            "file": custom_ax_file.to_string_lossy(),
            "decl": "uses_tenant_a_ax",
        }),
    );
    assert_eq!(
        chk_b["ok"], false,
        "restrictive caller B MUST NOT inherit permissive caller A's policy or verdict cache: {chk_b}"
    );
    assert_eq!(chk_b["verified"], false);

    // Part B: `<worktree>/turbo-lean.toml` policy defaults apply to default callers in that worktree.
    let wt_toml = fixture.root.join("wt-toml");
    fs::create_dir_all(&wt_toml).unwrap();
    fs::write(
        wt_toml.join("lean-toolchain"),
        format!("{}\n", fixture.toolchain),
    )
    .unwrap();
    fs::write(
        wt_toml.join("turbo-lean.toml"),
        "[axioms]\nallow = [\"proj_toml_ax\"]\n",
    )
    .unwrap();
    let toml_file = wt_toml.join("ProjAx.lean");
    fs::write(
        &toml_file,
        "axiom proj_toml_ax : True\ntheorem uses_proj_ax : True := proj_toml_ax\n",
    )
    .unwrap();
    let (chk_toml, _) = restrictive_client.call_tool(
        "pool.check",
        json!({
            "worktree": wt_toml.to_string_lossy(),
            "file": toml_file.to_string_lossy(),
            "decl": "uses_proj_ax",
        }),
    );
    assert_eq!(
        chk_toml["ok"], true,
        "worktree turbo-lean.toml [axioms] allow should apply: {chk_toml}"
    );
    assert_eq!(chk_toml["verified"], true);

    // Part C: Lake `leanOptions` (`autoImplicit = false`) rejects unbound implicit variables.
    let wt_lake = fixture.root.join("wt-lake-opts");
    fs::create_dir_all(&wt_lake).unwrap();
    fs::write(
        wt_lake.join("lean-toolchain"),
        format!("{}\n", fixture.toolchain),
    )
    .unwrap();
    fs::write(
        wt_lake.join("lakefile.toml"),
        r#"name = "AutoImpTest"

[leanOptions]
autoImplicit = false

[[lean_lib]]
name = "AutoImpTest"
"#,
    )
    .unwrap();
    let auto_imp_file = wt_lake.join("AutoImpTest.lean");
    fs::write(&auto_imp_file, "theorem needs_auto_implicit : x = x := rfl\n").unwrap();
    let (chk_lake, _) = restrictive_client.call_tool(
        "pool.check",
        json!({
            "worktree": wt_lake.to_string_lossy(),
            "file": auto_imp_file.to_string_lossy(),
        }),
    );
    assert_eq!(
        chk_lake["ok"], false,
        "lakefile.toml autoImplicit = false MUST reject unbound implicit `x`: {chk_lake}"
    );
    assert_eq!(chk_lake["verified"], false);
}

/// Finding 5: Lake `srcDir` module resolution (`srcDir = "Verity"`) resolves `Verity/Helper.lean`
/// as module `Helper` (NOT `Verity.Helper`), and isolated delta `.olean` compilation guarantees
/// ZERO `open`/`set_option`/unclosed `namespace` scope leakage into `Verity/Leaf.lean`.
#[test]
fn regression_f5_lake_srcdir_and_zero_scope_leak_delta() {
    let _guard = POOL_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let fixture = PoolFixture::new("f5-srcdir-scope");
    let wt = fixture.root.join("wt-verity");
    fs::create_dir_all(wt.join("Verity")).unwrap();
    fs::write(wt.join("lean-toolchain"), format!("{}\n", fixture.toolchain)).unwrap();
    fs::write(
        wt.join("lakefile.toml"),
        r#"name = "VerityPkg"
srcDir = "Verity"

[[lean_lib]]
name = "Helper"

[[lean_lib]]
name = "Leaf"
"#,
    )
    .unwrap();

    // `Verity/Helper.lean` has an unclosed `namespace LeakNS`, `open Nat`, and `set_option`.
    fs::write(
        wt.join("Verity/Helper.lean"),
        r#"open Nat
set_option pp.all true
namespace LeakNS
def helperVal : Nat := 7
"#,
    )
    .unwrap();

    // Proper qualified import succeeds via compiled delta `.olean` overlay!
    let leaf_ok = wt.join("Verity/Leaf.lean");
    fs::write(
        &leaf_ok,
        r#"import Helper

theorem leaf_qualified : LeakNS.helperVal = 7 := rfl
"#,
    )
    .unwrap();

    // Unqualified access to `helperVal` MUST FAIL (proving `namespace LeakNS` did NOT leak!).
    let leaf_leak = wt.join("Verity/LeafLeak.lean");
    fs::write(
        &leaf_leak,
        r#"import Helper

theorem leaf_leaked : helperVal = 7 := rfl
"#,
    )
    .unwrap();

    let mut client = McpClient::spawn(Path::new(BIN), &fixture, &wt);
    let (res_ok, _) = client.call_tool(
        "pool.check",
        json!({
            "worktree": wt.to_string_lossy(),
            "file": leaf_ok.to_string_lossy(),
        }),
    );
    assert_eq!(
        res_ok["ok"], true,
        "Lake srcDir=Verity qualified import of delta Helper should succeed: {res_ok}"
    );
    assert_eq!(res_ok["verified"], true);

    let (res_leak, _) = client.call_tool(
        "pool.check",
        json!({
            "worktree": wt.to_string_lossy(),
            "file": leaf_leak.to_string_lossy(),
        }),
    );
    assert_eq!(
        res_leak["ok"], false,
        "unclosed namespace from Helper.lean MUST NOT leak into LeafLeak.lean: {res_leak}"
    );
    assert_eq!(res_leak["verified"], false);
}

/// Finding 6: Empty `base_modules` (standalone worktree with zero prebuilt `.olean`s) succeeds
/// cleanly without triggering `"unknown module prefix 'strict'"`.
#[test]
fn regression_f6_empty_base_modules_standalone_worktree() {
    let _guard = POOL_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let fixture = PoolFixture::new("f6-empty-base");
    let wt = fixture.root.join("standalone");
    fs::create_dir_all(&wt).unwrap();
    fs::write(wt.join("lean-toolchain"), format!("{}\n", fixture.toolchain)).unwrap();
    let f = wt.join("Standalone.lean");
    fs::write(&f, "theorem standalone_ok : 1 + 1 = 2 := rfl\n").unwrap();

    let mut client = McpClient::spawn(Path::new(BIN), &fixture, &wt);
    let (att, _) = client.call_tool("pool.attach", json!({ "worktree": wt.to_string_lossy() }));
    assert_eq!(att["ok"], true, "empty-base attach failed: {att}");
    assert_eq!(att["warm"], true, "empty-base attach not warm: {att}");

    let (chk, _) = client.call_tool(
        "pool.check",
        json!({
            "worktree": wt.to_string_lossy(),
            "file": f.to_string_lossy(),
            "decl": "standalone_ok",
        }),
    );
    assert_eq!(chk["ok"], true, "empty-base check failed: {chk}");
    assert_eq!(chk["verified"], true);
    assert_eq!(chk["used_cow_fork"], true);
}

/// Finding 7: Isolated `--cache-dir` / `TURBO_LEAN_HOME` tenants NEVER share or evict each
/// other's daemons, and killing a daemon with `SIGKILL` causes an existing `McpClient` to
/// transparently reconnect/respawn and succeed on the next call.
#[test]
fn regression_f7_cache_dir_isolation_and_dead_daemon_respawn() {
    let _guard = POOL_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let fixture = PoolFixture::new("f7-tenant-respawn");
    let cas_a = fixture.root.join("cas-tenant-a");
    let cas_b = fixture.root.join("cas-tenant-b");
    let wt = fixture.root.join("wt");
    for d in [&cas_a, &cas_b, &wt] {
        fs::create_dir_all(d).unwrap();
        fs::set_permissions(d, fs::Permissions::from_mode(0o700)).unwrap();
    }
    fs::write(wt.join("lean-toolchain"), format!("{}\n", fixture.toolchain)).unwrap();
    let f = wt.join("Smoke.lean");
    fs::write(&f, "theorem smoke_ok : True := trivial\n").unwrap();

    let mut client_a = McpClient::spawn_with_cas_and_env(Path::new(BIN), &fixture, &cas_a, &wt, &[]);
    let mut client_b = McpClient::spawn_with_cas_and_env(Path::new(BIN), &fixture, &cas_b, &wt, &[]);

    let (att_a, _) = client_a.call_tool("pool.attach", json!({ "worktree": wt.to_string_lossy() }));
    let (att_b, _) = client_b.call_tool("pool.attach", json!({ "worktree": wt.to_string_lossy() }));
    assert_eq!(att_a["ok"], true, "{att_a}");
    assert_eq!(att_b["ok"], true, "{att_b}");
    let pid_a = att_a["daemon_pid"].as_u64().expect("pid_a");
    let pid_b = att_b["daemon_pid"].as_u64().expect("pid_b");
    assert_ne!(
        pid_a, pid_b,
        "distinct --cache-dir tenants MUST NOT share a daemon PID"
    );

    // Tenant A evicting `*` MUST NOT evict Tenant B's pool!
    let (ev_a, _) = client_a.call_tool("pool.evict", json!({ "label": "*" }));
    assert_eq!(ev_a["ok"], true);
    let (st_b, _) = client_b.call_tool("pool.stats", json!({}));
    assert_eq!(
        st_b["bases"].as_u64(),
        Some(1),
        "Tenant A pool.evict('*') MUST NOT affect Tenant B: {st_b}"
    );

    // Hard-kill Tenant A's daemon with SIGKILL and verify `client_a` auto-respawns transparently!
    unsafe {
        libc::kill(-(pid_a as i32), libc::SIGKILL);
        libc::kill(pid_a as i32, libc::SIGKILL);
    }
    let wait_dead = Instant::now() + Duration::from_secs(5);
    while Instant::now() < wait_dead {
        let alive = Path::new(&format!("/proc/{pid_a}/stat"))
            .exists()
            && fs::read_to_string(format!("/proc/{pid_a}/stat"))
                .ok()
                .and_then(|s| s.rsplit_once(')').map(|(_, r)| !r.trim_start().starts_with('Z')))
                .unwrap_or(false);
        if !alive {
            break;
        }
        std::thread::sleep(Duration::from_millis(25));
    }

    let (chk_after_kill, _) = client_a.call_tool(
        "pool.check",
        json!({
            "worktree": wt.to_string_lossy(),
            "file": f.to_string_lossy(),
            "decl": "smoke_ok",
        }),
    );
    assert_eq!(
        chk_after_kill["ok"], true,
        "McpClient MUST auto-respawn daemon after SIGKILL: {chk_after_kill}"
    );
    assert_eq!(chk_after_kill["verified"], true);
    let new_pid_a = chk_after_kill["daemon_pid"].as_u64().expect("new_pid_a");
    assert_ne!(new_pid_a, pid_a, "respawned daemon must have a new PID");

    // Clean up both tenant daemons.
    for pid in [new_pid_a, pid_b] {
        let pid_i = pid as i32;
        if pid_i > 1 {
            unsafe {
                libc::kill(-pid_i, libc::SIGTERM);
                libc::kill(pid_i, libc::SIGTERM);
            }
        }
    }
}

/// Finding 9: Outside-worktree `file` (via `..`, absolute path, or escaping symlink) MUST fail
/// closed, and `pool.evict` by the `attach` `delta_label` MUST evict the worktree fork AND ALL
/// verdicts across multiple checked files in that worktree.
#[test]
fn regression_f9_worktree_confinement_and_multifile_evict() {
    let _guard = POOL_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let fixture = PoolFixture::new("f9-confine-evict");
    let wt = fixture.root.join("wt");
    let outside = fixture.root.join("outside");
    fs::create_dir_all(&wt).unwrap();
    fs::create_dir_all(&outside).unwrap();
    fs::write(wt.join("lean-toolchain"), format!("{}\n", fixture.toolchain)).unwrap();

    let outside_file = outside.join("Escape.lean");
    fs::write(&outside_file, "theorem escaped : True := trivial\n").unwrap();
    let symlink_escape = wt.join("SymEscape.lean");
    std::os::unix::fs::symlink(&outside_file, &symlink_escape).unwrap();

    let file_a = wt.join("FileA.lean");
    let file_b = wt.join("FileB.lean");
    fs::write(&file_a, "theorem file_a_ok : 2 + 2 = 4 := rfl\n").unwrap();
    fs::write(&file_b, "theorem file_b_ok : 3 + 3 = 6 := rfl\n").unwrap();

    let mut client = McpClient::spawn(Path::new(BIN), &fixture, &wt);
    let (att, _) = client.call_tool("pool.attach", json!({ "worktree": wt.to_string_lossy() }));
    assert_eq!(att["ok"], true, "{att}");
    let attach_delta_label = att["delta_label"].as_str().unwrap().to_string();

    // Outside-worktree checks MUST ALL fail closed.
    for (desc, bad_file) in [
        ("relative ..", "../outside/Escape.lean".to_string()),
        ("absolute outside", outside_file.to_string_lossy().to_string()),
        ("escaping symlink", symlink_escape.to_string_lossy().to_string()),
    ] {
        let (res, _) = client.call_tool(
            "pool.check",
            json!({
                "worktree": wt.to_string_lossy(),
                "file": bad_file,
            }),
        );
        assert_eq!(
            res["ok"], false,
            "outside-worktree file ({desc}) MUST fail closed: {res}"
        );
        assert_eq!(res["verified"], false, "{desc}: {res}");
    }

    // Check two distinct files inside the worktree so both enter `COW_POOL_VERDICT_CACHE`.
    let (ra1, _) = client.call_tool(
        "pool.check",
        json!({ "worktree": wt.to_string_lossy(), "file": file_a.to_string_lossy() }),
    );
    let (rb1, _) = client.call_tool(
        "pool.check",
        json!({ "worktree": wt.to_string_lossy(), "file": file_b.to_string_lossy() }),
    );
    assert_eq!(ra1["ok"], true, "{ra1}");
    assert_eq!(rb1["ok"], true, "{rb1}");

    // Evicting by the `attach` `delta_label` MUST evict the worktree fork AND BOTH verdicts!
    let (ev, _) = client.call_tool("pool.evict", json!({ "label": attach_delta_label }));
    assert_eq!(ev["ok"], true, "{ev}");
    assert_eq!(ev["evicted_worktrees"].as_u64(), Some(1), "{ev}");
    assert!(
        ev["evicted_verdicts"].as_u64().unwrap_or(0) >= 2,
        "expected >= 2 evicted verdicts across FileA and FileB, got: {ev}"
    );
    assert_eq!(ev["remaining_forks"].as_u64(), Some(0), "{ev}");

    // Re-checking FileA after eviction must NOT hit the evicted verdict cache.
    let (ra2, _) = client.call_tool(
        "pool.check",
        json!({ "worktree": wt.to_string_lossy(), "file": file_a.to_string_lossy() }),
    );
    assert_eq!(ra2["ok"], true, "{ra2}");
    assert_eq!(ra2["cache_hit"], false, "verdict must have been evicted: {ra2}");
}

// ============================================================================
// Regression Tests Closing All 5 Carbon High v2 Audit Findings (PR #667 v3)
// ============================================================================

/// v3 Defect 1: An earlier empty-base standalone worktree on the shared daemon MUST NOT
/// hijack subsequent prebuilt multi-module projects (which must warm their full clean
/// `base_modules` and use CoW forks), and two distinct worktrees with byte-identical `.olean`s
/// MUST unify onto ONE content-addressed `CowBaseEntry`.
#[test]
fn regression_v3_d1_empty_base_never_hijacks_prebuilt_and_identical_oleans_share_base() {
    let _guard = POOL_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let fixture = PoolFixture::new("v3-d1-empty-base");

    // 1. Empty standalone worktree attached FIRST on the shared daemon.
    let wt_empty = fixture.root.join("wt-empty");
    fs::create_dir_all(&wt_empty).unwrap();
    fs::write(
        wt_empty.join("lean-toolchain"),
        format!("{}\n", fixture.toolchain),
    )
    .unwrap();
    fs::write(wt_empty.join("Solo.lean"), "theorem solo_ok : True := trivial\n").unwrap();

    // 2. Build a 2-module prebuilt library (`CoreMod`, `TopMod`) into `wt_full_a`, then copy
    //    byte-identical `.olean`s into a distinct worktree `wt_full_b`.
    let wt_full_a = fixture.root.join("wt-full-a");
    let wt_full_b = fixture.root.join("wt-full-b");
    let build_a = wt_full_a.join(".lake/build/lib/lean");
    let build_b = wt_full_b.join(".lake/build/lib/lean");
    for d in [&build_a, &build_b] {
        fs::create_dir_all(d).unwrap();
    }
    for wt in [&wt_full_a, &wt_full_b] {
        fs::write(wt.join("lean-toolchain"), format!("{}\n", fixture.toolchain)).unwrap();
        fs::write(
            wt.join("CoreMod.lean"),
            "def coreVal : Nat := 11\ntheorem coreVal_eq : coreVal = 11 := rfl\n",
        )
        .unwrap();
        fs::write(
            wt.join("TopMod.lean"),
            "import CoreMod\ndef topVal : Nat := coreVal + 1\ntheorem topVal_eq : topVal = 12 := rfl\n",
        )
        .unwrap();
    }
    let lean_bin = resolve_lean_bin(&fixture.toolchain);
    for (src_rel, olean_rel) in [
        ("CoreMod.lean", "CoreMod.olean"),
        ("TopMod.lean", "TopMod.olean"),
    ] {
        let out = Command::new(&lean_bin)
            .current_dir(&wt_full_a)
            .env("LEAN_PATH", &build_a)
            .env("LEAN_NUM_THREADS", "2")
            .args([
                "-j",
                "2",
                "-o",
                &build_a.join(olean_rel).to_string_lossy(),
                &wt_full_a.join(src_rel).to_string_lossy(),
            ])
            .output()
            .expect("compile prebuilt module");
        assert!(
            out.status.success(),
            "lean failed compiling {src_rel}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        // Copy byte-identical `.olean`s into `wt_full_b` (after `CoreMod.lean`/`TopMod.lean`
        // were written so `.olean` mtime >= `.lean` mtime).
        fs::copy(build_a.join(olean_rel), build_b.join(olean_rel)).unwrap();
    }
    fs::write(
        wt_full_a.join("Leaf.lean"),
        "import TopMod\ntheorem leaf_a : topVal = 12 := topVal_eq\n",
    )
    .unwrap();
    fs::write(
        wt_full_b.join("Leaf.lean"),
        "import TopMod\ntheorem leaf_b : coreVal + 1 = 12 := topVal_eq\n",
    )
    .unwrap();

    let mut client = McpClient::spawn(Path::new(BIN), &fixture, &fixture.root);
    let (att_empty, _) = client.call_tool(
        "pool.attach",
        json!({ "worktree": wt_empty.to_string_lossy() }),
    );
    assert_eq!(att_empty["ok"], true, "{att_empty}");
    let empty_base_label = att_empty["base_label"].as_str().unwrap().to_string();

    // Attach `wt_full_a` AFTER `wt_empty` — MUST NOT be hijacked into empty base!
    let (att_a, _) = client.call_tool(
        "pool.attach",
        json!({ "worktree": wt_full_a.to_string_lossy() }),
    );
    assert_eq!(att_a["ok"], true, "{att_a}");
    assert_eq!(
        att_a["base_modules"],
        json!(["CoreMod", "TopMod"]),
        "wt_full_a MUST warm its full clean prebuilt closure: {att_a}"
    );
    let full_base_label = att_a["base_label"].as_str().unwrap().to_string();
    assert_ne!(full_base_label, empty_base_label);

    let (chk_a, _) = client.call_tool(
        "pool.check",
        json!({
            "worktree": wt_full_a.to_string_lossy(),
            "file": wt_full_a.join("Leaf.lean").to_string_lossy(),
            "decl": "leaf_a",
        }),
    );
    assert_eq!(chk_a["ok"], true, "{chk_a}");
    assert_eq!(chk_a["verified"], true);
    assert_eq!(
        chk_a["used_cow_fork"], true,
        "wt_full_a MUST use CoW fork over its warmed base: {chk_a}"
    );

    // Attach `wt_full_b` with byte-identical `.olean`s -> MUST share ONE `CowBaseEntry` with `wt_full_a`!
    let (att_b, _) = client.call_tool(
        "pool.attach",
        json!({ "worktree": wt_full_b.to_string_lossy() }),
    );
    assert_eq!(att_b["ok"], true, "{att_b}");
    assert_eq!(att_b["base_modules"], json!(["CoreMod", "TopMod"]));
    assert_eq!(
        att_b["base_label"].as_str(),
        Some(full_base_label.as_str()),
        "identical .olean closures across worktrees MUST share one base_label: {att_b}"
    );

    let (ev_empty, _) = client.call_tool("pool.evict", json!({ "label": empty_base_label }));
    assert_eq!(ev_empty["ok"], true, "{ev_empty}");
    let (st, _) = client.call_tool("pool.stats", json!({}));
    assert_eq!(
        st["bases"].as_u64(),
        Some(1),
        "wt_full_a and wt_full_b MUST share exactly 1 CowBaseEntry: {st}"
    );
    assert_eq!(st["forks"].as_u64(), Some(2), "{st}");
}

/// v3 Defect 2: `<worktree>/turbo-lean.toml` `[axioms]` AND per-request `TURBO_LEAN_ALLOWED_AXIOMS`
/// MUST be honored during BOTH imported base `.olean` audits (`pool.attach`) AND dirty delta
/// `.lean` overlay audits (`pool.check`), while restrictive callers without the allowlist still
/// fail closed.
#[test]
fn regression_v3_d2_toml_and_caller_allowed_axioms_honored_in_base_and_delta_audits() {
    let _guard = POOL_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let fixture = PoolFixture::new("v3-d2-policy-audits");
    let lean_bin = resolve_lean_bin(&fixture.toolchain);

    let setup_worktree = |name: &str, with_toml: bool| -> PathBuf {
        let wt = fixture.root.join(name);
        let build_lib = wt.join(".lake/build/lib/lean");
        fs::create_dir_all(&build_lib).unwrap();
        fs::write(wt.join("lean-toolchain"), format!("{}\n", fixture.toolchain)).unwrap();
        if with_toml {
            fs::write(
                wt.join("turbo-lean.toml"),
                "[axioms]\nallow = [\"proj_base_ax\", \"proj_delta_ax\"]\n",
            )
            .unwrap();
        }
        fs::write(
            wt.join("BaseAx.lean"),
            "axiom proj_base_ax : True\ntheorem base_ax_ok : True := proj_base_ax\n",
        )
        .unwrap();
        let out = Command::new(&lean_bin)
            .current_dir(&wt)
            .env("LEAN_PATH", &build_lib)
            .env("LEAN_NUM_THREADS", "2")
            .args([
                "-j",
                "2",
                "-o",
                &build_lib.join("BaseAx.olean").to_string_lossy(),
                &wt.join("BaseAx.lean").to_string_lossy(),
            ])
            .output()
            .expect("compile BaseAx.olean");
        assert!(
            out.status.success(),
            "BaseAx compile failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        // Dirty uncompiled delta module depending on `BaseAx` and using `proj_delta_ax`.
        fs::write(
            wt.join("DirtyAx.lean"),
            "import BaseAx\naxiom proj_delta_ax : True\ntheorem dirty_ax_ok : True := by\n  have _ := base_ax_ok\n  exact proj_delta_ax\n",
        )
        .unwrap();
        fs::write(
            wt.join("LeafDelta.lean"),
            "import DirtyAx\ntheorem leaf_delta_ok : True := dirty_ax_ok\n",
        )
        .unwrap();
        wt
    };

    // Case A: `<wt>/turbo-lean.toml` allowlists both `proj_base_ax` and `proj_delta_ax`.
    let wt_toml = setup_worktree("wt-toml-ax", true);
    let mut default_client = McpClient::spawn(Path::new(BIN), &fixture, &wt_toml);
    let (att_toml, _) = default_client.call_tool(
        "pool.attach",
        json!({ "worktree": wt_toml.to_string_lossy() }),
    );
    assert_eq!(
        att_toml["ok"], true,
        "pool.attach MUST honor turbo-lean.toml [axioms] allow on BaseAx.olean: {att_toml}"
    );
    let (chk_toml, _) = default_client.call_tool(
        "pool.check",
        json!({
            "worktree": wt_toml.to_string_lossy(),
            "file": wt_toml.join("LeafDelta.lean").to_string_lossy(),
            "decl": "leaf_delta_ok",
        }),
    );
    assert_eq!(
        chk_toml["ok"], true,
        "pool.check MUST honor turbo-lean.toml [axioms] allow on dirty DirtyAx.lean overlay: {chk_toml}"
    );
    assert_eq!(chk_toml["verified"], true, "{chk_toml}");

    // Case B: Worktree WITHOUT `turbo-lean.toml`:
    //   - Default/restrictive caller MUST fail closed on BaseAx.olean & LeafDelta.lean.
    //   - Caller with `TURBO_LEAN_ALLOWED_AXIOMS=proj_base_ax,proj_delta_ax` MUST succeed!
    let wt_env = setup_worktree("wt-env-ax", false);
    let (att_denied, _) = default_client.call_tool(
        "pool.attach",
        json!({ "worktree": wt_env.to_string_lossy() }),
    );
    assert_eq!(
        att_denied["ok"], false,
        "restrictive caller without allowlist MUST reject BaseAx.olean: {att_denied}"
    );

    let mut caller_allow_client = McpClient::spawn_with_env(
        Path::new(BIN),
        &fixture,
        &wt_env,
        &[("TURBO_LEAN_ALLOWED_AXIOMS", "proj_base_ax,proj_delta_ax")],
    );
    let (att_env, _) = caller_allow_client.call_tool(
        "pool.attach",
        json!({ "worktree": wt_env.to_string_lossy() }),
    );
    assert_eq!(
        att_env["ok"], true,
        "caller TURBO_LEAN_ALLOWED_AXIOMS MUST be honored on BaseAx.olean: {att_env}"
    );
    let (chk_env, _) = caller_allow_client.call_tool(
        "pool.check",
        json!({
            "worktree": wt_env.to_string_lossy(),
            "file": wt_env.join("LeafDelta.lean").to_string_lossy(),
            "decl": "leaf_delta_ok",
        }),
    );
    assert_eq!(
        chk_env["ok"], true,
        "caller TURBO_LEAN_ALLOWED_AXIOMS MUST be honored on dirty DirtyAx.lean overlay: {chk_env}"
    );
    assert_eq!(chk_env["verified"], true, "{chk_env}");
}

/// v3 Defect 3: Single-decl `pool.check(..., decl=...)` inside a `mutual ... end` block MUST
/// keep sibling mutual declarations and the matching `end` intact so both `mut_a` and `mut_b`
/// verify cleanly.
#[test]
fn regression_v3_d3_single_decl_inside_mutual_block() {
    let _guard = POOL_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let fixture = PoolFixture::new("v3-d3-mutual");
    let wt = fixture.root.join("wt-mutual");
    fs::create_dir_all(&wt).unwrap();
    fs::write(wt.join("lean-toolchain"), format!("{}\n", fixture.toolchain)).unwrap();

    let mut_file = wt.join("MutualTest.lean");
    fs::write(
        &mut_file,
        r#"mutual
  theorem mut_a : True := trivial
  theorem mut_b : True := mut_a
end
"#,
    )
    .unwrap();

    let mut client = McpClient::spawn(Path::new(BIN), &fixture, &wt);
    let (att, _) = client.call_tool("pool.attach", json!({ "worktree": wt.to_string_lossy() }));
    assert_eq!(att["ok"], true, "{att}");

    for decl in ["mut_a", "mut_b"] {
        let (res, _) = client.call_tool(
            "pool.check",
            json!({
                "worktree": wt.to_string_lossy(),
                "file": mut_file.to_string_lossy(),
                "decl": decl,
            }),
        );
        assert_eq!(
            res["ok"], true,
            "pool.check(decl={decl}) inside `mutual ... end` MUST succeed: {res}"
        );
        assert_eq!(res["verified"], true, "{decl}: {res}");
    }
}

/// v3 Defect 4: Relative `lean_path` in `pool.attach` (e.g. `".lake/build/lib/lean"`) MUST
/// resolve against the canonicalized `worktree`, NOT against the daemon's staging CWD.
#[test]
fn regression_v3_d4_relative_lean_path_resolved_against_worktree() {
    let _guard = POOL_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let fixture = PoolFixture::new("v3-d4-rel-lp");
    let wt = fixture.root.join("wt-rel-lp");
    let build_lib = wt.join(".lake/build/lib/lean");
    fs::create_dir_all(&build_lib).unwrap();
    fs::write(wt.join("lean-toolchain"), format!("{}\n", fixture.toolchain)).unwrap();
    fs::write(wt.join("RelMod.lean"), "def relVal : Nat := 77\n").unwrap();

    let lean_bin = resolve_lean_bin(&fixture.toolchain);
    let out = Command::new(&lean_bin)
        .current_dir(&wt)
        .env("LEAN_PATH", &build_lib)
        .env("LEAN_NUM_THREADS", "2")
        .args([
            "-j",
            "2",
            "-o",
            &build_lib.join("RelMod.olean").to_string_lossy(),
            &wt.join("RelMod.lean").to_string_lossy(),
        ])
        .output()
        .expect("compile RelMod.olean");
    assert!(out.status.success(), "RelMod compile failed");

    let leaf = wt.join("Leaf.lean");
    fs::write(&leaf, "import RelMod\ntheorem rel_ok : relVal = 77 := rfl\n").unwrap();

    // Deliberately spawn client from `fixture.root` (NOT `wt`) and pass relative `lean_path`.
    let mut client = McpClient::spawn(Path::new(BIN), &fixture, &fixture.root);
    let (att, _) = client.call_tool(
        "pool.attach",
        json!({
            "worktree": wt.to_string_lossy(),
            "lean_path": ".lake/build/lib/lean",
        }),
    );
    assert_eq!(
        att["ok"], true,
        "relative lean_path MUST resolve against worktree: {att}"
    );
    assert_eq!(att["base_modules"], json!(["RelMod"]), "{att}");

    let (chk, _) = client.call_tool(
        "pool.check",
        json!({
            "worktree": wt.to_string_lossy(),
            "file": leaf.to_string_lossy(),
            "decl": "rel_ok",
        }),
    );
    assert_eq!(chk["ok"], true, "{chk}");
    assert_eq!(chk["verified"], true);
    assert_eq!(chk["used_cow_fork"], true, "{chk}");
}

/// v3 Defect 5: Evicting a worktree while its shared base remains alive (`remaining_bases > 0`)
/// MUST reap the evicted CoW fork child immediately so ZERO `'Z'` zombie processes linger under
/// the surviving `CowBaseEntry.master` PID.
#[test]
fn regression_v3_d5_evicted_worktree_fork_reaped_with_zero_zombies() {
    let _guard = POOL_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let fixture = PoolFixture::new("v3-d5-reap");
    let wt_a = fixture.root.join("wt-a");
    let wt_b = fixture.root.join("wt-b");
    for wt in [&wt_a, &wt_b] {
        fs::create_dir_all(wt).unwrap();
        fs::write(wt.join("lean-toolchain"), format!("{}\n", fixture.toolchain)).unwrap();
        fs::write(wt.join("Ok.lean"), "theorem ok : True := trivial\n").unwrap();
    }

    let mut client = McpClient::spawn(Path::new(BIN), &fixture, &fixture.root);
    let (att_a, _) = client.call_tool("pool.attach", json!({ "worktree": wt_a.to_string_lossy() }));
    let (att_b, _) = client.call_tool("pool.attach", json!({ "worktree": wt_b.to_string_lossy() }));
    assert_eq!(att_a["ok"], true, "{att_a}");
    assert_eq!(att_b["ok"], true, "{att_b}");

    // Execute a real `pool.check` on `wt_a` BEFORE evicting it so Lean's `TaskManager` spawns
    // worker threads (`Threads > 1`) inside `wt_a`'s CoW forked clone!
    let (chk_a, _) = client.call_tool(
        "pool.check",
        json!({
            "worktree": wt_a.to_string_lossy(),
            "file": wt_a.join("Ok.lean").to_string_lossy(),
            "decl": "ok",
        }),
    );
    assert_eq!(chk_a["ok"], true, "{chk_a}");
    assert_eq!(chk_a["verified"], true, "{chk_a}");
    assert_eq!(chk_a["used_cow_fork"], true, "{chk_a}");

    let (st_before, _) = client.call_tool("pool.stats", json!({}));
    assert_eq!(st_before["bases"].as_u64(), Some(1), "{st_before}");
    assert_eq!(st_before["forks"].as_u64(), Some(2), "{st_before}");
    let base_pid = st_before["base_pids"][0].as_u64().expect("base_pid");
    let forks_before: Vec<u64> = st_before["fork_pids"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_u64().unwrap())
        .collect();

    // Evict ONLY `wt_a` while the shared base remains alive (`remaining_bases == 1`).
    let (ev, _) = client.call_tool("pool.evict", json!({ "label": wt_a.to_string_lossy() }));
    assert_eq!(ev["ok"], true, "{ev}");
    assert_eq!(ev["remaining_bases"].as_u64(), Some(1), "{ev}");
    assert_eq!(ev["remaining_forks"].as_u64(), Some(1), "{ev}");

    let (st_after, _) = client.call_tool("pool.stats", json!({}));
    let forks_after: Vec<u64> = st_after["fork_pids"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_u64().unwrap())
        .collect();
    let evicted_pid = forks_before
        .iter()
        .copied()
        .find(|p| !forks_after.contains(p))
        .expect("one fork pid must be evicted");

    // 1. `/proc/<evicted_pid>` MUST be completely gone (reaped — neither `'Z'` zombie leader nor
    //    surviving parked `TaskManager` worker threads under `base_pid`).
    if let Ok(stat_text) = fs::read_to_string(format!("/proc/{evicted_pid}/stat")) {
        if let Some((_, rest)) = stat_text.rsplit_once(')') {
            let mut fields = rest.split_whitespace();
            let state = fields.next().unwrap_or("");
            let ppid = fields.next().and_then(|s| s.parse::<u64>().ok()).unwrap_or(0);
            assert!(
                state != "Z" && ppid != base_pid,
                "evicted multi-threaded fork PID {evicted_pid} was not reaped from base {base_pid}: {stat_text}"
            );
        } else {
            panic!("unexpected /proc/{evicted_pid}/stat after eviction: {stat_text}");
        }
    }
    assert!(
        !Path::new(&format!("/proc/{evicted_pid}/task")).exists()
            || fs::read_to_string(format!("/proc/{evicted_pid}/stat"))
                .ok()
                .and_then(|s| s.rsplit_once(')').map(|(_, r)| r.split_whitespace().nth(1).and_then(|p| p.parse::<u64>().ok()) != Some(base_pid)))
                .unwrap_or(true),
        "evicted fork PID {evicted_pid} still has live task threads under base {base_pid}"
    );

    // 2. Scan `/proc` for ANY `'Z'` child OR surviving evicted child whose PPID == `base_pid` — must be ZERO!
    let mut stray_children = Vec::new();
    if let Ok(entries) = fs::read_dir("/proc") {
        for e in entries.flatten() {
            let name = e.file_name();
            let Some(pid_str) = name.to_str() else {
                continue;
            };
            if !pid_str.chars().all(|c| c.is_ascii_digit()) {
                continue;
            }
            let pid_num = pid_str.parse::<u64>().unwrap_or(0);
            if let Ok(stat_text) = fs::read_to_string(e.path().join("stat")) {
                if let Some((_, rest)) = stat_text.rsplit_once(')') {
                    let mut fields = rest.split_whitespace();
                    let state = fields.next().unwrap_or("");
                    let ppid = fields.next().and_then(|s| s.parse::<u64>().ok()).unwrap_or(0);
                    if ppid == base_pid && (state == "Z" || pid_num == evicted_pid) {
                        stray_children.push((pid_str.to_string(), stat_text));
                    }
                }
            }
        }
    }
    assert!(
        stray_children.is_empty(),
        "found zombie or unreaped evicted children of base master {base_pid} after pool.evict(wt_a): {stray_children:?}"
    );

    // 3. Confirm `wt_b` still checks cleanly on the surviving shared base master.
    let (chk_b, _) = client.call_tool(
        "pool.check",
        json!({
            "worktree": wt_b.to_string_lossy(),
            "file": wt_b.join("Ok.lean").to_string_lossy(),
            "decl": "ok",
        }),
    );
    assert_eq!(chk_b["ok"], true, "{chk_b}");
    assert_eq!(chk_b["verified"], true, "{chk_b}");
    assert_eq!(chk_b["used_cow_fork"], true, "{chk_b}");
}
