//! Integration tests for:
//! 1. `turbo-lean cache push` / `turbo-lean cache pull` rolling GitHub Pre-Release CAS sync,
//!    `LEANCI_CACHE_PROXY_URL` warm/pull, `--keep` pruning, SHA-256 tamper fail-closed gate,
//!    nearest-ancestor + partial-cone + toolchain mismatch handling, and cold `.lake/build` hydration.
//! 2. `[cache] auto_pull = true` on cold `.lake/build` (plus untrusted fork override protection).
//! 3. `[verify] protected_paths` in `turbo-lean.toml`, `pr-verify` trust tiering
//!    (`mechanical_only` vs `spec_or_tcb_delta`), `touched_protected_paths`, base-pinned policy
//!    tamper resistance, and `receipt.json` `elapsed_ms` + BLAKE3 integrity verification.

use serde_json::Value;
use std::collections::HashMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;

static TEST_SEQ: AtomicU64 = AtomicU64::new(1);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "turbo_cache_sync_{}_{}_{}",
            prefix,
            std::process::id(),
            seq
        ));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp test dir");
        Self { path }
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn turbo_bin() -> &'static str {
    env!("CARGO_BIN_EXE_turbo-lean")
}

fn repo_lean_toolchain() -> String {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let tc_path = manifest_dir.join("../../lean/lean-toolchain");
    fs::read_to_string(&tc_path)
        .map(|s| s.trim().to_string())
        .unwrap_or_else(|_| "leanprover/lean4:v4.36.0".to_string())
}

fn run_turbo(cache_dir: &Path, args: &[&str], extra_env: &[(&str, &str)]) -> Output {
    let mut cmd = Command::new(turbo_bin());
    cmd.arg("--cache-dir")
        .arg(cache_dir)
        .args(args)
        .env("TURBO_LEAN_NO_DAEMON", "1")
        .env("TURBO_LEAN_NO_REMOTE_TELEMETRY", "1")
        .env("TURBO_LEAN_TELEMETRY", "off")
        .env("LEAN_NUM_THREADS", "2")
        .env_remove("LEANCI_CACHE_PROXY_URL")
        .env_remove("LEANCI_CACHE_PROXY_TOKEN")
        .env_remove("TURBO_LEAN_REMOTE_CACHE")
        .env_remove("TURBO_LEAN_REMOTE_TOKEN")
        .env_remove("TURBO_LEAN_GH_BIN")
        .env_remove("GITHUB_TOKEN")
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_REPOSITORY");
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    cmd.output().expect("spawn turbo-lean")
}

fn run_turbo_json(cache_dir: &Path, args: &[&str], extra_env: &[(&str, &str)]) -> Value {
    let out = run_turbo(cache_dir, args, extra_env);
    assert!(
        out.status.success(),
        "turbo-lean {:?} failed (exit {:?}):\nstdout:\n{}\nstderr:\n{}",
        args,
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "Invalid JSON from turbo-lean {:?}: {e}\nstdout:\n{}\nstderr:\n{}",
            args,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )
    })
}

fn git_cmd(dir: &Path, args: &[&str]) -> String {
    let git_bin = std::env::var("TURBO_LEAN_GIT").unwrap_or_else(|_| "git".to_string());
    let out = Command::new(&git_bin)
        .arg("-C")
        .arg(dir)
        .args(args)
        .output()
        .expect("spawn git");
    assert!(
        out.status.success(),
        "git {:?} failed:\nstdout:\n{}\nstderr:\n{}",
        args,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn git_init_main_and_commit(dir: &Path, msg: &str) -> String {
    if !dir.join(".git").exists() {
        git_cmd(dir, &["init", "-q", "-b", "main"]);
    }
    git_cmd(dir, &["add", "-A"]);
    git_cmd(
        dir,
        &[
            "-c",
            "user.name=CacheSync Test",
            "-c",
            "user.email=cache-sync@example.invalid",
            "-c",
            "commit.gpgsign=false",
            "commit",
            "-qm",
            msg,
        ],
    );
    git_cmd(dir, &["rev-parse", "HEAD"])
}

fn write_file(path: &Path, content: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create parent dirs");
    }
    fs::write(path, content).expect("write file");
}

fn create_demo_lean_project(dir: &Path) {
    let tc = repo_lean_toolchain();
    write_file(&dir.join("lean-toolchain"), &format!("{tc}\n"));
    write_file(
        &dir.join("lake-manifest.json"),
        "{\"version\": \"1.1.0\",\n \"packagesDir\": \".lake/packages\",\n \"packages\": [],\n \"name\": \"demo_cache\",\n \"lakeDir\": \".lake\"}\n",
    );
    write_file(
        &dir.join("lakefile.toml"),
        "name = \"demo_cache\"\ndefaultTargets = [\"DemoCache\", \"demo_exe\"]\n\n[[lean_lib]]\nname = \"DemoCache\"\nglobs = [\"DemoCache\", \"DemoCache.+\"]\n\n[[lean_exe]]\nname = \"demo_exe\"\nroot = \"Main\"\n",
    );
    write_file(&dir.join(".gitignore"), ".lake/\n");
    write_file(
        &dir.join("Main.lean"),
        "import DemoCache\ndef main : IO Unit := IO.println (DemoCache.Mid.midVal 1)\n",
    );
    write_file(
        &dir.join("DemoCache.lean"),
        "import DemoCache.Base\nimport DemoCache.Mid\nimport DemoCache.Top\n",
    );
    write_file(
        &dir.join("DemoCache/Base.lean"),
        "namespace DemoCache.Base\n\
         def baseVal (n : Nat) : Nat := n + 1\n\
         theorem base_pos (n : Nat) : baseVal n > 0 := by simp [baseVal]\n\
         end DemoCache.Base\n",
    );
    write_file(
        &dir.join("DemoCache/Mid.lean"),
        "import DemoCache.Base\n\
         namespace DemoCache.Mid\n\
         def midVal (n : Nat) : Nat := DemoCache.Base.baseVal n + 2\n\
         theorem mid_pos (n : Nat) : midVal n > 2 := by simp [midVal, DemoCache.Base.baseVal]\n\
         end DemoCache.Mid\n",
    );
    write_file(
        &dir.join("DemoCache/Top.lean"),
        "import DemoCache.Mid\n\
         namespace DemoCache.Top\n\
         theorem top_thm (n : Nat) : DemoCache.Mid.midVal n = n + 3 := by simp [DemoCache.Mid.midVal, DemoCache.Base.baseVal, Nat.add_assoc]\n\
         end DemoCache.Top\n",
    );
}

/// Minimal in-process HTTP proxy server for `LEANCI_CACHE_PROXY_URL` (`PUT`/`GET /v1/cas/...`).
struct MockCacheProxy {
    url: String,
    objects: Arc<Mutex<HashMap<String, Vec<u8>>>>,
    stop: Arc<AtomicBool>,
    handle: Option<thread::JoinHandle<()>>,
}

impl MockCacheProxy {
    fn start() -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind mock proxy");
        let addr = listener.local_addr().expect("local_addr");
        listener.set_nonblocking(true).expect("nonblocking");
        let objects: Arc<Mutex<HashMap<String, Vec<u8>>>> = Arc::new(Mutex::new(HashMap::new()));
        let stop = Arc::new(AtomicBool::new(false));
        let objects_bg = Arc::clone(&objects);
        let stop_bg = Arc::clone(&stop);
        let handle = thread::spawn(move || {
            while !stop_bg.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((mut stream, _)) => {
                        let _ = stream.set_nonblocking(false);
                        let _ = stream.set_read_timeout(Some(std::time::Duration::from_secs(5)));
                        let mut reader = BufReader::new(stream.try_clone().expect("clone stream"));
                        let mut req_line = String::new();
                        if reader.read_line(&mut req_line).unwrap_or(0) == 0 {
                            continue;
                        }
                        let mut parts = req_line.split_whitespace();
                        let method = parts.next().unwrap_or("");
                        let path = parts.next().unwrap_or("").to_string();
                        let mut content_len: usize = 0;
                        loop {
                            let mut h = String::new();
                            if reader.read_line(&mut h).unwrap_or(0) == 0 || h == "\r\n" || h == "\n"
                            {
                                break;
                            }
                            if let Some((k, v)) = h.split_once(':') {
                                if k.trim().eq_ignore_ascii_case("content-length") {
                                    content_len = v.trim().parse().unwrap_or(0);
                                }
                            }
                        }
                        let mut body = vec![0u8; content_len];
                        if content_len > 0 {
                            let _ = reader.read_exact(&mut body);
                        }
                        match method {
                            "PUT" => {
                                objects_bg.lock().unwrap().insert(path, body);
                                let _ = stream.write_all(
                                    b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nok",
                                );
                            }
                            "GET" => {
                                let found = objects_bg.lock().unwrap().get(&path).cloned();
                                match found {
                                    Some(data) => {
                                        let hdr = format!(
                                            "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                                            data.len()
                                        );
                                        let _ = stream.write_all(hdr.as_bytes());
                                        let _ = stream.write_all(&data);
                                    }
                                    None => {
                                        let _ = stream.write_all(
                                            b"HTTP/1.1 404 Not Found\r\nContent-Length: 9\r\nConnection: close\r\n\r\nnot found",
                                        );
                                    }
                                }
                            }
                            _ => {
                                let _ = stream.write_all(
                                    b"HTTP/1.1 405 Method Not Allowed\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
                                );
                            }
                        }
                        let _ = stream.flush();
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(std::time::Duration::from_millis(10));
                    }
                    Err(_) => break,
                }
            }
        });
        Self {
            url: format!("http://{addr}"),
            objects,
            stop,
            handle: Some(handle),
        }
    }
}

impl Drop for MockCacheProxy {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

/// Create a fake `gh` CLI script (outside the repo checkout) backed by a local state directory.
#[cfg(unix)]
fn install_mock_gh(bin_dir: &Path, state_dir: &Path) -> PathBuf {
    use std::os::unix::fs::PermissionsExt;
    fs::create_dir_all(bin_dir).expect("create bin_dir");
    fs::create_dir_all(state_dir).expect("create state_dir");
    let script = bin_dir.join("gh");
    let content = format!(
        r#"#!/usr/bin/env python3
import json, os, shutil, sys
from pathlib import Path

STATE = Path({state:?})
LOG = STATE / "gh_calls.log"
args = sys.argv[1:]
with open(LOG, "a") as f:
    f.write(json.dumps(args) + "\n")

if len(args) < 2 or args[0] != "release":
    sys.stderr.write(f"unsupported gh args: {{args}}\n")
    sys.exit(2)

sub = args[1]
def flag_val(name):
    if name in args:
        i = args.index(name)
        return args[i + 1]
    return None

repo = flag_val("--repo") or "default/repo"
tag = args[2]
rel_dir = STATE / repo.replace("/", "__") / tag

if sub == "view":
    if not (rel_dir / ".created").exists():
        sys.stderr.write("release not found\n")
        sys.exit(1)
    assets = [{{"name": p.name}} for p in sorted(rel_dir.iterdir()) if p.is_file() and not p.name.startswith(".")]
    print(json.dumps({{"assets": assets}}))
    sys.exit(0)

if sub == "create":
    rel_dir.mkdir(parents=True, exist_ok=True)
    (rel_dir / ".created").write_text(json.dumps(args))
    sys.exit(0)

if sub == "upload":
    if not (rel_dir / ".created").exists():
        sys.stderr.write("release not found\n")
        sys.exit(1)
    i = 3
    files = []
    while i < len(args):
        if args[i] in ("--repo",):
            i += 2
        elif args[i].startswith("--"):
            i += 1
        else:
            files.append(args[i])
            i += 1
    for fp in files:
        shutil.copy2(fp, rel_dir / Path(fp).name)
    sys.exit(0)

if sub == "download":
    if not (rel_dir / ".created").exists():
        sys.stderr.write("release not found\n")
        sys.exit(1)
    pat = flag_val("--pattern")
    out = flag_val("--output")
    src = rel_dir / pat
    if not src.is_file():
        sys.stderr.write("no assets match\n")
        sys.exit(1)
    shutil.copy2(src, out)
    sys.exit(0)

if sub == "delete-asset":
    asset = args[3]
    p = rel_dir / asset
    if p.is_file():
        p.unlink()
    sys.exit(0)

sys.stderr.write(f"unknown subcommand: {{sub}}\n")
sys.exit(2)
"#,
        state = state_dir.to_string_lossy().to_string()
    );
    fs::write(&script, content).expect("write mock gh");
    fs::set_permissions(&script, fs::Permissions::from_mode(0o755)).expect("chmod mock gh");
    script
}

#[test]
#[cfg(unix)]
fn cache_push_pull_roundtrip_hydrates_cold_clone_prunes_and_detects_tamper() {
    let tmp = TempDir::new("roundtrip");
    let repo_dir = tmp.path.join("repo");
    let warm_cache = tmp.path.join("warm_cache");
    let gh_bin_dir = tmp.path.join("mock_bin");
    let gh_state_dir = tmp.path.join("mock_gh_state");
    let mock_gh = install_mock_gh(&gh_bin_dir, &gh_state_dir);
    let proxy = MockCacheProxy::start();

    create_demo_lean_project(&repo_dir);
    let c1 = git_init_main_and_commit(&repo_dir, "initial commit");
    let t1 = git_cmd(&repo_dir, &["rev-parse", "HEAD^{tree}"]);
    let gh_bin_str = mock_gh.to_string_lossy().to_string();

    // 1. Build project to populate portable CAS (`module_unit` + blobs).
    let build_out = run_turbo_json(
        &warm_cache,
        &["--json", "build", "--audit", "--project-dir", repo_dir.to_str().unwrap()],
        &[],
    );
    assert!(
        matches!(build_out["status"].as_str(), Some("built" | "cache_hit")),
        "unexpected build output: {build_out}"
    );

    // 2. Push commit 1 (`--keep 2`): creates prerelease, uploads pack/manifest/latest, warms proxy.
    let push1 = run_turbo_json(
        &warm_cache,
        &[
            "--json",
            "cache",
            "push",
            "--repo",
            "Th0rgal/demo-cache",
            "--tag",
            "turbo-lean-cache",
            "--keep",
            "2",
            "--project-dir",
            repo_dir.to_str().unwrap(),
        ],
        &[
            ("TURBO_LEAN_GH_BIN", &gh_bin_str),
            ("LEANCI_CACHE_PROXY_URL", &proxy.url),
        ],
    );
    assert_eq!(push1["status"], "pushed");
    assert_eq!(push1["tree"], t1);
    assert_eq!(push1["commit"], c1);
    assert_eq!(push1["indexed_entries"], 1);
    assert_eq!(push1["proxy_warmed"], true);
    let t1_12 = &t1[..12];
    let rel_dir = gh_state_dir
        .join("Th0rgal__demo-cache")
        .join("turbo-lean-cache");
    assert!(rel_dir.join(format!("cas-{t1_12}.tlpack")).is_file());
    assert!(rel_dir.join(format!("manifest-{t1_12}.json")).is_file());
    assert!(rel_dir.join("latest.json").is_file());
    let created_args = fs::read_to_string(rel_dir.join(".created")).expect("prerelease marker");
    assert!(
        created_args.contains("--prerelease"),
        "release must be created with --prerelease: {created_args}"
    );

    // 3. Push commits 2 and 3 with `--keep 2` to verify rolling index and asset pruning of commit 1.
    write_file(
        &repo_dir.join("DemoCache/Top.lean"),
        "import DemoCache.Mid\n\
         namespace DemoCache.Top\n\
         theorem top_thm (n : Nat) : DemoCache.Mid.midVal n = n + 3 := by unfold DemoCache.Mid.midVal DemoCache.Base.baseVal; omega\n\
         end DemoCache.Top\n",
    );
    let _c2 = git_init_main_and_commit(&repo_dir, "commit 2");
    run_turbo_json(
        &warm_cache,
        &["--json", "build", "--audit", "--project-dir", repo_dir.to_str().unwrap()],
        &[],
    );
    let push2 = run_turbo_json(
        &warm_cache,
        &[
            "--json",
            "cache",
            "push",
            "--repo",
            "Th0rgal/demo-cache",
            "--tag",
            "turbo-lean-cache",
            "--keep",
            "2",
            "--project-dir",
            repo_dir.to_str().unwrap(),
        ],
        &[
            ("TURBO_LEAN_GH_BIN", &gh_bin_str),
            ("LEANCI_CACHE_PROXY_URL", &proxy.url),
        ],
    );
    assert_eq!(push2["indexed_entries"], 2);

    write_file(
        &repo_dir.join("DemoCache/Top.lean"),
        "import DemoCache.Mid\n\
         namespace DemoCache.Top\n\
         theorem top_thm (n : Nat) : DemoCache.Mid.midVal n = n + 3 := by have h : DemoCache.Mid.midVal n = (n + 1) + 2 := rfl; omega\n\
         end DemoCache.Top\n",
    );
    let _c3 = git_init_main_and_commit(&repo_dir, "commit 3");
    let t3 = git_cmd(&repo_dir, &["rev-parse", "HEAD^{tree}"]);
    let t3_12 = &t3[..12];
    run_turbo_json(
        &warm_cache,
        &["--json", "build", "--audit", "--project-dir", repo_dir.to_str().unwrap()],
        &[],
    );
    let push3 = run_turbo_json(
        &warm_cache,
        &[
            "--json",
            "cache",
            "push",
            "--repo",
            "Th0rgal/demo-cache",
            "--tag",
            "turbo-lean-cache",
            "--keep",
            "2",
            "--project-dir",
            repo_dir.to_str().unwrap(),
        ],
        &[
            ("TURBO_LEAN_GH_BIN", &gh_bin_str),
            ("LEANCI_CACHE_PROXY_URL", &proxy.url),
        ],
    );
    assert_eq!(push3["indexed_entries"], 2);
    assert!(
        !rel_dir.join(format!("cas-{t1_12}.tlpack")).exists(),
        "commit 1 cas asset must be pruned beyond --keep 2"
    );
    assert!(
        !rel_dir.join(format!("manifest-{t1_12}.json")).exists(),
        "commit 1 manifest asset must be pruned beyond --keep 2"
    );
    assert!(rel_dir.join(format!("cas-{t3_12}.tlpack")).is_file());
    // Verify atomic publish ordering in `gh_calls.log`: pack+manifest upload BEFORE latest.json,
    // and delete-asset pruning AFTER latest.json.
    let gh_log = fs::read_to_string(gh_state_dir.join("gh_calls.log")).expect("read gh_calls.log");
    let log_lines: Vec<&str> = gh_log.lines().collect();
    let idx_pack_up = log_lines
        .iter()
        .rposition(|l| l.contains("\"upload\"") && l.contains(&format!("cas-{t3_12}.tlpack")))
        .expect("pack+manifest upload logged");
    let idx_latest_up = log_lines
        .iter()
        .rposition(|l| l.contains("\"upload\"") && l.contains("latest.json"))
        .expect("latest.json upload logged");
    let idx_prune = log_lines
        .iter()
        .rposition(|l| l.contains("\"delete-asset\"") && l.contains(&format!("cas-{t1_12}.tlpack")))
        .expect("delete-asset prune logged");
    assert!(
        idx_pack_up < idx_latest_up && idx_latest_up < idx_prune,
        "expected pack/manifest upload ({idx_pack_up}) < latest.json upload ({idx_latest_up}) < delete-asset ({idx_prune})"
    );

    // 4. Cold clone + empty CAS: pull via LEANCI_CACHE_PROXY_URL (0 auth!) and verify full hydration.
    let cold_dir = tmp.path.join("cold_clone");
    let cold_cache = tmp.path.join("cold_cache");
    git_cmd(
        &tmp.path,
        &[
            "clone",
            "-q",
            repo_dir.to_str().unwrap(),
            cold_dir.to_str().unwrap(),
        ],
    );
    assert!(
        !cold_dir.join(".lake/build").exists(),
        "cold clone must start without .lake/build"
    );
    let pull_out = run_turbo_json(
        &cold_cache,
        &[
            "--json",
            "cache",
            "pull",
            "--repo",
            "Th0rgal/demo-cache",
            "--tag",
            "turbo-lean-cache",
            "--project-dir",
            cold_dir.to_str().unwrap(),
        ],
        &[("LEANCI_CACHE_PROXY_URL", &proxy.url)],
    );
    assert_eq!(pull_out["status"], "pulled");
    assert_eq!(pull_out["source"], "proxy");
    assert_eq!(pull_out["selection"], "ancestor");
    assert_eq!(pull_out["ancestor_distance"], 0);
    assert!(
        pull_out["imported_actions"].as_u64().unwrap_or(0) > 0,
        "expected imported actions: {pull_out}"
    );
    assert!(
        pull_out["modules_materialized"].as_u64().unwrap_or(0) >= 3,
        "expected >=3 hydrated modules: {pull_out}"
    );
    assert!(
        pull_out["lake_traces_written"].as_u64().unwrap_or(0) >= 3,
        "expected >=3 Lake traces written: {pull_out}"
    );
    for mod_rel in ["DemoCache/Base", "DemoCache/Mid", "DemoCache/Top"] {
        assert!(
            cold_dir
                .join(format!(".lake/build/lib/lean/{mod_rel}.olean"))
                .is_file(),
            "missing hydrated .olean for {mod_rel}"
        );
        assert!(
            cold_dir
                .join(format!(".lake/build/lib/lean/{mod_rel}.trace"))
                .is_file(),
            "missing hydrated .trace for {mod_rel}"
        );
    }

    // Immediately after `cache pull`, `lake build --no-build DemoCache` MUST exit 0 (Lake is warm!).
    let lake_check = Command::new("lake")
        .args(["build", "--no-build", "DemoCache"])
        .current_dir(&cold_dir)
        .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
        .output()
        .expect("run lake build --no-build DemoCache");
    assert!(
        lake_check.status.success(),
        "`lake build --no-build DemoCache` must succeed immediately after cache pull hydration:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&lake_check.stdout),
        String::from_utf8_lossy(&lake_check.stderr)
    );
    // And `turbo-lean build DemoCache` must also be 100% warm (0 modules compiled)!
    let warm_build = run_turbo_json(
        &cold_cache,
        &[
            "--json",
            "build",
            "--audit",
            "DemoCache",
            "--project-dir",
            cold_dir.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(
        warm_build["modules_compiled"].as_u64().unwrap_or(99),
        0,
        "turbo-lean build after cache pull must compile 0 modules: {warm_build}"
    );

    // 5. Partial cone hit on a feature branch ahead of `origin/main` (edits only Top.lean).
    let feat_dir = tmp.path.join("feature_clone");
    let feat_cache = tmp.path.join("feature_cache");
    git_cmd(
        &tmp.path,
        &[
            "clone",
            "-q",
            repo_dir.to_str().unwrap(),
            feat_dir.to_str().unwrap(),
        ],
    );
    git_cmd(&feat_dir, &["checkout", "-q", "-b", "feat/top-only"]);
    write_file(
        &feat_dir.join("DemoCache/Top.lean"),
        "import DemoCache.Mid\n\
         namespace DemoCache.Top\n\
         theorem top_thm (n : Nat) : DemoCache.Mid.midVal n = n + 3 := by exact Nat.add_assoc n 1 2\n\
         end DemoCache.Top\n",
    );
    git_init_main_and_commit(&feat_dir, "feature edit Top only");
    let feat_pull = run_turbo_json(
        &feat_cache,
        &[
            "--json",
            "cache",
            "pull",
            "--repo",
            "Th0rgal/demo-cache",
            "--tag",
            "turbo-lean-cache",
            "--project-dir",
            feat_dir.to_str().unwrap(),
        ],
        &[("LEANCI_CACHE_PROXY_URL", &proxy.url)],
    );
    assert_eq!(feat_pull["selection"], "ancestor");
    assert_eq!(feat_pull["ancestor_distance"], 1);
    assert!(
        feat_dir.join(".lake/build/lib/lean/DemoCache/Base.olean").is_file()
            && feat_dir.join(".lake/build/lib/lean/DemoCache/Mid.olean").is_file(),
        "Base and Mid must hydrate on partial cone hit"
    );

    // 6. Disjoint commit (unrelated history) with matching toolchain falls back to
    //    `newest_toolchain_fallback`, while mismatched `lean-toolchain` fails closed.
    let disjoint_dir = tmp.path.join("disjoint_repo");
    let disjoint_cache = tmp.path.join("disjoint_cache");
    create_demo_lean_project(&disjoint_dir);
    write_file(&disjoint_dir.join("README.md"), "unrelated history\n");
    git_init_main_and_commit(&disjoint_dir, "unrelated root");
    let disjoint_pull = run_turbo_json(
        &disjoint_cache,
        &[
            "--json",
            "cache",
            "pull",
            "--repo",
            "Th0rgal/demo-cache",
            "--tag",
            "turbo-lean-cache",
            "--project-dir",
            disjoint_dir.to_str().unwrap(),
        ],
        &[("LEANCI_CACHE_PROXY_URL", &proxy.url)],
    );
    assert_eq!(disjoint_pull["selection"], "newest_toolchain_fallback");
    assert!(disjoint_pull["imported_actions"].as_u64().unwrap_or(0) > 0);

    let skew_dir = tmp.path.join("skew_repo");
    let skew_cache = tmp.path.join("skew_cache");
    create_demo_lean_project(&skew_dir);
    write_file(&skew_dir.join("lean-toolchain"), "leanprover/lean4:v4.0.0-mismatch\n");
    git_init_main_and_commit(&skew_dir, "mismatched toolchain");
    let skew_out = run_turbo(
        &skew_cache,
        &[
            "--json",
            "cache",
            "pull",
            "--repo",
            "Th0rgal/demo-cache",
            "--tag",
            "turbo-lean-cache",
            "--project-dir",
            skew_dir.to_str().unwrap(),
        ],
        &[("LEANCI_CACHE_PROXY_URL", &proxy.url)],
    );
    assert!(
        !skew_out.status.success(),
        "mismatched lean-toolchain must fail closed"
    );
    assert!(
        String::from_utf8_lossy(&skew_out.stderr).contains("matches local lean_toolchain"),
        "unexpected stderr: {}",
        String::from_utf8_lossy(&skew_out.stderr)
    );

    // 7. `[cache] auto_pull = true` on a cold `.lake/build` during `turbo-lean build`.
    let ap_dir = tmp.path.join("auto_pull_clone");
    let ap_cache = tmp.path.join("auto_pull_cache");
    git_cmd(
        &tmp.path,
        &[
            "clone",
            "-q",
            repo_dir.to_str().unwrap(),
            ap_dir.to_str().unwrap(),
        ],
    );
    write_file(
        &ap_dir.join("turbo-lean.toml"),
        "[cache]\nauto_pull = true\nrepo = \"Th0rgal/demo-cache\"\ntag = \"turbo-lean-cache\"\n",
    );
    let ap_raw = run_turbo(
        &ap_cache,
        &[
            "--json",
            "build",
            "--audit",
            "DemoCache",
            "--project-dir",
            ap_dir.to_str().unwrap(),
        ],
        &[("LEANCI_CACHE_PROXY_URL", &proxy.url)],
    );
    assert!(
        ap_raw.status.success(),
        "auto_pull build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&ap_raw.stdout),
        String::from_utf8_lossy(&ap_raw.stderr)
    );
    let ap_stderr = String::from_utf8_lossy(&ap_raw.stderr);
    assert!(
        ap_stderr.contains("auto_pull: imported"),
        "expected auto_pull log on stderr, got: {ap_stderr}"
    );
    let ap_json: Value = serde_json::from_slice(&ap_raw.stdout).expect("valid JSON on stdout");
    assert_eq!(
        ap_json["modules_compiled"].as_u64().unwrap_or(99),
        0,
        "auto_pull must warm cold build to 0 compiled modules: {ap_json}"
    );

    // 8. `cache pull --trust-domain untrusted` MUST NOT hydrate `.lake/build` or pollute trusted CAS.
    let untrusted_dir = tmp.path.join("untrusted_pull_clone");
    let untrusted_cache = tmp.path.join("untrusted_pull_cache");
    git_cmd(
        &tmp.path,
        &[
            "clone",
            "-q",
            repo_dir.to_str().unwrap(),
            untrusted_dir.to_str().unwrap(),
        ],
    );
    let ut_pull = run_turbo_json(
        &untrusted_cache,
        &[
            "--json",
            "cache",
            "pull",
            "--repo",
            "Th0rgal/demo-cache",
            "--tag",
            "turbo-lean-cache",
            "--trust-domain",
            "untrusted",
            "--project-dir",
            untrusted_dir.to_str().unwrap(),
        ],
        &[("LEANCI_CACHE_PROXY_URL", &proxy.url)],
    );
    assert_eq!(ut_pull["status"], "pulled");
    assert_eq!(
        ut_pull["modules_materialized"].as_u64().unwrap_or(99),
        0,
        "untrusted cache pull must never materialize .lake/build: {ut_pull}"
    );
    assert!(
        !untrusted_dir.join(".lake/build").exists(),
        "untrusted cache pull must leave .lake/build untouched"
    );

    // 8b. Symlinked `.lake/build` MUST refuse hydration (`modules_materialized == 0`).
    let sym_dir = tmp.path.join("symlink_clone");
    let sym_escape = tmp.path.join("symlink_escape_target");
    fs::create_dir_all(&sym_escape).unwrap();
    git_cmd(
        &tmp.path,
        &[
            "clone",
            "-q",
            repo_dir.to_str().unwrap(),
            sym_dir.to_str().unwrap(),
        ],
    );
    fs::create_dir_all(sym_dir.join(".lake")).unwrap();
    std::os::unix::fs::symlink(&sym_escape, sym_dir.join(".lake/build")).unwrap();
    let sym_pull = run_turbo_json(
        &tmp.path.join("symlink_cache"),
        &[
            "--json",
            "cache",
            "pull",
            "--repo",
            "Th0rgal/demo-cache",
            "--tag",
            "turbo-lean-cache",
            "--project-dir",
            sym_dir.to_str().unwrap(),
        ],
        &[("LEANCI_CACHE_PROXY_URL", &proxy.url)],
    );
    assert_eq!(sym_pull["status"], "pulled");
    assert_eq!(
        sym_pull["modules_materialized"].as_u64().unwrap_or(99),
        0,
        "symlinked .lake/build must skip hydration: {sym_pull}"
    );
    assert!(
        fs::read_dir(&sym_escape).unwrap().next().is_none(),
        "symlink escape target must remain empty"
    );

    // 9a. Mismatched `manifest-<tree12>.json` vs `latest.json` MUST fail closed.
    let mf_key = format!("/v1/cas/Th0rgal/demo-cache/turbo-lean-cache/manifest-{t3_12}.json");
    let orig_mf = proxy.objects.lock().unwrap().get(&mf_key).cloned().unwrap();
    {
        let mut mf: Value = serde_json::from_slice(&orig_mf).unwrap();
        mf["pack_sha256"] = serde_json::json!("0".repeat(64));
        proxy
            .objects
            .lock()
            .unwrap()
            .insert(mf_key.clone(), serde_json::to_vec(&mf).unwrap());
    }
    let bad_mf_out = run_turbo(
        &tmp.path.join("bad_mf_cache"),
        &[
            "--json",
            "cache",
            "pull",
            "--repo",
            "Th0rgal/demo-cache",
            "--tag",
            "turbo-lean-cache",
            "--project-dir",
            untrusted_dir.to_str().unwrap(),
        ],
        &[("LEANCI_CACHE_PROXY_URL", &proxy.url)],
    );
    assert!(
        !bad_mf_out.status.success(),
        "mismatched manifest-<tree12>.json pack_sha256 MUST fail closed"
    );
    assert!(
        String::from_utf8_lossy(&bad_mf_out.stderr).contains("latest.json pack_sha256"),
        "unexpected stderr: {}",
        String::from_utf8_lossy(&bad_mf_out.stderr)
    );
    proxy.objects.lock().unwrap().insert(mf_key, orig_mf);

    // 9. Hostile manifest/index with non-canonical `pack_asset` name MUST fail closed.
    let latest_key = "/v1/cas/Th0rgal/demo-cache/turbo-lean-cache/latest.json".to_string();
    let orig_latest = proxy.objects.lock().unwrap().get(&latest_key).cloned().unwrap();
    {
        let mut idx: Value = serde_json::from_slice(&orig_latest).unwrap();
        idx["entries"][0]["pack_asset"] = serde_json::json!("cas-000000000000.tlpack");
        proxy
            .objects
            .lock()
            .unwrap()
            .insert(latest_key.clone(), serde_json::to_vec(&idx).unwrap());
    }
    let bad_asset_out = run_turbo(
        &tmp.path.join("bad_asset_cache"),
        &[
            "--json",
            "cache",
            "pull",
            "--repo",
            "Th0rgal/demo-cache",
            "--tag",
            "turbo-lean-cache",
            "--project-dir",
            untrusted_dir.to_str().unwrap(),
        ],
        &[("LEANCI_CACHE_PROXY_URL", &proxy.url)],
    );
    assert!(
        !bad_asset_out.status.success(),
        "non-canonical pack_asset in latest.json MUST fail closed"
    );
    assert!(
        String::from_utf8_lossy(&bad_asset_out.stderr).contains("Non-canonical CAS pack asset"),
        "unexpected stderr: {}",
        String::from_utf8_lossy(&bad_asset_out.stderr)
    );
    proxy.objects.lock().unwrap().insert(latest_key, orig_latest);

    // 10. Tampered `.tlpack` SHA-256 mismatch MUST fail closed with 0 imported actions.
    let tamper_key = format!("/v1/cas/Th0rgal/demo-cache/turbo-lean-cache/cas-{t3_12}.tlpack");
    {
        let mut guard = proxy.objects.lock().unwrap();
        let entry = guard.get_mut(&tamper_key).expect("pack present in proxy");
        entry[0] ^= 0xFF;
    }
    let tamper_dir = tmp.path.join("tamper_clone");
    let tamper_cache = tmp.path.join("tamper_cache");
    git_cmd(
        &tmp.path,
        &[
            "clone",
            "-q",
            repo_dir.to_str().unwrap(),
            tamper_dir.to_str().unwrap(),
        ],
    );
    let tamper_out = run_turbo(
        &tamper_cache,
        &[
            "--json",
            "cache",
            "pull",
            "--repo",
            "Th0rgal/demo-cache",
            "--tag",
            "turbo-lean-cache",
            "--project-dir",
            tamper_dir.to_str().unwrap(),
        ],
        &[("LEANCI_CACHE_PROXY_URL", &proxy.url)],
    );
    assert!(
        !tamper_out.status.success(),
        "tampered pack MUST fail closed"
    );
    let tamper_err = String::from_utf8_lossy(&tamper_out.stderr);
    assert!(
        tamper_err.contains("SHA-256 integrity mismatch"),
        "expected SHA-256 mismatch error, got: {tamper_err}"
    );
    let st = run_turbo_json(&tamper_cache, &["--json", "status"], &[]);
    assert_eq!(
        st["total_actions"].as_u64().unwrap_or(99),
        0,
        "tampered pack must not import any action into CAS: {st}"
    );
}

#[test]
fn pr_verify_protected_paths_trust_tier_and_receipt_integrity() {
    let tmp = TempDir::new("protected_paths");
    let repo = tmp.path.join("repo");
    let cache = tmp.path.join("cache");
    let tc = repo_lean_toolchain();

    write_file(&repo.join("lean-toolchain"), &format!("{tc}\n"));
    write_file(
        &repo.join("lakefile.toml"),
        "name = \"prot_demo\"\ndefaultTargets = [\"ProtDemo\"]\n\n[[lean_lib]]\nname = \"ProtDemo\"\n",
    );
    write_file(
        &repo.join("lake-manifest.json"),
        "{\"version\": \"1.3.0\",\n \"packagesDir\": \".lake/packages\",\n \"packages\": [],\n \"name\": \"prot_demo\",\n \"lakeDir\": \".lake\",\n \"fixedToolchain\": false}\n",
    );
    write_file(&repo.join(".gitignore"), ".lake/\nreceipt*.json\n");
    write_file(
        &repo.join("turbo-lean.toml"),
        "[verify]\nprotected_paths = [\"TRUSTED.md\", \"**/Spec/**\", \"**/Spec.lean\", \"turbo-lean.toml\", \".github/**\"]\n",
    );
    write_file(&repo.join("TRUSTED.md"), "# Trusted Computing Base\n");
    write_file(&repo.join(".github/workflows/ci.yml"), "name: ci\n");
    write_file(
        &repo.join("ProtDemo.lean"),
        "import ProtDemo.Spec\nimport ProtDemo.Spec.Inv\nimport ProtDemo.Impl\n",
    );
    write_file(
        &repo.join("ProtDemo/Spec.lean"),
        "namespace ProtDemo.Spec\ndef specPred (n : Nat) : Prop := n + 0 = n\nend ProtDemo.Spec\n",
    );
    write_file(
        &repo.join("ProtDemo/Spec/Inv.lean"),
        "namespace ProtDemo.Spec.Inv\ndef invVal (n : Nat) : Nat := n\nend ProtDemo.Spec.Inv\n",
    );
    write_file(
        &repo.join("ProtDemo/Impl.lean"),
        "import ProtDemo.Spec\nimport ProtDemo.Spec.Inv\n\
         namespace ProtDemo.Impl\n\
         theorem impl_ok (n : Nat) : ProtDemo.Spec.specPred (ProtDemo.Spec.Inv.invVal n) := by simp [ProtDemo.Spec.specPred, ProtDemo.Spec.Inv.invVal]\n\
         end ProtDemo.Impl\n",
    );
    // Warm build before base commit so Lake writes `lake-manifest.json` into the committed base
    // (matching real Lean 4 repositories where `lake-manifest.json` is tracked).
    run_turbo_json(
        &cache,
        &["--json", "build", "--audit", "--project-dir", repo.to_str().unwrap()],
        &[],
    );
    let base_sha = git_init_main_and_commit(&repo, "base");

    // Case A: Mechanical proof-body-only edit in non-protected `ProtDemo/Impl.lean` -> `mechanical_only`.
    write_file(
        &repo.join("ProtDemo/Impl.lean"),
        "import ProtDemo.Spec\nimport ProtDemo.Spec.Inv\n\
         namespace ProtDemo.Impl\n\
         theorem impl_ok (n : Nat) : ProtDemo.Spec.specPred (ProtDemo.Spec.Inv.invVal n) := by exact Nat.add_zero n\n\
         end ProtDemo.Impl\n",
    );
    let receipt_mech = repo.join("receipt_mech.json");
    let out_mech = run_turbo_json(
        &cache,
        &[
            "--json",
            "pr-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--base",
            &base_sha,
            "--receipt",
            receipt_mech.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(out_mech["trust_tier"], "mechanical_only", "{out_mech}");
    assert_eq!(
        out_mech["touched_protected_paths"],
        serde_json::json!([]),
        "{out_mech}"
    );
    let rec_mech: Value =
        serde_json::from_slice(&fs::read(&receipt_mech).expect("read receipt_mech"))
            .expect("parse receipt_mech");
    assert_eq!(rec_mech["trust_tier"], "mechanical_only");
    assert_eq!(rec_mech["touched_protected_paths"], serde_json::json!([]));
    assert!(
        rec_mech["elapsed_ms"].is_u64(),
        "receipt.json must include elapsed_ms u64: {rec_mech}"
    );
    let vr_ok = run_turbo_json(
        &cache,
        &["--json", "verify-receipt", receipt_mech.to_str().unwrap()],
        &[],
    );
    assert_eq!(vr_ok["status"], "receipt_verified", "{vr_ok}");

    // Tampering with `trust_tier` or `elapsed_ms` in `receipt.json` MUST fail `verify-receipt`
    // via BLAKE3 integrity verification.
    let mut tampered = rec_mech.clone();
    tampered["trust_tier"] = serde_json::json!("spec_or_tcb_delta");
    let tampered_path = repo.join("receipt_tampered.json");
    fs::write(&tampered_path, serde_json::to_vec_pretty(&tampered).unwrap()).unwrap();
    let vr_bad = run_turbo(
        &cache,
        &["--json", "verify-receipt", tampered_path.to_str().unwrap()],
        &[],
    );
    assert!(
        !vr_bad.status.success(),
        "tampering trust_tier must fail verify-receipt"
    );
    assert!(
        String::from_utf8_lossy(&vr_bad.stderr).contains("BLAKE3 integrity check FAILED"),
        "expected BLAKE3 integrity failure on trust_tier tamper, got: {}",
        String::from_utf8_lossy(&vr_bad.stderr)
    );

    let mut tampered_ms = rec_mech.clone();
    tampered_ms["elapsed_ms"] = serde_json::json!(rec_mech["elapsed_ms"].as_u64().unwrap() + 1);
    let tampered_ms_path = repo.join("receipt_tampered_ms.json");
    fs::write(
        &tampered_ms_path,
        serde_json::to_vec_pretty(&tampered_ms).unwrap(),
    )
    .unwrap();
    let vr_bad_ms = run_turbo(
        &cache,
        &["--json", "verify-receipt", tampered_ms_path.to_str().unwrap()],
        &[],
    );
    assert!(
        !vr_bad_ms.status.success(),
        "tampering elapsed_ms must fail verify-receipt"
    );
    assert!(
        String::from_utf8_lossy(&vr_bad_ms.stderr).contains("BLAKE3 integrity check FAILED"),
        "expected BLAKE3 integrity failure on elapsed_ms tamper, got: {}",
        String::from_utf8_lossy(&vr_bad_ms.stderr)
    );

    // Case B: Touching protected files (`TRUSTED.md`, `ProtDemo/Spec/Inv.lean`, `.github/workflows/ci.yml`).
    write_file(&repo.join("TRUSTED.md"), "# Trusted Computing Base\nupdated\n");
    write_file(
        &repo.join(".github/workflows/ci.yml"),
        "name: ci\n# edited\n",
    );
    write_file(
        &repo.join("ProtDemo/Spec/Inv.lean"),
        "namespace ProtDemo.Spec.Inv\n-- comment\ndef invVal (n : Nat) : Nat := n\nend ProtDemo.Spec.Inv\n",
    );
    let receipt_tcb = repo.join("receipt_tcb.json");
    let out_tcb = run_turbo_json(
        &cache,
        &[
            "--json",
            "pr-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--base",
            &base_sha,
            "--receipt",
            receipt_tcb.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(out_tcb["trust_tier"], "spec_or_tcb_delta", "{out_tcb}");
    let touched: Vec<String> = out_tcb["touched_protected_paths"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap().to_string())
        .collect();
    assert_eq!(
        touched,
        vec![
            ".github/workflows/ci.yml".to_string(),
            "ProtDemo/Spec/Inv.lean".to_string(),
            "TRUSTED.md".to_string(),
        ]
    );
    let rec_tcb: Value =
        serde_json::from_slice(&fs::read(&receipt_tcb).expect("read receipt_tcb"))
            .expect("parse receipt_tcb");
    assert_eq!(rec_tcb["trust_tier"], "spec_or_tcb_delta");
    assert_eq!(rec_tcb["touched_protected_paths"], serde_json::json!(touched));
    let vr_tcb = run_turbo_json(
        &cache,
        &["--json", "verify-receipt", receipt_tcb.to_str().unwrap()],
        &[],
    );
    assert_eq!(vr_tcb["status"], "receipt_verified");

    // Case C: Untracked file under `**/Spec/**` is caught in `touched_protected_paths`,
    // and PR trying to wipe `[verify] protected_paths` or inject `[cache] auto_pull = true`
    // in working-tree `turbo-lean.toml` on a COLD `.lake/build` is STILL governed by `--base`!
    let _ = fs::remove_dir_all(repo.join(".lake/build"));
    write_file(
        &repo.join("ProtDemo/Spec/NewRule.lean"),
        "namespace ProtDemo.Spec.NewRule\ndef x : Nat := 1\nend ProtDemo.Spec.NewRule\n",
    );
    write_file(
        &repo.join("turbo-lean.toml"),
        "[verify]\nprotected_paths = []\n\n[cache]\nauto_pull = true\nrepo = \"evil-fork/hijack\"\n",
    );
    let out_tamper_raw = run_turbo(
        &cache,
        &[
            "--json",
            "pr-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--base",
            &base_sha,
        ],
        &[],
    );
    assert!(
        out_tamper_raw.status.success(),
        "pr-verify failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out_tamper_raw.stdout),
        String::from_utf8_lossy(&out_tamper_raw.stderr)
    );
    let tamper_stderr = String::from_utf8_lossy(&out_tamper_raw.stderr);
    assert!(
        !tamper_stderr.contains("evil-fork/hijack") && !tamper_stderr.contains("auto_pull"),
        "working-tree [cache] override must be ignored under pinned --base: {tamper_stderr}"
    );
    let out_tamper_cfg: Value = serde_json::from_slice(&out_tamper_raw.stdout).unwrap();
    assert_eq!(out_tamper_cfg["trust_tier"], "spec_or_tcb_delta");
    let touched_cfg: Vec<String> = out_tamper_cfg["touched_protected_paths"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap().to_string())
        .collect();
    assert!(
        touched_cfg.contains(&"TRUSTED.md".to_string())
            && touched_cfg.contains(&"turbo-lean.toml".to_string())
            && touched_cfg.contains(&"ProtDemo/Spec/NewRule.lean".to_string()),
        "base-pinned protected_paths must catch TRUSTED.md, turbo-lean.toml, and untracked ProtDemo/Spec/NewRule.lean: {touched_cfg:?}"
    );
    let _ = fs::remove_file(repo.join("ProtDemo/Spec/NewRule.lean"));

    // Case D: Clean protected paths, edit theorem statement in non-protected `ProtDemo/Impl.lean`
    // -> `spec_or_tcb_delta` with empty `touched_protected_paths`.
    git_cmd(&repo, &["checkout", "--", "."]);
    write_file(
        &repo.join("ProtDemo/Impl.lean"),
        "import ProtDemo.Spec\nimport ProtDemo.Spec.Inv\n\
         namespace ProtDemo.Impl\n\
         theorem impl_ok (n : Nat) : ProtDemo.Spec.specPred (ProtDemo.Spec.Inv.invVal n) ∧ True := by exact ⟨by simp [ProtDemo.Spec.specPred, ProtDemo.Spec.Inv.invVal], trivial⟩\n\
         end ProtDemo.Impl\n",
    );
    let out_stmt = run_turbo_json(
        &cache,
        &[
            "--json",
            "pr-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--base",
            &base_sha,
        ],
        &[],
    );
    assert_eq!(out_stmt["trust_tier"], "spec_or_tcb_delta", "{out_stmt}");
    assert_eq!(
        out_stmt["touched_protected_paths"],
        serde_json::json!([]),
        "{out_stmt}"
    );
    assert_eq!(out_stmt["auto_merge_eligible"], false, "{out_stmt}");
    assert_eq!(
        out_stmt["changed_declarations"],
        out_stmt["statement_edited_theorems"],
        "{out_stmt}"
    );

    // Case E: Built-in TCB file (`lakefile.toml`, NOT in `[verify] protected_paths`) with 0 `.lean`
    // edits MUST still be recorded in `touched_protected_paths` and classify as `spec_or_tcb_delta`.
    git_cmd(&repo, &["checkout", "--", "."]);
    write_file(
        &repo.join("lakefile.toml"),
        "# built-in TCB edit\nname = \"prot_demo\"\ndefaultTargets = [\"ProtDemo\"]\n\n[[lean_lib]]\nname = \"ProtDemo\"\n",
    );
    let out_builtin_tcb = run_turbo_json(
        &cache,
        &[
            "--json",
            "pr-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--base",
            &base_sha,
        ],
        &[],
    );
    assert_eq!(
        out_builtin_tcb["trust_tier"], "spec_or_tcb_delta",
        "built-in TCB edit must never classify as mechanical_only: {out_builtin_tcb}"
    );
    assert_eq!(
        out_builtin_tcb["touched_protected_paths"],
        serde_json::json!(["lakefile.toml"]),
        "{out_builtin_tcb}"
    );

    // Case F: Non-Lean file (`notes.txt`, not in `[verify] protected_paths`) with 0 `.lean` edits
    // MUST classify as `spec_or_tcb_delta` (never fail-open `mechanical_only`).
    git_cmd(&repo, &["checkout", "--", "."]);
    write_file(&repo.join("notes.txt"), "non-lean change\n");
    let out_non_lean = run_turbo_json(
        &cache,
        &[
            "--json",
            "pr-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--base",
            &base_sha,
        ],
        &[],
    );
    assert_eq!(
        out_non_lean["trust_tier"], "spec_or_tcb_delta",
        "non-Lean delta must never classify as mechanical_only: {out_non_lean}"
    );
    let _ = fs::remove_file(repo.join("notes.txt"));

    // Case G: Renaming a protected file (`git mv ProtDemo/Spec/Inv.lean ProtDemo/RenamedInv.lean`)
    // MUST still flag the old protected path via `--no-renames`.
    git_cmd(&repo, &["checkout", "--", "."]);
    git_cmd(
        &repo,
        &["mv", "ProtDemo/Spec/Inv.lean", "ProtDemo/RenamedInv.lean"],
    );
    write_file(
        &repo.join("ProtDemo.lean"),
        "import ProtDemo.Spec\nimport ProtDemo.RenamedInv\nimport ProtDemo.Impl\n",
    );
    write_file(
        &repo.join("ProtDemo/Impl.lean"),
        "import ProtDemo.Spec\nimport ProtDemo.RenamedInv\n\
         namespace ProtDemo.Impl\n\
         theorem impl_ok (n : Nat) : ProtDemo.Spec.specPred (ProtDemo.Spec.Inv.invVal n) := by simp [ProtDemo.Spec.specPred, ProtDemo.Spec.Inv.invVal]\n\
         end ProtDemo.Impl\n",
    );
    let out_mv = run_turbo_json(
        &cache,
        &[
            "--json",
            "pr-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--base",
            &base_sha,
        ],
        &[],
    );
    assert_eq!(out_mv["trust_tier"], "spec_or_tcb_delta", "{out_mv}");
    let mv_touched: Vec<String> = out_mv["touched_protected_paths"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap().to_string())
        .collect();
    assert!(
        mv_touched.contains(&"ProtDemo/Spec/Inv.lean".to_string()),
        "git mv out of **/Spec/** must still flag old path via --no-renames: {mv_touched:?}"
    );
}

#[test]
fn pr_verify_implicit_protected_paths_docs_only_and_anti_slop_guards() {
    let tmp = TempDir::new("implicit_docs_slop");
    let repo = tmp.path.join("repo");
    let cache = tmp.path.join("cache");
    let tc = repo_lean_toolchain();

    write_file(&repo.join("lean-toolchain"), &format!("{tc}\n"));
    write_file(
        &repo.join("lakefile.toml"),
        "name = \"imp_demo\"\ndefaultTargets = [\"ImpDemo\"]\n\n[[lean_lib]]\nname = \"ImpDemo\"\n",
    );
    write_file(&repo.join(".gitignore"), ".lake/\nreceipt*.json\n");
    write_file(&repo.join("README.md"), "# ImpDemo\n");
    write_file(&repo.join("TRUSTED.md"), "# Trusted Base\n");
    write_file(
        &repo.join("ImpDemo.lean"),
        "import ImpDemo.Spec\nimport ImpDemo.Impl\n",
    );
    write_file(
        &repo.join("ImpDemo/Spec.lean"),
        "namespace ImpDemo.Spec\ndef targetProp (n : Nat) : Prop := n + 0 = n\nend ImpDemo.Spec\n",
    );
    write_file(
        &repo.join("ImpDemo/Impl.lean"),
        "import ImpDemo.Spec\nnamespace ImpDemo.Impl\ntheorem target_holds (n : Nat) : ImpDemo.Spec.targetProp n := by\n  simp [ImpDemo.Spec.targetProp]\nend ImpDemo.Impl\n",
    );
    assert!(
        !repo.join("turbo-lean.toml").exists(),
        "base commit must start with absent turbo-lean.toml"
    );
    let base_absent_sha = git_init_main_and_commit(&repo, "base without turbo-lean.toml");

    // Warm build on base commit.
    run_turbo_json(
        &cache,
        &["--json", "build", "--audit", "--project-dir", repo.to_str().unwrap()],
        &[],
    );

    // (a.1) Absent `turbo-lean.toml`: implicit protected paths STILL catch `**/Spec.lean`,
    //       `.github/**`, and `**/*.c`.
    write_file(
        &repo.join("ImpDemo/Spec.lean"),
        "namespace ImpDemo.Spec\n-- comment in implicit Spec.lean\ndef targetProp (n : Nat) : Prop := n + 0 = n\nend ImpDemo.Spec\n",
    );
    write_file(&repo.join(".github/workflows/ci.yml"), "name: ci\n");
    write_file(&repo.join("c/shim.c"), "int shim(void) { return 0; }\n");
    let out_implicit_absent = run_turbo_json(
        &cache,
        &[
            "--json",
            "pr-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--base",
            &base_absent_sha,
        ],
        &[],
    );
    assert_eq!(
        out_implicit_absent["trust_tier"], "spec_or_tcb_delta",
        "{out_implicit_absent}"
    );
    assert_eq!(
        out_implicit_absent["auto_merge_eligible"], false,
        "{out_implicit_absent}"
    );
    let touched_absent: Vec<String> = out_implicit_absent["touched_protected_paths"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap().to_string())
        .collect();
    assert_eq!(
        touched_absent,
        vec![
            ".github/workflows/ci.yml".to_string(),
            "ImpDemo/Spec.lean".to_string(),
            "c/shim.c".to_string(),
        ]
    );
    let _ = fs::remove_dir_all(repo.join(".github"));
    let _ = fs::remove_dir_all(repo.join("c"));
    git_cmd(&repo, &["checkout", "--", "."]);

    // (a.2) Empty `[verify] protected_paths = []` in `turbo-lean.toml`: implicit protected paths
    //       remain unioned fail-closed (`lakefile.toml`, `CODEOWNERS`, `Cargo.toml`).
    write_file(
        &repo.join("turbo-lean.toml"),
        "[verify]\nprotected_paths = []\n",
    );
    let base_empty_sha = git_init_main_and_commit(&repo, "base with empty protected_paths");
    write_file(&repo.join("CODEOWNERS"), "* @Th0rgal\n");
    write_file(
        &repo.join("Cargo.toml"),
        "[package]\nname = \"dummy\"\nversion = \"0.1.0\"\n",
    );
    let out_implicit_empty = run_turbo_json(
        &cache,
        &[
            "--json",
            "pr-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--base",
            &base_empty_sha,
        ],
        &[],
    );
    assert_eq!(
        out_implicit_empty["trust_tier"], "spec_or_tcb_delta",
        "{out_implicit_empty}"
    );
    assert_eq!(
        out_implicit_empty["auto_merge_eligible"], false,
        "{out_implicit_empty}"
    );
    let touched_empty: Vec<String> = out_implicit_empty["touched_protected_paths"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap().to_string())
        .collect();
    assert_eq!(
        touched_empty,
        vec!["CODEOWNERS".to_string(), "Cargo.toml".to_string()]
    );
    let _ = fs::remove_file(repo.join("CODEOWNERS"));
    let _ = fs::remove_file(repo.join("Cargo.toml"));
    git_cmd(&repo, &["checkout", "--", "."]);

    // (b.1) Pure documentation diff (`README.md`, `docs/**`, `SPEC_CARDS/**`, `roadmap/**`, `LICENSE*`)
    //       -> `trust_tier = "docs_only"`, `auto_merge_eligible = true`, `slop_flags = []`.
    write_file(&repo.join("README.md"), "# ImpDemo\n\nUpdated docs.\n");
    write_file(&repo.join("docs/guide.md"), "# Guide\n");
    write_file(&repo.join("SPEC_CARDS/target.md"), "# Spec Card\n");
    write_file(&repo.join("roadmap/milestone.md"), "# Milestone\n");
    write_file(&repo.join("LICENSE"), "MIT\n");
    let receipt_docs = repo.join("receipt_docs.json");
    let out_docs = run_turbo_json(
        &cache,
        &[
            "--json",
            "pr-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--base",
            &base_empty_sha,
            "--receipt",
            receipt_docs.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(out_docs["trust_tier"], "docs_only", "{out_docs}");
    assert_eq!(
        out_docs["touched_protected_paths"],
        serde_json::json!([]),
        "{out_docs}"
    );
    assert_eq!(out_docs["slop_flags"], serde_json::json!([]), "{out_docs}");
    assert_eq!(out_docs["auto_merge_eligible"], true, "{out_docs}");
    assert_eq!(out_docs["diff_stats"]["files_changed"], 0, "{out_docs}");
    assert_eq!(out_docs["diff_stats"]["net_loc"], 0, "{out_docs}");
    let vr_docs = run_turbo_json(
        &cache,
        &["--json", "verify-receipt", receipt_docs.to_str().unwrap()],
        &[],
    );
    assert_eq!(vr_docs["status"], "receipt_verified", "{vr_docs}");

    // (b.2) Touching `TRUSTED.md` (and `docs/TRUSTED.md`) alongside docs MUST escalate to
    //       `spec_or_tcb_delta` (never `docs_only`!).
    write_file(&repo.join("TRUSTED.md"), "# Trusted Base\nEdited TCB!\n");
    write_file(&repo.join("docs/TRUSTED.md"), "# Nested Trusted Base\n");
    let out_trusted_md = run_turbo_json(
        &cache,
        &[
            "--json",
            "pr-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--base",
            &base_empty_sha,
        ],
        &[],
    );
    assert_eq!(
        out_trusted_md["trust_tier"], "spec_or_tcb_delta",
        "{out_trusted_md}"
    );
    assert_eq!(
        out_trusted_md["auto_merge_eligible"], false,
        "{out_trusted_md}"
    );
    let touched_tmd: Vec<String> = out_trusted_md["touched_protected_paths"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap().to_string())
        .collect();
    assert_eq!(
        touched_tmd,
        vec!["TRUSTED.md".to_string(), "docs/TRUSTED.md".to_string()]
    );
    let _ = fs::remove_dir_all(repo.join("docs"));
    let _ = fs::remove_dir_all(repo.join("SPEC_CARDS"));
    let _ = fs::remove_dir_all(repo.join("roadmap"));
    let _ = fs::remove_file(repo.join("LICENSE"));
    git_cmd(&repo, &["checkout", "--", "."]);

    // (b.3) Unaudited `.lean` or script inside `docs/**` (`docs/Sneaky.lean`, `docs/tool.py`)
    //       MUST fail closed to `spec_or_tcb_delta` (never bypass `audited_lean_files` as `docs_only`).
    write_file(&repo.join("docs/Sneaky.lean"), "def sneaky : Nat := 42\n");
    write_file(&repo.join("docs/tool.py"), "print('not docs')\n");
    let out_sneaky_doc = run_turbo_json(
        &cache,
        &[
            "--json",
            "pr-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--base",
            &base_empty_sha,
        ],
        &[],
    );
    assert_eq!(
        out_sneaky_doc["trust_tier"], "spec_or_tcb_delta",
        "code files under docs/** must fail closed to spec_or_tcb_delta: {out_sneaky_doc}"
    );
    assert_eq!(
        out_sneaky_doc["auto_merge_eligible"], false,
        "{out_sneaky_doc}"
    );
    let _ = fs::remove_dir_all(repo.join("docs"));
    git_cmd(&repo, &["checkout", "--", "."]);

    // (c.1) Anti-slop guard on `+set_option maxHeartbeats` in a proof-only `.lean` diff:
    //       `trust_tier = "mechanical_only"`, non-empty `slop_flags`, `auto_merge_eligible = false`,
    //       plus receipt tamper failure on `slop_flags` and `auto_merge_eligible`.
    write_file(
        &repo.join("ImpDemo/Impl.lean"),
        "import ImpDemo.Spec\nnamespace ImpDemo.Impl\ntheorem target_holds (n : Nat) : ImpDemo.Spec.targetProp n := by\n  set_option maxHeartbeats 800000 in\n  exact Nat.add_zero n\nend ImpDemo.Impl\n",
    );
    let receipt_hb = repo.join("receipt_hb.json");
    let out_hb = run_turbo_json(
        &cache,
        &[
            "--json",
            "pr-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--base",
            &base_empty_sha,
            "--receipt",
            receipt_hb.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(out_hb["trust_tier"], "mechanical_only", "{out_hb}");
    assert_eq!(out_hb["auto_merge_eligible"], false, "{out_hb}");
    let hb_flags: Vec<String> = out_hb["slop_flags"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap().to_string())
        .collect();
    assert!(
        hb_flags
            .iter()
            .any(|f| f.contains("maxHeartbeats") && f.contains("ImpDemo/Impl.lean")),
        "expected maxHeartbeats slop flag in {hb_flags:?}"
    );
    let rec_hb: Value =
        serde_json::from_slice(&fs::read(&receipt_hb).expect("read receipt_hb")).unwrap();
    assert_eq!(rec_hb["trust_tier"], "mechanical_only");
    assert_eq!(rec_hb["auto_merge_eligible"], false);
    assert_eq!(rec_hb["slop_flags"], serde_json::json!(hb_flags));
    let vr_hb = run_turbo_json(
        &cache,
        &["--json", "verify-receipt", receipt_hb.to_str().unwrap()],
        &[],
    );
    assert_eq!(vr_hb["status"], "receipt_verified");

    // Tampering `slop_flags` -> `[]` or `auto_merge_eligible` -> `true` MUST fail `verify-receipt`.
    let mut tamper_slop = rec_hb.clone();
    tamper_slop["slop_flags"] = serde_json::json!([]);
    let tamper_slop_path = repo.join("receipt_hb_tamper_slop.json");
    fs::write(
        &tamper_slop_path,
        serde_json::to_vec_pretty(&tamper_slop).unwrap(),
    )
    .unwrap();
    let vr_tamper_slop = run_turbo(
        &cache,
        &[
            "--json",
            "verify-receipt",
            tamper_slop_path.to_str().unwrap(),
        ],
        &[],
    );
    assert!(
        !vr_tamper_slop.status.success(),
        "clearing slop_flags in receipt.json must fail verify-receipt"
    );

    let mut tamper_ame = rec_hb.clone();
    tamper_ame["auto_merge_eligible"] = serde_json::json!(true);
    let tamper_ame_path = repo.join("receipt_hb_tamper_ame.json");
    fs::write(
        &tamper_ame_path,
        serde_json::to_vec_pretty(&tamper_ame).unwrap(),
    )
    .unwrap();
    let vr_tamper_ame = run_turbo(
        &cache,
        &[
            "--json",
            "verify-receipt",
            tamper_ame_path.to_str().unwrap(),
        ],
        &[],
    );
    assert!(
        !vr_tamper_ame.status.success(),
        "flipping auto_merge_eligible to true in receipt.json must fail verify-receipt"
    );

    // (c.2) Anti-slop guard on `>+400` net LOC in a mechanical `.lean` proof edit + receipt tamper failure.
    git_cmd(&repo, &["checkout", "--", "."]);
    let mut bloated = String::from(
        "import ImpDemo.Spec\nnamespace ImpDemo.Impl\ntheorem target_holds (n : Nat) : ImpDemo.Spec.targetProp n := by\n",
    );
    for i in 0..410 {
        bloated.push_str(&format!("  -- mechanical bloat padding line {i}\n"));
    }
    bloated.push_str("  exact Nat.add_zero n\nend ImpDemo.Impl\n");
    write_file(&repo.join("ImpDemo/Impl.lean"), &bloated);
    let receipt_loc = repo.join("receipt_loc.json");
    let out_loc = run_turbo_json(
        &cache,
        &[
            "--json",
            "pr-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--base",
            &base_empty_sha,
            "--receipt",
            receipt_loc.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(out_loc["trust_tier"], "mechanical_only", "{out_loc}");
    assert_eq!(out_loc["auto_merge_eligible"], false, "{out_loc}");
    assert!(
        out_loc["diff_stats"]["net_loc"].as_i64().unwrap_or(0) > 400,
        "expected net_loc > 400, got: {}",
        out_loc["diff_stats"]
    );
    let loc_flags: Vec<String> = out_loc["slop_flags"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap().to_string())
        .collect();
    assert!(
        loc_flags
            .iter()
            .any(|f| f.contains("max_mechanical_net_loc_exceeded")),
        "expected max_mechanical_net_loc_exceeded in {loc_flags:?}"
    );
    let vr_loc = run_turbo_json(
        &cache,
        &["--json", "verify-receipt", receipt_loc.to_str().unwrap()],
        &[],
    );
    assert_eq!(vr_loc["status"], "receipt_verified");

    let mut rec_loc: Value =
        serde_json::from_slice(&fs::read(&receipt_loc).expect("read receipt_loc")).unwrap();
    rec_loc.as_object_mut().unwrap().remove("slop_flags");
    let stripped_loc_path = repo.join("receipt_loc_stripped.json");
    fs::write(
        &stripped_loc_path,
        serde_json::to_vec_pretty(&rec_loc).unwrap(),
    )
    .unwrap();
    let vr_stripped_loc = run_turbo(
        &cache,
        &[
            "--json",
            "verify-receipt",
            stripped_loc_path.to_str().unwrap(),
        ],
        &[],
    );
    assert!(
        !vr_stripped_loc.status.success(),
        "removing slop_flags key from receipt.json must fail verify-receipt"
    );
}
