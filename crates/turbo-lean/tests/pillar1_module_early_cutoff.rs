//! Wave 2A Pillar 1 (`#416`): Native Lean 4 `module` Private Early-Cutoff.
//!
//! Two-sided verification across all three incremental verification layers:
//! 1. Native module DAG & Merkle CAS keys (`public_export_digest` vs `private_body_digest` +
//!    `dep_export` tier digests): private theorem/proof edits in upstream `ModA` (and private
//!    transitive import edits in `PrivDep`) rebuild ONLY the edited upstream module with zero
//!    downstream recompilations of `ModB` or `ModC`.
//! 2. Theorem-shard & prefix-env interface hashes (`compute_imported_olean_interface_hashes`):
//!    downstream `ModB` and `ModC` keep 100% theorem-shard cache hits across upstream private
//!    proof/theorem edits.
//! 3. Zygote closure snapshots & CoW pool (`ClosureSnapshot` + `ZygoteWorker` `ImportArtifacts` +
//!    `pool.attach` / `pool.check`): export-only `module` snapshots elide `.olean.private`,
//!    `.olean.server`, and `.ilean`, preserving identical `base_label` (`0` Zygote RAM evictions)
//!    while physically preventing private-constant leakage (`secretHelper` rejected in `import ModA`,
//!    accepted & invalidated on edit in `import all ModA`, and invalidated on `@[expose]` / public
//!    signature edits).

use serde_json::{json, Value};
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

static TEST_SEQ: AtomicU64 = AtomicU64::new(1);

const TOOLCHAIN: &str = include_str!("../../../lean/lean-toolchain");

fn turbo_bin() -> &'static str {
    env!("CARGO_BIN_EXE_turbo-lean")
}

/// Resolve an absolute trusted `git` binary path (supporting NixOS `TURBO_LEAN_GIT` and standard
/// Linux/macOS system paths without ever emitting a relative `"git"` override).
fn resolve_git_bin() -> Option<PathBuf> {
    if let Ok(p) = std::env::var("TURBO_LEAN_GIT") {
        let pb = PathBuf::from(p.trim());
        if pb.is_absolute() && pb.is_file() {
            return Some(pb);
        }
    }
    for cand in [
        "/usr/bin/git",
        "/bin/git",
        "/opt/homebrew/bin/git",
        "/usr/local/bin/git",
        "/nix/store/xgw813vgzl2q0696sq45adpj0xd690jq-git-2.56.0/bin/git",
    ] {
        let pb = PathBuf::from(cand);
        if pb.is_file() {
            return Some(pb);
        }
    }
    if let Ok(path_var) = std::env::var("PATH") {
        for dir in std::env::split_paths(&path_var) {
            let cand = dir.join("git");
            if cand.is_absolute() && cand.is_file() {
                return Some(cand);
            }
        }
    }
    None
}

struct Pillar1Fixture {
    root: PathBuf,
    cache_dir: PathBuf,
    staging_dir: PathBuf,
    proj_dir: PathBuf,
}

impl Pillar1Fixture {
    fn new(tag: &str) -> Self {
        let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "turbo_pillar1_{}_{}_{}",
            tag,
            std::process::id(),
            seq
        ));
        let _ = fs::remove_dir_all(&root);
        let cache_dir = root.join("cache");
        let staging_dir = root.join("staging");
        let proj_dir = root.join("proj");
        for d in [&cache_dir, &staging_dir, &proj_dir] {
            fs::create_dir_all(d).expect("create fixture dir");
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                fs::set_permissions(d, fs::Permissions::from_mode(0o700)).unwrap();
            }
        }
        Self {
            root,
            cache_dir,
            staging_dir,
            proj_dir,
        }
    }

    fn apply_env(&self, cmd: &mut Command) {
        cmd.env("TURBO_LEAN_HOME", &self.cache_dir)
            .env("TURBO_LEAN_STAGING_DIR", &self.staging_dir)
            .env("ELAN_TOOLCHAIN", TOOLCHAIN.trim())
            .env("LEAN_NUM_THREADS", "2")
            .env("TURBO_LEAN_TELEMETRY", "off")
            .env("TURBO_LEAN_NO_REMOTE_TELEMETRY", "1");
        if let Some(git) = resolve_git_bin() {
            cmd.env("TURBO_LEAN_GIT", git);
        } else {
            cmd.env_remove("TURBO_LEAN_GIT");
        }
    }

    fn run_turbo(&self, args: &[&str]) -> Output {
        let mut cmd = Command::new(turbo_bin());
        self.apply_env(&mut cmd);
        cmd.current_dir(&self.proj_dir)
            .arg("--cache-dir")
            .arg(&self.cache_dir)
            .arg("--no-daemon")
            .args(args)
            .output()
            .expect("spawn turbo-lean")
    }

    fn run_git(&self, args: &[&str]) {
        let git = resolve_git_bin().unwrap_or_else(|| PathBuf::from("git"));
        let out = Command::new(git)
            .arg("-C")
            .arg(&self.proj_dir)
            .args(args)
            .env("GIT_AUTHOR_NAME", "Test")
            .env("GIT_AUTHOR_EMAIL", "test@example.com")
            .env("GIT_COMMITTER_NAME", "Test")
            .env("GIT_COMMITTER_EMAIL", "test@example.com")
            .output()
            .expect("spawn git");
        assert!(
            out.status.success(),
            "git {:?} failed:\n{}\n{}",
            args,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    fn stop_daemon(&self) {
        let mut cmd = Command::new(turbo_bin());
        self.apply_env(&mut cmd);
        cmd.args(["--cache-dir", &self.cache_dir.to_string_lossy(), "stop"])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null());
        if let Ok(mut child) = cmd.spawn() {
            let deadline = Instant::now() + Duration::from_secs(5);
            while Instant::now() < deadline {
                if child.try_wait().ok().flatten().is_some() {
                    break;
                }
                std::thread::sleep(Duration::from_millis(25));
            }
            let _ = child.kill();
            let _ = child.wait();
        }
    }
}

impl Drop for Pillar1Fixture {
    fn drop(&mut self) {
        self.stop_daemon();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            for entry in walkdir::WalkDir::new(&self.root).into_iter().flatten() {
                if entry.file_type().is_dir() {
                    let _ = fs::set_permissions(entry.path(), fs::Permissions::from_mode(0o700));
                }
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
    fn spawn(fx: &Pillar1Fixture) -> Self {
        let mut cmd = Command::new(turbo_bin());
        fx.apply_env(&mut cmd);
        cmd.env_remove("TURBO_LEAN_NO_DAEMON")
            .env_remove("TURBO_LEAN_DAEMON")
            .current_dir(&fx.proj_dir)
            .args(["--cache-dir", &fx.cache_dir.to_string_lossy(), "mcp"])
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

    fn call_tool(&mut self, name: &str, arguments: Value) -> Value {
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
        writeln!(self.stdin, "{}", serde_json::to_string(&req).unwrap()).unwrap();
        self.stdin.flush().unwrap();
        let mut line = String::new();
        let n = self.stdout.read_line(&mut line).unwrap();
        assert!(n > 0, "MCP server closed stdout on {name}");
        let env: Value = serde_json::from_str(line.trim()).unwrap();
        assert!(env.get("error").is_none(), "MCP error on {name}: {env}");
        let text = env["result"]["content"][0]["text"].as_str().unwrap();
        serde_json::from_str(text).unwrap()
    }
}

impl Drop for McpClient {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn file_blake3(path: &Path) -> String {
    let bytes = fs::read(path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
    blake3::hash(&bytes).to_hex().to_string()
}

fn parse_json_stdout(out: &Output, ctx: &str) -> Value {
    let s = String::from_utf8_lossy(&out.stdout);
    serde_json::from_str(s.trim()).unwrap_or_else(|e| {
        panic!(
            "{ctx} invalid JSON stdout ({e}):\nstdout:\n{s}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stderr)
        )
    })
}

fn fast_local_project(source: &str) -> Pillar1Fixture {
    let fixture = Pillar1Fixture::new("fast_local");
    let root = &fixture.proj_dir;
    fs::write(root.join("lean-toolchain"), TOOLCHAIN).unwrap();
    fs::write(
        root.join("lakefile.toml"),
        "name = \"demo\"\ndefaultTargets = [\"Demo\"]\n[[lean_lib]]\nname = \"Demo\"\n",
    )
    .unwrap();
    fs::create_dir(root.join("Demo")).unwrap();
    fs::write(root.join("Demo/Input.lean"), source).unwrap();
    fs::write(root.join("Demo.lean"), "import Demo.Input\ndef copy := payload\n").unwrap();
    fixture
}

fn fast_build(fixture: &Pillar1Fixture, targets: &[&str]) -> Value {
    let out = fixture.run_turbo(&[&["--json", "build"][..], targets].concat());
    assert!(out.status.success(), "{out:?}");
    parse_json_stdout(&out, "fast-local build")
}

#[test]
fn fast_local_external_read_rebuilds_target_and_importer() {
    let fixture = fast_local_project(
        "import Lean\nelab \"externalValue\" : term => do return Lean.mkStrLit (← IO.FS.readFile \"input.txt\")\ndef payload : String := externalValue\n",
    );
    check_external_change(&fixture, &["Demo"]);
}

#[test]
fn fast_local_imported_read_helpers_invalidate_path_dependency() {
    for case in ["file", "env", "isDir", "metadata", "unclassified"] {
        let fixture = fast_local_project("import Dep\ndef payload := externalPayload\n");
        let root = &fixture.proj_dir;
        let dep = root.join("dep");
        fs::create_dir_all(dep.join("Dep")).unwrap();
        let config = root.join("lakefile.toml");
        let lake = fs::read_to_string(&config).unwrap();
        fs::write(config, lake + "[[require]]\nname = \"dep\"\npath = \"dep\"\n").unwrap();
        fs::write(root.join("lake-manifest.json"), json!({
            "version":"1.1.0", "packagesDir":".lake/packages", "lakeDir":".lake",
            "packages":[{"type":"path", "scope":"", "name":"dep", "dir":"dep",
                "manifestFile":"lake-manifest.json", "configFile":"lakefile.toml", "inherited":false}]
        }).to_string()).unwrap();
        fs::write(dep.join("lakefile.toml"), "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n").unwrap();
        let input = root.join("input.txt");
        let read = match case {
            "env" => "do return (← IO.getEnv \"TEST_READ\").getD \"missing\"".to_owned(),
            "isDir" => format!("do return toString (← (System.FilePath.mk {input:?}).isDir)"),
            "metadata" => format!("do return toString (← (System.FilePath.mk {input:?}).metadata).byteSize"),
            "unclassified" => "pure \"stable\"".to_owned(),
            _ => format!("IO.FS.readFile {input:?}"),
        };
        fs::write(dep.join("Dep/Read.lean"), format!("def readPayload : IO String := {read}\n")).unwrap();
        fs::write(dep.join("Dep.lean"), "import Lean\nimport Dep.Read\nelab \"externalValue\" : term => do return Lean.mkStrLit (← readPayload)\ndef externalPayload : String := externalValue\n").unwrap();
        let build = |value: &str| {
            let mut cmd = Command::new(turbo_bin());
            fixture.apply_env(&mut cmd);
            match case {
                "env" => { cmd.env("TEST_READ", value); }
                "isDir" if value == "other" => fs::create_dir(&input).unwrap(),
                "isDir" | "unclassified" => (),
                "metadata" if value == "other" => fs::write(&input, "longer").unwrap(),
                _ => fs::write(&input, value).unwrap(),
            }
            let out = cmd.current_dir(root).args(["--no-daemon", "--json", "build", "Demo"]).output().unwrap();
            assert!(out.status.success(), "{out:?}");
            let report = parse_json_stdout(&out, "split host read");
            let expected = if case == "unclassified" && value == "other" { 3 } else { 4 };
            assert_eq!(report["modules_compiled"], expected, "{case}: {report}");
            file_blake3(&dep.join(".lake/build/lib/lean/Dep.olean"))
        };
        let before = build("first");
        let after = build("other");
        if case != "unclassified" {
            assert_ne!(before, after, "{case}");
        }
    }
}

#[test]
fn fast_local_never_transports_audited_manifests() {
    let fixture = fast_local_project("def payload := 42\n");
    let build = fixture.proj_dir.join(".lake/build");
    let manifest = build.join(".turbo_verified_sources.json");
    let audited = fast_build(&fixture, &["--audit"]);
    assert!(manifest.is_file());
    let local = fast_build(&fixture, &[]);
    let restore = || {
        fs::remove_dir_all(&build).unwrap();
        assert_eq!(fast_build(&fixture, &[])["status"], "cache_hit");
        assert!(build.join("lib/lean/Demo.olean").is_file());
        assert!(!manifest.exists());
    };
    restore();
    let db = rusqlite::Connection::open(fixture.cache_dir.join("state.db")).unwrap();
    let injected = db.execute(
        "INSERT INTO action_outputs SELECT ?1, rel_path, blob_hash FROM action_outputs
         WHERE action_key = ?2 AND rel_path = '.lake/build/.turbo_verified_sources.json'",
        [local["action_key"].as_str().unwrap(), audited["action_key"].as_str().unwrap()],
    ).unwrap();
    assert_eq!(injected, 1);
    restore();
}

#[test]
fn fast_local_default_build_rechecks_embedded_inputs() {
    let fixture = fast_local_project("def payload : String := include_str \"../input.txt\"\n");
    check_external_change(&fixture, &[]);
}

fn check_external_change(fixture: &Pillar1Fixture, targets: &[&str]) {
    let input = fixture.proj_dir.join("input.txt");
    let artifact = fixture.proj_dir.join(".lake/build/lib/lean/Demo/Input.olean");
    fs::write(&input, "first").unwrap();
    let first = fast_build(fixture, targets);
    if targets.is_empty() {
        assert_eq!(first["artifacts_stored"], 0);
    }
    let before = file_blake3(&artifact);
    fs::write(input, "other").unwrap();
    let report = fast_build(fixture, targets);
    assert_eq!(report["modules_compiled"], 2, "{report}");
    assert_ne!(before, file_blake3(&artifact));
}

#[test]
fn fast_local_default_build_rechecks_hygiene() {
    let fixture = fast_local_project("def payload := 42\n");
    fast_build(&fixture, &[]);
    fs::write(
        fixture.proj_dir.join("turbo-lean.toml"),
        "[hygiene]\ntest_modules = [\"Demo.Input\"]\n",
    )
    .unwrap();
    for _ in 0..2 {
        let report = fast_build(&fixture, &[]);
        assert_eq!(report["artifacts_stored"], 0);
        assert_eq!(report["modules_compiled"], 2, "{report}");
    }
}

#[test]
fn fast_local_warm_domain_rejects_audit() {
    let fixture = fast_local_project("def payload := 42\n");
    fast_build(&fixture, &[]);
    let out = fixture.run_turbo(&["build", "--audit", "--trust-domain", "local_unaudited"]);
    assert!(!out.status.success(), "{out:?}");
    assert!(String::from_utf8_lossy(&out.stderr).contains("local_unaudited"));
}

fn write_module_chain_project(proj: &Path) {
    fs::write(proj.join("lean-toolchain"), TOOLCHAIN).unwrap();
    fs::write(
        proj.join("lakefile.toml"),
        r#"name = "pillar1_proj"
version = "0.1.0"
defaultTargets = ["ModC"]

[[lean_lib]]
name = "ModA"

[[lean_lib]]
name = "PrivDep"

[[lean_lib]]
name = "ModB"

[[lean_lib]]
name = "ModC"
"#,
    )
    .unwrap();
    fs::write(proj.join(".gitignore"), "/.lake\n").unwrap();
    fs::write(
        proj.join("ModA.lean"),
        r#"module

@[expose] public def exposedConst : Nat := 10
public def opaqueConst : Nat := 7
public theorem pubThm : 1 + 1 = 2 := by exact rfl
private def secretHelper : Nat := 42
private theorem privThm : 1 + 1 = 2 := by exact rfl
"#,
    )
    .unwrap();
    fs::write(
        proj.join("PrivDep.lean"),
        r#"module

@[expose] public def privDepVal : Nat := 5
"#,
    )
    .unwrap();
    fs::write(
        proj.join("ModB.lean"),
        r#"module

public import ModA
import PrivDep

public theorem midThm : 1 + 1 = 2 := pubThm
public theorem midExposed : exposedConst = 10 := rfl
private theorem usePrivDep : privDepVal = 5 := rfl
"#,
    )
    .unwrap();
    fs::write(
        proj.join("ModC.lean"),
        r#"module

public import ModB

public theorem leafThm : 1 + 1 = 2 := midThm
public theorem leafExposed : exposedConst = 10 := midExposed
"#,
    )
    .unwrap();
}

#[test]
fn module_private_proof_edits_early_cutoff_downstream_builds_shards_and_zygote_ram() {
    let fx = Pillar1Fixture::new("positive_cutoff");
    write_module_chain_project(&fx.proj_dir);
    fx.run_git(&["init", "-q"]);
    fx.run_git(&["add", "."]);
    fx.run_git(&["commit", "-q", "-m", "initial module chain"]);

    let b1 = fx.run_turbo(&["--json", "build"]);
    assert!(
        b1.status.success(),
        "initial build failed:\n{}\n{}",
        String::from_utf8_lossy(&b1.stdout),
        String::from_utf8_lossy(&b1.stderr)
    );
    let lib_dir = fx.proj_dir.join(".lake/build/lib/lean");
    let a_olean = lib_dir.join("ModA.olean");
    let a_priv = lib_dir.join("ModA.olean.private");
    let a_srv = lib_dir.join("ModA.olean.server");
    let a_ilean = lib_dir.join("ModA.ilean");
    let b_olean = lib_dir.join("ModB.olean");
    let c_olean = lib_dir.join("ModC.olean");
    for p in [&a_olean, &a_priv, &a_srv, &a_ilean, &b_olean, &c_olean] {
        assert!(p.is_file(), "expected artifact {}", p.display());
    }
    let a_olean_h1 = file_blake3(&a_olean);
    let a_priv_h1 = file_blake3(&a_priv);
    let a_srv_h1 = file_blake3(&a_srv);
    let a_ilean_h1 = file_blake3(&a_ilean);
    let b_mtime_1 = fs::metadata(&b_olean).unwrap().modified().unwrap();
    let c_mtime_1 = fs::metadata(&c_olean).unwrap().modified().unwrap();

    // Warm theorem-shard caches for ModB and ModC.
    for target in ["ModB.lean", "ModC.lean"] {
        let warm1 = fx.run_turbo(&["--json", "check", target]);
        assert!(warm1.status.success(), "check {target} failed");
        let warm2 = parse_json_stdout(&fx.run_turbo(&["--json", "check", target]), target);
        assert!(
            matches!(warm2["status"].as_str(), Some("all_shards_cached" | "success")),
            "unexpected check status on {target}: {warm2}"
        );
        assert_eq!(
            warm2["cached"], warm2["total_theorems"],
            "expected warm theorem-shard hit on {target}: {warm2}"
        );
    }

    // Attach to live CoW Zygote pool and record initial `base_label` & base count.
    #[cfg(target_os = "linux")]
    let mut mcp = McpClient::spawn(&fx);
    #[cfg(target_os = "linux")]
    let (base_label_1, daemon_pid_1, bases_before_edit) = {
        let att1 = mcp.call_tool(
            "pool.attach",
            json!({ "worktree": fx.proj_dir.to_string_lossy() }),
        );
        assert_eq!(att1["ok"], true, "pool.attach 1 failed: {att1}");
        let chk1 = mcp.call_tool(
            "pool.check",
            json!({
                "worktree": fx.proj_dir.to_string_lossy(),
                "file": "ModC.lean"
            }),
        );
        assert_eq!(chk1["ok"], true, "pool.check ModC 1 failed: {chk1}");
        assert_eq!(chk1["verified"], true);
        let stats1 = mcp.call_tool("pool.stats", json!({}));
        (
            att1["base_label"].as_str().unwrap().to_string(),
            att1["daemon_pid"].as_u64().unwrap(),
            stats1["bases"].as_u64().unwrap(),
        )
    };

    // Pause briefly so any rebuilt artifact gets a strictly newer filesystem timestamp if touched.
    std::thread::sleep(Duration::from_millis(20));

    // Edit ModA.lean: multi-line tactic proof edit on `pubThm` (shifting lines!) + new `private`
    // theorem statement/proof + `private` helper constant. Public export signature is untouched!
    fs::write(
        fx.proj_dir.join("ModA.lean"),
        r#"module

@[expose] public def exposedConst : Nat := 10
public def opaqueConst : Nat := 7
public theorem pubThm : 1 + 1 = 2 := by
  have h1 : 1 + 1 = 2 := rfl
  have h2 : 1 + 1 = 2 := h1
  exact h2
private def secretHelper : Nat := 42
private theorem privThm : 3 + 3 = 6 := by
  decide
private theorem extraPrivLemma : 4 + 4 = 8 := rfl
"#,
    )
    .unwrap();

    // Rebuild: ONLY ModA may recompile; ModB and ModC MUST early-cutoff!
    let b2 = fx.run_turbo(&["--json", "build"]);
    assert!(
        b2.status.success(),
        "incremental build after private proof edit failed:\n{}\n{}",
        String::from_utf8_lossy(&b2.stdout),
        String::from_utf8_lossy(&b2.stderr)
    );
    let b2_json = parse_json_stdout(&b2, "build after private edit");
    assert_eq!(
        a_olean_h1,
        file_blake3(&a_olean),
        "ModA.olean public export bytes should remain identical"
    );
    assert_ne!(
        a_priv_h1,
        file_blake3(&a_priv),
        "ModA.olean.private MUST reflect private proof/theorem edits"
    );
    assert_ne!(
        a_srv_h1,
        file_blake3(&a_srv),
        "ModA.olean.server MUST reflect shifted line ranges / private decls"
    );
    assert_ne!(
        a_ilean_h1,
        file_blake3(&a_ilean),
        "ModA.ilean MUST reflect shifted line ranges"
    );
    assert_eq!(
        b_mtime_1,
        fs::metadata(&b_olean).unwrap().modified().unwrap(),
        "ModB.olean MUST NOT be rebuilt after private proof edit in ModA (build json: {b2_json})"
    );
    assert_eq!(
        c_mtime_1,
        fs::metadata(&c_olean).unwrap().modified().unwrap(),
        "ModC.olean MUST NOT be rebuilt after private proof edit in ModA (build json: {b2_json})"
    );

    // Downstream theorem-shard caches in ModB and ModC MUST still hit 100% (0 invalidations)!
    for target in ["ModB.lean", "ModC.lean"] {
        let chk = parse_json_stdout(&fx.run_turbo(&["--json", "check", target]), target);
        assert_eq!(
            chk["status"], "all_shards_cached",
            "downstream {target} theorem shards were spuriously invalidated by private edit in ModA: {chk}"
        );
    }

    // Commit private edit in ModA and verify CoW Zygote pool keeps the EXACT SAME `base_label`
    // and `bases == 1` (0 Zygote RAM evictions)!
    fx.run_git(&["add", "ModA.lean"]);
    fx.run_git(&["commit", "-q", "-m", "private proof edit in ModA"]);
    #[cfg(target_os = "linux")]
    {
        let att2 = mcp.call_tool(
            "pool.attach",
            json!({ "worktree": fx.proj_dir.to_string_lossy() }),
        );
        assert_eq!(att2["ok"], true, "pool.attach 2 failed: {att2}");
        assert_eq!(
            att2["base_label"].as_str().unwrap(),
            base_label_1,
            "Zygote CoW `base_label` MUST remain invariant across private proof edits in ModA: {att2}"
        );
        assert_eq!(
            att2["bases"].as_u64().unwrap(),
            bases_before_edit,
            "Zygote CoW pool MUST NOT spawn any new base master on private proof edits: {att2}"
        );
        assert_eq!(att2["daemon_pid"].as_u64().unwrap(), daemon_pid_1);

        let chk2 = mcp.call_tool(
            "pool.check",
            json!({
                "worktree": fx.proj_dir.to_string_lossy(),
                "file": "ModC.lean"
            }),
        );
        assert_eq!(chk2["ok"], true, "pool.check ModC 2 failed: {chk2}");
        assert_eq!(chk2["verified"], true);
    }

    // Private transitive import cutoff: ModB imports PrivDep privately (`import PrivDep`).
    // Editing PrivDep's public value + ModB's private theorem rebuilds PrivDep and ModB,
    // leaving ModB.olean unchanged so ModC.olean is NOT rebuilt and ModC theorem shards stay 100% cached!
    std::thread::sleep(Duration::from_millis(20));
    fs::write(
        fx.proj_dir.join("PrivDep.lean"),
        "module\n\n@[expose] public def privDepVal : Nat := 555\n",
    )
    .unwrap();
    fs::write(
        fx.proj_dir.join("ModB.lean"),
        r#"module

public import ModA
import PrivDep

public theorem midThm : 1 + 1 = 2 := pubThm
public theorem midExposed : exposedConst = 10 := rfl
private theorem usePrivDep : privDepVal = 555 := rfl
"#,
    )
    .unwrap();
    let b3 = fx.run_turbo(&["--json", "build"]);
    assert!(b3.status.success(), "build after PrivDep edit failed");
    assert_eq!(
        c_mtime_1,
        fs::metadata(&c_olean).unwrap().modified().unwrap(),
        "ModC.olean MUST NOT be rebuilt when privately-imported PrivDep changes behind unchanged ModB export"
    );
    let chk_c3 = parse_json_stdout(&fx.run_turbo(&["--json", "check", "ModC.lean"]), "ModC");
    assert_eq!(
        chk_c3["status"], "all_shards_cached",
        "ModC theorem shards MUST remain cached across PrivDep edit: {chk_c3}"
    );
}

#[test]
fn module_early_cutoff_blocks_private_leakage_and_invalidates_on_public_or_import_all_edits() {
    let fx = Pillar1Fixture::new("negative_controls");
    write_module_chain_project(&fx.proj_dir);
    fx.run_git(&["init", "-q"]);
    fx.run_git(&["add", "."]);
    fx.run_git(&["commit", "-q", "-m", "initial module chain"]);

    let b1 = fx.run_turbo(&["--json", "build"]);
    assert!(b1.status.success(), "initial build failed");

    // 1. No Private Constant Leakage: `module\nimport ModA` MUST NOT see `secretHelper`!
    fs::write(
        fx.proj_dir.join("LeakAttempt.lean"),
        r#"module

import ModA

theorem stealSecret : secretHelper = 42 := rfl
"#,
    )
    .unwrap();
    let leak_chk = fx.run_turbo(&["check", "LeakAttempt.lean"]);
    assert!(
        !leak_chk.status.success(),
        "`turbo-lean check` MUST reject access to ModA's `private def secretHelper` from `module` importer!"
    );

    #[cfg(target_os = "linux")]
    let mut mcp = McpClient::spawn(&fx);
    #[cfg(target_os = "linux")]
    let base_label_before = {
        let att = mcp.call_tool(
            "pool.attach",
            json!({ "worktree": fx.proj_dir.to_string_lossy() }),
        );
        assert_eq!(att["ok"], true);
        let pool_leak = mcp.call_tool(
            "pool.check",
            json!({
                "worktree": fx.proj_dir.to_string_lossy(),
                "file": "LeakAttempt.lean"
            }),
        );
        assert_eq!(
            pool_leak["ok"], false,
            "`pool.check` MUST NOT leak ModA's `private def secretHelper` into a public-only `module` importer: {pool_leak}"
        );
        att["base_label"].as_str().unwrap().to_string()
    };
    let _ = fs::remove_file(fx.proj_dir.join("LeakAttempt.lean"));

    // 2. `import all ModA` MUST access `secretHelper` AND MUST invalidate when `secretHelper` changes!
    fs::write(
        fx.proj_dir.join("InspectAll.lean"),
        r#"module

import all ModA

theorem seeSecret : secretHelper = 42 := rfl
"#,
    )
    .unwrap();
    let all_ok = fx.run_turbo(&["--json", "check", "InspectAll.lean"]);
    assert!(
        all_ok.status.success(),
        "`import all ModA` must be able to access `secretHelper`:\n{}\n{}",
        String::from_utf8_lossy(&all_ok.stdout),
        String::from_utf8_lossy(&all_ok.stderr)
    );
    #[cfg(target_os = "linux")]
    {
        let pool_all_ok = mcp.call_tool(
            "pool.check",
            json!({
                "worktree": fx.proj_dir.to_string_lossy(),
                "file": "InspectAll.lean"
            }),
        );
        assert_eq!(
            pool_all_ok["ok"], true,
            "`pool.check` must accept `import all ModA` accessing `secretHelper`: {pool_all_ok}"
        );
    }

    // Mutate `private def secretHelper := 99` in ModA, rebuild ModA, and commit:
    // `InspectAll.lean` (`import all ModA`) MUST NOT serve a stale cache hit!
    fs::write(
        fx.proj_dir.join("ModA.lean"),
        r#"module

@[expose] public def exposedConst : Nat := 10
public def opaqueConst : Nat := 7
public theorem pubThm : 1 + 1 = 2 := by exact rfl
private def secretHelper : Nat := 99
private theorem privThm : 1 + 1 = 2 := by exact rfl
"#,
    )
    .unwrap();
    let b_priv_def = fx.run_turbo(&["--json", "build"]);
    assert!(b_priv_def.status.success());
    fx.run_git(&["add", "ModA.lean"]);
    fx.run_git(&["commit", "-q", "-m", "change private secretHelper to 99"]);

    let all_stale = fx.run_turbo(&["check", "InspectAll.lean"]);
    assert!(
        !all_stale.status.success(),
        "`import all ModA` MUST invalidate when `private def secretHelper` changes from 42 to 99!"
    );
    #[cfg(target_os = "linux")]
    {
        let pool_all_stale = mcp.call_tool(
            "pool.check",
            json!({
                "worktree": fx.proj_dir.to_string_lossy(),
                "file": "InspectAll.lean"
            }),
        );
        assert_eq!(
            pool_all_stale["ok"], false,
            "`pool.check` on `import all ModA` MUST invalidate when `secretHelper` changes: {pool_all_stale}"
        );
    }
    let _ = fs::remove_file(fx.proj_dir.join("InspectAll.lean"));

    // 3. Public `@[expose] def` edit MUST invalidate downstream Merkle keys, theorem shards, and `base_label`!
    fs::write(
        fx.proj_dir.join("ModA.lean"),
        r#"module

@[expose] public def exposedConst : Nat := 999
public def opaqueConst : Nat := 7
public theorem pubThm : 1 + 1 = 2 := by exact rfl
private def secretHelper : Nat := 99
private theorem privThm : 1 + 1 = 2 := by exact rfl
"#,
    )
    .unwrap();
    let b_pub_break = fx.run_turbo(&["build"]);
    assert!(
        !b_pub_break.status.success(),
        "changing `@[expose] public def exposedConst` from 10 to 999 MUST recompile and fail ModB!"
    );
    let chk_b_break = fx.run_turbo(&["check", "ModB.lean"]);
    assert!(
        !chk_b_break.status.success(),
        "ModB theorem-shard cache MUST invalidate when upstream `@[expose] public def` changes!"
    );

    // Update ModB and ModC to `999`, rebuild, commit, and verify `base_label` changed!
    fs::write(
        fx.proj_dir.join("ModB.lean"),
        r#"module

public import ModA
import PrivDep

public theorem midThm : 1 + 1 = 2 := pubThm
public theorem midExposed : exposedConst = 999 := rfl
private theorem usePrivDep : privDepVal = 5 := rfl
"#,
    )
    .unwrap();
    fs::write(
        fx.proj_dir.join("ModC.lean"),
        r#"module

public import ModB

public theorem leafThm : 1 + 1 = 2 := midThm
public theorem leafExposed : exposedConst = 999 := midExposed
"#,
    )
    .unwrap();
    let b_fixed = fx.run_turbo(&["build"]);
    assert!(b_fixed.status.success(), "rebuild with updated 999 failed");
    fx.run_git(&["add", "ModA.lean", "ModB.lean", "ModC.lean"]);
    fx.run_git(&["commit", "-q", "-m", "update exposedConst to 999"]);

    #[cfg(target_os = "linux")]
    {
        let att_after = mcp.call_tool(
            "pool.attach",
            json!({ "worktree": fx.proj_dir.to_string_lossy() }),
        );
        assert_eq!(att_after["ok"], true);
        assert_ne!(
            att_after["base_label"].as_str().unwrap(),
            base_label_before,
            "Zygote CoW `base_label` MUST change when `@[expose] public def` changes!"
        );
    }

    // 4. Public theorem statement/signature edit on `module` MUST invalidate downstream `build` and `check`!
    fs::write(
        fx.proj_dir.join("ModA.lean"),
        r#"module

@[expose] public def exposedConst : Nat := 999
public def opaqueConst : Nat := 7
public theorem pubThm : 2 + 2 = 4 := by exact rfl
private def secretHelper : Nat := 99
private theorem privThm : 1 + 1 = 2 := by exact rfl
"#,
    )
    .unwrap();
    let b_sig_break = fx.run_turbo(&["build"]);
    assert!(
        !b_sig_break.status.success(),
        "changing `public theorem pubThm` statement MUST recompile and fail downstream ModB!"
    );
    let chk_sig_break = fx.run_turbo(&["check", "ModB.lean"]);
    assert!(
        !chk_sig_break.status.success(),
        "ModB theorem-shard cache MUST invalidate when upstream `public theorem` statement changes!"
    );

    // 5. Private helper `sorry` smuggled into unchanged `public theorem` statement MUST fail closed!
    fs::write(
        fx.proj_dir.join("ModA.lean"),
        r#"module

@[expose] public def exposedConst : Nat := 999
public def opaqueConst : Nat := 7
private theorem secretSorry : 1 + 1 = 2 := sorry
public theorem pubThm : 1 + 1 = 2 := secretSorry
private def secretHelper : Nat := 99
private theorem privThm : 1 + 1 = 2 := by exact rfl
"#,
    )
    .unwrap();
    let b_sorry_smuggle = fx.run_turbo(&["build"]);
    assert!(
        !b_sorry_smuggle.status.success(),
        "`turbo-lean build` MUST reject `module` smuggling `sorryAx` via a private helper!"
    );
    let chk_a_sorry = fx.run_turbo(&["check", "ModA.lean"]);
    assert!(
        !chk_a_sorry.status.success(),
        "`turbo-lean check ModA.lean` MUST reject `sorryAx` in private helper!"
    );
}

#[test]
fn module_early_cutoff_catches_prebuilt_private_and_hidden_axioms_and_keeps_legacy_non_module_full_invalidation(
) {
    // Part A: Prebuilt external git-pinned `module` package smuggling:
    //   1) `CleanMod`: pure `public theorem cleanPub` using `private def` -> MUST PASS (positive control)
    //   2) `PrivAxMod`: `private axiom badPriv` -> `public theorem smugglePrivAx` -> MUST FAIL CLOSED
    //      even though `_private.*.badPriv` is absent from the importer's `env.constants.map₁`!
    //   3) `HiddenImpMod`: private `import EvilDep.HiddenAxSrc` (`public axiom badHidden`) ->
    //      `public theorem smuggleHiddenAx` -> MUST FAIL CLOSED even though `badHidden` is absent
    //      from the importer's `env.constants.map₁`!
    let fx = Pillar1Fixture::new("axiom_and_legacy_controls");
    let dep_src_repo = fx.root.join("evildep_origin");
    fs::create_dir_all(dep_src_repo.join("EvilDep")).unwrap();
    fs::write(dep_src_repo.join("lean-toolchain"), TOOLCHAIN).unwrap();
    fs::write(
        dep_src_repo.join("lakefile.toml"),
        r#"name = "evildep"
version = "0.1.0"
defaultTargets = ["EvilDep"]

[[lean_lib]]
name = "EvilDep"
"#,
    )
    .unwrap();
    fs::write(
        dep_src_repo.join("EvilDep.lean"),
        "module\npublic import EvilDep.CleanMod\npublic import EvilDep.PrivAxMod\npublic import EvilDep.HiddenImpMod\n",
    )
    .unwrap();
    fs::write(
        dep_src_repo.join("EvilDep/CleanMod.lean"),
        r#"module

private def secretOne : Nat := 1
public theorem cleanPub : (1 : Nat) = 1 := by
  have _ : Nat := secretOne
  rfl
"#,
    )
    .unwrap();
    fs::write(
        dep_src_repo.join("EvilDep/PrivAxMod.lean"),
        r#"module

private axiom badPriv : (1 : Nat) = 2
public theorem smugglePrivAx : (1 : Nat) = 2 := badPriv
"#,
    )
    .unwrap();
    fs::write(
        dep_src_repo.join("EvilDep/HiddenAxSrc.lean"),
        r#"module

public axiom badHidden : (1 : Nat) = 2
"#,
    )
    .unwrap();
    fs::write(
        dep_src_repo.join("EvilDep/HiddenImpMod.lean"),
        r#"module

import EvilDep.HiddenAxSrc

public theorem smuggleHiddenAx : (1 : Nat) = 2 := badHidden
"#,
    )
    .unwrap();

    let git = resolve_git_bin().unwrap_or_else(|| PathBuf::from("git"));
    for args in [
        &["init", "-q"][..],
        &["add", "."][..],
        &["commit", "-q", "-m", "init evildep"][..],
    ] {
        let out = Command::new(&git)
            .arg("-C")
            .arg(&dep_src_repo)
            .args(args)
            .env("GIT_AUTHOR_NAME", "Test")
            .env("GIT_AUTHOR_EMAIL", "test@example.com")
            .env("GIT_COMMITTER_NAME", "Test")
            .env("GIT_COMMITTER_EMAIL", "test@example.com")
            .output()
            .unwrap();
        assert!(out.status.success(), "evildep git init failed");
    }
    let dep_rev = String::from_utf8(
        Command::new(&git)
            .arg("-C")
            .arg(&dep_src_repo)
            .args(["rev-parse", "HEAD"])
            .output()
            .unwrap()
            .stdout,
    )
    .unwrap()
    .trim()
    .to_string();

    let pkg_dir = fx.proj_dir.join(".lake/packages/evildep");
    fs::create_dir_all(pkg_dir.parent().unwrap()).unwrap();
    let clone_out = Command::new(&git)
        .args([
            "clone",
            "-q",
            &dep_src_repo.to_string_lossy(),
            &pkg_dir.to_string_lossy(),
        ])
        .output()
        .unwrap();
    assert!(clone_out.status.success(), "clone evildep failed");

    // Prebuild `evildep` with stock `lake build` so `.olean` artifacts exist in `.lake/packages/evildep/.lake/build/lib/lean`
    // (simulating a prehydrated Lake dependency whose exported `.olean`s omit private constants from `map₁`).
    let mut lake_cmd = Command::new("lake");
    fx.apply_env(&mut lake_cmd);
    let lake_out = lake_cmd
        .current_dir(&pkg_dir)
        .arg("build")
        .output()
        .expect("run lake build on evildep");
    assert!(
        lake_out.status.success(),
        "lake build evildep failed:\n{}\n{}",
        String::from_utf8_lossy(&lake_out.stdout),
        String::from_utf8_lossy(&lake_out.stderr)
    );

    fs::write(fx.proj_dir.join("lean-toolchain"), TOOLCHAIN).unwrap();
    fs::write(fx.proj_dir.join(".gitignore"), "/.lake\n").unwrap();
    fs::write(
        fx.proj_dir.join("lakefile.toml"),
        r#"name = "consumer_proj"
version = "0.1.0"
defaultTargets = ["UseClean"]

[[require]]
name = "evildep"
path = ".lake/packages/evildep"

[[lean_lib]]
name = "UseClean"
"#,
    )
    .unwrap();
    fs::write(
        fx.proj_dir.join("lake-manifest.json"),
        serde_json::to_string_pretty(&json!({
            "version": "1.1.0",
            "packagesDir": ".lake/packages",
            "lakeDir": ".lake",
            "name": "consumer_proj",
            "packages": [{
                "type": "git",
                "scope": "",
                "name": "evildep",
                "url": dep_src_repo.to_string_lossy(),
                "rev": dep_rev,
                "inputRev": "HEAD",
                "subDir": null,
                "inherited": false,
                "configFile": "lakefile.toml"
            }]
        }))
        .unwrap(),
    )
    .unwrap();
    fs::write(
        fx.proj_dir.join("UseClean.lean"),
        r#"module

import EvilDep.CleanMod

public theorem ok1 : (1 : Nat) = 1 := cleanPub
public theorem ok2 : (2 : Nat) = 2 := rfl
"#,
    )
    .unwrap();
    fx.run_git(&["init", "-q"]);
    fx.run_git(&["add", "."]);
    fx.run_git(&["commit", "-q", "-m", "init consumer"]);

    // Positive control: pure exported `module` theorem in prebuilt package MUST pass!
    let clean_chk = fx.run_turbo(&["check", "UseClean.lean"]);
    assert!(
        clean_chk.status.success(),
        "positive control `UseClean.lean` importing pure `module` theorem MUST succeed:\n{}\n{}",
        String::from_utf8_lossy(&clean_chk.stdout),
        String::from_utf8_lossy(&clean_chk.stderr)
    );

    // Negative control 1 (reproduces Track A `b1de41c2` Case 1):
    // `private axiom badPriv` inside `EvilDep.PrivAxMod` is NOT in `env.constants.map₁` at `.exported`
    // import level, yet MUST be retained from `exportedAxiomsExt` and rejected on BOTH 1-theorem
    // (whole-module) and 2-theorem (sharded) checks!
    for (case_label, victim_src, expected_ax) in [
        (
            "private_axiom_single_thm",
            "module\n\nimport EvilDep.PrivAxMod\n\npublic theorem pwn1 : (1 : Nat) = 2 := smugglePrivAx\n",
            "badPriv",
        ),
        (
            "private_axiom_multi_thm_sharded",
            "module\n\nimport EvilDep.PrivAxMod\n\npublic theorem helperOk : True := trivial\npublic theorem pwn1 : (1 : Nat) = 2 := smugglePrivAx\n",
            "badPriv",
        ),
        (
            "privately_imported_axiom_single_thm",
            "module\n\nimport EvilDep.HiddenImpMod\n\npublic theorem pwn2 : (1 : Nat) = 2 := smuggleHiddenAx\n",
            "badHidden",
        ),
        (
            "privately_imported_axiom_multi_thm_sharded",
            "module\n\nimport EvilDep.HiddenImpMod\n\npublic theorem helperOk : True := trivial\npublic theorem pwn2 : (1 : Nat) = 2 := smuggleHiddenAx\n",
            "badHidden",
        ),
    ] {
        let victim_file = fx.proj_dir.join("Victim.lean");
        fs::write(&victim_file, victim_src).unwrap();
        let out = fx.run_turbo(&["check", "Victim.lean"]);
        let diag = format!(
            "{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            !out.status.success(),
            "`{case_label}` MUST fail closed via KernelAudit when exported `module` theorem smuggles `{expected_ax}`:\n{diag}"
        );
        assert!(
            diag.contains(expected_ax),
            "`{case_label}` diagnostic MUST report smuggled axiom `{expected_ax}`, got:\n{diag}"
        );
        let _ = fs::remove_file(&victim_file);
    }

    // Part B: Legacy non-`module` private proof/body edit MUST NOT early-cutoff (fail-closed full invalidation)!
    let fx_leg = Pillar1Fixture::new("legacy_non_module_control");
    fs::write(fx_leg.proj_dir.join("lean-toolchain"), TOOLCHAIN).unwrap();
    fs::write(fx_leg.proj_dir.join(".gitignore"), "/.lake\n").unwrap();
    fs::write(
        fx_leg.proj_dir.join("lakefile.toml"),
        r#"name = "legacy_proj"
version = "0.1.0"
defaultTargets = ["LegacyB"]

[[lean_lib]]
name = "LegacyA"

[[lean_lib]]
name = "LegacyB"
"#,
    )
    .unwrap();
    fs::write(
        fx_leg.proj_dir.join("LegacyA.lean"),
        r#"theorem legPub : 1 + 1 = 2 := by exact rfl
private theorem legPriv : 2 + 2 = 4 := by exact rfl
"#,
    )
    .unwrap();
    fs::write(
        fx_leg.proj_dir.join("LegacyB.lean"),
        r#"import LegacyA

theorem legDown1 : 1 + 1 = 2 := legPub
theorem legDown2 : 3 + 3 = 6 := rfl
"#,
    )
    .unwrap();
    fx_leg.run_git(&["init", "-q"]);
    fx_leg.run_git(&["add", "."]);
    fx_leg.run_git(&["commit", "-q", "-m", "init legacy chain"]);

    let lb1 = fx_leg.run_turbo(&["--json", "build"]);
    assert!(lb1.status.success(), "initial legacy build failed");
    let lchk1 = fx_leg.run_turbo(&["--json", "check", "LegacyB.lean"]);
    assert!(lchk1.status.success(), "initial LegacyB check failed");

    #[cfg(target_os = "linux")]
    let mut leg_mcp = McpClient::spawn(&fx_leg);
    #[cfg(target_os = "linux")]
    let leg_base_before = {
        let att = leg_mcp.call_tool(
            "pool.attach",
            json!({ "worktree": fx_leg.proj_dir.to_string_lossy() }),
        );
        assert_eq!(att["ok"], true);
        att["base_label"].as_str().unwrap().to_string()
    };

    // Edit ONLY the `private theorem legPriv` proof in non-`module` `LegacyA.lean`:
    // because `LegacyA.lean` has NO `module` header, downstream `LegacyB` MUST recompile (no early-cutoff),
    // `LegacyB` shards MUST re-verify (`shard_misses > 0`), and `base_label` MUST change!
    fs::write(
        fx_leg.proj_dir.join("LegacyA.lean"),
        r#"theorem legPub : 1 + 1 = 2 := by exact rfl
private theorem legPriv : 2 + 2 = 4 := by
  have h : 2 + 2 = 4 := rfl
  exact h
"#,
    )
    .unwrap();
    let lb2 = fx_leg.run_turbo(&["--json", "build"]);
    assert!(lb2.status.success(), "second legacy build failed");
    let lb2_json = parse_json_stdout(&lb2, "legacy build 2");
    assert_eq!(
        lb2_json["modules_compiled"].as_u64(),
        Some(2),
        "legacy non-`module` private edit MUST recompile both LegacyA and LegacyB (modules_compiled == 2): {lb2_json}"
    );
    assert_eq!(
        lb2_json["modules_cached"].as_u64(),
        Some(0),
        "legacy non-`module` private edit MUST NOT cache LegacyB (modules_cached == 0): {lb2_json}"
    );
    let lchk2 = fx_leg.run_turbo(&["--json", "check", "LegacyB.lean"]);
    assert!(lchk2.status.success(), "second LegacyB check failed");
    let lchk2_json = parse_json_stdout(&lchk2, "legacy check 2");
    assert_ne!(
        lchk2_json["mode"].as_str(),
        Some("all_shards_cached"),
        "legacy non-`module` private edit MUST invalidate downstream theorem-shard cache: {lchk2_json}"
    );

    fx_leg.run_git(&["add", "LegacyA.lean"]);
    fx_leg.run_git(&["commit", "-q", "-m", "edit private proof in legacy non-module file"]);
    #[cfg(target_os = "linux")]
    {
        let att_after = leg_mcp.call_tool(
            "pool.attach",
            json!({ "worktree": fx_leg.proj_dir.to_string_lossy() }),
        );
        assert_eq!(att_after["ok"], true);
        assert_ne!(
            att_after["base_label"].as_str().unwrap(),
            leg_base_before,
            "legacy non-`module` private edit MUST change Zygote CoW `base_label`!"
        );
    }
}
