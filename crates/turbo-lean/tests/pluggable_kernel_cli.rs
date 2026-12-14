use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{SystemTime, UNIX_EPOCH};

mod c_abi {
    pub fn route_kernel_engine(req: u8, con_leche: bool, alien: bool, trusted: bool) -> u8 {
        match (req, con_leche, alien, trusted) {
            (0, false, _, _) => 1,
            (0, true, _, _) => 2,
            (1, _, _, _) => 1,
            (2, true, _, _) => 2,
            (3, true, _, _) => 3,
            (4, _, true, false) => 4,
            (5, _, true, _) => 5,
            _ => 0,
        }
    }
}

mod lake_build {
    use std::path::Path;
    pub fn detect_toolchain(project_dir: &Path) -> String {
        std::fs::read_to_string(project_dir.join("lean-toolchain"))
            .map(|s| s.trim().to_string())
            .unwrap_or_else(|_| "unknown".to_string())
    }
}

mod db {
    pub fn export_auth_key(_: Option<&std::path::Path>) -> Option<[u8; 32]> { Some([7; 32]) }
}

mod shm_cache {
    pub(crate) fn record_child_exit_status(_: std::process::ExitStatus) {}
}

mod splitter {
    /// `*`-glob match (`*` matches any, possibly empty, run of characters); mirrors
    /// `crate::splitter::glob_match` and the zygote's `globMatch`.
    pub(crate) fn glob_match(pat: &str, s: &str) -> bool {
        match pat.split_once('*') {
            None => pat == s,
            Some((head, rest)) => {
                s.starts_with(head)
                    && (0..=s.len() - head.len())
                        .filter(|i| s.is_char_boundary(head.len() + i))
                        .any(|i| glob_match(rest, &s[head.len() + i..]))
            }
        }
    }
}

#[allow(dead_code)]
#[path = "../src/kernel.rs"]
mod kernel;

struct KernelTestFixture {
    root: PathBuf,
}

impl KernelTestFixture {
    fn new(name: &str) -> Self {
        let root = std::env::temp_dir().join(format!(
            "turbo_pluggable_kernel_{}_{}_{}",
            name,
            std::process::id(),
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        fs::create_dir_all(&root).unwrap();
        Self { root }
    }

    fn git_bin() -> String {
        std::env::var("TURBO_LEAN_GIT").unwrap_or_else(|_| "git".to_string())
    }

    fn run_git(&self, repo: &Path, args: &[&str]) {
        let out = Command::new(Self::git_bin())
            .current_dir(repo)
            .args(args)
            .env("GIT_AUTHOR_NAME", "Test User")
            .env("GIT_AUTHOR_EMAIL", "test@example.com")
            .env("GIT_COMMITTER_NAME", "Test User")
            .env("GIT_COMMITTER_EMAIL", "test@example.com")
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "git {args:?} failed:\n{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    fn cli(&self, cache_tag: &str) -> Command {
        let cache_dir = self.root.join(format!("cache-{cache_tag}"));
        let staging_dir = self.root.join(format!("staging-{cache_tag}"));
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_turbo-lean"));
        cmd.current_dir(&self.root)
            .env("TURBO_LEAN_HOME", &cache_dir)
            .env("TURBO_LEAN_STAGING_DIR", &staging_dir)
            .env("TURBO_LEAN_NO_DAEMON", "1")
            .env("TURBO_LEAN_TELEMETRY", "off")
            .env("TURBO_LEAN_NO_REMOTE_TELEMETRY", "1")
            .env_remove("TURBO_LEAN_KERNEL_ENGINE")
            .env_remove("TURBO_LEAN_KERNEL_ENGINE_FROM_CONFIG")
            // Never inherit an ambient con-leche override; tests that need one set it explicitly
            // on the spawned `Command` (`.env(kernel::CON_LECHE_BIN_ENV, ..)`).
            .env_remove(kernel::CON_LECHE_BIN_ENV)
            .env_remove(kernel::ALIEN_BIN_ENV)
            .env_remove(kernel::ALIEN_SHA256_ENV)
            .env_remove(kernel::LEAN_EXPORT_BIN_ENV);
        cmd
    }
}

impl Drop for KernelTestFixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn assert_ok(out: &Output, ctx: &str) {
    assert!(
        out.status.success(),
        "{ctx} expected success, failed with {:?}:\nstdout:\n{}\nstderr:\n{}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

fn assert_err(out: &Output, ctx: &str) {
    assert!(
        !out.status.success(),
        "{ctx} expected failure, succeeded:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn check_kernel_precedence_fail_closed_and_json_provenance() {
    let f = KernelTestFixture::new("check");
    let proj = f.root.join("proj");
    fs::create_dir_all(&proj).unwrap();
    let toolchain = include_str!("../../../lean/lean-toolchain").trim();
    fs::write(proj.join("lean-toolchain"), format!("{toolchain}\n")).unwrap();
    fs::write(proj.join("Sample.lean"), "theorem t1 : 1 + 1 = 2 := rfl\n").unwrap();

    // 1. Default `--kernel auto` resolves to `standard` with full provenance in `--json`.
    fs::write(
        proj.join("turbo-lean.toml"),
        "[kernel]\nengine = \"standard\"\n",
    )
    .unwrap();
    let std_cfg_out = f
        .cli("c0")
        .args([
            "--json",
            "check",
            proj.join("Sample.lean").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_ok(&std_cfg_out, "check with [kernel] engine = \"standard\"");
    let v_std_cfg: Value = serde_json::from_slice(&std_cfg_out.stdout).unwrap();
    assert_eq!(v_std_cfg["kernel_engine"], "standard");
    assert_eq!(v_std_cfg["kernel_requested"], "standard");
    fs::remove_file(proj.join("turbo-lean.toml")).unwrap();

    let out = f
        .cli("c1")
        .args([
            "--json",
            "check",
            proj.join("Sample.lean").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_ok(&out, "default check");
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["kernel_engine"], "standard");
    assert_eq!(v["kernel_requested"], "auto");
    assert_eq!(v["lean_toolchain"], toolchain);
    assert!(v["con_leche_rev"].is_null());

    // 2. Explicit `--kernel con-leche` and `--kernel both` fail closed when unbundled.
    for req in ["con-leche", "con_leche", "both", "bogus"] {
        let bad_out = f
            .cli("c2")
            .args([
                "--json",
                "check",
                "--kernel",
                req,
                proj.join("Sample.lean").to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert_err(&bad_out, &format!("check --kernel {req}"));
    }

    // 3. `[kernel] engine = "con-leche"` in `turbo-lean.toml` fails closed by default,
    //    is overridden by `TURBO_LEAN_KERNEL_ENGINE=standard`, and CLI `--kernel` wins over env.
    fs::write(
        proj.join("turbo-lean.toml"),
        "[kernel]\nengine = \"con-leche\"\n",
    )
    .unwrap();
    let cfg_fail = f
        .cli("c3")
        .args([
            "--json",
            "check",
            proj.join("Sample.lean").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_err(&cfg_fail, "check with [kernel] engine = con-leche");

    let env_override = f
        .cli("c3")
        .env("TURBO_LEAN_KERNEL_ENGINE", "standard")
        .args([
            "--json",
            "check",
            proj.join("Sample.lean").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_ok(&env_override, "env overrides config");
    let v_env: Value = serde_json::from_slice(&env_override.stdout).unwrap();
    assert_eq!(v_env["kernel_engine"], "standard");
    assert_eq!(v_env["kernel_requested"], "standard");

    let cli_over_env = f
        .cli("c3")
        .env("TURBO_LEAN_KERNEL_ENGINE", "con-leche")
        .args([
            "--json",
            "check",
            "--kernel",
            "standard",
            proj.join("Sample.lean").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_ok(&cli_over_env, "CLI --kernel overrides env");
    let v_cli: Value = serde_json::from_slice(&cli_over_env.stdout).unwrap();
    assert_eq!(v_cli["kernel_engine"], "standard");
    assert_eq!(v_cli["kernel_requested"], "standard");
    fs::remove_file(proj.join("turbo-lean.toml")).unwrap();

    // 4. Outer sentinel `lean-toolchain` in CWD (`f.root`) must NOT shadow `proj/lean-toolchain`
    //    when invoking `check` without `--project-dir` on relative/absolute file, `--decl`, or dir.
    fs::write(
        f.root.join("lean-toolchain"),
        "leanprover/lean4:v4.0.0-outer-sentinel\n",
    )
    .unwrap();
    for (tag, args) in [
        ("c4_rel", vec!["--json", "check", "proj/Sample.lean"]),
        (
            "c4_abs",
            vec![
                "--json",
                "check",
                proj.join("Sample.lean").to_str().unwrap(),
            ],
        ),
        (
            "c4_decl",
            vec!["--json", "check", "proj/Sample.lean", "--decl", "t1"],
        ),
        ("c4_dir", vec!["--json", "check", "proj"]),
    ] {
        let nested_out = f.cli(tag).args(&args).output().unwrap();
        assert_ok(&nested_out, tag);
        let v_nested: Value = serde_json::from_slice(&nested_out.stdout).unwrap();
        assert_eq!(v_nested["kernel_engine"], "standard");
        assert_eq!(v_nested["lean_toolchain"], toolchain);
        assert_ne!(
            v_nested["lean_toolchain"],
            "leanprover/lean4:v4.0.0-outer-sentinel"
        );
    }
    assert!(!f.root.join(".lake").exists());
}

#[test]
fn pr_and_ci_verify_base_policy_isolation_and_receipt_verification() {
    let f = KernelTestFixture::new("pr_ci");
    let repo = f.root.join("repo");
    fs::create_dir_all(&repo).unwrap();
    let toolchain = include_str!("../../../lean/lean-toolchain").trim();

    f.run_git(&repo, &["init", "-b", "main"]);
    fs::write(repo.join("lean-toolchain"), format!("{toolchain}\n")).unwrap();
    fs::write(
        repo.join("lakefile.toml"),
        "name = \"demo\"\ndefaultTargets = [\"Demo\"]\n[[lean_lib]]\nname = \"Demo\"\n",
    )
    .unwrap();
    fs::write(
        repo.join("turbo-lean.toml"),
        "[kernel]\nengine = \"standard\"\n",
    )
    .unwrap();
    fs::write(
        repo.join("Demo.lean"),
        "theorem sample (n : Nat) : n + 0 = n := by simp\n",
    )
    .unwrap();
    f.run_git(&repo, &["add", "."]);
    f.run_git(&repo, &["commit", "-m", "base commit"]);

    // Create an untrusted PR branch that mutates `turbo-lean.toml` to an invalid/unsupported engine
    // and edits a proof body.
    f.run_git(&repo, &["checkout", "-b", "pr-branch"]);
    fs::write(
        repo.join("turbo-lean.toml"),
        "[kernel]\nengine = \"not-a-valid-engine\"\n",
    )
    .unwrap();
    fs::write(
        repo.join("Demo.lean"),
        "theorem sample (n : Nat) : n + 0 = n := Nat.add_zero n\n",
    )
    .unwrap();
    f.run_git(&repo, &["add", "."]);
    f.run_git(&repo, &["commit", "-m", "untrusted pr edit"]);

    // 1. `ci-verify` without `--base` ignores checkout `turbo-lean.toml` AND inherited FROM_CONFIG=1,
    //    emitting a valid receipt with kernel provenance.
    let ci_receipt_path = f.root.join("ci-receipt.json");
    let ci_out = f
        .cli("ci")
        .env("TURBO_LEAN_KERNEL_ENGINE", "con-leche")
        .env("TURBO_LEAN_KERNEL_ENGINE_FROM_CONFIG", "1")
        .args([
            "--json",
            "ci-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--mode",
            "trusted",
            "--receipt",
            ci_receipt_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_ok(&ci_out, "ci-verify without --base ignores checkout config");
    let ci_json: Value = serde_json::from_slice(&ci_out.stdout).unwrap();
    assert_eq!(ci_json["kernel_engine"], "standard");
    assert_eq!(ci_json["kernel_requested"], "auto");
    assert_eq!(ci_json["lean_toolchain"], toolchain);
    assert!(ci_json["con_leche_rev"].is_null());

    // Explicit caller env (without FROM_CONFIG=1) in `ci-verify` without `--base` still applies and fails closed.
    let ci_env_fail = f
        .cli("ci")
        .env("TURBO_LEAN_KERNEL_ENGINE", "con-leche")
        .args([
            "--json",
            "ci-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--mode",
            "trusted",
        ])
        .output()
        .unwrap();
    assert_err(
        &ci_env_fail,
        "ci-verify explicit caller env con-leche fails closed",
    );

    // 2. `pr-verify --base main` reads `[kernel] engine = "standard"` from `main`, ignoring the
    //    malicious `not-a-valid-engine` on `pr-branch`.
    let pr_receipt_path = f.root.join("pr-receipt.json");
    let pr_out = f
        .cli("ci")
        .args([
            "--json",
            "pr-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--base",
            "main",
            "--mode",
            "trusted",
            "--receipt",
            pr_receipt_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_ok(&pr_out, "pr-verify reads [kernel] engine at --base");
    let pr_json: Value = serde_json::from_slice(&pr_out.stdout).unwrap();
    assert_eq!(pr_json["kernel_engine"], "standard");
    assert_eq!(pr_json["kernel_requested"], "standard");
    assert_eq!(pr_json["lean_toolchain"], toolchain);
    assert!(pr_json["con_leche_rev"].is_null());

    // Explicit `--kernel both` on `pr-verify` fails closed and does NOT write a receipt.
    let missing_receipt = f.root.join("must-not-exist-receipt.json");
    let pr_both_fail = f
        .cli("ci")
        .args([
            "--json",
            "pr-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--base",
            "main",
            "--mode",
            "trusted",
            "--kernel",
            "both",
            "--receipt",
            missing_receipt.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_err(&pr_both_fail, "pr-verify --kernel both fails closed");
    assert!(!missing_receipt.exists());

    // 3. `verify-receipt` succeeds on valid v2 receipts and fails closed on tampered provenance.
    let pr_rec_val: Value = serde_json::from_slice(&fs::read(&pr_receipt_path).unwrap()).unwrap();
    assert_eq!(pr_rec_val["schema_version"], 2);
    let vr_ok = f
        .cli("vr")
        .args([
            "--json",
            "verify-receipt",
            pr_receipt_path.to_str().unwrap(),
            "--baseline-receipt",
            ci_receipt_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_ok(&vr_ok, "verify-receipt on valid pr+ci receipts");
    let vr_json: Value = serde_json::from_slice(&vr_ok.stdout).unwrap();
    assert_eq!(vr_json["status"], "receipt_verified");
    assert_eq!(vr_json["schema_version"], 2);
    assert_eq!(vr_json["kernel_engine"], "standard");
    assert_eq!(vr_json["lean_toolchain"], toolchain);
    assert!(vr_json["con_leche_rev"].is_null());

    // Legacy `schema_version = 1` receipts remain verifiable standalone AND as `--baseline-receipt`
    // for a `schema_version = 2` receipt.
    let per_file = pr_rec_val["per_file_interfaces"].as_object().unwrap();
    let mut v1_payload = format!(
        "turbo-lean-verification-receipt-v1\nschema_version:1\nmode:{}\ninterface_hash:{}\naction_key:legacy-v1-act\nfiles_audited:{}\ntheorem_shards:{}\nforbidden_constructs_found:0\n",
        pr_rec_val["mode"].as_str().unwrap(),
        pr_rec_val["interface_hash"].as_str().unwrap(),
        pr_rec_val["files_audited"].as_u64().unwrap(),
        pr_rec_val["theorem_shards"].as_u64().unwrap(),
    );
    for (rel_path, ih_val) in per_file {
        v1_payload.push_str(&format!("file:{rel_path}={}\n", ih_val.as_str().unwrap()));
    }
    let v1_blake3 = blake3::hash(v1_payload.as_bytes()).to_hex().to_string();
    let legacy_v1_path = f.root.join("legacy-v1-receipt.json");
    let legacy_v1_json = serde_json::json!({
        "schema_version": 1,
        "mode": pr_rec_val["mode"],
        "interface_hash": pr_rec_val["interface_hash"],
        "action_key": "legacy-v1-act",
        "files_audited": pr_rec_val["files_audited"],
        "theorem_shards": pr_rec_val["theorem_shards"],
        "forbidden_constructs_found": 0,
        "per_file_interfaces": pr_rec_val["per_file_interfaces"],
        "receipt_blake3": v1_blake3,
    });
    fs::write(
        &legacy_v1_path,
        serde_json::to_vec_pretty(&legacy_v1_json).unwrap(),
    )
    .unwrap();
    let vr_v1_ok = f
        .cli("vr")
        .args(["--json", "verify-receipt", legacy_v1_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert_ok(&vr_v1_ok, "verify-receipt accepts legacy v1 receipt");
    let vr_v1_json: Value = serde_json::from_slice(&vr_v1_ok.stdout).unwrap();
    assert_eq!(vr_v1_json["status"], "receipt_verified");
    assert_eq!(vr_v1_json["schema_version"], 1);
    assert!(vr_v1_json["kernel_engine"].is_null());
    assert!(vr_v1_json["lean_toolchain"].is_null());
    assert!(vr_v1_json["con_leche_rev"].is_null());

    let vr_v2_vs_v1_base = f
        .cli("vr")
        .args([
            "--json",
            "verify-receipt",
            pr_receipt_path.to_str().unwrap(),
            "--baseline-receipt",
            legacy_v1_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_ok(
        &vr_v2_vs_v1_base,
        "verify-receipt accepts legacy v1 baseline for v2 receipt",
    );

    // Tamper `lean_toolchain` without recomputing `receipt_blake3` -> BLAKE3 mismatch rejected.
    let mut tampered: Value = serde_json::from_slice(&fs::read(&pr_receipt_path).unwrap()).unwrap();
    tampered["lean_toolchain"] = Value::String("leanprover/lean4:v4.28.0".to_string());
    let tampered_path = f.root.join("tampered-receipt.json");
    fs::write(
        &tampered_path,
        serde_json::to_vec_pretty(&tampered).unwrap(),
    )
    .unwrap();
    let vr_tampered = f
        .cli("vr")
        .args(["--json", "verify-receipt", tampered_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert_err(
        &vr_tampered,
        "verify-receipt rejects tampered lean_toolchain",
    );

    // Provenance invariant violation (`standard` with non-null `con_leche_rev`) fails closed.
    let mut bad_inv: Value = serde_json::from_slice(&fs::read(&pr_receipt_path).unwrap()).unwrap();
    bad_inv["con_leche_rev"] = Value::String("deadbeef".to_string());
    let bad_inv_path = f.root.join("bad-inv-receipt.json");
    fs::write(&bad_inv_path, serde_json::to_vec_pretty(&bad_inv).unwrap()).unwrap();
    let vr_bad_inv = f
        .cli("vr")
        .args(["--json", "verify-receipt", bad_inv_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert_err(
        &vr_bad_inv,
        "verify-receipt rejects standard + con_leche_rev",
    );

    // 4. If `--base` itself sets `[kernel] engine = "con-leche"`, `pr-verify --base` fails closed.
    f.run_git(&repo, &["checkout", "main"]);
    fs::write(
        repo.join("turbo-lean.toml"),
        "[kernel]\nengine = \"con-leche\"\n",
    )
    .unwrap();
    f.run_git(&repo, &["add", "turbo-lean.toml"]);
    f.run_git(&repo, &["commit", "-m", "base requires con-leche"]);
    f.run_git(&repo, &["checkout", "pr-branch"]);
    fs::write(
        repo.join("turbo-lean.toml"),
        "[kernel]\nengine = \"standard\"\n",
    )
    .unwrap();
    f.run_git(&repo, &["add", "turbo-lean.toml"]);
    f.run_git(
        &repo,
        &["commit", "-m", "pr tries to downgrade to standard"],
    );

    let pr_downgrade_attempt = f
        .cli("ci")
        .args([
            "--json",
            "pr-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--base",
            "main",
            "--mode",
            "trusted",
        ])
        .output()
        .unwrap();
    assert_err(
        &pr_downgrade_attempt,
        "pr-verify cannot downgrade base [kernel] engine = con-leche",
    );
}

#[cfg(unix)]
fn write_executable_script(path: &Path, body: &str) {
    use std::io::Write;
    use std::os::unix::fs::PermissionsExt;
    use std::sync::atomic::{AtomicU64, Ordering};
    static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let file_name = path
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("script");
    let tmp_path = path.with_file_name(format!(".{file_name}.tmp.{}.{seq}", std::process::id()));
    {
        let mut f = fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp_path)
            .unwrap();
        f.write_all(body.as_bytes()).unwrap();
        f.sync_all().unwrap();
        drop(f);
    }
    let mut perms = fs::metadata(&tmp_path).unwrap().permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&tmp_path, perms).unwrap();
    fs::rename(&tmp_path, path).unwrap();
}

#[cfg(unix)]
#[test]
fn con_leche_exit_code_protocol_and_verified_cli_flags() {
    let f = KernelTestFixture::new("con_leche_runner");
    let mock_bin = f.root.join("mock-con-leche.sh");
    let args_log = f.root.join("args.log");
    let sp_dir = f.root.join("oleans");
    let scratch_dir = f.root.join("scratch-tmp");
    fs::create_dir_all(&sp_dir).unwrap();
    fs::create_dir_all(&scratch_dir).unwrap();

    write_executable_script(
        &mock_bin,
        &format!(
            "#!/usr/bin/env bash\nprintf '%s\\n' \"$@\" > \"{}\"\nprintf 'TMPDIR=%s\\n' \"$TMPDIR\" >> \"{}\"\ncase \"$MOCK_CODE\" in\n  0)\n    echo 'con-leche: accepted 42 declarations (--verified)'\n    exit 0\n    ;;\n  1)\n    echo 'con-leche: rejected: invalid declaration' >&2\n    exit 1\n    ;;\n  2)\n    echo 'con-leche: declined: unsupported feature' >&2\n    exit 2\n    ;;\n  3)\n    echo 'con-leche: usage/internal error' >&2\n    exit 3\n    ;;\n  134)\n    echo 'con-leche: panic abort' >&2\n    exit 134\n    ;;\n  sigabrt)\n    kill -ABRT $$\n    ;;\nesac\n",
            args_log.display(),
            args_log.display()
        ),
    );

    let search_paths = vec![sp_dir.clone()];
    let roots = vec!["DemoMod".to_string()];

    // Exit 0 -> Accepted, parses declaration count, passes --verified and never --trusted.
    std::env::set_var("MOCK_CODE", "0");
    let rep_ok = kernel::verify_olean_modules_with_con_leche(
        &mock_bin,
        &search_paths,
        &roots,
        &["DemoMod.thm".to_string()],
        Some(99),
        Some(&scratch_dir),
    )
    .unwrap();
    assert_eq!(rep_ok.verdict, kernel::ConLecheVerdict::Accepted);
    assert_eq!(rep_ok.exit_code, 0);
    assert_eq!(rep_ok.con_leche_rev, kernel::PINNED_CON_LECHE_REV);
    assert_eq!(rep_ok.jobs, kernel::DEFAULT_MAX_CON_LECHE_JOBS);
    assert_eq!(rep_ok.accepted_declarations, Some(42));
    let logged = fs::read_to_string(&args_log).unwrap();
    assert!(logged.lines().any(|l| l == "--verified"), "{logged}");
    assert!(!logged.contains("--trusted"), "{logged}");
    assert!(
        logged
            .lines()
            .any(|l| l == format!("--jobs={}", kernel::DEFAULT_MAX_CON_LECHE_JOBS)),
        "{logged}"
    );
    assert!(logged.lines().any(|l| l == "--olean"), "{logged}");
    assert!(
        logged.lines().any(|l| l == "--constant=DemoMod.thm"),
        "{logged}"
    );
    assert!(
        logged
            .lines()
            .any(|l| l == format!("TMPDIR={}", scratch_dir.display())),
        "{logged}"
    );

    // Exit 1 -> Rejected
    std::env::set_var("MOCK_CODE", "1");
    let rep_rej = kernel::verify_olean_modules_with_con_leche(
        &mock_bin,
        &search_paths,
        &roots,
        &[],
        Some(2),
        Some(&scratch_dir),
    )
    .unwrap();
    assert_eq!(rep_rej.verdict, kernel::ConLecheVerdict::Rejected);
    assert_eq!(rep_rej.exit_code, 1);
    assert_eq!(rep_rej.accepted_declarations, None);

    // Exit 2 -> Declined
    std::env::set_var("MOCK_CODE", "2");
    let rep_dec = kernel::verify_olean_modules_with_con_leche(
        &mock_bin,
        &search_paths,
        &roots,
        &[],
        Some(2),
        Some(&scratch_dir),
    )
    .unwrap();
    assert_eq!(rep_dec.verdict, kernel::ConLecheVerdict::Declined);
    assert_eq!(rep_dec.exit_code, 2);

    // Exit 3, 134, and SIGABRT -> fail-closed Err
    for fatal_mode in ["3", "134", "sigabrt"] {
        std::env::set_var("MOCK_CODE", fatal_mode);
        let err = kernel::verify_olean_modules_with_con_leche(
            &mock_bin,
            &search_paths,
            &roots,
            &[],
            Some(2),
            Some(&scratch_dir),
        )
        .unwrap_err();
        let msg = err.to_string();
        assert!(
            msg.contains("exit 3") || msg.contains("134") || msg.contains("signal"),
            "unexpected error for {fatal_mode}: {msg}"
        );
    }
    std::env::remove_var("MOCK_CODE");

    // NDJSON invocation also enforces --verified and fails closed on missing input.
    let ndjson_path = f.root.join("sample.ndjson");
    fs::write(&ndjson_path, "{}\n").unwrap();
    std::env::set_var("MOCK_CODE", "0");
    let nd_ok =
        kernel::verify_ndjson_with_con_leche(&mock_bin, &ndjson_path, Some(2), Some(&scratch_dir))
            .unwrap();
    assert_eq!(nd_ok.verdict, kernel::ConLecheVerdict::Accepted);
    std::env::remove_var("MOCK_CODE");
}

/// Unix only. The fixture directory must have no `.git` ancestor: the identity gate refuses a
/// provisioned binary under one, so the test skips when TMPDIR sits inside a git checkout.
#[cfg(unix)]
#[test]
fn ci_verify_executes_con_leche_on_olean_closure_and_rejects_checkout_binary() {
    let f = KernelTestFixture::new("ci_con_leche");
    // The mock binary below lives under `f.root`, and the identity gate refuses a provisioned
    // binary with a `.git` ancestor, so on a TMPDIR inside a git checkout each `con-leche` run
    // below fails closed. Skip there instead of failing on the host's TMPDIR. The check is the
    // gate's own: the canonical path, then any ancestor holding a `.git` entry.
    let git_ancestor = f
        .root
        .canonicalize()
        .unwrap_or_else(|_| f.root.clone())
        .ancestors()
        .find(|p| p.join(".git").exists())
        .map(Path::to_path_buf);
    if let Some(git_ancestor) = git_ancestor {
        eprintln!(
            "skipping ci_verify_executes_con_leche_on_olean_closure_and_rejects_checkout_binary: \
             the fixture directory {} has a `.git` ancestor at {} (TMPDIR is inside a git \
             checkout), and the identity gate refuses a provisioned `con-leche` binary under one",
            f.root.display(),
            git_ancestor.display()
        );
        return;
    }
    let repo = f.root.join("repo");
    fs::create_dir_all(&repo).unwrap();
    let toolchain = include_str!("../../../lean/lean-toolchain").trim();

    f.run_git(&repo, &["init", "-b", "main"]);
    fs::write(repo.join("lean-toolchain"), format!("{toolchain}\n")).unwrap();
    fs::write(
        repo.join("lakefile.toml"),
        "name = \"demo\"\ndefaultTargets = [\"Demo\"]\n[[lean_lib]]\nname = \"Demo\"\n",
    )
    .unwrap();
    fs::write(
        repo.join("Demo.lean"),
        "theorem sample : 1 + 1 = 2 := rfl\n",
    )
    .unwrap();
    f.run_git(&repo, &["add", "."]);
    f.run_git(&repo, &["commit", "-m", "initial"]);

    let args_log = f.root.join("ci-con-leche-args.log");
    let mock_bin = f.root.join("external-con-leche.sh");
    write_executable_script(
        &mock_bin,
        &format!(
            "#!/bin/sh\nif [ \"$1\" = \"--help\" ]; then\n  echo 'Usage: con-leche [--olean] [--search-path=DIRS] [--verified] [--jobs=N]'\n  exit 0\nfi\nprintf '%s\\n' \"$@\" > \"{}\"\ncase \"${{CI_CON_LECHE_CODE:-0}}\" in\n  0)\n    echo 'con-leche: accepted 7 declarations (--verified)'\n    exit 0\n    ;;\n  1)\n    echo 'con-leche: rejected: adversarial olean' >&2\n    exit 1\n    ;;\n  2)\n    echo 'con-leche: declined: unsupported feature' >&2\n    exit 2\n    ;;\nesac\n",
            args_log.display()
        ),
    );

    // 1. `ci-verify --kernel con-leche` and `--kernel both` execute `con-leche --verified --olean`
    //    on the built `.olean` closure and emit valid v2 receipts with `con_leche_rev`.
    for (tag, req_engine) in [("cl_only", "con-leche"), ("cl_both", "both")] {
        let receipt_path = f.root.join(format!("receipt-{tag}.json"));
        let out = f
            .cli(tag)
            .env(kernel::CON_LECHE_BIN_ENV, &mock_bin)
            .env("CI_CON_LECHE_CODE", "0")
            .args([
                "--json",
                "ci-verify",
                "--project-dir",
                repo.to_str().unwrap(),
                "--mode",
                "trusted",
                "--kernel",
                req_engine,
                "--receipt",
                receipt_path.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert_ok(&out, &format!("ci-verify --kernel {req_engine}"));
        let v: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(v["kernel_engine"], req_engine);
        assert_eq!(v["kernel_requested"], req_engine);
        assert_eq!(v["lean_toolchain"], toolchain);
        assert_eq!(v["con_leche_rev"], kernel::PINNED_CON_LECHE_REV);

        let logged = fs::read_to_string(&args_log).unwrap();
        assert!(logged.lines().any(|l| l == "--verified"), "{logged}");
        assert!(logged.lines().any(|l| l == "--olean"), "{logged}");
        assert!(logged.lines().any(|l| l == "Demo"), "{logged}");

        let vr = f
            .cli(tag)
            .args(["--json", "verify-receipt", receipt_path.to_str().unwrap()])
            .output()
            .unwrap();
        assert_ok(&vr, &format!("verify-receipt for {req_engine}"));
        let vr_json: Value = serde_json::from_slice(&vr.stdout).unwrap();
        assert_eq!(vr_json["kernel_engine"], req_engine);
        assert_eq!(vr_json["con_leche_rev"], kernel::PINNED_CON_LECHE_REV);
    }

    // 2. Exit 1 (Rejected) and Exit 2 (Declined) from explicit `con-leche` fail closed and do NOT emit receipts.
    for code in ["1", "2"] {
        let bad_receipt = f.root.join(format!("bad-receipt-{code}.json"));
        let bad_out = f
            .cli(&format!("cl_fail_{code}"))
            .env(kernel::CON_LECHE_BIN_ENV, &mock_bin)
            .env("CI_CON_LECHE_CODE", code)
            .args([
                "--json",
                "ci-verify",
                "--project-dir",
                repo.to_str().unwrap(),
                "--mode",
                "trusted",
                "--kernel",
                "con-leche",
                "--receipt",
                bad_receipt.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert_err(&bad_out, &format!("ci-verify con-leche exit {code}"));
        assert!(!bad_receipt.exists());
    }

    // 2b. Under `--kernel auto`: exit 1 (Rejected) still hard-fails (never fallback), while exit 2
    //     (Declined / Unsupported) downgrades cleanly to `standard` (emitting a valid `standard`
    //     receipt with `fallback_reason` set and never caching under a `con-leche` action key).
    let auto_reject_receipt = f.root.join("auto-reject-receipt.json");
    let auto_reject_out = f
        .cli("cl_auto_fail_1")
        .env(kernel::CON_LECHE_BIN_ENV, &mock_bin)
        .env("CI_CON_LECHE_CODE", "1")
        .args([
            "--json",
            "ci-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--mode",
            "trusted",
            "--kernel",
            "auto",
            "--receipt",
            auto_reject_receipt.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_err(&auto_reject_out, "ci-verify --kernel auto exit 1 must hard-fail");
    assert!(!auto_reject_receipt.exists());

    let auto_decline_receipt = f.root.join("auto-decline-receipt.json");
    let auto_decline_out = f
        .cli("cl_auto_decline_2")
        .env(kernel::CON_LECHE_BIN_ENV, &mock_bin)
        .env("CI_CON_LECHE_CODE", "2")
        .args([
            "--json",
            "ci-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--mode",
            "trusted",
            "--kernel",
            "auto",
            "--receipt",
            auto_decline_receipt.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_ok(&auto_decline_out, "ci-verify --kernel auto exit 2 falls back to standard");
    let auto_v: Value = serde_json::from_slice(&auto_decline_out.stdout).unwrap();
    assert_eq!(auto_v["kernel_engine"], "standard");
    assert_eq!(auto_v["kernel_requested"], "auto");
    assert!(auto_v["con_leche_rev"].is_null());
    assert!(auto_v.get("con_leche_bin_digest").is_none());
    assert!(auto_v["fallback_reason"].as_str().is_some());
    let vr_auto = f
        .cli("cl_auto_decline_2")
        .args(["--json", "verify-receipt", auto_decline_receipt.to_str().unwrap()])
        .output()
        .unwrap();
    assert_ok(&vr_auto, "verify-receipt for auto exit 2 fallback to standard");
    let vr_auto_json: Value = serde_json::from_slice(&vr_auto.stdout).unwrap();
    assert_eq!(vr_auto_json["kernel_engine"], "standard");
    assert!(vr_auto_json["con_leche_rev"].is_null());

    // 3. A `TURBO_CON_LECHE_BIN` placed inside the project/checkout (outside the pinned bridge path)
    //    is rejected fail-closed so an untrusted checkout cannot supply its own verifier binary.
    let in_repo_bin = repo.join("evil-con-leche.sh");
    write_executable_script(&in_repo_bin, "#!/usr/bin/env bash\nexit 0\n");
    let evil_out = f
        .cli("cl_evil")
        .env(kernel::CON_LECHE_BIN_ENV, &in_repo_bin)
        .args([
            "--json",
            "ci-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--mode",
            "trusted",
            "--kernel",
            "con-leche",
        ])
        .output()
        .unwrap();
    assert_err(
        &evil_out,
        "ci-verify rejects TURBO_CON_LECHE_BIN inside checkout",
    );

    // 4. `check --emit-olean --kernel con-leche` and `pr-verify --kernel con-leche`
    //    execute `con-leche --verified --olean` on the materialized `.olean` closure,
    //    fail closed on exit 1 / exit 2, and reject checkout-contained binaries.
    let emit_ok = f
        .cli("cl_emit_ok")
        .env(kernel::CON_LECHE_BIN_ENV, &mock_bin)
        .env("CI_CON_LECHE_CODE", "0")
        .args([
            "--json",
            "check",
            "--emit-olean",
            "--kernel",
            "con-leche",
            repo.join("Demo.lean").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_ok(&emit_ok, "check --emit-olean --kernel con-leche");
    let emit_json: Value = serde_json::from_slice(&emit_ok.stdout).unwrap();
    assert_eq!(emit_json["kernel_engine"], "con-leche");
    assert_eq!(emit_json["con_leche_rev"], kernel::PINNED_CON_LECHE_REV);
    let logged_emit = fs::read_to_string(&args_log).unwrap();
    assert!(
        logged_emit.lines().any(|l| l == "--verified"),
        "{logged_emit}"
    );
    assert!(logged_emit.lines().any(|l| l == "--olean"), "{logged_emit}");
    assert!(logged_emit.lines().any(|l| l == "Demo"), "{logged_emit}");

    let emit_fail = f
        .cli("cl_emit_fail")
        .env(kernel::CON_LECHE_BIN_ENV, &mock_bin)
        .env("CI_CON_LECHE_CODE", "1")
        .args([
            "--json",
            "check",
            "--emit-olean",
            "--kernel",
            "con-leche",
            repo.join("Demo.lean").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_err(&emit_fail, "check --emit-olean con-leche exit 1");

    // Non-`--emit-olean` `check` still fails closed because `con-leche` verifies `.olean` closures.
    let no_emit_fail = f
        .cli("cl_no_emit_fail")
        .env(kernel::CON_LECHE_BIN_ENV, &mock_bin)
        .env("CI_CON_LECHE_CODE", "0")
        .args([
            "--json",
            "check",
            "--kernel",
            "con-leche",
            repo.join("Demo.lean").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_err(
        &no_emit_fail,
        "check without --emit-olean rejects --kernel con-leche",
    );

    // `pr-verify` with `--kernel con-leche` and `--kernel both` verifies head statement `.olean` closure.
    fs::write(
        repo.join("Demo.lean"),
        "theorem sample : 1 + 1 = 2 := by exact rfl\n",
    )
    .unwrap();
    for (tag, req_engine) in [("pr_cl_only", "con-leche"), ("pr_cl_both", "both")] {
        let pr_receipt = f.root.join(format!("pr-receipt-{tag}.json"));
        let pr_ok = f
            .cli(tag)
            .env(kernel::CON_LECHE_BIN_ENV, &mock_bin)
            .env("CI_CON_LECHE_CODE", "0")
            .args([
                "--json",
                "pr-verify",
                "--project-dir",
                repo.to_str().unwrap(),
                "--base",
                "HEAD",
                "--mode",
                "trusted",
                "--kernel",
                req_engine,
                "--receipt",
                pr_receipt.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert_ok(&pr_ok, &format!("pr-verify --kernel {req_engine}"));
        let pr_v: Value = serde_json::from_slice(&pr_ok.stdout).unwrap();
        assert_eq!(pr_v["kernel_engine"], req_engine);
        assert_eq!(pr_v["con_leche_rev"], kernel::PINNED_CON_LECHE_REV);
        let pr_vr = f
            .cli(tag)
            .args(["--json", "verify-receipt", pr_receipt.to_str().unwrap()])
            .output()
            .unwrap();
        assert_ok(&pr_vr, &format!("verify-receipt pr-verify {req_engine}"));
    }

    let pr_bad_receipt = f.root.join("pr-bad-receipt.json");
    let pr_fail = f
        .cli("pr_cl_fail")
        .env(kernel::CON_LECHE_BIN_ENV, &mock_bin)
        .env("CI_CON_LECHE_CODE", "1")
        .args([
            "--json",
            "pr-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--base",
            "HEAD",
            "--mode",
            "trusted",
            "--kernel",
            "con-leche",
            "--receipt",
            pr_bad_receipt.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_err(&pr_fail, "pr-verify con-leche exit 1");
    assert!(!pr_bad_receipt.exists());

    let pr_evil = f
        .cli("pr_cl_evil")
        .env(kernel::CON_LECHE_BIN_ENV, &in_repo_bin)
        .args([
            "--json",
            "pr-verify",
            "--project-dir",
            repo.to_str().unwrap(),
            "--base",
            "HEAD",
            "--mode",
            "trusted",
            "--kernel",
            "con-leche",
        ])
        .output()
        .unwrap();
    assert_err(
        &pr_evil,
        "pr-verify rejects TURBO_CON_LECHE_BIN inside checkout",
    );
}

#[cfg(unix)]
#[test]
fn real_con_leche_binary_verifies_valid_and_rejects_adversarial_olean_if_built() {
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let Ok(con_leche_bin) = kernel::discover_con_leche_binary(Some(&repo_root)) else {
        return;
    };
    let f = KernelTestFixture::new("real_con_leche");
    let olean_dir = f.root.join("lib");
    let scratch_dir = f.root.join("tmp");
    fs::create_dir_all(&olean_dir).unwrap();
    fs::create_dir_all(&scratch_dir).unwrap();

    // Locate the v4.35.0 `lean` compiler cleanly even when no elan default toolchain is configured.
    fs::write(
        olean_dir.join("lean-toolchain"),
        format!("{}\n", kernel::PINNED_CON_LECHE_TOOLCHAIN),
    )
    .unwrap();
    let lean_bin = Command::new("elan")
        .current_dir(&olean_dir)
        .args(["which", "lean"])
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| PathBuf::from(String::from_utf8_lossy(&o.stdout).trim()))
        .unwrap_or_else(|| PathBuf::from("lean"));

    let valid_src = olean_dir.join("ValidPrelude.lean");
    fs::write(
        &valid_src,
        "module\nprelude\npublic section\ninductive Yes : Prop where\n  | intro\ntheorem yes : Yes := Yes.intro\nend\n",
    )
    .unwrap();
    let comp_valid = Command::new(&lean_bin)
        .current_dir(&olean_dir)
        .args([
            "-R",
            olean_dir.to_str().unwrap(),
            "-o",
            olean_dir.join("ValidPrelude.olean").to_str().unwrap(),
            valid_src.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_ok(&comp_valid, "compile ValidPrelude.lean");

    let rep_valid = kernel::verify_olean_modules_with_con_leche(
        &con_leche_bin,
        std::slice::from_ref(&olean_dir),
        &["ValidPrelude".to_string()],
        &[],
        Some(2),
        Some(&scratch_dir),
    )
    .unwrap();
    assert_eq!(rep_valid.verdict, kernel::ConLecheVerdict::Accepted);
    assert_eq!(rep_valid.exit_code, 0);
    assert!(rep_valid.accepted_declarations.unwrap_or(0) >= 1);

    // Adversarial Nat.div axiom spoofing: accepted by `lean` under `prelude`, rejected (exit 1) by `con-leche --verified`.
    let spoof_src = olean_dir.join("SpoofNatDiv.lean");
    fs::write(
        &spoof_src,
        "module\nprelude\npublic section\nset_option genCtorIdx false in\ninductive Nat where\n  | zero : Nat\n  | succ (n : Nat) : Nat\naxiom Nat.div : Nat -> Nat -> Nat\nend\n",
    )
    .unwrap();
    let comp_spoof = Command::new(&lean_bin)
        .current_dir(&olean_dir)
        .args([
            "-R",
            olean_dir.to_str().unwrap(),
            "-o",
            olean_dir.join("SpoofNatDiv.olean").to_str().unwrap(),
            spoof_src.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_ok(&comp_spoof, "compile SpoofNatDiv.lean");

    let rep_spoof = kernel::verify_olean_modules_with_con_leche(
        &con_leche_bin,
        std::slice::from_ref(&olean_dir),
        &["SpoofNatDiv".to_string()],
        &[],
        Some(2),
        Some(&scratch_dir),
    )
    .unwrap();
    assert_eq!(rep_spoof.verdict, kernel::ConLecheVerdict::Rejected);
    assert_eq!(rep_spoof.exit_code, 1);

    // Missing module on search path -> exit 3 -> fail-closed Err.
    let err_missing = kernel::verify_olean_modules_with_con_leche(
        &con_leche_bin,
        std::slice::from_ref(&olean_dir),
        &["NoSuchModuleAnywhere".to_string()],
        &[],
        Some(2),
        Some(&scratch_dir),
    )
    .unwrap_err();
    assert!(err_missing.to_string().contains("exit 3"));

    // Even when `TURBO_CON_LECHE_BIN` points at the real built binary, `turbo-lean check --kernel con-leche`
    // STILL fails closed until full project `.olean` closure replay is wired into `check`/`pr-verify`/`ci-verify`.
    let proj = f.root.join("cli_proj");
    fs::create_dir_all(&proj).unwrap();
    fs::write(
        proj.join("lean-toolchain"),
        format!("{}\n", kernel::PINNED_CON_LECHE_TOOLCHAIN),
    )
    .unwrap();
    fs::write(proj.join("Sample.lean"), "theorem t : 1 + 1 = 2 := rfl\n").unwrap();
    let cli_fail = f
        .cli("still_fail_closed")
        .env(kernel::CON_LECHE_BIN_ENV, &con_leche_bin)
        .args([
            "--json",
            "check",
            "--kernel",
            "con-leche",
            proj.join("Sample.lean").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_err(
        &cli_fail,
        "CLI --kernel con-leche remains fail-closed even when binary exists",
    );
}

/// Unix only, like `write_executable_script`. The fixture directory must have no `.git` ancestor:
/// the identity gate refuses a provisioned binary under one, so the test skips when TMPDIR sits
/// inside a git checkout.
#[cfg(unix)]
#[test]
fn auto_kernel_routes_to_con_leche_when_pinned_toolchain_binary_is_provisioned() {
    let f = KernelTestFixture::new("auto_kernel_g1c");
    // The fake binary below lives under `f.root`, and the identity gate refuses a provisioned
    // binary with a `.git` ancestor, so on a TMPDIR inside a git checkout the pinned-toolchain
    // case can only resolve to `standard`. Skip there instead of failing on the host's TMPDIR.
    // The check is the gate's own: the canonical path, then any ancestor holding a `.git` entry.
    let git_ancestor = f
        .root
        .canonicalize()
        .unwrap_or_else(|_| f.root.clone())
        .ancestors()
        .find(|p| p.join(".git").exists())
        .map(Path::to_path_buf);
    if let Some(git_ancestor) = git_ancestor {
        eprintln!(
            "skipping auto_kernel_routes_to_con_leche_when_pinned_toolchain_binary_is_provisioned: \
             the fixture directory {} has a `.git` ancestor at {} (TMPDIR is inside a git \
             checkout), and the identity gate refuses a provisioned `con-leche` binary under one",
            f.root.display(),
            git_ancestor.display()
        );
        return;
    }
    let proj = f.root.join("proj_v435");
    fs::create_dir_all(&proj).unwrap();
    let fake_bin = f.root.join("external-con-leche.sh");
    write_executable_script(
        &fake_bin,
        "#!/bin/sh\nif [ \"$1\" = \"--help\" ]; then echo 'Usage: con-leche [--olean] [--search-path=DIRS] [--verified] [--jobs=N]'; exit 0; fi\nif [ \"$1\" = \"--version\" ]; then echo 'con-leche 0.1.0'; exit 0; fi\nexit 0\n",
    );

    // Inject the `TURBO_CON_LECHE_BIN` value explicitly instead of mutating the process-wide
    // environment, which would race with other tests spawning commands in parallel.
    let bin_env = Some(fake_bin.as_os_str());
    let auto_v435 = kernel::resolve_kernel_engine_in_workspace_with_bin_env(
        kernel::KernelEngineSelection::Auto,
        kernel::PINNED_CON_LECHE_TOOLCHAIN,
        Some(&proj),
        bin_env,
    );
    let auto_other = kernel::resolve_kernel_engine_in_workspace_with_bin_env(
        kernel::KernelEngineSelection::Auto,
        "leanprover/lean4:v4.15.0",
        Some(&proj),
        bin_env,
    );
    let auto_no_ws = kernel::resolve_kernel_engine_in_workspace_with_bin_env(
        kernel::KernelEngineSelection::Auto,
        kernel::PINNED_CON_LECHE_TOOLCHAIN,
        None,
        bin_env,
    );
    let explicit_std = kernel::resolve_kernel_engine_in_workspace_with_bin_env(
        kernel::KernelEngineSelection::Standard,
        kernel::PINNED_CON_LECHE_TOOLCHAIN,
        Some(&proj),
        bin_env,
    );

    let auto_v435 = auto_v435.unwrap();
    assert_eq!(auto_v435.requested_engine, kernel::KernelEngineSelection::Auto);
    assert_eq!(
        auto_v435.kernel_engine,
        kernel::ResolvedKernelEngine::ConLeche
    );
    assert_eq!(
        auto_v435.con_leche_rev.as_deref(),
        Some(kernel::PINNED_CON_LECHE_REV)
    );
    assert_eq!(auto_v435.fallback_reason, None);

    let auto_other = auto_other.unwrap();
    assert_eq!(
        auto_other.kernel_engine,
        kernel::ResolvedKernelEngine::Standard
    );
    assert!(auto_other.fallback_reason.is_some());

    let auto_no_ws = auto_no_ws.unwrap();
    assert_eq!(
        auto_no_ws.kernel_engine,
        kernel::ResolvedKernelEngine::Standard
    );
    assert!(auto_no_ws.fallback_reason.is_some());

    let explicit_std = explicit_std.unwrap();
    assert_eq!(
        explicit_std.kernel_engine,
        kernel::ResolvedKernelEngine::Standard
    );
    assert_eq!(explicit_std.con_leche_rev, None);
}

#[cfg(unix)]
fn query_completed_theorem_shard_keys(cache_dir: &Path) -> Vec<String> {
    let db_path = cache_dir.join("state.db");
    if !db_path.is_file() {
        return Vec::new();
    }
    let conn = rusqlite::Connection::open(&db_path).unwrap();
    let mut stmt = conn
        .prepare("SELECT action_key FROM actions WHERE kind = 'theorem_shard' AND status = 'completed' ORDER BY action_key")
        .unwrap();
    let rows = stmt
        .query_map([], |row| row.get::<_, String>(0))
        .unwrap();
    rows.map(|r| r.unwrap()).collect()
}

#[cfg(unix)]
fn mock_con_leche_script(exit_code: i32) -> String {
    let msg = match exit_code {
        0 => "echo 'con-leche: accepted 1 declarations (--verified)'",
        1 => "echo 'con-leche: rejected: invalid declaration' >&2",
        2 => "echo 'con-leche: declined: unsupported feature' >&2",
        _ => "echo 'con-leche: internal error' >&2",
    };
    format!(
        "#!/bin/sh\nif [ \"$1\" = \"--help\" ]; then\n  echo 'Usage: con-leche [--olean] [--search-path=DIRS] [--verified] [--jobs=N]'\n  exit 0\nfi\n{msg}\nexit {exit_code}\n"
    )
}

#[cfg(unix)]
#[test]
fn b1_pr_verify_auto_exit2_publishes_standard_shards_and_receipt() {
    let f = KernelTestFixture::new("b1_pr_verify_exit2");
    let proj = f.root.join("repo");
    fs::create_dir_all(proj.join("B1Pkg")).unwrap();
    fs::write(
        proj.join("lean-toolchain"),
        format!("{}\n", kernel::PINNED_CON_LECHE_TOOLCHAIN),
    )
    .unwrap();
    fs::write(
        proj.join("lakefile.toml"),
        "name = \"B1Pkg\"\n\n[[lean_lib]]\nname = \"B1Pkg\"\n",
    )
    .unwrap();
    fs::write(
        proj.join("B1Pkg.lean"),
        "import B1Pkg.Basic\n",
    )
    .unwrap();
    fs::write(
        proj.join("B1Pkg/Basic.lean"),
        "theorem b1_thm : 1 + 1 = 2 := rfl\n",
    )
    .unwrap();

    f.run_git(&proj, &["init", "-b", "main"]);
    f.run_git(&proj, &["add", "."]);
    f.run_git(&proj, &["commit", "-m", "base"]);

    // Proof-only edit so `b1_thm` is an uncached theorem shard in `pr-verify`.
    fs::write(
        proj.join("B1Pkg/Basic.lean"),
        "theorem b1_thm : 1 + 1 = 2 := by decide\n",
    )
    .unwrap();

    // Place mock con-leche scripts OUTSIDE the git checkout so checkout-boundary check passes.
    let mock_exit2 = f.root.join("mock-con-leche-exit2.sh");
    write_executable_script(&mock_exit2, &mock_con_leche_script(2));

    let receipt_path = f.root.join("pr_exit2_receipt.json");
    let auto_out = f
        .cli("b1_auto_exit2")
        .current_dir(&proj)
        .env(kernel::CON_LECHE_BIN_ENV, &mock_exit2)
        .args([
            "--json",
            "pr-verify",
            "--base",
            "main",
            "--mode",
            "trusted",
            "--kernel",
            "auto",
            "--receipt",
            receipt_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_ok(&auto_out, "pr-verify --kernel auto on exit 2 fallback");

    let cli_json: Value =
        serde_json::from_slice(&auto_out.stdout).expect("pr-verify JSON stdout");
    assert_eq!(
        cli_json["kernel_engine"].as_str(),
        Some("standard"),
        "pr-verify JSON must downgrade kernel_engine to standard on exit 2: {cli_json}"
    );
    assert!(
        cli_json["con_leche_bin_digest"].is_null(),
        "pr-verify JSON must clear con_leche_bin_digest on exit 2: {cli_json}"
    );

    let receipt_json: Value =
        serde_json::from_str(&fs::read_to_string(&receipt_path).unwrap()).unwrap();
    assert_eq!(
        receipt_json["kernel_engine"].as_str(),
        Some("standard"),
        "pr-verify receipt must record kernel_engine=standard on exit 2: {receipt_json}"
    );
    assert!(
        receipt_json["con_leche_bin_digest"].is_null(),
        "pr-verify receipt must omit con_leche_bin_digest on exit 2: {receipt_json}"
    );
    assert!(
        receipt_json["con_leche_rev"].is_null(),
        "pr-verify receipt must omit con_leche_rev on exit 2: {receipt_json}"
    );

    // Compare CAS shard keys published by `--kernel auto` (exit 2) against a pure `--kernel standard` run:
    // they MUST be identical (zero `con-leche`-keyed shards published!).
    let auto_keys = query_completed_theorem_shard_keys(&f.root.join("cache-b1_auto_exit2"));
    assert!(
        !auto_keys.is_empty(),
        "expected Standard theorem shards to be published after exit-2 fallback"
    );

    let std_out = f
        .cli("b1_std_ref")
        .current_dir(&proj)
        .args([
            "--json",
            "pr-verify",
            "--base",
            "main",
            "--mode",
            "trusted",
            "--kernel",
            "standard",
        ])
        .output()
        .unwrap();
    assert_ok(&std_out, "reference pr-verify --kernel standard");
    let std_keys = query_completed_theorem_shard_keys(&f.root.join("cache-b1_std_ref"));
    assert_eq!(
        auto_keys, std_keys,
        "pr-verify --kernel auto exit-2 fallback must publish ONLY Standard shard keys (never con-leche keys)"
    );
}

#[cfg(unix)]
#[test]
fn b2_check_emit_olean_auto_exit2_and_exit1_no_poisoned_cas_shards() {
    let f = KernelTestFixture::new("b2_check_emit_olean");
    let proj = f.root.join("proj");
    fs::create_dir_all(&proj).unwrap();
    fs::write(
        proj.join("lean-toolchain"),
        format!("{}\n", kernel::PINNED_CON_LECHE_TOOLCHAIN),
    )
    .unwrap();
    fs::write(
        proj.join("lakefile.toml"),
        "name = \"B2Pkg\"\n\n[[lean_lib]]\nname = \"B2Pkg\"\n",
    )
    .unwrap();
    let lean_file = proj.join("B2Pkg.lean");
    fs::write(&lean_file, "theorem b2_thm : 2 + 2 = 4 := rfl\n").unwrap();

    let mock_exit2 = f.root.join("mock-con-leche-exit2.sh");
    write_executable_script(&mock_exit2, &mock_con_leche_script(2));
    let mock_exit1 = f.root.join("mock-con-leche-exit1.sh");
    write_executable_script(&mock_exit1, &mock_con_leche_script(1));

    // Reference `--kernel standard` keys on a clean CAS store.
    let std_out = f
        .cli("b2_std_ref")
        .current_dir(&proj)
        .args([
            "--json",
            "check",
            "--emit-olean",
            "--kernel",
            "standard",
            lean_file.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_ok(&std_out, "reference check --emit-olean --kernel standard");
    let std_keys = query_completed_theorem_shard_keys(&f.root.join("cache-b2_std_ref"));
    assert!(
        !std_keys.is_empty(),
        "expected Standard theorem shard keys in reference CAS"
    );

    // Subtest A: exit 2 under `--kernel auto` must downgrade to Standard and publish ONLY
    // Standard shard keys (ZERO con-leche-keyed shards in CAS!).
    let exit2_out = f
        .cli("b2_exit2")
        .current_dir(&proj)
        .env(kernel::CON_LECHE_BIN_ENV, &mock_exit2)
        .args([
            "--json",
            "check",
            "--emit-olean",
            "--kernel",
            "auto",
            lean_file.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_ok(&exit2_out, "check --emit-olean --kernel auto on exit 2");
    let exit2_json: Value =
        serde_json::from_slice(&exit2_out.stdout).expect("check --emit-olean JSON");
    assert_eq!(
        exit2_json["kernel_engine"].as_str(),
        Some("standard"),
        "check --emit-olean JSON must downgrade kernel_engine to standard on exit 2: {exit2_json}"
    );
    assert!(
        exit2_json["con_leche_bin_digest"].is_null(),
        "check --emit-olean JSON must clear con_leche_bin_digest on exit 2: {exit2_json}"
    );
    let exit2_keys = query_completed_theorem_shard_keys(&f.root.join("cache-b2_exit2"));
    assert_eq!(
        exit2_keys, std_keys,
        "check --emit-olean --kernel auto on exit 2 must leave ZERO con-leche-keyed shards in CAS"
    );

    // Subtest B: exit 1 under `--kernel auto` MUST fail closed and leave ZERO shards in CAS!
    let exit1_out = f
        .cli("b2_exit1")
        .current_dir(&proj)
        .env(kernel::CON_LECHE_BIN_ENV, &mock_exit1)
        .args([
            "--json",
            "check",
            "--emit-olean",
            "--kernel",
            "auto",
            lean_file.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_err(
        &exit1_out,
        "check --emit-olean --kernel auto on exit 1 must fail closed",
    );
    let exit1_keys = query_completed_theorem_shard_keys(&f.root.join("cache-b2_exit1"));
    assert!(
        exit1_keys.is_empty(),
        "check --emit-olean --kernel auto on exit 1 must leave ZERO shards in CAS, found: {exit1_keys:?}"
    );
}

#[cfg(unix)]
#[test]
fn alien_kernel_security_gates_exit_codes_and_lockstep_cli() {
    let f = KernelTestFixture::new("alien_cli");
    if f.root.canonicalize().unwrap_or_else(|_| f.root.clone()).ancestors().any(|p| p.join(".git").exists()) {
        return;
    }
    let repo = f.root.join("repo");
    fs::create_dir_all(&repo).unwrap();
    let toolchain = include_str!("../../../lean/lean-toolchain").trim();
    f.run_git(&repo, &["init", "-b", "main"]);
    fs::write(repo.join("lean-toolchain"), format!("{toolchain}\n")).unwrap();
    fs::write(repo.join("lakefile.toml"), "name = \"demo\"\ndefaultTargets = [\"Demo\"]\n[[lean_lib]]\nname = \"Demo\"\n").unwrap();
    fs::write(repo.join("Demo.lean"), "theorem sample : 1 + 1 = 2 := rfl\n").unwrap();
    f.run_git(&repo, &["add", "."]);
    f.run_git(&repo, &["commit", "-m", "init"]);

    let mock_alien = f.root.join("mock-alien.sh");
    write_executable_script(&mock_alien, "#!/bin/sh\ncase \"${MOCK_ALIEN_CODE:-0}\" in\n  0) echo 'alien: ok'; exit 0;;\n  1) echo 'alien: reject' >&2; exit 1;;\n  2) echo 'alien: decline' >&2; exit 2;;\n  *) echo 'alien: fatal' >&2; exit \"${MOCK_ALIEN_CODE}\";;\nesac\n");
    let alien_sha = kernel::compute_file_sha256_hex(&mock_alien).unwrap();
    let mock_export = f.root.join("mock-lean4export.sh");
    write_executable_script(&mock_export, "#!/bin/sh\necho '{\"meta\":{\"format\":{\"version\":\"3.0.0\"}}}'\n");

    // 1. Missing TURBO_ALIEN_BIN fails closed.
    let missing = f.cli("a1").env("PATH", "/nonexistent").args(["--json", "ci-verify", "--project-dir", repo.to_str().unwrap(), "--mode", "trusted", "--kernel", "both-alien"]).output().unwrap();
    assert_err(&missing, "missing TURBO_ALIEN_BIN must fail closed");

    // 2. SHA-256 digest mismatch fails closed.
    let bad_sha = f.cli("a2").env(kernel::ALIEN_BIN_ENV, &mock_alien).env(kernel::ALIEN_SHA256_ENV, "0".repeat(64)).args(["--json", "ci-verify", "--project-dir", repo.to_str().unwrap(), "--mode", "trusted", "--kernel", "both-alien"]).output().unwrap();
    assert_err(&bad_sha, "SHA-256 mismatch must fail closed");

    // 3. Workspace-local alien binary refused.
    let ws_alien = repo.join("alien-local.sh");
    write_executable_script(&ws_alien, "#!/bin/sh\nexit 0\n");
    let ws_refused = f.cli("a3").env(kernel::ALIEN_BIN_ENV, &ws_alien).args(["--json", "ci-verify", "--project-dir", repo.to_str().unwrap(), "--mode", "trusted", "--kernel", "both-alien"]).output().unwrap();
    assert_err(&ws_refused, "workspace-local alien binary must be refused");
    fs::remove_file(&ws_alien).unwrap();

    // 4. Exit code 2 (decline), 1 (reject), 3 (fatal), 64 (usage) fail closed.
    let ndjson = f.root.join("sample.ndjson");
    fs::write(&ndjson, "{}\n").unwrap();
    for code in ["1", "2", "3", "64"] {
        std::env::set_var("MOCK_ALIEN_CODE", code);
        assert!(kernel::verify_ndjson_with_alien(&mock_alien, &ndjson, None).is_err(), "alien exit {code} must fail closed");
    }
    std::env::remove_var("MOCK_ALIEN_CODE");

    // 5. `--kernel alien` rejected on trusted `ci-verify` and `pr-verify` paths.
    let ci_alien = f.cli("a5_ci").env(kernel::ALIEN_BIN_ENV, &mock_alien).env(kernel::ALIEN_SHA256_ENV, &alien_sha).args(["--json", "ci-verify", "--project-dir", repo.to_str().unwrap(), "--mode", "trusted", "--kernel", "alien"]).output().unwrap();
    assert_err(&ci_alien, "ci-verify --kernel alien must fail closed");
    let pr_alien = f.cli("a5_pr").env(kernel::ALIEN_BIN_ENV, &mock_alien).env(kernel::ALIEN_SHA256_ENV, &alien_sha).args(["--json", "pr-verify", "--project-dir", repo.to_str().unwrap(), "--base", "main", "--mode", "trusted", "--kernel", "alien"]).output().unwrap();
    assert_err(&pr_alien, "pr-verify --kernel alien must fail closed");

    // 6. Lockstep `both-alien` accepts on agreement (0 + official accept) and emits verifiable receipt,
    //    and fails closed on disagreement (1 vs official accept) without emitting a receipt.
    let ok_receipt = f.root.join("alien-ok-receipt.json");
    let lock_ok = f.cli("a6_ok").env(kernel::ALIEN_BIN_ENV, &mock_alien).env(kernel::ALIEN_SHA256_ENV, &alien_sha).env(kernel::LEAN_EXPORT_BIN_ENV, &mock_export).env("MOCK_ALIEN_CODE", "0").args(["--json", "ci-verify", "--project-dir", repo.to_str().unwrap(), "--mode", "trusted", "--kernel", "both-alien", "--receipt", ok_receipt.to_str().unwrap()]).output().unwrap();
    assert_ok(&lock_ok, "ci-verify --kernel both-alien agreement");
    let rec_val: Value = serde_json::from_slice(&fs::read(&ok_receipt).unwrap()).unwrap();
    assert_eq!(rec_val["kernel_engine"], "both-alien");
    assert_eq!(rec_val["alien_rev"], kernel::PINNED_ALIEN_REV);
    assert_eq!(rec_val["alien_bin_digest"], alien_sha);
    assert_eq!(rec_val["export_format"], kernel::ALIEN_EXPORT_FORMAT);
    assert_eq!(rec_val["partition_count"], 1);
    let vr = f.cli("a6_vr").args(["--json", "verify-receipt", ok_receipt.to_str().unwrap()]).output().unwrap();
    assert_ok(&vr, "verify-receipt accepts both-alien receipt");

    let bad_receipt = f.root.join("alien-bad-receipt.json");
    let lock_bad = f.cli("a6_bad").env(kernel::ALIEN_BIN_ENV, &mock_alien).env(kernel::ALIEN_SHA256_ENV, &alien_sha).env(kernel::LEAN_EXPORT_BIN_ENV, &mock_export).env("MOCK_ALIEN_CODE", "1").args(["--json", "ci-verify", "--project-dir", repo.to_str().unwrap(), "--mode", "trusted", "--kernel", "both-alien", "--receipt", bad_receipt.to_str().unwrap()]).output().unwrap();
    assert_err(&lock_bad, "ci-verify --kernel both-alien disagreement must fail closed");
    assert!(!bad_receipt.exists());
}

#[cfg(unix)]
#[test]
fn kernel_alien_cached_streaming_leanexport_invalidation_tamper_and_multi_root() {
    let f = KernelTestFixture::new("alien_cache_p1");
    if f.root.canonicalize().unwrap_or_else(|_| f.root.clone()).ancestors().any(|p| p.join(".git").exists()) {
        return;
    }
    let sp_dir = f.root.join("oleans");
    let cache_root = f.root.join("scratch-cache");
    fs::create_dir_all(&sp_dir).unwrap();
    fs::create_dir_all(&cache_root).unwrap();
    fs::write(sp_dir.join("ModA.olean"), b"olean-v1").unwrap();
    fs::write(sp_dir.join("ModB.olean"), b"olean-b-v1").unwrap();
    fs::write(sp_dir.join("ModC.olean"), b"olean-c-v1").unwrap();

    let exp_log = f.root.join("export.log");
    let alien_log = f.root.join("alien.log");
    let mock_export = f.root.join("mock-counting-export.sh");
    write_executable_script(&mock_export, &format!(
        "#!/bin/sh\necho \"$*\" >> \"{}\"\ncase \" $* \" in *\" ModA \"*) case \" $* \" in *\" ModB \"*)\n  echo \"uncaught exception: import ModB failed, environment already contains 'main' from ModA\" >&2\n  exit 1;; esac;; esac\necho '{{\"meta\":{{\"valid\":true}},\"roots\":\"'$*'\"}}'\n",
        exp_log.display()
    ));
    let mock_alien = f.root.join("mock-validating-alien.sh");
    write_executable_script(&mock_alien, &format!(
        "#!/bin/sh\necho \"$1\" >> \"{}\"\ngrep -q '\"valid\":true' \"$1\" || {{ echo 'alien: corrupted NDJSON' >&2; exit 1; }}\necho \"alien: ok $(cat \"$1\")\"\n",
        alien_log.display()
    ));
    let alien_sha = kernel::compute_file_sha256_hex(&mock_alien).unwrap();
    let mut prov = kernel::KernelProvenance {
        requested_engine: kernel::KernelEngineSelection::Alien,
        kernel_engine: kernel::ResolvedKernelEngine::Alien,
        lean_toolchain: "leanprover/lean4:v4.36.0".to_string(),
        con_leche_rev: None, con_leche_bin_digest: None,
        alien_rev: Some(kernel::PINNED_ALIEN_REV.to_string()),
        alien_bin_digest: Some(alien_sha),
        fallback_reason: None, con_leche_bin_path: None,
        alien_bin_path: Some(mock_alien.clone()), export: None,
    };
    let count_lines = |p: &Path| fs::read_to_string(p).map(|s| s.lines().count()).unwrap_or(0);
    std::env::set_var(kernel::LEAN_EXPORT_BIN_ENV, &mock_export);
    let sp = vec![sp_dir.clone()];

    // 1. Cold run invokes exporter once + alien once; warm run skips exporter, STILL invokes alien.
    kernel::verify_and_run_alien_olean(&mut prov, None, &sp, &["ModA".into()], Some(&cache_root), "cold").unwrap();
    let cold = prov.export.clone().unwrap();
    assert_eq!(cold.partition_count, 1);
    assert_eq!(count_lines(&exp_log), 1);
    assert_eq!(count_lines(&alien_log), 1);
    kernel::verify_and_run_alien_olean(&mut prov, None, &sp, &["ModA".into()], Some(&cache_root), "warm").unwrap();
    assert_eq!(prov.export.as_ref(), Some(&cold));
    assert_eq!(count_lines(&exp_log), 1, "warm NDJSON cache hit must skip leanexport");
    assert_eq!(count_lines(&alien_log), 2, "alien kernel must still verify cached NDJSON");

    // 2. Modifying an .olean invalidates cached NDJSON and re-runs leanexport.
    fs::write(sp_dir.join("ModA.olean"), b"olean-v2-modified").unwrap();
    kernel::verify_and_run_alien_olean(&mut prov, None, &sp, &["ModA".into()], Some(&cache_root), "inv").unwrap();
    assert_eq!(count_lines(&exp_log), 2, ".olean change must invalidate NDJSON cache");
    assert_eq!(count_lines(&alien_log), 3);

    let cache_dir = cache_root.join("leanexport-ndjson-cache-v1");
    let ndjson_files: Vec<PathBuf> = fs::read_dir(&cache_dir).unwrap().flatten().map(|e| e.path())
        .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("ndjson")).collect();
    assert!(!ndjson_files.is_empty());
    for payload in ["{\"meta\":{\"valid\":true},\"roots\":\"ModB\"}\n", "corrupt"] {
        for path in &ndjson_files { fs::write(path, payload).unwrap(); }
        let err = kernel::verify_and_run_alien_olean(&mut prov, None, &sp, &["ModA".into()], Some(&cache_root), "tamper").unwrap_err();
        assert!(format!("{err:#}").contains("digest mismatch"));
    }
    for path in &ndjson_files {
        let sidecar = path.with_extension("manifest");
        let mut manifest: Value = serde_json::from_slice(&fs::read(&sidecar).unwrap()).unwrap();
        manifest[1] = serde_json::json!(blake3::hash(b"corrupt").to_hex().to_string());
        fs::write(sidecar, manifest.to_string()).unwrap();
    }
    let err = kernel::verify_and_run_alien_olean(&mut prov, None, &sp, &["ModA".into()], Some(&cache_root), "forged").unwrap_err();
    assert!(format!("{err:#}").contains("bad export MAC"));
    for path in &ndjson_files { fs::remove_file(path.with_extension("manifest")).unwrap(); }
    let err = kernel::verify_and_run_alien_olean(&mut prov, None, &sp, &["ModA".into()], Some(&cache_root), "missing").unwrap_err();
    assert!(format!("{err:#}").contains("missing manifest"));
    assert_eq!(count_lines(&alien_log), 3);
    assert_eq!(count_lines(&exp_log), 2, "tamper must fail closed without silently re-exporting");
    for p in &ndjson_files { let _ = fs::remove_file(p); }

    // 4. Multi-root `main`-collision partitioning succeeds cleanly; warm repeat skips leanexport.
    let multi = vec!["ModA".into(), "ModB".into(), "ModC".into()];
    let out = kernel::verify_and_run_alien_olean(&mut prov, None, &sp, &multi, Some(&cache_root), "multi").unwrap();
    assert!(out.contains("ModA") && out.contains("ModB") && out.contains("ModC"), "all roots verified: {out}");
    let exp_after_cold_multi = count_lines(&exp_log);
    let alien_after_cold_multi = count_lines(&alien_log);
    let multi_info = prov.export.clone().unwrap();
    assert_eq!(multi_info.partition_count, 2);
    kernel::verify_and_run_alien_olean(&mut prov, None, &sp, &multi, Some(&cache_root), "multi-warm").unwrap();
    assert_eq!(prov.export, Some(multi_info));
    assert_eq!(count_lines(&exp_log), exp_after_cold_multi, "warm multi-root hit must skip leanexport");
    assert_eq!(count_lines(&alien_log), alien_after_cold_multi + 2, "alien must re-verify each partition");
    std::env::remove_var(kernel::LEAN_EXPORT_BIN_ENV);
}
