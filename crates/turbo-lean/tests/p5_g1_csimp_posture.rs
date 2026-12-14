//! Phase 5 Lane 1 — `G1` Transitive Compiled `@[csimp]` Posture & Fail-Closed CAS/Receipt Gate.
//!
//! Verifies end-to-end against real `lean` + `lake` + `turbo-zygote` + `TurboStore`:
//! 1. Adding `@[csimp]` to dependency `DepA` while importer `UserB.lean` stays byte-identical
//!    automatically (with ZERO `TURBO_LEAN_TRANSITIVE_CSIMP_POSTURE_DIGEST` env var!) moves:
//!    - `UserB`'s module CAS action key,
//!    - `build --json` `transitive_csimp_posture_digest`,
//!    - `ci-verify --receipt` AND `pr-verify --receipt` `transitive_csimp_posture_digest`,
//!      `receipt_blake3`, and `kernel_policy_digest`.
//! 2. Portable `.tlpack` export (both full and `--cone UserB`) exports `module_unit` actions with
//!    `thm:csimp_posture` (`exported_actions > 0`), and clean-store import hits CAS cleanly.
//! 3. Tampering a cached `thm:csimp_posture` metadata blob in CAS fails closed (forces recompile).
//! 4. Mutating an external `.lake/packages/depext` `.olean` to add `@[csimp]` while `AppMain.lean`
//!    stays byte-identical automatically moves `AppMain`'s CAS key, `transitive_csimp_posture_digest`,
//!    `ci-verify` / `pr-verify` receipts, and `kernel_policy_digest` (zero env vars!).
//! 5. Sibling retroactive `attribute [csimp]` (`BranchA` + `BranchB` + `ConsumerB`) records exact
//!    per-module entries without set-subtraction masking, distinguishes `@[scoped csimp]` from
//!    global `@[csimp]`, and gracefully falls back when legacy CAS entries lack `thm:csimp_posture`.

use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

struct TempDir(PathBuf);

impl TempDir {
    fn new(prefix: &str) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "turbo_p5_g1_{}_{}_{}",
            prefix,
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn turbo_bin() -> &'static str {
    env!("CARGO_BIN_EXE_turbo-lean")
}

fn repo_toolchain() -> String {
    let repo_tc = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("lean/lean-toolchain");
    fs::read_to_string(&repo_tc)
        .unwrap_or_else(|_| "leanprover/lean4:v4.35.0\n".to_string())
        .trim()
        .to_string()
}

fn git_bin() -> String {
    if let Ok(v) = std::env::var("TURBO_LEAN_GIT") {
        let trimmed = v.trim();
        if !trimmed.is_empty() {
            return trimmed.to_string();
        }
    }
    if let Ok(out) = Command::new("which").arg("git").output() {
        if out.status.success() {
            let p = String::from_utf8_lossy(&out.stdout).trim().to_string();
            if !p.is_empty() && Path::new(&p).is_absolute() {
                return p;
            }
        }
    }
    "/usr/bin/git".to_string()
}

fn git_run(dir: &Path, args: &[&str]) {
    let st = Command::new(git_bin())
        .current_dir(dir)
        .args(args)
        .status()
        .expect("spawn git");
    assert!(st.success(), "git {args:?} failed in {}", dir.display());
}

fn run_turbo(cache_dir: &Path, args: &[&str], extra_env: &[(&str, &str)]) -> Output {
    let mut cmd = Command::new(turbo_bin());
    cmd.arg("--cache-dir")
        .arg(cache_dir)
        .args(args)
        .env_remove("TURBO_LEAN_TRANSITIVE_CSIMP_POSTURE_DIGEST")
        .env("TURBO_LEAN_NO_DAEMON", "1")
        .env("TURBO_LEAN_NO_TELEMETRY", "1")
        .env("TURBO_LEAN_JOBS", "2")
        .env("LEAN_NUM_THREADS", "2");
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    cmd.output().expect("spawn turbo-lean")
}

fn parse_last_json(out: &Output, label: &str) -> Value {
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "{label} failed (status={}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
        out.status
    );
    let trimmed = stdout.trim();
    if let Ok(v) = serde_json::from_str::<Value>(trimmed) {
        return v;
    }
    let line = stdout
        .lines()
        .rev()
        .map(str::trim)
        .find(|l| l.starts_with('{') && l.ends_with('}'))
        .unwrap_or_else(|| panic!("{label}: no JSON in stdout:\n{stdout}\nstderr:\n{stderr}"));
    serde_json::from_str(line)
        .unwrap_or_else(|e| panic!("{label}: invalid JSON ({e}):\n{line}"))
}

fn read_csimp_posture_blob_json(cache_dir: &Path, blob_hash: &str) -> Value {
    let p = find_blob_file(cache_dir, blob_hash)
        .unwrap_or_else(|| panic!("missing csimp posture blob {blob_hash}"));
    let bytes = fs::read(&p).expect("read csimp posture blob");
    serde_json::from_slice(&bytes).expect("parse csimp posture blob JSON")
}

fn is_hex64(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn query_module_action_keys_and_csimp_blobs(
    cache_dir: &Path,
    module_olean_suffix: &str,
) -> Vec<(String, Option<String>)> {
    let conn = rusqlite::Connection::open(cache_dir.join("state.db")).expect("open state.db");
    let mut stmt = conn
        .prepare(
            "SELECT a.action_key, \
                    (SELECT ao2.blob_hash FROM action_outputs ao2 \
                     WHERE ao2.action_key = a.action_key AND ao2.rel_path = 'thm:csimp_posture') \
             FROM actions a \
             JOIN action_outputs ao ON ao.action_key = a.action_key \
             WHERE a.kind = 'module_unit' AND ao.rel_path LIKE ?1 \
             ORDER BY a.updated_at ASC",
        )
        .expect("prepare actions query");
    let pattern = format!("%{module_olean_suffix}");
    let rows = stmt
        .query_map([pattern], |row| {
            Ok((row.get::<_, String>(0)?, row.get::<_, Option<String>>(1)?))
        })
        .expect("query actions");
    rows.map(|r| r.expect("row")).collect()
}

fn find_blob_file(cache_dir: &Path, blob_hash: &str) -> Option<PathBuf> {
    let candidates = [
        cache_dir.join("blobs").join(&blob_hash[..2]).join(blob_hash),
        cache_dir.join("blobs").join(blob_hash),
    ];
    candidates.into_iter().find(|p| p.is_file())
}

#[test]
fn g1_transitive_csimp_posture_zero_env_pack_roundtrip_and_tamper_fails_closed() {
    let tmp = TempDir::new("e2e");
    let proj = tmp.0.join("proj");
    let cache = tmp.0.join("cache");
    let cache_imported = tmp.0.join("cache_imported");
    fs::create_dir_all(&proj).unwrap();
    fs::create_dir_all(&cache).unwrap();
    fs::create_dir_all(&cache_imported).unwrap();

    let toolchain = repo_toolchain();
    let git = git_bin();

    fs::write(proj.join("lean-toolchain"), format!("{toolchain}\n")).unwrap();
    fs::write(
        proj.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\n\npackage g1proj\n\nlean_lib DepA\nlean_lib UserB\n",
    )
    .unwrap();
    // Allow `@[csimp]` under policy so `KernelGate` audits and records it rather than rejecting.
    fs::write(proj.join("turbo-lean.toml"), "[csimp]\nallow = [\"*\"]\n").unwrap();
    fs::write(proj.join(".gitignore"), ".lake/\n").unwrap();

    let dep_a_clean = "\
def slowId (n : Nat) : Nat := n
def fastId (n : Nat) : Nat := n
";
    let user_b_src = "\
import DepA

theorem user_b_holds : slowId 1 = 1 := rfl
";
    fs::write(proj.join("DepA.lean"), dep_a_clean).unwrap();
    fs::write(proj.join("UserB.lean"), user_b_src).unwrap();

    for args in [
        &["init", "-q"][..],
        &["config", "user.email", "g1-test@example.com"],
        &["config", "user.name", "G1 Test"],
        &["add", "."],
        &["commit", "-q", "--no-gpg-sign", "-m", "initial clean"],
    ] {
        git_run(&proj, args);
    }

    // -------------------------------------------------------------------------
    // 1. Clean build + ZERO-ENV `ci-verify` / `pr-verify`
    // -------------------------------------------------------------------------
    let build_clean_out = run_turbo(
        &cache,
        &[
            "build",
            "--audit",
            "--no-daemon",
            "--no-telemetry",
            "--json",
            "--project-dir",
            proj.to_str().unwrap(),
            "UserB",
        ],
        &[],
    );
    let build_clean = parse_last_json(&build_clean_out, "clean build");
    assert_eq!(build_clean["modules_compiled"].as_u64(), Some(2), "{build_clean}");
    let posture_clean = build_clean["transitive_csimp_posture_digest"]
        .as_str()
        .expect("build --json must emit transitive_csimp_posture_digest")
        .to_string();
    assert!(
        is_hex64(&posture_clean),
        "clean posture digest must be 64-hex, got: {posture_clean}"
    );

    let a_keys_clean = query_module_action_keys_and_csimp_blobs(&cache, "DepA.olean");
    assert_eq!(a_keys_clean.len(), 1, "expected 1 CAS entry for DepA: {a_keys_clean:?}");
    let dep_a_csimp_blob_clean = a_keys_clean[0]
        .1
        .clone()
        .expect("DepA CAS entry must store `thm:csimp_posture` metadata blob");
    let dep_a_posture_clean_json = read_csimp_posture_blob_json(&cache, &dep_a_csimp_blob_clean);
    assert_eq!(
        dep_a_posture_clean_json["csimp_entries"].as_array().map(Vec::len),
        Some(0),
        "clean DepA must have empty csimp_entries: {dep_a_posture_clean_json}"
    );

    let b_keys_clean = query_module_action_keys_and_csimp_blobs(&cache, "UserB.olean");
    assert_eq!(b_keys_clean.len(), 1, "expected 1 CAS entry for UserB: {b_keys_clean:?}");
    let (user_b_key_clean, user_b_csimp_blob_clean) = b_keys_clean[0].clone();
    assert!(user_b_csimp_blob_clean.is_some());

    // ZERO `TURBO_LEAN_TRANSITIVE_CSIMP_POSTURE_DIGEST` env var!
    let receipt_clean_path = tmp.0.join("receipt_clean.json");
    let ci_clean_out = run_turbo(
        &cache,
        &[
            "--json",
            "ci-verify",
            "--project-dir",
            proj.to_str().unwrap(),
            "--base",
            "HEAD",
            "--mode",
            "trusted",
            "--receipt",
            receipt_clean_path.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_GIT", &git)],
    );
    let ci_clean_json = parse_last_json(&ci_clean_out, "ci-verify clean");
    assert_eq!(
        ci_clean_json["transitive_csimp_posture_digest"].as_str(),
        Some(posture_clean.as_str()),
        "ci-verify must automatically emit build's transitive_csimp_posture_digest: {ci_clean_json}"
    );
    let ci_policy_clean = ci_clean_json["kernel_policy_digest"]
        .as_str()
        .expect("ci-verify clean kernel_policy_digest")
        .to_string();
    assert!(
        !ci_policy_clean.is_empty(),
        "ci-verify kernel_policy_digest must bind transitive_csimp_posture_digest automatically"
    );

    let vr_clean = run_turbo(
        &cache,
        &["--json", "verify-receipt", receipt_clean_path.to_str().unwrap()],
        &[],
    );
    let _ = parse_last_json(&vr_clean, "verify-receipt clean");
    let receipt_clean: Value =
        serde_json::from_str(&fs::read_to_string(&receipt_clean_path).unwrap()).unwrap();
    assert_eq!(
        receipt_clean["transitive_csimp_posture_digest"].as_str(),
        Some(posture_clean.as_str()),
        "clean receipt must automatically bind transitive_csimp_posture_digest without env var"
    );
    let receipt_hash_clean = receipt_clean["receipt_blake3"]
        .as_str()
        .expect("clean receipt_blake3")
        .to_string();

    // `pr-verify` MUST also automatically bind `transitive_csimp_posture_digest` with zero env vars!
    let pr_receipt_clean_path = tmp.0.join("pr_receipt_clean.json");
    let pr_clean_out = run_turbo(
        &cache,
        &[
            "--json",
            "pr-verify",
            "--project-dir",
            proj.to_str().unwrap(),
            "--base",
            "HEAD",
            "--mode",
            "trusted",
            "--receipt",
            pr_receipt_clean_path.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_GIT", &git)],
    );
    let pr_clean_json = parse_last_json(&pr_clean_out, "pr-verify clean");
    assert_eq!(
        pr_clean_json["transitive_csimp_posture_digest"].as_str(),
        Some(posture_clean.as_str()),
        "pr-verify must automatically emit transitive_csimp_posture_digest: {pr_clean_json}"
    );
    let pr_receipt_clean: Value =
        serde_json::from_str(&fs::read_to_string(&pr_receipt_clean_path).unwrap()).unwrap();
    assert_eq!(
        pr_receipt_clean["transitive_csimp_posture_digest"].as_str(),
        Some(posture_clean.as_str())
    );
    let pr_receipt_hash_clean = pr_receipt_clean["receipt_blake3"]
        .as_str()
        .expect("clean pr receipt_blake3")
        .to_string();
    let vr_pr_clean = run_turbo(
        &cache,
        &["--json", "verify-receipt", pr_receipt_clean_path.to_str().unwrap()],
        &[],
    );
    let _ = parse_last_json(&vr_pr_clean, "verify-receipt pr clean");

    // -------------------------------------------------------------------------
    // 2. `DepA` gains `@[csimp]`, while `UserB.lean` stays BYTE-IDENTICAL!
    // -------------------------------------------------------------------------
    let dep_a_csimp = format!(
        "{dep_a_clean}\n@[csimp] theorem slowId_eq_fastId : @slowId = @fastId := rfl\n"
    );
    fs::write(proj.join("DepA.lean"), &dep_a_csimp).unwrap();
    assert_eq!(
        fs::read_to_string(proj.join("UserB.lean")).unwrap(),
        user_b_src,
        "UserB.lean must remain byte-identical"
    );
    git_run(&proj, &["add", "DepA.lean"]);
    git_run(&proj, &["commit", "-q", "--no-gpg-sign", "-m", "add csimp to DepA"]);

    let build_csimp_out = run_turbo(
        &cache,
        &[
            "build",
            "--audit",
            "--no-daemon",
            "--no-telemetry",
            "--json",
            "--project-dir",
            proj.to_str().unwrap(),
            "UserB",
        ],
        &[],
    );
    let build_csimp = parse_last_json(&build_csimp_out, "csimp build");
    assert_eq!(
        build_csimp["modules_compiled"].as_u64(),
        Some(2),
        "both DepA and UserB must rebuild when DepA gains @[csimp]: {build_csimp}"
    );
    let posture_csimp = build_csimp["transitive_csimp_posture_digest"]
        .as_str()
        .expect("csimp build must emit transitive_csimp_posture_digest")
        .to_string();
    assert!(is_hex64(&posture_csimp));
    assert_ne!(
        posture_csimp, posture_clean,
        "build transitive_csimp_posture_digest MUST change when DepA gains @[csimp]"
    );

    let a_keys_csimp = query_module_action_keys_and_csimp_blobs(&cache, "DepA.olean");
    let dep_a_csimp_blob_new = a_keys_csimp
        .iter()
        .find_map(|(_, b)| b.as_ref().filter(|h| *h != &dep_a_csimp_blob_clean).cloned())
        .expect("DepA must emit a new `thm:csimp_posture` blob when gaining @[csimp]");
    let dep_a_posture_csimp_json = read_csimp_posture_blob_json(&cache, &dep_a_csimp_blob_new);
    let dep_a_entries = dep_a_posture_csimp_json["csimp_entries"]
        .as_array()
        .expect("csimp_entries array");
    assert!(
        dep_a_entries
            .iter()
            .any(|v| v.as_str() == Some("global:slowId->fastId:slowId_eq_fastId")),
        "DepA `thm:csimp_posture` blob must record exact global scoped triple `global:slowId->fastId:slowId_eq_fastId`: {dep_a_posture_csimp_json}"
    );

    let b_keys_csimp = query_module_action_keys_and_csimp_blobs(&cache, "UserB.olean");
    assert_eq!(
        b_keys_csimp.len(),
        2,
        "UserB MUST receive a new CAS action key when DepA gains @[csimp] (got {b_keys_csimp:?})"
    );
    let (user_b_key_csimp, user_b_csimp_blob_hash) = b_keys_csimp
        .iter()
        .find(|(k, _)| k != &user_b_key_clean)
        .expect("new distinct CAS key for UserB")
        .clone();
    assert_ne!(user_b_key_csimp, user_b_key_clean);
    let user_b_csimp_blob_hash = user_b_csimp_blob_hash.expect("UserB csimp blob hash");

    // ZERO-ENV `ci-verify` and `pr-verify` MUST automatically move `receipt_blake3` and `kernel_policy_digest`!
    let receipt_csimp_path = tmp.0.join("receipt_csimp.json");
    let ci_csimp_out = run_turbo(
        &cache,
        &[
            "--json",
            "ci-verify",
            "--project-dir",
            proj.to_str().unwrap(),
            "--base",
            "HEAD",
            "--mode",
            "trusted",
            "--receipt",
            receipt_csimp_path.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_GIT", &git)],
    );
    let ci_csimp_json = parse_last_json(&ci_csimp_out, "ci-verify csimp");
    assert_eq!(
        ci_csimp_json["transitive_csimp_posture_digest"].as_str(),
        Some(posture_csimp.as_str())
    );
    let ci_policy_csimp = ci_csimp_json["kernel_policy_digest"]
        .as_str()
        .expect("ci-verify csimp kernel_policy_digest")
        .to_string();
    assert_ne!(
        ci_policy_csimp, ci_policy_clean,
        "ci-verify kernel_policy_digest MUST move automatically when DepA gains @[csimp]"
    );

    let vr_csimp = run_turbo(
        &cache,
        &["--json", "verify-receipt", receipt_csimp_path.to_str().unwrap()],
        &[],
    );
    let _ = parse_last_json(&vr_csimp, "verify-receipt csimp");
    let receipt_csimp: Value =
        serde_json::from_str(&fs::read_to_string(&receipt_csimp_path).unwrap()).unwrap();
    assert_eq!(
        receipt_csimp["transitive_csimp_posture_digest"].as_str(),
        Some(posture_csimp.as_str())
    );
    let receipt_hash_csimp = receipt_csimp["receipt_blake3"]
        .as_str()
        .expect("csimp receipt_blake3")
        .to_string();
    assert_ne!(
        receipt_hash_csimp, receipt_hash_clean,
        "receipt_blake3 MUST change when transitive @[csimp] posture changes"
    );

    let pr_receipt_csimp_path = tmp.0.join("pr_receipt_csimp.json");
    let pr_csimp_out = run_turbo(
        &cache,
        &[
            "--json",
            "pr-verify",
            "--project-dir",
            proj.to_str().unwrap(),
            "--base",
            "HEAD",
            "--mode",
            "trusted",
            "--receipt",
            pr_receipt_csimp_path.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_GIT", &git)],
    );
    let pr_csimp_json = parse_last_json(&pr_csimp_out, "pr-verify csimp");
    assert_eq!(
        pr_csimp_json["transitive_csimp_posture_digest"].as_str(),
        Some(posture_csimp.as_str())
    );
    let pr_receipt_csimp: Value =
        serde_json::from_str(&fs::read_to_string(&pr_receipt_csimp_path).unwrap()).unwrap();
    assert_eq!(
        pr_receipt_csimp["transitive_csimp_posture_digest"].as_str(),
        Some(posture_csimp.as_str())
    );
    let pr_receipt_hash_csimp = pr_receipt_csimp["receipt_blake3"]
        .as_str()
        .expect("csimp pr receipt_blake3")
        .to_string();
    assert_ne!(
        pr_receipt_hash_csimp, pr_receipt_hash_clean,
        "pr-verify receipt_blake3 MUST change when transitive @[csimp] posture changes"
    );
    let vr_pr_csimp = run_turbo(
        &cache,
        &["--json", "verify-receipt", pr_receipt_csimp_path.to_str().unwrap()],
        &[],
    );
    let _ = parse_last_json(&vr_pr_csimp, "verify-receipt pr csimp");

    // Tampered `transitive_csimp_posture_digest` in receipt MUST fail closed!
    let mut tampered_receipt = receipt_csimp.clone();
    tampered_receipt["transitive_csimp_posture_digest"] = Value::String(posture_clean.clone());
    let tampered_receipt_path = tmp.0.join("receipt_tampered.json");
    fs::write(
        &tampered_receipt_path,
        serde_json::to_string_pretty(&tampered_receipt).unwrap(),
    )
    .unwrap();
    let vr_tampered = run_turbo(
        &cache,
        &[
            "--json",
            "verify-receipt",
            tampered_receipt_path.to_str().unwrap(),
        ],
        &[],
    );
    assert!(
        !vr_tampered.status.success(),
        "verify-receipt MUST fail closed when transitive_csimp_posture_digest is tampered"
    );

    // -------------------------------------------------------------------------
    // 3. Portable `.tlpack` export (both full and `--cone UserB`) + clean-store import
    // -------------------------------------------------------------------------
    let full_pack_path = tmp.0.join("full.tlpack");
    let export_full_out = run_turbo(
        &cache,
        &[
            "--json",
            "export",
            "--output",
            full_pack_path.to_str().unwrap(),
        ],
        &[],
    );
    let export_full = parse_last_json(&export_full_out, "portable export full");
    let exported_full_actions = export_full["exported_actions"]
        .as_u64()
        .expect("exported_actions");
    assert!(
        exported_full_actions >= 2,
        "portable export MUST NOT drop module_unit actions with thm:csimp_posture (got {export_full})"
    );

    let cone_pack_path = tmp.0.join("cone_userb.tlpack");
    let export_cone_out = run_turbo(
        &cache,
        &[
            "--json",
            "export",
            "--cone",
            "UserB",
            "--project-dir",
            proj.to_str().unwrap(),
            "--output",
            cone_pack_path.to_str().unwrap(),
        ],
        &[],
    );
    let export_cone = parse_last_json(&export_cone_out, "portable export --cone UserB");
    let exported_cone_actions = export_cone["exported_actions"]
        .as_u64()
        .expect("cone exported_actions");
    assert!(
        exported_cone_actions >= 2,
        "portable --cone UserB export must match DepA + UserB action keys including dep_csimp_posture_digest (got {export_cone})"
    );

    let import_out = run_turbo(
        &cache_imported,
        &[
            "--json",
            "import",
            cone_pack_path.to_str().unwrap(),
            "--trust-domain",
            "trusted",
            "--allow-unattested-trusted",
        ],
        &[],
    );
    let _ = parse_last_json(&import_out, "import cone pack");

    let _ = fs::remove_dir_all(proj.join(".lake/build"));
    let imported_build_out = run_turbo(
        &cache_imported,
        &[
            "build",
            "--audit",
            "--no-daemon",
            "--no-telemetry",
            "--json",
            "--project-dir",
            proj.to_str().unwrap(),
            "UserB",
        ],
        &[],
    );
    let imported_build = parse_last_json(&imported_build_out, "clean-store build after import");
    assert_eq!(
        imported_build["modules_cached"].as_u64(),
        Some(2),
        "clean-store build after portable pack import must hit CAS for both DepA and UserB: {imported_build}"
    );
    assert_eq!(
        imported_build["modules_compiled"].as_u64(),
        Some(0),
        "{imported_build}"
    );
    assert_eq!(
        imported_build["transitive_csimp_posture_digest"].as_str(),
        Some(posture_csimp.as_str()),
        "imported CAS build must preserve exact transitive_csimp_posture_digest"
    );

    // -------------------------------------------------------------------------
    // 4. Tampered `thm:csimp_posture` metadata blob on disk FAILS CLOSED!
    // -------------------------------------------------------------------------
    let blob_path = find_blob_file(&cache, &user_b_csimp_blob_hash)
        .expect("thm:csimp_posture blob must exist in cache/blobs");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&blob_path, fs::Permissions::from_mode(0o600)).unwrap();
    }
    fs::write(
        &blob_path,
        br#"{"schema_version":1,"imports":["DepA"],"csimp_entries":["MALFORMED_NOT_TRIPLE"]}"#,
    )
    .unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&blob_path, fs::Permissions::from_mode(0o444)).unwrap();
    }

    let _ = fs::remove_dir_all(proj.join(".lake/build"));
    let tamper_build_out = run_turbo(
        &cache,
        &[
            "build",
            "--audit",
            "--no-daemon",
            "--no-telemetry",
            "--json",
            "--project-dir",
            proj.to_str().unwrap(),
            "UserB",
        ],
        &[],
    );
    let tamper_build = parse_last_json(&tamper_build_out, "tampered csimp blob rebuild");
    assert_eq!(
        tamper_build["modules_compiled"].as_u64(),
        Some(1),
        "tampered `thm:csimp_posture` blob MUST cause fail-closed CAS miss and recompile UserB; got: {tamper_build}"
    );
    assert_eq!(
        tamper_build["modules_cached"].as_u64(),
        Some(1),
        "DepA (untampered) should still hit CAS while UserB recompiles; got: {tamper_build}"
    );
}

fn git_rev_parse_head(dir: &Path) -> String {
    let out = Command::new(git_bin())
        .current_dir(dir)
        .args(["rev-parse", "HEAD"])
        .output()
        .expect("git rev-parse HEAD");
    assert!(out.status.success(), "git rev-parse HEAD failed");
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn write_depext_manifest(proj: &Path, rev: &str) {
    let manifest = format!(
        r#"{{"version": "1.3.0",
 "packagesDir": ".lake/packages",
 "packages":
 [{{"url": "https://example.invalid/depext.git",
   "type": "git",
   "subDir": null,
   "scope": "",
   "rev": "{rev}",
   "name": "depext",
   "manifestFile": "lake-manifest.json",
   "inputRev": "{rev}",
   "inherited": false,
   "configFile": "lakefile.lean"}}],
 "name": "extapp",
 "lakeDir": ".lake",
 "fixedToolchain": false}}
"#
    );
    fs::write(proj.join("lake-manifest.json"), manifest).unwrap();
}

#[test]
fn g1_external_package_olean_csimp_mutation_moves_posture_cas_key_and_receipts_without_env() {
    let tmp = TempDir::new("ext_pkg");
    let proj = tmp.0.join("proj");
    let ext_pkg = proj.join(".lake/packages/depext");
    let cache = tmp.0.join("cache");
    fs::create_dir_all(&ext_pkg).unwrap();
    fs::create_dir_all(&cache).unwrap();

    let toolchain = repo_toolchain();
    let git = git_bin();

    // Create a clean git-pinned external Lake package `depext` under `.lake/packages/depext`
    // (matching real Lake `lake-manifest.json` git dependencies such as batteries/mathlib).
    let ext_lakefile = "import Lake\nopen Lake DSL\n\npackage depext\n\nlean_lib DepExt\n";
    fs::write(ext_pkg.join("lean-toolchain"), format!("{toolchain}\n")).unwrap();
    fs::write(ext_pkg.join("lakefile.lean"), ext_lakefile).unwrap();
    fs::write(ext_pkg.join(".gitignore"), ".lake/\nlake-manifest.json\n").unwrap();

    let dep_ext_clean = "\
def extSlow (n : Nat) : Nat := n
def extFast (n : Nat) : Nat := n
";
    fs::write(ext_pkg.join("DepExt.lean"), dep_ext_clean).unwrap();
    for args in [
        &["init", "-q"][..],
        &["config", "user.email", "g1-ext@example.com"],
        &["config", "user.name", "G1 Ext"],
        &["add", "."],
        &["commit", "-q", "--no-gpg-sign", "-m", "depext clean"],
    ] {
        git_run(&ext_pkg, args);
    }
    let rev1 = git_rev_parse_head(&ext_pkg);

    let lake_st = Command::new("lake")
        .current_dir(&ext_pkg)
        .args(["build", "DepExt"])
        .env("LEAN_NUM_THREADS", "2")
        .output()
        .expect("spawn lake build depext");
    assert!(
        lake_st.status.success(),
        "initial lake build depext failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&lake_st.stdout),
        String::from_utf8_lossy(&lake_st.stderr)
    );

    // Create root project requiring git-pinned external `depext` package.
    fs::write(proj.join("lean-toolchain"), format!("{toolchain}\n")).unwrap();
    fs::write(
        proj.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\n\npackage extapp\n\nrequire depext from \".lake/packages/depext\"\n\nlean_lib AppMain\n",
    )
    .unwrap();
    write_depext_manifest(&proj, &rev1);
    fs::write(proj.join("turbo-lean.toml"), "[csimp]\nallow = [\"*\"]\n").unwrap();
    fs::write(proj.join(".gitignore"), ".lake/\n").unwrap();
    let app_main_src = "\
import DepExt

theorem app_main_ok : extSlow 3 = 3 := rfl
";
    fs::write(proj.join("AppMain.lean"), app_main_src).unwrap();

    for args in [
        &["init", "-q"][..],
        &["config", "user.email", "g1-ext@example.com"],
        &["config", "user.name", "G1 Ext"],
        &["add", "."],
        &["commit", "-q", "--no-gpg-sign", "-m", "initial extapp"],
    ] {
        git_run(&proj, args);
    }

    // 1. Clean build + zero-env `ci-verify` + zero-env `pr-verify`
    let build1_out = run_turbo(
        &cache,
        &[
            "build",
            "--audit",
            "--no-daemon",
            "--no-telemetry",
            "--json",
            "--project-dir",
            proj.to_str().unwrap(),
            "AppMain",
        ],
        &[],
    );
    let build1 = parse_last_json(&build1_out, "extapp build1");
    assert!(
        build1["modules_compiled"].as_u64().unwrap_or(0) >= 1,
        "AppMain must compile on clean build: {build1}"
    );
    let posture1 = build1["transitive_csimp_posture_digest"]
        .as_str()
        .expect("build1 transitive_csimp_posture_digest")
        .to_string();
    assert!(is_hex64(&posture1));

    let app_keys_1 = query_module_action_keys_and_csimp_blobs(&cache, "AppMain.olean");
    assert_eq!(app_keys_1.len(), 1, "expected 1 CAS key for AppMain: {app_keys_1:?}");
    let app_key_1 = app_keys_1[0].0.clone();

    let r1_path = tmp.0.join("ext_ci_r1.json");
    let ci1_out = run_turbo(
        &cache,
        &[
            "--json",
            "ci-verify",
            "--project-dir",
            proj.to_str().unwrap(),
            "--base",
            "HEAD",
            "--mode",
            "trusted",
            "--receipt",
            r1_path.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_GIT", &git)],
    );
    let ci1 = parse_last_json(&ci1_out, "extapp ci-verify 1");
    assert_eq!(
        ci1["transitive_csimp_posture_digest"].as_str(),
        Some(posture1.as_str())
    );
    let ci1_policy = ci1["kernel_policy_digest"]
        .as_str()
        .expect("ci1 kernel_policy_digest")
        .to_string();
    let r1: Value = serde_json::from_str(&fs::read_to_string(&r1_path).unwrap()).unwrap();
    let r1_hash = r1["receipt_blake3"].as_str().unwrap().to_string();

    let pr1_path = tmp.0.join("ext_pr_r1.json");
    let pr1_out = run_turbo(
        &cache,
        &[
            "--json",
            "pr-verify",
            "--project-dir",
            proj.to_str().unwrap(),
            "--base",
            "HEAD",
            "--mode",
            "trusted",
            "--receipt",
            pr1_path.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_GIT", &git)],
    );
    let pr1 = parse_last_json(&pr1_out, "extapp pr-verify 1");
    assert_eq!(
        pr1["transitive_csimp_posture_digest"].as_str(),
        Some(posture1.as_str())
    );
    let pr1_rec: Value = serde_json::from_str(&fs::read_to_string(&pr1_path).unwrap()).unwrap();
    let pr1_hash = pr1_rec["receipt_blake3"].as_str().unwrap().to_string();

    // 2. Mutate external `.lake/packages/depext/DepExt.lean` to add `@[csimp]`, commit & pin the
    //    updated external rev, and rebuild `depext`. `AppMain.lean` stays BYTE-IDENTICAL!
    let dep_ext_csimp = format!(
        "{dep_ext_clean}\n@[csimp] theorem extSlow_eq_extFast : @extSlow = @extFast := rfl\n"
    );
    fs::write(ext_pkg.join("DepExt.lean"), &dep_ext_csimp).unwrap();
    git_run(&ext_pkg, &["add", "DepExt.lean"]);
    git_run(&ext_pkg, &["commit", "-q", "--no-gpg-sign", "-m", "depext add csimp"]);
    let rev2 = git_rev_parse_head(&ext_pkg);
    write_depext_manifest(&proj, &rev2);
    git_run(&proj, &["add", "lake-manifest.json"]);
    git_run(&proj, &["commit", "-q", "--no-gpg-sign", "-m", "bump depext rev"]);
    assert_eq!(fs::read_to_string(proj.join("AppMain.lean")).unwrap(), app_main_src);

    let lake_st2 = Command::new("lake")
        .current_dir(&ext_pkg)
        .args(["build", "DepExt"])
        .env("LEAN_NUM_THREADS", "2")
        .output()
        .expect("spawn lake build depext 2");
    assert!(
        lake_st2.status.success(),
        "second lake build depext failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&lake_st2.stdout),
        String::from_utf8_lossy(&lake_st2.stderr)
    );

    let build2_out = run_turbo(
        &cache,
        &[
            "build",
            "--audit",
            "--no-daemon",
            "--no-telemetry",
            "--json",
            "--project-dir",
            proj.to_str().unwrap(),
            "AppMain",
        ],
        &[],
    );
    let build2 = parse_last_json(&build2_out, "extapp build2");
    assert!(
        build2["modules_compiled"].as_u64().unwrap_or(0) >= 1,
        "AppMain must recompile when external DepExt gains @[csimp]: {build2}"
    );
    let posture2 = build2["transitive_csimp_posture_digest"]
        .as_str()
        .expect("build2 transitive_csimp_posture_digest")
        .to_string();
    assert!(is_hex64(&posture2));
    assert_ne!(
        posture2, posture1,
        "transitive_csimp_posture_digest MUST change when external .lake/packages/depext gains @[csimp]"
    );

    let app_keys_2 = query_module_action_keys_and_csimp_blobs(&cache, "AppMain.olean");
    assert_eq!(
        app_keys_2.len(),
        2,
        "AppMain MUST receive a new CAS action key when external DepExt gains @[csimp]: {app_keys_2:?}"
    );
    assert!(app_keys_2.iter().any(|(k, _)| k != &app_key_1));

    // Verify clean warm rebuild after wiping `proj/.lake/build` hits AppMain's new CAS entry using
    // cached external `csimp_obs:<dig>` and preserves `posture2`!
    let _ = fs::remove_dir_all(proj.join(".lake/build"));
    let build2_warm_out = run_turbo(
        &cache,
        &[
            "build",
            "--audit",
            "--no-daemon",
            "--no-telemetry",
            "--json",
            "--project-dir",
            proj.to_str().unwrap(),
            "AppMain",
        ],
        &[],
    );
    let build2_warm = parse_last_json(&build2_warm_out, "extapp build2 warm CAS hit");
    assert_eq!(
        build2_warm["modules_cached"].as_u64(),
        Some(1),
        "warm build after external @[csimp] mutation must hit AppMain CAS via cached external csimp_obs: {build2_warm}"
    );
    assert_eq!(build2_warm["modules_compiled"].as_u64(), Some(0));
    assert_eq!(
        build2_warm["transitive_csimp_posture_digest"].as_str(),
        Some(posture2.as_str())
    );

    // Re-run `ci-verify` and `pr-verify` with ZERO env vars!
    let r2_path = tmp.0.join("ext_ci_r2.json");
    let ci2_out = run_turbo(
        &cache,
        &[
            "--json",
            "ci-verify",
            "--project-dir",
            proj.to_str().unwrap(),
            "--base",
            "HEAD",
            "--mode",
            "trusted",
            "--receipt",
            r2_path.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_GIT", &git)],
    );
    let ci2 = parse_last_json(&ci2_out, "extapp ci-verify 2");
    assert_eq!(
        ci2["transitive_csimp_posture_digest"].as_str(),
        Some(posture2.as_str())
    );
    let ci2_policy = ci2["kernel_policy_digest"]
        .as_str()
        .expect("ci2 kernel_policy_digest")
        .to_string();
    assert_ne!(
        ci2_policy, ci1_policy,
        "ci-verify kernel_policy_digest MUST move when external depext gains @[csimp]"
    );
    let r2: Value = serde_json::from_str(&fs::read_to_string(&r2_path).unwrap()).unwrap();
    let r2_hash = r2["receipt_blake3"].as_str().unwrap().to_string();
    assert_ne!(r2_hash, r1_hash, "ci-verify receipt_blake3 must move on external @[csimp]");
    let vr2 = run_turbo(&cache, &["--json", "verify-receipt", r2_path.to_str().unwrap()], &[]);
    let _ = parse_last_json(&vr2, "verify-receipt ext ci2");

    let pr2_path = tmp.0.join("ext_pr_r2.json");
    let pr2_out = run_turbo(
        &cache,
        &[
            "--json",
            "pr-verify",
            "--project-dir",
            proj.to_str().unwrap(),
            "--base",
            "HEAD",
            "--mode",
            "trusted",
            "--receipt",
            pr2_path.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_GIT", &git)],
    );
    let pr2 = parse_last_json(&pr2_out, "extapp pr-verify 2");
    assert_eq!(
        pr2["transitive_csimp_posture_digest"].as_str(),
        Some(posture2.as_str())
    );
    let pr2_rec: Value = serde_json::from_str(&fs::read_to_string(&pr2_path).unwrap()).unwrap();
    let pr2_hash = pr2_rec["receipt_blake3"].as_str().unwrap().to_string();
    assert_ne!(pr2_hash, pr1_hash, "pr-verify receipt_blake3 must move on external @[csimp]");
    let vr_pr2 = run_turbo(&cache, &["--json", "verify-receipt", pr2_path.to_str().unwrap()], &[]);
    let _ = parse_last_json(&vr_pr2, "verify-receipt ext pr2");
}

#[test]
fn g1_sibling_retroactive_csimp_scoped_vs_global_and_legacy_cas_fallback() {
    let tmp = TempDir::new("sibling_scoped");
    let proj = tmp.0.join("proj");
    let cache = tmp.0.join("cache");
    fs::create_dir_all(&proj).unwrap();
    fs::create_dir_all(&cache).unwrap();

    let toolchain = repo_toolchain();

    fs::write(proj.join("lean-toolchain"), format!("{toolchain}\n")).unwrap();
    fs::write(
        proj.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\n\npackage sibproj\n\nlean_lib Upstream\nlean_lib BranchA\nlean_lib BranchB\nlean_lib ConsumerB\n",
    )
    .unwrap();
    fs::write(proj.join("turbo-lean.toml"), "[csimp]\nallow = [\"*\"]\n").unwrap();

    fs::write(
        proj.join("Upstream.lean"),
        "\
def slowId (n : Nat) : Nat := n
def fastId (n : Nat) : Nat := n
theorem slowId_eq_fastId : @slowId = @fastId := rfl
",
    )
    .unwrap();
    fs::write(
        proj.join("BranchA.lean"),
        "import Upstream\nattribute [csimp] slowId_eq_fastId\n",
    )
    .unwrap();
    fs::write(
        proj.join("BranchB.lean"),
        "import Upstream\nattribute [csimp] slowId_eq_fastId\n",
    )
    .unwrap();
    let consumer_src = "\
import BranchB

theorem consumer_ok : slowId 2 = 2 := rfl
";
    fs::write(proj.join("ConsumerB.lean"), consumer_src).unwrap();

    // 1. Build sibling retroactive `attribute [csimp]` modules together (`BranchA`, `BranchB`, `ConsumerB`).
    //    Old set-subtraction bisection masked `BranchB` whenever `BranchA` was in the same batch!
    let build_global_out = run_turbo(
        &cache,
        &[
            "build",
            "--audit",
            "--no-daemon",
            "--no-telemetry",
            "--json",
            "--project-dir",
            proj.to_str().unwrap(),
            "BranchA",
            "BranchB",
            "ConsumerB",
        ],
        &[],
    );
    let build_global = parse_last_json(&build_global_out, "sibling global csimp build");
    let posture_global = build_global["transitive_csimp_posture_digest"]
        .as_str()
        .expect("global posture digest")
        .to_string();
    assert!(is_hex64(&posture_global));

    let a_keys = query_module_action_keys_and_csimp_blobs(&cache, "BranchA.olean");
    let b_keys_global = query_module_action_keys_and_csimp_blobs(&cache, "BranchB.olean");
    let c_keys_global = query_module_action_keys_and_csimp_blobs(&cache, "ConsumerB.olean");
    assert_eq!(a_keys.len(), 1);
    assert_eq!(b_keys_global.len(), 1);
    assert_eq!(c_keys_global.len(), 1);

    let a_blob = read_csimp_posture_blob_json(&cache, a_keys[0].1.as_ref().unwrap());
    let b_blob_global = read_csimp_posture_blob_json(&cache, b_keys_global[0].1.as_ref().unwrap());
    let expected_global = "global:slowId->fastId:slowId_eq_fastId";
    assert!(
        a_blob["csimp_entries"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v.as_str() == Some(expected_global)),
        "BranchA must record {expected_global}: {a_blob}"
    );
    assert!(
        b_blob_global["csimp_entries"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v.as_str() == Some(expected_global)),
        "BranchB MUST record {expected_global} without sibling masking by BranchA: {b_blob_global}"
    );
    let consumer_key_global = c_keys_global[0].0.clone();

    // 2. Change `BranchB` from global `attribute [csimp]` to `attribute [scoped csimp]` in namespace `S`
    //    while `BranchA` retains global `attribute [csimp]` and `ConsumerB.lean` stays byte-identical!
    fs::write(
        proj.join("BranchB.lean"),
        "import Upstream\nnamespace S\nattribute [scoped csimp] slowId_eq_fastId\nend S\n",
    )
    .unwrap();
    assert_eq!(fs::read_to_string(proj.join("ConsumerB.lean")).unwrap(), consumer_src);

    let build_scoped_out = run_turbo(
        &cache,
        &[
            "build",
            "--audit",
            "--no-daemon",
            "--no-telemetry",
            "--json",
            "--project-dir",
            proj.to_str().unwrap(),
            "BranchA",
            "BranchB",
            "ConsumerB",
        ],
        &[],
    );
    let build_scoped = parse_last_json(&build_scoped_out, "scoped csimp build");
    let posture_scoped = build_scoped["transitive_csimp_posture_digest"]
        .as_str()
        .expect("scoped posture digest")
        .to_string();
    assert!(is_hex64(&posture_scoped));
    assert_ne!(
        posture_scoped, posture_global,
        "distinguishing @[scoped csimp] vs global @[csimp] MUST move workspace transitive_csimp_posture_digest"
    );

    let b_keys_scoped = query_module_action_keys_and_csimp_blobs(&cache, "BranchB.olean");
    assert_eq!(b_keys_scoped.len(), 2, "BranchB must get a new CAS entry: {b_keys_scoped:?}");
    let b_blob_scoped_hash = b_keys_scoped
        .iter()
        .find_map(|(k, b)| (k != &b_keys_global[0].0).then(|| b.clone()).flatten())
        .expect("BranchB scoped posture blob hash");
    let b_blob_scoped = read_csimp_posture_blob_json(&cache, &b_blob_scoped_hash);
    let expected_scoped = "scoped:S:slowId->fastId:slowId_eq_fastId";
    assert!(
        b_blob_scoped["csimp_entries"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v.as_str() == Some(expected_scoped)),
        "BranchB must record exact scoped entry {expected_scoped}: {b_blob_scoped}"
    );

    let c_keys_scoped = query_module_action_keys_and_csimp_blobs(&cache, "ConsumerB.olean");
    assert_eq!(
        c_keys_scoped.len(),
        2,
        "ConsumerB MUST receive a distinct CAS action key between global and scoped @[csimp]: {c_keys_scoped:?}"
    );
    assert!(c_keys_scoped.iter().any(|(k, _)| k != &consumer_key_global));

    // 3. Legacy CAS entry without `thm:csimp_posture` (and cleared `csimp_obs:*`) MUST fall back
    //    gracefully without aborting (`bail!`), re-observing posture and completing cleanly!
    {
        let conn = rusqlite::Connection::open(cache.join("state.db")).expect("open state.db");
        conn.execute("DELETE FROM action_outputs WHERE rel_path = 'thm:csimp_posture'", [])
            .expect("delete thm:csimp_posture");
        conn.execute("DELETE FROM action_outputs WHERE action_key LIKE 'csimp_obs:%'", [])
            .expect("delete csimp_obs outputs");
        conn.execute("DELETE FROM actions WHERE action_key LIKE 'csimp_obs:%'", [])
            .expect("delete csimp_obs actions");
    }
    let _ = fs::remove_dir_all(proj.join(".lake/build"));
    let legacy_fallback_out = run_turbo(
        &cache,
        &[
            "build",
            "--audit",
            "--no-daemon",
            "--no-telemetry",
            "--json",
            "--project-dir",
            proj.to_str().unwrap(),
            "BranchA",
            "BranchB",
            "ConsumerB",
        ],
        &[],
    );
    let legacy_fallback = parse_last_json(&legacy_fallback_out, "legacy CAS fallback build");
    let posture_after_fallback = legacy_fallback["transitive_csimp_posture_digest"]
        .as_str()
        .expect("posture digest after legacy fallback")
        .to_string();
    assert_eq!(
        posture_after_fallback, posture_scoped,
        "graceful legacy CAS fallback must recover the exact same transitive_csimp_posture_digest"
    );
}

fn count_csimp_obs_actions(cache_dir: &Path) -> i64 {
    let db_path = cache_dir.join("state.db");
    if !db_path.is_file() {
        return 0;
    }
    let conn = rusqlite::Connection::open(db_path).expect("open state.db");
    conn.query_row(
        "SELECT COUNT(*) FROM actions WHERE action_key LIKE 'csimp_obs:%' AND trust_domain = 'trusted'",
        [],
        |row| row.get::<_, i64>(0),
    )
    .expect("query csimp_obs count")
}

#[test]
fn g1_pr_verify_rejects_stale_olean_forgery_partial_build_and_proof_only_drift() {
    let tmp = TempDir::new("pr_verify_stale_partial_proof");
    let proj = tmp.0.join("proj");
    let cache = tmp.0.join("cache");
    let cache_stale = tmp.0.join("cache_stale");
    fs::create_dir_all(&proj).unwrap();
    fs::create_dir_all(&cache).unwrap();
    fs::create_dir_all(&cache_stale).unwrap();

    let toolchain = repo_toolchain();
    let git = git_bin();

    fs::write(proj.join("lean-toolchain"), format!("{toolchain}\n")).unwrap();
    fs::write(
        proj.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\n\npackage g1prstale\n\nlean_lib DepA\nlean_lib UserB\n",
    )
    .unwrap();
    fs::write(proj.join("turbo-lean.toml"), "[csimp]\nallow = [\"*\"]\n").unwrap();
    fs::write(proj.join(".gitignore"), ".lake/\n").unwrap();

    let dep_a_clean = "\
def slowId (n : Nat) : Nat := n
def fastId (n : Nat) : Nat := n
";
    let user_b_clean = "\
import DepA

theorem user_b_holds : slowId 1 = 1 := by
  exact rfl
";
    fs::write(proj.join("DepA.lean"), dep_a_clean).unwrap();
    fs::write(proj.join("UserB.lean"), user_b_clean).unwrap();

    for args in [
        &["init", "-q"][..],
        &["config", "user.email", "g1-stale@example.com"],
        &["config", "user.name", "G1 Stale"],
        &["add", "."],
        &["commit", "-q", "--no-gpg-sign", "-m", "initial clean"],
    ] {
        git_run(&proj, args);
    }

    // 1. Build clean workspace so clean `DepA.olean` and `UserB.olean` exist on disk.
    let build_clean_out = run_turbo(
        &cache,
        &[
            "build",
            "--audit",
            "--no-daemon",
            "--no-telemetry",
            "--json",
            "--project-dir",
            proj.to_str().unwrap(),
            "UserB",
        ],
        &[],
    );
    let build_clean = parse_last_json(&build_clean_out, "stale-test clean build");
    let posture_clean = build_clean["transitive_csimp_posture_digest"]
        .as_str()
        .expect("posture_clean")
        .to_string();
    assert!(is_hex64(&posture_clean));

    // 2. Bug (a): Commit `@[csimp] theorem slowId_eq_fastId` in `DepA.lean` OVER the stale clean
    //    `DepA.olean` on disk, then run `pr-verify --base HEAD --mode trusted --receipt ...`!
    //    Must NOT forge a receipt with `posture_clean` and must NOT poison `"trusted"` CAS!
    let dep_a_csimp = format!(
        "{dep_a_clean}\n@[csimp] theorem slowId_eq_fastId : @slowId = @fastId := rfl\n"
    );
    fs::write(proj.join("DepA.lean"), &dep_a_csimp).unwrap();
    git_run(&proj, &["add", "DepA.lean"]);
    git_run(&proj, &["commit", "-q", "--no-gpg-sign", "-m", "add csimp over stale olean"]);

    let stale_receipt_path = tmp.0.join("pr_stale_receipt.json");
    let pr_stale_out = run_turbo(
        &cache_stale,
        &[
            "--json",
            "pr-verify",
            "--project-dir",
            proj.to_str().unwrap(),
            "--base",
            "HEAD",
            "--mode",
            "trusted",
            "--receipt",
            stale_receipt_path.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_GIT", &git)],
    );
    let pr_stale = parse_last_json(&pr_stale_out, "pr-verify over stale DepA.olean");
    let posture_stale_pr = pr_stale["transitive_csimp_posture_digest"]
        .as_str()
        .expect("pr-verify over stale olean must emit non-null transitive_csimp_posture_digest")
        .to_string();
    assert!(is_hex64(&posture_stale_pr));
    assert_ne!(
        posture_stale_pr, posture_clean,
        "pr-verify MUST NOT sign stale clean posture digest when DepA.lean gained @[csimp] over stale DepA.olean"
    );
    assert_eq!(
        count_csimp_obs_actions(&cache_stale),
        0,
        "pr-verify overlay posture computation MUST NOT write unaudited csimp_obs entries into trusted CAS"
    );
    let vr_stale = run_turbo(
        &cache_stale,
        &["--json", "verify-receipt", stale_receipt_path.to_str().unwrap()],
        &[],
    );
    let _ = parse_last_json(&vr_stale, "verify-receipt pr_stale");

    // Verify canonical parity with full `turbo-lean build`.
    let build_csimp_out = run_turbo(
        &cache,
        &[
            "build",
            "--audit",
            "--no-daemon",
            "--no-telemetry",
            "--json",
            "--project-dir",
            proj.to_str().unwrap(),
            "UserB",
        ],
        &[],
    );
    let build_csimp = parse_last_json(&build_csimp_out, "stale-test csimp build");
    let posture_csimp = build_csimp["transitive_csimp_posture_digest"]
        .as_str()
        .expect("posture_csimp")
        .to_string();
    assert_eq!(
        posture_stale_pr, posture_csimp,
        "pr-verify over stale DepA.olean must match canonical build transitive_csimp_posture_digest"
    );

    // 3. Bug (d): Partial `.lake/build` (`UserB.olean` present while `DepA.olean` is absent)
    //    must succeed cleanly without `incomplete closure` crash and match `posture_csimp`!
    let dep_a_olean = proj.join(".lake/build/lib/lean/DepA.olean");
    let user_b_olean = proj.join(".lake/build/lib/lean/UserB.olean");
    assert!(dep_a_olean.is_file() && user_b_olean.is_file());
    fs::remove_file(&dep_a_olean).unwrap();
    assert!(!dep_a_olean.is_file() && user_b_olean.is_file());

    let partial_receipt_path = tmp.0.join("pr_partial_receipt.json");
    let pr_partial_out = run_turbo(
        &cache,
        &[
            "--json",
            "pr-verify",
            "--project-dir",
            proj.to_str().unwrap(),
            "--base",
            "HEAD",
            "--mode",
            "trusted",
            "--receipt",
            partial_receipt_path.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_GIT", &git)],
    );
    let pr_partial = parse_last_json(&pr_partial_out, "pr-verify partial .lake/build");
    assert_eq!(
        pr_partial["transitive_csimp_posture_digest"].as_str(),
        Some(posture_csimp.as_str()),
        "pr-verify on partial .lake/build must succeed without incomplete closure crash and preserve exact posture"
    );
    let vr_partial = run_turbo(
        &cache,
        &["--json", "verify-receipt", partial_receipt_path.to_str().unwrap()],
        &[],
    );
    let _ = parse_last_json(&vr_partial, "verify-receipt pr_partial");

    // 4. Bug (c): Proof-only PR (`UserB.lean` proof edit on fresh checkout where `pr-verify`
    //    builds `DepA.olean` and checks `UserB` shards without emitting `UserB.olean`) must NOT
    //    drop `UserB` or drift from canonical `posture_csimp`!
    let _ = fs::remove_dir_all(proj.join(".lake/build"));
    let user_b_proof_edit = "\
import DepA

theorem user_b_holds : slowId 1 = 1 := by
  have _noop : True := trivial
  exact rfl
";
    fs::write(proj.join("UserB.lean"), user_b_proof_edit).unwrap();

    let proof_only_receipt_path = tmp.0.join("pr_proof_only_receipt.json");
    let pr_proof_out = run_turbo(
        &cache,
        &[
            "--json",
            "pr-verify",
            "--project-dir",
            proj.to_str().unwrap(),
            "--base",
            "HEAD",
            "--mode",
            "trusted",
            "--receipt",
            proof_only_receipt_path.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_GIT", &git)],
    );
    let pr_proof = parse_last_json(&pr_proof_out, "pr-verify proof-only edit on fresh checkout");
    assert_eq!(
        pr_proof["transitive_csimp_posture_digest"].as_str(),
        Some(posture_csimp.as_str()),
        "proof-only PR on fresh checkout must include leaf UserB and match canonical posture digest"
    );
    let vr_proof = run_turbo(
        &cache,
        &["--json", "verify-receipt", proof_only_receipt_path.to_str().unwrap()],
        &[],
    );
    let _ = parse_last_json(&vr_proof, "verify-receipt pr_proof");
}

#[test]
fn g1_external_package_empty_build_pr_verify_and_cone_export_with_trust_pure_elab() {
    let tmp = TempDir::new("ext_empty_cone_pure_elab");
    let proj = tmp.0.join("proj");
    let ext_pkg = proj.join(".lake/packages/depext");
    let cache = tmp.0.join("cache");
    let cache_imported = tmp.0.join("cache_imported");
    fs::create_dir_all(&ext_pkg).unwrap();
    fs::create_dir_all(&cache).unwrap();
    fs::create_dir_all(&cache_imported).unwrap();

    let toolchain = repo_toolchain();
    let git = git_bin();

    // External `.lake/packages/depext` carrying `@[csimp]` built via stock `lake build DepExt`.
    fs::write(ext_pkg.join("lean-toolchain"), format!("{toolchain}\n")).unwrap();
    fs::write(
        ext_pkg.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\n\npackage depext\n\nlean_lib DepExt\n",
    )
    .unwrap();
    fs::write(ext_pkg.join(".gitignore"), ".lake/\nlake-manifest.json\n").unwrap();
    fs::write(
        ext_pkg.join("DepExt.lean"),
        "\
def extSlow (n : Nat) : Nat := n
def extFast (n : Nat) : Nat := n
@[csimp] theorem extSlow_eq_extFast : @extSlow = @extFast := rfl
",
    )
    .unwrap();
    for args in [
        &["init", "-q"][..],
        &["config", "user.email", "g1-ext-cone@example.com"],
        &["config", "user.name", "G1 Ext Cone"],
        &["add", "."],
        &["commit", "-q", "--no-gpg-sign", "-m", "depext with csimp"],
    ] {
        git_run(&ext_pkg, args);
    }
    let rev = git_rev_parse_head(&ext_pkg);
    let lake_st = Command::new("lake")
        .current_dir(&ext_pkg)
        .args(["build", "DepExt"])
        .env("LEAN_NUM_THREADS", "2")
        .output()
        .expect("spawn lake build depext");
    assert!(
        lake_st.status.success(),
        "lake build depext failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&lake_st.stdout),
        String::from_utf8_lossy(&lake_st.stderr)
    );

    // Root project configuring BOTH `[csimp] allow = ["*"]` AND `[host_effects] trust_pure_elab`.
    fs::write(proj.join("lean-toolchain"), format!("{toolchain}\n")).unwrap();
    fs::write(
        proj.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\n\npackage extapp\n\nrequire depext from \".lake/packages/depext\"\n\nlean_lib AppMain\n",
    )
    .unwrap();
    write_depext_manifest(&proj, &rev);
    fs::write(
        proj.join("turbo-lean.toml"),
        "[csimp]\nallow = [\"*\"]\n\n[host_effects]\ntrust_pure_elab = [\"AppMain\"]\n",
    )
    .unwrap();
    fs::write(proj.join(".gitignore"), ".lake/\n").unwrap();
    fs::write(
        proj.join("AppMain.lean"),
        "import DepExt\n\ntheorem app_main_ok : extSlow 3 = 3 := rfl\n",
    )
    .unwrap();
    for args in [
        &["init", "-q"][..],
        &["config", "user.email", "g1-ext-cone@example.com"],
        &["config", "user.name", "G1 Ext Cone"],
        &["add", "."],
        &["commit", "-q", "--no-gpg-sign", "-m", "initial extapp"],
    ] {
        git_run(&proj, args);
    }

    // 1. Bug (b): `proj/.lake/build` does NOT exist yet, while `.lake/packages/depext` has
    //    prebuilt `DepExt.olean` carrying `@[csimp]`. `pr-verify` MUST emit a non-null
    //    `transitive_csimp_posture_digest` AND must not mutate `proj/.lake/build`!
    assert!(!proj.join(".lake/build").exists());
    let empty_pr_receipt_path = tmp.0.join("ext_empty_pr_receipt.json");
    let pr_empty_out = run_turbo(
        &cache,
        &[
            "--json",
            "pr-verify",
            "--project-dir",
            proj.to_str().unwrap(),
            "--base",
            "HEAD",
            "--mode",
            "trusted",
            "--receipt",
            empty_pr_receipt_path.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_GIT", &git)],
    );
    let pr_empty = parse_last_json(&pr_empty_out, "pr-verify with empty proj/.lake/build");
    let posture_empty_pr = pr_empty["transitive_csimp_posture_digest"]
        .as_str()
        .expect("pr-verify with absent proj/.lake/build + external DepExt.olean MUST emit non-null posture digest")
        .to_string();
    assert!(is_hex64(&posture_empty_pr));
    assert!(
        !proj.join(".lake/build").exists(),
        "pr-verify posture computation must not mutate absent proj/.lake/build"
    );
    let vr_empty = run_turbo(
        &cache,
        &["--json", "verify-receipt", empty_pr_receipt_path.to_str().unwrap()],
        &[],
    );
    let _ = parse_last_json(&vr_empty, "verify-receipt ext empty pr");

    // 2. Build `AppMain` into `cache` and confirm canonical parity with `posture_empty_pr`.
    let build_out = run_turbo(
        &cache,
        &[
            "build",
            "--audit",
            "--no-daemon",
            "--no-telemetry",
            "--json",
            "--project-dir",
            proj.to_str().unwrap(),
            "AppMain",
        ],
        &[],
    );
    let build_json = parse_last_json(&build_out, "extapp build with trust_pure_elab");
    let posture_build = build_json["transitive_csimp_posture_digest"]
        .as_str()
        .expect("build transitive_csimp_posture_digest")
        .to_string();
    assert_eq!(
        posture_empty_pr, posture_build,
        "empty-build pr-verify posture must match canonical build posture over AppMain + external DepExt"
    );

    // 3. Bugs (2a) & (2b): `export --cone AppMain` with external `.lake/packages/depext` `@[csimp]`
    //    AND `[host_effects] trust_pure_elab = ["AppMain"]` (even with empty-string env var!)
    //    MUST export `exported_actions > 0`, and clean-store import MUST hit CAS cleanly!
    let cone_pack_path = tmp.0.join("cone_ext_appmain.tlpack");
    let export_cone_out = run_turbo(
        &cache,
        &[
            "--json",
            "export",
            "--cone",
            "AppMain",
            "--project-dir",
            proj.to_str().unwrap(),
            "--output",
            cone_pack_path.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_TRUSTED_PURE_ELAB", "")],
    );
    let export_cone = parse_last_json(&export_cone_out, "export --cone AppMain with ext csimp + trust_pure_elab");
    let exported_actions = export_cone["exported_actions"]
        .as_u64()
        .expect("exported_actions");
    assert!(
        exported_actions > 0,
        "export --cone AppMain with external @[csimp] + trust_pure_elab MUST export > 0 actions (got {export_cone})"
    );

    let import_out = run_turbo(
        &cache_imported,
        &[
            "--json",
            "import",
            cone_pack_path.to_str().unwrap(),
            "--trust-domain",
            "trusted",
            "--allow-unattested-trusted",
        ],
        &[],
    );
    let _ = parse_last_json(&import_out, "import ext cone pack");

    let _ = fs::remove_dir_all(proj.join(".lake/build"));
    let imported_build_out = run_turbo(
        &cache_imported,
        &[
            "build",
            "--audit",
            "--no-daemon",
            "--no-telemetry",
            "--json",
            "--project-dir",
            proj.to_str().unwrap(),
            "AppMain",
        ],
        &[],
    );
    let imported_build = parse_last_json(&imported_build_out, "clean-store build after ext cone import");
    assert_eq!(
        imported_build["modules_cached"].as_u64(),
        Some(1),
        "clean-store build after ext cone import must hit CAS for AppMain: {imported_build}"
    );
    assert_eq!(imported_build["modules_compiled"].as_u64(), Some(0));
    assert_eq!(
        imported_build["transitive_csimp_posture_digest"].as_str(),
        Some(posture_build.as_str())
    );
}

#[test]
fn g1_multihop_speculative_cas_posture_mismatch_rollback_3hop() {
    let tmp = TempDir::new("multihop_3hop_rollback");
    let proj = tmp.0.join("proj");
    let cache = tmp.0.join("cache");
    fs::create_dir_all(&proj).unwrap();
    fs::create_dir_all(&cache).unwrap();

    let toolchain = repo_toolchain();

    fs::write(proj.join("lean-toolchain"), format!("{toolchain}\n")).unwrap();
    fs::write(
        proj.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\n\npackage hopproj\n\nlean_lib Upstream\nlean_lib BranchB\nlean_lib Mid\nlean_lib Leaf\n",
    )
    .unwrap();
    fs::write(proj.join("turbo-lean.toml"), "[csimp]\nallow = [\"*\"]\n").unwrap();

    fs::write(
        proj.join("Upstream.lean"),
        "\
def slowId (n : Nat) : Nat := n
def fastId (n : Nat) : Nat := n
theorem slowId_eq_fastId : @slowId = @fastId := rfl
",
    )
    .unwrap();
    fs::write(
        proj.join("BranchB.lean"),
        "import Upstream\nattribute [csimp] slowId_eq_fastId\n",
    )
    .unwrap();
    fs::write(
        proj.join("Mid.lean"),
        "import BranchB\n\ndef midVal : Nat := slowId 5\n",
    )
    .unwrap();
    fs::write(
        proj.join("Leaf.lean"),
        "import Mid\n\ntheorem leaf_ok : midVal = 5 := rfl\n",
    )
    .unwrap();

    // 1. Seed initial CAS with 3-hop chain `BranchB (has @[csimp]) -> Mid -> Leaf`.
    let build1_out = run_turbo(
        &cache,
        &[
            "build",
            "--audit",
            "--no-daemon",
            "--no-telemetry",
            "--json",
            "--project-dir",
            proj.to_str().unwrap(),
            "Leaf",
        ],
        &[],
    );
    let build1 = parse_last_json(&build1_out, "3hop initial build");
    let posture_expected = build1["transitive_csimp_posture_digest"]
        .as_str()
        .expect("3hop expected posture")
        .to_string();
    assert!(is_hex64(&posture_expected));

    // 2. Strip `thm:csimp_posture` and `csimp_obs:*` across the store to emulate legacy CAS
    //    entries so `BranchB` restores speculatively without posture, unlocking `Mid` and `Leaf`
    //    before `BranchB`'s audit reveals its `@[csimp]` and triggers a 3-hop rollback!
    let strip_legacy_csimp = |cache_dir: &Path| {
        let conn = rusqlite::Connection::open(cache_dir.join("state.db")).expect("open state.db");
        conn.execute(
            "DELETE FROM action_outputs WHERE rel_path = 'thm:csimp_posture'",
            [],
        )
        .expect("delete thm:csimp_posture");
        conn.execute(
            "DELETE FROM action_outputs WHERE action_key LIKE 'csimp_obs:%'",
            [],
        )
        .expect("delete csimp_obs outputs");
        conn.execute("DELETE FROM actions WHERE action_key LIKE 'csimp_obs:%'", [])
            .expect("delete csimp_obs actions");
    };

    for jobs in ["1", "2"] {
        strip_legacy_csimp(&cache);
        let _ = fs::remove_dir_all(proj.join(".lake/build"));
        let build_rb_out = run_turbo(
            &cache,
            &[
                "build",
                "--audit",
                "--no-daemon",
                "--no-telemetry",
                "--json",
                "--project-dir",
                proj.to_str().unwrap(),
                "Leaf",
            ],
            &[("TURBO_LEAN_JOBS", jobs)],
        );
        let build_rb = parse_last_json(
            &build_rb_out,
            &format!("3hop legacy CAS rollback build (jobs={jobs})"),
        );
        assert_eq!(
            build_rb["transitive_csimp_posture_digest"].as_str(),
            Some(posture_expected.as_str()),
            "3-hop BranchB -> Mid -> Leaf rollback (jobs={jobs}) must succeed cleanly and recover exact posture"
        );
    }
}

#[test]
fn g1_pr_verify_rejects_synthetic_trace_and_git_tracked_lake_build_forgery() {
    let tmp = TempDir::new("synthetic_trace_forgery");
    let proj = tmp.0.join("proj");
    let cache_clean = tmp.0.join("cache_clean");
    let cache_real = tmp.0.join("cache_real");
    let cache_untracked = tmp.0.join("cache_untracked");
    let cache_tracked = tmp.0.join("cache_tracked");
    let cache_untrusted = tmp.0.join("cache_untrusted");
    for d in [
        &proj,
        &cache_clean,
        &cache_real,
        &cache_untracked,
        &cache_tracked,
        &cache_untrusted,
    ] {
        fs::create_dir_all(d).unwrap();
    }

    let toolchain = repo_toolchain();
    let git = git_bin();

    fs::write(proj.join("lean-toolchain"), format!("{toolchain}\n")).unwrap();
    fs::write(
        proj.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\n\npackage synthproj\n\nlean_lib DepA\nlean_lib Proof\n",
    )
    .unwrap();
    fs::write(proj.join("turbo-lean.toml"), "[csimp]\nallow = [\"*\"]\n").unwrap();
    fs::write(proj.join(".gitignore"), ".lake/\n").unwrap();

    let dep_a_clean = "\
def slowId (n : Nat) : Nat := n
def fastId (n : Nat) : Nat := n
";
    let dep_a_csimp = format!(
        "{dep_a_clean}\n@[csimp] theorem slowId_eq_fastId : @slowId = @fastId := rfl\n"
    );
    let proof_base = "theorem p_ok : True := by\n  trivial\n";
    let proof_edit = "theorem p_ok : True := by\n  have _noop : True := trivial\n  exact _noop\n";

    // 1. Build clean `DepA` + `Proof` and save the clean `DepA.{olean,ilean,...}` artifacts + `outputs`.
    fs::write(proj.join("DepA.lean"), dep_a_clean).unwrap();
    fs::write(proj.join("Proof.lean"), proof_base).unwrap();
    let build_clean_out = run_turbo(
        &cache_clean,
        &[
            "build",
            "--audit",
            "--no-daemon",
            "--no-telemetry",
            "--json",
            "--project-dir",
            proj.to_str().unwrap(),
            "DepA",
            "Proof",
        ],
        &[],
    );
    let build_clean = parse_last_json(&build_clean_out, "synth-test clean build");
    let posture_clean = build_clean["transitive_csimp_posture_digest"]
        .as_str()
        .expect("posture_clean")
        .to_string();
    let lib_dir = proj.join(".lake/build/lib/lean");
    let clean_dep_a_trace: Value =
        serde_json::from_slice(&fs::read(lib_dir.join("DepA.trace")).unwrap()).unwrap();
    let clean_outputs = clean_dep_a_trace["outputs"].clone();
    let clean_backup = tmp.0.join("clean_dep_a_backup");
    fs::create_dir_all(&clean_backup).unwrap();
    for ext in [
        "DepA.olean",
        "DepA.olean.hash",
        "DepA.ilean",
        "DepA.ilean.hash",
        "DepA.ir",
        "DepA.ir.hash",
    ] {
        let p = lib_dir.join(ext);
        if p.is_file() {
            fs::copy(&p, clean_backup.join(ext)).unwrap();
        }
    }

    // 2. Now update `DepA.lean` to carry `@[csimp]`, build cleanly to obtain the TRUE `@[csimp]`
    //    `depHash` and true canonical `posture_csimp`.
    fs::write(proj.join("DepA.lean"), &dep_a_csimp).unwrap();
    let build_real_out = run_turbo(
        &cache_real,
        &[
            "build",
            "--audit",
            "--no-daemon",
            "--no-telemetry",
            "--json",
            "--project-dir",
            proj.to_str().unwrap(),
            "DepA",
            "Proof",
        ],
        &[],
    );
    let build_real = parse_last_json(&build_real_out, "synth-test real csimp build");
    let posture_real = build_real["transitive_csimp_posture_digest"]
        .as_str()
        .expect("posture_real")
        .to_string();
    assert_ne!(posture_real, posture_clean);
    let real_dep_a_trace: Value =
        serde_json::from_slice(&fs::read(lib_dir.join("DepA.trace")).unwrap()).unwrap();
    let real_dep_hash = real_dep_a_trace["depHash"]
        .as_str()
        .expect("DepA real depHash")
        .to_string();

    // 3. Stage the forgery:
    //    - Replace `DepA.{olean,ilean,...}` with the CLEAN (non-csimp) artifacts
    //    - Delete `.turbo_verified_sources.json`
    //    - Write a 4-field path-independent synthetic `DepA.trace` pairing `real_dep_hash` (of
    //      `@[csimp]` `DepA.lean`) with `clean_outputs` (of clean `DepA.olean`) and NO `"inputs"`!
    let _ = fs::remove_file(proj.join(".lake/build/.turbo_verified_sources.json"));
    for ext in [
        "DepA.olean",
        "DepA.olean.hash",
        "DepA.ilean",
        "DepA.ilean.hash",
        "DepA.ir",
        "DepA.ir.hash",
    ] {
        let src = clean_backup.join(ext);
        let dst = lib_dir.join(ext);
        if src.is_file() {
            fs::copy(&src, &dst).unwrap();
        } else {
            let _ = fs::remove_file(&dst);
        }
    }
    let synthetic_trace = serde_json::json!({
        "synthetic": true,
        "schemaVersion": "2025-09-10",
        "depHash": real_dep_hash,
        "outputs": clean_outputs,
    });
    fs::write(
        lib_dir.join("DepA.trace"),
        serde_json::to_vec(&synthetic_trace).unwrap(),
    )
    .unwrap();

    // Initialize git repo at base commit (without `.lake/build` tracked yet), then make a
    // proof-only edit in `Proof.lean` (which does NOT import `DepA`).
    for args in [
        &["init", "-q"][..],
        &["config", "user.email", "g1-synth@example.com"],
        &["config", "user.name", "G1 Synth"],
        &["add", "."],
        &["commit", "-q", "--no-gpg-sign", "-m", "base with csimp DepA"],
    ] {
        git_run(&proj, args);
    }
    fs::write(proj.join("Proof.lean"), proof_edit).unwrap();

    // 4a. Layer 2b (untracked synthetic `DepA.trace` + clean `DepA.olean` in trusted mode):
    //     MUST reject synthetic `.trace`, recompile `DepA` into private overlay, and attest
    //     `posture_real` (NOT `posture_clean`)!
    let rec_untracked = tmp.0.join("rec_untracked.json");
    let pr_untracked_out = run_turbo(
        &cache_untracked,
        &[
            "--json",
            "pr-verify",
            "--project-dir",
            proj.to_str().unwrap(),
            "--base",
            "HEAD",
            "--mode",
            "trusted",
            "--receipt",
            rec_untracked.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_GIT", &git)],
    );
    let pr_untracked = parse_last_json(&pr_untracked_out, "pr-verify trusted untracked synthetic trace");
    assert_eq!(
        pr_untracked["transitive_csimp_posture_digest"].as_str(),
        Some(posture_real.as_str()),
        "trusted pr-verify MUST reject synthetic DepA.trace forgery and compute true @[csimp] posture"
    );
    assert_eq!(
        count_csimp_obs_actions(&cache_untracked),
        0,
        "overlay posture computation must not poison trusted CAS"
    );

    // 4b. Layer 2a (`git add -f .lake/build` committing forged artifacts into the PR branch):
    //     Use a non-synthetic full Lake `.trace` (non-empty `"inputs"`, no `"synthetic": true`)
    //     pairing `real_dep_a_trace`'s inputs/depHash with `clean_outputs`, so this step
    //     specifically exercises `repo_tracks_lake_build_artifacts` independently of the
    //     synthetic-trace check!
    let mut forged_full_trace = real_dep_a_trace.clone();
    if let Some(obj) = forged_full_trace.as_object_mut() {
        obj.remove("synthetic");
        obj.insert("outputs".to_string(), clean_outputs.clone());
    }
    assert!(
        forged_full_trace.get("inputs").and_then(|v| v.as_array()).is_some_and(|a| !a.is_empty()),
        "expected non-empty inputs array in real_dep_a_trace: {forged_full_trace}"
    );
    fs::write(
        lib_dir.join("DepA.trace"),
        serde_json::to_vec(&forged_full_trace).unwrap(),
    )
    .unwrap();
    git_run(&proj, &["add", "-f", ".lake/build"]);
    git_run(
        &proj,
        &["commit", "-q", "--no-gpg-sign", "-m", "smuggle forged .lake/build"],
    );
    let rec_tracked = tmp.0.join("rec_tracked.json");
    let pr_tracked_out = run_turbo(
        &cache_tracked,
        &[
            "--json",
            "pr-verify",
            "--project-dir",
            proj.to_str().unwrap(),
            "--base",
            "HEAD~1",
            "--mode",
            "trusted",
            "--receipt",
            rec_tracked.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_GIT", &git)],
    );
    let pr_tracked = parse_last_json(&pr_tracked_out, "pr-verify trusted git-tracked .lake/build");
    assert_eq!(
        pr_tracked["transitive_csimp_posture_digest"].as_str(),
        Some(posture_real.as_str()),
        "trusted pr-verify MUST refuse git-tracked .lake/build forgery and compute true @[csimp] posture"
    );

    // 4c. Layer 1 (`--mode untrusted` with forged `.lake/build` + synthetic `DepA.trace`):
    //     When `bwrap` is available, MUST never trust worktree `.olean`/`.trace` files, rebuild
    //     inside `bwrap` with `KernelGate`, and attest `posture_real`!
    let bwrap_ok = Command::new("bwrap")
        .args(["--ro-bind", "/", "/", "--", "/bin/true"])
        .status()
        .is_ok_and(|s| s.success());
    if bwrap_ok {
        let rec_untrusted = tmp.0.join("rec_untrusted.json");
        let pr_untrusted_out = run_turbo(
            &cache_untrusted,
            &[
                "--json",
                "pr-verify",
                "--project-dir",
                proj.to_str().unwrap(),
                "--base",
                "HEAD~1",
                "--mode",
                "untrusted",
                "--receipt",
                rec_untrusted.to_str().unwrap(),
            ],
            &[("TURBO_LEAN_GIT", &git)],
        );
        let pr_untrusted =
            parse_last_json(&pr_untrusted_out, "pr-verify untrusted synthetic trace forgery");
        assert_eq!(
            pr_untrusted["transitive_csimp_posture_digest"].as_str(),
            Some(posture_real.as_str()),
            "untrusted pr-verify MUST never trust forged on-disk .olean/.trace and must emit true @[csimp] posture"
        );
    }
}

#[test]
fn g1_bisected_subbatch_audit_parses_flat_csimp_entries() {
    let tmp = TempDir::new("bisect_csimp");
    let proj = tmp.0.join("proj");
    let cache = tmp.0.join("cache");
    fs::create_dir_all(&proj).unwrap();
    fs::create_dir_all(&cache).unwrap();

    let toolchain = repo_toolchain();
    fs::write(proj.join("lean-toolchain"), format!("{toolchain}\n")).unwrap();
    fs::write(
        proj.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\n\npackage bisectproj\n\nlean_lib RootA\nlean_lib RootB\n",
    )
    .unwrap();
    fs::write(proj.join("turbo-lean.toml"), "[csimp]\nallow = [\"*\"]\n").unwrap();

    // Two colliding root modules (`def collidingDup`) force `auditModuleSlice` in
    // `ZygoteWorker.lean` to bisect `[RootA, RootB]` into child subprocesses (`runSubSlice`),
    // where `RootA` emits flat 3-element `csimp_entries` JSON arrays `["t", "f", "r"]`.
    fs::write(
        proj.join("RootA.lean"),
        "\
def collidingDup : Nat := 1
def slowA (n : Nat) : Nat := n
def fastA (n : Nat) : Nat := n
@[csimp] theorem slowA_eq_fastA : @slowA = @fastA := rfl
",
    )
    .unwrap();
    fs::write(
        proj.join("RootB.lean"),
        "\
def collidingDup : Nat := 2
theorem root_b_ok : collidingDup = 2 := rfl
",
    )
    .unwrap();

    let build_out = run_turbo(
        &cache,
        &[
            "build",
            "--audit",
            "--no-daemon",
            "--no-telemetry",
            "--json",
            "--project-dir",
            proj.to_str().unwrap(),
            "RootA",
            "RootB",
        ],
        &[("TURBO_LEAN_AUDIT_BATCH_SIZE", "2")],
    );
    let build_json = parse_last_json(&build_out, "bisected sub-batch csimp build");
    let posture = build_json["transitive_csimp_posture_digest"]
        .as_str()
        .expect("bisected build must emit transitive_csimp_posture_digest");
    assert!(is_hex64(posture));

    let a_keys = query_module_action_keys_and_csimp_blobs(&cache, "RootA.olean");
    assert_eq!(a_keys.len(), 1, "expected 1 CAS entry for RootA: {a_keys:?}");
    let a_blob = read_csimp_posture_blob_json(&cache, a_keys[0].1.as_ref().unwrap());
    assert!(
        a_blob["csimp_entries"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v.as_str() == Some("global:slowA->fastA:slowA_eq_fastA")),
        "bisected sub-batch audit must preserve RootA's @[csimp] entry: {a_blob}"
    );
}

#[test]
fn g1_saturated_compile_pool_multihop_rollback_no_panic() {
    let tmp = TempDir::new("saturated_rollback");
    let proj = tmp.0.join("proj");
    let cache = tmp.0.join("cache");
    fs::create_dir_all(&proj).unwrap();
    fs::create_dir_all(&cache).unwrap();

    let toolchain = repo_toolchain();
    fs::write(proj.join("lean-toolchain"), format!("{toolchain}\n")).unwrap();
    fs::write(
        proj.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\n\npackage satproj\n\nlean_lib Upstream\nlean_lib BranchB\nlean_lib Mid\nlean_lib LeafA\nlean_lib LeafB\nlean_lib LeafC\n",
    )
    .unwrap();
    fs::write(proj.join("turbo-lean.toml"), "[csimp]\nallow = [\"*\"]\n").unwrap();

    fs::write(
        proj.join("Upstream.lean"),
        "\
def slowId (n : Nat) : Nat := n
def fastId (n : Nat) : Nat := n
theorem slowId_eq_fastId : @slowId = @fastId := rfl
",
    )
    .unwrap();
    fs::write(
        proj.join("BranchB.lean"),
        "import Upstream\nattribute [csimp] slowId_eq_fastId\n",
    )
    .unwrap();
    fs::write(
        proj.join("Mid.lean"),
        "import BranchB\n\ndef midVal : Nat := slowId 9\n",
    )
    .unwrap();
    fs::write(
        proj.join("LeafA.lean"),
        "import Mid\n\ntheorem leaf_a_ok : midVal = 9 := rfl\n",
    )
    .unwrap();
    fs::write(
        proj.join("LeafB.lean"),
        "import Mid\n\ntheorem leaf_b_ok : midVal + 1 = 10 := rfl\n",
    )
    .unwrap();
    fs::write(
        proj.join("LeafC.lean"),
        "import Mid\n\ntheorem leaf_c_ok : midVal + 2 = 11 := rfl\n",
    )
    .unwrap();

    let build1_out = run_turbo(
        &cache,
        &[
            "build",
            "--audit",
            "--no-daemon",
            "--no-telemetry",
            "--json",
            "--project-dir",
            proj.to_str().unwrap(),
            "LeafA",
            "LeafB",
            "LeafC",
        ],
        &[],
    );
    let build1 = parse_last_json(&build1_out, "saturated initial build");
    let posture_expected = build1["transitive_csimp_posture_digest"]
        .as_str()
        .expect("saturated expected posture")
        .to_string();
    assert!(is_hex64(&posture_expected));

    // Emulate legacy CAS on `Upstream`/`BranchB`/`Mid` (missing `thm:csimp_posture`) while
    // deleting `LeafA`/`LeafB`/`LeafC` CAS entries so `Mid`'s speculative restore pushes all 3
    // uncached leaves into `ready_compile_heap` (saturating the compile pool) AND starts compiling
    // one in-flight right before `BranchB`'s audit triggers a multi-hop posture-mismatch rollback!
    for jobs in ["1", "2"] {
        {
            let conn = rusqlite::Connection::open(cache.join("state.db")).expect("open state.db");
            conn.execute(
                "DELETE FROM action_outputs WHERE rel_path = 'thm:csimp_posture'",
                [],
            )
            .expect("delete thm:csimp_posture");
            conn.execute(
                "DELETE FROM action_outputs WHERE action_key LIKE 'csimp_obs:%'",
                [],
            )
            .expect("delete csimp_obs outputs");
            conn.execute("DELETE FROM actions WHERE action_key LIKE 'csimp_obs:%'", [])
                .expect("delete csimp_obs actions");
            for leaf in ["%LeafA.olean", "%LeafB.olean", "%LeafC.olean"] {
                conn.execute(
                    "DELETE FROM actions WHERE action_key IN (SELECT action_key FROM action_outputs WHERE rel_path LIKE ?1)",
                    [leaf],
                )
                .expect("delete leaf action");
                conn.execute(
                    "DELETE FROM action_outputs WHERE rel_path LIKE ?1",
                    [leaf],
                )
                .expect("delete leaf outputs");
            }
        }
        let _ = fs::remove_dir_all(proj.join(".lake/build"));
        let rb_out = run_turbo(
            &cache,
            &[
                "build",
                "--audit",
                "--no-daemon",
                "--no-telemetry",
                "--json",
                "--project-dir",
                proj.to_str().unwrap(),
                "LeafA",
                "LeafB",
                "LeafC",
            ],
            &[
                ("TURBO_LEAN_JOBS", jobs),
                ("TURBO_LEAN_AUDIT_BATCH_SIZE", "1"),
            ],
        );
        let rb_json = parse_last_json(
            &rb_out,
            &format!("saturated compile-pool multi-hop rollback (jobs={jobs})"),
        );
        assert_eq!(
            rb_json["transitive_csimp_posture_digest"].as_str(),
            Some(posture_expected.as_str()),
            "saturated-pool rollback (jobs={jobs}) must not panic and must recover exact posture"
        );
    }
}
