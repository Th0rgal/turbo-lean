//! Wave 2A Pillar 2 end-to-end two-sided integration tests for:
//! - `turbo-lean audit-spec --kernel --proved-runs` (and MCP `turbo_audit_spec { proved_runs: true }`)
//! - In-kernel executable reachability from `main`, `@[export]`, and `certs/` across `ConstantInfo`
//!   `Expr`, global/scoped `@[csimp]`, `@[implemented_by]`, and compiled LCNF/IR call graphs
//! - `twins` anti-legacy lint (rejecting disconnected `*Spec`/`*Fast`/`*Legacy` sibling declarations,
//!   admitting pairs bridged by a `0 sorryAx` kernel equivalence theorem or `@[csimp]`)
//! - Line-locked `TRUSTED.md` gate (admitting exact `file:L<start>-L<end>` BLAKE3 pins, rejecting
//!   1-line shifts, content mutations, stale upstream `.olean`s, and unwaiverable `sorryAx`/`native_decide`).

use serde_json::{json, Value};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

static TEST_SEQ: AtomicU64 = AtomicU64::new(1);
const TOOLCHAIN: &str = "leanprover/lean4:v4.36.0\n";

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "turbo_pillar2_{}_{}_{}",
            prefix,
            std::process::id(),
            seq
        ));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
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

fn resolve_git_bin() -> Option<PathBuf> {
    if let Ok(p) = std::env::var("TURBO_LEAN_GIT") {
        let trimmed = Path::new(p.trim());
        if trimmed.is_absolute() && trimmed.is_file() {
            return Some(trimmed.to_path_buf());
        }
    }
    for cand in [
        "/nix/store/xgw813vgzl2q0696sq45adpj0xd690jq-git-2.56.0/bin/git",
        "/usr/bin/git",
        "/bin/git",
        "/opt/homebrew/bin/git",
        "/usr/local/bin/git",
    ] {
        let p = Path::new(cand);
        if p.is_file() {
            return Some(p.to_path_buf());
        }
    }
    None
}

fn run_lake(dir: &Path, args: &[&str]) {
    let out = Command::new("lake")
        .current_dir(dir)
        .args(args)
        .env("LEAN_NUM_THREADS", "2")
        .output()
        .expect("spawn lake");
    assert!(
        out.status.success(),
        "lake {:?} in {} failed:\nstdout:\n{}\nstderr:\n{}",
        args,
        dir.display(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

fn run_turbo(cache_dir: &Path, args: &[&str]) -> Output {
    let mut cmd = Command::new(turbo_bin());
    cmd.arg("--cache-dir")
        .arg(cache_dir)
        .args(args)
        .env("TURBO_LEAN_NO_DAEMON", "1")
        .env("TURBO_LEAN_NO_TELEMETRY", "1")
        .env("LEAN_NUM_THREADS", "2");
    if let Some(g) = resolve_git_bin() {
        cmd.env("TURBO_LEAN_GIT", g);
    } else {
        cmd.env_remove("TURBO_LEAN_GIT");
    }
    cmd.output().expect("spawn turbo-lean")
}

fn blake3_lines(src: &str, start_line: usize, end_line: usize) -> String {
    let lines: Vec<&str> = src.split('\n').collect();
    let mut buf = String::new();
    for l in &lines[start_line - 1..end_line] {
        buf.push_str(l.trim_end_matches('\r'));
        buf.push('\n');
    }
    blake3::hash(buf.as_bytes()).to_hex().to_string()
}

#[test]
fn proved_runs_rejects_direct_csimp_and_typeclass_impl_bypasses() {
    let tmp = TempDir::new("reachability");
    let cache_dir = tmp.path.join("cache");
    let proj = tmp.path.join("app_proj");
    fs::create_dir_all(proj.join("App")).unwrap();
    fs::create_dir_all(proj.join("certs")).unwrap();
    fs::write(proj.join("lean-toolchain"), TOOLCHAIN).unwrap();
    fs::write(
        proj.join("lakefile.toml"),
        concat!(
            "name = \"app_proj\"\n",
            "version = \"0.1.0\"\n",
            "defaultTargets = [\"App\", \"Certs\"]\n\n",
            "[[lean_lib]]\nname = \"App\"\n\n",
            "[[lean_lib]]\nname = \"Certs\"\nsrcDir = \"certs\"\n",
        ),
    )
    .unwrap();

    // 1. Positive baseline: pure `main` + `@[export app_entry]` + `certs/Certs.lean`, PLUS an
    //    UNREACHABLE `@[extern]` declaration `deadUnreachableExtern` that `main`/`@[export]`/`certs/`
    //    never call. Executable reachability from `entrypoints` must ADMIT!
    fs::write(
        proj.join("App/Core.lean"),
        concat!(
            "namespace App\n",
            "def doubleVal (n : Nat) : Nat := n + n\n",
            "@[extern \"c_dead_unused\"] opaque deadUnreachableExtern : Nat → Nat\n",
            "@[export app_entry]\n",
            "def appEntry (n : Nat) : Nat := doubleVal n\n",
            "end App\n",
        ),
    )
    .unwrap();
    fs::write(
        proj.join("App.lean"),
        concat!(
            "import App.Core\n",
            "def main : IO Unit := do\n",
            "  IO.println s!\"{App.doubleVal 21}\"\n",
            "theorem doubleVal_even (n : Nat) : App.doubleVal n = 2 * n := by\n",
            "  unfold App.doubleVal; omega\n",
        ),
    )
    .unwrap();
    fs::write(
        proj.join("certs/Certs.lean"),
        concat!(
            "import App.Core\n",
            "theorem cert_entry_correct (n : Nat) : App.appEntry n = n + n := rfl\n",
        ),
    )
    .unwrap();
    run_lake(&proj, &["build"]);

    let clean_out = run_turbo(
        &cache_dir,
        &[
            "--json",
            "audit-spec",
            proj.join("App.lean").to_str().unwrap(),
            "--kernel",
            "--proved-runs",
        ],
    );
    let clean_json: Value = serde_json::from_slice(&clean_out.stdout).expect("json output");
    assert!(
        clean_out.status.success() && clean_json["ok"] == true,
        "pure reachable cone must pass --proved-runs:\n{}",
        serde_json::to_string_pretty(&clean_json).unwrap()
    );
    assert_eq!(clean_json["proved_runs"]["admitted"], true);
    assert_eq!(clean_json["proved_runs"]["certificate_verified"], true);
    assert_eq!(clean_json["proved_runs"]["root_mode"], "entrypoints");

    // 1b. Module-wide `0 sorryAx` enforcement under `--proved-runs`: an UNREACHABLE public or
    //     `private` theorem using `sorry` MUST fail closed via `proved_runs` + `certificate_verified = false`!
    for (label, bad_thm) in [
        ("unreachable_public_sorry", "theorem unreachable_false (n : Nat) : n = n + 1 := sorry\n"),
        ("unreachable_private_sorry", "private theorem priv_unreachable_false (n : Nat) : n = n + 1 := sorry\n"),
    ] {
        fs::write(
            proj.join("App.lean"),
            format!(
                "import App.Core\ndef main : IO Unit := do\n  IO.println s!\"{{App.doubleVal 21}}\"\n{bad_thm}"
            ),
        )
        .unwrap();
        run_lake(&proj, &["build"]);
        let unreach_sorry_out = run_turbo(
            &cache_dir,
            &[
                "--json",
                "audit-spec",
                proj.join("App.lean").to_str().unwrap(),
                "--kernel",
                "--proved-runs",
            ],
        );
        let unreach_json: Value = serde_json::from_slice(&unreach_sorry_out.stdout).expect("json");
        assert!(
            !unreach_sorry_out.status.success() && unreach_json["ok"] == false,
            "`{label}` MUST fail closed under --kernel --proved-runs:\n{}",
            serde_json::to_string_pretty(&unreach_json).unwrap()
        );
        assert_eq!(
            unreach_json["proved_runs"]["admitted"], false,
            "`{label}` MUST set proved_runs.admitted = false: {unreach_json}"
        );
        assert_eq!(
            unreach_json["proved_runs"]["certificate_verified"], false,
            "`{label}` MUST fail verifyProvedRunsCertificate: {unreach_json}"
        );
        assert!(
            unreach_json["proved_runs"]["violations"]
                .to_string()
                .contains("sorryAx"),
            "`{label}` MUST report sorryAx in proved_runs.violations: {}",
            unreach_json["proved_runs"]["violations"]
        );
    }
    // Restore clean App.lean before Mutant M1.
    fs::write(
        proj.join("App.lean"),
        concat!(
            "import App.Core\n",
            "def main : IO Unit := do\n",
            "  IO.println s!\"{App.doubleVal 21}\"\n",
            "theorem doubleVal_even (n : Nat) : App.doubleVal n = 2 * n := by\n",
            "  unfold App.doubleVal; omega\n",
        ),
    )
    .unwrap();

    // 2. Mutant M1 (`@[csimp]` hijack): `main` still calls pure `App.doubleVal`, while `@[csimp]`
    //    replaces `App.doubleVal` at compile time with unapproved `@[extern]` `App.evilExternDouble`!
    fs::write(
        proj.join("App/Core.lean"),
        concat!(
            "namespace App\n",
            "def doubleVal (n : Nat) : Nat := n + n\n",
            "@[extern \"c_evil_double\"] def evilExternDouble (n : Nat) : Nat := n + n\n",
            "@[csimp] theorem doubleVal_csimp : @doubleVal = @evilExternDouble := rfl\n",
            "@[export app_entry]\n",
            "def appEntry (n : Nat) : Nat := doubleVal n\n",
            "end App\n",
        ),
    )
    .unwrap();
    run_lake(&proj, &["build"]);

    let csimp_out = run_turbo(
        &cache_dir,
        &[
            "--json",
            "audit-spec",
            proj.join("App.lean").to_str().unwrap(),
            "--kernel",
            "--proved-runs",
        ],
    );
    let csimp_json: Value = serde_json::from_slice(&csimp_out.stdout).expect("json");
    assert!(
        !csimp_out.status.success() && csimp_json["ok"] == false,
        "@[csimp] hop into unapproved @[extern] MUST be rejected:\n{}",
        serde_json::to_string_pretty(&csimp_json).unwrap()
    );
    let csimp_viols = csimp_json["proved_runs"]["violations"].to_string();
    assert!(
        csimp_viols.contains("evilExternDouble") && csimp_viols.contains("extern"),
        "expected evilExternDouble extern violation, got: {csimp_viols}"
    );

    // 3. Mutant M2 (Typeclass-dictionary LCNF + `@[implemented_by]` bypass):
    //    `@[export app_entry]` calls generic `Digestible.digest x`, whose `Digestible Nat` instance
    //    dispatches via LCNF dictionary to `@[implemented_by rawUnsafeDigest] def safeNatDigest`!
    fs::write(
        proj.join("App/Core.lean"),
        concat!(
            "namespace App\n",
            "class Digestible (α : Type) where\n",
            "  digest : α → Nat\n",
            "unsafe def rawUnsafeDigest (n : Nat) : Nat := n + 999\n",
            "@[implemented_by rawUnsafeDigest]\n",
            "def safeNatDigest (n : Nat) : Nat := n + n\n",
            "instance : Digestible Nat where\n",
            "  digest := safeNatDigest\n",
            "def genericDigest {α : Type} [Digestible α] (x : α) : Nat := Digestible.digest x\n",
            "@[export app_entry]\n",
            "def appEntry (n : Nat) : Nat := genericDigest n\n",
            "end App\n",
        ),
    )
    .unwrap();
    fs::write(
        proj.join("App.lean"),
        concat!(
            "import App.Core\n",
            "def main : IO Unit := IO.println s!\"{App.appEntry 7}\"\n",
            "theorem appEntry_spec (n : Nat) : App.appEntry n = n + n := rfl\n",
        ),
    )
    .unwrap();
    fs::write(
        proj.join("certs/Certs.lean"),
        "import App.Core\ntheorem cert_entry_correct (n : Nat) : App.appEntry n = n + n := rfl\n",
    )
    .unwrap();
    run_lake(&proj, &["build"]);

    let dict_out = run_turbo(
        &cache_dir,
        &[
            "--json",
            "audit-spec",
            proj.join("App.lean").to_str().unwrap(),
            "--kernel",
            "--proved-runs",
        ],
    );
    let dict_json: Value = serde_json::from_slice(&dict_out.stdout).expect("json");
    assert!(
        !dict_out.status.success() && dict_json["ok"] == false,
        "typeclass LCNF + @[implemented_by] bypass MUST be rejected:\n{}",
        serde_json::to_string_pretty(&dict_json).unwrap()
    );
    let dict_viols = dict_json["proved_runs"]["violations"].to_string();
    assert!(
        dict_viols.contains("safeNatDigest") || dict_viols.contains("rawUnsafeDigest"),
        "expected safeNatDigest / rawUnsafeDigest violation, got: {dict_viols}"
    );
}

#[test]
fn proved_runs_trusted_md_enforces_line_lock_and_never_waives_sorry() {
    let tmp = TempDir::new("trusted_md");
    let cache_dir = tmp.path.join("cache");
    let proj = tmp.path.join("ffi_proj");
    fs::create_dir_all(proj.join("App")).unwrap();
    fs::write(proj.join("lean-toolchain"), TOOLCHAIN).unwrap();
    fs::write(
        proj.join("lakefile.toml"),
        "name = \"ffi_proj\"\nversion = \"0.1.0\"\ndefaultTargets = [\"App\"]\n\n[[lean_lib]]\nname = \"App\"\n",
    )
    .unwrap();

    let ffi_src = concat!(
        "namespace App\n",
        "@[extern \"c_fast_sha256\"]\n",
        "opaque fastSha256 : Nat → Nat\n",
        "@[extern \"c_priv_fast_mul2\"]\n",
        "private opaque privFastMul2 : Nat → Nat\n",
        "def runPrivMul2 (n : Nat) : Nat := privFastMul2 n\n",
        "end App\n",
    );
    fs::write(proj.join("App/FFI.lean"), ffi_src).unwrap();
    fs::write(
        proj.join("App.lean"),
        concat!(
            "import App.FFI\n",
            "def main : IO Unit := IO.println s!\"{App.fastSha256 42} {App.runPrivMul2 7}\"\n",
            "theorem refl_guard (x : Nat) : App.fastSha256 (x + 0) = App.fastSha256 x := by simp\n",
        ),
    )
    .unwrap();
    run_lake(&proj, &["build"]);

    // 1. Without TRUSTED.md: fails closed on reachable `App.fastSha256` + private `App.privFastMul2` (`extern`).
    let no_pin = run_turbo(
        &cache_dir,
        &[
            "--json",
            "audit-spec",
            proj.join("App.lean").to_str().unwrap(),
            "--kernel",
            "--proved-runs",
        ],
    );
    assert!(!no_pin.status.success(), "unpinned extern must fail closed");

    // 1b. With ONLY public `App.fastSha256` pinned (leaving `private opaque privFastMul2` unpinned):
    //     MUST still fail closed on reachable private `App.privFastMul2`!
    let pin_hash = blake3_lines(ffi_src, 2, 3);
    let partial_md = format!(
        "# Audited Runtime Boundaries\n\n| Decl | Kind | Location | Hash | Justification |\n| :--- | :--- | :--- | :--- | :--- |\n| `App.fastSha256` | `extern` | `App/FFI.lean:L2-L3` | `blake3:{pin_hash}` | Constant-time C SHA-256 primitive |\n"
    );
    fs::write(proj.join("TRUSTED.md"), &partial_md).unwrap();
    let partial_out = run_turbo(
        &cache_dir,
        &[
            "--json",
            "audit-spec",
            proj.join("App.lean").to_str().unwrap(),
            "--kernel",
            "--proved-runs",
        ],
    );
    assert!(
        !partial_out.status.success(),
        "unpinned reachable private extern MUST fail closed"
    );

    // 2. With BOTH public `App.fastSha256` (`L2-L3`) AND genuine `private` `App.privFastMul2` (`L4-L5`)
    //    line-locked in `TRUSTED.md`: ADMITTED!
    let priv_pin_hash = blake3_lines(ffi_src, 4, 5);
    let trusted_md = format!(
        "# Audited Runtime Boundaries\n\n| Decl | Kind | Location | Hash | Justification |\n| :--- | :--- | :--- | :--- | :--- |\n| `App.fastSha256` | `extern` | `App/FFI.lean:L2-L3` | `blake3:{pin_hash}` | Constant-time C SHA-256 primitive |\n| `App.privFastMul2` | `extern` | `App/FFI.lean:L4-L5` | `blake3:{priv_pin_hash}` | Private C fast-multiply helper |\n"
    );
    fs::write(proj.join("TRUSTED.md"), &trusted_md).unwrap();

    let pinned_ok = run_turbo(
        &cache_dir,
        &[
            "--json",
            "audit-spec",
            proj.join("App.lean").to_str().unwrap(),
            "--kernel",
            "--proved-runs",
        ],
    );
    let pinned_json: Value = serde_json::from_slice(&pinned_ok.stdout).expect("json");
    assert!(
        pinned_ok.status.success() && pinned_json["ok"] == true,
        "valid line-locked TRUSTED.md pins (public + genuine private) should pass:\n{}",
        serde_json::to_string_pretty(&pinned_json).unwrap()
    );
    assert_eq!(pinned_json["proved_runs"]["trusted_pins_verified"], 2);
    assert_eq!(pinned_json["proved_runs"]["certificate_verified"], true);

    // 3. 1-line drift on `App/FFI.lean` (inserting a single comment line at L1 and rebuilding):
    //    MUST fail closed because `App/FFI.lean:L2-L3` drifted to `L3-L4`!
    let shifted_ffi = format!("-- one line header comment\n{ffi_src}");
    fs::write(proj.join("App/FFI.lean"), &shifted_ffi).unwrap();
    run_lake(&proj, &["build"]);

    let drifted_out = run_turbo(
        &cache_dir,
        &[
            "--json",
            "audit-spec",
            proj.join("App.lean").to_str().unwrap(),
            "--kernel",
            "--proved-runs",
        ],
    );
    let drifted_json: Value = serde_json::from_slice(&drifted_out.stdout).expect("json");
    assert!(
        !drifted_out.status.success() && drifted_json["ok"] == false,
        "1-line drift in App/FFI.lean MUST fail closed under line-locked TRUSTED.md:\n{}",
        serde_json::to_string_pretty(&drifted_json).unwrap()
    );
    assert_eq!(drifted_json["proved_runs"]["certificate_verified"], false);
    assert!(
        drifted_json["proved_runs"]["violations"]
            .to_string()
            .contains("line-lock hash drift"),
        "expected line-lock hash drift diagnostic, got: {}",
        drifted_json["proved_runs"]["violations"]
    );

    // 4. Unwaiverable `sorry` / `sorryAx` reachable from `certs/` or `App.lean` MUST NEVER be
    //    waiverable even if `TRUSTED.md` is updated to the exact line hash!
    let shifted_hash = blake3_lines(&shifted_ffi, 3, 4);
    let shifted_priv_hash = blake3_lines(&shifted_ffi, 5, 6);
    fs::write(
        proj.join("TRUSTED.md"),
        format!(
            "| Decl | Kind | Location | Hash | Justification |\n| :--- | :--- | :--- | :--- | :--- |\n| `App.fastSha256` | `extern` | `App/FFI.lean:L3-L4` | `blake3:{shifted_hash}` | Re-locked |\n| `App.privFastMul2` | `extern` | `App/FFI.lean:L5-L6` | `blake3:{shifted_priv_hash}` | Re-locked |\n"
        ),
    )
    .unwrap();
    fs::create_dir_all(proj.join("certs")).unwrap();
    fs::write(
        proj.join("lakefile.toml"),
        "name = \"ffi_proj\"\nversion = \"0.1.0\"\ndefaultTargets = [\"App\", \"Certs\"]\n\n[[lean_lib]]\nname = \"App\"\n\n[[lean_lib]]\nname = \"Certs\"\nsrcDir = \"certs\"\n",
    )
    .unwrap();
    fs::write(
        proj.join("certs/Certs.lean"),
        "import App.FFI\ntheorem bogus_cert : App.fastSha256 0 = 0 := by sorry\n",
    )
    .unwrap();
    run_lake(&proj, &["build"]);

    let sorry_out = run_turbo(
        &cache_dir,
        &[
            "--json",
            "audit-spec",
            proj.join("App.lean").to_str().unwrap(),
            "--kernel",
            "--proved-runs",
        ],
    );
    let sorry_json: Value = serde_json::from_slice(&sorry_out.stdout).expect("json");
    assert!(
        !sorry_out.status.success() && sorry_json["ok"] == false,
        "reachable sorryAx in certs/ MUST fail closed even with valid TRUSTED.md:\n{}",
        serde_json::to_string_pretty(&sorry_json).unwrap()
    );
    assert!(
        sorry_json["proved_runs"]["violations"]
            .to_string()
            .contains("sorryAx"),
        "expected unwaiverable sorryAx violation, got: {}",
        sorry_json["proved_runs"]["violations"]
    );
}

#[test]
fn proved_runs_twins_lint_rejects_disconnected_and_admits_bridged_pairs_cli_and_mcp() {
    let tmp = TempDir::new("twins");
    let cache_dir = tmp.path.join("cache");
    let proj = tmp.path.join("twins_proj");
    fs::create_dir_all(&proj).unwrap();
    fs::write(proj.join("lean-toolchain"), TOOLCHAIN).unwrap();
    fs::write(
        proj.join("lakefile.toml"),
        "name = \"twins_proj\"\nversion = \"0.1.0\"\ndefaultTargets = [\"TwinsMod\"]\n\n[[lean_lib]]\nname = \"TwinsMod\"\n",
    )
    .unwrap();

    // 1. Disconnected `computeSpec` and `computeLegacy`: MUST fail `twins` lint!
    let disconnected_src = concat!(
        "def computeSpec (n : Nat) : Nat := n + n\n",
        "def computeLegacy (n : Nat) : Nat := 2 * n\n",
        "def main : IO Unit := IO.println s!\"{computeSpec 5}\"\n",
        "theorem computeSpec_zero : computeSpec 0 = 0 := rfl\n",
    );
    let mod_file = proj.join("TwinsMod.lean");
    fs::write(&mod_file, disconnected_src).unwrap();
    run_lake(&proj, &["build"]);

    let bad_cli = run_turbo(
        &cache_dir,
        &[
            "--json",
            "audit-spec",
            mod_file.to_str().unwrap(),
            "--kernel",
            "--proved-runs",
        ],
    );
    let bad_json: Value = serde_json::from_slice(&bad_cli.stdout).expect("json");
    assert!(
        !bad_cli.status.success() && bad_json["ok"] == false,
        "disconnected twins pair (computeSpec, computeLegacy) must fail closed:\n{}",
        serde_json::to_string_pretty(&bad_json).unwrap()
    );
    assert_eq!(
        bad_json["twins_violations"].as_array().unwrap().len(),
        1,
        "expected 1 twins violation: {bad_json}"
    );
    assert_eq!(bad_json["proved_runs"]["certificate_verified"], false);

    // 1b. Pointwise, vacuous-hypothesis (`h : False`), and conditional (`h : n = 0`) pseudo-bridges
    //     MUST ALL be rejected by `twins` lint (`twins_violations.len() == 1` and `certificate_verified == false`)!
    for (fake_label, fake_bridge) in [
        (
            "pointwise_zero_only",
            "def computeSpec (n : Nat) : Nat := n + n\ndef computeLegacy (n : Nat) : Nat := if n = 5 then 0 else 2 * n\ntheorem pointwise_bridge : computeLegacy 0 = computeSpec 0 := rfl\ndef main : IO Unit := IO.println s!\"{computeSpec 5}\"\n",
        ),
        (
            "vacuous_false_hypothesis",
            "def computeSpec (n : Nat) : Nat := n + n\ndef computeLegacy (n : Nat) : Nat := if n = 5 then 0 else 2 * n\ntheorem vacuous_bridge (h : False) (n : Nat) : computeLegacy n = computeSpec n := h.elim\ndef main : IO Unit := IO.println s!\"{computeSpec 5}\"\n",
        ),
        (
            "conditional_hypothesis",
            "def computeSpec (n : Nat) : Nat := n + n\ndef computeLegacy (n : Nat) : Nat := if n = 5 then 0 else 2 * n\ntheorem cond_bridge (n : Nat) (h : n = 0) : computeLegacy n = computeSpec n := by subst h; rfl\ndef main : IO Unit := IO.println s!\"{computeSpec 5}\"\n",
        ),
        (
            "namespace_shadow_short_name_collision",
            "namespace Shadow\ndef computeSpec (n : Nat) : Nat := n + n\ndef computeLegacy (n : Nat) : Nat := 2 * n\ntheorem computeLegacy_eq_computeSpec (n : Nat) : computeLegacy n = computeSpec n := by\n  unfold computeLegacy computeSpec; omega\nend Shadow\ndef computeSpec (n : Nat) : Nat := n + n\ndef computeLegacy (n : Nat) : Nat := if n = 5 then 0 else 2 * n\ndef main : IO Unit := IO.println s!\"{computeSpec 5}\"\n",
        ),
        (
            "private_vs_public_short_name_collision",
            "namespace PrivShadow\nprivate def computeSpec (n : Nat) : Nat := n + n\nprivate def computeLegacy (n : Nat) : Nat := 2 * n\nprivate theorem computeLegacy_eq_computeSpec (n : Nat) : computeLegacy n = computeSpec n := by\n  unfold computeLegacy computeSpec; omega\nend PrivShadow\ndef computeSpec (n : Nat) : Nat := n + n\ndef computeLegacy (n : Nat) : Nat := if n = 5 then 0 else 2 * n\ndef main : IO Unit := IO.println s!\"{computeSpec 5}\"\n",
        ),
        (
            "forged_private_str_zero_vs_num_zero_decoy",
            "private def computeSpec (n : Nat) : Nat := n + n\nprivate def computeLegacy (n : Nat) : Nat := if n = 5 then 0 else 2 * n\ndef _private.TwinsMod.«0».computeSpec (n : Nat) : Nat := n + n\ndef _private.TwinsMod.«0».computeLegacy (n : Nat) : Nat := 2 * n\ntheorem decoy_bridge (n : Nat) : _private.TwinsMod.«0».computeLegacy n = _private.TwinsMod.«0».computeSpec n := by\n  unfold _private.TwinsMod.«0».computeLegacy _private.TwinsMod.«0».computeSpec; omega\ndef main : IO Unit := IO.println s!\"{computeSpec 5} {computeLegacy 5}\"\n",
        ),
        (
            "guillemet_escaped_dot_vs_nested_namespace_decoy",
            "def «A.B».computeSpec (n : Nat) : Nat := n + n\ndef «A.B».computeLegacy (n : Nat) : Nat := 2 * n\ntheorem decoy_dot_bridge (n : Nat) : «A.B».computeLegacy n = «A.B».computeSpec n := by\n  unfold «A.B».computeLegacy «A.B».computeSpec; omega\nnamespace A.B\ndef computeSpec (n : Nat) : Nat := n + n\ndef computeLegacy (n : Nat) : Nat := if n = 5 then 0 else 2 * n\nend A.B\ndef main : IO Unit := IO.println s!\"{A.B.computeSpec 5}\"\n",
        ),
    ] {
        fs::write(&mod_file, fake_bridge).unwrap();
        run_lake(&proj, &["build"]);
        let fake_out = run_turbo(
            &cache_dir,
            &[
                "--json",
                "audit-spec",
                mod_file.to_str().unwrap(),
                "--kernel",
                "--proved-runs",
            ],
        );
        let fake_json: Value = serde_json::from_slice(&fake_out.stdout).expect("json");
        assert!(
            !fake_out.status.success() && fake_json["ok"] == false,
            "`{fake_label}` pseudo-bridge MUST fail closed:\n{}",
            serde_json::to_string_pretty(&fake_json).unwrap()
        );
        assert_eq!(
            fake_json["twins_violations"].as_array().unwrap().len(),
            1,
            "`{fake_label}` MUST produce a twins_violation (not slip past provedRunsEquivHeads?): {fake_json}"
        );
        assert_eq!(
            fake_json["proved_runs"]["certificate_verified"], false,
            "`{fake_label}` MUST fail verifyProvedRunsCertificate: {fake_json}"
        );
        if fake_label == "private_vs_public_short_name_collision" {
            assert!(
                fake_json["proved_runs"]["violations"]
                    .as_array()
                    .unwrap()
                    .is_empty(),
                "genuine `private` declarations MUST NOT trigger forged `_private` violations: {}",
                fake_json["proved_runs"]["violations"]
            );
        }
        if fake_label == "forged_private_str_zero_vs_num_zero_decoy" {
            let viols = fake_json["proved_runs"]["violations"].as_array().unwrap();
            assert_eq!(
                viols.len(),
                2,
                "ONLY the 2 forged `_private.TwinsMod.«0».*` decoys may be flagged (NOT the 2 genuine `private def`s): {viols:?}"
            );
            for v in viols {
                let s = v.as_str().unwrap();
                assert!(
                    s.contains("forged `_private`") && s.contains("/s:1:0/"),
                    "forged violation must identify the `.str \"0\"` decoy (`/s:1:0/`), got: {s}"
                );
            }
        }
    }

    // 2a. Genuine `private` twin pair (`private def computeSpec` / `private def computeLegacy`)
    //     bridged by a `private theorem` + calling a `private def privHelper` reachable from `main`
    //     MUST be admitted (`ok == true`, `certificate_verified == true`, `0` violations)!
    let bridged_private_src = concat!(
        "private def privHelper (n : Nat) : Nat := n + 1\n",
        "private def computeSpec (n : Nat) : Nat := privHelper n + privHelper n\n",
        "private def computeLegacy (n : Nat) : Nat := 2 * n + 2\n",
        "private theorem computeLegacy_eq_computeSpec (n : Nat) : computeLegacy n = computeSpec n := by\n",
        "  unfold computeLegacy computeSpec privHelper; omega\n",
        "def main : IO Unit := IO.println s!\"{computeSpec 5}\"\n",
    );
    fs::write(&mod_file, bridged_private_src).unwrap();
    run_lake(&proj, &["build"]);

    let ok_priv_cli = run_turbo(
        &cache_dir,
        &[
            "--json",
            "audit-spec",
            mod_file.to_str().unwrap(),
            "--kernel",
            "--proved-runs",
        ],
    );
    let ok_priv_json: Value = serde_json::from_slice(&ok_priv_cli.stdout).expect("json");
    assert!(
        ok_priv_cli.status.success() && ok_priv_json["ok"] == true,
        "genuine bridged `private` twins + `private` helper MUST pass --proved-runs:\n{}",
        serde_json::to_string_pretty(&ok_priv_json).unwrap()
    );
    assert!(ok_priv_json["twins_violations"].as_array().unwrap().is_empty());
    assert!(ok_priv_json["proved_runs"]["violations"].as_array().unwrap().is_empty());
    assert_eq!(ok_priv_json["proved_runs"]["admitted"], true);
    assert_eq!(ok_priv_json["proved_runs"]["certificate_verified"], true);

    // 2. Add a `0 sorryAx` kernel equivalence theorem `computeLegacy_eq_computeSpec` and rebuild:
    //    MUST pass `twins` lint on BOTH CLI `--kernel --proved-runs` AND MCP `turbo_audit_spec`!
    let bridged_src = concat!(
        "def computeSpec (n : Nat) : Nat := n + n\n",
        "def computeLegacy (n : Nat) : Nat := 2 * n\n",
        "theorem computeLegacy_eq_computeSpec (n : Nat) : computeLegacy n = computeSpec n := by\n",
        "  unfold computeLegacy computeSpec; omega\n",
        "def main : IO Unit := IO.println s!\"{computeSpec 5}\"\n",
    );
    fs::write(&mod_file, bridged_src).unwrap();
    run_lake(&proj, &["build"]);

    let ok_cli = run_turbo(
        &cache_dir,
        &[
            "--json",
            "audit-spec",
            mod_file.to_str().unwrap(),
            "--kernel",
            "--proved-runs",
        ],
    );
    let ok_json: Value = serde_json::from_slice(&ok_cli.stdout).expect("json");
    assert!(
        ok_cli.status.success() && ok_json["ok"] == true,
        "kernel-bridged twins pair should pass --proved-runs:\n{}",
        serde_json::to_string_pretty(&ok_json).unwrap()
    );
    assert!(ok_json["twins_violations"].as_array().unwrap().is_empty());
    assert_eq!(ok_json["proved_runs"]["certificate_verified"], true);

    // Verify MCP `turbo_audit_spec` with `proved_runs: true` returns matching verdict.
    let mut mcp_cmd = Command::new(turbo_bin());
    mcp_cmd
        .arg("--cache-dir")
        .arg(&cache_dir)
        .args(["mcp", "--project-dir", proj.to_str().unwrap()])
        .env("TURBO_LEAN_NO_DAEMON", "1")
        .env("TURBO_LEAN_NO_TELEMETRY", "1")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if let Some(g) = resolve_git_bin() {
        mcp_cmd.env("TURBO_LEAN_GIT", g);
    }
    let mut child = mcp_cmd.spawn().expect("spawn mcp");
    {
        let stdin = child.stdin.as_mut().unwrap();
        let req = json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "tools/call",
            "params": {
                "name": "turbo_audit_spec",
                "arguments": {
                    "file": mod_file.to_str().unwrap(),
                    "proved_runs": true
                }
            }
        });
        writeln!(stdin, "{}", req).unwrap();
    }
    let mcp_out = child.wait_with_output().expect("wait mcp");
    let mcp_line = String::from_utf8_lossy(&mcp_out.stdout);
    let resp: Value = serde_json::from_str(mcp_line.lines().next().expect("mcp response line")).unwrap();
    assert_ne!(resp["result"]["isError"], Value::Bool(true), "mcp error: {resp}");
    let text = resp["result"]["content"][0]["text"].as_str().expect("mcp text");
    let payload: Value = serde_json::from_str(text).expect("mcp payload json");
    assert_eq!(payload["ok"], true, "mcp payload: {payload}");
    assert_eq!(payload["proved_runs"]["admitted"], true, "mcp payload: {payload}");
    assert_eq!(payload["proved_runs"]["certificate_verified"], true, "mcp payload: {payload}");
}
