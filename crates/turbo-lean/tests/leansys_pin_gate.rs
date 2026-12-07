//! Tests for the build-time `lean-sys` pin drift gate
//! (`build_support/leansys_pin.rs`, shared with `build.rs` via `#[path]`).
//!
//! Every fixture is a temp-dir copy shaped like `lean/`; the repository's own
//! `lean/lakefile.lean` and `lean/lake-manifest.json` are never mutated. The
//! final test runs the gate against the real `lean/` directory as a self-test.

#[path = "../build_support/leansys_pin.rs"]
mod leansys_pin;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

/// Two syntactically valid, distinct full revisions for planted-drift fixtures.
const PIN_A: &str = "0123456789abcdef0123456789abcdef01234567";
const PIN_B: &str = "fedcba9876543210fedcba9876543210fedcba98";

struct Fixture(PathBuf);

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn fixture(name: &str) -> Fixture {
    let dir = std::env::temp_dir().join(format!(
        "turbo-leansys-pin-{name}-{}-{}",
        std::process::id(),
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    fs::create_dir_all(&dir).unwrap();
    Fixture(dir)
}

fn write_lakefile(dir: &Path, rev: &str) {
    fs::write(
        dir.join("lakefile.lean"),
        format!(
            "import Lake\nopen Lake DSL\n\npackage «turbo-lean-proofs»\n\n\
             require «lean-sys» from git\n  \
             \"https://github.com/Th0rgal/lean-sys.git\" @ \"{rev}\"\n"
        ),
    )
    .unwrap();
}

fn write_manifest(dir: &Path, rev: &str) {
    fs::write(
        dir.join("lake-manifest.json"),
        format!(
            "{{\"version\": \"1.3.0\",\n \"packagesDir\": \".lake/packages\",\n \
             \"packages\":\n [{{\"url\": \"https://github.com/Th0rgal/lean-sys.git\",\n   \
             \"type\": \"git\",\n   \"rev\": \"{rev}\",\n   \"name\": \"«lean-sys»\",\n   \
             \"inputRev\": \"{rev}\"}}],\n \"name\": \"«turbo-lean-proofs»\"}}\n"
        ),
    )
    .unwrap();
}

#[test]
fn matching_pins_pass_and_return_the_pin() {
    let f = fixture("green");
    write_lakefile(&f.0, PIN_A);
    write_manifest(&f.0, PIN_A);
    assert_eq!(
        leansys_pin::enforce_lean_sys_pin(&f.0),
        Ok(PIN_A.to_string())
    );
}

#[test]
fn manifest_rev_drift_fails_naming_both_revisions() {
    let f = fixture("manifest-drift");
    write_lakefile(&f.0, PIN_A);
    write_manifest(&f.0, PIN_B);
    let err = leansys_pin::enforce_lean_sys_pin(&f.0).unwrap_err();
    assert!(
        err.contains(PIN_A),
        "error must name the lakefile rev: {err}"
    );
    assert!(
        err.contains(PIN_B),
        "error must name the manifest rev: {err}"
    );
    assert!(
        err.contains("lake update lean-sys"),
        "error must name the hand-fix: {err}"
    );
}

#[test]
fn lakefile_rev_drift_fails_naming_both_revisions() {
    let f = fixture("lakefile-drift");
    write_lakefile(&f.0, PIN_B);
    write_manifest(&f.0, PIN_A);
    let err = leansys_pin::enforce_lean_sys_pin(&f.0).unwrap_err();
    assert!(
        err.contains(PIN_B),
        "error must name the lakefile rev: {err}"
    );
    assert!(
        err.contains(PIN_A),
        "error must name the manifest rev: {err}"
    );
    assert!(
        err.contains("lake update lean-sys"),
        "error must name the hand-fix: {err}"
    );
}

#[test]
fn missing_manifest_entry_fails_loud() {
    let f = fixture("no-entry");
    write_lakefile(&f.0, PIN_A);
    fs::write(f.0.join("lake-manifest.json"), "{\"packages\": []}\n").unwrap();
    let err = leansys_pin::enforce_lean_sys_pin(&f.0).unwrap_err();
    assert!(
        err.contains("lean-sys"),
        "error must name the missing package: {err}"
    );
}

#[test]
fn unpinned_require_fails_loud() {
    let f = fixture("unpinned");
    fs::write(
        f.0.join("lakefile.lean"),
        "require «lean-sys» from git\n  \"https://github.com/Th0rgal/lean-sys.git\"\n",
    )
    .unwrap();
    write_manifest(&f.0, PIN_A);
    let err = leansys_pin::enforce_lean_sys_pin(&f.0).unwrap_err();
    assert!(
        err.contains("without an `@"),
        "error must name the missing `@ \"<rev>\"` pin: {err}"
    );
}

#[test]
fn non_full_rev_pin_fails_loud() {
    let f = fixture("branch-pin");
    write_lakefile(&f.0, "main");
    write_manifest(&f.0, PIN_A);
    let err = leansys_pin::enforce_lean_sys_pin(&f.0).unwrap_err();
    assert!(
        err.contains("40-hex"),
        "a branch-name pin must be refused as not a full revision: {err}"
    );
    assert!(err.contains("main"), "error must name the found pin: {err}");
}

#[test]
fn checked_out_head_match_passes_and_drift_fails_naming_both() {
    let git_ok = Command::new("git")
        .arg("--version")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false);
    if !git_ok {
        eprintln!("skipping: no usable `git` on PATH");
        return;
    }
    let f = fixture("head");
    let pkg = f.0.join(".lake/packages/lean-sys");
    fs::create_dir_all(&pkg).unwrap();
    let git = |args: &[&str]| -> String {
        let out = Command::new("git")
            .arg("-C")
            .arg(&pkg)
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env("GIT_AUTHOR_NAME", "turbo-lean fixture")
            .env("GIT_AUTHOR_EMAIL", "fixture@invalid")
            .env("GIT_COMMITTER_NAME", "turbo-lean fixture")
            .env("GIT_COMMITTER_EMAIL", "fixture@invalid")
            .args(args)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "git {args:?} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).trim().to_string()
    };
    git(&["init", "--quiet", "-b", "main"]);
    git(&["commit", "--quiet", "--allow-empty", "-m", "fixture"]);
    let head = git(&["rev-parse", "HEAD"]);

    // Checkout at the pin: green, and the pin round-trips.
    write_lakefile(&f.0, &head);
    write_manifest(&f.0, &head);
    assert_eq!(leansys_pin::enforce_lean_sys_pin(&f.0), Ok(head.clone()));

    // Lakefile and manifest agree with each other but not with the checkout.
    write_lakefile(&f.0, PIN_A);
    write_manifest(&f.0, PIN_A);
    let err = leansys_pin::enforce_lean_sys_pin(&f.0).unwrap_err();
    assert!(err.contains(PIN_A), "error must name the pinned rev: {err}");
    assert!(
        err.contains(&head),
        "error must name the checked-out rev: {err}"
    );
}

#[test]
fn repo_lean_dir_passes_the_gate() {
    let lean_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let rev = leansys_pin::enforce_lean_sys_pin(&lean_dir)
        .expect("the repository's own lean/ must pass its pin gate");
    assert_eq!(rev.len(), 40, "the enforced pin is a full revision: {rev}");
}
