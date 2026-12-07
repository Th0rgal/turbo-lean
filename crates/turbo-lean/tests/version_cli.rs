//! `--version` names the git commit the binary was built from.
use std::process::Command;

fn git(args: &[&str]) -> String {
    let out = Command::new("git")
        .args(args)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .output()
        .expect("git");
    assert!(out.status.success(), "git {args:?} failed");
    String::from_utf8(out.stdout).unwrap().trim().to_string()
}

#[test]
fn version_names_build_commit() {
    let out = Command::new(env!("CARGO_BIN_EXE_turbo-lean"))
        .arg("--version")
        .output()
        .expect("run turbo-lean --version");
    assert!(out.status.success());
    let line = String::from_utf8(out.stdout).unwrap();
    let rev = git(&["rev-parse", "--short=8", "HEAD"]);
    let prefix = format!("turbo-lean {} ({rev}", env!("CARGO_PKG_VERSION"));
    assert!(
        line.trim() == format!("{prefix})") || line.trim() == format!("{prefix}-dirty)"),
        "`{}` should be `{prefix}[-dirty])`",
        line.trim()
    );
}
