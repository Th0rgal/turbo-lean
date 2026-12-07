//! `--version` names the git commit the binary was built from (or `(unknown)` outside a git checkout).
use std::path::{Path, PathBuf};
use std::process::Command;

fn repo_root() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest_dir
        .parent()
        .and_then(|p| p.parent())
        .unwrap_or(&manifest_dir)
        .to_path_buf()
}

fn git_out(root: &Path, args: &[&str]) -> Option<String> {
    let mut cmd = Command::new("git");
    cmd.arg("--no-optional-locks").args(args).current_dir(root);
    for k in [
        "GIT_DIR",
        "GIT_WORK_TREE",
        "GIT_INDEX_FILE",
        "GIT_COMMON_DIR",
        "GIT_OBJECT_DIRECTORY",
        "GIT_ALTERNATE_OBJECT_DIRECTORIES",
    ] {
        cmd.env_remove(k);
    }
    if let Some(parent) = root.parent() {
        cmd.env("GIT_CEILING_DIRECTORIES", parent);
    }
    let out = cmd.output().ok()?;
    out.status
        .success()
        .then(|| String::from_utf8_lossy(&out.stdout).trim().to_string())
}

fn own_git_short_rev() -> Option<String> {
    let root = repo_root();
    let expected = root.canonicalize().ok()?;
    let top = git_out(&root, &["rev-parse", "--show-toplevel"])?;
    if Path::new(&top).canonicalize().ok().as_ref() != Some(&expected) {
        return None;
    }
    git_out(&root, &["rev-parse", "--short=8", "HEAD"]).filter(|s| !s.is_empty())
}

#[test]
fn version_names_build_commit() {
    let out = Command::new(env!("CARGO_BIN_EXE_turbo-lean"))
        .arg("--version")
        .output()
        .expect("run turbo-lean --version");
    assert!(out.status.success());
    let line = String::from_utf8(out.stdout).unwrap();
    let trimmed = line.trim();
    let pkg = env!("CARGO_PKG_VERSION");
    if let Ok(ov) = std::env::var("TURBO_LEAN_GIT_REV") {
        let ov = ov.trim();
        if !ov.is_empty() {
            assert_eq!(trimmed, format!("turbo-lean {pkg} ({ov})"));
            return;
        }
    }
    match own_git_short_rev() {
        Some(rev) => {
            let prefix = format!("turbo-lean {pkg} ({rev}");
            assert!(
                trimmed == format!("{prefix})") || trimmed == format!("{prefix}-dirty)"),
                "`{trimmed}` should be `{prefix}[-dirty])`"
            );
        }
        None => {
            assert_eq!(
                trimmed,
                format!("turbo-lean {pkg} (unknown)"),
                "non-git build should report `(unknown)`"
            );
        }
    }
}
