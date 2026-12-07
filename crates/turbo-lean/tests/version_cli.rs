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

#[test]
fn build_rs_updates_version_after_git_gc_and_new_commit_without_endless_reruns() {
    let build_rs =
        std::fs::read_to_string(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("build.rs"))
            .expect("read crates/turbo-lean/build.rs");
    let start = build_rs
        .find("fn git_out(")
        .expect("locate fn git_out in build.rs");
    let end = build_rs[start..]
        .find("\nfn main()")
        .map(|i| start + i)
        .expect("locate fn main in build.rs");
    let helper_snippet = &build_rs[start..end];

    struct TempDir(PathBuf);
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let tmp = TempDir(std::env::temp_dir().join(format!(
        "turbo_lean_version_cli_{}_{}",
        std::process::id(),
        nanos
    )));
    let proj = tmp.0.join("probe");
    std::fs::create_dir_all(proj.join("src")).unwrap();
    std::fs::write(
        proj.join("Cargo.toml"),
        "[package]\nname = \"probe\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    std::fs::write(
        proj.join("build.rs"),
        format!(
            "use std::env;\nuse std::path::{{Path, PathBuf}};\nuse std::process::Command;\n\n{helper_snippet}\n\nfn main() {{\n    let root = PathBuf::from(env::var(\"CARGO_MANIFEST_DIR\").unwrap());\n    emit_version_with_git_rev(&root);\n    println!(\"cargo:rerun-if-changed=src/main.rs\");\n}}\n"
        ),
    )
    .unwrap();
    std::fs::write(
        proj.join("src/main.rs"),
        "fn main() { println!(\"{}\", env!(\"TURBO_LEAN_VERSION\")); }\n",
    )
    .unwrap();

    let run_git = |args: &[&str]| -> String {
        let mut cmd = Command::new("git");
        cmd.args(args)
            .current_dir(&proj)
            .env("GIT_AUTHOR_NAME", "Test")
            .env("GIT_AUTHOR_EMAIL", "test@example.com")
            .env("GIT_COMMITTER_NAME", "Test")
            .env("GIT_COMMITTER_EMAIL", "test@example.com")
            .env("GIT_CONFIG_NOSYSTEM", "1");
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
        let out = cmd.output().expect("spawn git");
        assert!(
            out.status.success(),
            "git {:?} failed: {}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8(out.stdout).unwrap().trim().to_string()
    };

    run_git(&["init"]);
    run_git(&["checkout", "-b", "feat/nested/branch"]);
    run_git(&["add", "."]);
    run_git(&["-c", "commit.gpgsign=false", "commit", "-m", "c1"]);
    let rev1 = run_git(&["rev-parse", "--short=8", "HEAD"]);

    let cargo_bin = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
    let probe_target_dir = proj.join("target");
    let run_probe = || -> (String, String) {
        let out = Command::new(&cargo_bin)
            .args(["run", "-v", "--color", "never"])
            .current_dir(&proj)
            .env("CARGO_TARGET_DIR", &probe_target_dir)
            .env("CARGO_TERM_COLOR", "never")
            .env_remove("TURBO_LEAN_GIT_REV")
            .output()
            .expect("run cargo probe");
        assert!(
            out.status.success(),
            "cargo run failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        (
            String::from_utf8(out.stdout).unwrap().trim().to_string(),
            String::from_utf8_lossy(&out.stderr).to_string(),
        )
    };

    let (v1, _) = run_probe();
    assert_eq!(v1, format!("0.1.0 ({rev1})"));

    // Pack branch ref so loose `.git/refs/heads/feat/nested/branch` disappears.
    run_git(&["pack-refs", "--all", "--prune"]);
    assert!(
        !proj.join(".git/refs/heads/feat/nested/branch").exists(),
        "loose branch ref should be pruned after pack-refs"
    );

    // First build after pack-refs switches watch to nearest existing ancestor; second must be Fresh.
    let (v1_after_gc, _) = run_probe();
    assert_eq!(v1_after_gc, format!("0.1.0 ({rev1})"));
    let (v1_fresh, stderr_fresh) = run_probe();
    assert_eq!(v1_fresh, format!("0.1.0 ({rev1})"));
    assert!(
        stderr_fresh.contains("Fresh probe"),
        "expected Fresh probe after pack-refs, got stderr:\n{stderr_fresh}"
    );

    // Ensure filesystem mtime tick before creating the new loose ref on commit.
    std::thread::sleep(std::time::Duration::from_millis(1100));
    run_git(&[
        "-c",
        "commit.gpgsign=false",
        "commit",
        "--allow-empty",
        "-m",
        "c2",
    ]);
    let rev2 = run_git(&["rev-parse", "--short=8", "HEAD"]);
    assert_ne!(rev1, rev2);

    let (v2, _) = run_probe();
    assert_eq!(
        v2,
        format!("0.1.0 ({rev2})"),
        "version must update after commit following pack-refs"
    );
    let (v2_fresh, stderr_fresh2) = run_probe();
    assert_eq!(v2_fresh, format!("0.1.0 ({rev2})"));
    assert!(
        stderr_fresh2.contains("Fresh probe"),
        "expected Fresh probe on subsequent build, got stderr:\n{stderr_fresh2}"
    );
}
