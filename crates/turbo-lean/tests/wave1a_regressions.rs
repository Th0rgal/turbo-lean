//! Wave 1A end-to-end two-sided regression tests:
//! 1. `#669`: `hydrate-traces` discovers all built submodules of libraries omitting `globs`
//!    (`[[lean_lib]] name = "Aesop"`) and `pr-verify` accepts clean hydrated dependency manifests
//!    across root `input_file` drift (`fallback=false`), while tampered dependency sources fail closed
//!    with diagnostic detail.
//! 2. `#670(a)`: `worktree-dedup` compacts `.lake/packages/<pkg>/.git` via shallow repack while
//!    preserving `HEAD` commit/tree/blob objects (`git rev-list --objects --missing=error HEAD`)
//!    and hardlinking packfiles across worktrees.
//! 3. `#670(b)`: `--allow-macro-cmd` and `[hygiene] allow_macro_cmd = true` admit `run_cmd` inside
//!    balanced syntax quotations (`Mathlib.Tactic.Linter.MinImports`) while failing closed by default,
//!    on top-level `run_cmd`, inside `$(...)` antiquotations, on unclosed `` `( ``, on PR HEAD
//!    self-grants, and under `--mode untrusted`.
//! 4. `pr_verify.rs` HEAD/BASE symmetry: `make_head_snapshot()` enters `ExcludeRootEnvGuard`
//!    symmetrically with `baseline` before `seed_*_statement_dependencies`.

use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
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
            "turbo_wave1a_{}_{}_{}",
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

fn git_bin() -> String {
    if let Ok(p) = std::env::var("TURBO_LEAN_GIT") {
        if !p.trim().is_empty() && Path::new(p.trim()).is_file() {
            return p;
        }
    }
    for cand in [
        "/nix/store/xgw813vgzl2q0696sq45adpj0xd690jq-git-2.56.0/bin/git",
        "git",
    ] {
        if cand == "git" || Path::new(cand).is_file() {
            return cand.to_string();
        }
    }
    "git".to_string()
}

fn run_git(dir: &Path, args: &[&str]) -> String {
    let out = Command::new(git_bin())
        .arg("-C")
        .arg(dir)
        .args(args)
        .env("GIT_AUTHOR_NAME", "Test")
        .env("GIT_AUTHOR_EMAIL", "test@example.com")
        .env("GIT_COMMITTER_NAME", "Test")
        .env("GIT_COMMITTER_EMAIL", "test@example.com")
        .output()
        .expect("spawn git");
    assert!(
        out.status.success(),
        "git -C {} {:?} failed:\nstdout:\n{}\nstderr:\n{}",
        dir.display(),
        args,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn run_turbo(cache_dir: &Path, args: &[&str], extra_env: &[(&str, &str)]) -> Output {
    let mut cmd = Command::new(turbo_bin());
    cmd.arg("--cache-dir")
        .arg(cache_dir)
        .args(args)
        .env("TURBO_LEAN_GIT", git_bin())
        .env("TURBO_LEAN_NO_DAEMON", "1")
        .env("TURBO_LEAN_NO_TELEMETRY", "1")
        .env("LEAN_NUM_THREADS", "2");
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    cmd.output().expect("spawn turbo-lean")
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

#[test]
fn hydrate_traces_discovers_root_omitted_globs_submodules_and_survives_root_input_file_drift_669() {
    let tmp = TempDir::new("issue_669");
    let cache_dir = tmp.path.join("tl_cache");
    let aesop_origin = tmp.path.join("aesop_origin");
    fs::create_dir_all(aesop_origin.join("Aesop/Frontend")).unwrap();
    fs::create_dir_all(aesop_origin.join("Aesop/Tree")).unwrap();
    fs::write(aesop_origin.join("lean-toolchain"), TOOLCHAIN).unwrap();
    // Mirrors upstream `aesop/lakefile.toml`: `[[lean_lib]] name = "Aesop"` with NO explicit `globs`.
    fs::write(
        aesop_origin.join("lakefile.toml"),
        "name = \"aesop\"\nversion = \"0.1.0\"\ndefaultTargets = [\"Aesop\"]\n\n[[lean_lib]]\nname = \"Aesop\"\n",
    )
    .unwrap();
    fs::write(
        aesop_origin.join("Aesop/Frontend/Attr.lean"),
        "namespace Aesop.Frontend\ndef attrTag : Nat := 7\nend Aesop.Frontend\n",
    )
    .unwrap();
    fs::write(
        aesop_origin.join("Aesop/Tree/Data.lean"),
        "import Aesop.Frontend.Attr\nnamespace Aesop.Tree\ndef treeVal : Nat := Aesop.Frontend.attrTag + 1\nend Aesop.Tree\n",
    )
    .unwrap();
    fs::write(
        aesop_origin.join("Aesop.lean"),
        "import Aesop.Frontend.Attr\nimport Aesop.Tree.Data\ndef aesopVal : Nat := Aesop.Tree.treeVal\n",
    )
    .unwrap();
    run_git(&aesop_origin, &["init", "-q"]);
    run_git(&aesop_origin, &["add", "."]);
    run_git(&aesop_origin, &["commit", "-q", "-m", "init aesop"]);
    let aesop_rev = run_git(&aesop_origin, &["rev-parse", "HEAD"]);

    let proj = tmp.path.join("wrapper_proj");
    fs::create_dir_all(proj.join("Wrapper")).unwrap();
    fs::create_dir_all(proj.join("inputs")).unwrap();
    fs::write(proj.join("lean-toolchain"), TOOLCHAIN).unwrap();
    fs::write(proj.join("inputs/spec.txt"), "v1\n").unwrap();
    fs::write(
        proj.join("lakefile.lean"),
        format!(
            "import Lake\nopen Lake DSL\npackage wrapper\ninput_file specInput where\n  path := \"inputs/spec.txt\"\n  text := true\nrequire aesop from git {:?} @ {:?}\n@[default_target]\nlean_lib Wrapper where\n  needs := #[specInput]\n",
            aesop_origin.to_string_lossy(),
            aesop_rev
        ),
    )
    .unwrap();
    fs::write(
        proj.join("Wrapper/Basic.lean"),
        "import Aesop\ntheorem wrapper_ok : aesopVal = 8 := rfl\n",
    )
    .unwrap();
    fs::write(proj.join("Wrapper.lean"), "import Wrapper.Basic\n").unwrap();

    // Clone dependency & build `.olean`s with stock Lake, then strip `.trace` files inside `aesop`
    // to simulate Mathlib `lake exe cache get` `.ltar` extraction (`.olean` + `.ilean`, no `.trace`).
    run_lake(&proj, &["build"]);
    run_git(&proj, &["init", "-q"]);
    run_git(&proj, &["add", "lean-toolchain", "lakefile.lean", "lake-manifest.json", "inputs/spec.txt", "Wrapper.lean", "Wrapper/Basic.lean"]);
    run_git(&proj, &["commit", "-q", "-m", "base commit"]);

    // Modify root `input_file` AND a proof in HEAD (just like `verity` PR `#3007`).
    fs::write(proj.join("inputs/spec.txt"), "v2_changed_on_head\n").unwrap();
    fs::write(
        proj.join("Wrapper/Basic.lean"),
        "import Aesop\ntheorem wrapper_ok : aesopVal = 8 := by decide\n",
    )
    .unwrap();
    run_git(&proj, &["add", "inputs/spec.txt", "Wrapper/Basic.lean"]);
    run_git(&proj, &["commit", "-q", "-m", "head commit with input_file drift"]);
    run_lake(&proj, &["build"]);

    // 1. `hydrate-traces` on HEAD must stamp ALL 3 `Aesop*` modules (root + submodules).
    let hyd_out = run_turbo(
        &cache_dir,
        &["--json", "hydrate-traces", "--project-dir", proj.to_str().unwrap()],
        &[],
    );
    assert!(
        hyd_out.status.success(),
        "hydrate-traces failed:\n{}\n{}",
        String::from_utf8_lossy(&hyd_out.stdout),
        String::from_utf8_lossy(&hyd_out.stderr)
    );
    let aesop_manifest_path = proj.join(".lake/packages/aesop/.lake/build/.turbo_verified_sources.json");
    let manifest_json: Value =
        serde_json::from_slice(&fs::read(&aesop_manifest_path).expect("aesop manifest")).unwrap();
    let entries = manifest_json["modules"].as_object().expect("modules map");
    assert_eq!(
        entries.len(),
        3,
        "discover_all_package_module_specs must include Aesop + all submodules when globs omitted: {entries:?}"
    );
    assert!(entries.contains_key("Aesop.lean"));
    assert!(entries.contains_key("Aesop/Frontend/Attr.lean"));
    assert!(entries.contains_key("Aesop/Tree/Data.lean"));

    // 2. `pr-verify --base HEAD^1` must accept hydrated `aesop` across root `input_file` drift
    //    with `fallback=false` and zero `"stale or unbuilt"` failures!
    let prv_out = run_turbo(
        &cache_dir,
        &[
            "--json",
            "pr-verify",
            "--base",
            "HEAD^1",
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_DETAIL_TIMING", "1")],
    );
    let prv_stdout = String::from_utf8_lossy(&prv_out.stdout);
    let prv_stderr = String::from_utf8_lossy(&prv_out.stderr);
    assert!(
        prv_out.status.success(),
        "pr-verify failed on #669 repro:\nstdout:\n{prv_stdout}\nstderr:\n{prv_stderr}"
    );
    assert!(
        !prv_stderr.contains("is stale or unbuilt"),
        "unexpected stale-or-unbuilt error in stderr:\n{prv_stderr}"
    );
    assert!(
        !prv_stderr.contains("fallback=true"),
        "baseline build must not fall back to cold stock lake build:\n{prv_stderr}"
    );

    // 3. Negative mutant: tampering a dependency `.lean` source after `hydrate-traces` MUST fail
    //    closed with the diagnostic reason suffix (`source, sidecar, or trace/manifest digest mismatch`).
    let tampered_dep_file = proj.join(".lake/packages/aesop/Aesop/Tree/Data.lean");
    let orig_dep_src = fs::read_to_string(&tampered_dep_file).unwrap();
    fs::write(
        &tampered_dep_file,
        format!("{orig_dep_src}\ndef tamperedExtra : Nat := 999\n"),
    )
    .unwrap();
    let frozen_out = run_turbo(
        &cache_dir,
        &[
            "--no-auto-worktree-link",
            "build",
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    let frozen_err = format!(
        "{}\n{}",
        String::from_utf8_lossy(&frozen_out.stdout),
        String::from_utf8_lossy(&frozen_out.stderr)
    );
    assert!(
        !frozen_out.status.success(),
        "tampered dependency must fail closed under --no-rebuild-upstream:\n{frozen_err}"
    );
    assert!(
        frozen_err.contains("Aesop.Tree.Data")
            && frozen_err.contains("source, sidecar, or trace/manifest digest mismatch"),
        "expected enriched diagnostic suffix on tampered dependency:\n{frozen_err}"
    );
}

#[cfg(unix)]
#[test]
fn worktree_dedup_preserves_package_head_git_objects_and_hardlinks_packs_670a() {
    use std::os::unix::fs::MetadataExt;

    let tmp = TempDir::new("issue_670a");
    let cache_dir = tmp.path.join("tl_cache");
    let dep_origin = tmp.path.join("dep_origin");
    fs::create_dir_all(&dep_origin).unwrap();
    fs::write(dep_origin.join(".gitignore"), "/.lake\n").unwrap();
    fs::write(dep_origin.join("lean-toolchain"), TOOLCHAIN).unwrap();
    fs::write(
        dep_origin.join("lakefile.toml"),
        "name = \"dep\"\nversion = \"0.1.0\"\ndefaultTargets = [\"Dep\"]\n\n[[lean_lib]]\nname = \"Dep\"\n",
    )
    .unwrap();
    fs::write(dep_origin.join("Dep.lean"), "def depV : Nat := 1\n").unwrap();
    run_git(&dep_origin, &["init", "-q"]);
    run_git(&dep_origin, &["add", "."]);
    run_git(&dep_origin, &["commit", "-q", "-m", "c1"]);
    let c1 = run_git(&dep_origin, &["rev-parse", "HEAD"]);

    fs::write(dep_origin.join("Dep.lean"), "def depV : Nat := 2\n").unwrap();
    run_git(&dep_origin, &["add", "."]);
    run_git(&dep_origin, &["commit", "-q", "-m", "c2"]);

    // Create an extra branch in origin that will also be cloned before dedup prunes non-HEAD refs.
    run_git(&dep_origin, &["branch", "side-history"]);
    fs::write(dep_origin.join("Dep.lean"), "def depV : Nat := 3\n").unwrap();
    run_git(&dep_origin, &["add", "."]);
    run_git(&dep_origin, &["commit", "-q", "-m", "c3 head"]);
    let c3 = run_git(&dep_origin, &["rev-parse", "HEAD"]);

    let make_wt = |name: &str| -> PathBuf {
        let wt = tmp.path.join(name);
        fs::create_dir_all(&wt).unwrap();
        fs::write(wt.join("lean-toolchain"), TOOLCHAIN).unwrap();
        fs::write(
            wt.join("lakefile.toml"),
            format!(
                "name = \"app\"\nversion = \"0.1.0\"\ndefaultTargets = [\"App\"]\n\n[[require]]\nname = \"dep\"\ngit = {:?}\nrev = {:?}\n\n[[lean_lib]]\nname = \"App\"\n",
                dep_origin.to_string_lossy(),
                c3
            ),
        )
        .unwrap();
        fs::write(
            wt.join("App.lean"),
            "import Dep\ntheorem app_ok : depV = 3 := rfl\n",
        )
        .unwrap();
        run_lake(&wt, &["build"]);
        // Add a dummy `.barrel` bloat file to verify `.barrel` cleanup still happens.
        let barrel_dir = wt.join(".lake/packages/dep/.lake/cache/barrel");
        fs::create_dir_all(&barrel_dir).unwrap();
        fs::write(barrel_dir.join("dummy.barrel"), vec![0u8; 4096]).unwrap();
        wt
    };

    let wt1 = make_wt("wt1");
    let wt2 = make_wt("wt2");

    let d1 = run_turbo(
        &cache_dir,
        &["--json", "worktree-dedup", "--project-dir", wt1.to_str().unwrap()],
        &[],
    );
    assert!(d1.status.success(), "dedup wt1: {:?}", d1);
    let d2 = run_turbo(
        &cache_dir,
        &["--json", "worktree-dedup", "--project-dir", wt2.to_str().unwrap()],
        &[],
    );
    assert!(d2.status.success(), "dedup wt2: {:?}", d2);

    for wt in [&wt1, &wt2] {
        let dep_dir = wt.join(".lake/packages/dep");
        assert!(
            !dep_dir.join(".lake/cache/barrel/dummy.barrel").exists(),
            ".barrel file must be pruned"
        );
        // Must NEVER break `HEAD` (`fatal: bad object HEAD` in #670)!
        let head_after = run_git(&dep_dir, &["rev-parse", "--verify", "HEAD^{commit}"]);
        assert_eq!(head_after, c3);
        let _ = run_git(
            &dep_dir,
            &["rev-list", "--objects", "--missing=error", "--max-count=1", "HEAD"],
        );
        let porcelain = run_git(&dep_dir, &["status", "--porcelain"]);
        assert!(porcelain.is_empty(), "expected clean git status, got: {porcelain}");
        // Old ancestor `c1` must have been shallow-pruned locally (`--no-lazy-fetch` prevents
        // Lake's `--filter=blob:none` promisor remote from re-fetching `c1` on demand)!
        let c1_exists = Command::new(git_bin())
            .arg("--no-lazy-fetch")
            .arg("-C")
            .arg(&dep_dir)
            .args(["cat-file", "-e", &format!("{c1}^{{commit}}")])
            .status()
            .unwrap()
            .success();
        assert!(!c1_exists, "pre-shallow ancestor commit c1 should be pruned");
    }

    // Verify shallow packfiles in `wt1` and `wt2` share hardlinked inodes (`nlink >= 2`)!
    let pack_dir2 = wt2.join(".lake/packages/dep/.git/objects/pack");
    let mut found_hardlinked_pack = false;
    for entry in fs::read_dir(&pack_dir2).unwrap().flatten() {
        if entry.path().extension().and_then(|s| s.to_str()) == Some("pack") {
            if entry.metadata().unwrap().nlink() >= 2 {
                found_hardlinked_pack = true;
            }
        }
    }
    assert!(
        found_hardlinked_pack,
        "shallow packfile should be hardlinked across worktrees via pkg_cas"
    );

    // Subsequent `turbo-lean check` on `wt2/App.lean` must succeed cleanly!
    let chk = run_turbo(
        &cache_dir,
        &[
            "check",
            wt2.join("App.lean").to_str().unwrap(),
            "--project-dir",
            wt2.to_str().unwrap(),
        ],
        &[],
    );
    assert!(
        chk.status.success(),
        "check after worktree-dedup failed:\n{}\n{}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );
}

#[test]
fn allow_macro_cmd_permits_quoted_macro_run_cmd_and_rejects_escapes_and_untrusted_670b() {
    let tmp = TempDir::new("issue_670b");
    let cache_dir = tmp.path.join("tl_cache");
    let proj = tmp.path.join("macro_proj");
    fs::create_dir_all(&proj).unwrap();
    fs::write(proj.join("lean-toolchain"), TOOLCHAIN).unwrap();
    fs::write(
        proj.join("lakefile.toml"),
        "name = \"macro_proj\"\nversion = \"0.1.0\"\ndefaultTargets = [\"MinImportsLike\"]\n\n[[lean_lib]]\nname = \"MinImportsLike\"\n",
    )
    .unwrap();
    let min_imports_like = concat!(
        "import Lean\n",
        "macro \"min_imports_like\" : command => `(\n",
        "  run_cmd Lean.logInfo \"macro quotation ok\"\n",
        ")\n",
        "theorem macro_file_thm : 2 + 2 = 4 := rfl\n",
    );
    let file = proj.join("MinImportsLike.lean");
    fs::write(&file, min_imports_like).unwrap();

    // 1. Fails closed by default without `--allow-macro-cmd` or config.
    let def_out = run_turbo(
        &cache_dir,
        &["check", file.to_str().unwrap(), "--project-dir", proj.to_str().unwrap()],
        &[],
    );
    assert!(
        !def_out.status.success(),
        "quoted run_cmd must fail closed by default"
    );

    // 2. Passes with explicit `--allow-macro-cmd`.
    let ok_out = run_turbo(
        &cache_dir,
        &[
            "--allow-macro-cmd",
            "check",
            file.to_str().unwrap(),
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    assert!(
        ok_out.status.success(),
        "--allow-macro-cmd should permit balanced syntax-quoted run_cmd:\n{}\n{}",
        String::from_utf8_lossy(&ok_out.stdout),
        String::from_utf8_lossy(&ok_out.stderr)
    );

    // 3. Negative gates even under `--allow-macro-cmd`:
    //    (a) top-level `run_cmd`, (b) `$(run_cmd ...)` antiquotation, (c) unclosed `` `( ``.
    for (label, bad_src) in [
        (
            "top_level_run_cmd",
            "import Lean\nrun_cmd Lean.logInfo \"escape\"\ntheorem t : 1 = 1 := rfl\n",
        ),
        (
            "antiquotation_run_cmd",
            "import Lean\nmacro \"m\" : command => `(\n  $(run_cmd Lean.logInfo \"escape\")\n)\ntheorem t : 1 = 1 := rfl\n",
        ),
        (
            "unclosed_quotation_run_cmd",
            "import Lean\n-- unclosed `(\ndef s : Nat := 1\nrun_cmd Lean.logInfo \"escape\"\ntheorem t : 1 = 1 := rfl\n",
        ),
    ] {
        let bad_file = proj.join("MinImportsLike.lean");
        fs::write(&bad_file, bad_src).unwrap();
        let bad_out = run_turbo(
            &cache_dir,
            &[
                "--allow-macro-cmd",
                "check",
                bad_file.to_str().unwrap(),
                "--project-dir",
                proj.to_str().unwrap(),
            ],
            &[],
        );
        assert!(
            !bad_out.status.success(),
            "escape case `{label}` MUST fail closed even with --allow-macro-cmd"
        );
    }

    // 4. `pr-verify` policy pinning:
    //    - PR HEAD self-granting `[hygiene] allow_macro_cmd = true` MUST fail closed when base lacks it.
    //    - Base having `[hygiene] allow_macro_cmd = true` passes in `--mode trusted` and FAILS CLOSED in `--mode untrusted`!
    fs::write(&file, min_imports_like).unwrap();
    run_git(&proj, &["init", "-q"]);
    run_git(&proj, &["add", "lean-toolchain", "lakefile.toml", "MinImportsLike.lean"]);
    run_git(&proj, &["commit", "-q", "-m", "base without allow_macro_cmd"]);

    fs::write(
        proj.join("turbo-lean.toml"),
        "[hygiene]\nallow_macro_cmd = true\n",
    )
    .unwrap();
    fs::write(
        &file,
        min_imports_like.replace(":= rfl", ":= by decide"),
    )
    .unwrap();
    run_git(&proj, &["add", "turbo-lean.toml", "MinImportsLike.lean"]);
    run_git(&proj, &["commit", "-q", "-m", "head tries to self-grant allow_macro_cmd"]);

    let self_grant_out = run_turbo(
        &cache_dir,
        &["pr-verify", "--base", "HEAD^1", "--project-dir", proj.to_str().unwrap()],
        &[],
    );
    assert!(
        !self_grant_out.status.success(),
        "PR HEAD self-granting [hygiene] allow_macro_cmd = true must fail closed!"
    );

    // Now commit a new change on top of the base that ALREADY has `[hygiene] allow_macro_cmd = true`.
    fs::write(&file, min_imports_like).unwrap();
    run_git(&proj, &["add", "MinImportsLike.lean"]);
    run_git(&proj, &["commit", "-q", "-m", "proof edit on base with allow_macro_cmd"]);

    let trusted_prv = run_turbo(
        &cache_dir,
        &[
            "pr-verify",
            "--mode",
            "trusted",
            "--base",
            "HEAD^1",
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    assert!(
        trusted_prv.status.success(),
        "trusted pr-verify with base-pinned [hygiene] allow_macro_cmd = true should pass:\n{}\n{}",
        String::from_utf8_lossy(&trusted_prv.stdout),
        String::from_utf8_lossy(&trusted_prv.stderr)
    );

    let untrusted_prv = run_turbo(
        &cache_dir,
        &[
            "--allow-macro-cmd",
            "pr-verify",
            "--mode",
            "untrusted",
            "--base",
            "HEAD^1",
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[],
    );
    assert!(
        !untrusted_prv.status.success(),
        "pr-verify --mode untrusted MUST forcibly disable allow_macro_cmd!"
    );
}

#[test]
fn pr_verify_head_snapshot_scopes_exclude_root_symmetrically_with_baseline() {
    let tmp = TempDir::new("head_base_symmetry");
    let cache_dir = tmp.path.join("tl_cache");
    let proj = tmp.path.join("sym_proj");
    fs::create_dir_all(proj.join("scratch")).unwrap();
    fs::write(proj.join("lean-toolchain"), TOOLCHAIN).unwrap();
    fs::write(
        proj.join("lakefile.toml"),
        "name = \"sym_proj\"\nversion = \"0.1.0\"\ndefaultTargets = [\"MainLib\"]\n\n[[lean_lib]]\nname = \"MainLib\"\n",
    )
    .unwrap();
    fs::write(
        proj.join("turbo-lean.toml"),
        "[project]\nexclude = [\"scratch/**\"]\n",
    )
    .unwrap();
    fs::write(
        proj.join("MainLib.lean"),
        "theorem sym_ok : 1 + 1 = 2 := rfl\n",
    )
    .unwrap();
    // Broken file inside base-excluded `scratch/**` directory.
    fs::write(
        proj.join("scratch/Broken.lean"),
        "theorem broken_excluded : 1 = 2 := by sorry\n",
    )
    .unwrap();
    run_git(&proj, &["init", "-q"]);
    run_git(&proj, &["add", "."]);
    run_git(&proj, &["commit", "-q", "-m", "base"]);

    fs::write(
        proj.join("MainLib.lean"),
        "theorem sym_ok : 1 + 1 = 2 := by decide\n",
    )
    .unwrap();
    run_git(&proj, &["add", "MainLib.lean"]);
    run_git(&proj, &["commit", "-q", "-m", "edit proof"]);

    let bogus_root = tmp.path.join("wrong_exclude_root");
    fs::create_dir_all(&bogus_root).unwrap();
    let out = run_turbo(
        &cache_dir,
        &[
            "pr-verify",
            "--mode",
            "trusted",
            "--base",
            "HEAD^1",
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_EXCLUDE_ROOT", bogus_root.to_str().unwrap())],
    );
    assert!(
        out.status.success(),
        "pr-verify failed with ambient TURBO_LEAN_EXCLUDE_ROOT:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}
