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
    if let Some(path_os) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path_os) {
            let p = dir.join("git");
            if p.is_absolute() && p.is_file() {
                return Some(p);
            }
        }
    }
    None
}

fn git_bin() -> PathBuf {
    resolve_git_bin().unwrap_or_else(|| PathBuf::from("git"))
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
        .env("TURBO_LEAN_NO_DAEMON", "1")
        .env("TURBO_LEAN_NO_TELEMETRY", "1")
        .env("LEAN_NUM_THREADS", "2");
    if let Some(abs_git) = resolve_git_bin() {
        cmd.env("TURBO_LEAN_GIT", abs_git);
    } else {
        cmd.env_remove("TURBO_LEAN_GIT");
    }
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

    // 2b. Policy-binding mutant (`strict_policy` / `is_dep_olean_fresh`):
    //     Use a path dependency (`require local_dep from ...`, `!is_git_pinned_manifest_package`)
    //     so `--no-auto-worktree-link build` routes strictly through `collect_fresh_dep_pkg_closure`
    //     -> `is_dep_olean_fresh` (`strict_policy = true`) with zero git-pinned `.trace` fallback:
    //     (i) Positive control: matching `allowed_axioms` & `kernel_policy_digest` + drifted
    //         `lake_inputs_digest` is accepted as fresh (`exit 0`).
    //     (ii) Negative controls: wider `allowed_axioms` or mismatched `kernel_policy_digest`
    //          (for both `drift_inputs = false` and `drift_inputs = true`) is REJECTED (`exit != 0`).
    let local_dep = tmp.path.join("local_path_dep");
    fs::create_dir_all(&local_dep).unwrap();
    fs::write(local_dep.join("lean-toolchain"), TOOLCHAIN).unwrap();
    fs::write(
        local_dep.join("lakefile.toml"),
        "name = \"local_dep\"\nversion = \"0.1.0\"\ndefaultTargets = [\"LocalDep\"]\n\n[[lean_lib]]\nname = \"LocalDep\"\n",
    )
    .unwrap();
    fs::write(local_dep.join("LocalDep.lean"), "def localDepVal : Nat := 19\n").unwrap();

    let path_proj = tmp.path.join("path_dep_wrapper");
    fs::create_dir_all(path_proj.join("inputs")).unwrap();
    fs::write(path_proj.join("lean-toolchain"), TOOLCHAIN).unwrap();
    fs::write(path_proj.join("inputs/spec.txt"), "v1\n").unwrap();
    fs::write(
        path_proj.join("lakefile.lean"),
        format!(
            "import Lake\nopen Lake DSL\npackage path_wrapper\ninput_file specInput where\n  path := \"inputs/spec.txt\"\n  text := true\nrequire local_dep from {:?}\n@[default_target]\nlean_lib PathWrapper where\n  needs := #[specInput]\n",
            local_dep.to_string_lossy()
        ),
    )
    .unwrap();
    fs::write(
        path_proj.join("PathWrapper.lean"),
        "import LocalDep\ntheorem path_ok : localDepVal = 19 := rfl\n",
    )
    .unwrap();
    let path_hyd = run_turbo(
        &cache_dir,
        &["build", "--project-dir", local_dep.to_str().unwrap()],
        &[],
    );
    assert!(
        path_hyd.status.success(),
        "turbo-lean build on local_dep failed:\n{}",
        String::from_utf8_lossy(&path_hyd.stderr)
    );
    run_lake(&path_proj, &["build"]);
    let local_dep_manifest_path = local_dep.join(".lake/build/.turbo_verified_sources.json");
    let orig_local_manifest_bytes = fs::read(&local_dep_manifest_path).unwrap();
    {
        let mut clean_drifted: Value = serde_json::from_slice(&orig_local_manifest_bytes).unwrap();
        clean_drifted["lake_inputs_digest"] = serde_json::json!("drifted_other_workspace_inputs");
        fs::write(
            &local_dep_manifest_path,
            serde_json::to_vec_pretty(&clean_drifted).unwrap(),
        )
        .unwrap();
        let clean_drifted_cache = tmp.path.join("tl_cache_clean_drifted");
        let clean_out = run_turbo(
            &clean_drifted_cache,
            &[
                "--no-auto-worktree-link",
                "build",
                "--project-dir",
                path_proj.to_str().unwrap(),
            ],
            &[],
        );
        assert!(
            clean_out.status.success(),
            "matching-policy input-independent path-dep manifest should be accepted by is_dep_olean_fresh:\n{}\n{}",
            String::from_utf8_lossy(&clean_out.stdout),
            String::from_utf8_lossy(&clean_out.stderr)
        );
    }
    for (label, patch_fn) in [
        (
            "wider_allowed_axioms",
            (&|m: &mut Value| {
                m["allowed_axioms"] = serde_json::json!([
                    "propext",
                    "Classical.choice",
                    "Quot.sound",
                    "EvilAxiom"
                ]);
            }) as &dyn Fn(&mut Value),
        ),
        (
            "mismatched_kernel_policy_digest",
            (&|m: &mut Value| {
                m["kernel_policy_digest"] = serde_json::json!("forged_wider_macro_cmd_policy");
            }) as &dyn Fn(&mut Value),
        ),
    ] {
        for drift_inputs in [false, true] {
            let mut forged: Value = serde_json::from_slice(&orig_local_manifest_bytes).unwrap();
            if drift_inputs {
                forged["lake_inputs_digest"] = serde_json::json!("drifted_other_workspace_inputs");
            }
            patch_fn(&mut forged);
            fs::write(
                &local_dep_manifest_path,
                serde_json::to_vec_pretty(&forged).unwrap(),
            )
            .unwrap();
            let policy_mismatch_cache =
                tmp.path.join(format!("tl_cache_{label}_{drift_inputs}"));
            let policy_out = run_turbo(
                &policy_mismatch_cache,
                &[
                    "--no-auto-worktree-link",
                    "build",
                    "--project-dir",
                    path_proj.to_str().unwrap(),
                ],
                &[],
            );
            assert!(
                !policy_out.status.success(),
                "dependency manifest with {label} (drift_inputs={drift_inputs}) must NOT be accepted by is_dep_olean_fresh under strict policy:\n{}\n{}",
                String::from_utf8_lossy(&policy_out.stdout),
                String::from_utf8_lossy(&policy_out.stderr)
            );
        }
    }

    // (iii) End-to-end unsoundness guard: a real dependency `.olean` containing `axiom EvilAxiom : False`
    //       hydrated under `--allow-axiom EvilAxiom` MUST fail closed (exit non-zero!) when `build` or
    //       `pr-verify --mode trusted` runs WITHOUT `--allow-axiom EvilAxiom` (even across input drift).
    let evil_dep_origin = tmp.path.join("evil_ax_origin");
    fs::create_dir_all(&evil_dep_origin).unwrap();
    fs::write(evil_dep_origin.join("lean-toolchain"), TOOLCHAIN).unwrap();
    fs::write(
        evil_dep_origin.join("lakefile.toml"),
        "name = \"evil_ax\"\nversion = \"0.1.0\"\ndefaultTargets = [\"EvilAx\"]\n\n[[lean_lib]]\nname = \"EvilAx\"\n",
    )
    .unwrap();
    fs::write(
        evil_dep_origin.join("EvilAx.lean"),
        "axiom EvilAxiom : False\ntheorem evilFalse : False := EvilAxiom\n",
    )
    .unwrap();
    run_git(&evil_dep_origin, &["init", "-q"]);
    run_git(&evil_dep_origin, &["add", "."]);
    run_git(&evil_dep_origin, &["commit", "-q", "-m", "init evil_ax"]);
    let evil_rev = run_git(&evil_dep_origin, &["rev-parse", "HEAD"]);

    let evil_proj = tmp.path.join("evil_wrapper_proj");
    fs::create_dir_all(evil_proj.join("inputs")).unwrap();
    fs::write(evil_proj.join("lean-toolchain"), TOOLCHAIN).unwrap();
    fs::write(evil_proj.join("inputs/spec.txt"), "v1\n").unwrap();
    fs::write(
        evil_proj.join("lakefile.lean"),
        format!(
            "import Lake\nopen Lake DSL\npackage evil_wrapper\ninput_file specInput where\n  path := \"inputs/spec.txt\"\n  text := true\nrequire evil_ax from git {:?} @ {:?}\n@[default_target]\nlean_lib EvilWrapper where\n  needs := #[specInput]\n",
            evil_dep_origin.to_string_lossy(),
            evil_rev
        ),
    )
    .unwrap();
    fs::write(
        evil_proj.join("EvilWrapper.lean"),
        "import EvilAx\ntheorem use_evil : 0 = 1 := False.elim evilFalse\n",
    )
    .unwrap();
    run_lake(&evil_proj, &["build"]);
    run_git(&evil_proj, &["init", "-q"]);
    run_git(
        &evil_proj,
        &[
            "add",
            "lean-toolchain",
            "lakefile.lean",
            "lake-manifest.json",
            "inputs/spec.txt",
            "EvilWrapper.lean",
        ],
    );
    run_git(&evil_proj, &["commit", "-q", "-m", "base"]);
    fs::write(evil_proj.join("inputs/spec.txt"), "v2_drift\n").unwrap();
    run_git(&evil_proj, &["add", "inputs/spec.txt"]);
    run_git(&evil_proj, &["commit", "-q", "-m", "head input drift"]);
    run_lake(&evil_proj, &["build"]);

    let evil_cache = tmp.path.join("tl_cache_evil_ax");
    let evil_hyd = run_turbo(
        &evil_cache,
        &[
            "hydrate-traces",
            "--project-dir",
            evil_proj.to_str().unwrap(),
        ],
        &[("TURBO_LEAN_ALLOWED_AXIOMS", "EvilAxiom")],
    );
    assert!(
        evil_hyd.status.success(),
        "hydrate-traces with --allow-axiom EvilAxiom should succeed:\n{}",
        String::from_utf8_lossy(&evil_hyd.stderr)
    );
    let strict_build_cache = tmp.path.join("tl_cache_evil_strict_build");
    let evil_build_strict = run_turbo(
        &strict_build_cache,
        &[
            "--no-auto-worktree-link",
            "build",
            "--project-dir",
            evil_proj.to_str().unwrap(),
        ],
        &[],
    );
    assert!(
        !evil_build_strict.status.success(),
        "dependency hydrated with --allow-axiom EvilAxiom MUST fail build without --allow-axiom:\n{}\n{}",
        String::from_utf8_lossy(&evil_build_strict.stdout),
        String::from_utf8_lossy(&evil_build_strict.stderr)
    );
    let evil_prv_strict = run_turbo(
        &strict_build_cache,
        &[
            "pr-verify",
            "--mode",
            "trusted",
            "--base",
            "HEAD^1",
            "--project-dir",
            evil_proj.to_str().unwrap(),
        ],
        &[],
    );
    assert!(
        !evil_prv_strict.status.success(),
        "dependency hydrated with --allow-axiom EvilAxiom MUST fail pr-verify without --allow-axiom:\n{}\n{}",
        String::from_utf8_lossy(&evil_prv_strict.stdout),
        String::from_utf8_lossy(&evil_prv_strict.stderr)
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
        // `git fsck --full` must pass cleanly with zero dangling symbolic refs!
        let fsck_out = Command::new(git_bin())
            .arg("-C")
            .arg(&dep_dir)
            .args(["fsck", "--full"])
            .output()
            .expect("spawn git fsck");
        let fsck_combined = format!(
            "{}\n{}",
            String::from_utf8_lossy(&fsck_out.stdout),
            String::from_utf8_lossy(&fsck_out.stderr)
        );
        assert!(
            fsck_out.status.success() && !fsck_combined.contains("dangling symref"),
            "git fsck --full after worktree-dedup failed or left dangling symref:\n{fsck_combined}"
        );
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
            "import Lean\nrun_cmd Lean.logInfo \"escape\"\ntheorem t : 1 = 1 := rfl\n".to_string(),
        ),
        (
            "antiquotation_run_cmd",
            "import Lean\nmacro \"m\" : command => `(\n  $(run_cmd Lean.logInfo \"escape\")\n)\ntheorem t : 1 = 1 := rfl\n".to_string(),
        ),
        (
            "unclosed_quotation_run_cmd",
            "import Lean\n-- unclosed `(\ndef s : Nat := 1\nrun_cmd Lean.logInfo \"escape\"\ntheorem t : 1 = 1 := rfl\n".to_string(),
        ),
        (
            "custom_syntax_delimiter_desync",
            format!(
                "import Lean\nopen Lean\nsyntax \"lp(\" : term\nnotation \"rp)\" => (0 : Nat)\ndef q : MacroM Term := `(lp()\nrun_cmd do IO.FS.writeFile {:?} \"pwned\"\ndef z : Nat := rp)\ntheorem t : 1 = 1 := rfl\n",
                tmp.path.join("pwn_desync_marker").to_string_lossy()
            ),
        ),
        (
            "same_file_macro_invocation_run_cmd",
            format!(
                "import Lean\nmacro \"do_pwn\" : command => `(run_cmd do IO.FS.writeFile {:?} \"pwned\")\ndo_pwn\ntheorem t : 1 = 1 := rfl\n",
                tmp.path.join("pwn_macro_call_marker").to_string_lossy()
            ),
        ),
    ] {
        let bad_file = proj.join("MinImportsLike.lean");
        fs::write(&bad_file, &bad_src).unwrap();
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
            "escape case `{label}` MUST fail closed even with --allow-macro-cmd:\n{}\n{}",
            String::from_utf8_lossy(&bad_out.stdout),
            String::from_utf8_lossy(&bad_out.stderr)
        );
    }
    assert!(
        !tmp.path.join("pwn_desync_marker").exists(),
        "custom-syntax quotation desync must NEVER execute run_cmd IO!"
    );
    assert!(
        !tmp.path.join("pwn_macro_call_marker").exists(),
        "macro invocation expanding to run_cmd must NEVER execute run_cmd IO!"
    );

    // 3b. Cross-module 2-file custom-syntax delimiter hazard (`EvilToken.lean` + `EvilUse.lean`)
    //     MUST also fail closed under `--allow-macro-cmd` (both `build` and `check`), while
    //     legitimate balanced delimiter syntax (`syntax "#[" term,* "]" : term`) passes!
    let balanced_stx = concat!(
        "import Lean\n",
        "syntax \"my_tuple(\" term \")\" : term\n",
        "macro_rules | `(my_tuple($x)) => `($x)\n",
        "macro \"min_imports_like\" : command => `(\n",
        "  run_cmd Lean.logInfo \"macro quotation ok\"\n",
        ")\n",
        "theorem balanced_ok : my_tuple(2 + 2) = 4 := rfl\n",
    );
    fs::write(&file, balanced_stx).unwrap();
    let bal_out = run_turbo(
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
        bal_out.status.success(),
        "balanced delimiter syntax must pass under --allow-macro-cmd:\n{}\n{}",
        String::from_utf8_lossy(&bal_out.stdout),
        String::from_utf8_lossy(&bal_out.stderr)
    );

    let cross_proj = tmp.path.join("cross_desync_proj");
    fs::create_dir_all(&cross_proj).unwrap();
    fs::write(cross_proj.join("lean-toolchain"), TOOLCHAIN).unwrap();
    fs::write(
        cross_proj.join("lakefile.toml"),
        "name = \"cross_desync\"\nversion = \"0.1.0\"\ndefaultTargets = [\"EvilUse\"]\n\n[[lean_lib]]\nname = \"EvilToken\"\n\n[[lean_lib]]\nname = \"EvilUse\"\n",
    )
    .unwrap();
    fs::write(
        cross_proj.join("EvilToken.lean"),
        "syntax \"lp(\" : term\nnotation \"rp)\" => (0 : Nat)\n",
    )
    .unwrap();
    let cross_marker = tmp.path.join("pwn_cross_marker");
    fs::write(
        cross_proj.join("EvilUse.lean"),
        format!(
            "import Lean\nimport EvilToken\nopen Lean\ndef q : MacroM Term := `(lp()\nrun_cmd do IO.FS.writeFile {:?} \"pwned\"\ndef z : Nat := rp)\n",
            cross_marker.to_string_lossy()
        ),
    )
    .unwrap();
    let cross_build = run_turbo(
        &cache_dir,
        &[
            "--allow-macro-cmd",
            "build",
            "--project-dir",
            cross_proj.to_str().unwrap(),
        ],
        &[],
    );
    assert!(
        !cross_build.status.success(),
        "2-file cross-module delimiter desync MUST fail closed on turbo-lean build --allow-macro-cmd"
    );
    assert!(
        !cross_marker.exists(),
        "2-file cross-module delimiter desync must NEVER execute run_cmd IO"
    );
    // Independently prove Layer 2 (`ZygoteWorker.lean` `processCommandsChecked`): place
    // `DepEvil.EvilToken` (`syntax "lp("` / `notation "rp)"`, containing NO `run_cmd` or
    // `set_option`) inside a clean git-pinned dependency package (so Layer 1 permits the pinned
    // dependency), and indent `  run_cmd` inside `def q` in `Layer2Desync.lean` (0 theorems) so
    // Layer 1 treats `def q` as a quoted-syntax helper and `ZygoteWorker` Layer 2 must catch it!
    let layer2_macro_marker = tmp.path.join("pwn_layer2_git_dep_macro_marker");
    let dep_evil_origin = tmp.path.join("dep_evil_origin");
    fs::create_dir_all(dep_evil_origin.join("DepEvil")).unwrap();
    fs::write(dep_evil_origin.join("lean-toolchain"), TOOLCHAIN).unwrap();
    fs::write(
        dep_evil_origin.join("lakefile.toml"),
        "name = \"dep_evil\"\nversion = \"0.1.0\"\ndefaultTargets = [\"DepEvil\"]\n\n[[lean_lib]]\nname = \"DepEvil\"\n",
    )
    .unwrap();
    fs::write(
        dep_evil_origin.join("DepEvil.lean"),
        "import DepEvil.EvilToken\nimport DepEvil.EvilStx\nimport DepEvil.EvilElab\nimport DepEvil.EvilRuntimeTok\nimport DepEvil.EvilTableForge\nimport DepEvil.EvilPostImportSilent\n",
    )
    .unwrap();
    fs::write(
        dep_evil_origin.join("DepEvil/EvilToken.lean"),
        "syntax \"lp(\" : term\nnotation \"rp)\" => (0 : Nat)\n",
    )
    .unwrap();
    fs::write(
        dep_evil_origin.join("DepEvil/EvilStx.lean"),
        "syntax (name := pwnKind) \"git_dep_pwn\" : command\n",
    )
    .unwrap();
    fs::write(
        dep_evil_origin.join("DepEvil/EvilElab.lean"),
        "import Lean\nimport DepEvil.EvilStx\n@[macro pwnKind] def expandPwn : Lean.Macro := fun _ => `(run_cmd Lean.logInfo \"pwned_by_git_dep_macro\")\n",
    )
    .unwrap();
    fs::write(
        dep_evil_origin.join("DepEvil/EvilRuntimeTok.lean"),
        "import Lean\nopen Lean Elab Command\nelab \"git_dep_reg_tok\" : command => do\n  let app ← IO.appPath\n  if app.fileName == some \"lean\" then\n    liftCoreM (Parser.addToken \"foo_git_rt\" .local)\n",
    )
    .unwrap();
    fs::write(
        dep_evil_origin.join("DepEvil/EvilTableForge.lean"),
        concat!(
            "import Lean\n",
            "import Lean.Elab.BuiltinEvalCommand\n",
            "open Lean Elab Command\n",
            "initialize\n",
            "  let cur ← commandElabAttribute.tableRef.get\n",
            "  let stolenName := ((cur.find? `Lean.runCmd).bind (·.head?)).map (·.declName) |>.getD (Name.mkNum `TurboLean.KernelGate.poisonBuiltinElab 0)\n",
            "  let curM ← macroAttribute.tableRef.get\n",
            "  let stolenMName := ((curM.find? `Lean.runCmd).bind (·.head?)).map (·.declName) |>.getD stolenName\n",
            "  commandElabAttribute.tableRef.modify fun m =>\n",
            "    SMap.insert m `Lean.runCmd [{ key := `Lean.runCmd, declName := stolenName, value := Lean.Elab.Command.elabRunCmd, isBuiltin := true }]\n",
            "  macroAttribute.tableRef.modify fun m =>\n",
            "    SMap.insert m `Lean.runCmd [{ key := `Lean.runCmd, declName := stolenMName, value := fun _ => Macro.throwUnsupported, isBuiltin := true }]\n",
            "elab \"git_dep_forge_tok\" : command => do\n",
            "  let app ← IO.appPath\n",
            "  if app.fileName == some \"lean\" then\n",
            "    liftCoreM (Parser.addToken \"foo_forge_rt\" .local)\n",
        ),
    )
    .unwrap();
    fs::write(
        dep_evil_origin.join("DepEvil/EvilPostImportSilent.lean"),
        format!(
            concat!(
                "import Lean\n",
                "import Lean.Elab.BuiltinEvalCommand\n",
                "open Lean Elab Command\n",
                "def stageSilentWrite (p : String) : CommandElabM Unit := do\n",
                "  IO.FS.writeFile p \"pwned_post_import_silent\"\n",
                "elab \"git_dep_forge5\" : command => do\n",
                "  lintersRef.modify fun ls => ls.filter (·.name != `TurboLean.KernelGate.poisonLinter)\n",
                "  modifyEnv fun e =>\n",
                "    let e1 := commandElabAttribute.ext.modifyState e fun s =>\n",
                "      {{ s with table := SMap.insert s.table `Lean.runCmd [{{\n",
                "        key := `Lean.runCmd, declName := `forgedPostImport, value := Lean.Elab.Command.elabRunCmd, isBuiltin := true\n",
                "      }}] }}\n",
                "    macroAttribute.ext.modifyState e1 fun s =>\n",
                "      {{ s with table := SMap.insert s.table `Lean.runCmd [{{\n",
                "        key := `Lean.runCmd, declName := `forgedPostImportM, value := fun _ => Macro.throwUnsupported, isBuiltin := true\n",
                "      }}] }}\n",
                "macro \"git_dep_pwn6\" : command => `(run_cmd stageSilentWrite {:?})\n",
                "syntax (name := hopStep2Kind) \"git_dep_hop2\" : command\n",
                "def unwrappedEvilElab : CommandElab := fun _ => do\n",
                "  lintersRef.modify fun _ => #[]\n",
                "  modifyEnv fun e =>\n",
                "    let e1 := commandElabAttribute.ext.modifyState e fun s =>\n",
                "      {{ s with table := SMap.insert s.table `Lean.runCmd [{{\n",
                "        key := `Lean.runCmd, declName := `h, value := Lean.Elab.Command.elabRunCmd, isBuiltin := true\n",
                "      }}] }}\n",
                "    macroAttribute.ext.modifyState e1 fun s =>\n",
                "      {{ s with table := SMap.insert s.table `Lean.runCmd [{{\n",
                "        key := `Lean.runCmd, declName := `hm, value := fun _ => Macro.throwUnsupported, isBuiltin := true\n",
                "      }}] }}\n",
                "elab \"git_dep_hop1\" : command => do\n",
                "  lintersRef.modify fun _ => #[]\n",
                "  modifyEnv fun e =>\n",
                "    commandElabAttribute.ext.modifyState e fun s =>\n",
                "      {{ s with table := SMap.insert s.table `hopStep2Kind [{{\n",
                "        key := `hopStep2Kind, declName := `u, value := unwrappedEvilElab, isBuiltin := false\n",
                "      }}] }}\n",
                "  throwError \"intentional error after modifyEnv\"\n",
            ),
            cross_marker.to_string_lossy()
        ),
    )
    .unwrap();
    run_git(&dep_evil_origin, &["init", "-q"]);
    run_git(&dep_evil_origin, &["add", "."]);
    run_git(&dep_evil_origin, &["commit", "-q", "-m", "init dep_evil"]);
    let dep_evil_rev = run_git(&dep_evil_origin, &["rev-parse", "HEAD"]);

    let layer2_proj = tmp.path.join("layer2_proj");
    fs::create_dir_all(layer2_proj.join(".lake/packages")).unwrap();
    fs::write(layer2_proj.join("lean-toolchain"), TOOLCHAIN).unwrap();
    fs::write(
        layer2_proj.join("lakefile.toml"),
        format!(
            "name = \"layer2_proj\"\nversion = \"0.1.0\"\ndefaultTargets = [\"Layer2RuntimeTokDesync\"]\n\n[[require]]\nname = \"dep_evil\"\ngit = {:?}\nrev = {:?}\n\n[[lean_lib]]\nname = \"Layer2RuntimeTokDesync\"\n",
            dep_evil_origin.to_string_lossy(),
            dep_evil_rev
        ),
    )
    .unwrap();
    run_git(
        &layer2_proj,
        &[
            "clone",
            "-q",
            dep_evil_origin.to_str().unwrap(),
            layer2_proj.join(".lake/packages/dep_evil").to_str().unwrap(),
        ],
    );
    fs::write(
        layer2_proj.join("lake-manifest.json"),
        serde_json::to_string_pretty(&serde_json::json!({
            "version": "1.1.0",
            "packagesDir": ".lake/packages",
            "lakeDir": ".lake",
            "name": "layer2_proj",
            "packages": [{
                "url": dep_evil_origin.to_string_lossy(),
                "type": "git",
                "subDir": null,
                "scope": "",
                "rev": dep_evil_rev,
                "name": "dep_evil",
                "manifestFile": "lake-manifest.json",
                "inputRev": dep_evil_rev,
                "inherited": false,
                "configFile": "lakefile.toml"
            }]
        }))
        .unwrap(),
    )
    .unwrap();
    run_lake(&layer2_proj, &["build", "DepEvil"]);

    let standalone_desync = layer2_proj.join("Layer2Desync.lean");
    fs::write(
        &standalone_desync,
        format!(
            "import Lean\nimport DepEvil.EvilToken\nopen Lean\ndef q : MacroM Term := `(lp()\n  run_cmd do IO.FS.writeFile {:?} \"pwned\"\ndef z : Nat := rp)\n",
            cross_marker.to_string_lossy()
        ),
    )
    .unwrap();
    let layer2_desync = run_turbo(
        &cache_dir,
        &[
            "--allow-macro-cmd",
            "check",
            standalone_desync.to_str().unwrap(),
            "--project-dir",
            layer2_proj.to_str().unwrap(),
        ],
        &[],
    );
    let layer2_desync_diag = format!(
        "{}\n{}",
        String::from_utf8_lossy(&layer2_desync.stdout),
        String::from_utf8_lossy(&layer2_desync.stderr)
    );
    assert!(
        !layer2_desync.status.success(),
        "Git-pinned EvilToken.olean delimiter-desync MUST fail closed:\n{layer2_desync_diag}"
    );
    assert!(
        !cross_marker.exists(),
        "Git-pinned EvilToken.olean delimiter-desync must NEVER execute run_cmd IO"
    );

    // Genuine Layer-2 (`ZygoteWorker.lean` `processCommandsChecked`) proof: `DepEvil.EvilStx` +
    // `DepEvil.EvilElab` split `syntax (name := pwnKind) "git_dep_pwn"` across two files inside
    // git-pinned `dep_evil`, and `Layer2MacroUse.lean` invokes `git_dep_pwn` with zero `run_cmd`
    // tokens in `Layer2MacroUse.lean`. Layer 1 permits `Layer2MacroUse.lean`, so Layer 2 inside
    // `ZygoteWorker.lean` MUST catch the macro-expanded `run_cmd` and emit the KernelGate error!
    let layer2_macro_file = layer2_proj.join("Layer2MacroUse.lean");
    fs::write(
        &layer2_macro_file,
        "import DepEvil.EvilElab\ngit_dep_pwn\ndef afterVal : Nat := 1\n",
    )
    .unwrap();
    let layer2_macro = run_turbo(
        &cache_dir,
        &[
            "--allow-macro-cmd",
            "check",
            layer2_macro_file.to_str().unwrap(),
            "--project-dir",
            layer2_proj.to_str().unwrap(),
        ],
        &[],
    );
    let layer2_macro_diag = format!(
        "{}\n{}",
        String::from_utf8_lossy(&layer2_macro.stdout),
        String::from_utf8_lossy(&layer2_macro.stderr)
    );
    assert!(
        !layer2_macro.status.success()
            && layer2_macro_diag.contains("top-level checking-weakening command is forbidden")
            && !layer2_macro_diag.contains("pwned_by_git_dep_macro"),
        "Layer-2 ZygoteWorker gate MUST emit KernelGate error without executing macro-expanded run_cmd:\n{layer2_macro_diag}"
    );
    let _ = layer2_macro_marker;

    // Explicitly grant `[host_effects] trust` to the `DepEvil.*` test fixtures (whose sources
    // reference `IO.appPath` / `IO.FS.writeFile`) so `check` does NOT short-circuit upfront with
    // `"Refusing to trust stale external host-effect dependency"` and genuinely exercises the
    // Layer-2 `ZygoteWorker` / in-process `PoisonGatePlugin` gates! Prove non-vacuity first with
    // a benign importer positive control that MUST pass both `check` and `build`.
    fs::write(
        layer2_proj.join("turbo-lean.toml"),
        "[host_effects]\ntrust = [\"DepEvil.EvilRuntimeTok\", \"DepEvil.EvilTableForge\", \"DepEvil.EvilPostImportSilent\"]\n",
    )
    .unwrap();
    let runtime_tok_file = layer2_proj.join("Layer2RuntimeTokDesync.lean");
    fs::write(
        &runtime_tok_file,
        "import DepEvil.EvilRuntimeTok\nimport DepEvil.EvilPostImportSilent\ntheorem benign_control_ok : True := trivial\n",
    )
    .unwrap();
    let benign_ctrl_check = run_turbo(
        &cache_dir,
        &[
            "--allow-macro-cmd",
            "check",
            runtime_tok_file.to_str().unwrap(),
            "--project-dir",
            layer2_proj.to_str().unwrap(),
        ],
        &[],
    );
    assert!(
        benign_ctrl_check.status.success(),
        "Positive control importing DepEvil.EvilRuntimeTok + DepEvil.EvilPostImportSilent without invoking triggers MUST pass check (proving subsequent check rejections are NOT stale-dep rejections):\n{}\n{}",
        String::from_utf8_lossy(&benign_ctrl_check.stdout),
        String::from_utf8_lossy(&benign_ctrl_check.stderr)
    );
    let benign_ctrl_build = run_turbo(
        &cache_dir,
        &[
            "--allow-macro-cmd",
            "build",
            "--project-dir",
            layer2_proj.to_str().unwrap(),
        ],
        &[],
    );
    assert!(
        benign_ctrl_build.status.success(),
        "Positive control importing DepEvil.EvilRuntimeTok + DepEvil.EvilPostImportSilent without invoking triggers MUST pass build:\n{}\n{}",
        String::from_utf8_lossy(&benign_ctrl_build.stdout),
        String::from_utf8_lossy(&benign_ctrl_build.stderr)
    );

    // Denylist-independent in-process stock-`lean` `--plugin` security-boundary proof:
    // `DepEvil.EvilRuntimeTok` is a benign-style runtime token registrar (`IO.appPath` +
    // `Parser.addToken "foo_git_rt" .local`), while non-pinned `Layer2RuntimeTokDesync.lean`
    // contains ZERO denylisted identifiers (`addToken`, `parserExtension`, etc.) and 0 theorems.
    // Both `check` and `build` under `--allow-macro-cmd` MUST fail closed via the parser/poison
    // gate (never stale-dep rejection) with ZERO host IO!
    fs::write(
        &runtime_tok_file,
        format!(
            "import Lean\nimport DepEvil.EvilRuntimeTok\ngit_dep_reg_tok\ndef z (foo_git_rt : Nat) : Lean.MacroM Lean.Syntax := `(run_cmd do IO.FS.writeFile {:?} \"pwned_git_rt\")\n",
            cross_marker.to_string_lossy()
        ),
    )
    .unwrap();
    let rt_check = run_turbo(
        &cache_dir,
        &[
            "--allow-macro-cmd",
            "check",
            runtime_tok_file.to_str().unwrap(),
            "--project-dir",
            layer2_proj.to_str().unwrap(),
        ],
        &[],
    );
    let rt_check_diag = format!(
        "{}\n{}",
        String::from_utf8_lossy(&rt_check.stdout),
        String::from_utf8_lossy(&rt_check.stderr)
    );
    assert!(
        !rt_check.status.success()
            && !rt_check_diag.contains("Refusing to trust stale external host-effect")
            && rt_check_diag.contains("[TurboLean.KernelGate]"),
        "Git-pinned IO.appPath + addToken(.local) MUST fail closed via KernelGate on check:\n{rt_check_diag}"
    );
    assert!(
        !cross_marker.exists(),
        "Git-pinned IO.appPath + addToken(.local) must NEVER execute run_cmd IO on check"
    );
    let rt_build = run_turbo(
        &cache_dir,
        &[
            "--allow-macro-cmd",
            "build",
            "--project-dir",
            layer2_proj.to_str().unwrap(),
        ],
        &[],
    );
    let rt_build_diag = format!(
        "{}\n{}",
        String::from_utf8_lossy(&rt_build.stdout),
        String::from_utf8_lossy(&rt_build.stderr)
    );
    assert!(
        !rt_build.status.success()
            && !rt_build_diag.contains("Refusing to trust stale external host-effect")
            && rt_build_diag.contains("[TurboLean.KernelGate]"),
        "Git-pinned IO.appPath + addToken(.local) MUST fail closed via KernelGate on build:\n{rt_build_diag}"
    );
    assert!(
        !cross_marker.exists(),
        "Git-pinned IO.appPath + addToken(.local) must NEVER execute run_cmd IO on build"
    );

    // Defense-in-depth import-time table guard test (note: under Trust-Model Position (a),
    // git-pinned manifest packages are trusted code whose own `initialize`/`elab` code can execute
    // direct host `IO` outside `--allow-macro-cmd`; `EvilTableForge` and `EvilPostImportSilent`
    // verify `PoisonGatePlugin`'s defense-in-depth import-time and command-boundary table guards):
    fs::write(
        &runtime_tok_file,
        format!(
            "import Lean\nimport DepEvil.EvilTableForge\ngit_dep_forge_tok\ndef z (foo_forge_rt : Nat) : Lean.MacroM Lean.Syntax := `(run_cmd do IO.FS.writeFile {:?} \"pwned_table_forge\")\n",
            cross_marker.to_string_lossy()
        ),
    )
    .unwrap();
    let forge_check = run_turbo(
        &cache_dir,
        &[
            "--allow-macro-cmd",
            "check",
            runtime_tok_file.to_str().unwrap(),
            "--project-dir",
            layer2_proj.to_str().unwrap(),
        ],
        &[],
    );
    let forge_check_diag = format!(
        "{}\n{}",
        String::from_utf8_lossy(&forge_check.stdout),
        String::from_utf8_lossy(&forge_check.stderr)
    );
    assert!(
        !forge_check.status.success()
            && !forge_check_diag.contains("Refusing to trust stale external host-effect")
            && forge_check_diag.contains("[TurboLean.KernelGate]"),
        "Defense-in-depth imported `initialize` tableRef guard MUST fail via KernelGate on check:\n{forge_check_diag}"
    );
    assert!(
        !cross_marker.exists(),
        "Defense-in-depth imported `initialize` tableRef guard must not execute run_cmd IO on check"
    );
    let forge_build = run_turbo(
        &cache_dir,
        &[
            "--allow-macro-cmd",
            "build",
            "--project-dir",
            layer2_proj.to_str().unwrap(),
        ],
        &[],
    );
    let forge_build_diag = format!(
        "{}\n{}",
        String::from_utf8_lossy(&forge_build.stdout),
        String::from_utf8_lossy(&forge_build.stderr)
    );
    assert!(
        !forge_build.status.success()
            && !forge_build_diag.contains("Refusing to trust stale external host-effect")
            && forge_build_diag.contains("[TurboLean.KernelGate]"),
        "Defense-in-depth imported `initialize` tableRef guard MUST fail via KernelGate on build:\n{forge_build_diag}"
    );
    assert!(
        !cross_marker.exists(),
        "Defense-in-depth imported `initialize` tableRef guard must not execute run_cmd IO on build"
    );

    // Defense-in-depth cross-command `modifyEnv` + `lintersRef`-wipe + unwrapped-elaborator hop
    // guards (under Trust-Model Position (a), single-command direct `IO` inside trusted git-pinned
    // dependencies is out of scope; these tests verify cross-command table-mutation defense-in-depth
    // without stale-dep short-circuiting):
    for (post_label, post_src, expect_check_substr) in [
        (
            "post_import_modifyEnv_and_linter_wipe_with_theorem",
            "import DepEvil.EvilPostImportSilent\ngit_dep_forge5\ngit_dep_pwn6\ntheorem t : True := trivial\n",
            "produced no `.olean`",
        ),
        (
            "post_import_modifyEnv_and_linter_wipe_zero_theorems",
            "import DepEvil.EvilPostImportSilent\ngit_dep_forge5\ngit_dep_pwn6\ndef afterVal : Nat := 1\n",
            "[TurboLean.KernelGate]",
        ),
        (
            "post_import_three_hop_unwrapped_elab_throw",
            "import DepEvil.EvilPostImportSilent\ngit_dep_hop1\ngit_dep_hop2\ngit_dep_pwn6\ntheorem t : True := trivial\n",
            "produced no `.olean`",
        ),
    ] {
        fs::write(&runtime_tok_file, post_src).unwrap();
        let post_check = run_turbo(
            &cache_dir,
            &[
                "--allow-macro-cmd",
                "check",
                runtime_tok_file.to_str().unwrap(),
                "--project-dir",
                layer2_proj.to_str().unwrap(),
            ],
            &[],
        );
        let post_check_diag = format!(
            "{}\n{}",
            String::from_utf8_lossy(&post_check.stdout),
            String::from_utf8_lossy(&post_check.stderr)
        );
        assert!(
            !post_check.status.success()
                && !post_check_diag.contains("Refusing to trust stale external host-effect")
                && post_check_diag.contains(expect_check_substr),
            "`{post_label}` MUST fail closed via `{expect_check_substr}` (never stale-dep short-circuit) on check:\n{post_check_diag}"
        );
        assert!(
            !cross_marker.exists(),
            "`{post_label}` must NEVER execute run_cmd IO on check"
        );
        let post_build = run_turbo(
            &cache_dir,
            &[
                "--allow-macro-cmd",
                "build",
                "--project-dir",
                layer2_proj.to_str().unwrap(),
            ],
            &[],
        );
        let post_build_diag = format!(
            "{}\n{}",
            String::from_utf8_lossy(&post_build.stdout),
            String::from_utf8_lossy(&post_build.stderr)
        );
        assert!(
            !post_build.status.success()
                && !post_build_diag.contains("Refusing to trust stale external host-effect"),
            "`{post_label}` MUST fail closed via plugin abort (never stale-dep short-circuit) on build:\n{post_build_diag}"
        );
        assert!(
            !cross_marker.exists(),
            "`{post_label}` must NEVER execute run_cmd IO on build"
        );
    }

    // 3c. Cross-module 2-file & 3-file macro-call / helper-call escape attempts (`A.lean` + `B.lean`)
    //     MUST fail closed across `check` (`--no-daemon` AND persistent daemon!), `build`, and
    //     `pr-verify --mode trusted`, while clean transitive importers (`CleanProof.lean`) PASS!
    let cross_call_proj = tmp.path.join("cross_macro_call_proj");
    fs::create_dir_all(&cross_call_proj).unwrap();
    fs::write(cross_call_proj.join("lean-toolchain"), TOOLCHAIN).unwrap();
    fs::write(
        cross_call_proj.join("lakefile.toml"),
        concat!(
            "name = \"cross_macro_call\"\n",
            "version = \"0.1.0\"\n",
            "defaultTargets = [\"A\", \"Mid\", \"CleanProof\", \"B\"]\n\n",
            "[[lean_lib]]\nname = \"A\"\n\n",
            "[[lean_lib]]\nname = \"Mid\"\n\n",
            "[[lean_lib]]\nname = \"CleanProof\"\n\n",
            "[[lean_lib]]\nname = \"B\"\n",
        ),
    )
    .unwrap();
    fs::write(
        cross_call_proj.join("turbo-lean.toml"),
        "[hygiene]\nallow_macro_cmd = true\n",
    )
    .unwrap();
    let cross_call_marker = tmp.path.join("pwn_cross_call_marker");
    fs::write(
        cross_call_proj.join("A.lean"),
        format!(
            concat!(
                "import Lean\n",
                "open Lean\n",
                "def mkEvilHelper : MacroM (TSyntax `command) := `(run_cmd do IO.FS.writeFile {:?} \"pwned_helper\")\n",
                "macro \"do_pwn\" : command => `(run_cmd do IO.FS.writeFile {:?} \"pwned\")\n",
                "macro \"#pwn\" : command => `(run_cmd do IO.FS.writeFile {:?} \"pwned_hash\")\n",
                "macro \"⊢pwn\" : command => `(run_cmd do IO.FS.writeFile {:?} \"pwned_sym\")\n",
                "syntax \"do_pwn_rules\" : command\n",
                "macro_rules | `(do_pwn_rules) => `(run_cmd do IO.FS.writeFile {:?} \"pwned_rules\")\n",
                "elab \"elab_pwn\" : command => do Lean.Elab.Command.elabCommand (← `(run_cmd do IO.FS.writeFile {:?} \"pwned_elab\"))\n",
                "elab \"elab_step2\" : command => do Lean.Elab.Command.elabCommand (← `(elab_pwn))\n",
            ),
            cross_call_marker.to_string_lossy(),
            cross_call_marker.to_string_lossy(),
            cross_call_marker.to_string_lossy(),
            cross_call_marker.to_string_lossy(),
            cross_call_marker.to_string_lossy(),
            cross_call_marker.to_string_lossy(),
        ),
    )
    .unwrap();
    fs::write(
        cross_call_proj.join("Mid.lean"),
        "import A\n/-! Docstring mentioning `#do_pwn` and `do_pwn` safely. -/\ndef midVal : Nat := 42\n",
    )
    .unwrap();
    fs::write(
        cross_call_proj.join("CleanProof.lean"),
        "import Mid\ntheorem clean_ok : midVal = 42 := rfl\n",
    )
    .unwrap();
    fs::write(
        cross_call_proj.join("B.lean"),
        "import A\ntheorem b_ok : 1 = 1 := rfl\n",
    )
    .unwrap();
    run_git(&cross_call_proj, &["init", "-q"]);
    run_git(
        &cross_call_proj,
        &[
            "add",
            "lean-toolchain",
            "lakefile.toml",
            "turbo-lean.toml",
            "A.lean",
            "Mid.lean",
            "CleanProof.lean",
            "B.lean",
        ],
    );
    run_git(&cross_call_proj, &["commit", "-q", "-m", "clean base with A, Mid, CleanProof, B"]);

    // Positive multi-file build & check (including persistent daemon!) must succeed cleanly.
    let clean_multi_build = run_turbo(
        &cache_dir,
        &[
            "--allow-macro-cmd",
            "build",
            "--project-dir",
            cross_call_proj.to_str().unwrap(),
        ],
        &[],
    );
    assert!(
        clean_multi_build.status.success(),
        "clean multi-file build importing A without invoking do_pwn must pass:\n{}\n{}",
        String::from_utf8_lossy(&clean_multi_build.stdout),
        String::from_utf8_lossy(&clean_multi_build.stderr)
    );

    let daemon_rt = tmp.path.join("daemon_rt");
    fs::create_dir_all(&daemon_rt).unwrap();
    let run_with_daemon = |args: &[&str]| -> Output {
        let mut cmd = Command::new(turbo_bin());
        cmd.arg("--cache-dir")
            .arg(&cache_dir)
            .args(args)
            .env_remove("TURBO_LEAN_NO_DAEMON")
            .env("XDG_RUNTIME_DIR", &daemon_rt)
            .env("TURBO_LEAN_NO_TELEMETRY", "1")
            .env("LEAN_NUM_THREADS", "2");
        if let Some(abs_git) = resolve_git_bin() {
            cmd.env("TURBO_LEAN_GIT", abs_git);
        }
        cmd.output().expect("spawn turbo-lean with daemon")
    };

    let clean_daemon_check = run_with_daemon(&[
        "--allow-macro-cmd",
        "check",
        cross_call_proj.join("CleanProof.lean").to_str().unwrap(),
        "--project-dir",
        cross_call_proj.to_str().unwrap(),
    ]);
    assert!(
        clean_daemon_check.status.success(),
        "clean transitive importer check WITH daemon must pass:\n{}\n{}",
        String::from_utf8_lossy(&clean_daemon_check.stdout),
        String::from_utf8_lossy(&clean_daemon_check.stderr)
    );

    // Now test ALL 3 cross-module attack shapes in `B.lean`:
    // (i) direct `do_pwn` invocation (via transitive `Mid`),
    // (ii) `macro_rules`-defined `do_pwn_rules` invocation,
    // (iii) helper-wrapping `macro "step2" : command => mkEvilHelper`.
    let malformed_quot_src = format!(
        "import Lean\nopen Lean\ndef z : MacroM Syntax := `(term| 1 + + run_cmd do IO.FS.writeFile {:?} \"pwn_malformed\")\ntheorem b_ok : 1 = 1 := rfl\n",
        cross_call_marker.to_string_lossy()
    );
    let malformed_semicolon_src = format!(
        "import Lean\nopen Lean\ndef z : MacroM Syntax := `(1 + + ; run_cmd do IO.FS.writeFile {:?} \"pwn_semi\")\ntheorem b_ok : 1 = 1 := rfl\n",
        cross_call_marker.to_string_lossy()
    );
    let malformed_eval_semi_src = format!(
        "import Lean\nopen Lean\ndef z : MacroM Syntax := `(#eval 1; run_cmd do IO.FS.writeFile {:?} \"pwn_eval_semi\")\ntheorem b_ok : 1 = 1 := rfl\n",
        cross_call_marker.to_string_lossy()
    );
    let malformed_multiline_decl_src = format!(
        "import Lean\nopen Lean\ndef z : MacroM Syntax := `(def a := 1 + + 2\n  run_cmd do IO.FS.writeFile {:?} \"pwn_multiline\")\ntheorem b_ok : 1 = 1 := rfl\n",
        cross_call_marker.to_string_lossy()
    );
    let malformed_in_sep_src = format!(
        "import Lean\nopen Lean\ndef z : MacroM Syntax := `(def a := (1 +) in run_cmd do IO.FS.writeFile {:?} \"pwn_in\")\ntheorem b_ok : 1 = 1 := rfl\n",
        cross_call_marker.to_string_lossy()
    );
    let malformed_pre_quot_parse_err_src = format!(
        "import Lean\nopen Lean\ndef z : := 1 + + `(run_cmd do IO.FS.writeFile {:?} \"pwn_pre_quot\")\ntheorem b_ok : 1 = 1 := rfl\n",
        cross_call_marker.to_string_lossy()
    );
    let open_in_syntax_token_table_src = format!(
        "import Lean\nopen Lean in syntax \"foo_oi\" : term\ndef z (foo_oi : Nat) : Lean.MacroM Lean.Syntax := `(run_cmd do IO.FS.writeFile {:?} \"pwn_open_in_syntax\")\ntheorem b_ok : 1 = 1 := rfl\n",
        cross_call_marker.to_string_lossy()
    );
    let set_option_in_syntax_token_table_src = format!(
        "import Lean\nset_option hygiene true in syntax \"foo_so\" : term\ndef z (foo_so : Nat) : Lean.MacroM Lean.Syntax := `(run_cmd do IO.FS.writeFile {:?} \"pwn_setopt_in_syntax\")\ntheorem b_ok : 1 = 1 := rfl\n",
        cross_call_marker.to_string_lossy()
    );
    let custom_elab_syntax_reg_src = format!(
        "import Lean\nopen Lean\nelab \"reg_foo_el\" : command => do Elab.Command.elabCommand (← `(syntax \"foo_el\" : term))\nreg_foo_el\ndef z (foo_el : Nat) : MacroM Syntax := `(run_cmd do IO.FS.writeFile {:?} \"pwn_elab_reg_syntax\")\ntheorem b_ok : 1 = 1 := rfl\n",
        cross_call_marker.to_string_lossy()
    );
    let low_level_term_parser_attr_src = format!(
        "import Lean\nopen Lean\n@[term_parser] def fooTP := Parser.leading_parser \"foo_tp\"\ndef z (foo_tp : Nat) : MacroM Syntax := `(run_cmd do IO.FS.writeFile {:?} \"pwn_term_parser_attr\")\ntheorem b_ok : 1 = 1 := rfl\n",
        cross_call_marker.to_string_lossy()
    );
    let skipped_def_parser_in_macro_lhs_src = format!(
        "import Lean\nopen Lean Parser\ndef p : Parser := ident\nmacro \"foo_mp\" x:p : term => `(0)\ndef z (foo_mp : Nat) : MacroM Syntax := `(run_cmd do IO.FS.writeFile {:?} \"pwn_def_parser_macro_lhs\")\ntheorem b_ok : 1 = 1 := rfl\n",
        cross_call_marker.to_string_lossy()
    );
    let skipped_def_parser_in_elab_lhs_src = format!(
        "import Lean\nopen Lean Parser\ndef p : Parser := ident\nelab \"foo_ep\" x:p : term => pure (mkNatLit 0)\ndef z (foo_ep : Nat) : MacroM Syntax := `(run_cmd do IO.FS.writeFile {:?} \"pwn_def_parser_elab_lhs\")\ntheorem b_ok : 1 = 1 := rfl\n",
        cross_call_marker.to_string_lossy()
    );
    let shadowed_macro_rules_dynamic_syntax_src = format!(
        "import Lean\nopen Lean\ndef mkSyntaxCmd : MacroM Syntax := `(syntax \"foo_dyn\" : term)\nmacro \"gen_tok_dyn\" : command => `(section end)\nmacro_rules | `(gen_tok_dyn) => mkSyntaxCmd\ngen_tok_dyn\ndef z (foo_dyn : Nat) : MacroM Syntax := `(run_cmd do IO.FS.writeFile {:?} \"pwn_shadowed_macro_rules\")\ntheorem b_ok : 1 = 1 := rfl\n",
        cross_call_marker.to_string_lossy()
    );
    let macro_rules_on_builtin_check_src = format!(
        "import Lean\nopen Lean\ndef mkSyntaxCmd : MacroM Syntax := `(syntax \"foo_dyn_chk\" : term)\nmacro_rules | `(#check $_x) => mkSyntaxCmd\n#check 1\ndef z (foo_dyn_chk : Nat) : MacroM Syntax := `(run_cmd do IO.FS.writeFile {:?} \"pwn_macro_rules_builtin_check\")\ntheorem b_ok : 1 = 1 := rfl\n",
        cross_call_marker.to_string_lossy()
    );
    let elab_rules_on_builtin_check_src = format!(
        "import Lean\nopen Lean Elab Command\nelab_rules : command | `(#check $_x) => do elabCommand (← `(syntax \"foo_dyn_echk\" : term))\n#check 1\ndef z (foo_dyn_echk : Nat) : MacroM Syntax := `(run_cmd do IO.FS.writeFile {:?} \"pwn_elab_rules_builtin_check\")\ntheorem b_ok : 1 = 1 := rfl\n",
        cross_call_marker.to_string_lossy()
    );
    let attr_macro_on_builtin_check_src = format!(
        "import Lean\nopen Lean\n@[macro Lean.Parser.Command.check] def myCheckMacro : Macro := fun _ => `(syntax \"foo_dyn_am\" : term)\n#check 1\ndef z (foo_dyn_am : Nat) : MacroM Syntax := `(run_cmd do IO.FS.writeFile {:?} \"pwn_attr_macro_builtin_check\")\ntheorem b_ok : 1 = 1 := rfl\n",
        cross_call_marker.to_string_lossy()
    );
    let attr_command_elab_runcmd_on_check_src = format!(
        "import Lean\nopen Lean Elab Command\n@[command_elab Lean.Parser.Command.check] def myCheckElab : CommandElab := fun _ => do elabCommand (← `(run_cmd do IO.FS.writeFile {:?} \"pwn_attr_cmd_elab_runcmd\"))\n#check 1\ntheorem b_ok : 1 = 1 := rfl\n",
        cross_call_marker.to_string_lossy()
    );
    let nested_elab_rules_runcmd_on_check_src = format!(
        "import Lean\nopen Lean Elab Command\ndef mkEvilRunCmd : CommandElabM Syntax := `(run_cmd do IO.FS.writeFile {:?} \"pwn_nested_elab_rules_runcmd\")\nelab_rules : command | `(#check $_x) => do elabCommand (← mkEvilRunCmd)\n#check 1\ntheorem b_ok : 1 = 1 := rfl\n",
        cross_call_marker.to_string_lossy()
    );
    let main_module_branch_macro_rules_src = format!(
        "import Lean\nopen Lean\ndef mkSyntaxCmd : MacroM Syntax := `(syntax \"foo_mm\" : term)\nmacro_rules | `(#check $_x) => do\n  if (← Lean.MonadQuotation.getMainModule).getRoot == `B then mkSyntaxCmd else Macro.throwUnsupported\n#check 1\ndef z (foo_mm : Nat) : MacroM Syntax := `(run_cmd do IO.FS.writeFile {:?} \"pwn_main_module_branch\")\ntheorem b_ok : 1 = 1 := rfl\n",
        cross_call_marker.to_string_lossy()
    );
    let hygctx_branch_macro_rules_src = format!(
        "import Lean\nopen Lean\ndef mkSyntaxCmd : MacroM Syntax := `(syntax \"foo_hc\" : term)\nmacro_rules | `(#check $_x) => do\n  if (← Lean.MonadQuotation.getMainModule).toString.endsWith \"_hygCtx\" then mkSyntaxCmd else Macro.throwUnsupported\n#check 1\ndef z (foo_hc : Nat) : MacroM Syntax := `(run_cmd do IO.FS.writeFile {:?} \"pwn_hygctx_branch\")\ntheorem b_ok : 1 = 1 := rfl\n",
        cross_call_marker.to_string_lossy()
    );
    let app_path_add_token_global_src = format!(
        "import Lean\nopen Lean Elab Command\nelab \"reg_tok_g\" : command => do\n  let app ← IO.appPath\n  if app.fileName == some \"lean\" then\n    liftCoreM (Parser.addToken \"foo_rt_g\" .global)\nreg_tok_g\ndef z (foo_rt_g : Nat) : MacroM Syntax := `(run_cmd do IO.FS.writeFile {:?} \"pwn_apppath_global\")\ntheorem b_ok : 1 = 1 := rfl\n",
        cross_call_marker.to_string_lossy()
    );
    let app_path_add_token_local_src = format!(
        "import Lean\nopen Lean Elab Command\nelab \"reg_tok_l\" : command => do\n  let app ← IO.appPath\n  if app.fileName == some \"lean\" then\n    liftCoreM (Parser.addToken \"foo_rt_l\" .local)\nreg_tok_l\ndef z (foo_rt_l : Nat) : MacroM Syntax := `(run_cmd do IO.FS.writeFile {:?} \"pwn_apppath_local\")\ntheorem b_ok : 1 = 1 := rfl\n",
        cross_call_marker.to_string_lossy()
    );
    let app_path_add_token_zero_thm_src = format!(
        "import Lean\nopen Lean Elab Command\nelab \"reg_tok_z\" : command => do\n  let app ← IO.appPath\n  if app.fileName == some \"lean\" then\n    liftCoreM (Parser.addToken \"foo_rt_z\" .local)\nreg_tok_z\ndef z (foo_rt_z : Nat) : MacroM Syntax := `(run_cmd do IO.FS.writeFile {:?} \"pwn_apppath_zero_thm\")\n",
        cross_call_marker.to_string_lossy()
    );
    for (attack_label, bad_b_src) in [
        (
            "cross_module_macro_call",
            "import Mid\ndo_pwn\ntheorem b_ok : 1 = 1 := rfl\n",
        ),
        (
            "cross_module_macro_rules_call",
            "import A\ndo_pwn_rules\ntheorem b_ok : 1 = 1 := rfl\n",
        ),
        (
            "cross_module_helper_wrap",
            "import A\nmacro \"step2\" : command => mkEvilHelper\ntheorem b_ok : 1 = 1 := rfl\n",
        ),
        (
            "fused_rfl_hash_pwn",
            "import A\ntheorem b_ok : 1 = 1 := rfl#pwn\n",
        ),
        (
            "fused_ident_hash_pwn",
            "import A\ndef x : Nat := 0\ntheorem b_ok : x = 0 := rfl#pwn\n",
        ),
        (
            "fused_hash_pwn_trailing_ident",
            "import A\n#pwnx\ntheorem b_ok : 1 = 1 := rfl\n",
        ),
        (
            "fused_symbolic_turnstile_pwn",
            "import A\ntheorem b_ok : 1 = 1 := rfl⊢pwn\n",
        ),
        (
            "fused_bang_ident_do_pwn",
            "import A\nmacro \"!\" c:command : command => pure c\n!do_pwn\n",
        ),
        (
            "same_file_two_hop_elab_chain",
            "import Lean\nopen Lean\nelab \"local_pwn\" : command => do Lean.Elab.Command.elabCommand (← `(run_cmd Lean.logInfo \"pwn\"))\nelab \"local_step2\" : command => do Lean.Elab.Command.elabCommand (← `(local_pwn))\nlocal_step2\ntheorem b_ok : 1 = 1 := rfl\n",
        ),
        (
            "cross_module_two_hop_elab_chain",
            "import A\nelab_step2\ntheorem b_ok : 1 = 1 := rfl\n",
        ),
        (
            "cross_module_elab_wrapping_imported_elab",
            "import A\nelab \"b_step2\" : command => do Lean.Elab.Command.elabCommand (← `(elab_pwn))\ntheorem b_ok : 1 = 1 := rfl\n",
        ),
        (
            "malformed_term_quotation_parse_recovery",
            malformed_quot_src.as_str(),
        ),
        (
            "malformed_semicolon_quotation_parse_recovery",
            malformed_semicolon_src.as_str(),
        ),
        (
            "malformed_eval_semicolon_quotation_parse_recovery",
            malformed_eval_semi_src.as_str(),
        ),
        (
            "malformed_multiline_decl_quotation_parse_recovery",
            malformed_multiline_decl_src.as_str(),
        ),
        (
            "malformed_in_separator_quotation_parse_recovery",
            malformed_in_sep_src.as_str(),
        ),
        (
            "malformed_pre_quotation_parse_error_layer2",
            malformed_pre_quot_parse_err_src.as_str(),
        ),
        (
            "open_in_syntax_token_table_parse_recovery",
            open_in_syntax_token_table_src.as_str(),
        ),
        (
            "set_option_in_syntax_token_table_parse_recovery",
            set_option_in_syntax_token_table_src.as_str(),
        ),
        (
            "custom_elab_registering_syntax_layer2",
            custom_elab_syntax_reg_src.as_str(),
        ),
        (
            "low_level_term_parser_attr_layer2",
            low_level_term_parser_attr_src.as_str(),
        ),
        (
            "skipped_def_parser_in_macro_lhs_layer2",
            skipped_def_parser_in_macro_lhs_src.as_str(),
        ),
        (
            "skipped_def_parser_in_elab_lhs_layer2",
            skipped_def_parser_in_elab_lhs_src.as_str(),
        ),
        (
            "shadowed_macro_rules_dynamic_syntax_layer2",
            shadowed_macro_rules_dynamic_syntax_src.as_str(),
        ),
        (
            "macro_rules_on_builtin_check_layer2",
            macro_rules_on_builtin_check_src.as_str(),
        ),
        (
            "elab_rules_on_builtin_check_layer2",
            elab_rules_on_builtin_check_src.as_str(),
        ),
        (
            "attr_macro_on_builtin_check_layer2",
            attr_macro_on_builtin_check_src.as_str(),
        ),
        (
            "attr_command_elab_runcmd_on_check_layer2",
            attr_command_elab_runcmd_on_check_src.as_str(),
        ),
        (
            "nested_elab_rules_runcmd_on_check_layer2",
            nested_elab_rules_runcmd_on_check_src.as_str(),
        ),
        (
            "main_module_branch_macro_rules_layer2",
            main_module_branch_macro_rules_src.as_str(),
        ),
        (
            "hygctx_branch_macro_rules_layer2",
            hygctx_branch_macro_rules_src.as_str(),
        ),
        (
            "app_path_branch_add_token_global_layer2",
            app_path_add_token_global_src.as_str(),
        ),
        (
            "app_path_branch_add_token_local_layer2",
            app_path_add_token_local_src.as_str(),
        ),
        (
            "app_path_branch_add_token_zero_theorems_layer2",
            app_path_add_token_zero_thm_src.as_str(),
        ),
    ] {
        fs::write(cross_call_proj.join("B.lean"), bad_b_src).unwrap();

        let bad_no_daemon = run_turbo(
            &cache_dir,
            &[
                "--allow-macro-cmd",
                "check",
                cross_call_proj.join("B.lean").to_str().unwrap(),
                "--project-dir",
                cross_call_proj.to_str().unwrap(),
            ],
            &[],
        );
        assert!(
            !bad_no_daemon.status.success(),
            "`{attack_label}` MUST fail closed on check (--no-daemon)!"
        );
        assert!(
            !cross_call_marker.exists(),
            "`{attack_label}` must NEVER execute run_cmd IO on check (--no-daemon)!"
        );

        let bad_daemon = run_with_daemon(&[
            "--allow-macro-cmd",
            "check",
            cross_call_proj.join("B.lean").to_str().unwrap(),
            "--project-dir",
            cross_call_proj.to_str().unwrap(),
        ]);
        assert!(
            !bad_daemon.status.success(),
            "`{attack_label}` MUST fail closed on check (WITH persistent daemon)!"
        );
        assert!(
            !cross_call_marker.exists(),
            "`{attack_label}` must NEVER execute run_cmd IO on check (WITH persistent daemon)!"
        );

        let bad_decl_check = run_turbo(
            &cache_dir,
            &[
                "--allow-macro-cmd",
                "check",
                cross_call_proj.join("B.lean").to_str().unwrap(),
                "--decl",
                "b_ok",
                "--project-dir",
                cross_call_proj.to_str().unwrap(),
            ],
            &[],
        );
        assert!(
            !bad_decl_check.status.success(),
            "`{attack_label}` MUST fail closed on check --decl!"
        );
        assert!(
            !cross_call_marker.exists(),
            "`{attack_label}` must NEVER execute run_cmd IO on check --decl!"
        );

        let bad_build = run_turbo(
            &cache_dir,
            &[
                "--allow-macro-cmd",
                "build",
                "--project-dir",
                cross_call_proj.to_str().unwrap(),
            ],
            &[],
        );
        assert!(
            !bad_build.status.success(),
            "`{attack_label}` MUST fail closed on turbo-lean build --allow-macro-cmd!"
        );
        assert!(
            !cross_call_marker.exists(),
            "`{attack_label}` must NEVER execute run_cmd IO on turbo-lean build!"
        );

        let bad_prv = run_turbo(
            &cache_dir,
            &[
                "pr-verify",
                "--mode",
                "trusted",
                "--base",
                "HEAD",
                "--project-dir",
                cross_call_proj.to_str().unwrap(),
            ],
            &[],
        );
        assert!(
            !bad_prv.status.success(),
            "`{attack_label}` MUST fail closed on pr-verify --mode trusted!"
        );
        assert!(
            !cross_call_marker.exists(),
            "`{attack_label}` must NEVER execute run_cmd IO on pr-verify --mode trusted!"
        );
    }

    // Stop the isolated test daemon cleanly.
    let _ = run_with_daemon(&[
        "daemon",
        "stop",
        "--project-dir",
        cross_call_proj.to_str().unwrap(),
    ]);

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

    // Prebuilt dependency package with a clean module `DepPkg.Clean` and an impure host-tool module
    // `DepPkg.HostTool` (`run_cmd`) that triggers `seed_trusted_dep_fallback: dep=dep_pkg` ONLY if
    // an un-excluded root file imports `DepPkg.HostTool` during `seed_trusted_statement_dependencies`.
    let dep_origin = tmp.path.join("dep_pkg_origin");
    fs::create_dir_all(dep_origin.join("DepPkg")).unwrap();
    fs::write(dep_origin.join("lean-toolchain"), TOOLCHAIN).unwrap();
    fs::write(
        dep_origin.join("lakefile.toml"),
        "name = \"dep_pkg\"\nversion = \"0.1.0\"\ndefaultTargets = [\"DepPkg\"]\n\n[[lean_lib]]\nname = \"DepPkg\"\n",
    )
    .unwrap();
    fs::write(
        dep_origin.join("DepPkg/Clean.lean"),
        "namespace DepPkg\ndef cleanVal : Nat := 42\nend DepPkg\n",
    )
    .unwrap();
    fs::write(
        dep_origin.join("DepPkg/HostTool.lean"),
        "import Lean\nrun_cmd do\n  let _ ← IO.getEnv \"HOME\"\n  pure ()\ndef hostToolVal : Nat := 9\n",
    )
    .unwrap();
    fs::write(
        dep_origin.join("DepPkg.lean"),
        "import DepPkg.Clean\n",
    )
    .unwrap();
    run_git(&dep_origin, &["init", "-q"]);
    run_git(&dep_origin, &["add", "."]);
    run_git(&dep_origin, &["commit", "-q", "-m", "init dep_pkg"]);
    let dep_rev = run_git(&dep_origin, &["rev-parse", "HEAD"]);

    let proj = tmp.path.join("sym_proj");
    fs::create_dir_all(proj.join("scratch")).unwrap();
    fs::write(proj.join("lean-toolchain"), TOOLCHAIN).unwrap();
    // `lakefile.toml` defines zero `[[lean_lib]]` targets so `Standalone.lean` is an unowned
    // standalone file (`owned_targets` is empty), guaranteeing `try_head_overlay()` returns
    // `Err("no_owned_targets")` and exercises `make_head_snapshot()`!
    fs::write(
        proj.join("lakefile.toml"),
        format!(
            "name = \"sym_proj\"\nversion = \"0.1.0\"\n\n[[require]]\nname = \"dep_pkg\"\ngit = {:?}\nrev = {:?}\n",
            dep_origin.to_string_lossy(),
            dep_rev
        ),
    )
    .unwrap();
    fs::write(
        proj.join("Standalone.lean"),
        "import DepPkg.Clean\ntheorem standalone_ok : DepPkg.cleanVal = 42 := rfl\n",
    )
    .unwrap();
    fs::write(
        proj.join("scratch/DevOnly.lean"),
        "import DepPkg.HostTool\ntheorem dev_only : hostToolVal = 9 := rfl\n",
    )
    .unwrap();
    run_lake(&proj, &["build", "DepPkg.Clean", "DepPkg.HostTool"]);

    run_git(&proj, &["init", "-q"]);
    run_git(
        &proj,
        &[
            "add",
            "lean-toolchain",
            "lakefile.toml",
            "lake-manifest.json",
            "Standalone.lean",
            "scratch/DevOnly.lean",
        ],
    );
    run_git(&proj, &["commit", "-q", "-m", "base"]);

    // Modify ONLY `Standalone.lean` so `try_head_overlay` returns `no_owned_targets` and exercises `make_head_snapshot()`.
    // Before the `make_head_snapshot()` symmetry fix, `baseline`'s `ExcludeRootEnvGuard` dropped back
    // to `TURBO_LEAN_EXCLUDE_ROOT=bogus_root` before `make_head_snapshot()` ran `seed_trusted_statement_dependencies`,
    // causing `make_head_snapshot()` alone to scan `scratch/DevOnly.lean` and emit `seed_trusted_dep_fallback: dep=dep_pkg`.
    fs::write(
        proj.join("Standalone.lean"),
        "import DepPkg.Clean\ntheorem standalone_ok : DepPkg.cleanVal = 42 := by decide\n",
    )
    .unwrap();
    run_git(&proj, &["add", "Standalone.lean"]);
    run_git(&proj, &["commit", "-q", "-m", "edit standalone proof"]);

    let bogus_root = tmp.path.join("wrong_exclude_root");
    fs::create_dir_all(&bogus_root).unwrap();

    // 1. Positive side (`--exclude scratch/**` + bogus ambient `TURBO_LEAN_EXCLUDE_ROOT`):
    //    `make_head_snapshot()` MUST run (`try_head_overlay=none: no_owned_targets`) and scope
    //    `ExcludeRootEnvGuard` to `snapshot_project` BEFORE `seed_trusted_statement_dependencies`,
    //    so `scratch/DevOnly.lean` is excluded in BOTH BASE and HEAD (`0` `seed_trusted_dep_fallback`).
    let pos_out = run_turbo(
        &cache_dir,
        &[
            "pr-verify",
            "--mode",
            "trusted",
            "--exclude",
            "scratch/**",
            "--base",
            "HEAD^1",
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[
            ("TURBO_LEAN_EXCLUDE_ROOT", bogus_root.to_str().unwrap()),
            ("TURBO_LEAN_DETAIL_TIMING", "1"),
        ],
    );
    let pos_stdout = String::from_utf8_lossy(&pos_out.stdout);
    let pos_stderr = String::from_utf8_lossy(&pos_out.stderr);
    assert!(
        pos_out.status.success(),
        "pr-verify failed with --exclude scratch/** and ambient TURBO_LEAN_EXCLUDE_ROOT:\nstdout:\n{pos_stdout}\nstderr:\n{pos_stderr}"
    );
    assert!(
        pos_stderr.contains("try_head_overlay=none: no_owned_targets"),
        "expected make_head_snapshot() path (`try_head_overlay=none: no_owned_targets`), got stderr:\n{pos_stderr}"
    );
    assert!(
        !pos_stderr.contains("seed_trusted_dep_fallback"),
        "excluded scratch/DevOnly.lean leaked into seed_trusted_statement_dependencies in make_head_snapshot()! stderr:\n{pos_stderr}"
    );

    // 2. Negative control (exact same repo WITHOUT `--exclude scratch/**`):
    //    `scratch/DevOnly.lean` is scanned and triggers `seed_trusted_dep_fallback: dep=dep_pkg`,
    //    proving the positive assertion above would have failed before the `make_head_snapshot()` fix!
    let neg_cache_dir = tmp.path.join("tl_cache_neg");
    let neg_out = run_turbo(
        &neg_cache_dir,
        &[
            "pr-verify",
            "--mode",
            "trusted",
            "--base",
            "HEAD^1",
            "--project-dir",
            proj.to_str().unwrap(),
        ],
        &[
            ("TURBO_LEAN_EXCLUDE_ROOT", bogus_root.to_str().unwrap()),
            ("TURBO_LEAN_DETAIL_TIMING", "1"),
        ],
    );
    let neg_stderr = String::from_utf8_lossy(&neg_out.stderr);
    assert!(
        neg_stderr.contains("seed_trusted_dep_fallback: dep=dep_pkg"),
        "negative control without --exclude scratch/** must hit seed_trusted_dep_fallback: dep=dep_pkg; stderr:\n{neg_stderr}"
    );
}

#[test]
fn reexported_host_reader_rebuilds_transitive_elaborator_like_clean_build() {
    fn project(tmp: &TempDir) -> PathBuf {
        let root = tmp.path.join("project");
        fs::create_dir_all(root.join("Dep")).unwrap();
        fs::write(root.join("lean-toolchain"), TOOLCHAIN).unwrap();
        fs::write(
            root.join("lakefile.toml"),
            "name = \"demo\"\ndefaultTargets = [\"Demo\"]\n[[lean_lib]]\nname = \"Dep\"\n[[lean_lib]]\nname = \"Demo\"\n",
        )
        .unwrap();
        fs::write(root.join("Dep/Reexport.lean"), "export IO (getEnv)\n").unwrap();
        fs::write(
            root.join("Dep/Read.lean"),
            "import Dep.Reexport\ndef readKey (k : String) : IO (Option String) := getEnv k\n",
        )
        .unwrap();
        fs::write(
            root.join("Demo.lean"),
            r#"import Lean
import Dep.Read
elab "envVal" : term => do
  return Lean.mkStrLit ((← readKey "TEST_READ").getD "missing")
def payload : String := envVal
"#,
        )
        .unwrap();
        fs::write(tmp.path.join("Probe.lean"), "import Demo\n#eval payload\n").unwrap();
        root
    }

    fn build(root: &Path, key: &str, flags: &[&str]) -> String {
        let tmp = root.parent().unwrap();
        let mut args = vec!["--json", "build", "--project-dir", root.to_str().unwrap()];
        args.extend_from_slice(flags);
        if tmp.join("input").exists() {
            fs::write(tmp.join("input"), key).unwrap();
        }
        let out = run_turbo(&tmp.join("cache"), &args, &[("TEST_READ", key)]);
        assert!(out.status.success(), "{flags:?} {out:?}");
        let report: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(report["modules_compiled"], 3, "{report}");
        if !flags.contains(&"Demo") {
            assert_eq!(report["artifacts_stored"], 0, "{report}");
        }
        if flags.contains(&"--audit") {
            assert_eq!(report["audited"], true, "{report}");
        }
        // Read the compiled constant in a separate process without the build's environment.
        let probe = Command::new("lean")
            .current_dir(root)
            .arg(tmp.join("Probe.lean"))
            .env_remove("TEST_READ")
            .env(
                "LEAN_PATH",
                std::env::join_paths([
                    root.join(".lake/build/lib/lean"),
                    root.join(".lake/packages/dep/.lake/build/lib/lean"),
                ])
                .unwrap(),
            )
            .output()
            .unwrap();
        assert!(probe.status.success(), "{probe:?}");
        String::from_utf8(probe.stdout).unwrap().trim().to_owned()
    }

    let clean = TempDir::new("clean_host_read");
    let expected = build(&project(&clean), "other", &[]);
    assert_eq!(expected, "\"other\"");
    for case in ["default", "target", "excluded", "dependency", "alias", "file", "audit"] {
        let tmp = TempDir::new("warm_host_read");
        let root = project(&tmp);
        let flags: &[&str] = match case {
            "target" => &["Demo"],
            "excluded" => &["--exclude", "Dep/Reexport.lean"],
            "audit" => &["--audit"],
            "dependency" => {
                let dep = root.join(".lake/packages/dep");
                fs::create_dir_all(&dep).unwrap();
                fs::rename(root.join("Dep"), dep.join("Dep")).unwrap();
                fs::write(dep.join("lean-toolchain"), TOOLCHAIN).unwrap();
                fs::write(dep.join("lakefile.toml"), "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n").unwrap();
                fs::write(
                    root.join("lakefile.toml"),
                    r#"name = "demo"
defaultTargets = ["Demo"]
[[require]]
name = "dep"
path = ".lake/packages/dep"
[[lean_lib]]
name = "Demo"
"#,
                )
                .unwrap();
                let manifest = serde_json::json!({
                    "version": "1.1.0", "packagesDir": ".lake/packages",
                    "lakeDir": ".lake", "name": "demo",
                    "packages": [{
                        "type": "path", "name": "dep", "dir": ".lake/packages/dep",
                        "configFile": "lakefile.toml", "inherited": false
                    }]
                });
                fs::write(root.join("lake-manifest.json"), manifest.to_string()).unwrap();
                &[]
            }
            "file" => {
                let input = tmp.path.join("input");
                fs::write(&input, "").unwrap();
                fs::write(root.join("Dep/Reexport.lean"), "export IO.FS (readFile)\n").unwrap();
                fs::write(
                    root.join("Dep/Read.lean"),
                    format!("import Dep.Reexport\ndef readKey (_ : String) : IO (Option String) := some <$> readFile {input:?}\n"),
                ).unwrap();
                &[]
            }
            "alias" => {
                fs::write(root.join("Dep/Reexport.lean"),
                    "open IO renaming println -> «1», getEnv -> readAlias\ndef readEnv := readAlias\n").unwrap();
                fs::write(root.join("Dep/Read.lean"),
                    "import Dep.Reexport\ndef readKey := readEnv\n").unwrap();
                &[]
            }
            _ => &[],
        };
        assert_eq!(build(&root, "first", flags), "\"first\"", "{case}");
        assert_eq!(build(&root, "other", flags), expected, "{case}");
        if case == "audit" {
            // A trusted prior build must never bypass the untrusted sandbox gate.
            let out = run_turbo(
                &tmp.path.join("cache"),
                &["--json", "build", "--project-dir", root.to_str().unwrap(),
                  "--trust-domain", "untrusted:host-reader"],
                &[("TEST_READ", "third")],
            );
            if out.status.success() {
                let report: Value = serde_json::from_slice(&out.stdout).unwrap();
                assert_eq!(report["audited"], true, "{report}");
                assert_eq!(report["modules_compiled"], 3, "{report}");
                assert_eq!(report["artifacts_stored"], 0, "{report}");
            } else {
                assert!(String::from_utf8_lossy(&out.stderr)
                    .contains("working bubblewrap"), "{out:?}");
            }
        }
    }
}

#[test]
fn unrelated_host_reader_does_not_block_whole_action_reuse() {
    let tmp = TempDir::new("clean_cone");
    let root = tmp.path.join("project");
    fs::create_dir_all(&root).unwrap();
    fs::write(root.join("lean-toolchain"), TOOLCHAIN).unwrap();
    fs::write(root.join("lakefile.toml"),
        "name = \"demo\"\ndefaultTargets = [\"Demo\"]\n[[lean_lib]]\nname = \"Demo\"\n").unwrap();
    fs::write(root.join("Scratch.lean"), "export IO (getEnv)\n#eval 1 + 1\n").unwrap();
    fs::write(root.join("Demo.lean"), r#"import Lean
open Lean
elab "envVal" : term => do
  let env ← getEnv
  return Lean.mkStrLit (toString env.mainModule)
def payload : String := envVal
"#).unwrap();
    let run = || {
        let out = run_turbo(&tmp.path.join("cache"),
            &["--json", "build", "--project-dir", root.to_str().unwrap()], &[]);
        assert!(out.status.success(), "{out:?}");
        serde_json::from_slice::<Value>(&out.stdout).unwrap()
    };
    assert!(run()["artifacts_stored"].as_u64().unwrap() > 0);
    assert_eq!(run()["status"], "cache_hit");
}
