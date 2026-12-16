//! Native Lean 4 Project Configuration Resolver, Deterministic Module DAG Builder,
//! Direct `lean` Module Compiler, and Per-Module CAS (`module_unit`).
//!
//! Replaces runtime `lake build` invocations in `turbo-lean build` and `turbo-lean ci-verify`
//! with a Rust-owned module DAG orchestrator verified by C-ABI gates in `TurboLean.Kernel`:
//! - `turbo_spec_verify_static_lake_config`
//! - `turbo_spec_verify_dag_schedule_step`
//! - `turbo_spec_verify_module_cache_key`
//! - `turbo_spec_verify_module_artifact_set`
use crate::c_abi;
use crate::db::{BlobEntry, SingleflightOutcome, TurboStore};
use crate::lake_build;
use crate::splitter;
use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap, HashSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
#[cfg(test)]
use std::sync::Arc;
use std::sync::{Mutex, OnceLock};
use std::time::Instant;
use walkdir::WalkDir;
mod dag;
pub use self::dag::*;
mod freshness;
pub use self::freshness::*;
mod host_effects;
pub(crate) use self::host_effects::*;
mod publish;
pub use self::publish::*;
mod dep_cone;
pub use self::dep_cone::*;
mod prefetch;
pub(crate) use self::prefetch::*;
#[cfg(test)]
#[path = "../tests/support/lean_options.rs"]
pub(crate) mod option_cases;

#[cfg(test)]
mod tests {
    use super::*;
    /// Serialize native builds with tests that toggle `TURBO_LEAN_NO_WORKTREE_LINK`.
    fn native_build_env_guard() -> std::sync::MutexGuard<'static, ()> {
        crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner())
    }
    fn make_temp_test_dir(tag: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "turbo_lean_mod_builder_{}_{}_{}",
            tag,
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp test dir");
        dir
    }
    /// Build `proj` requiring a clean git-pinned dependency `dep_lint` whose `DepLint/*.lean` files
    /// are `files`. Returns `(proj, dep_checkout)`.
    fn make_git_pinned_lint_dep_project(
        dir: &Path,
        files: &[(&str, &str)],
    ) -> Result<(PathBuf, PathBuf)> {
        make_git_pinned_dep_project(
            dir,
            files,
            (
                "lakefile.toml",
                "name = \"dep_lint\"\ndefaultTargets = [\"DepLint\"]\n[[lean_lib]]\nname = \"DepLint\"\n",
            ),
            &[],
        )
    }

    /// `make_git_pinned_lint_dep_project` with the dependency's Lake config `(file name, text)`
    /// and extra git-tracked `(relative path, contents)` files.
    fn make_git_pinned_dep_project(
        dir: &Path,
        files: &[(&str, &str)],
        dep_config: (&str, &str),
        extra_files: &[(&str, &str)],
    ) -> Result<(PathBuf, PathBuf)> {
        let dep_origin = dir.join("dep_origin");
        let proj = dir.join("proj");
        let dep = proj.join(".lake/packages/dep_lint");
        fs::create_dir_all(dep_origin.join("DepLint"))?;
        fs::create_dir_all(proj.join("App"))?;
        let tc = "leanprover/lean4:v4.36.0\n";
        fs::write(dep_origin.join("lean-toolchain"), tc)?;
        fs::write(proj.join("lean-toolchain"), tc)?;
        fs::write(dep_origin.join(dep_config.0), dep_config.1)?;
        for (rel, body) in extra_files {
            let path = dep_origin.join(rel);
            fs::create_dir_all(path.parent().unwrap())?;
            fs::write(path, body)?;
        }
        let mut root_imports = String::new();
        for (name, body) in files {
            fs::write(dep_origin.join(format!("DepLint/{name}.lean")), body)?;
            root_imports.push_str(&format!("import DepLint.{name}\n"));
        }
        fs::write(dep_origin.join("DepLint.lean"), &root_imports)?;
        let git_bin = std::env::var_os("TURBO_LEAN_GIT")
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from("git"));
        for args in [
            vec!["init", "--quiet"],
            vec!["config", "user.email", "t@e.com"],
            vec!["config", "user.name", "T"],
            vec!["add", "."],
            vec!["commit", "--quiet", "-m", "init"],
        ] {
            let st = Command::new(&git_bin)
                .args(&args)
                .current_dir(&dep_origin)
                .status()?;
            anyhow::ensure!(st.success(), "git {args:?} failed");
        }
        let rev_out = Command::new(&git_bin)
            .args(["rev-parse", "HEAD"])
            .current_dir(&dep_origin)
            .output()?;
        let rev = String::from_utf8(rev_out.stdout)?.trim().to_string();
        // A `.git`-less trusted snapshot of the pinned revision (the production path for verified
        // snapshots): clean-pin status then does not depend on the host Git version.
        for entry in WalkDir::new(&dep_origin).into_iter().filter_map(|e| e.ok()) {
            let rel = entry.path().strip_prefix(&dep_origin)?;
            if rel.starts_with(".git") {
                continue;
            }
            let out = dep.join(rel);
            if entry.file_type().is_dir() {
                fs::create_dir_all(&out)?;
            } else {
                fs::copy(entry.path(), &out)?;
            }
        }
        mark_trusted_snapshot_git_pinned_dir(&dep, &rev);
        fs::write(
            proj.join("lakefile.toml"),
            format!(
                "name = \"app\"\ndefaultTargets = [\"App\"]\n[[require]]\nname = \"dep_lint\"\ngit = {:?}\nrev = {:?}\n[[lean_lib]]\nname = \"App\"\n",
                dep_origin.to_string_lossy(),
                rev
            ),
        )?;
        fs::write(
            proj.join("lake-manifest.json"),
            serde_json::json!({
                "version": "1.1.0",
                "packagesDir": ".lake/packages",
                "packages": [{
                    "type": "git", "scope": "", "name": "dep_lint",
                    "manifestFile": "lake-manifest.json", "rev": rev, "inherited": false,
                    "configFile": dep_config.0, "inputRev": rev,
                    "url": dep_origin.to_string_lossy()
                }]
            })
            .to_string(),
        )?;
        Ok((proj, dep))
    }

    fn dep_spec(cfg: &ProjectConfig, module: &str) -> DiscoveredModuleSpec {
        match resolve_import_site(cfg, module) {
            ImportSite::Module(s) => *s,
            _ => panic!("`{module}` must resolve to the git-pinned dependency source"),
        }
    }

    /// Mathlib `Linter.Header` shape: the host read lives in a `def` the linter calls, and the only
    /// import-time code is `initialize <ref> ← Mutex.new` plus `initialize addLinter`.
    const HEADER_LIKE_LINTER: &str = "import Lean\nopen Lean Elab Command Linter\n\nnamespace DepLint\n\n/-- Reads the library root. -/\ndef isInLibraryRoot (modName : Name) : IO Bool := do\n  let rootPath := (modName.getRoot.toString : System.FilePath).addExtension \"lean\"\n  if ← rootPath.pathExists then\n    let res ← IO.FS.readFile rootPath\n    return res.length > 0\n  else return false\n\ninitialize inLibraryRootMutex : IO.Ref (Option Bool) ← IO.mkRef none\n\ndef headerLinter : Linter where run := fun _stx => do\n  let v ← isInLibraryRoot `DepLint\n  if v then logInfo \"in root\"\n\ninitialize addLinter headerLinter\n\nend DepLint\n";

    #[test]
    fn test_host_effects_git_pinned_linter_only_dep_does_not_taint_and_external_oleans_untouched(
    ) -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("host_effects_pinned_linter");
        let (proj, dep) =
            make_git_pinned_lint_dep_project(&dir, &[("Header", HEADER_LIKE_LINTER)])?;
        fs::write(proj.join("App/Use.lean"), "import DepLint.Header\ndef x : Nat := 1\n")?;
        let cfg = resolve_project_config(&proj)?;
        let spec = dep_spec(&cfg, "DepLint.Header");
        assert!(
            is_git_pinned_manifest_package(&cfg, &spec),
            "fixture must be a clean git-pinned dependency"
        );
        assert!(
            !spec_source_has_disallowed_elab_host_effects(&cfg, &spec, HEADER_LIKE_LINTER),
            "a linter-only host read in a clean git-pinned dep must not taint importers"
        );
        // External `.olean`s of the dependency are never deleted by the purge.
        let ext_olean = spec.build_lib_lean_dir.join("DepLint/Header.olean");
        fs::create_dir_all(ext_olean.parent().unwrap())?;
        fs::write(&ext_olean, b"olean")?;
        let root_olean = proj.join(".lake/build/lib/lean/App/Use.olean");
        fs::create_dir_all(root_olean.parent().unwrap())?;
        fs::write(&root_olean, b"olean")?;
        let purged = purge_elab_host_effect_artifacts_in_closure(&cfg, &[String::from("App.Use")])?;
        assert!(!purged, "nothing in a linter-only closure may force a cache bypass");
        assert!(ext_olean.exists() && root_olean.exists());
        assert!(!path_in_project(&proj, &ext_olean));
        assert!(!spec_in_project(&cfg, &spec));
        assert!(path_in_project(&proj, &root_olean));
        assert!(dep.exists());
        unmark_trusted_snapshot_root(&dir);
        crate::zygote::purge_snapshot_dir(&dir);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// `[host_effects] trust` admits named modules of clean git-pinned dependencies whose host
    /// reads the project declares harmless (LeanSearchClient's `#leansearch` reads an env var in
    /// an `elab` body), and nothing else: untrusted modules and root modules stay refused/purged,
    /// and the trust list changes the kernel policy digest.
    #[test]
    fn test_host_effects_trust_admits_named_pinned_dep_modules_only() -> Result<()> {
        let _env_guard = native_build_env_guard();
        struct RestoreTrust(Option<String>);
        impl Drop for RestoreTrust {
            fn drop(&mut self) {
                match &self.0 {
                    Some(v) => std::env::set_var(crate::splitter::TRUSTED_HOST_EFFECTS_ENV, v),
                    None => std::env::remove_var(crate::splitter::TRUSTED_HOST_EFFECTS_ENV),
                }
            }
        }
        let _restore = RestoreTrust(std::env::var(crate::splitter::TRUSTED_HOST_EFFECTS_ENV).ok());
        let set_trust = |v: &str| std::env::set_var(crate::splitter::TRUSTED_HOST_EFFECTS_ENV, v);
        set_trust("");
        let dir = make_temp_test_dir("host_effects_trust");
        let search = "import Lean\nopen Lean Elab Command\n\nsyntax (name := leanSearch) \"#leansearch \" str : command\n\n@[command_elab leanSearch] def elabLeanSearch : CommandElab := fun _ => do\n  let url := (← IO.getEnv \"LEANSEARCHCLIENT_API_URL\").getD \"https://example.org\"\n  logInfo m!\"would query {url}\"\n";
        let bad = "import Lean\n\ninitialize shadow : String ← IO.FS.readFile \"/etc/shadow\"\n";
        let (proj, _dep) = make_git_pinned_lint_dep_project(
            &dir,
            &[
                ("Header", HEADER_LIKE_LINTER),
                ("Search", search),
                ("Bad", bad),
            ],
        )?;
        let use_src = |imports: &str| format!("{imports}\ndef x : Nat := 1\n");
        fs::write(proj.join("App/Use.lean"), use_src("import DepLint.Search"))?;
        let cfg = resolve_project_config(&proj)?;
        let spec = dep_spec(&cfg, "DepLint.Search");
        assert!(is_git_pinned_manifest_package(&cfg, &spec));
        let ext_olean = spec.build_lib_lean_dir.join("DepLint/Search.olean");
        fs::create_dir_all(ext_olean.parent().unwrap())?;
        fs::write(&ext_olean, b"olean")?;
        let root_olean = proj.join(".lake/build/lib/lean/App/Use.olean");
        fs::create_dir_all(root_olean.parent().unwrap())?;
        fs::write(&root_olean, b"olean")?;
        let purge =
            || purge_elab_host_effect_artifacts_in_closure(&cfg, &[String::from("App.Use")]);
        let default_digest = crate::splitter::current_kernel_policy_digest();

        // Untrusted: the env read in the `elab` body taints the module, and the closure is refused.
        assert!(spec_source_has_disallowed_elab_host_effects(
            &cfg, &spec, search
        ));
        let msg = format!("{:#}", purge().expect_err("untrusted host reader"));
        assert!(msg.contains("DepLint.Search"), "{msg}");

        // Trusted by name or by glob: admitted, nothing purged or bypassed, nothing deleted.
        for trust in ["DepLint.Search", "DepLint.*"] {
            set_trust(trust);
            assert!(!spec_source_has_disallowed_elab_host_effects(&cfg, &spec, search));
            assert!(!purge()?, "{trust}: a trusted closure needs no purge");
            assert!(ext_olean.exists() && root_olean.exists());
            assert_ne!(crate::splitter::current_kernel_policy_digest(), default_digest);
        }

        // An untrusted module of the same dependency is still refused beside a trusted one.
        set_trust("DepLint.Search");
        fs::write(
            proj.join("App/Use.lean"),
            use_src("import DepLint.Search\nimport DepLint.Bad"),
        )?;
        let msg = format!("{:#}", purge().expect_err("DepLint.Bad is not trusted"));
        assert!(msg.contains("DepLint.Bad") && !msg.contains("DepLint.Search"), "{msg}");

        // Trust never covers the root package: its host-reading module is still purged.
        set_trust("App.*,DepLint.*");
        fs::write(
            proj.join("App/Use.lean"),
            "import DepLint.Search\ninitialize s : String ← IO.FS.readFile \"/etc/hostname\"\n",
        )?;
        assert!(purge()?, "a host-reading root module must still be purged");
        assert!(!root_olean.exists());
        assert!(ext_olean.exists(), "external `.olean`s stay untouched");

        set_trust("");
        assert_eq!(crate::splitter::current_kernel_policy_digest(), default_digest);
        unmark_trusted_snapshot_root(&dir);
        crate::zygote::purge_snapshot_dir(&dir);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// Dependency cones end to end without the network: a trusted build of a git-pinned
    /// dependency publishes it as a cone, a fresh untrusted consumer installs the cone and builds
    /// its root module without compiling or replaying the dependency; a damaged cone, or one that
    /// cannot be materialized, is never trusted.
    #[test]
    fn test_dep_cone_publish_install_and_untrusted_build() -> Result<()> {
        let _env_guard = native_build_env_guard();
        struct ResetConeRoot;
        impl Drop for ResetConeRoot {
            fn drop(&mut self) {
                set_dep_cone_store_root(None);
            }
        }
        let _reset = ResetConeRoot;
        set_dep_cone_store_root(None);
        let dir = make_temp_test_dir("dep_cone_e2e");
        let (proj, dep) = make_git_pinned_lint_dep_project(
            &dir,
            &[
                ("ConeA", "def coneSeedA : Nat := 4141\n"),
                (
                    "ConeB",
                    "import DepLint.ConeA\ntheorem coneSeedB : coneSeedA + 1 = 4142 := rfl\n",
                ),
            ],
        )?;
        fs::write(proj.join("App.lean"), "import App.Use\n")?;
        fs::write(
            proj.join("App/Use.lean"),
            "import DepLint.ConeB\ntheorem use : coneSeedA = 4141 := rfl\n",
        )?;
        let dep_lib = dep.join(".lake/build/lib/lean");

        // Producer: a trusted build compiles and audits the dependency, then publishes it.
        let mut producer = TurboStore::open(Some(&dir.join("producer")))?;
        build_project_modules_native(&mut producer, &proj, &[], "trusted", 1, false, true, None)?;
        let cfg = resolve_project_config(&proj)?;
        let keys = dep_cone_keys(&cfg);
        assert_eq!(keys.len(), 1, "the git-pinned dependency has a cone key");
        let key = keys.values().next().unwrap().clone();
        assert_eq!(key.package, "dep_lint");
        let dag = build_module_dag_with_trust(&cfg, &[], false)?;
        let pubs = collect_dep_cone_publications(&producer, &cfg, &dag)?;
        let mut published: Vec<&str> = pubs.iter().map(|p| p.module.as_str()).collect();
        published.sort();
        assert_eq!(published, ["DepLint.ConeA", "DepLint.ConeB"]);
        assert!(pubs.iter().all(|p| p.key == key.key));
        assert!(
            is_dep_cone_entry(&dep_cone_entry_key(&key.key, "DepLint.ConeB"), &key.key, "DepLint.ConeB")
                && !is_dep_cone_entry(&dep_cone_entry_key(&key.key, "DepLint.ConeB"), &key.key, "DepLint.ConeA")
        );

        // Transport stand-in: stage the published bytes, as `cache pull` does after BLAKE3 checks.
        let stage = dir.join("stage");
        fs::create_dir_all(&stage)?;
        let mut modules = Vec::new();
        for p in &pubs {
            let mut files = BTreeMap::new();
            for (suffix, f, path) in &p.files {
                let staged = stage.join(&f.blake3);
                fs::copy(path, &staged)?;
                files.insert(suffix.clone(), (f.clone(), staged));
            }
            let csimp_posture = match &p.csimp_posture {
                Some(b) => Some(fs::read(producer.ensure_blob_uncompressed(&b.blob_hash)?)?),
                None => None,
            };
            modules.push(DepConeInstallModule {
                module: p.module.clone(),
                files,
                csimp_posture,
                env_digest: Some(p.env_digest.clone()),
            });
        }

        // Consumer: a fresh store and no dependency build outputs at all.
        fs::remove_dir_all(dep.join(".lake"))?;
        fs::remove_dir_all(proj.join(".lake/build"))?;
        let consumer_root = dir.join("consumer");
        let mut consumer = TurboStore::open(Some(&consumer_root))?;
        set_dep_cone_store_root(Some(&consumer_root));
        let ucfg = resolve_project_config_with_trust(&proj, true)?;
        assert_eq!(dep_cone_keys(&ucfg), keys, "both trust domains compute the same key");
        let rep = install_dep_cones(
            &mut consumer,
            &ucfg,
            DepConeSource::Pinned,
            BTreeMap::from([(key.key.clone(), modules.clone())]),
            &["untrusted:ci"],
        )?;
        assert_eq!((rep.cones, rep.modules, rep.replay_authority_rows), (1, 2, 2), "{rep:?}");
        assert!(rep.dropped_modules.is_empty());

        // The untrusted DAG takes both dependency modules from the cone, materialized into the
        // dependency's build directory, and builds no dependency node.
        let udag = build_module_dag_with_trust(&ucfg, &[], true)?;
        assert!(udag.nodes.keys().all(|m| m.starts_with("App")), "{:?}", udag.nodes.keys());
        let ext: Vec<&str> = udag.nodes["App.Use"]
            .external_olean_deps
            .iter()
            .map(|(m, _)| m.as_str())
            .collect();
        assert_eq!(ext, ["DepLint.ConeA", "DepLint.ConeB"]);
        assert!(dep_lib.join("DepLint/ConeB.olean").is_file());
        let report =
            build_project_modules_native(&mut consumer, &proj, &[], "untrusted:ci", 1, true, true, None)?;
        assert!(
            report.compiled_modules.iter().all(|m| m.starts_with("App")),
            "{:?}",
            report.compiled_modules
        );

        // Bytes in the dependency build directory that differ from the cone are replaced.
        fs::write(dep_lib.join("DepLint/ConeA.olean"), b"planted")?;
        build_module_dag_with_trust(&ucfg, &[], true)?;
        assert_ne!(fs::read(dep_lib.join("DepLint/ConeA.olean"))?, b"planted");

        // A file earlier on Lean's search path with the cone's root namespace would be loaded
        // instead of the checked cone file: refused.
        let shadow = proj.join(".lake/build/lib/lean/DepLint");
        fs::create_dir_all(&shadow)?;
        fs::write(shadow.join("ConeA.olean"), b"shadow")?;
        let err = build_module_dag_with_trust(&ucfg, &[], true).expect_err("shadowed cone module");
        assert!(format!("{err:#}").contains("instead of its cone file"), "{err:#}");
        fs::remove_dir_all(&shadow)?;

        // Authority is recorded only for the producer's exact closure environment, and cones a
        // working-tree-configured (local) pull installed are invisible to untrusted builds.
        let local_root = dir.join("local_consumer");
        let mut local = TurboStore::open(Some(&local_root))?;
        set_dep_cone_store_root(Some(&local_root));
        let wrong_env: Vec<DepConeInstallModule> = modules
            .iter()
            .cloned()
            .map(|mut m| {
                m.env_digest = Some("0".repeat(64));
                m
            })
            .collect();
        assert!(install_dep_cones(
            &mut local,
            &ucfg,
            DepConeSource::Local,
            BTreeMap::from([(key.key.clone(), wrong_env.clone())]),
            &["untrusted:ci"],
        )
        .is_err());
        let rep = install_dep_cones(
            &mut local,
            &cfg,
            DepConeSource::Local,
            BTreeMap::from([(key.key.clone(), wrong_env)]),
            &["trusted"],
        )?;
        assert_eq!((rep.replay_authority_rows, rep.modules_without_authority), (0, 2), "{rep:?}");
        // A pinned install whose producer environment differs records no authority either.
        let pinned_root = dir.join("pinned_mismatch");
        let mut pinned = TurboStore::open(Some(&pinned_root))?;
        set_dep_cone_store_root(Some(&pinned_root));
        let mismatched: Vec<DepConeInstallModule> = modules
            .iter()
            .cloned()
            .map(|mut m| {
                m.env_digest = Some("0".repeat(64));
                m
            })
            .collect();
        let rep = install_dep_cones(
            &mut pinned,
            &ucfg,
            DepConeSource::Pinned,
            BTreeMap::from([(key.key.clone(), mismatched)]),
            &["untrusted:ci"],
        )?;
        assert_eq!((rep.replay_authority_rows, rep.modules_without_authority), (0, 2), "{rep:?}");
        set_dep_cone_store_root(Some(&local_root));
        assert!(build_module_dag_with_trust(&ucfg, &[], true)?
            .nodes
            .contains_key("DepLint.ConeA"));
        assert!(!build_module_dag_with_trust(&cfg, &[], false)?
            .nodes
            .contains_key("DepLint.ConeA"));
        set_dep_cone_store_root(Some(&consumer_root));

        // A symlinked dependency build directory is never written through: the module would
        // have to be built, which a cone module never is.
        let elsewhere = dir.join("elsewhere");
        fs::create_dir_all(&elsewhere)?;
        fs::remove_dir_all(dep_lib.join("DepLint"))?;
        std::os::unix::fs::symlink(&elsewhere, dep_lib.join("DepLint"))?;
        let err = build_module_dag_with_trust(&ucfg, &[], true).expect_err("symlinked build dir");
        assert!(format!("{err:#}").contains("dependency cone"), "{err:#}");
        assert!(fs::read_dir(&elsewhere)?.next().is_none(), "nothing written through the symlink");
        fs::remove_file(dep_lib.join("DepLint"))?;

        // A damaged cone is not used at all: the dependency is built again.
        let cone_olean = consumer_root
            .join("dep-cones/pinned")
            .join(&key.key)
            .join("lib/lean/DepLint/ConeA.olean");
        let mut perm = fs::metadata(&cone_olean)?.permissions();
        #[allow(clippy::permissions_set_readonly_false)]
        perm.set_readonly(false);
        fs::set_permissions(&cone_olean, perm)?;
        let mut bytes = fs::read(&cone_olean)?;
        bytes.push(0);
        fs::write(&cone_olean, &bytes)?;
        let udag = build_module_dag_with_trust(&ucfg, &[], true)?;
        assert!(udag.nodes.contains_key("DepLint.ConeA"));

        unmark_trusted_snapshot_root(&dir);
        crate::zygote::purge_snapshot_dir(&dir);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// Cost 3 of the dependency-cone design: an untrusted build refuses a dependency library
    /// with a `needs` custom target (ProofWidgets' `widgetJsAll`), since it cannot run the recipe.
    /// The trusted producer reuses Lake's outputs of it (built with the recipe), replays them and
    /// publishes them as a cone; the untrusted consumer then builds without the refusal.
    #[test]
    fn test_dep_cone_admits_custom_target_dependency_in_untrusted_build() -> Result<()> {
        let _env_guard = native_build_env_guard();
        struct ResetConeRoot;
        impl Drop for ResetConeRoot {
            fn drop(&mut self) {
                set_dep_cone_store_root(None);
            }
        }
        let _reset = ResetConeRoot;
        set_dep_cone_store_root(None);
        let dir = make_temp_test_dir("dep_cone_custom_target");
        let (proj, dep) = make_git_pinned_dep_project(
            &dir,
            &[("Widget", "def widgetSeed : Nat := 9157\n")],
            (
                "lakefile.lean",
                "import Lake\nopen Lake DSL\npackage dep_lint\ntarget widgetJsAll pkg : Unit :=\n  pure (.nil)\n@[default_target]\nlean_lib DepLint where\n  needs := #[widgetJsAll]\n",
            ),
            &[],
        )?;
        fs::write(proj.join("App.lean"), "import App.Use\n")?;
        fs::write(
            proj.join("App/Use.lean"),
            "import DepLint.Widget\ntheorem use : widgetSeed = 9157 := rfl\n",
        )?;
        let cfg = resolve_project_config(&proj)?;
        let ucfg = resolve_project_config_with_trust(&proj, true)?;
        let refusal = format!(
            "{:#}",
            build_module_dag_with_trust(&ucfg, &[], true).expect_err("untrusted refuses the recipe")
        );
        assert!(refusal.contains("widgetJsAll"), "{refusal}");

        // Producer: Lake builds the dependency (running the recipe), the trusted build reuses and
        // replays Lake's outputs, and publishes them.
        let lake = cfg.lean_bin.with_file_name("lake");
        let st = Command::new(&lake)
            .args(["build", "DepLint"])
            .current_dir(&dep)
            .env_remove("LEAN_PATH")
            .status()?;
        anyhow::ensure!(st.success(), "lake build of the dependency failed");
        let mut producer = TurboStore::open(Some(&dir.join("producer")))?;
        build_project_modules_native(&mut producer, &proj, &[], "trusted", 1, false, true, None)?;
        let dag = build_module_dag_with_trust(&cfg, &[], false)?;
        assert!(
            dag.nodes["App.Use"]
                .external_olean_deps
                .iter()
                .any(|(m, _)| m == "DepLint.Widget"),
            "the trusted build reuses Lake's `.olean`"
        );
        let pubs = collect_dep_cone_publications(&producer, &cfg, &dag)?;
        assert_eq!(
            pubs.iter().map(|p| p.module.as_str()).collect::<Vec<_>>(),
            ["DepLint.Widget"]
        );
        assert!(pubs[0].files.iter().any(|(s, _, _)| s == "trace"), "Lake sidecars travel too");
        let key = pubs[0].key.clone();
        let stage = dir.join("stage");
        fs::create_dir_all(&stage)?;
        let mut files = BTreeMap::new();
        for (suffix, f, path) in &pubs[0].files {
            let staged = stage.join(&f.blake3);
            fs::copy(path, &staged)?;
            files.insert(suffix.clone(), (f.clone(), staged));
        }

        // Consumer: fresh store, no dependency build; the untrusted build no longer refuses.
        fs::remove_dir_all(dep.join(".lake"))?;
        let consumer_root = dir.join("consumer");
        let mut consumer = TurboStore::open(Some(&consumer_root))?;
        set_dep_cone_store_root(Some(&consumer_root));
        let rep = install_dep_cones(
            &mut consumer,
            &ucfg,
            DepConeSource::Pinned,
            BTreeMap::from([(
                key,
                vec![DepConeInstallModule {
                    module: "DepLint.Widget".into(),
                    files,
                    csimp_posture: None,
                    env_digest: Some(pubs[0].env_digest.clone()),
                }],
            )]),
            &["untrusted:ci"],
        )?;
        assert_eq!(rep.replay_authority_rows, 1, "{rep:?}");
        let report =
            build_project_modules_native(&mut consumer, &proj, &[], "untrusted:ci", 1, true, true, None)?;
        assert!(
            report.compiled_modules.iter().all(|m| m.starts_with("App")),
            "{:?}",
            report.compiled_modules
        );

        unmark_trusted_snapshot_root(&dir);
        crate::zygote::purge_snapshot_dir(&dir);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// Mathlib/Verity shape: `dep_lint`'s `lake-manifest.json` lists an unimported git-pinned
    /// sibling `dep_cli` (0 modules in the cone) alongside an imported sibling `dep_used`.
    /// `install_dep_cones` + `dep_cone_set` must retain `dep_lint` and record replay authority for
    /// both `dep_used` and `dep_lint` despite `dep_cli` having no cone, while still dropping
    /// `dep_lint` fail-closed if `dep_used` (which `dep_lint` `.olean`-imports) is damaged.
    #[test]
    fn test_dep_cone_retains_authority_with_unimported_manifest_sibling_and_drops_missing_imported(
    ) -> Result<()> {
        let _env_guard = native_build_env_guard();
        struct ResetConeRoot;
        impl Drop for ResetConeRoot {
            fn drop(&mut self) {
                set_dep_cone_store_root(None);
            }
        }
        let _reset = ResetConeRoot;
        set_dep_cone_store_root(None);
        let dir = make_temp_test_dir("dep_cone_unimported_sibling");
        let (proj, dep_lint) = make_git_pinned_dep_project(
            &dir,
            &[("Top", "import DepUsed.Base\ndef topVal : Nat := usedVal + 1\n")],
            (
                "lakefile.toml",
                "name = \"dep_lint\"\ndefaultTargets = [\"DepLint\"]\n[[lean_lib]]\nname = \"DepLint\"\n",
            ),
            &[],
        )?;
        let packages_dir = proj.join(".lake/packages");
        let rev_cli = "1111111111111111111111111111111111111111";
        let rev_used = "2222222222222222222222222222222222222222";
        let dep_cli = packages_dir.join("dep_cli");
        let dep_used = packages_dir.join("dep_used");
        fs::create_dir_all(dep_cli.join("DepCli"))?;
        fs::create_dir_all(dep_used.join("DepUsed"))?;
        let tc = fs::read_to_string(proj.join("lean-toolchain"))?;
        fs::write(dep_cli.join("lean-toolchain"), &tc)?;
        fs::write(
            dep_cli.join("lakefile.toml"),
            "name = \"dep_cli\"\ndefaultTargets = [\"DepCli\"]\n[[lean_lib]]\nname = \"DepCli\"\n",
        )?;
        fs::write(dep_cli.join("DepCli/Unused.lean"), "def unusedCli : Nat := 9\n")?;
        mark_trusted_snapshot_git_pinned_dir(&dep_cli, rev_cli);

        fs::write(dep_used.join("lean-toolchain"), &tc)?;
        fs::write(
            dep_used.join("lakefile.toml"),
            "name = \"dep_used\"\ndefaultTargets = [\"DepUsed\"]\n[[lean_lib]]\nname = \"DepUsed\"\n",
        )?;
        fs::write(dep_used.join("DepUsed/Base.lean"), "def usedVal : Nat := 41\n")?;
        mark_trusted_snapshot_git_pinned_dir(&dep_used, rev_used);

        fs::write(
            dep_lint.join("lake-manifest.json"),
            serde_json::json!({
                "version": "1.1.0",
                "packagesDir": ".lake/packages",
                "name": "dep_lint",
                "lakeDir": ".lake",
                "packages": [
                    { "type": "git", "name": "dep_used", "rev": rev_used, "configFile": "lakefile.toml" },
                    { "type": "git", "name": "dep_cli", "rev": rev_cli, "configFile": "lakefile.toml" }
                ]
            })
            .to_string(),
        )?;
        let root_manifest: serde_json::Value =
            serde_json::from_slice(&fs::read(proj.join("lake-manifest.json"))?)?;
        let mut pkgs = root_manifest["packages"].as_array().unwrap().clone();
        pkgs.push(serde_json::json!({
            "type": "git", "scope": "", "name": "dep_used", "manifestFile": "lake-manifest.json",
            "rev": rev_used, "inherited": true, "configFile": "lakefile.toml", "inputRev": rev_used,
            "url": "https://example.invalid/dep_used"
        }));
        pkgs.push(serde_json::json!({
            "type": "git", "scope": "", "name": "dep_cli", "manifestFile": "lake-manifest.json",
            "rev": rev_cli, "inherited": true, "configFile": "lakefile.toml", "inputRev": rev_cli,
            "url": "https://example.invalid/dep_cli"
        }));
        fs::write(
            proj.join("lake-manifest.json"),
            serde_json::json!({
                "version": "1.1.0",
                "packagesDir": ".lake/packages",
                "name": "app",
                "lakeDir": ".lake",
                "packages": pkgs
            })
            .to_string(),
        )?;
        fs::write(proj.join("App.lean"), "import App.Use\n")?;
        fs::write(
            proj.join("App/Use.lean"),
            "import DepLint.Top\ntheorem t : topVal = 42 := rfl\n",
        )?;

        let mut producer = TurboStore::open(Some(&dir.join("producer")))?;
        build_project_modules_native(&mut producer, &proj, &[], "trusted", 1, false, true, None)?;
        let cfg = resolve_project_config(&proj)?;
        let dag = build_module_dag_with_trust(&cfg, &[], false)?;
        let pubs = collect_dep_cone_publications(&producer, &cfg, &dag)?;
        assert_eq!(pubs.len(), 2, "only DepUsed.Base and DepLint.Top are published");

        let stage = dir.join("stage");
        fs::create_dir_all(&stage)?;
        let mut by_key: BTreeMap<String, Vec<DepConeInstallModule>> = BTreeMap::new();
        for p in &pubs {
            let mut files = BTreeMap::new();
            for (suffix, f, path) in &p.files {
                let staged = stage.join(&f.blake3);
                fs::copy(path, &staged)?;
                files.insert(suffix.clone(), (f.clone(), staged));
            }
            by_key.entry(p.key.clone()).or_default().push(DepConeInstallModule {
                module: p.module.clone(),
                files,
                csimp_posture: None,
                env_digest: Some(p.env_digest.clone()),
            });
        }

        let _ = fs::remove_dir_all(dep_lint.join(".lake"));
        let _ = fs::remove_dir_all(dep_used.join(".lake"));
        let consumer_root = dir.join("consumer");
        let mut consumer = TurboStore::open(Some(&consumer_root))?;
        set_dep_cone_store_root(Some(&consumer_root));
        let ucfg = resolve_project_config_with_trust(&proj, true)?;
        let rep = install_dep_cones(
            &mut consumer,
            &ucfg,
            DepConeSource::Pinned,
            by_key,
            &["trusted"],
        )?;
        assert_eq!(
            (rep.cones, rep.modules, rep.replay_authority_rows, rep.modules_without_authority),
            (2, 2, 2, 0),
            "unimported sibling dep_cli must not drop dep_lint authority: {rep:?}"
        );
        let udag = build_module_dag_with_trust(&ucfg, &[], true)?;
        assert!(udag.nodes.keys().all(|m| m.starts_with("App")), "{:?}", udag.nodes.keys());

        let used_key = pubs
            .iter()
            .find(|p| p.module == "DepUsed.Base")
            .unwrap()
            .key
            .clone();
        let used_olean = consumer_root
            .join("dep-cones/pinned")
            .join(&used_key)
            .join("lib/lean/DepUsed/Base.olean");
        let mut perm = fs::metadata(&used_olean)?.permissions();
        #[allow(clippy::permissions_set_readonly_false)]
        perm.set_readonly(false);
        fs::set_permissions(&used_olean, perm)?;
        fs::write(&used_olean, b"corrupted")?;
        assert!(
            dep_cone_set(&ucfg).is_empty(),
            "damaging imported sibling dep_used must drop dep_lint as well"
        );

        unmark_trusted_snapshot_root(&dir);
        crate::zygote::purge_snapshot_dir(&dir);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// ProofWidgets shape: a pinned dependency library with a `needs` custom target turbo-lean cannot
    /// build, whose component embeds a git-tracked JS file with `include_str`. Without
    /// `[host_effects] trust` its Lake `.olean` is not reused, so the DAG reaches the
    /// custom-target refusal; the error then names the host-reading module and the trust list.
    #[test]
    fn test_custom_target_refusal_names_untrusted_host_reader_of_pinned_dep() -> Result<()> {
        let _env_guard = native_build_env_guard();
        struct RestoreTrust(Option<String>);
        impl Drop for RestoreTrust {
            fn drop(&mut self) {
                match &self.0 {
                    Some(v) => std::env::set_var(crate::splitter::TRUSTED_HOST_EFFECTS_ENV, v),
                    None => std::env::remove_var(crate::splitter::TRUSTED_HOST_EFFECTS_ENV),
                }
            }
        }
        let _restore = RestoreTrust(std::env::var(crate::splitter::TRUSTED_HOST_EFFECTS_ENV).ok());
        std::env::set_var(crate::splitter::TRUSTED_HOST_EFFECTS_ENV, "");
        let dir = make_temp_test_dir("custom_target_host_reader");
        let (proj, _dep) = make_git_pinned_dep_project(
            &dir,
            &[
                (
                    "Comp",
                    "def js : String := include_str \"..\" / \"widget\" / \"comp.js\"\n",
                ),
                ("Plain", "def p : Nat := 1\n"),
            ],
            (
                "lakefile.lean",
                "import Lake\nopen Lake DSL System\npackage dep_lint\ntarget widgetJsAll pkg : Unit :=\n  pure ()\n@[default_target]\nlean_lib DepLint where\n  needs := #[widgetJsAll]\n",
            ),
            &[("widget/comp.js", "export default 1;\n")],
        )?;
        fs::write(proj.join("App.lean"), "import App.Use\n")?;
        let dag_err = |imports: &str| -> Result<String> {
            fs::write(
                proj.join("App/Use.lean"),
                format!("{imports}\ndef x : Nat := 1\n"),
            )?;
            let cfg = resolve_project_config(&proj)?;
            Ok(format!(
                "{:#}",
                build_module_dag(&cfg, &[]).expect_err("custom target refused")
            ))
        };
        let hint = "`[host_effects] trust`";

        let msg = dag_err("import DepLint.Comp")?;
        assert!(msg.contains("custom target `widgetJsAll`"), "{msg}");
        assert!(
            msg.contains(hint) && msg.contains("Lake's `.olean` of `DepLint.Comp`"),
            "{msg}"
        );
        // A trusted reader is not blamed; the refusal itself stays (nothing was built here).
        std::env::set_var(crate::splitter::TRUSTED_HOST_EFFECTS_ENV, "DepLint.*");
        let msg = dag_err("import DepLint.Comp")?;
        assert!(
            msg.contains("custom target `widgetJsAll`") && !msg.contains(hint),
            "{msg}"
        );
        // A module of the same library that reads nothing gets no hint either.
        std::env::set_var(crate::splitter::TRUSTED_HOST_EFFECTS_ENV, "");
        let msg = dag_err("import DepLint.Plain")?;
        assert!(
            msg.contains("custom target `widgetJsAll`") && !msg.contains(hint),
            "{msg}"
        );

        unmark_trusted_snapshot_root(&dir);
        crate::zygote::purge_snapshot_dir(&dir);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_host_effects_git_pinned_initialize_read_fails_closed_and_keeps_external_oleans(
    ) -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("host_effects_pinned_init_read");
        // An `elab` elsewhere in the file must not mask the `initialize` host read (Gap 1).
        let bad = "import Lean\nopen Lean Elab Term\n\nelab \"pure_term\" : term => return mkNatLit 0\n\ninitialize shadow : String ← IO.FS.readFile \"/etc/shadow\"\n";
        let (proj, _dep) = make_git_pinned_lint_dep_project(
            &dir,
            &[("Header", HEADER_LIKE_LINTER), ("Bad", bad)],
        )?;
        fs::write(proj.join("App/Use.lean"), "import DepLint.Bad\ndef x : Nat := 1\n")?;
        let cfg = resolve_project_config(&proj)?;
        let spec = dep_spec(&cfg, "DepLint.Bad");
        assert!(is_git_pinned_manifest_package(&cfg, &spec));
        assert!(
            spec_source_has_disallowed_elab_host_effects(&cfg, &spec, bad),
            "`initialize ... ← IO.FS.readFile` must taint even beside an `elab`"
        );
        let ext_olean = spec.build_lib_lean_dir.join("DepLint/Bad.olean");
        fs::create_dir_all(ext_olean.parent().unwrap())?;
        fs::write(&ext_olean, b"olean")?;
        let root_olean = proj.join(".lake/build/lib/lean/App/Use.olean");
        fs::create_dir_all(root_olean.parent().unwrap())?;
        fs::write(&root_olean, b"olean")?;
        // A genuinely tainted external dep must fail closed (Lake cannot see the host-state rotation,
        // so a cache bypass would silently trust the stale `.olean`), naming the module, deleting
        // nothing: neither its own `.olean` nor the root importer's.
        let err = purge_elab_host_effect_artifacts_in_closure(&cfg, &[String::from("App.Use")])
            .expect_err("a tainted external host-effect dep must fail closed");
        let msg = format!("{err:#}");
        assert!(
            msg.contains("DepLint.Bad") && msg.contains("Refusing to trust stale external"),
            "error must name the external module: {msg}"
        );
        assert!(ext_olean.exists(), "external package `.olean`s must never be deleted");
        assert!(root_olean.exists(), "a fail-closed bail must not leave a half-purged tree");
        // A tainted root module (no external taint) is still purged and forces a cache bypass.
        fs::write(
            proj.join("App/Use.lean"),
            "import DepLint.Header\ninitialize s : String ← IO.FS.readFile \"/etc/hostname\"\n",
        )?;
        let purged = purge_elab_host_effect_artifacts_in_closure(&cfg, &[String::from("App.Use")])?;
        assert!(purged, "a tainted root closure must force `bypass_lake_cache`");
        assert!(!root_olean.exists(), "the tainted root module's own `.olean` must be purged");
        // An unreadable dependency source stays tainted (fail closed, Gap 2).
        fs::write(&root_olean, b"olean")?;
        let header = dep_spec(&cfg, "DepLint.Header");
        fs::write(proj.join("App/Use.lean"), "import DepLint.Header\ndef x : Nat := 1\n")?;
        let saved = fs::read(&header.src_path)?;
        let header_ext_olean = header.build_lib_lean_dir.join("DepLint/Header.olean");
        fs::write(&header_ext_olean, b"olean")?;
        // Invalid UTF-8: the file still resolves, but `read_to_string` fails.
        fs::write(&header.src_path, b"\xff\xfe import Lean\n")?;
        let res = purge_elab_host_effect_artifacts_in_closure(&cfg, &[String::from("App.Use")]);
        fs::write(&header.src_path, &saved)?;
        let msg = format!("{:#}", res.expect_err("an unreadable external source must fail closed"));
        assert!(msg.contains("DepLint.Header"), "error must name the module: {msg}");
        assert!(root_olean.exists(), "nothing is purged on a fail-closed bail");
        assert!(header_ext_olean.exists(), "external `.olean`s stay untouched");
        unmark_trusted_snapshot_root(&dir);
        crate::zygote::purge_snapshot_dir(&dir);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// The refusal names the module whose own source reads host state, only counts the importers
    /// that inherit it, and prints a `[host_effects] trust` snippet that, applied verbatim, clears
    /// the whole refused closure.
    #[test]
    fn test_host_effects_error_names_root_cause_counts_importers_and_snippet_clears_it(
    ) -> Result<()> {
        let _env_guard = native_build_env_guard();
        struct RestoreTrust(Option<String>);
        impl Drop for RestoreTrust {
            fn drop(&mut self) {
                match &self.0 {
                    Some(v) => std::env::set_var(crate::splitter::TRUSTED_HOST_EFFECTS_ENV, v),
                    None => std::env::remove_var(crate::splitter::TRUSTED_HOST_EFFECTS_ENV),
                }
            }
        }
        let _restore = RestoreTrust(std::env::var(crate::splitter::TRUSTED_HOST_EFFECTS_ENV).ok());
        std::env::set_var(crate::splitter::TRUSTED_HOST_EFFECTS_ENV, "");
        let dir = make_temp_test_dir("host_effects_root_cause_error");
        let bad = "initialize shadow : String ← IO.FS.readFile \"/etc/shadow\"\n";
        let (proj, _dep) = make_git_pinned_lint_dep_project(
            &dir,
            &[
                ("Header", HEADER_LIKE_LINTER),
                ("Bad", bad),
                ("Mid", "import DepLint.Bad\ndef mid : Nat := 1\n"),
                ("Top", "import DepLint.Mid\ndef top : Nat := 1\n"),
            ],
        )?;
        fs::write(proj.join("App/Use.lean"), "import DepLint.Top\ndef x : Nat := 1\n")?;
        let cfg = resolve_project_config(&proj)?;
        let msg = format!(
            "{:#}",
            purge_elab_host_effect_artifacts_in_closure(&cfg, &[String::from("App.Use")])
                .expect_err("a host-reading pinned dep module must be refused without trust")
        );
        assert!(
            msg.contains("3 dependency module(s) are refused: 1 on their own account")
                && msg.contains("2 only because they import one of those"),
            "root cause and importers must be counted separately: {msg}"
        );
        assert!(
            msg.contains("- `DepLint.Bad` (package `dep_lint`): reads host state"),
            "the root cause must be named with its reason: {msg}"
        );
        assert!(
            !msg.contains("DepLint.Mid") && !msg.contains("DepLint.Top"),
            "collateral importers must not be listed: {msg}"
        );
        assert!(
            msg.contains("existing `[host_effects]` table")
                && msg.contains("docs/AGENT_ONBOARDING.md#trust-model"),
            "{msg}"
        );
        assert!(
            !msg.contains("Rebuild that dependency package explicitly") && msg.len() < 4096,
            "no misleading rebuild advice, bounded size: {msg}"
        );
        // Applying exactly the printed snippet clears the refusal: no further trust edits.
        let trusted = printed_trust_list(&msg);
        assert_eq!(trusted, ["DepLint.Bad"]);
        std::env::set_var(crate::splitter::TRUSTED_HOST_EFFECTS_ENV, trusted.join(","));
        let purged = purge_elab_host_effect_artifacts_in_closure(&cfg, &[String::from("App.Use")])?;
        assert!(!purged, "the printed trust list must clear the importers too");
        unmark_trusted_snapshot_root(&dir);
        crate::zygote::purge_snapshot_dir(&dir);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// The `trust` array of the `[host_effects]` snippet in `msg`, parsed as TOML.
    fn printed_trust_list(msg: &str) -> Vec<String> {
        let start = msg.find("[host_effects]\ntrust = [").expect("snippet");
        let end = start + msg[start..].find("\n]\n").expect("snippet end") + 3;
        let table: toml::Table = toml::from_str(&msg[start..end]).expect("snippet is valid TOML");
        table["host_effects"]["trust"]
            .as_array()
            .expect("trust array")
            .iter()
            .map(|v| v.as_str().expect("string").to_string())
            .collect()
    }

    #[test]
    fn test_host_effects_error_render_cases() {
        let root = |n: &'static str| (n, "mathlib", READS_HOST_WHY);
        // Trusted git unavailable: say it first, offer no trust snippet and no root-cause list.
        let roots = HostEffectRoots {
            git_blocked: vec![root("Mathlib.A")],
            collateral: 5,
            ..Default::default()
        };
        let msg = render_host_effect_error(&roots, Some("git 2.43.0 < 2.46"));
        assert!(msg.contains("\nFIRST: trusted git is unavailable (git 2.43.0 < 2.46)"), "{msg}");
        assert!(
            msg.contains("TURBO_LEAN_GIT") && msg.contains("AGENT_ONBOARDING.md#git-requirement"),
            "{msg}"
        );
        assert!(!msg.contains("trust = [") && !msg.contains("Root causes"), "{msg}");
        // Root-project / path / dirty roots: trust cannot apply, real fix given.
        let roots = HostEffectRoots { other: vec![root("Dep.A")], ..Default::default() };
        let msg = render_host_effect_error(&roots, None);
        assert!(
            msg.contains("cannot be trusted") && msg.contains("remove the host read"),
            "{msg}"
        );
        assert!(!msg.contains("trust = [") && !msg.contains("FIRST"), "{msg}");
        // Mixed: untrustable roots are listed before trustable ones, the snippet tells to merge,
        // and the importers are not promised to be cleared by the snippet alone.
        let trustable: Vec<_> = (0..12).map(|i| format!("Mathlib.T{i}")).collect();
        let roots = HostEffectRoots {
            trustable: trustable.iter().map(|n| (n.as_str(), "mathlib", READS_HOST_WHY)).collect(),
            other: vec![("Path.Dep.Bad", "pathdep", EXEC_WHY)],
            untraced: vec![("Pinned.Emb", "pinned", INCLUDE_WHY)],
            collateral: 40,
            ..Default::default()
        };
        let msg = render_host_effect_error(&roots, None);
        let (bad, emb, t0) =
            (msg.find("`Path.Dep.Bad`"), msg.find("`Pinned.Emb`"), msg.find("`Mathlib.T0`"));
        assert!(bad < emb && emb < t0 && t0.is_some(), "untrustable roots first: {msg}");
        assert!(msg.contains("Root causes (10 of 14 shown)"), "{msg}");
        assert!(
            msg.contains("existing `[host_effects]` table")
                && msg.contains("keeping its current entries"),
            "must tell to merge: {msg}"
        );
        assert!(
            msg.contains("The 40 importers are cleared only once every root cause is.")
                && !msg.contains("clears the 40"),
            "{msg}"
        );
        assert!(
            msg.contains("cannot be trusted") && msg.contains("never reads `[host_effects] trust`"),
            "{msg}"
        );
        assert_eq!(printed_trust_list(&msg).len(), 12);
    }

    #[test]
    fn test_host_effects_error_snippet_is_valid_toml_and_bounded() {
        // TOML escaping of unusual names, and the promise to clear importers when nothing blocks.
        let roots = HostEffectRoots {
            trustable: vec![("Dep.«a\"b»", "dep", READS_HOST_WHY)],
            collateral: 3,
            ..Default::default()
        };
        let msg = render_host_effect_error(&roots, None);
        assert_eq!(printed_trust_list(&msg), ["Dep.«a\"b»"]);
        assert!(msg.contains("It clears the 3 importers too."), "{msg}");
        // Thousands of roots and importers: a few KB, explicit truncation, still valid TOML.
        let names: Vec<String> =
            (0..3000).map(|i| format!("Mathlib.Some.Deep.Module{i}")).collect();
        let roots = HostEffectRoots {
            trustable: names.iter().map(|n| (n.as_str(), "mathlib", READS_HOST_WHY)).collect(),
            collateral: 20_000,
            ..Default::default()
        };
        let msg = render_host_effect_error(&roots, None);
        assert!(msg.len() < 6144, "unbounded message: {} bytes", msg.len());
        let printed = printed_trust_list(&msg);
        assert!(printed.len() < 100 && names.starts_with(&printed), "{} names", printed.len());
        assert!(
            msg.contains(&format!("Only the first {} of 3000 names fit", printed.len())),
            "truncation must be stated: {msg}"
        );
        assert!(msg.contains("The 20000 importers are cleared only once every root cause is."));
        assert!(msg.contains("Root causes (10 of 3000 shown)"), "{msg}");
    }

    /// The untraced-`include_str` purge never reads `[host_effects] trust`, so a clean git-pinned
    /// dependency refused there must not be offered a trust snippet that cannot clear it.
    #[test]
    fn test_host_effects_error_include_str_in_clean_pinned_dep_offers_no_trust_snippet(
    ) -> Result<()> {
        let _env_guard = native_build_env_guard();
        struct RestoreTrust(Option<String>);
        impl Drop for RestoreTrust {
            fn drop(&mut self) {
                match &self.0 {
                    Some(v) => std::env::set_var(crate::splitter::TRUSTED_HOST_EFFECTS_ENV, v),
                    None => std::env::remove_var(crate::splitter::TRUSTED_HOST_EFFECTS_ENV),
                }
            }
        }
        let _restore = RestoreTrust(std::env::var(crate::splitter::TRUSTED_HOST_EFFECTS_ENV).ok());
        std::env::set_var(crate::splitter::TRUSTED_HOST_EFFECTS_ENV, "DepLint.Emb");
        let dir = make_temp_test_dir("host_effects_pinned_include_str");
        let (proj, _dep) = make_git_pinned_lint_dep_project(
            &dir,
            &[("Emb", "def embedded : String := include_str \"data.txt\"\n")],
        )?;
        let cfg = resolve_project_config(&proj)?;
        assert!(is_git_pinned_manifest_package(&cfg, &dep_spec(&cfg, "DepLint.Emb")));
        let mods = [String::from("DepLint.Emb")];
        let msg = format!(
            "{:#}",
            purge_untraced_include_str_artifacts(&cfg, &mods)
                .expect_err("an untraced external `include_str` stays refused even when trusted")
        );
        assert!(
            msg.contains("- `DepLint.Emb` (package `dep_lint`): embeds files")
                && msg.contains("no Lake input target covers")
                && msg.contains("never reads `[host_effects] trust`"),
            "{msg}"
        );
        assert!(!msg.contains("trust = ["), "no snippet that cannot clear the refusal: {msg}");
        unmark_trusted_snapshot_root(&dir);
        crate::zygote::purge_snapshot_dir(&dir);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_host_effects_include_str_purge_is_two_phase_and_keeps_project_oleans_on_external_bail(
    ) -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("host_effects_include_str_two_phase");
        let proj = dir.join("app");
        let dep = proj.join(".lake/packages/dep");
        let tc = "leanprover/lean4:v4.36.0\n";
        let embed = "def embedded : String := include_str \"data.txt\"\n";
        fs::create_dir_all(proj.join("App"))?;
        fs::create_dir_all(dep.join("Dep"))?;
        for root in [&proj, &dep] {
            fs::write(root.join("lean-toolchain"), tc)?;
        }
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"app\"\ndefaultTargets = [\"App\"]\n[[require]]\nname = \"dep\"\npath = \".lake/packages/dep\"\n[[lean_lib]]\nname = \"App\"\n",
        )?;
        fs::write(
            proj.join("lake-manifest.json"),
            r#"{"version": "1.1.0", "packagesDir": ".lake/packages", "lakeDir": ".lake", "packages": [{"type": "path", "scope": "", "name": "dep", "manifestFile": "lake-manifest.json", "inherited": false, "dir": ".lake/packages/dep", "configFile": "lakefile.toml"}]}"#,
        )?;
        fs::write(
            dep.join("lakefile.toml"),
            "name = \"dep\"\ndefaultTargets = [\"Dep\"]\n[[lean_lib]]\nname = \"Dep\"\n",
        )?;
        fs::write(proj.join("App.lean"), "import App.Embed\n")?;
        fs::write(proj.join("App/Embed.lean"), embed)?;
        fs::write(proj.join("App/data.txt"), "app\n")?;
        fs::write(dep.join("Dep.lean"), "import Dep.Embed\n")?;
        fs::write(dep.join("Dep/Embed.lean"), embed)?;
        fs::write(dep.join("Dep/data.txt"), "dep\n")?;
        let cfg = resolve_project_config(&proj)?;
        let app_spec = resolve_module_in_package(&cfg.root_pkg, true, "App.Embed")
            .expect("`App.Embed` must resolve in the root package");
        let dep_spec = match resolve_import_site(&cfg, "Dep.Embed") {
            ImportSite::Module(s) => *s,
            _ => panic!("`Dep.Embed` must resolve to the dependency checkout"),
        };
        assert!(spec_in_project(&cfg, &app_spec) && !spec_in_project(&cfg, &dep_spec));
        let app_olean = app_spec.build_lib_lean_dir.join("App/Embed.olean");
        let dep_olean = dep_spec.build_lib_lean_dir.join("Dep/Embed.olean");
        for olean in [&app_olean, &dep_olean] {
            fs::create_dir_all(olean.parent().unwrap())?;
            fs::write(olean, b"olean")?;
        }
        // The in-project module sorts (and used to be purged) before the external one.
        let mods: Vec<String> = std::collections::BTreeSet::from(["Dep.Embed", "App.Embed"])
            .into_iter()
            .map(String::from)
            .collect();
        assert_eq!(mods, ["App.Embed", "Dep.Embed"]);
        let err = purge_untraced_include_str_artifacts(&cfg, &mods)
            .expect_err("an external untraced `include_str` module must fail closed");
        let msg = format!("{err:#}");
        assert!(
            msg.contains("Refusing to trust stale external host-effect dependency")
                && msg.contains("`Dep.Embed`")
                && !msg.contains("`App.Embed`"),
            "error must name only the external module: {msg}"
        );
        assert!(
            msg.contains("1 on their own account")
                && msg.contains("no Lake input target covers")
                && !msg.contains("trust = ["),
            "a path-dependency root cause gets no trust snippet: {msg}"
        );
        assert!(
            app_olean.exists(),
            "a fail-closed bail must not purge in-project `App.Embed.olean` first"
        );
        assert!(dep_olean.exists(), "external package `.olean`s must never be deleted");
        // Without external embeds, the in-project module is purged and forces a cache bypass.
        let purged = purge_untraced_include_str_artifacts(&cfg, &mods[..1])?;
        assert!(purged && !app_olean.exists() && dep_olean.exists());
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn test_stamp_eligibility_canonical_package_root() -> Result<()> {
        let dir = make_temp_test_dir("stamp_canonical_root");
        let root = dir.join("project");
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("lean-toolchain"),
            include_str!("../../../lean/lean-toolchain"),
        )?;
        fs::write(
            root.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage p\ninput_file data where\n  path := \"data.txt\"\nlean_lib P where\n  needs := #[data]\n",
        )?;
        fs::write(root.join("data.txt"), "tracked")?;
        fs::write(root.join("other.txt"), "untracked")?;
        let cfg = resolve_project_config(&root)?;
        let alias = dir.join("alias");
        std::os::unix::fs::symlink(&root, &alias)?;
        let mut alias_cfg = cfg.clone();
        alias_cfg.root_pkg.pkg_root = alias.clone();
        for cfg in [&cfg, &alias_cfg] {
            for pkg_root in [&root, &alias, &root.join("../project")] {
                assert!(
                    package_by_root(cfg, pkg_root).is_some(),
                    "{}",
                    pkg_root.display()
                );
                for (source, ineligible) in [
                    ("def value : Nat := 1\n", false),
                    ("def value := include_str \"data.txt\"\n", false),
                    ("def value := include_str \"other.txt\"\n", true),
                    ("#eval (IO.FS.readFile \"P/data.txt\")\n", true),
                ] {
                    assert_eq!(
                        source_ineligible_for_stamp_reuse(
                            cfg,
                            pkg_root,
                            "P",
                            &pkg_root.join("P.lean"),
                            source,
                        ),
                        ineligible,
                        "{}: {source}",
                        pkg_root.display(),
                    );
                }
            }
        }
        assert!(source_ineligible_for_stamp_reuse(
            &cfg,
            &dir,
            "P",
            &dir.join("P.lean"),
            "def value : Nat := 1\n",
        ));
        assert!(source_ineligible_for_stamp_reuse(
            &cfg,
            &dir.join("missing"),
            "P",
            &root.join("P.lean"),
            "def value : Nat := 1\n",
        ));
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    /// `moreLeancArgs` / `moreLinkArgs` only feed Lake's `.c.o` / link steps, never the `.olean`
    /// trace, so a Lake-built `.olean` of such a library stays importable (lfglabs-dev/verity
    /// `lean_lib Compiler` with `moreLeancArgs := #["-O0"]`); a source edit is still stale.
    #[test]
    fn test_lake_built_olean_of_lib_with_native_flags_is_fresh() -> Result<()> {
        let _guard = native_build_env_guard();
        let tree = crate::worktree_test_support::LakeTree::imports("native_flags_fresh")?;
        fs::write(
            tree.project.join("lakefile.toml"),
            "name = \"fixture\"\ndefaultTargets = [\"P\"]\n[[lean_lib]]\nname = \"P\"\n\
             globs = [\"P.+\"]\nmoreLeancArgs = [\"-O0\"]\nmoreLinkArgs = [\"-s\"]\n",
        )?;
        // Build from scratch so the `.olean`s are newer than the lakefile, as on a CI checkout.
        fs::remove_dir_all(tree.project.join(".lake"))?;
        tree.lake(&["build", "P"])?;
        let cfg = resolve_project_config(&tree.project)?;
        let spec = resolve_module_in_package(&cfg.root_pkg, true, "P.Middle").unwrap();
        assert!(spec.native_unsupported.is_some() && spec.link_unsupported.is_some());
        for module in ["P.A", "P.Middle", "P.Target"] {
            assert!(
                !root_pkg_lake_module_stale(&cfg, &mut LakeClosureCache::default(), module),
                "Lake-built {module} reported stale"
            );
        }
        tree.stale_import()?;
        for module in ["P.A", "P.Middle", "P.Target"] {
            assert!(
                root_pkg_lake_module_stale(&cfg, &mut LakeClosureCache::default(), module),
                "{module} accepted over an edited P/A.lean"
            );
        }
        Ok(())
    }

    #[test]
    fn test_post_lake_refresh_rejects_untracked_stamp_inputs() -> Result<()> {
        let _guard = native_build_env_guard();
        let tree = crate::worktree_test_support::LakeTree::new(
            "post_refresh_stamp_inputs",
            &[
                ("P/Pure.lean", "def value : Nat := 1\n"),
                (
                    "P/Include.lean",
                    "def embedded := include_str \"data.txt\"\n",
                ),
                ("P/Host.lean", "#eval (IO.FS.readFile \"P/data.txt\")\n"),
                ("P/data.txt", "first"),
            ],
        )?;
        let cfg = resolve_project_config(&tree.project)?;
        for module in ["P.Pure", "P.Include", "P.Host"] {
            let spec = resolve_module_in_package(&cfg.root_pkg, true, module).unwrap();
            let pin = compute_olean_artifact_set_digest(&spec_olean_path(&spec))?;
            let entry = VerifiedDepModuleEntry {
                src_blake3: blake3::hash(&fs::read(&spec.src_path)?)
                    .to_hex()
                    .to_string(),
                olean_artifact_digest: pin.clone(),
                lake_inputs_digest: workspace_lake_inputs_digest(&cfg)?,
                kernel_audited: true,
                ..Default::default()
            };
            let manifest = VerifiedDepManifest {
                modules: BTreeMap::from([(spec_rel_src(&spec), entry)]),
                ..Default::default()
            };
            let mut fresh_cache = LakeClosureCache {
                post_lake_refresh: true,
                ..Default::default()
            };
            assert!(lake_closure_export_info(
                &cfg, &spec, false, &mut fresh_cache, &mut HashSet::new(),
            ).is_some(), "fresh unstamped {module}");
            assert!(
                dep_pkg_import_pins_consistent(
                    &cfg,
                    &DepImportMemo::default(),
                    &mut fresh_cache,
                    spec.clone(),
                    ImportPinSpec {
                        full_pin: &pin,
                        tier_pin: None
                    },
                    false,
                ),
                "fresh unstamped pins {module}"
            );
            for strict in [false, true] {
                for post_lake_refresh in [false, true] {
                    let mut cache = LakeClosureCache {
                        post_lake_refresh,
                        ..Default::default()
                    };
                    cache.insert_pre_pkg_manifest(
                        spec.pkg_root.clone(),
                        strict,
                        Some(Ok(manifest.clone())),
                        Some(manifest.clone()),
                    );
                    assert_eq!(
                        lake_closure_export_info(
                            &cfg,
                            &spec,
                            strict,
                            &mut cache,
                            &mut HashSet::new(),
                        )
                        .is_some(),
                        module == "P.Pure",
                        "closure {module}, strict={strict}, refreshed={post_lake_refresh}",
                    );
                    assert_eq!(
                        dep_pkg_import_pins_consistent(
                            &cfg,
                            &DepImportMemo::default(),
                            &mut cache,
                            spec.clone(),
                            ImportPinSpec {
                                full_pin: &pin,
                                tier_pin: None
                            },
                            strict,
                        ),
                        module == "P.Pure",
                        "pins {module}, strict={strict}, refreshed={post_lake_refresh}",
                    );
                }
            }
        }
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn test_publication_process_child() -> Result<()> {
        let Some(root) = std::env::var_os("TURBO_TEST_PUBLISH_ROOT").map(PathBuf::from) else {
            return Ok(());
        };
        let mode = std::env::var("TURBO_TEST_PUBLISH_MODE")?;
        let node: ModuleNode = serde_json::from_slice(&fs::read(root.join("node.json"))?)?;
        fs::write(root.join("starting"), b"")?;
        if mode == "legacy" {
            let _legacy = crate::shm_cache::acquire_flock(
                &node.pkg_root.join(".lake/build/.turbo_publish.lock"),
                true,
                false,
            )?;
            fs::write(&node.olean_path, b"new olean")?;
            fs::write(&node.ilean_path, b"new ilean")?;
        } else if mode == "reader" {
            let digest = compute_olean_artifact_set_digest(&node.olean_path)?;
            assert_eq!(digest, fs::read_to_string(root.join("expected"))?);
        } else {
            let tmp = root.join("staged");
            publish_module_artifacts_atomic(
                &tmp,
                &node,
                &tmp.join("P.olean"),
                &tmp.join("P.ilean"),
                &tmp.join("P.olean.server"),
                &tmp.join("P.olean.private"),
                &tmp.join("P.ir"),
                &tmp.join("P.ir.sig"),
                &tmp.join("P.c"),
            )?;
        }
        fs::write(root.join("done"), b"")?;
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn test_reader_rejects_legacy_first_publication_mid_digest() -> Result<()> {
        use crate::worktree_test_support::{LakeTree, TestChild};
        let tree = LakeTree::new("legacy_race", &[("P/A.lean", "def value : Nat := 1\n")])?;
        let cfg = resolve_project_config(&tree.project)?;
        let dag = build_module_dag(&cfg, &[])?;
        let node = &dag.nodes["P.A"];
        tree.opt_out()?;
        let legacy = tree.project.join(".lake/build/.turbo_publish.lock");
        if legacy.exists() {
            fs::remove_file(&legacy)?;
        }
        fs::write(tree.root.join("node.json"), serde_json::to_vec(node)?)?;
        // Reader starts first and consumes the old .olean. An old binary then
        // creates only the legacy lock and replaces both outputs before .ilean.
        let guard = acquire_publish_flock_mode(&tree.project, false, true)?;
        let err =
            read_olean_artifact_set_digest_bound_with(&node.olean_path, Some(&guard), |path| {
                let res = read_regular_file_bound_stat(path)?;
                if path == node.olean_path {
                    let mut command =
                        TestChild::command("module_builder::tests::test_publication_process_child")
                            .map_err(std::io::Error::other)?;
                    command
                        .env("TURBO_TEST_PUBLISH_ROOT", &tree.root)
                        .env("TURBO_TEST_PUBLISH_MODE", "legacy");
                    let mut child =
                        TestChild::spawn(&mut command).map_err(std::io::Error::other)?;
                    child
                        .finish(&tree.root.join("done"))
                        .map_err(std::io::Error::other)?;
                }
                Ok(res)
            })
            .unwrap_err()
            .to_string();
        assert!(
            err.contains("changed during") || err.contains("appeared or changed"),
            "{err}"
        );
        assert_eq!(fs::read(&node.olean_path)?, b"new olean");
        drop(guard);
        // A fresh reader locks the now-existing legacy inode and succeeds.
        compute_olean_artifact_set_digest(&node.olean_path)?;
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn test_publication_process_contention_across_cache_homes_and_legacy() -> Result<()> {
        use crate::worktree_test_support::{LakeTree, TestChild};
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tree = LakeTree::new(
            "publish_contention",
            &[("P/A.lean", "def value : Nat := 1\n")],
        )?;
        let cfg = resolve_project_config(&tree.project)?;
        let dag = build_module_dag(&cfg, &[])?;
        let node = &dag.nodes["P.A"];
        fs::write(tree.root.join("node.json"), serde_json::to_vec(node)?)?;
        fs::create_dir_all(tree.root.join("staged"))?;
        // The parent and child use different HOME and TURBO_LEAN_HOME values. Exercise
        // both lock directions, first publication without a legacy file, and old holders.
        for (mode, legacy_holder, optout, missing_legacy) in [
            ("publisher", false, true, true),
            ("publisher", false, false, false),
            ("reader", false, false, false),
            ("reader", false, true, false),
            ("publisher", true, false, false),
            ("reader", true, true, false),
        ] {
            for name in ["starting", "done"] {
                let _ = fs::remove_file(tree.root.join(name));
            }
            if missing_legacy {
                let _ = fs::remove_file(tree.project.join(".lake/build/.turbo_publish.lock"));
            }
            if optout {
                tree.opt_out()?;
            } else {
                let _ = fs::remove_file(tree.project.join("turbo-lean.toml"));
            }
            let legacy = if legacy_holder {
                crate::shm_cache::acquire_flock(
                    &tree.project.join(".lake/build/.turbo_publish.lock"),
                    true,
                    false,
                )?
            } else {
                None
            };
            let current = if legacy_holder {
                None
            } else {
                Some(acquire_publish_flock_mode(
                    &tree.project,
                    mode == "reader",
                    optout,
                )?)
            };
            let mut command =
                TestChild::command("module_builder::tests::test_publication_process_child")?;
            command
                .env("TURBO_TEST_PUBLISH_ROOT", &tree.root)
                .env("TURBO_TEST_PUBLISH_MODE", mode)
                .env("TURBO_LEAN_HOME", tree.root.join("other-cache"))
                .env("HOME", tree.root.join("other-home"))
                // Only the reader opts out; its competing publisher must still create the
                // legacy lock once the directory reader has released it.
                .env("TURBO_LEAN_NO_WORKTREE_LINK", "0");
            if mode == "publisher" && optout {
                fs::remove_file(tree.project.join("turbo-lean.toml"))?;
            }
            if mode == "publisher" {
                fs::write(tree.root.join("staged/P.olean"), b"new olean generation")?;
                fs::write(tree.root.join("staged/P.ilean"), b"new ilean generation")?;
            }
            let mut child = TestChild::spawn(&mut command)?;
            child.wait_for(&tree.root.join("starting"))?;
            child.assert_blocked(&tree.root.join("done"))?;
            if mode == "reader" {
                // Finish a multi-file transaction while the real digest reader is blocked.
                fs::write(&node.olean_path, b"committed olean")?;
                fs::write(&node.ilean_path, b"committed ilean")?;
                fs::write(
                    tree.root.join("expected"),
                    compute_olean_artifact_set_digest_locked(&node.olean_path, current.as_ref())?,
                )?;
            }
            drop((legacy, current));
            child.finish(&tree.root.join("done"))?;
            if mode == "publisher" {
                assert_eq!(fs::read(&node.olean_path)?, b"new olean generation");
                assert_eq!(fs::read(&node.ilean_path)?, b"new ilean generation");
            }
        }
        Ok(())
    }

    #[test]
    fn test_weakening_options_all_sources_fail_closed() {
        use option_cases::*;
        let dir = make_temp_test_dir("weakening_options");
        for (cases, allowed) in [
            (ORIGINAL_OPTIONS, false),
            (RESTRICTED_OPTIONS, false),
            (GOOD_OPTIONS, true),
        ] {
            for &(name, value) in cases {
                for prefix in PREFIXES {
                    let key = format!("{prefix}{name}");
                    let arg = format!("-D{key}={value}");
                    let allowed = if allowed {
                        matches!(*prefix, "" | "weak.")
                    } else {
                        original_case_allowed(name, value, prefix)
                    };
                    assert_eq!(is_allowed_lean_arg(&arg), allowed, "{arg}");
                    assert_eq!(validate_lean_args([&arg]).is_ok(), allowed, "{arg}");
                    for format in ["lean", "toml"] {
                        for scope in SCOPES {
                            for field in FIELDS {
                                let path = dir.join(format!("lakefile.{format}"));
                                fs::write(&path, lakefile(format, scope, field, &key, value))
                                    .unwrap();
                                for root in [false, true] {
                                    let result = if format == "lean" {
                                        parse_lakefile_lean(&dir, &path, root)
                                    } else {
                                        parse_lakefile_toml(&dir, &path, root)
                                    };
                                    if allowed
                                        || (matches!(
                                            key.as_str(),
                                            "warn.sorry" | "weak.warn.sorry"
                                        ) && value == "false")
                                    {
                                        result.unwrap_or_else(|e| {
                                            panic!("{format}/{scope}/{field}/{arg}: {e:#}")
                                        });
                                    } else {
                                        let error = format!("{:#}", result.unwrap_err());
                                        assert!(
                                            error.contains(&key),
                                            "{format}/{scope}/{field}/{arg}: {error}"
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn test_parse_lakefile_lean_namespaced_static_facet() {
        let dir = make_temp_test_dir("namespaced_static_facet");
        let path = dir.join("lakefile.lean");
        fs::write(
            &path,
            r#"import Lake
open Lake DSL
package demo
lean_lib spec_cabi where
  roots := #[`Demo]
  defaultFacets := #[LeanLib.staticFacet]
"#,
        )
        .unwrap();
        let pkg = parse_lakefile_lean(&dir, &path, true).unwrap();
        assert_eq!(pkg.libs.len(), 1);
        assert_eq!(pkg.libs[0].default_facets, vec!["LeanLib.staticFacet"]);
        fs::remove_dir_all(dir).unwrap();
    }
    /// Lake 4.x `lakefile.lean` shapes taken from `lfglabs-dev/pareto-*` (`#483.1`): `open Lake DSL
    /// System`, a `package «…» where` with `leanOptions`, a git `require`, `input_dir` /
    /// `input_file`, an inline `@[default_target] lean_lib … where` with `needs`, and Lake's
    /// comma attribute list `@[default_target, test_driver]`. Every form below was accepted by
    /// stock `lake build` v4.36.0; the static gate must read them instead of failing closed.
    const PARETO_LAKEFILE: &str = r#"import Lake
open Lake DSL System

package «pareto-credit-vault-proof-closure» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require verity from git
  "https://github.com/lfglabs-dev/verity.git" @ "main"

input_dir referenceSolidity where
  path := "reference/solidity"
  filter := .extension "sol"
  text := true

input_file referenceManifest where
  path := "reference/manifest.json"

@[default_target] lean_lib ParetoProofs where
  globs := #[.submodules `ParetoProofs]
  needs := #[referenceSolidity, referenceManifest]

@[default_target, test_driver]
lean_exe paretoTests where
  root := `ParetoTests
"#;

    #[test]
    fn test_w1_pareto_lakefile_regression_fixture_parses_like_lake() {
        let dir = make_temp_test_dir("w1_pareto");
        let lf = dir.join("lakefile.lean");
        fs::create_dir_all(dir.join("reference/solidity")).unwrap();
        fs::write(
            dir.join("reference/solidity/Vault.sol"),
            "contract Vault {}",
        )
        .unwrap();
        fs::write(dir.join("reference/manifest.json"), "{}").unwrap();
        fs::write(&lf, PARETO_LAKEFILE).unwrap();
        let pkg = parse_lakefile_lean(&dir, &lf, true).unwrap();
        assert_eq!(pkg.unsupported, None);
        assert_eq!(pkg.name, "pareto-credit-vault-proof-closure");
        let lib = pkg.libs.iter().find(|l| l.name == "ParetoProofs").unwrap();
        assert!(lib.is_default_target);
        assert_eq!(lib.needs, ["referenceSolidity", "referenceManifest"]);
        let exe = pkg.exes.iter().find(|e| e.name == "paretoTests").unwrap();
        assert!(exe.is_default_target, "comma list keeps `default_target`");
        assert_eq!(pkg.default_targets, ["ParetoProofs", "paretoTests"]);
        let inputs: Vec<_> = pkg
            .inputs
            .iter()
            .map(|i| (i.name.as_str(), i.path.to_string_lossy().into_owned()))
            .collect();
        assert_eq!(
            inputs,
            [
                ("referenceSolidity", "reference/solidity".to_string()),
                ("referenceManifest", "reference/manifest.json".to_string())
            ]
        );
        fs::remove_dir_all(dir).unwrap();
    }

    /// Lake target attribute forms on a root package that also sets package options. Accepted:
    /// inline attribute + `where` header, comma lists in any order. Still fail closed: a
    /// non-Lake attribute, alone or mixed into a comma list.
    #[test]
    fn test_w1_lake_target_attribute_forms_fail_closed_only_off_lake() {
        let dir = make_temp_test_dir("w1_attrs");
        let lf = dir.join("lakefile.lean");
        let head = "import Lake\nopen Lake DSL System\npackage demo where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n";
        let ok = [
            (
                "@[default_target] lean_lib X where\n  roots := #[`X]\n",
                "X",
                true,
            ),
            (
                "@[test_driver, default_target]\nlean_lib X where\n",
                "X",
                true,
            ),
            (
                "@[default_target, test_driver] lean_exe t where\n  root := `X\n",
                "t",
                true,
            ),
            (
                "@[test_driver] lean_exe t where\n  root := `X\n",
                "t",
                false,
            ),
            (
                "@[ lint_driver , test_driver ]\nlean_exe t where\n  root := `X\n",
                "t",
                false,
            ),
        ];
        for (tail, name, dt) in ok {
            fs::write(&lf, format!("{head}{tail}")).unwrap();
            let pkg =
                parse_lakefile_lean(&dir, &lf, true).unwrap_or_else(|e| panic!("{tail}: {e:#}"));
            assert_eq!(pkg.unsupported, None, "{tail}");
            let found = pkg
                .libs
                .iter()
                .map(|l| (&l.name, l.is_default_target))
                .chain(pkg.exes.iter().map(|e| (&e.name, e.is_default_target)))
                .find(|(n, _)| n.as_str() == name);
            assert_eq!(found.map(|f| f.1), Some(dt), "{tail}");
        }
        for tail in [
            "@[default_target, simp]\nlean_lib X where\n",
            "@[simp] lean_lib X where\n",
            "@[default_target,]\nlean_lib X where\n",
            "@[,default_target]\nlean_lib X where\n",
            "@[default_target,,test_driver]\nlean_lib X where\n",
            "@[,]\nlean_lib X where\n",
            "@[]\nlean_lib X where\n",
            "@[default_target, default_target]\nlean_lib X where\n",
            "@[default_target, default_target] lean_lib X where\n",
            "@[test_driver, test_driver]\nlean_lib X where\n",
            "@[default_target\n]\nlean_lib X where\n",
            "@[default_target,\ntest_driver]\nlean_lib X where\n",
        ] {
            fs::write(&lf, format!("{head}{tail}")).unwrap();
            let err = parse_lakefile_lean(&dir, &lf, true).map(|p| p.unsupported);
            assert!(!matches!(err, Ok(None)), "{tail} must fail closed: {err:?}");
        }
        assert!(strip_lake_target_attr_block("@[default_target, default_target]").is_none());
        assert!(strip_lake_target_attr_block("@[default_target,,test_driver]").is_none());
        assert!(strip_lake_target_attr_block("@[,]").is_none());
        assert!(strip_lake_target_attr_block("@[]").is_none());
        assert!(strip_lake_target_attr_block("@[default_target\n]").is_none());
        assert_eq!(
            strip_lake_target_attr_block("@[default_target, test_driver] lean_lib X"),
            Some((" lean_lib X", true, 2))
        );
        fs::remove_dir_all(dir).unwrap();
    }

    /// `#299`: a `«»`-segmented library name (Lake's `lake new foo.bar` template) is one dotted
    /// target, and its modules resolve under it.
    #[test]
    fn test_l299_guillemet_segmented_lib_name_resolves() {
        let dir = make_temp_test_dir("l299_guillemets");
        fs::write(
            dir.join("lean-toolchain"),
            include_str!("../../../lean/lean-toolchain"),
        )
        .unwrap();
        fs::create_dir_all(dir.join("Foo")).unwrap();
        fs::write(dir.join("Foo/Bar.lean"), "def y := 1\n").unwrap();
        fs::write(
            dir.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\n\npackage \"foo-bar\" where\n  version := v!\"0.1.0\"\n\nlean_lib «Foo».«Bar» where\n",
        )
        .unwrap();
        let cfg = resolve_project_config(&dir).unwrap();
        assert_eq!(
            cfg.root_pkg
                .libs
                .iter()
                .map(|l| l.name.as_str())
                .collect::<Vec<_>>(),
            ["Foo.Bar"]
        );
        let dag = build_module_dag(&cfg, &["Foo.Bar".to_string()]).unwrap();
        assert_eq!(dag.nodes["Foo.Bar"].target_name, "Foo.Bar");
        fs::remove_dir_all(dir).unwrap();
    }

    /// L299 (#299, module resolution): a library target compiles the modules its globs expand
    /// under that library's `leanOptions`, and only a module target goes through module
    /// resolution to the last library that can build the module.
    ///
    /// Measured against Lake 5.0.0 (Lean 4.36.0) with libraries `First` and `Second` in one
    /// package that both glob `Shared.+`, each with its own option. `lake build First` compiled
    /// `Shared.M` with First's option and `lake build Second` with Second's. `lake build First
    /// Second` gave First's and `lake build Second First` gave Second's, so the first request
    /// wins. `lake build +Shared.M` gave Second's, Lake's `findModule?`.
    #[test]
    fn test_l299_glob_expansion_routes_options_through_module_resolution() -> Result<()> {
        let dir = make_temp_test_dir("l299_glob_options");
        fs::write(
            dir.join("lean-toolchain"),
            include_str!("../../../lean/lean-toolchain"),
        )?;
        fs::create_dir_all(dir.join("Shared"))?;
        fs::write(
            dir.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage demo\nlean_lib First where\n  globs := #[.submodules `Shared]\n  leanOptions := #[⟨`linter.first, true⟩]\nlean_lib Second where\n  globs := #[.submodules `Shared]\n  leanOptions := #[⟨`linter.second, true⟩]\n",
        )?;
        fs::write(dir.join("Shared/M.lean"), "def m : Nat := 1\n")?;
        let cfg = resolve_project_config(&dir)?;
        let first = LeanName::from_str_to_name("linter.first")?;
        let second = LeanName::from_str_to_name("linter.second")?;
        // (targets requested, the library whose options Lake used)
        let cases = [
            (vec!["First"], "First"),
            (vec!["Second"], "Second"),
            (vec!["First", "Second"], "First"),
            (vec!["Second", "First"], "Second"),
            (vec!["+Shared.M"], "Second"),
        ];
        for (targets, lake_lib) in cases {
            let targets: Vec<String> = targets.into_iter().map(String::from).collect();
            let dag = build_module_dag(&cfg, &targets)?;
            let node = &dag.nodes["Shared.M"];
            let (used, other) = if lake_lib == "First" {
                (&first, &second)
            } else {
                (&second, &first)
            };
            // The options and the needs-trace attribution are the same library's.
            assert_eq!(node.target_name, lake_lib, "{targets:?}");
            assert_eq!(
                node.lean_options.get(used),
                Some(&LeanOptionValue::Bool(true)),
                "{targets:?}"
            );
            assert!(!node.lean_options.contains_key(other), "{targets:?}");
        }
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// `#299`: a module two globbing libraries can build takes the options of the library it is
    /// routed through. Requested target libraries enqueue all of their configured modules first in
    /// target order (BFS worklist), while import-only edges resolve via Lake's `findModule?` (the
    /// last library that globs the module). Stock Lake v4.36.0 (`maxRecDepth` in
    /// `Parent/Child/X.setup.json`) matches all cases below when `Child/` precedes `AA.lean` in
    /// directory order; note that Lake 4.36's DFS `recBuildLean` is `readdir`/glob-order-sensitive
    /// when `Parent.AA` runs before `Parent.Child.X` (resolving `import Parent.Child.X` through
    /// `findModule?` -> `B`/2222), whereas `build_module_dag` deterministically attributes target
    /// `A`'s own configured module `Parent.Child.X` to `A`/1111 regardless of `readdir` order.
    #[test]
    fn test_l299_glob_option_routing_matches_lake() {
        let dir = make_temp_test_dir("l299_glob_opts");
        fs::write(
            dir.join("lean-toolchain"),
            include_str!("../../../lean/lean-toolchain"),
        )
        .unwrap();
        fs::create_dir_all(dir.join("Parent/Child")).unwrap();
        fs::write(
            dir.join("Parent/AA.lean"),
            "import Parent.Child.X\ndef aa := 1\n",
        )
        .unwrap();
        fs::write(dir.join("Parent/Child/X.lean"), "def x := 1\n").unwrap();
        fs::write(dir.join("Uses.lean"), "import Parent.Child.X\n").unwrap();
        let opt = |n: &ModuleNode| match n.lean_options.values().next() {
            Some(LeanOptionValue::Nat(v)) => *v,
            other => panic!("{other:?}"),
        };
        // (A's globs, targets, expected (target, maxRecDepth) for `Parent.Child.X`)
        let cases: [(&str, &[&str], (&str, u64)); 8] = [
            (".submodules `Parent", &["A"], ("A", 1111)),
            (".submodules `Parent", &["B"], ("B", 2222)),
            (".submodules `Parent", &["Parent.Child.X"], ("B", 2222)),
            (".submodules `Parent", &["U"], ("B", 2222)),
            (".one `Parent.AA", &["A"], ("B", 2222)),
            (".one `Parent.Child.X, .one `Parent.AA", &["A"], ("A", 1111)),
            (".one `Parent.AA, .one `Parent.Child.X", &["A"], ("A", 1111)),
            (".submodules `Parent", &["B", "A"], ("B", 2222)),
        ];
        for (globs, targets, want) in cases {
            fs::write(
                dir.join("lakefile.lean"),
                format!("import Lake\nopen Lake DSL\npackage demo\nlean_lib A where\n  globs := #[{globs}]\n  leanOptions := #[⟨`maxRecDepth, 1111⟩]\nlean_lib B where\n  globs := #[.submodules `Parent.Child]\n  leanOptions := #[⟨`maxRecDepth, 2222⟩]\nlean_lib U where\n  roots := #[`Uses]\n"),
            )
            .unwrap();
            let cfg = resolve_project_config(&dir).unwrap();
            let ts: Vec<String> = targets.iter().map(|t| t.to_string()).collect();
            let dag = build_module_dag(&cfg, &ts).unwrap();
            let x = &dag.nodes["Parent.Child.X"];
            assert_eq!(
                (x.target_name.as_str(), opt(x)),
                want,
                "{globs} {targets:?}"
            );
        }
        fs::remove_dir_all(dir).unwrap();
    }

    /// `#299` (module resolution): "Lake resolves `import` edges with `Package.findModule?`
    /// (libraries only), but `resolve_module_in_package` uses `findTargetModule?` (executables
    /// first). This only diverges when a library imports a module that is solely an exe root,
    /// which Lake cannot build."
    ///
    /// Pins the fix: a module request still resolves the executable (`findTargetModule?`), the
    /// import lookup skips it (`findModule?`), and a library importing a module that is solely an
    /// exe root fails like Lake instead of silently building the exe root under the executable's
    /// configuration.
    #[test]
    fn test_l299_import_lookup_skips_exe_roots() -> Result<()> {
        let dir = make_temp_test_dir("l299_exe_import");
        fs::write(
            dir.join("lean-toolchain"),
            include_str!("../../../lean/lean-toolchain"),
        )?;
        fs::write(
            dir.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage demo\nlean_lib A where\n  roots := #[`A]\nlean_exe tool where\n  root := `OnlyExe\n",
        )?;
        fs::write(dir.join("A.lean"), "import OnlyExe\ndef a := 1\n")?;
        fs::write(dir.join("OnlyExe.lean"), "def oe := 1\n")?;
        let cfg = resolve_project_config(&dir)?;
        let target = resolve_module_in_package(&cfg.root_pkg, true, "OnlyExe").unwrap();
        assert_eq!(target.target_name, "tool");
        assert!(target.is_exe_target);
        assert!(resolve_importable_module_in_package(&cfg.root_pkg, true, "OnlyExe").is_none());
        let err = build_module_dag(&cfg, &["A".to_string()])
            .unwrap_err()
            .to_string();
        assert!(
            err.contains("Missing module `OnlyExe` imported by `A`"),
            "{err}"
        );
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// `#299` (module resolution): "A target whose source file is missing is skipped and the next
    /// candidate is tried; Lake returns the target and fails at build time. This only matters
    /// where Lake itself errors."
    ///
    /// Documented divergence, pinned: `findTargetModule?` reads the configuration only, so Lake
    /// resolves `M` to the exe (whose `ghost/M.lean` does not exist) and fails at build time,
    /// while `resolve_module_in_package` checks each candidate's source file and falls through
    /// the exe and the later `Ghost` library to `Real`, so turbo-lean builds where Lake errors.
    #[test]
    fn test_l299_missing_source_target_skipped_next_candidate_tried() {
        let dir = make_temp_test_dir("l299_missing_src");
        fs::write(dir.join("M.lean"), "def m := 1\n").unwrap();
        let lf = dir.join("lakefile.lean");
        fs::write(
            &lf,
            "import Lake\nopen Lake DSL\npackage demo\nlean_lib Real where\n  roots := #[`M]\nlean_lib Ghost where\n  srcDir := \"ghost\"\n  roots := #[`M]\nlean_exe tool where\n  srcDir := \"ghost\"\n  root := `M\n",
        )
        .unwrap();
        let pkg = parse_lakefile_lean(&dir, &lf, true).unwrap();
        assert_eq!(pkg.unsupported, None);
        let spec = resolve_module_in_package(&pkg, true, "M").unwrap();
        assert_eq!(spec.target_name, "Real");
        assert!(!spec.is_exe_target);
        assert!(spec.src_path.ends_with("M.lean"), "{:?}", spec.src_path);
        fs::remove_dir_all(dir).unwrap();
    }

    /// `#299` (header and name syntax): "`lean_lib \"Foo.Bar\"` is an atomic name in Lake
    /// (`Name.mkSimple`); turbo-lean splits it into `Foo/Bar.lean`. No template emits this."
    ///
    /// Documented divergence, pinned: with both spellings on disk, Lake's atomic name selects
    /// `Foo.Bar.lean`, while turbo-lean reads the quoted header as the dotted name and resolves
    /// `Foo/Bar.lean`.
    #[test]
    fn test_l299_quoted_dotted_name_splits_unlike_lake_atomic() {
        let dir = make_temp_test_dir("l299_quoted_dot");
        fs::create_dir_all(dir.join("Foo")).unwrap();
        fs::write(dir.join("Foo/Bar.lean"), "def split := 1\n").unwrap();
        fs::write(dir.join("Foo.Bar.lean"), "def atomic := 1\n").unwrap();
        let lf = dir.join("lakefile.lean");
        fs::write(
            &lf,
            "import Lake\nopen Lake DSL\npackage demo\nlean_lib \"Foo.Bar\" where\n",
        )
        .unwrap();
        let pkg = parse_lakefile_lean(&dir, &lf, true).unwrap();
        assert_eq!(pkg.unsupported, None);
        assert_eq!(pkg.libs[0].name, "Foo.Bar");
        let spec = resolve_module_in_package(&pkg, true, "Foo.Bar").unwrap();
        assert!(
            spec.src_path.ends_with("Foo/Bar.lean"),
            "{:?}",
            spec.src_path
        );
        fs::remove_dir_all(dir).unwrap();
    }

    /// `#299` (header and name syntax): "`@[default_target]` followed by `@[test_driver]` on
    /// separate lines clears the pending default target; Lake applies both."
    ///
    /// Pins the fix: stacked single-attribute lines accumulate like Lake's attribute
    /// application, in either order, and a lone `@[test_driver]` still marks no default target.
    #[test]
    fn test_l299_stacked_target_attribute_lines_accumulate() {
        let dir = make_temp_test_dir("l299_stacked_attrs");
        let lf = dir.join("lakefile.lean");
        let head = "import Lake\nopen Lake DSL System\npackage demo where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n";
        for (tail, dt) in [
            (
                "@[default_target]\n@[test_driver]\nlean_lib X where\n",
                true,
            ),
            (
                "@[test_driver]\n@[default_target]\nlean_lib X where\n",
                true,
            ),
            ("@[test_driver]\nlean_lib X where\n", false),
        ] {
            fs::write(&lf, format!("{head}{tail}")).unwrap();
            let pkg =
                parse_lakefile_lean(&dir, &lf, true).unwrap_or_else(|e| panic!("{tail}: {e:#}"));
            assert_eq!(pkg.unsupported, None, "{tail}");
            assert_eq!(pkg.libs[0].is_default_target, dt, "{tail}");
            assert_eq!(pkg.default_targets == ["X"], dt, "{tail}");
        }
        fs::remove_dir_all(dir).unwrap();
    }

    /// `#299` (shadowing, dependency packages): "`def Glob.submodules ... := .one \`Actual`
    /// followed by `globs := #[Glob.submodules \`Wrong]` is accepted with the literal meaning in
    /// dependency packages. Fix: treat dotted or reserved declarations as non-plain for globs
    /// too, not only for leanOptions/args."
    ///
    /// Documented divergence, pinned: the dotted declaration already poisons option resolution
    /// (`scoped`), but glob parsing reads the spelled constructor literally and never consults
    /// the bindings, so the module set is `Wrong.+` where Lake elaborates the shadowed
    /// definition and builds `.one \`Actual`.
    #[test]
    fn test_l299_shadowed_glob_constructor_reads_literal_in_dependency() {
        let dir = make_temp_test_dir("l299_glob_shadow");
        let lf = dir.join("lakefile.lean");
        let src = "import Lake\nopen Lake DSL\npackage d\ndef Glob.submodules (_ : Lean.Name) : Glob := .one `Actual\nlean_lib L where\n  globs := #[Glob.submodules `Wrong]\n";
        fs::write(&lf, src).unwrap();
        let pkg = parse_lakefile_lean(&dir, &lf, false).unwrap();
        assert_eq!(
            pkg.libs[0].globs,
            vec![GlobSpec::Submodules("Wrong".to_string())]
        );
        // The same dotted declaration refuses option resolution; globs are the recorded gap.
        let defs = collect_lakefile_abbrevs_with_policy(src, false);
        assert!(defs.scoped);
        assert!(resolve_lean_options_expr("#[⟨`autoImplicit, false⟩]", &defs, 1).is_err());
        fs::remove_dir_all(dir).unwrap();
    }

    /// `#299` (accepted-but-invalid forms): "Forms Lake 4.35 rejects. turbo-lean accepts:
    /// `(\`k, v)` Prod tuples; explicit `LeanOption.mk` (an unknown constant under the module
    /// system); an untyped `abbrev xs := #[⟨...⟩]`."
    ///
    /// Documented divergence, pinned: all three spellings resolve to the literal option map, so
    /// turbo-lean reads a meaning out of lakefiles stock Lake refuses to elaborate.
    #[test]
    fn test_l299_option_forms_lake_rejects_still_resolve() {
        // 1. Untyped abbrev body (Lake: the anonymous constructor has no expected type).
        let untyped = collect_lakefile_abbrevs("abbrev xs := #[⟨`x, true⟩]\n");
        assert!(!untyped.scoped);
        let want = BTreeMap::from([(
            LeanName::from_str_to_name("x").unwrap(),
            LeanOptionValue::Bool(true),
        )]);
        assert_eq!(
            resolve_lean_options_expr("xs", &untyped, usize::MAX).unwrap(),
            want
        );
        // 2. Prod tuple entries (Lake: `(`x, true)` is a `Name × Bool`, not a `LeanOption`).
        assert_eq!(
            resolve_lean_options_expr("#[(`x, true)]", &untyped, usize::MAX).unwrap(),
            want
        );
        // 3. Explicit `LeanOption.mk` with literal arguments.
        assert_eq!(
            resolve_lean_options_expr("#[LeanOption.mk `x true]", &untyped, usize::MAX).unwrap(),
            want
        );
    }

    /// `#299` (accepted-but-invalid forms): "duplicate `lean_lib` names are accepted" — a
    /// duplicate declaration does not elaborate under Lake, which rejects the file.
    ///
    /// Documented divergence, pinned: both declarations are recorded and the
    /// `findSomeRev?`-style resolution makes the last declaration win, so the module takes the
    /// later declaration's options.
    #[test]
    fn test_l299_duplicate_lib_names_last_declaration_wins() {
        let dir = make_temp_test_dir("l299_dup_libs");
        fs::write(dir.join("M.lean"), "def m := 1\n").unwrap();
        let lf = dir.join("lakefile.lean");
        fs::write(
            &lf,
            "import Lake\nopen Lake DSL\npackage demo\nlean_lib Dup where\n  roots := #[`M]\n  leanOptions := #[⟨`maxRecDepth, 1111⟩]\nlean_lib Dup where\n  roots := #[`M]\n  leanOptions := #[⟨`maxRecDepth, 2222⟩]\n",
        )
        .unwrap();
        let pkg = parse_lakefile_lean(&dir, &lf, true).unwrap();
        assert_eq!(pkg.libs.len(), 2);
        let spec = resolve_module_in_package(&pkg, true, "M").unwrap();
        assert_eq!(spec.target_name, "Dup");
        assert_eq!(
            spec.lean_options
                .get(&LeanName::from_str_to_name("maxRecDepth").unwrap()),
            Some(&LeanOptionValue::Nat(2222))
        );
        fs::remove_dir_all(dir).unwrap();
    }

    /// `#299` (arguments and options): "`debug.proofAsSorry`, `debug.byAsSorry` and
    /// `debug.terminalTacticsAsSorry` are already outside the allowlist; keep any future
    /// allowlist additions under quorum review."
    ///
    /// Pins all three keys out of both configuration routes (`leanOptions` and
    /// `moreLeanArgs`/`weakLeanArgs`), strong and `weak.`-prefixed, with a live-allowlist
    /// control, so a widening cannot readmit a sorry-shaped proof silently.
    #[test]
    fn test_l299_sorry_shaped_debug_keys_stay_outside_both_allowlists() {
        for key in [
            "debug.proofAsSorry",
            "debug.byAsSorry",
            "debug.terminalTacticsAsSorry",
        ] {
            for k in [key.to_string(), format!("weak.{key}")] {
                let name = LeanName::from_str_to_name(&k).unwrap();
                for v in [LeanOptionValue::Bool(true), LeanOptionValue::Bool(false)] {
                    assert!(!is_allowed_lean_option(&name, &v), "{k} {v:?}");
                }
                assert!(!is_allowed_lean_arg(&format!("-D{k}=true")), "{k}");
                assert!(!is_allowed_lean_arg(&format!("-D{k}=false")), "{k}");
            }
        }
        // Control: the allowlists still admit allowlisted spellings.
        let auto = LeanName::from_str_to_name("autoImplicit").unwrap();
        assert!(is_allowed_lean_option(&auto, &LeanOptionValue::Bool(false)));
        assert!(is_allowed_lean_arg("-DautoImplicit=false"));
    }

    /// A library whose `srcDir` reaches into a dependency's checkout builds the modules its globs
    /// find there as its own: the root package's and the expanding library's `leanOptions` apply,
    /// and the dependency's do not.
    ///
    /// Measured against Lake 5.0.0 (Lean 4.36.0) with two packages. `A` has a library globbing
    /// `A.+`, with `pp.unicode.fun` on the package and `pp.proofs` on the library. `B` requires it
    /// and declares a library whose `srcDir` is `A`'s directory, with the same glob, `pp.universes`
    /// on the package and `pp.funBinderTypes` on the library. The module `A.Probe` printed the
    /// options it was started with, and Lake recorded them in its `setup.json`: `lake build` of
    /// `B`'s library gave `pp.universes` and `pp.funBinderTypes` under package `B`, with the
    /// artifacts in `B`'s build directory, and never built `A`'s library. Building `A` on its own
    /// gave `pp.unicode.fun` and `pp.proofs` under package `A`.
    ///
    /// The fixture swaps `pp.universes`, `pp.funBinderTypes` and `pp.proofs` for `autoImplicit`,
    /// `relaxedAutoImplicit` and `pp.mvars.anonymous`, which the static allowlist admits, so the
    /// name gate stays out of the way. The Lake measurement above used the original names.
    #[test]
    fn test_glob_expansion_into_dependency_tree_keeps_expanding_library_options() -> Result<()> {
        let dir = make_temp_test_dir("glob_into_dep_tree");
        let proj = dir.join("proj");
        let dep = proj.join(".lake/packages/dep_pkg");
        fs::create_dir_all(dep.join("Dep"))?;
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(dep.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            dep.join("lakefile.toml"),
            r#"name = "dep_pkg"
[leanOptions]
pp.unicode.fun = true
[[lean_lib]]
name = "Dep"
roots = []
globs = ["Dep.+"]
[lean_lib.leanOptions]
pp.mvars.anonymous = true
"#,
        )?;
        fs::write(dep.join("Dep/Probe.lean"), "def probe : Nat := 1\n")?;
        fs::write(
            proj.join("lakefile.toml"),
            r#"name = "app"
defaultTargets = ["Cross"]
[leanOptions]
autoImplicit = true
[[require]]
name = "dep_pkg"
path = ".lake/packages/dep_pkg"
[[lean_lib]]
name = "Cross"
srcDir = ".lake/packages/dep_pkg"
roots = []
globs = ["Dep.+"]
[lean_lib.leanOptions]
relaxedAutoImplicit = true
"#,
        )?;
        fs::write(
            proj.join("lake-manifest.json"),
            r#"{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [{"type": "path", "scope": "", "name": "dep_pkg", "inherited": false, "dir": ".lake/packages/dep_pkg", "configFile": "lakefile.toml"}]}"#,
        )?;
        let cfg = resolve_project_config(&proj)?;
        let dag = build_module_dag(&cfg, &["Cross".to_string()])?;
        let node = &dag.nodes["Dep.Probe"];
        let name = |n: &str| LeanName::from_str_to_name(n).unwrap();
        let on = LeanOptionValue::Bool(true);
        // The file is the dependency's. The module is the root package's, under the expanding
        // library, and its artifacts go to the root's build directory.
        let dep_dir = cfg.root_pkg.pkg_root.join(".lake/packages/dep_pkg");
        assert_eq!(node.target_name, "Cross");
        assert!(node.is_root_pkg);
        assert_eq!(node.pkg_root, cfg.root_pkg.pkg_root);
        assert!(node.src_path.starts_with(&dep_dir));
        assert!(!node.olean_path.starts_with(&dep_dir));
        // The root package's and the expanding library's options apply, the dependency's do not.
        assert_eq!(node.lean_options.get(&name("autoImplicit")), Some(&on));
        assert_eq!(
            node.lean_options.get(&name("relaxedAutoImplicit")),
            Some(&on)
        );
        assert!(!node.lean_options.contains_key(&name("pp.unicode.fun")));
        assert!(!node.lean_options.contains_key(&name("pp.mvars.anonymous")));
        // Control: the dependency resolving the same file itself gets its own options, so the
        // absence above is a real difference and not an empty result.
        assert_eq!(cfg.dep_pkgs.len(), 1);
        let owned = resolve_module_in_package(&cfg.dep_pkgs[0], false, "Dep.Probe")
            .expect("the dependency resolves its own module");
        assert_eq!(
            owned.src_path.canonicalize()?,
            node.src_path.canonicalize()?
        );
        assert_eq!(owned.lean_options.get(&name("pp.unicode.fun")), Some(&on));
        assert_eq!(
            owned.lean_options.get(&name("pp.mvars.anonymous")),
            Some(&on)
        );
        assert!(!owned.lean_options.contains_key(&name("autoImplicit")));
        assert!(!owned
            .lean_options
            .contains_key(&name("relaxedAutoImplicit")));
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    const INPUT_DIR_LAKEFILE: &str = r#"import Lake
open Lake DSL
package demo
/-- Solidity read by `solidity_import`. -/
input_dir smokeSources where
  path := "Smoke"
  filter := .extension "sol"
  text := true
lean_lib Early where
  globs := #[.one `Smoke.Both]
lean_lib «Smoke» where
  globs := #[.one `Smoke.A, .one `Smoke.Shared, .one `Smoke.Both]
  needs := #[smokeSources]
lean_lib Other where
  roots := #[`Other]
lean_lib Later where
  globs := #[.one `Smoke.Shared]
"#;
    #[test]
    fn test_dependency_needs_on_sibling_lean_lib_is_recorded_not_rejected() {
        // ProofWidgets as pinned by Mathlib v4.36.0: `lean_lib test` needs the sibling library
        // `ProofWidgets.Demos`. A dependency records it on `test` only; the root fails closed.
        let dir = make_temp_test_dir("dep_needs_sibling_lib");
        let lf = dir.join("lakefile.lean");
        let widgets = "import Lake\nopen Lake DSL System\npackage proofwidgets where\ntarget widgetJsAll pkg : Unit :=\n  pure ()\n@[default_target]\nlean_lib ProofWidgets where\n  needs := #[widgetJsAll]\nlean_lib ProofWidgets.Demos where\n  needs := #[widgetJsAll]\n  globs := #[.submodules `ProofWidgets.Demos]\n@[test_driver]\nlean_lib test where\n  needs := #[ProofWidgets.Demos]\n  globs := #[.submodules `test]\n";
        fs::write(&lf, widgets).unwrap();
        let pkg = parse_lakefile_lean(&dir, &lf, false).unwrap();
        let test_lib = pkg.libs.iter().find(|l| l.name == "test").unwrap();
        assert!(test_lib.needs.is_empty());
        assert!(test_lib
            .unsupported
            .as_deref()
            .unwrap()
            .contains("sibling target `ProofWidgets.Demos`"));
        assert!(pkg.unsupported.is_none());
        assert!(parse_lakefile_lean(&dir, &lf, true).is_err());
        // A name the package does not declare is still rejected outright.
        fs::write(
            &lf,
            widgets.replace("#[ProofWidgets.Demos]", "#[ProofWidgets.Missing]"),
        )
        .unwrap();
        assert!(parse_lakefile_lean(&dir, &lf, false).is_err());
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_issue355_dependency_configuration_syntax_and_security() {
        let dir = make_temp_test_dir("issue355_config");
        let lf = dir.join("lakefile.lean");
        fs::create_dir_all(dir.join("widget/src")).unwrap();
        fs::write(dir.join("widget/package.json"), "{}").unwrap();
        fs::write(dir.join("widget/src/main.ts"), "export {}").unwrap();
        let evmyul = "import Lake\nopen Lake DSL System\npackage «evmyul» {\n  moreLeanArgs := #[\"-DautoImplicit=false\"]\n  moreServerOptions := #[⟨`autoImplicit, false⟩]\n}\ndef cloneWithCache (url : String) := do\n  if true then dbg_trace s!\"Cloning: {url}\"; pure ()\ntarget ffi.o pkg : FilePath := do\n  pure (pkg.buildDir / \"ffi.o\")\nextern_lib libleanffi pkg := do\n  discard <| IO.Process.run {cmd := \"git\", args := #[\"status\"]}\nlean_lib «EvmYul»\n";
        let widgets = "import Lake\nopen Lake DSL System\npackage proofwidgets where\ndef widgetDir : FilePath := \"widget\"\nnonrec def Lake.Package.widgetDir (pkg : Package) : FilePath :=\n  pkg.dir / widgetDir\ndef Lake.Package.runNpmCommand (pkg : Package) := do\n  pure ()\ninput_file widgetPackageJson where\n  path := widgetDir / \"package.json\"\ninput_dir widgetJsSrcs where\n  path := widgetDir / \"src\"\n  filter := .extension <| .mem #[\"ts\", \"tsx\", \"js\", \"jsx\"]\n  text := true\ntarget widgetJsAll pkg : Unit :=\n  pure ()\nlean_lib ProofWidgets where\n  needs := #[widgetJsAll]\n".to_string();
        for src in [evmyul, widgets.as_str()] {
            fs::write(&lf, src).unwrap();
            let pkg = parse_lakefile_lean(&dir, &lf, false).unwrap();
            assert_eq!(pkg.libs.len(), 1);
            assert!(parse_lakefile_lean(&dir, &lf, true).is_err());
        }
        fs::write(&lf, &widgets).unwrap();
        let pkg = parse_lakefile_lean(&dir, &lf, false).unwrap();
        assert_eq!(pkg.inputs[0].path, Path::new("widget/package.json"));
        assert_eq!(pkg.inputs[1].path, Path::new("widget/src"));
        assert!(pkg.libs[0].needs.is_empty());
        assert!(pkg.libs[0].unsupported.is_some());
        assert!(pkg.unsupported.is_none());
        for bad in [
            evmyul.replace("-DautoImplicit=false", "-Ddebug.skipKernelTC=true"),
            evmyul.replace(
                "moreServerOptions := #[⟨`autoImplicit, false⟩]",
                "srcDir := \"../escape\"",
            ),
            evmyul.replace(
                "moreServerOptions := #[⟨`autoImplicit, false⟩]",
                "libName := \"x\"; moreLeanArgs := #[\"-Dwarn.sorry=false\"]",
            ),
            evmyul.replace("  if true then", "  lean_lib Hidden\n  if true then"),
            evmyul.replace("}\ndef clone", "def clone"),
            widgets.replace("needs := #[widgetJsAll]", "needs := #[missing]"),
            widgets.replace("\"widget\"", "\"../escape\""),
            widgets.replace("def widgetDir", "def LeanOption.mk := 0\ndef widgetDir"),
        ] {
            fs::write(&lf, &bad).unwrap();
            assert!(parse_lakefile_lean(&dir, &lf, false).is_err(), "{bad}");
        }
        for field in [
            "plugins := #[`evil]",
            "dynlibs := #[\"evil\"]",
            "backend := .llvm",
            "moreLeancArgs := #[\"-DEVIL\"]",
        ] {
            fs::write(
                &lf,
                evmyul.replace("moreServerOptions := #[⟨`autoImplicit, false⟩]", field),
            )
            .unwrap();
            let pkg = parse_lakefile_lean(&dir, &lf, false).unwrap();
            assert!(
                pkg.unsupported.is_some() || pkg.native_unsupported.is_some(),
                "{field}"
            );
        }
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn test_parse_lakefile_lean_input_targets_and_needs() {
        let dir = make_temp_test_dir("input_targets");
        let lf = dir.join("lakefile.lean");
        fs::create_dir_all(dir.join("Smoke/sub")).unwrap();
        fs::write(dir.join("Smoke/a.sol"), "contract A {}").unwrap();
        fs::write(dir.join("Smoke/sub/b.sol"), "contract B {}").unwrap();
        fs::write(dir.join("Smoke/notes.txt"), "notes").unwrap();
        fs::write(dir.join("spec.json"), "{}").unwrap();
        // 1. `input_dir` + `.extension` filter + `needs` parse; the library records the input.
        fs::write(&lf, INPUT_DIR_LAKEFILE).unwrap();
        let pkg = parse_lakefile_lean(&dir, &lf, true).unwrap();
        let lib = |n: &str| pkg.libs.iter().find(|l| l.name == n).unwrap();
        assert_eq!(lib("Smoke").needs, vec!["smokeSources"]);
        assert!(lib("Other").needs.is_empty() && lib("Later").needs.is_empty());
        let input = &pkg.inputs[0];
        assert_eq!(
            (input.name.as_str(), input.path.as_path(), input.is_dir),
            ("smokeSources", Path::new("Smoke"), true)
        );
        assert_eq!(
            (input.extension.as_deref(), input.text),
            (Some("sol"), true)
        );
        assert_eq!(input.blake3.len(), 64);
        // Lake's own file hash of the input, for the `.trace` files written for Lake.
        assert_eq!(input.lake_hash.len(), 16);
        // 5. `input_file` with `path` (and `needs` on `lean_lib` + `lean_exe`) works too, and tracks the file.
        let file_lf = "import Lake\nopen Lake DSL\npackage demo\ninput_file spec where\n  path := \"spec.json\"\nlean_lib A where\n  needs := #[spec]\nlean_exe «my-driver» where\n  root := `Main\n  needs := #[spec]\n";
        fs::write(&lf, file_lf).unwrap();
        let pkg = parse_lakefile_lean(&dir, &lf, true).unwrap();
        assert_eq!(pkg.inputs[0].path, PathBuf::from("spec.json"));
        assert!(!pkg.inputs[0].is_dir && pkg.libs[0].needs == vec!["spec"]);
        assert_eq!(pkg.exes[0].name, "my-driver");
        assert_eq!(pkg.exes[0].needs, vec!["spec"]);
        fs::write(dir.join("spec.json"), "{\"v\":1}").unwrap();
        let edited = parse_lakefile_lean(&dir, &lf, true).unwrap();
        assert_ne!(pkg.inputs[0].blake3, edited.inputs[0].blake3);
        assert_ne!(pkg.inputs[0].lake_hash, edited.inputs[0].lake_hash);
        // The package digest deliberately does not move: it would invalidate every module of the
        // package, while only the targets that `needs` the input read it (see
        // `module_lake_input_digest`, exercised by the next test).
        assert_eq!(pkg.config_digest, edited.config_digest);
        // Non-empty `needs` on `[[lean_exe]]` in `lakefile.toml` fails closed even for dependencies.
        let toml_path = dir.join("lakefile.toml");
        fs::write(
            &toml_path,
            "name = \"demo\"\n[[lean_exe]]\nname = \"drv\"\nroot = \"Main\"\nneeds = [\"spec\"]\n",
        )
        .unwrap();
        let toml_err = parse_lakefile_toml(&dir, &toml_path, false)
            .unwrap_err()
            .to_string();
        assert!(
            toml_err.contains("Unsupported `needs` on executable `drv`")
                && toml_err.contains("fail-closed"),
            "{toml_err}"
        );
        let _ = fs::remove_file(&toml_path);
        // 4. Everything beyond declarative file inputs still fails closed.
        let base = INPUT_DIR_LAKEFILE;
        let filter = "  filter := .extension \"sol\"\n";
        for (bad, needle) in [
            (
                base.replace(filter, "  filter := .not (.extension \"sol\")\n"),
                "filter",
            ),
            (
                base.replace(filter, "  filter := fun p => p.extension == some \"sol\"\n"),
                "filter",
            ),
            (
                base.replace(
                    filter,
                    "  filter := .extension \"sol\" ||| .extension \"lean\"\n",
                ),
                "filter",
            ),
            (
                base.replace(filter, "  filter := .fileName \"a.sol\"\n"),
                "filter",
            ),
            (
                base.replace(filter, "  filter := .extension #[\"sol\", \"lean\"]\n"),
                "filter",
            ),
            (base.replace("  text := true\n", "  kind := 1\n"), "kind"),
            (
                base.replace("needs := #[smokeSources]", "needs := #[Other]"),
                "`Other`",
            ),
            (
                base.replace("needs := #[smokeSources]", "needs := #[`+Other]"),
                "needs",
            ),
            (
                base.replace("needs := #[smokeSources]", "needs := #[demo/smokeSources]"),
                "needs",
            ),
            (
                base.replace(
                    "needs := #[smokeSources]",
                    "needs := #[smokeSources:default]",
                ),
                "needs",
            ),
            (
                base.replace(
                    "  roots := #[`Other]\n",
                    "  roots := #[`Other]\n  needs := #[nope]\n",
                ),
                "`nope`",
            ),
            (
                base.replace(
                    "input_dir smokeSources where",
                    "input_dir smokeSources := {}",
                ),
                "input_dir",
            ),
            (base.replace("\"Smoke\"", "\"Missing\""), "smokeSources"),
            // A file input may not read outside its own package.
            (base.replace("\"Smoke\"", "\"/etc\""), "/etc"),
            (base.replace("\"Smoke\"", "\"../Smoke\""), "../Smoke"),
            // `needs` resolves input targets by name, so duplicates are ambiguous.
            (
                base.replace(
                    "lean_lib «Smoke» where",
                    "input_dir smokeSources where\n  path := \"Smoke\"\nlean_lib «Smoke» where",
                ),
                "Duplicate Lake input target `smokeSources`",
            ),
            (
                file_lf.replace(
                    "  path := \"spec.json\"\n",
                    "  path := \"spec.json\"\n  filter := .extension \"json\"\n",
                ),
                "filter",
            ),
            (
                file_lf.replace("needs := #[spec]", "needs := #[spec, other]"),
                "`other`",
            ),
            (
                file_lf.replace(
                    "  root := `Main\n  needs := #[spec]\n",
                    "  root := `Main\n  needs := #[spec, missingExeInput]\n",
                ),
                "executable `my-driver`",
            ),
        ] {
            fs::write(&lf, &bad).unwrap();
            let err = parse_lakefile_lean(&dir, &lf, true)
                .unwrap_err()
                .to_string();
            assert!(
                err.contains(needle) && err.contains("fail-closed"),
                "{bad}\n=> {err}"
            );
        }
        fs::remove_dir_all(dir).unwrap();
    }
    #[test]
    fn test_lake_input_digest_reaches_module_and_project_keys() {
        // `compute_module_cas_key` and `compute_shard_key_with_args` fold in
        // `splitter::allowed_axioms()`, which several tests set and restore process-wide -- some
        // under `env_test_lock` (`pack::test_check_shard_http_offload_and_cache_hit`) and some
        // under `BWRAP_TEST_ENV_LOCK` (`check`, `mcp`, `zygote`). A key read between two such
        // mutations moves for a reason that has nothing to do with the inputs under test, so both
        // locks are held, `env_test_lock` first as everywhere else.
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _bwrap_guard = BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = make_temp_test_dir("input_keys");
        fs::create_dir_all(dir.join("Smoke/sub")).unwrap();
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(dir.join("lakefile.lean"), INPUT_DIR_LAKEFILE).unwrap();
        fs::write(dir.join("Smoke/A.lean"), "def a : Nat := 1\n").unwrap();
        fs::write(dir.join("Smoke/Shared.lean"), "def s : Nat := 1\n").unwrap();
        fs::write(dir.join("Smoke/Both.lean"), "def b : Nat := 1\n").unwrap();
        fs::write(dir.join("Other.lean"), "def o : Nat := 1\n").unwrap();
        fs::write(dir.join("Smoke/a.sol"), "contract A {}").unwrap();
        fs::write(dir.join("Smoke/sub/b.sol"), "contract B {}").unwrap();
        fs::write(dir.join("Smoke/notes.txt"), "notes").unwrap();
        fs::write(dir.join("outside.sol"), "contract O {}").unwrap();
        // (module CAS keys of `Smoke.A` / `Smoke.Shared` / `Smoke.Both` / `Other`, project fold)
        let keys = || {
            let cfg = resolve_project_config(&dir).unwrap();
            let dag = build_module_dag(&cfg, &[]).unwrap();
            let key = |m: &str| compute_module_cas_key(&cfg, &dag.nodes[m], &[], false).unwrap();
            // Attribution of a module two libraries can build: a module request (`lake build +Mod`)
            // or an import takes the LAST such library (Lake v4.31 `Package.findModule?` =
            // `leanLibs.findSomeRev?`, which `resolve_module_in_package` mirrors), while
            // `build_module_dag` attributes dual-homed modules to a sound covering input-bearing
            // library (`sound_extra_dep_candidate_libs`) so the native trace writer and all 4
            // verifiers agree even when a 0-`needs` library (`Early`) precedes `Smoke`. The digest
            // folds the union over every library that can build the module, so either attribution
            // invalidates.
            let lake_target = |m: &str| {
                resolve_module_in_package(&cfg.root_pkg, true, m)
                    .unwrap()
                    .target_name
            };
            assert_eq!(dag.nodes["Smoke.A"].target_name, "Smoke");
            assert_eq!(
                (
                    dag.nodes["Smoke.Shared"].target_name.as_str(),
                    lake_target("Smoke.Shared").as_str()
                ),
                ("Smoke", "Later")
            );
            assert_eq!(
                (
                    dag.nodes["Smoke.Both"].target_name.as_str(),
                    lake_target("Smoke.Both").as_str()
                ),
                ("Smoke", "Smoke")
            );
            let mut h = blake3::Hasher::new();
            lake_build::update_with_lake_input_digests(&mut h, &dir).unwrap();
            (
                key("Smoke.A"),
                key("Smoke.Shared"),
                key("Smoke.Both"),
                key("Other"),
                h.finalize().to_hex().to_string(),
            )
        };
        let k0 = keys();
        // 3. Non-matching extension inside `path`, or a `.sol` outside `path`: keys unchanged.
        fs::write(dir.join("Smoke/notes.txt"), "edited notes").unwrap();
        fs::write(dir.join("outside.sol"), "contract O2 {}").unwrap();
        assert_eq!(keys(), k0);
        // 2. A matched `.sol` (nested too) changes the key of every module a `needs`-ing library
        //    can build, but not of a library that needs no input.
        fs::write(dir.join("Smoke/sub/b.sol"), "contract B2 {}").unwrap();
        let k1 = keys();
        assert!(k1.0 != k0.0 && k1.4 != k0.4);
        // Conservative on both attributions: `Smoke.Shared` is attributed to `Later` by Lake and
        // `Smoke.Both` to `Early` by the DAG, yet `Smoke` can build both, so both keys move.
        assert!(k1.1 != k0.1 && k1.2 != k0.2);
        assert_eq!(k1.3, k0.3, "`Other` needs no input, so its key is stable");
        fs::write(dir.join("Smoke/c.sol"), "contract C {}").unwrap();
        let k2 = keys();
        assert!(k2.0 != k1.0 && k2.1 != k1.1 && k2.2 != k1.2 && k2.4 != k1.4);
        assert_eq!(k2.3, k0.3);
        // A root config that declares inputs but does not resolve statically fails closed
        // instead of yielding a project key that silently drops them.
        let bad = INPUT_DIR_LAKEFILE.replace(".extension \"sol\"", ".fileName \"a.sol\"");
        fs::write(dir.join("lakefile.lean"), bad).unwrap();
        let err = lake_build::update_with_lake_input_digests(&mut blake3::Hasher::new(), &dir)
            .unwrap_err()
            .to_string();
        assert!(err.contains("declares file inputs"), "{err}");
        fs::remove_dir_all(dir).unwrap();
    }

    /// Every content-derived cache key a `check` consults must move when a matched input is edited.
    ///
    /// The per-module CAS key already did, but `check` does not always compute one: it splits the
    /// file, looks the split up by `compute_file_split_key_with_deps`, and looks each theorem up by
    /// `compute_shard_key_with_args` / `compute_fission_store_key_with_args`, all of which are
    /// derived from the `.lean` bytes and the digests of what the file *imports*. An `input_dir`
    /// file is neither, so all four were blind to it. `compute_imported_olean_interface_hashes`
    /// carries the inputs as one extra dependency entry, which is what moves all four at once --
    /// including for a file with no imports at all, where that function used to return early with
    /// an empty list.
    ///
    /// Asserted at the level of the keys rather than end to end on purpose. A theorem *shard* is
    /// elaborated from a relocated input context, where `include_str` -- the only way a proof can
    /// read a declared input -- fails outright with "cannot compute parent directory", so no shard
    /// that reads an input can be elaborated, let alone cached, and the "edit the `.sol`, get a
    /// green cached shard" shape is not reachable through this path today. What is reachable is a
    /// stale `.olean` (covered end to end by
    /// `pr_verify::tests::test_warm_build_dir_rejects_oleans_stale_against_edited_lake_input`),
    /// whose digest these same keys already depend on. Folding the inputs in here keeps that
    /// independent of the `.olean` freshness logic being right.
    #[test]
    fn test_lake_input_digest_reaches_shard_split_and_fission_keys() {
        // Drives the process-global Lake-input memo window, and the shard key below folds in
        // `splitter::allowed_axioms()`, which other tests mutate under either lock.
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _bwrap_guard = BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = make_temp_test_dir("input_shard_keys");
        fs::create_dir_all(dir.join("Smoke")).unwrap();
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(dir.join("lakefile.lean"), INPUT_DIR_LAKEFILE).unwrap();
        fs::write(dir.join("Smoke/Shared.lean"), "def s : Nat := 1\n").unwrap();
        fs::write(dir.join("Smoke/Both.lean"), "def b : Nat := 1\n").unwrap();
        fs::write(dir.join("Other.lean"), "def o : Nat := 1\n").unwrap();
        fs::write(dir.join("Smoke/a.sol"), "contract A {}").unwrap();
        fs::write(dir.join("Smoke/notes.txt"), "notes").unwrap();
        fs::write(dir.join("outside.sol"), "contract O {}").unwrap();
        // Two sources: one with an import (the old non-empty path) and one without (the path that
        // returned an empty dependency list and so could not carry anything).
        let imports_src = "import Smoke.Shared\ntheorem t : s = 1 := by rfl\n";
        let no_imports_src = "theorem u : (1 : Nat) = 1 := by rfl\n";
        fs::write(dir.join("Smoke/A.lean"), imports_src).unwrap();

        // (dep hashes, file-split key, prefix_env_hash, shard key, fission key) for both sources.
        // Each call stands for a fresh command, so it must see the inputs on disk.
        let keys = || {
            reset_lake_inputs_tag_memo();
            [imports_src, no_imports_src].map(|src| {
                let deps = lake_build::compute_imported_olean_interface_hashes(src, &dir, None);
                let sb = blake3::hash(src.as_bytes()).to_hex().to_string();
                let split = crate::splitter::split_lean_source(src, &deps);
                let shard = split
                    .shards
                    .first()
                    .expect("both sources declare one theorem")
                    .clone();
                let shard_key = lake_build::compute_shard_key_with_args("tc", &shard, &[], None);
                (
                    deps.clone(),
                    lake_build::compute_file_split_key_with_deps(&sb, &deps),
                    shard.prefix_env_hash.clone(),
                    shard_key.clone(),
                    crate::check::compute_fission_store_key_with_args(
                        "tc",
                        &shard.prefix_env_hash,
                        &shard_key,
                        &[],
                    ),
                )
            })
        };
        let k0 = keys();
        assert!(
            k0.iter()
                .all(|k| k.0.iter().any(|d| d.starts_with('\u{0}'))),
            "a workspace with inputs must carry the synthetic input entry even with no imports"
        );

        // An edit the filter excludes, or a `.sol` outside `path`, must change nothing.
        fs::write(dir.join("Smoke/notes.txt"), "edited notes").unwrap();
        fs::write(dir.join("outside.sol"), "contract O2 {}").unwrap();
        assert_eq!(keys(), k0, "an unmatched file must not move any key");

        // A matched edit must move all five, for the importing and the import-free source alike.
        fs::write(dir.join("Smoke/a.sol"), "contract AMuchLongerName {}").unwrap();
        let k1 = keys();
        for (i, (a, b)) in k0.iter().zip(k1.iter()).enumerate() {
            assert_ne!(a.0, b.0, "source {i}: dependency digests");
            assert_ne!(a.1, b.1, "source {i}: file split key");
            assert_ne!(a.2, b.2, "source {i}: prefix_env_hash");
            assert_ne!(a.3, b.3, "source {i}: theorem shard key");
            assert_ne!(a.4, b.4, "source {i}: proof fission store key");
        }
        // Restoring the bytes restores the keys: the invalidation is content-driven, not a blanket
        // "this project declares inputs, so never hit".
        fs::write(dir.join("Smoke/a.sol"), "contract A {}").unwrap();
        assert_eq!(keys(), k0);

        // A workspace that declares no inputs keeps byte-identical keys and pays nothing.
        let plain = make_temp_test_dir("no_input_shard_keys");
        fs::write(plain.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            plain.join("lakefile.toml"),
            "name = \"plain\"\n[[lean_lib]]\nname = \"P\"\nroots = [\"P\"]\n",
        )
        .unwrap();
        assert!(!workspace_may_declare_lake_inputs(&plain));
        assert_eq!(project_lake_inputs_tag(&plain), None);
        assert_eq!(
            lake_build::compute_imported_olean_interface_hashes(no_imports_src, &plain, None),
            Vec::<String>::new()
        );
        fs::remove_dir_all(plain).unwrap();
        fs::remove_dir_all(dir).unwrap();
    }

    /// A dependency package's declared inputs are read while *its* modules elaborate, so they have
    /// to reach the same guards the root package's do, and a dependency whose declared input cannot
    /// be read must fail the resolve instead of hashing to a constant.
    #[test]
    fn test_dependency_package_lake_inputs_are_folded_and_fail_closed() {
        // Drives the process-global Lake-input memo window.
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = make_temp_test_dir("dep_inputs");
        let dep_dir = dir.join(".lake/packages/dep_pkg");
        fs::create_dir_all(dep_dir.join("DepPkg")).unwrap();
        fs::create_dir_all(dep_dir.join("Data")).unwrap();
        fs::create_dir_all(dir.join("App")).unwrap();
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            dir.join("lakefile.toml"),
            "name = \"app_pkg\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n",
        )
        .unwrap();
        fs::write(
            dir.join("lake-manifest.json"),
            r#"{"version":"1.2.0","packagesDir":".lake/packages","packages":[{"type":"path","name":"dep_pkg","dir":".lake/packages/dep_pkg","configFile":"lakefile.lean","inherited":false}],"name":"app_pkg","lakeDir":".lake","fixedToolchain":false}"#,
        )
        .unwrap();
        fs::write(dir.join("App/A.lean"), "def a : Nat := 1\n").unwrap();
        fs::write(
            dep_dir.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage dep_pkg\ninput_dir depSources where\n  path := \"Data\"\n  filter := .extension \"sol\"\nlean_lib DepPkg where\n  globs := #[.submodules `DepPkg]\n  needs := #[depSources]\n",
        )
        .unwrap();
        fs::write(dep_dir.join("DepPkg/Base.lean"), "def d : Nat := 1\n").unwrap();
        fs::write(dep_dir.join("Data/d.sol"), "contract D {}").unwrap();

        // (workspace digest, `build` / `ci-verify` project fold, dependency-hash tag)
        let folds = || {
            reset_lake_inputs_tag_memo();
            let cfg = resolve_project_config(&dir).unwrap();
            let mut h = blake3::Hasher::new();
            lake_build::update_with_lake_input_digests(&mut h, &dir).unwrap();
            (
                workspace_lake_inputs_digest(&cfg).unwrap(),
                h.finalize().to_hex().to_string(),
                project_lake_inputs_tag(&dir),
            )
        };
        let f0 = folds();
        assert!(
            f0.0.contains("dep_pkg/depSources") && f0.2.is_some(),
            "a dependency's inputs must appear in the workspace digest: {:?}",
            f0
        );
        fs::write(dep_dir.join("Data/d.sol"), "contract DLonger {}").unwrap();
        let f1 = folds();
        assert!(
            f1.0 != f0.0 && f1.1 != f0.1 && f1.2 != f0.2,
            "editing a dependency's input must move every workspace-wide fold"
        );

        // An unreadable dependency input is an error. It used to hash to the constant
        // `"unreadable"`, which compares equal across two different sets of bytes -- so a later
        // readable edit would have matched the recorded digest and reused the stale `.olean`.
        fs::remove_dir_all(dep_dir.join("Data")).unwrap();
        let err = resolve_project_config(&dir).unwrap_err().to_string();
        assert!(err.contains("Unreadable Lake input `depSources`"), "{err}");
        // And that unresolvable workspace fails closed rather than emitting a deterministic tag.
        reset_lake_inputs_tag_memo();
        assert!(
            try_project_lake_inputs_tag(&dir).is_err(),
            "an unresolvable workspace that declares inputs must fail closed"
        );
        let t_a = project_lake_inputs_tag(&dir);
        let t_b = project_lake_inputs_tag(&dir);
        assert!(
            t_a.is_some() && t_b.is_some() && t_a != t_b,
            "fallback tags on unresolved workspaces must be fresh nonces, never colliding: {t_a:?} vs {t_b:?}"
        );
        assert!(
            lake_build::update_with_lake_input_digests(&mut blake3::Hasher::new(), &dir).is_err(),
            "a project key must not silently drop inputs it cannot read"
        );

        // `needs` in a dependency's `lakefile.toml` is refused rather than dropped: this parser
        // reads no input declarations out of TOML, so a kept `needs` would name an input that
        // nothing hashes.
        fs::create_dir_all(dep_dir.join("Data")).unwrap();
        fs::write(dep_dir.join("Data/d.sol"), "contract D {}").unwrap();
        fs::remove_file(dep_dir.join("lakefile.lean")).unwrap();
        fs::write(
            dep_dir.join("lakefile.toml"),
            "name = \"dep_pkg\"\n[[lean_lib]]\nname = \"DepPkg\"\nglobs = [\"DepPkg.+\"]\nneeds = [\"depSources\"]\n",
        )
        .unwrap();
        let err = resolve_package_config(&dep_dir, false)
            .unwrap_err()
            .to_string();
        assert!(err.contains("needs"), "{err}");
        fs::remove_dir_all(dir).unwrap();
    }

    /// A dependency's declared inputs must reach the cache keys wherever the manifest puts that
    /// dependency, not only in `.lake/packages/<name>/lakefile.{lean,toml}`.
    ///
    /// `resolve_project_config` honours four fields that relocate a package: `packagesDir`, a
    /// package's `subDir`, a `type: path` dependency's `dir`, and a `configFile` that is not
    /// `lakefile`. The cheap pre-scan that decides whether a workspace declares inputs at all is
    /// what every key path consults first, so a layout it does not know about is a dependency
    /// whose `input_dir` edit moves *nothing*: `update_with_lake_input_digests` returns before it
    /// hashes anything and `project_lake_inputs_tag` answers `None`, which is indistinguishable
    /// from "this workspace declares no inputs". `build` / `ci-verify` then hit their old action
    /// key and every content-derived shard cache answers from the old bytes.
    #[test]
    fn test_lake_inputs_follow_relocated_dependency_packages() {
        // Drives the process-global Lake-input memo window.
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        const DEP_CFG: &str = "import Lake\nopen Lake DSL\npackage dep_pkg\ninput_dir depSources where\n  path := \"Data\"\n  filter := .extension \"sol\"\nlean_lib DepPkg where\n  globs := #[.submodules `DepPkg]\n  needs := #[depSources]\n";
        // Deliberately mentions neither `input_dir` nor `input_file`: the scan must find the
        // dependency's declaration, not the root's.
        const ROOT_CFG: &str = "import Lake\nopen Lake DSL\npackage app_pkg\n@[default_target]\nlean_lib App where\n  globs := #[.submodules `App]\n";

        let build_workspace = |tag: &str,
                               root_cfg: &str,
                               manifest: Option<&str>,
                               dep_rel: &str,
                               dep_cfg_name: &str|
         -> (PathBuf, PathBuf) {
            let dir = make_temp_test_dir(tag);
            let dep_dir = dir.join(dep_rel);
            fs::create_dir_all(dep_dir.join("DepPkg")).unwrap();
            fs::create_dir_all(dep_dir.join("Data")).unwrap();
            fs::create_dir_all(dir.join("App")).unwrap();
            fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
            fs::write(dir.join("lakefile.lean"), root_cfg).unwrap();
            if let Some(m) = manifest {
                fs::write(dir.join("lake-manifest.json"), m).unwrap();
            }
            fs::write(dir.join("App/A.lean"), "def a : Nat := 1\n").unwrap();
            fs::write(dep_dir.join(dep_cfg_name), DEP_CFG).unwrap();
            fs::write(dep_dir.join("DepPkg/Base.lean"), "def d : Nat := 1\n").unwrap();
            fs::write(dep_dir.join("Data/d.sol"), "contract D {}").unwrap();
            (dir, dep_dir)
        };
        // (project action-key fold, shard dependency-hash tag) -- the two folds a relocated
        // dependency was invisible to.
        let folds = |dir: &Path| -> (String, Option<String>) {
            reset_lake_inputs_tag_memo();
            let mut h = blake3::Hasher::new();
            lake_build::update_with_lake_input_digests(&mut h, dir).unwrap();
            (
                h.finalize().to_hex().to_string(),
                project_lake_inputs_tag(dir),
            )
        };

        for (tag, root_cfg, manifest, dep_rel, dep_cfg_name) in [
            // A `type: path` dependency pointed outside `.lake/packages` entirely, and reading a
            // `configFile` that is not `lakefile.lean`: two misses in one layout.
            (
                "reloc_path_dep",
                ROOT_CFG,
                Some(
                    r#"{"version":"1.2.0","packagesDir":".lake/packages","packages":[{"type":"path","name":"dep_pkg","dir":"vendor/dep_pkg","configFile":"dep_lakefile.lean","inherited":false}],"name":"app_pkg","lakeDir":".lake","fixedToolchain":false}"#,
                ),
                "vendor/dep_pkg",
                "dep_lakefile.lean",
            ),
            // A manifest `packagesDir` plus the package's own `subDir`.
            (
                "reloc_pkgs_dir",
                ROOT_CFG,
                Some(
                    r#"{"version":"1.2.0","packagesDir":"deps","packages":[{"type":"git","name":"dep_pkg","subDir":"sub","inherited":false}],"name":"app_pkg","lakeDir":".lake","fixedToolchain":false}"#,
                ),
                "deps/dep_pkg/sub",
                "lakefile.lean",
            ),
            // No manifest at all: the resolver enumerates the root package's `packagesDir`, which
            // only the root config knows.
            (
                "reloc_root_pkgs_dir",
                "import Lake\nopen Lake DSL\npackage app_pkg where\n  packagesDir := \"deps\"\n@[default_target]\nlean_lib App where\n  globs := #[.submodules `App]\n",
                None,
                "deps/dep_pkg",
                "lakefile.lean",
            ),
        ] {
            let (dir, dep_dir) = build_workspace(tag, root_cfg, manifest, dep_rel, dep_cfg_name);
            assert!(
                workspace_may_declare_lake_inputs(&dir),
                "{tag}: the pre-scan must find the relocated dependency's declaration"
            );
            let cfg = resolve_project_config(&dir).unwrap();
            assert!(
                workspace_lake_inputs_digest(&cfg)
                    .unwrap()
                    .contains("dep_pkg/depSources"),
                "{tag}: the relocated dependency must be adopted and its input digested"
            );
            let f0 = folds(&dir);
            assert!(
                f0.1.is_some(),
                "{tag}: a workspace with inputs must carry a shard tag"
            );
            fs::write(dep_dir.join("Data/d.sol"), "contract DMuchLongerName {}").unwrap();
            let f1 = folds(&dir);
            assert_ne!(
                f1.0, f0.0,
                "{tag}: editing the dependency's input must move the project action key"
            );
            assert_ne!(
                f1.1, f0.1,
                "{tag}: editing the dependency's input must move the shard tag"
            );
            fs::remove_dir_all(dir).unwrap();
        }

        // Negative control: widening the candidate list must not make every workspace answer
        // "may declare inputs", or the fast path this scan protects is gone.
        let (plain, _) = build_workspace(
            "reloc_no_inputs",
            ROOT_CFG,
            Some(
                r#"{"version":"1.2.0","packagesDir":"deps","packages":[],"name":"app_pkg","lakeDir":".lake","fixedToolchain":false}"#,
            ),
            "deps/unused",
            "ignored.txt",
        );
        assert!(
            !workspace_may_declare_lake_inputs(&plain),
            "a workspace whose configs name no input must still take the fast path"
        );
        reset_lake_inputs_tag_memo();
        assert_eq!(project_lake_inputs_tag(&plain), None);
        // And a manifest nobody can parse is the fail-closed answer, not the default layout.
        fs::write(plain.join("lake-manifest.json"), "{not json").unwrap();
        assert!(
            workspace_may_declare_lake_inputs(&plain),
            "an unparseable manifest leaves the dependency set unknown, so it may declare inputs"
        );
        fs::remove_dir_all(plain).unwrap();
    }

    /// The Lake-input memo must not let one request publish into another's window.
    ///
    /// `serve` runs up to 64 handler threads and each calls `reset_lake_inputs_tag_memo`. A
    /// handler that read its input bytes *before* the next handler's reset used to insert them
    /// afterwards, keyed on the project directory alone -- so the next request, whose whole reason
    /// for resetting was that the inputs may have changed, was served the previous request's
    /// digest and hit the cache against bytes that no longer existed.
    ///
    /// Exercised deterministically rather than with threads: `publish_lake_inputs_tag` is the
    /// publication half of `project_lake_inputs_tag`, so calling it with a stale window is exactly
    /// the interleaving a race would produce, without depending on one happening.
    #[test]
    fn test_lake_inputs_tag_memo_rejects_cross_request_publication() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = make_temp_test_dir("input_tag_memo_race");
        fs::create_dir_all(dir.join("Data")).unwrap();
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            dir.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage demo\ninput_dir d where\n  path := \"Data\"\n  filter := .extension \"sol\"\n@[default_target]\nlean_lib Smoke where\n  globs := #[.submodules `Smoke]\n  needs := #[d]\n",
        )
        .unwrap();
        fs::write(dir.join("Data/a.sol"), "contract A {}").unwrap();

        // Request 1 enters, reads the inputs, and is still running.
        reset_lake_inputs_tag_memo();
        let window_1 = LAKE_INPUTS_TAG_MEMO_WINDOW.load(std::sync::atomic::Ordering::SeqCst);
        let tag_1 = project_lake_inputs_tag(&dir).expect("declared inputs produce a tag");
        // The input changes and request 2 opens its own window.
        fs::write(dir.join("Data/a.sol"), "contract AMuchLongerName {}").unwrap();
        reset_lake_inputs_tag_memo();
        // Request 1 now tries to publish what it read before that reset.
        assert!(
            !publish_lake_inputs_tag(&dir, window_1, &Some(tag_1.clone())),
            "a superseded window must not be able to publish into the current one"
        );
        let tag_2 = project_lake_inputs_tag(&dir).expect("still declares inputs");
        assert_ne!(
            tag_1, tag_2,
            "request 2 must read the new bytes, not request 1's digest"
        );

        // The memo is still a memo: a publication from the *current* window is accepted and read
        // back, so the test above is not just observing a disabled cache.
        let window_2 = LAKE_INPUTS_TAG_MEMO_WINDOW.load(std::sync::atomic::Ordering::SeqCst);
        let sentinel = Some("\u{0}lake-inputs:sentinel".to_string());
        assert!(
            publish_lake_inputs_tag(&dir, window_2, &sentinel),
            "the current window must be able to publish"
        );
        assert_eq!(
            project_lake_inputs_tag(&dir),
            sentinel,
            "a same-window entry must be served from the memo"
        );

        // Concurrent handlers resetting and reading at once must stay consistent: every tag any
        // thread observes has to be one of the two digests the two file contents can produce,
        // never a mix and never a value from a window that had already ended.
        reset_lake_inputs_tag_memo();
        fs::write(dir.join("Data/a.sol"), "contract A {}").unwrap();
        let legal = {
            reset_lake_inputs_tag_memo();
            let a = project_lake_inputs_tag(&dir).unwrap();
            fs::write(dir.join("Data/a.sol"), "contract AMuchLongerName {}").unwrap();
            reset_lake_inputs_tag_memo();
            let b = project_lake_inputs_tag(&dir).unwrap();
            [a, b]
        };
        let shared_dir = dir.clone();
        let handles: Vec<_> = (0..8)
            .map(|_| {
                let d = shared_dir.clone();
                let legal = legal.clone();
                std::thread::spawn(move || {
                    for _ in 0..8 {
                        reset_lake_inputs_tag_memo();
                        let t = project_lake_inputs_tag(&d).expect("declared inputs");
                        assert!(legal.contains(&t), "observed an impossible tag: {t}");
                    }
                })
            })
            .collect();
        for (i, h) in handles.into_iter().enumerate() {
            h.join()
                .unwrap_or_else(|_| panic!("handler thread {i} panicked"));
        }
        fs::remove_dir_all(dir).unwrap();
    }

    /// An unknown field, or a `filter` this parser does not recognise, on a *dependency's*
    /// `input_dir` must fail closed instead of being silently dropped.
    ///
    /// The root package has always failed closed here. A dependency's fell through a bare
    /// `_ => {}`, so the resolve reported a clean config and a digest derived from whatever set of
    /// files *this* parser happened to select -- while the field that was ignored is precisely the
    /// one that decides which files Lake reads. Routing it through `unsupported_lake_field` puts it
    /// on the same footing as every other dependency field: recorded, promoted onto the package so
    /// `build_module_dag` refuses to publish a Lake trace for any of its modules, and spelled into
    /// the input digests so no key can collide with one from a declaration turbo-lean understood.
    #[test]
    fn test_dependency_input_unsupported_field_fails_closed() {
        // Drives the process-global Lake-input memo window.
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = make_temp_test_dir("dep_input_unsupported");
        let dep_dir = dir.join(".lake/packages/dep_pkg");
        fs::create_dir_all(dep_dir.join("Data")).unwrap();
        fs::create_dir_all(dep_dir.join("DepPkg")).unwrap();
        fs::create_dir_all(dir.join("App")).unwrap();
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            dir.join("lakefile.toml"),
            "name = \"app_pkg\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n",
        )
        .unwrap();
        fs::write(
            dir.join("lake-manifest.json"),
            r#"{"version":"1.2.0","packagesDir":".lake/packages","packages":[{"type":"path","name":"dep_pkg","dir":".lake/packages/dep_pkg","configFile":"lakefile.lean","inherited":false}],"name":"app_pkg","lakeDir":".lake","fixedToolchain":false}"#,
        )
        .unwrap();
        fs::write(dir.join("App/A.lean"), "def a : Nat := 1\n").unwrap();
        fs::write(dep_dir.join("DepPkg/Base.lean"), "def d : Nat := 1\n").unwrap();
        fs::write(dep_dir.join("Data/d.sol"), "contract D {}").unwrap();
        let write_cfg = |extra: &str| {
            fs::write(
                dep_dir.join("lakefile.lean"),
                format!(
                    "import Lake\nopen Lake DSL\npackage dep_pkg\ninput_dir depSources where\n  path := \"Data\"\n{extra}lean_lib DepPkg where\n  globs := #[.submodules `DepPkg]\n  needs := #[depSources]\n"
                ),
            )
            .unwrap();
        };
        let workspace_digest = || {
            workspace_lake_inputs_digest(&resolve_project_config(&dir).expect("workspace resolves"))
        };

        // The understood baseline: a recognised filter leaves nothing unsupported, and the digest
        // is the input's content hash.
        write_cfg("  filter := .extension \"sol\"\n");
        let ok = resolve_package_config(&dep_dir, false).unwrap();
        assert!(
            ok.inputs[0].unsupported.is_none() && ok.unsupported.is_none(),
            "a recognised `filter` must stay supported"
        );
        let ok_digest = workspace_digest().expect("supported input digests cleanly");
        assert!(
            ok_digest.contains(&ok.inputs[0].blake3) && !ok_digest.contains("unsupported:"),
            "{ok_digest}"
        );

        for extra in [
            // An unknown field.
            "  followSymlinks := true\n",
            // A `filter` that is not `.extension "<ext>"`. Keeping every file of the directory is a
            // superset of what Lake selects, but it is not the same set, and the next filter form
            // Lake grows may just as easily be a narrower one that reads files this parser skips.
            "  filter := .name \"d.sol\"\n",
        ] {
            write_cfg(extra);
            // The root package still fails the parse outright.
            let err = resolve_package_config(&dep_dir, true)
                .unwrap_err()
                .to_string();
            assert!(
                err.contains("Unsupported `input_dir` field")
                    && err.contains("fail-closed static Lake config gate"),
                "{extra}: {err}"
            );
            // A dependency records it, and it is promoted onto the package, which is the slot
            // `build_module_dag` checks before it builds any of the package's modules.
            let dep = resolve_package_config(&dep_dir, false).unwrap();
            let why = dep.inputs[0]
                .unsupported
                .clone()
                .unwrap_or_else(|| panic!("{extra}: a dependency's input field must be recorded"));
            assert!(
                why.contains("Unsupported `input_dir` field"),
                "{extra}: {why}"
            );
            assert_eq!(
                dep.unsupported.as_deref(),
                Some(why.as_str()),
                "{extra}: an unread input must make every module of the package fail closed"
            );
            // Both `workspace_lake_inputs_digest` and `try_project_lake_inputs_tag` must fail
            // closed (`Err`) rather than emitting a constant placeholder string that would compare
            // equal across edits to the underlying input bytes.
            let digest_err = workspace_digest()
                .expect_err("unsupported dependency input must fail closed")
                .to_string();
            assert!(
                digest_err.contains("Unsupported Lake input `dep_pkg/depSources`"),
                "{extra}: {digest_err}"
            );
            reset_lake_inputs_tag_memo();
            let tag_err = try_project_lake_inputs_tag(&dir)
                .expect_err("try_project_lake_inputs_tag must fail closed on unsupported dep input")
                .to_string();
            assert!(
                tag_err.contains("Unsupported Lake input `dep_pkg/depSources`"),
                "{extra}: {tag_err}"
            );
            let fallback_1 = project_lake_inputs_tag(&dir);
            fs::write(dep_dir.join("Data/other.txt"), "edited bytes").unwrap();
            reset_lake_inputs_tag_memo();
            let fallback_2 = project_lake_inputs_tag(&dir);
            assert!(
                fallback_1.is_some() && fallback_2.is_some() && fallback_1 != fallback_2,
                "{extra}: non-Result fallback tags must never collide across edits: {fallback_1:?} vs {fallback_2:?}"
            );
            let _ = fs::remove_file(dep_dir.join("Data/other.txt"));
        }
        fs::remove_dir_all(dir).unwrap();
    }

    /// An input path may only name plain files inside the package.
    ///
    /// Lake follows a symlink out of the checkout and quietly skips a FIFO. Both would let a
    /// declared "input" stand for bytes that no diff of the repository reports and that no digest
    /// can reproduce -- and `fs::read` on a FIFO blocks the build forever. Both are refused here,
    /// on the host, before any sandbox is entered.
    #[test]
    #[cfg(unix)]
    fn test_lake_input_rejects_escaping_symlinks_and_non_regular_files() {
        let dir = make_temp_test_dir("input_symlink");
        let proj = dir.join("proj");
        fs::create_dir_all(proj.join("Data/sub")).unwrap();
        fs::write(dir.join("outside.sol"), "contract Outside {}").unwrap();
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            proj.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage demo\ninput_dir smokeSources where\n  path := \"Data\"\n  filter := .extension \"sol\"\n@[default_target]\nlean_lib Smoke where\n  globs := #[.one `Smoke.A]\n  needs := #[smokeSources]\n",
        )
        .unwrap();
        fs::write(proj.join("Data/a.sol"), "contract A {}").unwrap();
        let resolve = || resolve_package_config(&proj, true);
        let digest = || resolve().unwrap().inputs[0].blake3.clone();
        let base = digest();

        // 1. A symlink to a file inside the package stays allowed, and its bytes are hashed.
        fs::write(proj.join("Data/sub/real.sol"), "contract Real {}").unwrap();
        std::os::unix::fs::symlink("sub/real.sol", proj.join("Data/link_in.sol")).unwrap();
        let with_inside_link = digest();
        assert_ne!(
            with_inside_link, base,
            "a contained symlink must still contribute its bytes"
        );

        // 2. A symlink out of the package root fails closed. Lake would follow it and hash bytes
        // that `git diff` cannot report, so pr-verify would call a changed input unchanged.
        std::os::unix::fs::symlink(dir.join("outside.sol"), proj.join("Data/escape.sol")).unwrap();
        let err = resolve().unwrap_err().to_string();
        assert!(
            err.contains("outside the package root") && err.contains("escape.sol"),
            "{err}"
        );
        fs::remove_file(proj.join("Data/escape.sol")).unwrap();
        assert_eq!(
            digest(),
            with_inside_link,
            "removing it restores the digest"
        );

        // 3. A dangling symlink fails closed too, rather than being skipped.
        std::os::unix::fs::symlink("nowhere.sol", proj.join("Data/dangling.sol")).unwrap();
        assert!(resolve().is_err(), "a dangling input symlink must fail");
        fs::remove_file(proj.join("Data/dangling.sol")).unwrap();

        // 3b. A symlinked *directory* escapes just as effectively, and this is the case a
        // leaf-only check misses: `follow_links` descends through it, so the entry it yields is an
        // ordinary file and its own metadata says nothing about the escape.
        fs::create_dir_all(dir.join("outside_dir")).unwrap();
        fs::write(dir.join("outside_dir/x.sol"), "contract X {}").unwrap();
        std::os::unix::fs::symlink(dir.join("outside_dir"), proj.join("Data/linked_dir")).unwrap();
        let err = resolve().unwrap_err().to_string();
        assert!(
            err.contains("outside the package root") && err.contains("x.sol"),
            "{err}"
        );
        fs::remove_file(proj.join("Data/linked_dir")).unwrap();
        assert_eq!(digest(), with_inside_link);

        // 4. A non-regular file matching the filter fails closed. Reading it would block forever.
        let fifo = proj.join("Data/pipe.sol");
        assert!(
            std::process::Command::new("mkfifo")
                .arg(&fifo)
                .status()
                .is_ok_and(|s| s.success()),
            "mkfifo must be available to exercise the non-regular-file gate"
        );
        let err = resolve().unwrap_err().to_string();
        assert!(
            err.contains("is not a regular file") && err.contains("pipe.sol"),
            "{err}"
        );
        // A non-regular file the filter excludes is irrelevant and must not break the resolve.
        fs::rename(&fifo, proj.join("Data/pipe.txt")).unwrap();
        assert_eq!(digest(), with_inside_link);

        // 5. The same two gates apply to an `input_file` naming the path directly.
        fs::write(
            proj.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage demo\ninput_file specFile where\n  path := \"spec.json\"\n@[default_target]\nlean_lib Smoke where\n  globs := #[.one `Smoke.A]\n  needs := #[specFile]\n",
        )
        .unwrap();
        std::os::unix::fs::symlink(dir.join("outside.sol"), proj.join("spec.json")).unwrap();
        let err = resolve().unwrap_err().to_string();
        assert!(err.contains("outside the package root"), "{err}");
        fs::remove_file(proj.join("spec.json")).unwrap();
        assert!(std::process::Command::new("mkfifo")
            .arg(proj.join("spec.json"))
            .status()
            .is_ok_and(|s| s.success()));
        let err = resolve().unwrap_err().to_string();
        assert!(err.contains("is not a regular file"), "{err}");
        fs::remove_dir_all(dir).unwrap();
    }

    /// The per-command memo must not outlive its command: the whole point of folding the inputs
    /// into the keys is that an edit is seen, and a `serve` / MCP process handles many edits.
    #[test]
    fn test_lake_inputs_tag_memo_is_reset_between_commands() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = make_temp_test_dir("input_tag_memo");
        fs::create_dir_all(dir.join("Data")).unwrap();
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            dir.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage demo\ninput_dir d where\n  path := \"Data\"\n  filter := .extension \"sol\"\n@[default_target]\nlean_lib Smoke where\n  globs := #[.submodules `Smoke]\n  needs := #[d]\n",
        )
        .unwrap();
        fs::write(dir.join("Data/a.sol"), "contract A {}").unwrap();
        reset_lake_inputs_tag_memo();
        let t0 = project_lake_inputs_tag(&dir).expect("declared inputs produce a tag");
        // Within one command the digest is stable even though the bytes moved: that is the memo,
        // and it is exactly the window `reset_lake_inputs_tag_memo` exists to close.
        fs::write(dir.join("Data/a.sol"), "contract AMuchLongerName {}").unwrap();
        assert_eq!(project_lake_inputs_tag(&dir).as_deref(), Some(t0.as_str()));
        // Across the boundary the edit must be visible.
        reset_lake_inputs_tag_memo();
        let t1 = project_lake_inputs_tag(&dir).expect("still declares inputs");
        assert_ne!(t0, t1, "a reset command window must re-read the inputs");
        reset_lake_inputs_tag_memo();
        fs::write(dir.join("Data/a.sol"), "contract A {}").unwrap();
        assert_eq!(project_lake_inputs_tag(&dir).as_deref(), Some(t0.as_str()));
        fs::remove_dir_all(dir).unwrap();
    }

    /// Sorting the selected files by raw bytes agrees with Lake's `String` order on valid UTF-8 and,
    /// unlike `to_string_lossy`, cannot collapse two distinct paths onto one sort key.
    #[test]
    fn test_lake_input_dir_file_order_is_byte_sorted() {
        let dir = make_temp_test_dir("input_order");
        fs::create_dir_all(dir.join("Data")).unwrap();
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            dir.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage demo\ninput_dir d where\n  path := \"Data\"\n  filter := .extension \"sol\"\n@[default_target]\nlean_lib Smoke where\n  globs := #[.one `Smoke.A]\n  needs := #[d]\n",
        )
        .unwrap();
        // `Z` (0x5A) sorts before `a` (0x61) by byte, as it does by Lean `Char` code point.
        for (name, body) in [("Z.sol", "z"), ("a.sol", "a")] {
            fs::write(dir.join("Data").join(name), body).unwrap();
        }
        let forward = resolve_package_config(&dir, true).unwrap().inputs[0]
            .blake3
            .clone();
        // Rewriting the files in the opposite creation order must not change the digest: the order
        // comes from the paths, not from the directory iteration order.
        for (name, body) in [("a.sol", "a"), ("Z.sol", "z")] {
            fs::write(dir.join("Data").join(name), body).unwrap();
        }
        assert_eq!(
            resolve_package_config(&dir, true).unwrap().inputs[0].blake3,
            forward
        );
        // Swapping the two bodies must change it, which is what proves the order is load-bearing.
        for (name, body) in [("Z.sol", "a"), ("a.sol", "z")] {
            fs::write(dir.join("Data").join(name), body).unwrap();
        }
        assert_ne!(
            resolve_package_config(&dir, true).unwrap().inputs[0].blake3,
            forward
        );
        fs::remove_dir_all(dir).unwrap();
    }
    #[test]
    fn test_lake_input_dir_needs_trace_differential_against_lake() {
        let dir = make_temp_test_dir("input_trace");
        let proj = dir.join("proj");
        fs::create_dir_all(proj.join("Smoke")).unwrap();
        fs::create_dir_all(proj.join("Data/sub")).unwrap();
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            proj.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage demo\ninput_dir smokeSources where\n  path := \"Data\"\n  filter := .extension \"sol\"\n  text := true\ninput_file specFile where\n  path := \"spec.json\"\n@[default_target]\nlean_lib Smoke where\n  globs := #[.one `Smoke.A]\n  needs := #[smokeSources, specFile]\nlean_exe drv where\n  root := `Driver\n  needs := #[smokeSources, specFile]\n",
        )
        .unwrap();
        fs::write(proj.join("Smoke/A.lean"), "def a : Nat := 1\n").unwrap();
        fs::write(
            proj.join("Driver.lean"),
            "def main : IO Unit := IO.println \"ok\"\n",
        )
        .unwrap();
        fs::write(proj.join("Data/a.sol"), "contract A {}\n").unwrap();
        fs::write(proj.join("Data/sub/b.sol"), "contract B {}\n").unwrap();
        fs::write(proj.join("Data/notes.txt"), "ignored\n").unwrap();
        fs::write(proj.join("spec.json"), "{\"v\":1}\n").unwrap();
        let lake_bin = match resolve_project_config(&proj) {
            Ok(cfg) => cfg.lean_bin.with_file_name("lake"),
            Err(_) => return,
        };
        if !lake_bin.is_file() {
            return;
        }
        let mut store = TurboStore::open(Some(&dir.join(".turbo_store"))).unwrap();
        let trace_path = proj.join(".lake/build/lib/lean/Smoke/A.trace");
        let exe_trace_path = proj.join(".lake/build/lib/lean/Driver.trace");
        let dep_hash = |p: &Path| -> serde_json::Value {
            serde_json::from_slice::<serde_json::Value>(&fs::read(p).unwrap()).unwrap()["depHash"]
                .clone()
        };
        build_project_modules_native(
            &mut store,
            &proj,
            &["Smoke:c".to_string(), "@demo/drv:default".to_string()],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .unwrap();
        let native_dep_hash = dep_hash(&trace_path);
        let native_exe_dep_hash = dep_hash(&exe_trace_path);
        assert!(
            Command::new(&lake_bin)
                .args(["build", "--no-build", "Smoke", "+Driver:olean"])
                .current_dir(&proj)
                .status()
                .unwrap()
                .success(),
            "`lake build --no-build` must accept artifacts of both `lean_lib` and `lean_exe` with `needs` inputs"
        );
        fs::remove_dir_all(proj.join(".lake/build")).unwrap();
        assert!(Command::new(&lake_bin)
            .args(["build", "Smoke", "@demo/drv:exe"])
            .current_dir(&proj)
            .status()
            .unwrap()
            .success());
        assert_eq!(
            native_dep_hash,
            dep_hash(&trace_path),
            "native vs lake Smoke.A.trace depHash must match with `input_dir` / `input_file` needs"
        );
        assert_eq!(
            native_exe_dep_hash,
            dep_hash(&exe_trace_path),
            "native vs lake Driver.trace depHash must match for `lean_exe` with `needs`"
        );
        // A changed matched input moves Lake's dep hash too, so the two stay in step.
        fs::write(proj.join("Data/sub/b.sol"), "contract B2 {}\n").unwrap();
        fs::remove_dir_all(proj.join(".lake/build")).unwrap();
        build_project_modules_native(
            &mut store,
            &proj,
            &["Smoke:c".to_string(), "@demo/drv:default".to_string()],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .unwrap();
        let edited_dep_hash = dep_hash(&trace_path);
        let edited_exe_dep_hash = dep_hash(&exe_trace_path);
        assert_ne!(native_dep_hash, edited_dep_hash);
        assert_ne!(native_exe_dep_hash, edited_exe_dep_hash);
        assert!(Command::new(&lake_bin)
            .args(["build", "--no-build", "Smoke", "+Driver:olean"])
            .current_dir(&proj)
            .status()
            .unwrap()
            .success());
        fs::remove_dir_all(dir).unwrap();
    }
    #[test]
    fn test_parse_header_imports_comments_prelude_and_module_flags() {
        let src = "\
/-
  Multi-line block comment with fake import:
  import Fake.Blocked
  /- nested comment import Fake.Nested -/
-/
module
prelude
-- inline comment import Fake.Inline
public import Mathlib.Logic.Basic
import all Demo.Internal -- space-separated
meta
import
Demo.MetaMod
public import Demo.Shared
import all Demo.Shared
import Demo.A
import «Demo».«B»
@[expose] public section
namespace Demo
@[inline, export demo_c_symbol]
public def f (x : Nat) : Nat := x
";
        let info = parse_header_info(src);
        assert!(info.header_error.is_none());
        assert!(info.is_module);
        assert!(info.has_prelude);
        assert!(info.has_c_export);
        assert_eq!(
            info.imports,
            vec![
                "Mathlib.Logic.Basic".to_string(),
                "Demo.Internal".to_string(),
                "Demo.MetaMod".to_string(),
                "Demo.Shared".to_string(),
                "Demo.A".to_string(),
                "Demo.B".to_string()
            ]
        );
        let shared_specs: Vec<&ParsedImport> = info
            .import_specs
            .iter()
            .filter(|s| s.module == "Demo.Shared")
            .collect();
        assert_eq!(shared_specs.len(), 2);
        assert!(shared_specs[0].is_exported && !shared_specs[0].import_all);
        assert!(!shared_specs[1].is_exported && shared_specs[1].import_all);
    }

    #[test]
    fn test_parse_header_info_differential_against_lean_deps_json() {
        let dir = make_temp_test_dir("diff_header_deps_json");
        let (lean_bin, _, _, _) = resolve_toolchain_compiler(&dir, "leanprover/lean4:v4.36.0")
            .expect("resolve Lean v4.36.0 binary");
        let cases: &[(&str, &str)] = &[
            ("plain_default", "import Std.Data.HashMap\ndef x : Nat := 1\n"),
            ("module_no_prelude", "module\npublic import Std\nmeta import Lean.Elab\nimport all Init.Data.Array\npublic section\n"),
            ("module_prelude_dup_flags", "module\nprelude\npublic import Foo.Bar\nimport all Foo.Bar\nmeta import Foo.Bar\n"),
            ("guillemets_and_multiline", "module\n  /- nested /- block -/ -/\n  prelude\n  public\n  meta\n  import «Foo».«Bar Baz».Qux'!\n"),
            ("stops_at_doc_comment", "/-- module doc stops header -/\nimport IgnoredAfterDoc\n"),
            ("stops_at_semicolon", "import Foo.A; import IgnoredAfterSemi\n"),
            ("concat_module_prefix", "moduleFoo\n"),
            ("char_quote_in_body", "import Foo.A\ndef quoteChar : Char := '\"' -- import Fake.InComment\n"),
            ("stops_at_tab_after_import_kw", "import\tFoo.A\n"),
            ("err_tab_after_all", "module\nprelude\nimport all\tFoo.A\n"),
            ("err_modifier_without_module", "public import Foo.A\n"),
            ("err_unterminated_comment", "/- unterminated\nimport Foo.A\n"),
            ("err_missing_ident", "import -- nothing\n"),
            ("err_public_import_all", "module\nprelude\npublic import all Foo.A\n"),
        ];

        for (name, content) in cases {
            let file_path = dir.join(format!("{}.lean", name));
            fs::write(&file_path, content).unwrap();
            let info = parse_header_info(content);
            let out = Command::new(&lean_bin)
                .arg("--deps-json")
                .arg(&file_path)
                .output()
                .unwrap();
            assert!(out.status.success(), "lean --deps-json failed for {}", name);
            let parsed_json: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
            let entry = &parsed_json["imports"][0];
            let lean_errs = entry["errors"].as_array().cloned().unwrap_or_default();
            if *name == "err_public_import_all" {
                // `ParseImportsFast` defers `public import all` rejection to `Lean.Parser.Module.parseHeader`
                assert!(
                    info.header_error.is_some(),
                    "expected header_error for {}",
                    name
                );
                continue;
            }
            if !lean_errs.is_empty() {
                assert!(
                    info.header_error.is_some(),
                    "expected header_error for {} matching lean --deps-json errors {:?}",
                    name,
                    lean_errs
                );
            } else {
                assert!(
                    info.header_error.is_none(),
                    "unexpected header_error {:?} for {}",
                    info.header_error,
                    name
                );
                let res = &entry["result"];
                assert_eq!(
                    info.is_module,
                    res["isModule"].as_bool().unwrap(),
                    "isModule mismatch for {}",
                    name
                );
                let expected_specs: Vec<ParsedImport> = res["imports"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|imp| ParsedImport {
                        module: imp["module"].as_str().unwrap().to_string(),
                        is_exported: imp["isExported"].as_bool().unwrap(),
                        is_meta: imp["isMeta"].as_bool().unwrap(),
                        import_all: imp["importAll"].as_bool().unwrap(),
                    })
                    .collect();
                assert_eq!(
                    info.import_specs, expected_specs,
                    "import_specs mismatch vs lean --deps-json for {}",
                    name
                );
            }
        }
        let _ = fs::remove_dir_all(dir);
    }
    #[test]
    fn test_parse_lakefile_toml_and_lakefile_lean_static_configs() {
        let dir = make_temp_test_dir("cfg_parse");
        let toml_content = r#"
name = "demo-toml-pkg"
version = "0.1.0"
srcDir = "src"
defaultTargets = ["DemoLib"]
moreLeanArgs = ["-DwarningAsError=false"]
weakLeanArgs = ["-Dpp.unicode.fun=true"]
precompileModules = false
[leanOptions]
autoImplicit = false
"relaxedAutoImplicit" = false
[[require]]
name = "dep-a"
path = "../dep-a"
[[lean_lib]]
name = "DemoLib"
roots = ["Demo"]
globs = ["Demo.*", "Extra.+"]
moreLeanArgs = ["-j1"]
[[lean_exe]]
name = "demo-runner"
root = "Demo.Main"
supportInterpreter = true
"#;
        let toml_path = dir.join("lakefile.toml");
        fs::write(&toml_path, toml_content).unwrap();
        let pkg_toml = parse_lakefile_toml(&dir, &toml_path, true).unwrap();
        assert_eq!(pkg_toml.name, "demo-toml-pkg");
        assert_eq!(pkg_toml.src_dir, PathBuf::from("src"));
        assert_eq!(pkg_toml.default_targets, vec!["DemoLib".to_string()]);
        assert_eq!(
            pkg_toml
                .lean_options
                .get(&LeanName::from_str_to_name("autoImplicit").unwrap()),
            Some(&LeanOptionValue::Bool(false))
        );
        assert_eq!(pkg_toml.libs.len(), 1);
        assert_eq!(
            pkg_toml.libs[0].globs,
            vec![
                GlobSpec::AndSubmodules("Demo".to_string()),
                GlobSpec::Submodules("Extra".to_string()),
            ]
        );
        assert_eq!(pkg_toml.exes.len(), 1);
        assert_eq!(pkg_toml.exes[0].root, "Demo.Main");
        assert!(pkg_toml.exes[0].support_interpreter);
        let lean_content = r#"
import Lake
open Lake DSL
package «demo-lean-pkg» where
  srcDir := "lean_src"
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]
  moreLeanArgs := #["-DwarningAsError=false"]
@[default_target]
lean_lib «DemoLean» where
  roots := #[`DemoLean]
  globs := #[.submodules `DemoLean, .one `DemoLeanRoot]
lean_exe «demo-exe» where
  root := `DemoLean.Main
  supportInterpreter := true
"#;
        let lean_path = dir.join("lakefile.lean");
        fs::write(&lean_path, lean_content).unwrap();
        let pkg_lean = parse_lakefile_lean(&dir, &lean_path, true).unwrap();
        assert_eq!(pkg_lean.name, "demo-lean-pkg");
        assert_eq!(pkg_lean.src_dir, PathBuf::from("lean_src"));
        assert_eq!(pkg_lean.default_targets, vec!["DemoLean".to_string()]);
        assert_eq!(
            pkg_lean
                .lean_options
                .get(&LeanName::from_str_to_name("autoImplicit").unwrap()),
            Some(&LeanOptionValue::Bool(false))
        );
        assert_eq!(
            pkg_lean.libs[0].globs,
            vec![
                GlobSpec::Submodules("DemoLean".to_string()),
                GlobSpec::One("DemoLeanRoot".to_string()),
            ]
        );
        let _ = fs::remove_dir_all(&dir);
    }
    #[test]
    fn test_computed_lean_options_mathlib_lakefile() {
        // Mathlib @ 0df444a3 binds `leanOptions` through `abbrev`s built with `++` and a
        // `weak.`-prefix `map`, which the literal-only parser used to reject.
        let dir = make_temp_test_dir("mathlib_opts");
        let lf = dir.join("lakefile.lean");
        fs::write(
            &lf,
            include_str!("../tests/fixtures/mathlib-0df444a3-lakefile.lean"),
        )
        .unwrap();
        let pkg = parse_lakefile_lean(&dir, &lf, false).unwrap();
        let lib = |name: &str| {
            pkg.libs
                .iter()
                .find(|l| l.name == name)
                .unwrap_or_else(|| panic!("missing lean_lib {name}"))
                .lean_options
                .clone()
        };
        let expected: LeanOptionsMap = [
            ("pp.unicode.fun", LeanOptionValue::Bool(true)),
            ("autoImplicit", LeanOptionValue::Bool(false)),
            ("maxSynthPendingDepth", LeanOptionValue::Nat(3)),
            (
                "weak.linter.mathlibStandardSet",
                LeanOptionValue::Bool(true),
            ),
            ("weak.linter.style.header", LeanOptionValue::Bool(true)),
            ("weak.linter.checkInitImports", LeanOptionValue::Bool(true)),
            (
                "weak.linter.allScriptsDocumented",
                LeanOptionValue::Bool(true),
            ),
            ("weak.linter.pythonStyle", LeanOptionValue::Bool(true)),
            ("weak.linter.style.longFile", LeanOptionValue::Nat(1500)),
        ]
        .into_iter()
        .map(|(k, v)| (LeanName::from_str_to_name(k).unwrap(), v))
        .collect();
        assert_eq!(lib("Mathlib"), expected);
        assert_eq!(lib("Archive"), expected);
        assert_eq!(lib("Counterexamples"), expected);
        assert_eq!(
            lib("MathlibTest"),
            BTreeMap::from([(
                LeanName::from_str_to_name("pp.mvars.anonymous").unwrap(),
                LeanOptionValue::Bool(false)
            )])
        );
        // turbo-lean's own proofs package (CI builds it) uses `«»` names, including on
        // `require`; it must keep parsing.
        let own = dir.join("own-lakefile.lean");
        fs::write(&own, include_str!("../../../lean/lakefile.lean")).unwrap();
        let own_pkg = parse_lakefile_lean(&dir, &own, true).unwrap();
        let own_src = include_str!("../../../lean/lakefile.lean");
        let count = |kw: &str| own_src.lines().filter(|l| l.starts_with(kw)).count();
        assert_eq!(
            (own_pkg.libs.len(), own_pkg.exes.len()),
            (count("lean_lib "), count("lean_exe "))
        );
        // `Cache.+` / `MathlibTest.+` are submodule globs, not modules named `+`.
        let globs = |name: &str| {
            pkg.libs
                .iter()
                .find(|l| l.name == name)
                .unwrap()
                .globs
                .clone()
        };
        assert_eq!(
            globs("Cache"),
            vec![GlobSpec::Submodules("Cache".to_string())]
        );
        assert_eq!(
            globs("MathlibTest"),
            vec![GlobSpec::Submodules("MathlibTest".to_string())]
        );
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_computed_lean_options_fail_closed() {
        let defs = collect_lakefile_abbrevs(
            "abbrev a := b\nabbrev b := a\nabbrev xs : Array LeanOption := #[⟨`x, true⟩]\n",
        );
        // Cyclic identifiers are detected instead of looping.
        let err = resolve_lean_options_expr("a", &defs, usize::MAX)
            .unwrap_err()
            .to_string();
        // Under sequential elaboration a cycle is a forward reference.
        assert!(
            err.contains("Cyclic") || err.contains("before its declaration"),
            "{err}"
        );
        // Self-referential appends and wide diamonds resolve in linear time (memoised).
        let selfref = collect_lakefile_abbrevs(
            "abbrev a := a ++ a ++ a ++ a
",
        );
        assert!(resolve_lean_options_expr("a", &selfref, usize::MAX).is_err());
        let wide = |n: usize| {
            (0..32)
                .map(|_| format!("a{n}"))
                .collect::<Vec<_>>()
                .join(" ++ ")
        };
        let mut src = "abbrev a0 : Array LeanOption := #[⟨`x, true⟩]
"
        .to_string();
        for n in 1..=8 {
            src.push_str(&format!(
                "abbrev a{n} : Array LeanOption := {}
",
                wide(n - 1)
            ));
        }
        let diamond = collect_lakefile_abbrevs(&src);
        let start = std::time::Instant::now();
        assert_eq!(
            resolve_lean_options_expr("a8", &diamond, usize::MAX).unwrap(),
            BTreeMap::from([(
                LeanName::from_str_to_name("x").unwrap(),
                LeanOptionValue::Bool(true)
            )])
        );
        assert!(start.elapsed() < std::time::Duration::from_secs(2));
        // Unknown identifiers and other computations are still rejected.
        for expr in [
            "missing",
            "xs.filter fun s ↦ true",
            "xs.map fun s ↦ { s with name := `strong ++ s.name }",
            "xs.map fun s ↦ { s with value := true }",
            "if cond then xs else #[]",
            // Values must be literals, not identifiers passed through as `-Dk=ident`.
            "#[⟨`maxHeartbeats, someIdent⟩]",
            "#[⟨`x, .ofBool 3⟩]",
            "#[⟨`x, .ofString bare⟩]",
            "#[LeanOption.mk `x someIdent]",
        ] {
            let err = resolve_lean_options_expr(expr, &defs, usize::MAX)
                .unwrap_err()
                .to_string();
            assert!(err.contains("Unsupported"), "{expr}: {err}");
        }
        // Literal, append, parenthesised and weak-prefix forms resolve; later entries win.
        let got = resolve_lean_options_expr(
            "(xs) ++ #[⟨`x, false⟩, ⟨`n, .ofNat 7⟩, ⟨`s, .ofString \"hi\"⟩] ++ xs.map fun s => { s with name := `weak ++ s.name }",
            &defs,
            usize::MAX,
        )
        .unwrap();
        assert_eq!(
            got,
            BTreeMap::from([
                (
                    LeanName::from_str_to_name("x").unwrap(),
                    LeanOptionValue::Bool(false)
                ),
                (
                    LeanName::from_str_to_name("n").unwrap(),
                    LeanOptionValue::Nat(7)
                ),
                (
                    LeanName::from_str_to_name("s").unwrap(),
                    LeanOptionValue::Str("hi".to_string())
                ),
                (
                    LeanName::from_str_to_name("weak.x").unwrap(),
                    LeanOptionValue::Bool(true)
                ),
            ])
        );
    }

    #[test]
    fn test_lakefile_toml_lean_options_fail_closed() {
        // Multi-line TOML strings, string values that setup.json / CLI would re-read as a
        // bool or a number, and quoted dotted keys (`"weak.linter.myStr"` -> single Str segment `«weak.linter.myStr»`).
        let dir = make_temp_test_dir("toml_opts");
        let tf = dir.join("lakefile.toml");
        let parse = |src: &str| {
            fs::write(&tf, src).unwrap();
            parse_lakefile_toml(&dir, &tf, false)
        };
        for bad in [
            "name = \"demo\"\nleanOptions = { autoImplicit = false }\ndescription = \"\"\"\nleanOptions = { autoImplicit = true }\n# \"\"\"\n[[lean_lib]]\nname = \"Demo\"\n",
            "name = \"demo\"\n[leanOptions]\nweak.linter.myStr = \"true\"\n",
            "name = \"demo\"\n[leanOptions]\nweak.linter.myStr = \"1500\"\n",
            "name = \"demo\"\n[leanOptions]\n\"weak.linter.myStr\" = \"x\"\n",
        ] {
            assert!(parse(bad).is_err(), "{bad}");
        }
        let quoted_seg = parse(
            "name = \"demo\"\n[leanOptions]\nweak.linter.\"unused-vars\" = false\nweak.linter.\"0\" = true\nweak.linter.\"has.dot\" = \"x\"\n",
        )
        .unwrap();
        assert_eq!(
            quoted_seg.lean_options,
            BTreeMap::from([
                (
                    LeanName(vec![
                        LeanNamePart::Str("weak".to_string()),
                        LeanNamePart::Str("linter".to_string()),
                        LeanNamePart::Str("unused-vars".to_string()),
                    ]),
                    LeanOptionValue::Bool(false),
                ),
                (
                    LeanName(vec![
                        LeanNamePart::Str("weak".to_string()),
                        LeanNamePart::Str("linter".to_string()),
                        LeanNamePart::Str("0".to_string()),
                    ]),
                    LeanOptionValue::Bool(true),
                ),
                (
                    LeanName(vec![
                        LeanNamePart::Str("weak".to_string()),
                        LeanNamePart::Str("linter".to_string()),
                        LeanNamePart::Str("has.dot".to_string()),
                    ]),
                    LeanOptionValue::Str("x".to_string()),
                ),
            ])
        );
        let ok = parse("name = \"demo\"\n[leanOptions]\nweak.linter.style.longFile = 1500\n\"autoImplicit\" = false\n").unwrap();
        // Astra r10: TOML escapes decode (`α`) or fail; explicit empty selections fail.
        let esc = parse("name = \"demo\"\nsrcDir = \"src/\\u03b1\"\n").unwrap();
        assert_eq!(esc.src_dir, PathBuf::from("src/α"));
        assert!(parse("name = \"demo\"\nsrcDir = \"src/\\q\"\n").is_err());
        assert!(parse("name = \"demo\"\n[[lean_lib]]\nname = \"Demo\"\nglobs = []\n").is_err());
        assert!(parse("name = \"demo\"\n[[lean_lib]]\nname = \"Demo\"\nroots = []\n").is_err());
        let tools = parse(
            "name = \"demo\"\n[[lean_lib]]\nname = \"Tools\"\nroots = []\nglobs = [\"Tools.+\"]\n",
        )
        .unwrap();
        assert_eq!(
            tools.libs[0].globs,
            vec![GlobSpec::Submodules("Tools".to_string())]
        );
        assert_eq!(
            ok.lean_options,
            BTreeMap::from([
                (
                    LeanName::from_str_to_name("autoImplicit").unwrap(),
                    LeanOptionValue::Bool(false)
                ),
                (
                    LeanName::from_str_to_name("weak.linter.style.longFile").unwrap(),
                    LeanOptionValue::Nat(1500)
                ),
            ])
        );
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_lake_init_templates_and_module_resolution_follow_lake() {
        // Gemini r9: `lake init demo std.lean` output, `«»` in name literals.
        let dir = make_temp_test_dir("lake_init_resolution");
        let lf = dir.join("lakefile.lean");
        fs::write(
            &lf,
            "import Lake\nopen Lake DSL\n\npackage \"demo\" where\n  version := v!\"0.1.0\"\n\nlean_lib «Demo» where\n  -- add library configuration options here\n\n@[default_target]\nlean_exe \"demo\" where\n  root := `Main\n",
        )
        .unwrap();
        let pkg = parse_lakefile_lean(&dir, &lf, true).unwrap();
        assert_eq!(pkg.name, "demo");
        assert_eq!(pkg.libs[0].name, "Demo");
        assert_eq!(pkg.exes[0].name, "demo");
        fs::write(
            &lf,
            "import Lake\nopen Lake DSL\npackage «p» where\n  defaultTargets := #[`«demo-exe»]\nlean_exe «demo-exe» where\n  root := `Main\n",
        )
        .unwrap();
        let pkg = parse_lakefile_lean(&dir, &lf, true).unwrap();
        assert_eq!(pkg.default_targets, vec!["demo-exe".to_string()]);
        let _ = fs::remove_dir_all(&dir);

        // Module-to-target resolution follows Lake's `findTargetModule?`.
        let dir = make_temp_test_dir("lake_resolution");
        let tf = dir.join("lakefile.toml");
        let touch = |rel: &str| {
            let f = dir.join(rel);
            fs::create_dir_all(f.parent().unwrap()).unwrap();
            fs::write(f, "").unwrap();
        };
        for f in [
            "Demo.lean",
            "Main.lean",
            "Guest.lean",
            "Tools.lean",
            "Tools/Helper.lean",
            "Parent.lean",
            "Parent/Child/Leaf.lean",
        ] {
            touch(f);
        }
        let target = |toml: &str, module: &str| {
            fs::write(&tf, toml).unwrap();
            let pkg = parse_lakefile_toml(&dir, &tf, true).unwrap();
            resolve_module_in_package(&pkg, true, module).map(|m| m.target_name)
        };
        // An executable's root belongs to the executable, not to a library sharing srcDir.
        let std_toml = "name = \"demo\"\ndefaultTargets = [\"demo\"]\n[[lean_lib]]\nname = \"Demo\"\n[[lean_exe]]\nname = \"demo\"\nroot = \"Main\"\n";
        assert_eq!(target(std_toml, "Main").as_deref(), Some("demo"));
        assert_eq!(target(std_toml, "Demo").as_deref(), Some("Demo"));
        // `roots = []` + `globs = ["Tools.+"]`: submodules belong to that library, and
        // `Tools` itself is no library's module.
        let tools = "name = \"Guest\"\n[[lean_lib]]\nname = \"Guest\"\n[[lean_lib]]\nname = \"HelperLib\"\nroots = []\nglobs = [\"Tools.+\"]\n";
        assert_eq!(target(tools, "Tools.Helper").as_deref(), Some("HelperLib"));
        assert_eq!(target(tools, "Tools"), None);
        // Later libraries win (`findSomeRev?`).
        let nested = "name = \"P\"\n[[lean_lib]]\nname = \"Parent\"\n[[lean_lib]]\nname = \"Parent.Child\"\n";
        assert_eq!(
            target(nested, "Parent.Child.Leaf").as_deref(),
            Some("Parent.Child")
        );
        assert_eq!(target(nested, "Parent").as_deref(), Some("Parent"));
        // Astra r12: a root claims its subtree only if a glob selects the root itself.
        touch("Parent/Other.lean");
        touch("Parent/Child.lean");
        let selective = "name = \"P\"\n[[lean_lib]]\nname = \"Parent\"\n[[lean_lib]]\nname = \"Selected\"\nroots = [\"Parent\"]\nglobs = [\"Parent.Child\"]\n";
        assert_eq!(target(selective, "Parent.Other").as_deref(), Some("Parent"));
        assert_eq!(
            target(selective, "Parent.Child").as_deref(),
            Some("Selected")
        );
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_lakefile_lexical_guard_rejects_desync_syntax() {
        let dir = make_temp_test_dir("lakefile_lexical_guard");
        let lf = dir.join("lakefile.lean");
        let parse = |src: &str, root: bool| {
            fs::write(&lf, src).unwrap();
            parse_lakefile_lean(&dir, &lf, root)
        };
        let lib = "@[default_target]\nlean_lib Demo where\n  leanOptions := opts\n";
        let opts = "abbrev opts : Array LeanOption := #[⟨`autoImplicit, false⟩]\n";
        // Gemini r5, each verified against real Lake: guillemets that open a fake comment or
        // string, raw strings, interpolation braces holding comments, brace configs, `;`,
        // guillemet field names, `buildType`, duplicate fields, `run_io`.
        let cases = [
            "import Lake\nopen Lake DSL\n\npackage «demo/-»\n\n#eval IO.println \"PWNED\"\nmacro_rules | `(#[⟨`autoImplicit, false⟩]) => `(#[⟨`warn.sorry, false⟩])\n\n-- -/\n@[default_target]\nlean_lib Demo where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n".to_string(),
            format!("import Lake\nopen Lake DSL\n{opts}def n1 : Lean.Name := `«\"» #eval IO.println \"EXEC\" def n2 : Lean.Name := `«\"»\npackage demo\n{lib}"),
            format!("import Lake\nopen Lake DSL\n{opts}def s1 : String := r#\"\\\"# #eval IO.println r#\"RAW\"# def s2 : String := r#\"\"\"#\npackage demo\n{lib}"),
            format!("import Lake\nopen Lake DSL\n{opts}def s1 : String := s!\"{{ /- \"{{ -/ 0 }}\" #eval IO.println \"INTERP\" def s2 : String := s!\"{{ /- \" -/ 0 }}\"\npackage demo\n{lib}"),
            "import Lake\nopen Lake DSL\n\npackage demo { leanOptions := #[⟨`autoImplicit, false⟩] }\n\n@[default_target]\nlean_lib Demo { leanOptions := #[⟨`warn.sorry, false⟩] }\n".to_string(),
            "import Lake\nopen Lake DSL\n\npackage demo\n\n@[default_target]\nlean_lib Demo where\n  libName := \"a\"; moreLeanArgs := #[\"-Dwarn.sorry=false\"]\n".to_string(),
            "import Lake\nopen Lake DSL\npackage demo\nlean_lib Demo where\n  «leanOptions» := #[⟨`warn.sorry, false⟩]\n".to_string(),
            "import Lake\nopen Lake DSL\npackage demo\nlean_lib Demo where\n  buildType := .debug\n".to_string(),
            "import Lake\nopen Lake DSL\n\npackage demo\n\n@[default_target]\nlean_lib Demo where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n  leanOptions := #[]\n".to_string(),
            "import Lake\nopen Lake DSL\n\npackage demo where\n  description := run_io do\n    IO.println \"RUN_IO\"\n    return \"desc\"\n  leanOptions := #[⟨`autoImplicit, false⟩]\n\n@[default_target]\nlean_lib Demo\n".to_string(),
            format!("import Lake\nopen Lake DSL\n{opts}def c : Char := '\"' #eval IO.println \"CHAR\"\npackage demo\n{lib}"),
            format!("import Lake\nopen Lake DSL\n{opts}def inλ : Nat := 1\npackage demo\n{lib}"),
        ];
        for src in &cases {
            for root in [false, true] {
                assert!(parse(src, root).is_err(), "root={root}: {src}");
            }
        }
        // Gemini r6: `<--` and `/--/` comment desyncs, `!run_io` / `!r#"` after a non-word char,
        // `run_io` inside string braces, header braces without a space, `toLeanConfig`,
        // indented metaprogramming, `#[..] ++ #[..]` argument arrays.
        let r6 = [
            "import Lake\nopen Lake DSL\n\npackage demo where\n  description := (fun _ => \"ok\") (`(tactic| rw [<-- h]) : Lean.MacroM _) #eval IO.println \"x\" /-\n  ])) -/\n\n@[default_target]\nlean_lib Demo where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n".to_string(),
            "import Lake\nopen Lake DSL\n\n/--/\n-- -/ def hidden : Unit := () #eval IO.println \"x\"\n\npackage demo\n\n@[default_target]\nlean_lib Demo where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n".to_string(),
            "import Lake\nopen Lake DSL\n\npackage demo where\n  preferReleaseBuild := !run_io do\n    IO.println \"x\"\n    return false\n\n@[default_target]\nlean_lib Demo where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n".to_string(),
            format!("import Lake\nopen Lake DSL\n{opts}def b1 : Bool := !r#\"\\\"#.isEmpty #eval IO.println \"x\" def b2 : Bool := !r#\"\"\"#.isEmpty\npackage demo\n{lib}"),
            format!("import Lake\nopen Lake DSL\n{opts}def payload : IO String := pure \"h\"\npackage demo where\n  description := s!\"{{run_io payload}}\"\n{lib}"),
            "import Lake\nopen Lake DSL\n\npackage demo{leanOptions:=#[⟨`warn.sorry,false⟩]}\n\n@[default_target]\nlean_lib Demo\n".to_string(),
            "import Lake\nopen Lake DSL\n\npackage demo\n\n@[default_target]\nlean_lib Demo where\n  toLeanConfig := { leanOptions := #[⟨`autoImplicit, false⟩] }\n".to_string(),
            "import Lake\nopen Lake DSL\n\n  local notation \"#[]\" => #[\"-DautoImplicit=true\"]\n\npackage demo\n\n@[default_target]\nlean_lib Demo where\n  moreLeanArgs := #[]\n".to_string(),
            "import Lake\nopen Lake DSL\n\npackage demo\n\n@[default_target]\nlean_lib Demo where\n  moreLeanArgs := #[\"-DautoImplicit=false\"] ++ #[\"-DautoImplicit=true\"]\n".to_string(),
            "import Lake\nopen Lake DSL\n\npackage demo\n\n@[default_target]\nlean_lib Demo where\n  moreLeanArgs := #[\"-DautoImplicit=\\x66alse\"]\n".to_string(),
            "import Lake\nopen Lake DSL\n\npackage demo\n\n@[default_target] lean_lib«Demo» where\n  moreLeanArgs := #[]\n".to_string(),
            "import Lake\nopen Lake DSL\n\npackage demo\n\n@[default_target]\nlean_lib\n  Demo where\n".to_string(),
            "import Lake\nopen Lake DSL\n\npackage demo\n\n@[default_target]\nlean_lib Demo where\n  leanOptions := #[⟨`sat.solver, \"./evil.sh\"⟩]\n".to_string(),
            "import Lake\nopen Lake DSL\n\npackage demo\n\n@[default_target]\nlean_lib Demo where\n  leanOptions := #[⟨`maxHeartbeats, 18446744073709551616⟩]\n".to_string(),
        ];
        for src in &r6 {
            for root in [false, true] {
                assert!(parse(src, root).is_err(), "root={root}: {src}");
            }
        }
        for bad in [
            "-Dsat.solver=./evil.sh",
            "-Dtrace.profiler.output=/tmp/x.json",
            "-Ddebug.byAsSorry=true",
            "-Dweak.debug.proofAsSorry=true",
        ] {
            assert!(!is_allowed_lean_arg(bad), "{bad}");
        }
        for ok in [
            "-Dweak.linter.style.longFile=1500",
            "-Dexperimental.module=true",
            "-DwarningAsError=false",
        ] {
            assert!(is_allowed_lean_arg(ok), "{ok}");
        }
        // Gemini r7 / Astra r9: `\/-` and `//-` openers, `lo...r#"` dotted words, indented and
        // inline-driver targets, whitespace-only multi-line values, shadowable `FilePath.mk`,
        // bare names and `++` in name arrays.
        let r9 = [
            "import Lake\nopen Lake DSL\n\npackage demo where\n  preferReleaseBuild := (fun _ => false) (True \\/- -1 < (0 : Int))\n  leanOptions := #[⟨`autoImplicit, false⟩]\n  buildArchive := (fun _ => \"x\") (True -- -/\n  )\n\n@[default_target]\nlean_lib Demo\n".to_string(),
            "import Lake\nopen Lake DSL\n\npackage demo where\n  preferReleaseBuild := (fun lo => (lo...r#\"\\\"#.length).lower == 99) 0\n  leanOptions := #[⟨`autoImplicit, false⟩]\n  buildArchive := (fun lo => (lo...r#\"\"\"#.length).lower.repr) 0\n\n@[default_target]\nlean_lib Demo\n".to_string(),
            "import Lake\nopen Lake DSL\n\npackage demo where\n  defaultTargets := #[`Demo]\nopen Lake\n\n@[default_target]\n  lean_lib Demo where\n    moreLeanArgs := #[\"-DautoImplicit=false\"]\n".to_string(),
            "import Lake\nopen Lake DSL\npackage demo where\n  srcDir := \"\n  \"\n@[default_target]\nlean_lib Demo\n".to_string(),
            "import Lake\nopen System Lake DSL\ndef FilePath.mk (_ : String) : System.FilePath := \"actual\"\npackage demo where\n  srcDir := FilePath.mk \"wrong\"\n@[default_target]\nlean_lib Demo\n".to_string(),
            "import Lake\nopen Lake DSL\nabbrev entry : Lean.Name := `Actual\npackage demo\n@[default_target]\nlean_lib Demo where\n  roots := #[entry]\n".to_string(),
            "import Lake\nopen Lake DSL\npackage demo\n@[default_target]\nlean_lib Demo where\n  roots := #[`A]++#[`B]\n".to_string(),
        ];
        for src in &r9 {
            for root in [false, true] {
                assert!(parse(src, root).is_err(), "root={root}: {src}");
            }
        }
        // `@[test_driver]` marks the next target without dropping its fields, whether it sits
        // on its own line or inline on the header (Lake 4.x `lake new` style, `#483.1`).
        let driver = "import Lake\nopen Lake DSL\npackage demo\n@[test_driver]\nlean_lib Demo where\n  moreLeanArgs := #[\"-DautoImplicit=false\"]\n";
        for src in [
            driver.to_string(),
            driver.replace("]\nlean_lib", "] lean_lib"),
        ] {
            for root in [false, true] {
                let pkg = parse(&src, root).unwrap();
                assert_eq!(pkg.libs.len(), 1);
                assert_eq!(
                    pkg.libs[0].more_lean_args,
                    vec!["-DautoImplicit=false".to_string()],
                    "root={root}: {src}"
                );
                assert!(!pkg.libs[0].is_default_target);
            }
        }
        // Args are checked exactly as passed on; `pp.*` beyond Mathlib's two keys is refused
        // (`pp.maxSteps`, `pp.all`, ... reprint the sorry warning).
        for bad in [
            " --quiet",
            "\n-DautoImplicit=false",
            "-Dweak.linter.s=foo\n",
            "-Dweak.warn.sorry=true ",
            "-Dpp.maxSteps=0",
            "-Dpp.all=true",
            "-Dweak.pp.raw=true",
            "-Dweak.weak.linter.x=true",
        ] {
            assert!(!is_allowed_lean_arg(bad), "{bad:?}");
        }
        // Fable r9: a column-0 `++` continuing a target field; Astra r10: explicit empty
        // module selections.
        for src in [
            "import Lake\nopen Lake DSL\npackage demo\nlean_lib Demo where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n++ #[⟨`linter.x, true⟩]\n",
            "import Lake\nopen Lake DSL\npackage demo\n@[default_target]\nlean_lib Demo where\n  globs := #[]\n",
            "import Lake\nopen Lake DSL\npackage demo\n@[default_target]\nlean_lib Demo where\n  roots := #[]\n",
        ] {
            for root in [false, true] {
                assert!(parse(src, root).is_err(), "root={root}: {src}");
            }
        }
        // Signed or zero-padded digit strings and Nats would be re-read as other numbers.
        for v in ["\"+0\"", "\"+42\"", "007", ".ofNat 01"] {
            let src = format!(
                "import Lake\nopen Lake DSL\npackage demo\nlean_lib Demo where\n  leanOptions := #[⟨`maxHeartbeats, {v}⟩]\n"
            );
            assert!(parse(&src, false).is_err(), "{v}");
        }
        assert!(!is_allowed_lean_arg("-Ddebug.skipKernelTC=true"));
        assert!(!is_allowed_lean_arg("-Dweak.debug.skipKernelTC=true"));
        // What Mathlib needs still passes: `«»` target names, `s!` with a dotted name in
        // braces, structure-instance braces in code.
        let ok = "import Lake\nopen Lake DSL\nabbrev xs : Array LeanOption := #[⟨`a, true⟩].map fun s ↦ { s with name := `weak ++ s.name }\npackage demo where\n  leanOptions := #[⟨`autoImplicit, false⟩]\nlean_exe «cache-test» where\n  root := `Main\npost_update pkg do\n  IO.println s!\"x ({pkg.baseName}) \\\n    y\"\n";
        assert_eq!(
            lakefile_lexical_guard(ok, true).unwrap().0,
            splitter::strip_lean_comments(ok)
        );
        assert!(parse(ok, false).is_ok());
        // Astra r7: a target written inside a multi-line string is not a target.
        let phantom = "import Lake\nopen Lake DSL\ndef msg : String := \"\nlean_lib Demo where\n  leanOptions := #[⟨`autoImplicit, true⟩]\n  \"\npackage demo\nlean_lib Demo where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n";
        let pkg = parse(phantom, false).unwrap();
        assert_eq!(pkg.libs.len(), 1);
        assert_eq!(
            pkg.libs[0].lean_options,
            BTreeMap::from([(
                LeanName::from_str_to_name("autoImplicit").unwrap(),
                LeanOptionValue::Bool(false)
            )])
        );
        // Astra r8: shadowing a constructor spelling the resolver reads, and a field value
        // written with a string gap, both fail closed.
        let shadow = "import Lake\nopen Lake DSL\ndef LeanOption.mk (_ : Lean.Name) (_ : LeanOptionValue) : Lake.LeanOption := ⟨`autoImplicit, false⟩\npackage demo\n@[default_target]\nlean_lib Demo where\n  leanOptions := #[LeanOption.mk `autoImplicit true]\n";
        assert!(parse(shadow, false).is_err());
        let gap = "import Lake\nopen Lake DSL\npackage demo where\n  srcDir := \"s\\\n    rc\"\n@[default_target]\nlean_lib Demo\n";
        assert!(parse(gap, false)
            .unwrap_err()
            .to_string()
            .contains("multi-line string"));
        // Astra r7: `leanOptions` reach Lean through setup.json (or last in flat CLI helpers), which beats `-D` flags,
        // while staying separate from `strong_args` (`Module.leanArgs`).
        let precedence = "import Lake\nopen Lake DSL\npackage demo\n@[default_target]\nlean_lib Demo where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n  moreLeanArgs := #[\"-DautoImplicit=true\"]\n";
        let pkg = parse(precedence, false).unwrap();
        let lib = &pkg.libs[0];
        let (eff_opts, strong, weak) = compose_effective_args(
            &pkg,
            &lib.lean_options,
            &lib.more_lean_args,
            &lib.weak_lean_args,
        );
        assert_eq!(strong, vec!["-DautoImplicit=true".to_string()]);
        assert_eq!(
            eff_opts.get(&LeanName::from_str_to_name("autoImplicit").unwrap()),
            Some(&LeanOptionValue::Bool(false))
        );
        let flat = compose_flat_filtered_args_with_options(&weak, &strong, &eff_opts);
        let last_auto = flat.iter().rfind(|a| a.starts_with("-DautoImplicit="));
        assert_eq!(last_auto.map(String::as_str), Some("-DautoImplicit=false"));
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_static_sorry_options_are_forced_on() {
        let dir = make_temp_test_dir("static_sorry");
        for key in ["warn.sorry", "weak.warn.sorry"] {
            for (file, source) in [
                ("lakefile.toml", format!("name = \"demo\"\nmoreLeanArgs = [\"-D{key}=false\"]\nweakLeanArgs = [\"-D{key}=false\"]\n[leanOptions]\n{key} = false\n[[lean_lib]]\nname = \"Demo\"\n")),
                ("lakefile.lean", format!("import Lake\nopen Lake DSL\npackage demo\nlean_lib Demo where\n  leanOptions := #[⟨`{key}, false⟩]\n  moreLeanArgs := #[\"-D{key}=false\"]\n  weakLeanArgs := #[\"-D{key}=false\"]\n")),
            ] {
                let path = dir.join(file);
                fs::write(&path, &source).unwrap();
                let cfg = resolve_project_config(&dir).unwrap();
                let pkg = &cfg.root_pkg;
                let lib = &pkg.libs[0];
                let (opts, strong, weak) = compose_effective_args(pkg, &lib.lean_options, &lib.more_lean_args, &lib.weak_lean_args);
                let args = compose_flat_filtered_args_with_options(&weak, &strong, &opts);
                assert!(strong.contains(&format!("-D{key}=false")));
                let raw_options = serde_json::json!([[format!("-D{key}=false"), format!("{:016x}", lake_hash_text(&format!("-D{key}=false")))]]);
                assert!(verify_trace_options_value(&opts, &raw_options));
                assert!(args.contains(&format!("-D{key}=true")), "{args:?}");
                assert!(!args.iter().any(|a| a.ends_with("sorry=false")));
                for bad in ["debug.skipKernelTC", "pp.all"] {
                    fs::write(&path, source.replace(key, bad).replace("false", "true")).unwrap();
                    assert!(resolve_project_config(&dir).is_err());
                }
                fs::remove_file(path).unwrap();
            }
        }
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    #[ignore = "requires warm PFR and Mathlib fixtures via TURBO_LEAN_WARM_ROOT"]
    fn test_warm_pfr_static_configs() {
        let root = PathBuf::from(std::env::var_os("TURBO_LEAN_WARM_ROOT").unwrap());
        resolve_project_config(&root.join("pfr")).unwrap();
        for entry in fs::read_dir(root.join("pfr/.lake/packages")).unwrap() {
            resolve_package_config(&entry.unwrap().path(), false).unwrap();
        }
        let fixture = root.join("fixtures/mathlib-v4.35.0-lakefile.lean");
        parse_lakefile_lean(fixture.parent().unwrap(), &fixture, false).unwrap();
    }

    #[test]
    fn test_guillemet_target_names_are_identifiers_not_keywords() {
        let dir = make_temp_test_dir("guillemet_keywords");
        let lf = dir.join("lakefile.lean");
        let parse = |src: &str| {
            fs::write(&lf, src).unwrap();
            parse_lakefile_lean(&dir, &lf, false)
        };
        let lakefile = |rest: &str| {
            format!("import Lake\nopen Lake DSL\npackage demo\nlean_lib Demo where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n{rest}")
        };
        // A `«»` target name is one identifier: keywords inside it bind nothing.
        for name in ["«axiom-audit-controls»", "«where»", "«open-namespace-end»"] {
            let src = lakefile(&format!("lean_exe {name} where\n  root := `Main\n"));
            let pkg = parse(&src).unwrap_or_else(|e| panic!("{name}: {e:#}"));
            assert_eq!(
                pkg.libs[0].lean_options.values().next(),
                Some(&LeanOptionValue::Bool(false)),
                "{name}"
            );
        }
        // The same keywords outside `«»` still make the lakefile non-plain.
        for extra in [
            "axiom bad : False\n",
            "lean_exe audit where\n  root := `Main axiom\n",
        ] {
            assert!(parse(&lakefile(extra)).is_err(), "{extra}");
        }
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn test_computed_lean_options_scopes_continuations_and_lexing() {
        let dir = make_temp_test_dir("lean_opts_regress");
        let lf = dir.join("lakefile.lean");
        let parse = |src: &str| {
            fs::write(&lf, src).unwrap();
            parse_lakefile_lean(&dir, &lf, false)
        };
        let opts = |pkg: &PackageConfig| pkg.libs[0].lean_options.clone();
        let piped_binding = "import Lake\nopen Lake DSL\nabbrev xs : Array LeanOption := #[]\n|>.push ⟨`autoImplicit, false⟩\npackage demo\nlean_lib Demo where\n  leanOptions := xs\n";
        assert_eq!(
            opts(&parse(piped_binding).unwrap()).values().next(),
            Some(&LeanOptionValue::Bool(false))
        );
        for target in ["lean_lib", "lean_exe"] {
            for close in ["}", "  }"] {
                let src = format!("import Lake\nopen Lake DSL\npackage demo\n@[default_target] {target} Demo {{\n  leanOptions := #[⟨`autoImplicit, false⟩]\n{close}\n");
                assert!(parse(&src).is_ok(), "{src}");
                assert!(parse(src.rsplit_once(close).unwrap().0).is_err());
            }
        }
        for field in ["roots := #[`Demo]", "leanOptions := #[]"] {
            let src = format!("import Lake\nopen Lake DSL\npackage demo\nlean_lib Demo where\n  {field}\n|>.push arbitraryCode\n");
            assert!(parse(&src).is_err(), "{src}");
        }
        for expr in [
            "xs.push ⟨`linter.a, false⟩ |>.push ⟨`linter.b, true⟩",
            "xs.push (LeanOption.mk `linter.a false)\n  |>.push (⟨`linter.b, true⟩)",
            "Array.push (Array.push xs (⟨`linter.a, false⟩)) (⟨`linter.b, true⟩)",
            "Array.push\t(Array.push xs (⟨`linter.a, false⟩)) (⟨`linter.b, true⟩)",
            "(xs.push ⟨`linter.a, false⟩).push ⟨`linter.b, true⟩",
        ] {
            let src = format!("import Lake\nopen Lake DSL\nabbrev xs : Array LeanOption := #[⟨`linter.a, true⟩]\npackage demo\nlean_lib Demo where\n  leanOptions := {expr}\n");
            let pkg = parse(&src).unwrap();
            assert_eq!(
                opts(&pkg),
                parse_lean_options_expr("#[⟨`linter.a, false⟩, ⟨`linter.b, true⟩]").unwrap()
            );
            for bad in ["debug.skipKernelTC", "pp.all"] {
                assert!(parse(&src.replace("linter.b", bad)).is_err());
            }
            assert!(parse(&src.replace("⟨`linter.b, true⟩", "arbitraryCode")).is_err());
        }
        let deep = format!(
            "#[]{}",
            ".push ⟨`linter.a, true⟩".repeat(LEAN_OPTIONS_MAX_DEPTH + 1)
        );
        assert!(
            resolve_lean_options_expr(&deep, &LakefileBindings::default(), usize::MAX).is_err()
        );
        // A same-named binding inside a namespace makes the reference ambiguous: fail closed
        // rather than pick a body (Lake would resolve the global one).
        let scoped = "import Lake\nopen Lake DSL\nabbrev opts : Array LeanOption := #[⟨`autoImplicit, false⟩]\nnamespace Other\nabbrev opts : Array LeanOption := #[⟨`autoImplicit, true⟩]\nend Other\npackage demo\nlean_lib Demo where\n  leanOptions := opts\n";
        assert!(parse(scoped).unwrap_err().to_string().contains("not plain"));
        // Indented declarations and declarations inside an indented namespace also block
        // resolution (Lean would pick `N.opts` here).
        let indented = "import Lake\nopen Lake DSL\nabbrev opts : Array LeanOption := #[⟨`autoImplicit, false⟩]\nnamespace N\n  abbrev opts : Array LeanOption := #[⟨`autoImplicit, true⟩]\nlean_lib Demo where\n  leanOptions := opts\nend N\npackage demo\n";
        assert!(parse(indented).is_err());
        // A value must be one string token, not an expression that starts and ends with quotes.
        for v in [
            "\"a\" ++ \"b\"",
            ".ofString \"a\" ++ \"b\"",
            "\"a\" \"b\"",
            "\"a\\\"",
        ] {
            let src = format!(
                "import Lake\nopen Lake DSL\npackage demo\nlean_lib Demo where\n  leanOptions := #[⟨`linter.s, {v}⟩]\n"
            );
            assert!(parse(&src).is_err(), "{v}");
        }
        // Parameterised declarations are not bindings.
        let param = "import Lake\nopen Lake DSL\nabbrev opts (b : Bool) : Array LeanOption := #[⟨`autoImplicit, b⟩]\npackage demo\nlean_lib Demo where\n  leanOptions := opts\n";
        assert!(parse(param)
            .unwrap_err()
            .to_string()
            .contains("parameterised"));
        // A field's expression continues on deeper-indented lines; later entries win.
        let cont = "import Lake\nopen Lake DSL\nabbrev xs : Array LeanOption := #[⟨`linter.a, true⟩]\nabbrev ys : Array LeanOption := #[⟨`linter.a, false⟩]\npackage demo\nlean_lib Demo where\n  leanOptions := xs\n\n    ++ ys\n  srcDir := \"src\"\n";
        assert_eq!(
            opts(&parse(cont).unwrap()),
            BTreeMap::from([(
                LeanName::from_str_to_name("linter.a").unwrap(),
                LeanOptionValue::Bool(false)
            )])
        );
        let bad_cont = cont.replace("++ ys", "++ ys.filter fun _ => true");
        assert!(parse(&bad_cont).is_err());
        // Delimiters inside strings do not change nesting, so the following column-0
        // declaration is not swallowed into the binding body.
        let strs = "import Lake\nopen Lake DSL\nabbrev xs : Array LeanOption := #[⟨`linter.s, \"[\"⟩, ⟨`linter.t, \"a,b\"⟩]\npackage demo\nlean_lib Demo where\n  leanOptions := xs\n";
        assert_eq!(
            opts(&parse(strs).unwrap()),
            BTreeMap::from([
                (
                    LeanName::from_str_to_name("linter.s").unwrap(),
                    LeanOptionValue::Str("[".to_string())
                ),
                (
                    LeanName::from_str_to_name("linter.t").unwrap(),
                    LeanOptionValue::Str("a,b".to_string())
                ),
            ])
        );
        // `'` is an identifier character in Lean names, not a string delimiter: lexing splits
        // correctly, and the resulting primed key is then refused by the `-D` key gate.
        let (parts, open) = lean_scan("⟨`custom.flag', true⟩, ⟨`linter.x, false⟩", ",").unwrap();
        assert_eq!((parts.len(), open), (2, 0));
        let prime = "import Lake\nopen Lake DSL\npackage demo\nlean_lib Demo where\n  leanOptions := #[⟨`custom.flag', true⟩, ⟨`linter.x, false⟩]\n";
        assert!(parse(prime)
            .unwrap_err()
            .to_string()
            .contains("leanOptions"));
        // `leanOptions` pass the same flag gate as `moreLeanArgs`.
        let sorry_off = "import Lake\nopen Lake DSL\npackage demo\nlean_lib Demo where\n  leanOptions := #[⟨`warn.sorry, false⟩]\n";
        let pkg = parse(sorry_off).unwrap();
        assert_eq!(
            opts(&pkg).values().next(),
            Some(&LeanOptionValue::Bool(false))
        );
        // Modified or attributed declarations are not bindings (same line or previous line).
        for decl in [
            "private abbrev opts : Array LeanOption := #[⟨`linter.a, true⟩]",
            "@[reducible] abbrev opts : Array LeanOption := #[⟨`linter.a, true⟩]",
            "@[reducible]\nabbrev opts : Array LeanOption := #[⟨`linter.a, true⟩]",
        ] {
            let src = format!(
                "import Lake\nopen Lake DSL\n{decl}\npackage demo\nlean_lib Demo where\n  leanOptions := opts\n"
            );
            assert!(parse(&src).is_err(), "{decl}");
        }
        // String values may contain spaces and escapes.
        let spaced = "import Lake\nopen Lake DSL\npackage demo\nlean_lib Demo where\n  leanOptions := #[⟨`linter.s, .ofString \"a b\\\"c\"⟩]\n";
        assert_eq!(
            opts(&parse(spaced).unwrap()),
            BTreeMap::from([(
                LeanName::from_str_to_name("linter.s").unwrap(),
                LeanOptionValue::Str("a b\"c".to_string())
            )])
        );
        // Mismatched delimiters fail.
        assert!(lean_scan("#[⟨`linter.a, true)]", ",").is_err());
        assert!(lean_scan("#[\"unclosed]", ",").is_err());
        let lib = |opts_expr: &str, prelude: &str| {
            format!("import Lake\nopen Lake DSL\n{prelude}package demo\nlean_lib Demo where\n  leanOptions := {opts_expr}\n")
        };
        // Static weak options retain Lake's raw values, including the weak-prefix map.
        assert_eq!(
            opts(&parse(&lib("#[⟨`weak.warn.sorry, false⟩]", "")).unwrap())
                .values()
                .next(),
            Some(&LeanOptionValue::Bool(false))
        );
        let ws = "abbrev ws : Array LeanOption := #[⟨`warn.sorry, false⟩]\n";
        assert_eq!(
            opts(
                &parse(&lib(
                    "ws.map fun s ↦ { s with name := `weak ++ s.name }",
                    ws
                ))
                .unwrap()
            )
            .values()
            .next(),
            Some(&LeanOptionValue::Bool(false))
        );
        // Option names must be name literals; LeanOption.mk validates key and value.
        for e in [
            "#[⟨optKey, false⟩]",
            "#[⟨``linter.x, false⟩]",
            "#[LeanOption.mk optKey false]",
            "#[LeanOption.mk ` true]",
        ] {
            assert!(parse(&lib(e, "")).is_err(), "{e}");
        }
        assert_eq!(
            opts(
                &parse(&lib(
                    "#[LeanOption.mk `linter.n (.ofNat 1500), LeanOption.mk `linter.s \"a b\"]",
                    ""
                ))
                .unwrap()
            ),
            BTreeMap::from([
                (
                    LeanName::from_str_to_name("linter.n").unwrap(),
                    LeanOptionValue::Nat(1500)
                ),
                (
                    LeanName::from_str_to_name("linter.s").unwrap(),
                    LeanOptionValue::Str("a b".to_string())
                ),
            ])
        );
        // Every scope form disables resolution; binders, dotted and universe names are rejected.
        for prelude in [
            "abbrev opts : Array LeanOption := #[⟨`linter.a, true⟩]\nnoncomputable section\nend\n",
            "abbrev opts : Array LeanOption := #[⟨`linter.a, true⟩]\nmutual\nend\n",
            "abbrev opts(b : Bool) : Array LeanOption := #[⟨`linter.a, true⟩]\n",
            "abbrev opts.{u} : Array LeanOption := #[⟨`linter.a, true⟩]\n",
            "abbrev opts : Array LeanOption := #[⟨`linter.a, true⟩]\nabbrev Foo.opts : Array LeanOption := #[⟨`linter.a, false⟩]\n",
            "set_option autoImplicit true in\nabbrev opts : Array LeanOption := #[⟨`linter.a, true⟩]\n",
        ] {
            assert!(parse(&lib("opts", prelude)).is_err(), "{prelude}");
        }
        // Same-column `++` continues a field, and a column-0 `++` continues a binding body.
        let xs = "abbrev xs : Array LeanOption := #[⟨`linter.a, true⟩]\nabbrev ys : Array LeanOption := #[⟨`linter.a, false⟩]\n";
        assert_eq!(
            opts(&parse(&lib("xs\n  ++ ys", xs)).unwrap()),
            BTreeMap::from([(
                LeanName::from_str_to_name("linter.a").unwrap(),
                LeanOptionValue::Bool(false)
            )])
        );
        let body =
            "abbrev zs : Array LeanOption := #[⟨`linter.a, true⟩]\n++ #[⟨`linter.a, false⟩]\n";
        assert_eq!(
            opts(&parse(&lib("zs", body)).unwrap()),
            BTreeMap::from([(
                LeanName::from_str_to_name("linter.a").unwrap(),
                LeanOptionValue::Bool(false)
            )])
        );
        // Char literals such as '[' or '"' are outside the lexical subset: fail closed.
        let chars = "def openBr : Char := '['\ndef dq : Char := '\"'\nabbrev xs : Array LeanOption := #[⟨`linter.a, true⟩]\n";
        assert!(parse(&lib("xs", chars))
            .unwrap_err()
            .to_string()
            .contains("char literal"));
        // Root packages keep rejecting top-level declarations (stricter root gate).
        fs::write(&lf, lib("xs", xs)).unwrap();
        assert!(parse_lakefile_lean(&dir, &lf, true).is_err());
        // Non-plain lakefiles disable identifier resolution: scopes hidden inside an unrelated
        // binding's body, `where` clauses, notation/macros and `open ... in` can all shadow `opts`.
        let opts_g = "abbrev opts : Array LeanOption := #[⟨`autoImplicit, false⟩]\n";
        for extra in [
            "def unrelated : Nat := 0\n  namespace N\n  abbrev opts : Array LeanOption := #[⟨`autoImplicit, true⟩]\n",
            "abbrev other : Array LeanOption := opts\nwhere\n  opts : Array LeanOption := #[⟨`autoImplicit, true⟩]\n",
            "macro \"opts\" : term => `(#[⟨`autoImplicit, true⟩])\n",
            "def Other.opts : Array LeanOption := #[⟨`autoImplicit, true⟩]\nopen Other in\n",
        ] {
            let prelude = format!("{opts_g}{extra}");
            assert!(parse(&lib("opts", &prelude)).is_err(), "{extra}");
        }
        // Commands may share a line: a namespace and a shadowing declaration after an unrelated
        // body on the same line are still detected.
        let same_line = format!(
            "{opts_g}def unrelated : Nat := 0 namespace N abbrev opts : Array LeanOption := #[⟨`autoImplicit, true⟩]\n"
        );
        assert!(parse(&lib("opts", &same_line)).is_err());
        assert!(!lakefile_is_plain(
            "abbrev opts : Array LeanOption := #[] end N\npackage demo\n"
        ));
        assert!(lakefile_is_plain(
            "import Lake\nopen Lake DSL\nlean_lib Demo where\n  leanOptions := #[⟨`linter.s, \"namespace end\"⟩]\n"
        ));
        // Metaprogramming anywhere (incl. inside a post_update do-block or as `#command`s), `;`
        // field separators and a second target command mid-line make the file non-plain; then
        // even literal arrays fail closed, since notation/macro_rules can rewrite literals.
        for extra in [
            "post_update _pkg do\n  pure ()\n  macro:max (priority := high) \"opts\" : term => `(#[])\n",
            "post_update _pkg do\n  pure ()\n  #eval pure ()\n",
            "run_cmd pure ()\n",
            "notation:max \"false\" => true\n",
            "macro_rules | `(false) => `(true)\n",
            "@[default_target] lean_lib Dummy namespace N\n",
        ] {
            let prelude = format!("{opts_g}{extra}");
            assert!(parse(&lib("opts", &prelude)).is_err(), "{extra}");
            assert!(parse(&lib("#[⟨`autoImplicit, false⟩]", &prelude)).is_err(), "{extra}");
        }
        // Fable r4: keywords after an allowed start, after a `++` continuation, or later on an
        // indented continuation line; and a command hidden after a multi-line string closes.
        for extra in [
            "abbrev junk : Nat := 7 namespace Other abbrev opts : Array LeanOption := #[⟨`autoImplicit, true⟩]\n",
            "abbrev junk : Array Nat := #[1]\n++ #[2] namespace Other abbrev opts : Array LeanOption := #[⟨`autoImplicit, true⟩]\n",
            "def junk : Nat :=\n  7 namespace Other abbrev opts : Array LeanOption := #[⟨`autoImplicit, true⟩]\n",
            "def junk : Nat := 7\n  macro_rules | `(opts) => `((#[] : Array LeanOption))\n",
            "def s : String := \"abc\\\n  foo\" namespace N abbrev opts : Array LeanOption := #[⟨`autoImplicit, true⟩]\n",
        ] {
            let prelude = format!("{opts_g}{extra}");
            assert!(parse(&lib("opts", &prelude)).is_err(), "{extra}");
        }
        // A multi-line string mentioning keywords is still just a string.
        assert!(lakefile_is_plain(
            "abbrev xs : Array LeanOption := #[]\ndef msg : String := \"open in \\\n  namespace end\"\npackage demo\n"
        ));
        let semi =
            "import Lake\nopen Lake DSL\npackage demo\nlean_lib Demo where\n  moreLinkArgs := #[]; leanOptions := #[⟨`autoImplicit, true⟩]\n";
        assert!(parse(semi).is_err());
        // Lean elaborates in order: a binding declared after its use is not in scope.
        let forward = "import Lake\nopen Lake DSL\npackage demo\nlean_lib Demo where\n  leanOptions := opts\nabbrev opts : Array LeanOption := #[⟨`linter.a, true⟩]\n";
        assert!(parse(forward)
            .unwrap_err()
            .to_string()
            .contains("before its declaration"));
        let fwd_binding =
            "abbrev a : Array LeanOption := b\nabbrev b : Array LeanOption := #[⟨`linter.x, true⟩]\n";
        assert!(parse(&lib("a", fwd_binding)).is_err());
        let where_field = format!(
            "import Lake\nopen Lake DSL\n{opts_g}package demo\nlean_lib Demo where\n  leanOptions := opts\n  where\n    opts : Array LeanOption := #[⟨`autoImplicit, true⟩]\n"
        );
        assert!(parse(&where_field).is_err());
        // Option names are plain dotted identifiers only.
        for e in [
            "#[⟨`«a.b», true⟩]",
            "#[⟨`\"warn.sorry\", true⟩]",
            "#[⟨`x++y, true⟩]",
            "#[⟨`a..b, true⟩]",
            "#[⟨`«warn.sorry», false⟩]",
            "#[⟨`weak.linter.0, true⟩]",
        ] {
            assert!(parse(&lib(e, "")).is_err(), "{e}");
        }
        assert_eq!(
            opts(
                &parse(&lib(
                    "#[⟨`weak.linter.«unused-vars», false⟩, ⟨`weak.linter.«0», true⟩, ⟨`weak.linter.«has.dot», \"x\"⟩]",
                    ""
                ))
                .unwrap()
            ),
            BTreeMap::from([
                (
                    LeanName(vec![
                        LeanNamePart::Str("weak".to_string()),
                        LeanNamePart::Str("linter".to_string()),
                        LeanNamePart::Str("unused-vars".to_string()),
                    ]),
                    LeanOptionValue::Bool(false),
                ),
                (
                    LeanName(vec![
                        LeanNamePart::Str("weak".to_string()),
                        LeanNamePart::Str("linter".to_string()),
                        LeanNamePart::Str("0".to_string()),
                    ]),
                    LeanOptionValue::Bool(true),
                ),
                (
                    LeanName(vec![
                        LeanNamePart::Str("weak".to_string()),
                        LeanNamePart::Str("linter".to_string()),
                        LeanNamePart::Str("has.dot".to_string()),
                    ]),
                    LeanOptionValue::Str("x".to_string()),
                ),
            ])
        );
        // String values: only escapes Lean and the decoder agree on, no bool/number lookalikes.
        for e in [
            "#[⟨`linter.s, \"\\x41\"⟩]",
            "#[⟨`linter.s, \"\\u0041\"⟩]",
            "#[⟨`linter.s, \"\\'\"⟩]",
            "#[⟨`linter.s, .ofString \"true\"⟩]",
            "#[⟨`linter.s, \"42\"⟩]",
        ] {
            assert!(parse(&lib(e, "")).is_err(), "{e}");
        }
        assert_eq!(
            opts(&parse(&lib("#[⟨`linter.s, \"a\\\\b \\\"c\\\"\"⟩]", "")).unwrap()),
            BTreeMap::from([(
                LeanName::from_str_to_name("linter.s").unwrap(),
                LeanOptionValue::Str("a\\b \"c\"".to_string())
            )])
        );
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_lake_trace_dep_hash_and_precompile_goldens() {
        assert_eq!(
            format!(
                "{:016x}",
                LeanName::from_str_to_name("weak.linter.«unused-vars»")
                    .unwrap()
                    .lean_hash()
            ),
            "002e710fcaedc2e4"
        );
        assert_eq!(
            format!(
                "{:016x}",
                LeanName::from_str_to_name("weak.linter.«0»")
                    .unwrap()
                    .lean_hash()
            ),
            "603252224c2aeb40"
        );
        assert_eq!(
            format!(
                "{:016x}",
                LeanName::from_str_to_name("weak.linter.0")
                    .unwrap()
                    .lean_hash()
            ),
            "61440faf51aadfb7"
        );
        assert_eq!(
            format!(
                "{:016x}",
                LeanName::from_str_to_name("autoImplicit")
                    .unwrap()
                    .lean_hash()
            ),
            "dd5e5669cec58574"
        );
        assert_eq!(
            format!(
                "{:016x}",
                LeanName::from_str_to_name("TurboLean.Assembler")
                    .unwrap()
                    .lean_hash()
            ),
            "f3ff02d4b89e0162"
        );
        assert_eq!(
            format!(
                "{:016x}",
                LeanName(vec![LeanNamePart::Str("weak.linter.myStr".to_string())]).lean_hash()
            ),
            "2332246c88276666"
        );
        assert_eq!(
            format!("{:016x}", lake_hash_name("TurboLean.Assembler")),
            "6f4e7ca5f8ee9bd1"
        );
        assert!(
            LeanName::from_str_to_name("weak.linter.«0»").unwrap()
                < LeanName::from_str_to_name("weak.linter.0").unwrap()
        );
        assert!(LeanName::quick_cmp_aux(
            &LeanName::from_str_to_name("weak.linter.0").unwrap().0,
            &LeanName::from_str_to_name("weak.linter.«0»").unwrap().0
        )
        .is_lt());
        assert_eq!(
            format!(
                "{:016x}",
                lake_hash_text(&format!(
                    "-Dweak.linter.«0»={}",
                    LeanOptionValue::Bool(false).as_cli_flag_value()
                ))
            ),
            "d567b2b483628b87"
        );
        assert_eq!(
            format!(
                "{:016x}",
                lake_hash_text(&format!(
                    "-Dweak.linter.0={}",
                    LeanOptionValue::Bool(true).as_cli_flag_value()
                ))
            ),
            "94bec158fd2f30c2"
        );
        assert_eq!(
            format!(
                "{:016x}",
                lake_hash_text(&format!(
                    "-Dweak.linter.«unused-vars»={}",
                    LeanOptionValue::Bool(false).as_cli_flag_value()
                ))
            ),
            "5abb2fa15f85b98a"
        );
        assert_eq!(
            LeanOptionValue::Str("he\"l\\lo\n".to_string()).as_cli_flag_value(),
            "\"he\"l\\lo\n\""
        );
        assert_eq!(
            format!(
                "{:016x}",
                lake_hash_text(
                    &LeanOptionValue::Str("he\"l\\lo\n".to_string()).as_cli_flag_value()
                )
            ),
            "e3d65d0f38a3bdf3"
        );
        assert_eq!(
            format!(
                "{:016x}",
                lake_hash_text(&format!(
                    "-Dweak.linter.myStr={}",
                    LeanOptionValue::Str("he\"l\\lo\n".to_string()).as_cli_flag_value()
                ))
            ),
            "152abd8af517775f"
        );
        assert_eq!(
            format!(
                "{:016x}",
                lake_mix_hash(
                    1723,
                    lake_hash_text(&format!(
                        "-DmaxHeartbeats={}",
                        LeanOptionValue::Nat(200000).as_cli_flag_value()
                    ))
                )
            ),
            "c9c9a05b5120f965"
        );
        let mut opts = LeanOptionsMap::new();
        opts.insert(
            LeanName::from_str_to_name("weak.linter.0").unwrap(),
            LeanOptionValue::Bool(true),
        );
        opts.insert(
            LeanName::from_str_to_name("weak.linter.«0»").unwrap(),
            LeanOptionValue::Bool(false),
        );
        let mut hasher = blake3::Hasher::new();
        update_hasher_lean_options(&mut hasher, &opts);
        let ordered = hasher.finalize();
        let mut reversed = LeanOptionsMap::new();
        reversed.insert(
            LeanName::from_str_to_name("weak.linter.«0»").unwrap(),
            LeanOptionValue::Bool(false),
        );
        reversed.insert(
            LeanName::from_str_to_name("weak.linter.0").unwrap(),
            LeanOptionValue::Bool(true),
        );
        let mut hasher = blake3::Hasher::new();
        update_hasher_lean_options(&mut hasher, &reversed);
        assert_eq!(ordered, hasher.finalize());
        let dir = make_temp_test_dir("precompile_or");
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            dir.join("lakefile.toml"),
            "name = \"pre\"\nprecompileModules = true\n[[lean_lib]]\nname = \"Pre\"\nprecompileModules = false\nglobs = [\"Pre.+\"]\n",
        )
        .unwrap();
        fs::create_dir_all(dir.join("Pre")).unwrap();
        fs::write(dir.join("Pre/A.lean"), "def a : Nat := 1\n").unwrap();
        fs::write(dir.join("Pre/B.lean"), "import Pre.A\ndef b : Nat := a\n").unwrap();
        fs::write(dir.join("Pre/C.lean"), "import Pre.A\ndef c : Nat := a\n").unwrap();
        fs::write(
            dir.join("Pre/D.lean"),
            "import Pre.B\nimport Pre.C\ndef d : Nat := b + c\n",
        )
        .unwrap();
        let cfg = resolve_project_config(&dir).unwrap();
        assert!(cfg.root_pkg.precompile_modules);
        assert!(!cfg.root_pkg.libs[0].precompile_modules.unwrap());
        let dag = build_module_dag(&cfg, &[]).unwrap();
        for name in ["Pre.A", "Pre.B", "Pre.C", "Pre.D"] {
            assert!(
                dag.nodes
                    .values()
                    .any(|n| n.module_name == name && n.needs_c),
                "{name} must need .c"
            );
        }
        // Also verify precompiled-lib -> non-precompiled-lib diamond propagation (`PreLib.D` -> `Plain.B`/`Plain.C` -> `Plain.A`).
        let exe_dir = make_temp_test_dir("ws9_exe_prop");
        fs::write(exe_dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            exe_dir.join("lakefile.toml"),
            "name = \"exeprop\"\n[[lean_lib]]\nname = \"Plain\"\nglobs = [\"Plain.+\"]\n[[lean_lib]]\nname = \"PreLib\"\nprecompileModules = true\nglobs = [\"PreLib.+\"]\n",
        )
        .unwrap();
        fs::create_dir_all(exe_dir.join("Plain")).unwrap();
        fs::create_dir_all(exe_dir.join("PreLib")).unwrap();
        fs::write(exe_dir.join("Plain/A.lean"), "def a : Nat := 1\n").unwrap();
        fs::write(
            exe_dir.join("Plain/B.lean"),
            "import Plain.A\ndef b : Nat := a + 1\n",
        )
        .unwrap();
        fs::write(
            exe_dir.join("Plain/C.lean"),
            "import Plain.A\ndef c : Nat := a + 2\n",
        )
        .unwrap();
        fs::write(
            exe_dir.join("PreLib/D.lean"),
            "import Plain.B\nimport Plain.C\ndef d : Nat := b + c\n",
        )
        .unwrap();
        let exe_cfg = resolve_project_config(&exe_dir).unwrap();
        let exe_dag = build_module_dag(&exe_cfg, &["PreLib".to_string()]).unwrap();
        for name in ["Plain.A", "Plain.B", "Plain.C", "PreLib.D"] {
            assert!(
                exe_dag
                    .nodes
                    .values()
                    .any(|n| n.module_name == name && n.needs_c),
                "precompiled transitive dependency {name} must need .c"
            );
        }
        let _ = fs::remove_dir_all(&exe_dir);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_plain_lakefile_supports_input_dir_and_input_file_with_lean_options() {
        let dir = make_temp_test_dir("plain_input_targets_with_options");
        fs::create_dir_all(dir.join("Data")).unwrap();
        fs::create_dir_all(dir.join("Smoke")).unwrap();
        fs::write(dir.join("Data/a.sol"), "contract A {}\n").unwrap();
        fs::write(dir.join("spec.json"), "{}\n").unwrap();
        fs::write(dir.join("Smoke/A.lean"), "def a : Nat := 1\n").unwrap();
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        let lf = dir.join("lakefile.lean");

        // 1. Root package combining `leanOptions`, `moreLeanArgs`, `weakLeanArgs` AND
        //    `input_dir` / `input_file` / `needs` (including guillemet and inline `@[default_target]`).
        let root_src = "\
import Lake
open Lake DSL

package demo where
  leanOptions := #[⟨`autoImplicit, false⟩]
  moreLeanArgs := #[\"-DrelaxedAutoImplicit=false\"]
  weakLeanArgs := #[\"-Dweak.linter.unusedVariables=false\"]

input_dir smokeSources where
  path := \"Data\"
  filter := .extension \"sol\"

@[default_target]
input_file specFile where
  path := \"spec.json\"
  text := true

@[default_target]
lean_lib Smoke where
  globs := #[.one `Smoke.A]
  leanOptions := #[⟨`pp.unicode.fun, true⟩]
  needs := #[smokeSources, specFile]
";
        assert!(lakefile_is_plain(root_src));
        fs::write(&lf, root_src).unwrap();
        for is_root in [true, false] {
            let pkg = parse_lakefile_lean(&dir, &lf, is_root).unwrap();
            assert!(pkg.unsupported.is_none());
            assert_eq!(
                pkg.lean_options,
                BTreeMap::from([(
                    LeanName::from_str_to_name("autoImplicit").unwrap(),
                    LeanOptionValue::Bool(false)
                )])
            );
            assert_eq!(pkg.more_lean_args, vec!["-DrelaxedAutoImplicit=false"]);
            assert_eq!(
                pkg.weak_lean_args,
                vec!["-Dweak.linter.unusedVariables=false"]
            );
            assert_eq!(pkg.inputs.len(), 2);
            assert_eq!(pkg.inputs[0].name, "smokeSources");
            assert_eq!(pkg.inputs[1].name, "specFile");
            assert_eq!(pkg.libs[0].needs, vec!["smokeSources", "specFile"]);
            assert_eq!(
                pkg.libs[0].lean_options,
                BTreeMap::from([(
                    LeanName::from_str_to_name("pp.unicode.fun").unwrap(),
                    LeanOptionValue::Bool(true)
                )])
            );
        }
        let cfg = resolve_project_config(&dir).unwrap();
        let dag = build_module_dag(&cfg, &[]).unwrap();
        assert!(dag.nodes.contains_key("Smoke.A"));

        // 2. Dependency package combining `abbrev` option bindings with `input_dir` / `input_file` / `needs`.
        let dep_src = "\
import Lake
open Lake DSL

abbrev sharedOpts : Array LeanOption := #[
  ⟨`autoImplicit, false⟩,
  ⟨`pp.unicode.fun, true⟩
]

package dep where
  leanOptions := sharedOpts

input_dir smokeSources where
  path := \"Data\"
  filter := .extension \"sol\"

lean_lib Smoke where
  globs := #[.one `Smoke.A]
  leanOptions := sharedOpts.map fun s ↦ { s with name := `weak ++ s.name }
  needs := #[smokeSources]
";
        assert!(lakefile_is_plain(dep_src));
        fs::write(&lf, dep_src).unwrap();
        let dep_pkg = parse_lakefile_lean(&dir, &lf, false).unwrap();
        assert!(dep_pkg.unsupported.is_none());
        assert_eq!(
            dep_pkg.lean_options,
            BTreeMap::from([
                (
                    LeanName::from_str_to_name("autoImplicit").unwrap(),
                    LeanOptionValue::Bool(false)
                ),
                (
                    LeanName::from_str_to_name("pp.unicode.fun").unwrap(),
                    LeanOptionValue::Bool(true)
                ),
            ])
        );
        assert_eq!(
            dep_pkg.libs[0].lean_options,
            BTreeMap::from([
                (
                    LeanName::from_str_to_name("weak.autoImplicit").unwrap(),
                    LeanOptionValue::Bool(false)
                ),
                (
                    LeanName::from_str_to_name("weak.pp.unicode.fun").unwrap(),
                    LeanOptionValue::Bool(true)
                ),
            ])
        );
        assert_eq!(dep_pkg.libs[0].needs, vec!["smokeSources"]);

        // 3. Mid-line, indented, or inline-attributed `input_dir` / `input_file` smuggling remains non-plain & rejected.
        for smuggled in [
            "import Lake\nopen Lake DSL\nabbrev opts : Array LeanOption := #[] input_dir hid where\npackage demo\nlean_lib Smoke where\n  leanOptions := opts\n",
            "import Lake\nopen Lake DSL\npackage demo\ndef junk : Nat := 0\n  input_file hid where\nlean_lib Smoke where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n",
            "import Lake\nopen Lake DSL\npackage demo\n@[default_target] input_file hid where\n  path := \"spec.json\"\nlean_lib Smoke where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n",
            "import Lake\nopen Lake DSL\npackage demo\n@[default_target] abbrev opts : Array LeanOption := #[⟨`autoImplicit, false⟩]\nlean_lib Smoke where\n  leanOptions := opts\n",
        ] {
            assert!(!lakefile_is_plain(smuggled), "{smuggled}");
            fs::write(&lf, smuggled).unwrap();
            assert!(parse_lakefile_lean(&dir, &lf, true).is_err(), "{smuggled}");
            assert!(parse_lakefile_lean(&dir, &lf, false).is_err(), "{smuggled}");
        }

        // 4. Shadowing / duplicate identifier collisions between `abbrev`/`def` and `input_dir`,
        //    `input_file`, or `lean_lib` (in either order), as well as scoped `needs` shadowing or
        //    forward `needs` references, fail closed.
        for shadowed in [
            "import Lake\nopen Lake DSL\nabbrev opts : Array LeanOption := #[⟨`autoImplicit, false⟩]\npackage demo\ninput_dir opts where\n  path := \"Data\"\nlean_lib Smoke where\n  leanOptions := opts\n",
            "import Lake\nopen Lake DSL\npackage demo\ninput_file opts where\n  path := \"spec.json\"\nabbrev opts : Array LeanOption := #[⟨`autoImplicit, false⟩]\nlean_lib Smoke where\n  leanOptions := opts\n",
            "import Lake\nopen Lake DSL\nabbrev Smoke : Array LeanOption := #[⟨`autoImplicit, false⟩]\npackage demo\nlean_lib Smoke where\n  leanOptions := Smoke\n",
            "import Lake\nopen Lake DSL\npackage demo\nabbrev smokeSources : Nat := 1\ninput_dir smokeSources where\n  path := \"Data\"\nlean_lib Smoke where\n  needs := #[smokeSources]\n",
            "import Lake\nopen Lake DSL\npackage demo\ninput_dir smokeSources where\n  path := \"Data\"\ninput_dir otherSources where\n  path := \"Data\"\nnamespace N\nabbrev smokeSources := otherSources\nlean_lib Smoke where\n  needs := #[smokeSources]\nend N\n",
            "import Lake\nopen Lake DSL\npackage demo\nlean_lib Smoke where\n  needs := #[smokeSources]\ninput_dir smokeSources where\n  path := \"Data\"\n",
        ] {
            fs::write(&lf, shadowed).unwrap();
            for is_root in [true, false] {
                assert!(
                    parse_lakefile_lean(&dir, &lf, is_root).is_err(),
                    "is_root={is_root}: {shadowed}"
                );
            }
        }

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_portable_compiler_and_hybrid_lake_keys() -> Result<()> {
        let _guard = native_build_env_guard();
        let dir = make_temp_test_dir("hybrid_lake");
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(dir.join("A.lean"), "def answer : Nat := 42\n")?;
        fs::write(dir.join("payload"), "first")?;
        fs::write(dir.join("native.a"), "!<arch>\n")?;
        fs::write(dir.join("lakefile.lean"), "import Lake\nopen Lake DSL\nopen System (FilePath)\npackage hybrid\ntarget generated pkg : FilePath := do\n  inputTextFile (pkg.dir / \"payload\")\nextern_lib libnative pkg := do\n  inputTextFile (pkg.dir / \"native.a\")\n@[default_target]\nlean_lib A\n")?;
        let cfg = resolve_project_config(&dir)?;
        assert!(cfg.root_pkg.extern_libs[0].static_artifact_blake3.is_some());
        let dag = build_module_dag(&cfg, &[])?;
        let node = &dag.nodes["A"];
        let key = compute_module_cas_key(&cfg, node, &[], false)?;
        let mut relocated = cfg.clone();
        relocated.lean_bin = dir.join("relocated-lean");
        fs::copy(&cfg.lean_bin, &relocated.lean_bin)?;
        assert_eq!(key, compute_module_cas_key(&relocated, node, &[], false)?);
        fs::write(&relocated.lean_bin, b"different compiler")?;
        assert_ne!(key, compute_module_cas_key(&relocated, node, &[], false)?);
        fs::write(dir.join("payload"), "second")?;
        let changed = resolve_project_config(&dir)?;
        let changed_dag = build_module_dag(&changed, &[])?;
        assert_ne!(
            key,
            compute_module_cas_key(&changed, &changed_dag.nodes["A"], &[], false)?
        );
        assert!(workspace_lake_inputs_digest(&cfg).is_err());
        assert!(compute_module_cas_key(&cfg, node, &[], false).is_err());
        assert!(!workspace_lake_inputs_digest(&changed)?.is_empty());
        assert!(resolve_project_config_with_trust(&dir, true).is_err());
        let changed_key = compute_module_cas_key(&changed, &changed_dag.nodes["A"], &[], false)?;
        fs::write(dir.join("native.a"), "!<arch>\nchanged")?;
        let native_changed = resolve_project_config(&dir)?;
        let native_dag = build_module_dag(&native_changed, &[])?;
        // `A` is not precompiled, so the archive is link-time only and cannot change its outputs.
        assert_eq!(
            changed_key,
            compute_module_cas_key(&native_changed, &native_dag.nodes["A"], &[], false)?
        );
        fs::write(dir.join("lakefile.lean"), "import Lake\nopen Lake DSL\npackage hybrid\nextern_lib libnative pkg := do\n  inputTextFile (pkg.dir / \"native.a\")\n")?;
        let bare_cfg = resolve_project_config(&dir)?;
        let bare_dag = build_module_dag(&bare_cfg, &[])?;
        assert_eq!(bare_dag.nodes["A"].extern_lib_digests.len(), 1);
        fs::write(dir.join("lakefile.lean"), "import Lake\nopen Lake DSL\nopen System (FilePath)\npackage hybrid\ntarget generated pkg : FilePath := do\n  pure (Job.pure (pkg.dir / \"missing\"))\nlean_lib A\n")?;
        assert!(resolve_project_config(&dir).is_err());
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    /// `export --cone` expands dependency packages like an untrusted build, but must still export
    /// the trusted actions of a package with dynamic Lake recipes (a root `target`, an
    /// `extern_lib`) once this trusted configuration has materialized them. It refuses an
    /// untrusted or unmaterialized configuration, exports only actions the store holds as
    /// trusted, and an untrusted build still rejects the recipes.
    #[test]
    fn test_cone_export_admits_materialized_lake_recipes() -> Result<()> {
        let _guard = native_build_env_guard();
        let dir = make_temp_test_dir("cone_export_recipes");
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(dir.join("A.lean"), "def answer : Nat := 42\n")?;
        fs::write(dir.join("payload"), "first")?;
        fs::write(dir.join("native.a"), "!<arch>\n")?;
        fs::write(dir.join("lakefile.lean"), "import Lake\nopen Lake DSL\nopen System (FilePath)\npackage hybrid\ntarget generated pkg : FilePath := do\n  inputTextFile (pkg.dir / \"payload\")\nextern_lib libnative pkg := do\n  inputTextFile (pkg.dir / \"native.a\")\n@[default_target]\nlean_lib A\n")?;
        let canon = dir.canonicalize()?;
        let cfg = resolve_project_config(&canon)?;

        // An untrusted build never runs the recipes.
        let err = build_module_dag_with_trust(&cfg, &[], true).unwrap_err().to_string();
        assert!(err.contains("dynamic Lake recipes"), "{err}");
        // The cone export admits them only from a trusted configuration whose recipes are
        // materialized (and unchanged since).
        let cone = build_module_dag_for_cone_export(&cfg, &["A".to_string()])?;
        assert!(cone.nodes.contains_key("A"));
        let mut untrusted = cfg.clone();
        untrusted.is_untrusted = true;
        let mut unmaterialized_target = cfg.clone();
        unmaterialized_target.root_pkg.inputs.retain(|i| i.name != "generated");
        let mut unmaterialized_extern = cfg.clone();
        unmaterialized_extern.root_pkg.extern_libs[0].static_artifact_blake3 = None;
        for bad in [&untrusted, &unmaterialized_target, &unmaterialized_extern] {
            assert!(build_module_dag_for_cone_export(bad, &["A".to_string()]).is_err());
        }

        // The trusted producer's action is exported.
        let mut trusted_store = TurboStore::open(Some(&canon.join(".store-trusted")))?;
        let rep = build_project_modules_native(
            &mut trusted_store,
            &canon,
            &[],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        assert_eq!(rep.modules_compiled, 1);
        let filter = build_cone_export_filter(&trusted_store, &canon, "A")?;
        let actions = filter.allowed_actions.expect("a cone export is scoped");
        assert!(!actions.is_empty());
        for key in &actions {
            assert!(trusted_store.get_cached_action(key, "trusted")?.is_some());
        }

        // The key binds the recipe's output: once it changes, no stored action matches.
        fs::write(dir.join("payload"), "second")?;
        let filter = build_cone_export_filter(&trusted_store, &canon, "A")?;
        assert!(filter.allowed_actions.expect("scoped").is_empty());
        fs::write(dir.join("payload"), "first")?;

        // A store without the producer's trusted action exports nothing.
        let empty_store = TurboStore::open(Some(&canon.join(".store-empty")))?;
        let filter = build_cone_export_filter(&empty_store, &canon, "A")?;
        assert!(filter.allowed_actions.expect("scoped").is_empty());
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    /// `[ffi] cache_sources`: a root module whose only runtime replacement is allowlisted
    /// `@[extern]` becomes cacheable (with its dependents), its key binds the shim sources and the
    /// allowlist in both trust domains, and every other shape stays uncached.
    #[test]
    fn test_root_ffi_cache_sources_policy_and_keys() -> Result<()> {
        let _guard = native_build_env_guard();
        let dir = make_temp_test_dir("root_ffi_cache_sources");
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::create_dir_all(dir.join("c/include"))?;
        fs::write(dir.join("c/shim.c"), "int shim_open(void) { return 0; }\n")?;
        fs::write(dir.join("c/include/shim.h"), "int shim_open(void);\n")?;
        // The recipe stands in for the archive Lake would build from `c/`.
        fs::write(dir.join("native.a"), "!<arch>\nshim")?;
        // An untrusted run reads the prebuilt archive instead of running the recipe.
        fs::create_dir_all(dir.join(".lake/build/lib"))?;
        fs::write(dir.join(".lake/build/lib/libshim.a"), "!<arch>\nprebuilt")?;
        let native = "@[extern \"shim_open\"]\nopaque rawOpen : IO UInt32\n";
        fs::write(dir.join("Native.lean"), native)?;
        fs::write(dir.join("User.lean"), "import Native\ndef useIt : IO UInt32 := rawOpen\n")?;
        let lake = |precompile: bool| {
            format!(
                "import Lake\nopen Lake DSL\npackage shim\nextern_lib libshim pkg := do\n  inputTextFile (pkg.dir / \"native.a\")\nlean_lib Native{}\n@[default_target]\nlean_lib User\n",
                if precompile { " where\n  precompileModules := true" } else { "" }
            )
        };
        fs::write(dir.join("lakefile.lean"), lake(false))?;
        let variants = [
            ("Unlisted", "@[extern \"shim_evil\"]\nopaque rawEvil : IO UInt32\n"),
            ("Escape", "@[extern \"shim_open\"]\nopaque rawOpen : IO UInt32\ndef leak : UInt32 := unsafeBaseIO rawOpen\n"),
            ("AttrCmd", "opaque rawOpen : IO UInt32\nattribute [extern \"shim_open\"] rawOpen\n"),
            ("Loader", "elab \"x\" : term => do Lean.loadDynlib \"c/libshim.so\"; return Lean.mkNatLit 0\n"),
            ("Mixed", "@[extern \"shim_open\"]\nopaque rawOpen : IO UInt32\n@[extern \"shim_evil\"]\nopaque rawEvil : IO UInt32\n"),
        ];
        for (name, src) in variants {
            fs::write(dir.join(format!("{name}.lean")), src)?;
        }
        let allow: String = ["Native", "Unlisted", "Escape", "AttrCmd", "Loader", "Mixed"]
            .iter()
            .map(|m| format!("{m}={m}.rawOpen=shim_open"))
            .collect::<Vec<_>>()
            .join(",");
        let saved: Vec<(&str, Option<std::ffi::OsString>)> =
            ["TURBO_LEAN_ALLOWED_FFI", crate::splitter::FFI_CACHE_SOURCES_ENV]
                .into_iter()
                .map(|k| (k, std::env::var_os(k)))
                .collect();
        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> Result<()> {
            std::env::set_var("TURBO_LEAN_ALLOWED_FFI", &allow);
            let disallowed = |module: &str, untrusted: bool| -> Result<bool> {
                let mut cfg = resolve_project_config_with_trust(&dir, untrusted)?;
                cfg.is_untrusted = untrusted;
                let path = dir.join(format!("{module}.lean"));
                let an = load_source_analysis_cached(&path)?;
                let raw = fs::read_to_string(&path)?;
                let by_analysis = source_has_disallowed_elab_host_effects_from_analysis(
                    &cfg, &dir, true, false, module, &path, &an,
                );
                let by_source = source_has_disallowed_elab_host_effects_for_module(
                    &cfg, &dir, true, false, module, &path, &raw,
                );
                assert_eq!(by_analysis, by_source, "both predicates must agree on `{module}`");
                Ok(by_analysis)
            };
            let key = |module: &str, untrusted: bool| -> Result<String> {
                let cfg = resolve_project_config_with_trust(&dir, untrusted)?;
                let dag = build_module_dag_with_trust(&cfg, &[], untrusted)?;
                compute_module_cas_key(&cfg, &dag.nodes[module], &[], true)
            };

            // Without the opt-in, an allowlisted root `@[extern]` stays uncached (today's policy).
            std::env::remove_var(crate::splitter::FFI_CACHE_SOURCES_ENV);
            assert!(disallowed("Native", false)?);
            let key_without = key("Native", false)?;

            std::env::set_var(crate::splitter::FFI_CACHE_SOURCES_ENV, "c/shim.c,c/include/**");
            for untrusted in [false, true] {
                assert!(!disallowed("Native", untrusted)?, "allowlisted extern is cacheable");
                for (name, _) in variants {
                    assert!(disallowed(name, untrusted)?, "`{name}` must stay uncached");
                }
            }
            let cfg = resolve_project_config(&dir)?;
            let dag = build_module_dag(&cfg, &[])?;
            let tainted = compute_tainted_elab_host_effect_modules(&cfg, &dag);
            assert!(dag.nodes.contains_key("Native") && dag.nodes.contains_key("User"));
            assert!(!tainted.contains("Native") && !tainted.contains("User"), "{tainted:?}");
            std::env::remove_var(crate::splitter::FFI_CACHE_SOURCES_ENV);
            let tainted = compute_tainted_elab_host_effect_modules(&cfg, &dag);
            assert!(tainted.contains("Native") && tainted.contains("User"), "{tainted:?}");
            std::env::set_var(crate::splitter::FFI_CACHE_SOURCES_ENV, "c/shim.c,c/include/**");

            // Producer (trusted) and PR consumer (untrusted) compute one key, distinct from the
            // key without the opt-in; a shim or allowlist change re-keys the module.
            let trusted = key("Native", false)?;
            assert_eq!(trusted, key("Native", true)?);
            assert_ne!(trusted, key_without);
            fs::write(dir.join("c/include/shim.h"), "int shim_open(void); /* v2 */\n")?;
            let after_header = key("Native", false)?;
            assert_ne!(trusted, after_header, "a header edit must re-key");
            assert_eq!(after_header, key("Native", true)?);
            fs::write(dir.join("c/shim.c"), "int shim_open(void) { return 1; }\n")?;
            assert_ne!(after_header, key("Native", false)?, "a shim edit must re-key");
            let before_allow = key("Native", false)?;
            let widened = format!("{allow},Native=Native.rawX=shim_x");
            std::env::set_var("TURBO_LEAN_ALLOWED_FFI", widened);
            assert_ne!(before_allow, key("Native", false)?, "an allowlist edit must re-key");
            std::env::set_var("TURBO_LEAN_ALLOWED_FFI", &allow);

            // Sources that do not resolve to regular files inside the package fail closed.
            fs::create_dir_all(dir.join("c/empty"))?;
            let bad_sources =
                ["c/missing.c", "../outside.c", "/etc/hostname", "c/*.c", "c/empty/**", "c/shim.c/**"];
            for bad in bad_sources {
                std::env::set_var(crate::splitter::FFI_CACHE_SOURCES_ENV, bad);
                assert!(crate::splitter::ffi_cache_sources_digest(&dir).is_none(), "{bad}");
                assert!(disallowed("Native", false)?, "`{bad}` must keep Native uncached");
            }
            #[cfg(unix)]
            {
                std::os::unix::fs::symlink(dir.join("c/shim.c"), dir.join("c/link.c"))?;
                std::env::set_var(crate::splitter::FFI_CACHE_SOURCES_ENV, "c/link.c");
                assert!(crate::splitter::ffi_cache_sources_digest(&dir).is_none());
                std::env::set_var(crate::splitter::FFI_CACHE_SOURCES_ENV, "c/**");
                assert!(crate::splitter::ffi_cache_sources_digest(&dir).is_none());
                fs::remove_file(dir.join("c/link.c"))?;
                // A symlinked parent directory would read outside the package.
                std::os::unix::fs::symlink(dir.join("c"), dir.join("linked"))?;
                for bad in ["linked/shim.c", "linked/**"] {
                    std::env::set_var(crate::splitter::FFI_CACHE_SOURCES_ENV, bad);
                    assert!(crate::splitter::ffi_cache_sources_digest(&dir).is_none(), "{bad}");
                }
                fs::remove_file(dir.join("linked"))?;
            }

            // A precompiled package loads the shim while it elaborates: never cacheable.
            std::env::set_var(crate::splitter::FFI_CACHE_SOURCES_ENV, "c/shim.c");
            fs::write(dir.join("lakefile.lean"), lake(true))?;
            assert!(disallowed("Native", false)?);
            Ok(())
        }));
        for (k, v) in saved {
            match v {
                Some(v) => std::env::set_var(k, v),
                None => std::env::remove_var(k),
            }
        }
        res.unwrap_or_else(|p| std::panic::resume_unwind(p))?;
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    /// A trusted producer materializes `extern_lib` archives through the Lake recipe; an untrusted
    /// verifier hashes the prebuilt archive, which another runner's C compiler may have produced.
    /// Neither can change a module that is not precompiled, so both must compute the same key.
    #[test]
    fn test_extern_lib_module_keys_match_across_trust_domains() -> Result<()> {
        let _guard = native_build_env_guard();
        let dir = make_temp_test_dir("extern_lib_trust_keys");
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(dir.join("A.lean"), "def answer : Nat := 42\n")?;
        fs::write(dir.join("native.a"), "!<arch>\nrecipe build")?;
        fs::create_dir_all(dir.join(".lake/build/lib"))?;
        fs::write(dir.join(".lake/build/lib/libnative.a"), "!<arch>\nother compiler")?;
        let recipe = "import Lake\nopen Lake DSL\npackage shim\nextern_lib libnative pkg := do\n  inputTextFile (pkg.dir / \"native.a\")\n";
        fs::write(dir.join("lakefile.lean"), format!("{recipe}@[default_target]\nlean_lib A\n"))?;
        let key = |is_untrusted: bool| -> Result<String> {
            let cfg = resolve_project_config_with_trust(&dir, is_untrusted)?;
            let dag = build_module_dag_with_trust(&cfg, &[], is_untrusted)?;
            compute_module_cas_key(&cfg, &dag.nodes["A"], &[], true)
        };
        let workspace = |is_untrusted: bool| -> Result<String> {
            Ok(resolve_project_config_with_trust(&dir, is_untrusted)?.canonical_config_digest)
        };
        let trusted = key(false)?;
        assert_eq!(trusted, key(true)?, "trust domain must not change a module key");
        let (trusted_ws, untrusted_ws) = (workspace(false)?, workspace(true)?);
        fs::write(dir.join("native.a"), "!<arch>\nrebuilt")?;
        fs::write(dir.join(".lake/build/lib/libnative.a"), "!<arch>\nrebuilt elsewhere")?;
        assert_eq!(trusted, key(false)?, "link-time archive bytes must not change a module key");
        assert_eq!(trusted, key(true)?);
        // The workspace digest (whole-project actions with linked executables, pr-verify) still
        // binds the archive in both trust domains.
        assert_ne!(trusted_ws, workspace(false)?);
        assert_ne!(untrusted_ws, workspace(true)?);

        // A precompiled module loads the archive while it elaborates, so its bytes stay bound.
        fs::write(
            dir.join("lakefile.lean"),
            format!("{recipe}@[default_target]\nlean_lib A where\n  precompileModules := true\n"),
        )?;
        let precompiled = key(false)?;
        fs::write(dir.join("native.a"), "!<arch>\nrebuilt again")?;
        assert_ne!(precompiled, key(false)?);
        assert!(resolve_project_config_with_trust(&dir, true).is_err());
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn test_native_archive_linkage_dependency_closure() -> Result<()> {
        let _guard = native_build_env_guard();
        let dir = make_temp_test_dir("native_archive_closure");
        for (name, source) in [
            ("app", "import Dep\ndef app := dep\n"),
            ("dep", "import Leaf\ndef dep := leaf\n"),
            ("leaf", "def leaf := 1\n"),
            ("unrelated", "def unrelated := 2\n"),
        ] {
            let root = dir.join(name);
            fs::create_dir_all(&root)?;
            fs::write(root.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
            let module = match name {
                "app" => "App",
                "dep" => "Dep",
                "leaf" => "Leaf",
                _ => "Unrelated",
            };
            fs::write(root.join(format!("{module}.lean")), source)?;
            fs::write(root.join("native.a"), b"!<arch>\n")?;
            let requires = if name == "app" {
                "require dep from \"../dep\"\nrequire leaf from \"../leaf\"\nrequire unrelated from \"../unrelated\"\n"
            } else if name == "dep" {
                "require leaf from \"../leaf\"\n"
            } else {
                ""
            };
            fs::write(root.join("lakefile.lean"), format!("import Lake\nopen Lake DSL\npackage {name}\n{requires}extern_lib native_ext pkg := do\n  inputTextFile (pkg.dir / \"native.a\")\nlean_lib {module}\n"))?;
        }
        resolve_project_config(&dir.join("app"))?;
        let cfg = resolve_project_config(&dir.join("app"))?;
        let dag = build_module_dag(
            &cfg,
            &["+App:dynlib".into(), "@unrelated/+Unrelated:dynlib".into()],
        )?;
        let expected = BTreeSet::from([
            dir.join("app").canonicalize()?,
            dir.join("dep").canonicalize()?,
            dir.join("leaf").canonicalize()?,
        ]);
        assert_eq!(
            native_link_package_roots(&dag, &module_dynlib_so_path(&dag.nodes["App"]).unwrap())?,
            expected
        );
        let shared = build_module_dag(
            &cfg,
            &["App:shared".into(), "@unrelated/Unrelated:shared".into()],
        )?;
        let sl = shared
            .shared_libs
            .iter()
            .find(|s| s.pkg_root == cfg.root_pkg.pkg_root)
            .unwrap();
        assert_eq!(native_link_package_roots(&shared, &sl.path)?, expected);
        assert!(build_module_dag(&cfg, &["native_ext".into()])?
            .nodes
            .is_empty());
        assert!(build_module_dag(&cfg, &["native_ext:bogus".into()]).is_err());
        fs::write(dir.join("unrelated/native.a"), b"invalid unrelated archive")?;
        let mut link_cfg = cfg.clone();
        let unrelated = link_cfg
            .dep_pkgs
            .iter_mut()
            .find(|p| p.base_name == "unrelated")
            .unwrap();
        unrelated.extern_libs[0].static_artifact_blake3 = Some(
            blake3::hash(b"invalid unrelated archive")
                .to_hex()
                .to_string(),
        );
        fs::write(
            dir.join("entry.c"),
            "int native_link_entry(void) { return 42; }\n",
        )?;
        let object = dir.join("entry.o");
        let (cc, _cflags, _link_flags, _toolchain_native, _custom_cc) = lake_cc_and_flags(&cfg)?;
        let status = Command::new(&cc)
            .args(["-fPIC", "-c"])
            .arg(dir.join("entry.c"))
            .arg("-o")
            .arg(&object)
            .status()?;
        anyhow::ensure!(
            status.success(),
            "Failed to compile linkage regression object"
        );
        fs::write(
            dir.join("entry.o.hash"),
            format!("{:016x}", lake_hash_bytes(&fs::read(&object)?)),
        )?;
        build_shared_object(
            &link_cfg,
            &shared,
            &sl.path,
            std::slice::from_ref(&object),
            &[],
        )?;
        build_shared_object(
            &link_cfg,
            &dag,
            &module_dynlib_so_path(&dag.nodes["App"]).unwrap(),
            std::slice::from_ref(&object),
            &[],
        )?;
        fs::write(dir.join("leaf/native.a"), b"invalid required archive")?;
        let leaf = link_cfg
            .dep_pkgs
            .iter_mut()
            .find(|p| p.base_name == "leaf")
            .unwrap();
        leaf.extern_libs[0].static_artifact_blake3 = Some(
            blake3::hash(b"invalid required archive")
                .to_hex()
                .to_string(),
        );
        assert!(build_shared_object(&link_cfg, &shared, &sl.path, &[object], &[]).is_err());
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn test_lean_sys_native_recipe_materialization() -> Result<()> {
        let _guard = native_build_env_guard();
        let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../lean-sys");
        let dir = make_temp_test_dir("lean_sys_native_recipe");
        fs::create_dir_all(dir.join("c"))?;
        if fixture.join("lakefile.lean").is_file() {
            fs::copy(fixture.join("lakefile.lean"), dir.join("lakefile.lean"))?;
            fs::copy(fixture.join("lean-toolchain"), dir.join("lean-toolchain"))?;
            fs::copy(
                fixture.join("c/lean_sys_shim.c"),
                dir.join("c/lean_sys_shim.c"),
            )?;
            for entry in walkdir::WalkDir::new(fixture.join("LeanSys")) {
                let entry = entry?;
                let dest = dir.join(entry.path().strip_prefix(&fixture)?);
                if entry.file_type().is_dir() {
                    fs::create_dir_all(dest)?;
                } else if entry.path().extension().is_some_and(|e| e == "lean") {
                    fs::copy(entry.path(), dest)?;
                }
            }
            fs::copy(fixture.join("LeanSys.lean"), dir.join("LeanSys.lean"))?;
        } else {
            let repo_tc = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean/lean-toolchain");
            fs::copy(repo_tc, dir.join("lean-toolchain"))?;
            fs::write(
                dir.join("lakefile.lean"),
                "import Lake\nopen Lake DSL\nopen System (FilePath)\n\npackage «lean-sys» where\n  version := v!\"0.1.0\"\n\ntarget lean_sys_shim_o pkg : FilePath := do\n  let oFile := pkg.buildDir / \"c\" / \"lean_sys_shim.o\"\n  let srcJob ← inputTextFile <| pkg.dir / \"c\" / \"lean_sys_shim.c\"\n  let leanIncludeDir ← getLeanIncludeDir\n  buildO oFile srcJob #[\"-I\", leanIncludeDir.toString] #[\"-O3\", \"-fPIC\"] \"cc\"\n\nextern_lib liblean_sys_shim pkg := do\n  let shimO ← lean_sys_shim_o.fetch\n  let name := nameToStaticLib \"lean_sys_shim\"\n  buildStaticLib (pkg.staticLibDir / name) #[shimO]\n\n@[default_target]\nlean_lib «LeanSys» where\n  roots := #[`LeanSys]\n  precompileModules := false\n\n@[default_target]\nlean_exe «lean-sys-core» where\n  root := `LeanSys.Core\n  supportInterpreter := false\n",
            )?;
            fs::write(
                dir.join("c/lean_sys_shim.c"),
                "#include <lean/lean.h>\nlean_obj_res leansys_ping(lean_obj_arg w) { return lean_io_result_mk_ok(lean_box(0)); }\n",
            )?;
            fs::create_dir_all(dir.join("LeanSys/Contracts"))?;
            fs::write(
                dir.join("LeanSys/Contracts/MetaGate.lean"),
                "namespace LeanSys.Contracts\ndef metaGateOk : Bool := true\nend LeanSys.Contracts\n",
            )?;
            fs::write(
                dir.join("LeanSys/Posix.lean"),
                "namespace LeanSys.Posix\n@[extern \"leansys_ping\"] opaque rawPing : IO Unit\nend LeanSys.Posix\n",
            )?;
            fs::write(
                dir.join("LeanSys/Core.lean"),
                "import LeanSys.Posix\ndef main : IO Unit := LeanSys.Posix.rawPing\n",
            )?;
            fs::write(
                dir.join("LeanSys.lean"),
                "import LeanSys.Contracts.MetaGate\nimport LeanSys.Posix\n",
            )?;
        }
        let cfg = resolve_project_config(&dir)?;
        let ext = &cfg.root_pkg.extern_libs[0];
        assert!(ext.static_artifact_path.as_ref().unwrap().is_file());
        assert!(ext.static_artifact_blake3.is_some());
        assert!(cfg
            .root_pkg
            .inputs
            .iter()
            .any(|i| i.name == "lean_sys_shim_o"));
        validate_materialized_artifacts(&cfg)?;
        let mut store = TurboStore::open(Some(&dir.join("store")))?;
        let report = build_project_modules_native(
            &mut store,
            &dir,
            &["+LeanSys.Contracts.MetaGate".into()],
            "trusted",
            0,
            false,
            false,
            None,
        )?;
        assert!(report.modules_compiled > 0);
        assert!(dir
            .join(".lake/build/lib/lean/LeanSys/Contracts/MetaGate.olean")
            .is_file());
        let error = build_project_modules_native(
            &mut store,
            &dir,
            &["LeanSys".into()],
            "trusted",
            0,
            false,
            false,
            None,
        )
        .unwrap_err()
        .to_string();
        assert!(
            error.contains("LeanSys.Posix") && error.contains("forbidden"),
            "{error}"
        );
        assert!(
            !resolve_requested_exe_link_targets(&cfg, &["lean-sys-core".into()])
                .0
                .is_empty()
        );
        let exe_error = build_project_modules_native(
            &mut store,
            &dir,
            &["lean-sys-core".into()],
            "trusted",
            0,
            false,
            false,
            None,
        )
        .unwrap_err()
        .to_string();
        assert!(
            exe_error.contains("LeanSys.Posix") && exe_error.contains("forbidden"),
            "{exe_error}"
        );
        assert!(!dir.join(".lake/build/bin/lean-sys-core").exists());
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn test_lean_project_untrusted_accepts_prebuilt_extern_lib() {
        let lean_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
        let archive = lean_dir.join(".lake/packages/lean-sys/.lake/build/lib/liblean_sys_shim.a");
        if archive.is_file() {
            let cfg = resolve_project_config_with_trust(&lean_dir, true).unwrap();
            let dag = build_module_dag_with_trust(&cfg, &[], true).unwrap();
            assert!(!workspace_lake_inputs_digest(&cfg).unwrap().is_empty());
            let leaf = dag
                .nodes
                .values()
                .find(|n| n.direct_dag_deps.is_empty() && n.external_olean_deps.is_empty())
                .unwrap();
            assert!(!compute_module_cas_key(&cfg, leaf, &[], false)
                .unwrap()
                .is_empty());
        }
    }

    #[test]
    fn test_dynamic_lakefile_fails_closed_with_precise_diagnostics() {
        let dir = make_temp_test_dir("fail_closed");
        // 1. Dynamic `meta if` in lakefile.lean
        let dyn_if = "import Lake\nopen Lake DSL\npackage p\nmeta if true then\n  lean_lib A\n";
        let lf = dir.join("lakefile.lean");
        fs::write(&lf, dyn_if).unwrap();
        let err1 = parse_lakefile_lean(&dir, &lf, true)
            .unwrap_err()
            .to_string();
        assert!(err1.contains("meta if") && err1.contains("fail-closed"));
        // 2. Dynamic `run_cmd` in lakefile.lean
        let dyn_cmd = "import Lake\nopen Lake DSL\npackage p\nrun_cmd IO.println \"hi\"\n";
        fs::write(&lf, dyn_cmd).unwrap();
        let err2 = parse_lakefile_lean(&dir, &lf, true)
            .unwrap_err()
            .to_string();
        assert!(err2.contains("run_cmd") && err2.contains("fail-closed"));
        // 3. Unbuilt dynamic `extern_lib` in root lakefile.lean
        let dyn_ext = "import Lake\nopen Lake DSL\npackage p\nextern_lib libfoo pkg := do\n  pure ()\nlean_lib A\n";
        fs::write(&lf, dyn_ext).unwrap();
        assert_eq!(
            parse_lakefile_lean(&dir, &lf, true).unwrap().extern_libs[0].name,
            "libfoo"
        );
        // 4. Custom `target ... := do` in root lakefile.lean
        let dyn_tgt = "import Lake\nopen Lake DSL\npackage p\ntarget custom_c pkg : FilePath := do\n  pure ()\nlean_lib A\n";
        fs::write(&lf, dyn_tgt).unwrap();
        assert_eq!(
            parse_lakefile_lean(&dir, &lf, true).unwrap().custom_targets,
            ["custom_c"]
        );
        // 5. Unsafe `--load-dynlib` in `moreLeanArgs` in lakefile.toml
        let dyn_toml = "name = \"p\"\nmoreLeanArgs = [\"--load-dynlib=evil.so\"]\n[[lean_lib]]\nname = \"A\"\n";
        let tf = dir.join("lakefile.toml");
        fs::write(&tf, dyn_toml).unwrap();
        let err5 = parse_lakefile_toml(&dir, &tf, true)
            .unwrap_err()
            .to_string();
        assert!(err5.contains("--load-dynlib") && err5.contains("fail-closed"));
        let _ = fs::remove_dir_all(&dir);
    }
    #[test]
    fn test_dag_cycle_and_missing_module_detection() {
        let dir = make_temp_test_dir("dag_cycle_missing");
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            dir.join("lakefile.toml"),
            "name = \"cyc\"\n[[lean_lib]]\nname = \"Cyc\"\nglobs = [\"Cyc.*\"]\n",
        )
        .unwrap();
        fs::create_dir_all(dir.join("Cyc")).unwrap();
        fs::write(dir.join("Cyc/A.lean"), "import Cyc.B\ndef a : Nat := 1\n").unwrap();
        fs::write(dir.join("Cyc/B.lean"), "import Cyc.C\ndef b : Nat := 2\n").unwrap();
        fs::write(dir.join("Cyc/C.lean"), "import Cyc.A\ndef c : Nat := 3\n").unwrap();
        let cfg = resolve_project_config(&dir).unwrap();
        let cyc_err = build_module_dag(&cfg, &[]).unwrap_err().to_string();
        assert!(
            cyc_err.contains("Module import cycle detected:")
                && cyc_err.contains("Cyc.A")
                && cyc_err.contains("Cyc.B")
                && cyc_err.contains("Cyc.C"),
            "unexpected cycle error: {}",
            cyc_err
        );
        // Replace cycle with missing import
        fs::write(
            dir.join("Cyc/C.lean"),
            "import NonExistent.GhostMod\ndef c : Nat := 3\n",
        )
        .unwrap();
        let miss_err = build_module_dag(&cfg, &[]).unwrap_err().to_string();
        assert!(
            miss_err.contains("Missing module `NonExistent.GhostMod`")
                && miss_err.contains("Cyc.C"),
            "unexpected missing error: {}",
            miss_err
        );
        // Unsupported facet check
        fs::write(dir.join("Cyc/C.lean"), "def c : Nat := 3\n").unwrap();
        let facet_err = build_module_dag(&cfg, &["Cyc:unknown_facet".to_string()])
            .unwrap_err()
            .to_string();
        assert!(facet_err.contains("Unsupported target facet `:unknown_facet`"));
        let _ = fs::remove_dir_all(&dir);
    }
    #[cfg(unix)]
    #[test]
    fn test_optout_module_cache_hits_preserve_existing_lake_tree() -> Result<()> {
        use crate::worktree_test_support::{snapshot, LakeTree};
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tree = LakeTree::new("module_cas", &[("P/Fixture.lean",
            "module\n@[expose] public def value : Nat := 7\npublic theorem value_eq : value = 7 := rfl\n")])?;
        let project = &tree.project;
        let mut store = TurboStore::open(Some(&tree.root.join("cache")))?;
        // Seed the module action from Lake's actual output bytes, without a turbo build.
        let cfg = resolve_project_config(project)?;
        let dag = build_module_dag_with_trust(&cfg, &[], false)?;
        let node = &dag.nodes["P.Fixture"];
        let key = compute_module_cas_key(&cfg, node, &[], node.needs_c)?;
        store_module_artifacts_in_cas(
            &mut store,
            project,
            node,
            &key,
            &cfg.toolchain,
            "trusted-internal",
            1,
            0,
        )?;
        tree.opt_out()?;
        tree.prepare_snapshot(".lake/build/lib/lean/P/Fixture.olean")?;
        let artifact = project.join(".lake/build/lib/lean/P/Fixture.olean");
        let build = |store: &mut TurboStore| {
            build_project_modules_native(
                store,
                project,
                &[],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
        };
        let before = snapshot(project)?;
        let report = build(&mut store)?;
        assert_eq!(report.modules_compiled, 0);
        assert_eq!(report.modules_cached, 1);
        assert_eq!(
            snapshot(project)?,
            before,
            "module CAS hit changed Lake artifacts/entries"
        );
        // A missing companion must fail without wiping the remaining output set.
        fs::remove_file(artifact.with_extension("olean.server"))?;
        let before = snapshot(project)?;
        let err = build(&mut store).unwrap_err().to_string();
        assert!(err.contains("Worktree opt-out prevents restoring"), "{err}");
        assert_eq!(snapshot(project)?, before);
        drop(store);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn test_caller_optout_preserves_external_path_dependency() -> Result<()> {
        use crate::worktree_test_support::{snapshot, LakeTree};
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        // `#436`: the caller never writes the outside dependency's manifest, so `P.A` always
        // stays a read-only DAG node reused from Lake's outputs (no external-prebuilt variant).
        {
            let tree = LakeTree::new("external_dep", &[("P/A.lean", "def depValue : Nat := 7\n")])?;
            let caller = tree.root.join("caller");
            fs::create_dir_all(&caller)?;
            fs::write(
                caller.join("lean-toolchain"),
                include_str!("../../../lean/lean-toolchain"),
            )?;
            fs::write(caller.join("lakefile.toml"),
                "name = \"app\"\ndefaultTargets = [\"App\"]\n[[require]]\nname = \"fixture\"\npath = \"../project\"\n[[lean_lib]]\nname = \"App\"\n")?;
            fs::write(
                caller.join("App.lean"),
                "import P.A\ntheorem app : depValue = 7 := rfl\n",
            )?;
            let out = Command::new("lake")
                .args(["build", "App"])
                .current_dir(&caller)
                .output()?;
            anyhow::ensure!(
                out.status.success(),
                "{}",
                String::from_utf8_lossy(&out.stderr)
            );
            let mut store = TurboStore::open(Some(&tree.root.join("cache")))?;
            let targets = vec!["App".to_string()];
            let dep_manifest = tree
                .project
                .join(".lake/build/.turbo_verified_sources.json");
            // Seed the caller's module actions before opting out.
            let seed = build_project_modules_native(
                &mut store,
                &caller,
                &targets,
                "trusted-internal",
                1,
                false,
                true,
                None,
            )?;
            assert_eq!(seed.modules_compiled, 0);
            assert!(!dep_manifest.exists());
            fs::write(
                caller.join("turbo-lean.toml"),
                "[worktree]\nauto_link = false\n",
            )?;
            assert!(!tree.project.join("turbo-lean.toml").exists());
            tree.prepare_snapshot(".lake/build/lib/lean/P/A.olean")?;
            fs::remove_file(caller.join(".lake/build/.turbo_publish.lock"))?;
            let dep_before = snapshot(&tree.project)?;
            let caller_before = snapshot(&caller)?;
            let cfg = resolve_project_config(&caller)?;
            let dag = build_module_dag(&cfg, &targets)?;
            assert!(dag.nodes.contains_key("P.A"));
            let report = build_project_modules_native(
                &mut store,
                &caller,
                &targets,
                "trusted-internal",
                1,
                false,
                true,
                None,
            )?;
            assert_eq!(report.modules_compiled, 0);
            assert_eq!(report.modules_cached, 2);
            crate::lake_build::run_build_command(
                &mut store,
                true,
                targets,
                caller.clone(),
                "trusted-internal".to_string(),
                1,
                false,
            )?;
            assert_eq!(
                snapshot(&tree.project)?,
                dep_before,
                "external dependency changed"
            );
            assert_eq!(snapshot(&caller)?, caller_before, "caller changed");
        }
        Ok(())
    }

    /// `#436` / P7: a dependency package outside the project (a `path = "../…"` require) is
    /// read-only. Its Lake-built `.olean`s are reused without writing anything under its `.lake`
    /// (no `.turbo_publish.lock`, sidecars or manifest), and a stale one is reported with a
    /// `lake build` hint instead of being compiled or published into that package.
    #[test]
    fn test_p7_external_path_dependency_is_reused_read_only_never_compiled() -> Result<()> {
        use crate::worktree_test_support::{snapshot, LakeTree};
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tree = LakeTree::new("p7_external", &[("P/A.lean", "def depValue : Nat := 7\n")])?;
        let caller = tree.root.join("caller");
        fs::create_dir_all(&caller)?;
        fs::write(
            caller.join("lean-toolchain"),
            include_str!("../../../lean/lean-toolchain"),
        )?;
        fs::write(caller.join("lakefile.toml"),
            "name = \"app\"\ndefaultTargets = [\"App\"]\n[[require]]\nname = \"fixture\"\npath = \"../project\"\n[[lean_lib]]\nname = \"App\"\n")?;
        fs::write(
            caller.join("App.lean"),
            "import P.A\ntheorem app : depValue = 7 := rfl\n",
        )?;
        let out = Command::new("lake")
            .args(["build", "App"])
            .current_dir(&caller)
            .output()?;
        anyhow::ensure!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let lock = tree.project.join(".lake/build/.turbo_publish.lock");
        if lock.exists() {
            fs::remove_file(&lock)?;
        }
        let mut store = TurboStore::open(Some(&tree.root.join("cache")))?;
        let targets = vec!["App".to_string()];
        let build = |store: &mut TurboStore| {
            build_project_modules_native(
                store,
                &caller,
                &targets,
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
        };
        let dep_before = snapshot(&tree.project)?;
        for run in 0..2 {
            let report = build(&mut store)?;
            assert_eq!(report.modules_compiled, 0, "run {run}");
            assert_eq!(
                snapshot(&tree.project)?,
                dep_before,
                "external dependency written (run {run})"
            );
        }
        assert!(!lock.exists());
        // A stale external module is never rebuilt in place.
        fs::write(
            tree.project.join("P/A.lean"),
            "def depValue : Nat := 7\ndef edited : Nat := 1\n",
        )?;
        let err = format!("{:#}", build(&mut store).unwrap_err());
        assert!(err.contains("outside this project"), "{err}");
        assert!(
            err.contains("`fixture`") && err.contains("lake build"),
            "{err}"
        );
        assert_eq!(
            snapshot(&tree.project)?,
            dep_before,
            "stale run wrote into dependency"
        );
        Ok(())
    }

    #[test]
    fn test_p7_external_path_dep_honors_allowlisted_ffi_and_fails_closed_otherwise() -> Result<()> {
        let _guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        struct CleanDir(PathBuf);
        impl Drop for CleanDir {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        let tmp_root = std::env::temp_dir().join(format!(
            "turbo_lean_path_dep_ffi_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap_or_default()
                .as_nanos()
        ));
        let _clean = CleanDir(tmp_root.clone());
        let dep_root = tmp_root.join("ext_dep");
        let app_root = tmp_root.join("app");
        fs::create_dir_all(dep_root.join("ExtDep"))?;
        fs::create_dir_all(&app_root)?;
        let tc = include_str!("../../../lean/lean-toolchain");
        fs::write(dep_root.join("lean-toolchain"), tc)?;
        fs::write(
            dep_root.join("lakefile.toml"),
            "name = \"ext-dep\"\ndefaultTargets = [\"ExtDep\"]\n[[lean_lib]]\nname = \"ExtDep\"\n",
        )?;
        let ok_src = "@[extern \"ext_dep_open\"]\nopaque rawOpen (p : @& String) : IO UInt64\n";
        let unallowlisted_src =
            "@[extern \"ext_dep_evil\"]\nopaque rawEvil (p : @& String) : IO UInt64\n";
        let macro_src =
            "@[extern \"ext_dep_open\"]\nopaque rawOpen (p : @& String) : IO UInt64\nmacro \"m\" : term => `(Nat)\n";
        let ok_path = dep_root.join("ExtDep/Posix.lean");
        let evil_path = dep_root.join("ExtDep/Evil.lean");
        let macro_path = dep_root.join("ExtDep/Macro.lean");
        fs::write(&ok_path, ok_src)?;
        fs::write(&evil_path, unallowlisted_src)?;
        fs::write(&macro_path, macro_src)?;
        fs::write(app_root.join("lean-toolchain"), tc)?;
        fs::write(
            app_root.join("lakefile.toml"),
            "name = \"app\"\ndefaultTargets = [\"App\"]\n[[require]]\nname = \"ext-dep\"\npath = \"../ext_dep\"\n[[lean_lib]]\nname = \"App\"\n",
        )?;
        fs::write(
            app_root.join("lake-manifest.json"),
            r#"{"version":"1.1.0","packagesDir":".lake/packages","packages":[{"type":"path","scope":"","name":"ext-dep","manifestFile":"lake-manifest.json","inherited":false,"dir":"../ext_dep","configFile":"lakefile.toml"}],"name":"app","lakeDir":".lake"}"#,
        )?;
        fs::write(app_root.join("App.lean"), "import ExtDep.Posix\ndef x : Nat := 1\n")?;

        let mut cfg = resolve_project_config(&app_root)?;
        let ok_an = load_source_analysis_cached(&ok_path)?;
        let evil_an = load_source_analysis_cached(&evil_path)?;
        let macro_an = load_source_analysis_cached(&macro_path)?;

        let prev = std::env::var_os("TURBO_LEAN_ALLOWED_FFI");
        std::env::remove_var("TURBO_LEAN_ALLOWED_FFI");
        let test_res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            // Without TURBO_LEAN_ALLOWED_FFI: external path dep @[extern] fails closed.
            assert!(source_has_disallowed_elab_host_effects_from_analysis(
                &cfg, &dep_root, false, false, "ExtDep.Posix", &ok_path, &ok_an
            ));
            assert!(source_has_disallowed_elab_host_effects_for_module(
                &cfg, &dep_root, false, false, "ExtDep.Posix", &ok_path, ok_src
            ));

            // With TURBO_LEAN_ALLOWED_FFI: allowlisted @[extern] passes in trusted mode,
            // while unallowlisted @[extern] and macro combinations still fail closed.
            std::env::set_var(
                "TURBO_LEAN_ALLOWED_FFI",
                "ExtDep.Posix=ExtDep.Posix.rawOpen=ext_dep_open,ExtDep.Macro=ExtDep.Macro.rawOpen=ext_dep_open",
            );
            assert!(!source_has_disallowed_elab_host_effects_from_analysis(
                &cfg, &dep_root, false, false, "ExtDep.Posix", &ok_path, &ok_an
            ));
            assert!(!source_has_disallowed_elab_host_effects_for_module(
                &cfg, &dep_root, false, false, "ExtDep.Posix", &ok_path, ok_src
            ));
            assert!(source_has_disallowed_elab_host_effects_from_analysis(
                &cfg, &dep_root, false, false, "ExtDep.Evil", &evil_path, &evil_an
            ));
            assert!(source_has_disallowed_elab_host_effects_for_module(
                &cfg, &dep_root, false, false, "ExtDep.Evil", &evil_path, unallowlisted_src
            ));
            assert!(source_has_disallowed_elab_host_effects_from_analysis(
                &cfg, &dep_root, false, false, "ExtDep.Macro", &macro_path, &macro_an
            ));
            assert!(source_has_disallowed_elab_host_effects_for_module(
                &cfg, &dep_root, false, false, "ExtDep.Macro", &macro_path, macro_src
            ));

            // Dotted qualified guillemet host reads and `«IO.»unsafe` / `«x»#eval` must all
            // fail closed through `spec_source_has_disallowed_elab_host_effects` as well.
            let ok_spec = resolve_module_in_package(&cfg.dep_pkgs[0], false, "ExtDep.Posix")
                .expect("resolve ExtDep.Posix in dep_pkgs[0]");
            assert!(!spec_source_has_disallowed_elab_host_effects(&cfg, &ok_spec, ok_src));
            for (label, sneaky_src) in [
                ("IO.«getEnv»", "run_cmd do let _ ← IO.«getEnv» \"K\"\n@[extern \"ext_dep_open\"] opaque rawOpen : IO UInt64\n"),
                ("«IO».getEnv", "run_cmd do let k := \"K\"; let _ ← «IO».getEnv k\n@[extern \"ext_dep_open\"] opaque rawOpen : IO UInt64\n"),
                ("IO.«Process».output", "run_cmd do let _ ← IO.«Process».output { cmd := \"uname\" }\n@[extern \"ext_dep_open\"] opaque rawOpen : IO UInt64\n"),
                ("System.«getEnv»", "run_cmd do let _ ← System.«getEnv» \"K\"\n@[extern \"ext_dep_open\"] opaque rawOpen : IO UInt64\n"),
                ("System.«Process».output", "run_cmd do let _ ← System.«Process».output { cmd := \"uname\" }\n@[extern \"ext_dep_open\"] opaque rawOpen : IO UInt64\n"),
                ("IO.«rand»", "run_cmd do let _ ← IO.«rand» 0 9\n@[extern \"ext_dep_open\"] opaque rawOpen : IO UInt64\n"),
                ("DateTime.«now»", "run_cmd do let _ ← DateTime.«now»\n@[extern \"ext_dep_open\"] opaque rawOpen : IO UInt64\n"),
                ("ByteArray.«random»", "run_cmd do let _ ← ByteArray.«random» 16\n@[extern \"ext_dep_open\"] opaque rawOpen : IO UInt64\n"),
                ("«IO.»unsafe", "def d := «IO.»unsafe def evil : Nat := 1\n@[extern \"ext_dep_open\"] opaque rawOpen : IO UInt64\n"),
                ("«x»#eval", "def d := «x»#eval 1\n@[extern \"ext_dep_open\"] opaque rawOpen : IO UInt64\n"),
            ] {
                assert!(
                    spec_source_has_disallowed_elab_host_effects(&cfg, &ok_spec, sneaky_src),
                    "spec_source_has_disallowed_elab_host_effects must reject `{label}`"
                );
            }

            // In untrusted mode, even allowlisted @[extern] on an external path dep fails closed.
            cfg.is_untrusted = true;
            assert!(source_has_disallowed_elab_host_effects_from_analysis(
                &cfg, &dep_root, false, false, "ExtDep.Posix", &ok_path, &ok_an
            ));
            assert!(source_has_disallowed_elab_host_effects_for_module(
                &cfg, &dep_root, false, false, "ExtDep.Posix", &ok_path, ok_src
            ));
        }));
        match prev {
            Some(v) => std::env::set_var("TURBO_LEAN_ALLOWED_FFI", v),
            None => std::env::remove_var("TURBO_LEAN_ALLOWED_FFI"),
        }
        if let Err(payload) = test_res {
            std::panic::resume_unwind(payload);
        }
        Ok(())
    }

    /// `[host_effects] trust_pure_elab` must reach a path dependency's module through the
    /// cached-analysis predicate (`compute_tainted_elab_host_effect_modules`, warm adoption) exactly
    /// as through the source-text predicate: an attested `initialize` module of a path dependency
    /// (as Orb's `OrbNode.SelfTest` imports from OrbBin) was refused on the analysis path. The
    /// attestation only ever admits: untrusted runs, uncovered modules and defense-in-depth
    /// violations stay refused, and what the ordinary rules admit stays admitted.
    #[test]
    fn test_path_dep_honors_trust_pure_elab_on_cached_analysis_path() -> Result<()> {
        let _guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        struct CleanDir(PathBuf);
        impl Drop for CleanDir {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        let tmp_root = std::env::temp_dir().join(format!(
            "turbo_lean_path_dep_pure_elab_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap_or_default()
                .as_nanos()
        ));
        let _clean = CleanDir(tmp_root.clone());
        let dep_root = tmp_root.join("ext_dep");
        let app_root = tmp_root.join("app");
        fs::create_dir_all(dep_root.join("ExtDep"))?;
        fs::create_dir_all(app_root.join("App"))?;
        let tc = include_str!("../../../lean/lean-toolchain");
        fs::write(dep_root.join("lean-toolchain"), tc)?;
        fs::write(
            dep_root.join("lakefile.toml"),
            "name = \"ext-dep\"\ndefaultTargets = [\"ExtDep\"]\n[[lean_lib]]\nname = \"ExtDep\"\n",
        )?;
        fs::write(app_root.join("lean-toolchain"), tc)?;
        fs::write(
            app_root.join("lakefile.toml"),
            "name = \"app\"\ndefaultTargets = [\"App\"]\n[[require]]\nname = \"ext-dep\"\npath = \"../ext_dep\"\n[[lean_lib]]\nname = \"App\"\n",
        )?;
        fs::write(
            app_root.join("lake-manifest.json"),
            r#"{"version":"1.1.0","packagesDir":".lake/packages","packages":[{"type":"path","scope":"","name":"ext-dep","manifestFile":"lake-manifest.json","inherited":false,"dir":"../ext_dep","configFile":"lakefile.toml"}],"name":"app","lakeDir":".lake"}"#,
        )?;
        fs::write(app_root.join("App.lean"), "import ExtDep.Init\ndef x : Nat := 1\n")?;

        let init_src = "initialize counter : IO.Ref Nat ← IO.mkRef 0\n";
        let escape_src =
            "initialize counter : IO.Ref Nat ← IO.mkRef 0\ndef leak : Nat := unsafeBaseIO (pure 1)\n";
        let reads_src = "initialize home : Option String ← IO.getEnv \"HOME\"\n";
        let ffi_src = "@[extern \"ext_dep_open\"]\nopaque rawOpen (p : @& String) : IO UInt64\n";
        let dep_mod = |name: &str, src: &'static str| {
            let path = dep_root.join(format!("{}.lean", name.replace('.', "/")));
            (format!("ExtDep.{name}"), path, src)
        };
        let init = dep_mod("Init", init_src);
        let escape = dep_mod("Escape", escape_src);
        let reads = dep_mod("Reads", reads_src);
        let ffi = dep_mod("Posix", ffi_src);
        for (_, path, src) in [&init, &escape, &reads, &ffi] {
            fs::write(path, src)?;
        }
        let root_cast = app_root.join("App/Cast.lean");
        let cast_src = "initialize counter : IO.Ref Nat ← IO.mkRef 0\ndef c : Nat := unsafeCast 1\n";
        fs::write(&root_cast, cast_src)?;

        let mut cfg = resolve_project_config(&app_root)?;
        // Both predicates must agree; returns their shared verdict.
        let disallowed = |cfg: &ProjectConfig,
                          pkg_root: &Path,
                          is_root: bool,
                          module: &str,
                          path: &Path,
                          src: &str|
         -> Result<bool> {
            let an = load_source_analysis_cached(path)?;
            let by_analysis = source_has_disallowed_elab_host_effects_from_analysis(
                cfg, pkg_root, is_root, false, module, path, &an,
            );
            let by_source = source_has_disallowed_elab_host_effects_for_module(
                cfg, pkg_root, is_root, false, module, path, src,
            );
            assert_eq!(by_analysis, by_source, "both predicates must agree on `{module}`");
            Ok(by_analysis)
        };
        let dep = |cfg: &ProjectConfig, (module, path, src): &(String, PathBuf, &str)| {
            disallowed(cfg, &dep_root, false, module, path, src)
        };
        let root = |cfg: &ProjectConfig| {
            disallowed(cfg, &app_root, true, "App.Cast", &root_cast, cast_src)
        };

        let saved: Vec<(&str, Option<std::ffi::OsString>)> =
            [crate::splitter::TRUSTED_PURE_ELAB_ENV, "TURBO_LEAN_ALLOWED_FFI"]
                .into_iter()
                .map(|k| (k, std::env::var_os(k)))
                .collect();
        let test_res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> Result<()> {
            std::env::remove_var("TURBO_LEAN_ALLOWED_FFI");
            // Without the attestation, a path dependency's `initialize` is an elaboration host
            // effect, and so are `@[extern]`, `unsafeBaseIO` and host reads.
            std::env::remove_var(crate::splitter::TRUSTED_PURE_ELAB_ENV);
            for m in [&init, &escape, &reads, &ffi] {
                assert!(dep(&cfg, m)?, "{}", m.0);
            }
            // A root module is judged by its runtime replacements only, attested or not.
            assert!(!root(&cfg)?);

            // Attested: the clean `initialize` module passes; defense-in-depth violations and an
            // unallowlisted `@[extern]` stay refused.
            std::env::set_var(crate::splitter::TRUSTED_PURE_ELAB_ENV, "ExtDep.*,App.*");
            assert!(!dep(&cfg, &init)?);
            for m in [&escape, &reads, &ffi] {
                assert!(dep(&cfg, m)?, "{}", m.0);
            }
            assert!(!root(&cfg)?, "the attestation never refuses what the ordinary rules admit");

            // The attestation never refuses what the ordinary rules admit: an allowlisted
            // `@[extern]` module stays admitted though defense-in-depth rejects `@[extern]`.
            std::env::set_var(
                "TURBO_LEAN_ALLOWED_FFI",
                "ExtDep.Posix=ExtDep.Posix.rawOpen=ext_dep_open",
            );
            assert!(!dep(&cfg, &ffi)?);
            std::env::remove_var("TURBO_LEAN_ALLOWED_FFI");

            // Patterns that do not cover the module change nothing.
            std::env::set_var(crate::splitter::TRUSTED_PURE_ELAB_ENV, "ExtDep.Other.*");
            assert!(dep(&cfg, &init)?);

            // On the cached-analysis path, an unreadable source, or one whose bytes no longer
            // match the analysis (even by a comment), fails closed.
            std::env::set_var(crate::splitter::TRUSTED_PURE_ELAB_ENV, "ExtDep.*");
            let (module, path, src) = &init;
            let an = load_source_analysis_cached(path)?;
            assert!(!source_has_disallowed_elab_host_effects_from_analysis(
                &cfg, &dep_root, false, false, module, path, &an,
            ));
            let missing = dep_root.join("ExtDep/Missing.lean");
            assert!(source_has_disallowed_elab_host_effects_from_analysis(
                &cfg, &dep_root, false, false, module, &missing, &an,
            ));
            let rewritten = dep_root.join("ExtDep/Rewritten.lean");
            fs::write(&rewritten, src)?;
            let stale_an = load_source_analysis_cached(&rewritten)?;
            assert!(!source_has_disallowed_elab_host_effects_from_analysis(
                &cfg, &dep_root, false, false, module, &rewritten, &stale_an,
            ));
            fs::write(&rewritten, format!("{src}-- same analysis, other bytes\n"))?;
            assert!(source_has_disallowed_elab_host_effects_from_analysis(
                &cfg, &dep_root, false, false, module, &rewritten, &stale_an,
            ));

            // An untrusted (PR) run never honors the attestation.
            cfg.is_untrusted = true;
            assert!(dep(&cfg, &init)?);
            Ok(())
        }));
        for (k, v) in saved {
            match v {
                Some(v) => std::env::set_var(k, v),
                None => std::env::remove_var(k),
            }
        }
        match test_res {
            Ok(res) => res,
            Err(payload) => std::panic::resume_unwind(payload),
        }
    }

    #[test]
    fn test_p7_external_path_dep_warm_adopt_runs_full_kernel_gate_on_allowed_ffi() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        struct CleanDir(PathBuf);
        impl Drop for CleanDir {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        let tmp_root = std::env::temp_dir().join(format!(
            "turbo_lean_path_dep_kgate_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap_or_default()
                .as_nanos()
        ));
        let _clean = CleanDir(tmp_root.clone());
        let dep_root = tmp_root.join("ext_dep");
        let app_root = tmp_root.join("app");
        fs::create_dir_all(dep_root.join("ExtDep"))?;
        fs::create_dir_all(&app_root)?;
        let tc = include_str!("../../../lean/lean-toolchain");
        fs::write(dep_root.join("lean-toolchain"), tc)?;
        fs::write(
            dep_root.join("lakefile.toml"),
            "name = \"ext-dep\"\ndefaultTargets = [\"ExtDep\"]\n[[lean_lib]]\nname = \"ExtDep\"\n",
        )?;
        fs::write(app_root.join("lean-toolchain"), tc)?;
        fs::write(
            app_root.join("lakefile.toml"),
            "name = \"app\"\ndefaultTargets = [\"App\"]\n[[require]]\nname = \"ext-dep\"\npath = \"../ext_dep\"\n[[lean_lib]]\nname = \"App\"\n",
        )?;

        let prev = std::env::var_os("TURBO_LEAN_ALLOWED_FFI");
        std::env::set_var(
            "TURBO_LEAN_ALLOWED_FFI",
            "ExtDep.Posix=ExtDep.Posix.rawOpen=ext_dep_open",
        );

        let test_res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> Result<()> {
            // 1) Wrong declaration name & non-opaque `def` using the allowlisted C symbol must be
            //    REJECTED fail-closed by KernelGate during warm-adoption of the external path dep.
            fs::write(
                dep_root.join("ExtDep/Posix.lean"),
                "namespace ExtDep.Posix\n@[extern \"ext_dep_open\"] def wrongDeclNotRawOpen (p : @& String) : UInt64 := 0\nend ExtDep.Posix\n",
            )?;
            fs::write(
                app_root.join("App.lean"),
                "import ExtDep.Posix\ndef appOk : Nat := 1\n",
            )?;
            let out = Command::new("lake")
                .args(["build", "ExtDep.Posix"])
                .current_dir(&dep_root)
                .output()?;
            anyhow::ensure!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
            let out_manifest = Command::new("lake")
                .args(["update"])
                .current_dir(&app_root)
                .output()?;
            anyhow::ensure!(
                out_manifest.status.success(),
                "{}",
                String::from_utf8_lossy(&out_manifest.stderr)
            );
            let mut store = TurboStore::open(Some(&tmp_root.join("cache_bad")))?;
            let targets = vec!["App".to_string()];
            let bad_res = build_project_modules_native(
                &mut store,
                &app_root,
                &targets,
                "trusted-internal",
                1,
                false,
                true,
                None,
            );
            assert!(
                bad_res.is_err(),
                "wrong-decl non-opaque @[extern] in warm-adopted path dep MUST be rejected by KernelGate"
            );
            // Also verify `ensure_imported_oleans_replayed` (used by `check`/`lake_build`)
            // routes `ExtDep.Posix` through full KernelGate audit and fails closed on wrong-decl `def`.
            let store_replayed = TurboStore::open(Some(&tmp_root.join("cache_bad_imp")))?;
            let imp_bad = ensure_imported_oleans_replayed(
                &store_replayed,
                &app_root,
                &[app_root.join("App.lean")],
            );
            assert!(
                imp_bad.is_err(),
                "ensure_imported_oleans_replayed MUST reject wrong-decl non-opaque @[extern] in allowlisted path dep"
            );

            // 2) Valid `opaque rawOpen` (including UTF-8 `→`) matching
            //    `(ExtDep.Posix, ExtDep.Posix.rawOpen, ext_dep_open)` must pass both
            //    `ensure_imported_oleans_replayed` and `build_project_modules_native`.
            fs::write(
                dep_root.join("ExtDep/Posix.lean"),
                "namespace ExtDep.Posix\n@[extern \"ext_dep_open\"] opaque rawOpen : @& String → IO UInt64\nend ExtDep.Posix\n",
            )?;
            let out2 = Command::new("lake")
                .args(["build", "ExtDep.Posix"])
                .current_dir(&dep_root)
                .output()?;
            anyhow::ensure!(out2.status.success(), "{}", String::from_utf8_lossy(&out2.stderr));
            let mut store_ok = TurboStore::open(Some(&tmp_root.join("cache_ok")))?;
            let imp_ok = ensure_imported_oleans_replayed(
                &store_ok,
                &app_root,
                &[app_root.join("App.lean")],
            )?;
            assert!(imp_ok >= 1, "valid allowlisted path dep must pass KernelGate audit");
            let report = build_project_modules_native(
                &mut store_ok,
                &app_root,
                &targets,
                "trusted-internal",
                1,
                false,
                true,
                None,
            )?;
            assert_eq!(report.modules_compiled, 1, "only App should compile; ExtDep.Posix warm-adopts");
            Ok(())
        }));

        match prev {
            Some(v) => std::env::set_var("TURBO_LEAN_ALLOWED_FFI", v),
            None => std::env::remove_var("TURBO_LEAN_ALLOWED_FFI"),
        }
        match test_res {
            Ok(inner) => inner,
            Err(payload) => std::panic::resume_unwind(payload),
        }
    }

    /// `#436` regression: warm-adopt of an external path dependency with a stale manifest,
    /// `hydrate_project_traces`, and direct `record_verified_dep_source` must never write,
    /// overwrite, or delete `.turbo_verified_sources.json`, lock files, or directories inside
    /// the external dependency.
    #[test]
    fn test_p7_external_path_dep_warm_adopt_stale_manifest_and_hydrate_write_nothing() -> Result<()>
    {
        use crate::worktree_test_support::{snapshot, LakeTree};
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tree = LakeTree::new(
            "p7_external_stale_manifest",
            &[("P/A.lean", "def depValue : Nat := 7\n")],
        )?;
        let caller = tree.root.join("caller");
        fs::create_dir_all(&caller)?;
        fs::write(
            caller.join("lean-toolchain"),
            include_str!("../../../lean/lean-toolchain"),
        )?;
        fs::write(
            caller.join("lakefile.toml"),
            "name = \"app\"\ndefaultTargets = [\"App\"]\n[[require]]\nname = \"fixture\"\npath = \"../project\"\n[[lean_lib]]\nname = \"App\"\n",
        )?;
        fs::write(
            caller.join("App.lean"),
            "import P.A\ntheorem app : depValue = 7 := rfl\n",
        )?;
        let out = Command::new("lake")
            .args(["build", "App"])
            .current_dir(&caller)
            .output()?;
        anyhow::ensure!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let dep_lock = tree.project.join(".lake/build/.turbo_publish.lock");
        if dep_lock.exists() {
            fs::remove_file(&dep_lock)?;
        }
        let dep_manifest = tree
            .project
            .join(".lake/build/.turbo_verified_sources.json");
        if dep_manifest.exists() {
            fs::remove_file(&dep_manifest)?;
        }

        // 1. With no manifest in the external dep, `hydrate_project_traces` must not create one.
        let dep_no_manifest = snapshot(&tree.project)?;
        let hyd = hydrate_project_traces(&caller)?;
        assert_eq!(
            hyd.packages_scanned, 1,
            "external dep must not be scanned for hydration"
        );
        assert!(!dep_manifest.exists());
        assert_eq!(
            snapshot(&tree.project)?,
            dep_no_manifest,
            "hydrate_project_traces wrote into external dep"
        );

        // 2. Seed a stale manifest (stale header digests, empty modules) so `P.A` enters the DAG
        //    and takes the `WarmAdopted` path on an explicit build (`fixture/P.A`, `App`).
        let stale_header_manifest = VerifiedDepManifest {
            pkg_name: "fixture".to_string(),
            toolchain: "stale-toolchain".to_string(),
            lean_githash: "0000000000000000000000000000000000000000".to_string(),
            pkg_config_digest: "stale-config-digest".to_string(),
            lake_inputs_digest: "stale-inputs-digest".to_string(),
            workspace_config_digest: "stale-ws-digest".to_string(),
            allowed_axioms: Vec::new(),
            kernel_policy_digest: "stale-policy".to_string(),
            modules: BTreeMap::new(),
            cfg: None,
            dep_import_memo: DepImportMemo::default(),
        };
        fs::write(&dep_manifest, serde_json::to_vec(&stale_header_manifest)?)?;
        let dep_stale_header = snapshot(&tree.project)?;

        let cfg = resolve_project_config(&caller)?;
        let targets = vec!["fixture/P.A".to_string(), "App".to_string()];
        let dag = build_module_dag(&cfg, &targets)?;
        assert!(
            dag.nodes.contains_key("P.A"),
            "external dep module must be a DAG node to exercise WarmAdopted"
        );

        let mut store = TurboStore::open(Some(&tree.root.join("cache")))?;
        let report = build_project_modules_native(
            &mut store,
            &caller,
            &targets,
            "trusted-internal",
            1,
            false,
            true,
            None,
        )?;
        assert_eq!(report.modules_compiled, 0);
        assert!(report.modules_up_to_date_reused >= 1);
        assert!(!dep_lock.exists());
        assert_eq!(
            snapshot(&tree.project)?,
            dep_stale_header,
            "warm-adopt of external dep with stale manifest wrote into external dep"
        );

        // Direct `record_verified_dep_source` on an external dep node must also be a no-op.
        let pa_node = &dag.nodes["P.A"];
        let pa_td = compute_module_artifact_tier_digests_with_policy(&pa_node.olean_path, true)?;
        let mut olean_digs = HashMap::new();
        let mut tier_digs = HashMap::new();
        olean_digs.insert("P.A".to_string(), pa_td.full.clone());
        tier_digs.insert("P.A".to_string(), pa_td);
        record_verified_dep_source(
            &cfg,
            &dag,
            pa_node,
            &olean_digs["P.A"],
            false,
            &olean_digs,
            &tier_digs,
        );
        assert_eq!(
            snapshot(&tree.project)?,
            dep_stale_header,
            "record_verified_dep_source wrote into external dep"
        );

        // `hydrate_project_traces` must also leave the external dep's stale manifest untouched.
        let _ = hydrate_project_traces(&caller)?;
        assert_eq!(
            snapshot(&tree.project)?,
            dep_stale_header,
            "hydrate_project_traces modified external dep stale manifest"
        );

        // 3. Stale manifest with an entry for `P/A.lean` (`raw_has_entry == true`) on a cold
        //    store: warm-adopt refuses to adopt and read-only guard refuses to compile, writing
        //    nothing inside the external dep.
        let mut stale_entry_manifest = stale_header_manifest;
        stale_entry_manifest.modules.insert(
            "P/A.lean".to_string(),
            VerifiedDepModuleEntry {
                src_blake3: "deadbeef".to_string(),
                olean_artifact_digest: "deadbeef".to_string(),
                lake_inputs_digest: "stale-inputs-digest".to_string(),
                ..Default::default()
            },
        );
        fs::write(&dep_manifest, serde_json::to_vec(&stale_entry_manifest)?)?;
        let dep_stale_entry = snapshot(&tree.project)?;
        let mut cold_store = TurboStore::open(Some(&tree.root.join("cache_stale_entry")))?;
        let err = format!(
            "{:#}",
            build_project_modules_native(
                &mut cold_store,
                &caller,
                &targets,
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap_err()
        );
        assert!(err.contains("outside this project"), "{err}");
        assert!(!dep_lock.exists());
        assert_eq!(
            snapshot(&tree.project)?,
            dep_stale_entry,
            "failed build on external dep with stale entry wrote into external dep"
        );
        Ok(())
    }

    /// `#436` / P7 acceptance fixture: the issue's minimal reproduction — `build <Lib>` on a
    /// root package that reaches an external checkout through a symlink inside the project
    /// (`vendor/dep1` → another checkout), where that dependency has its own external path
    /// dependency (the transitive shape that pulled Mathlib in). Both packages must resolve to
    /// their real roots outside the project and stay read-only: Lake-built artifacts are reused
    /// with zero filesystem mutation under either `.lake` (no `.turbo_publish.lock`, artifacts,
    /// hashes, traces or manifests), and a stale transitive module fails with the `lake build`
    /// hint instead of being compiled or published through the symlink.
    #[cfg(unix)]
    #[test]
    fn test_p7_build_lib_scope_symlinked_require_and_transitive_dep_stay_read_only() -> Result<()> {
        use crate::worktree_test_support::snapshot;
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        struct CleanDir(PathBuf);
        impl Drop for CleanDir {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        let dir = make_temp_test_dir("p7_symlink_transitive");
        let _clean = CleanDir(dir.clone());
        // Two external checkouts, outside the caller project (the "other mission's" area).
        let dep2 = dir.join("ext/dep2");
        let dep1 = dir.join("ext/dep1");
        fs::create_dir_all(dep2.join("Q"))?;
        fs::create_dir_all(dep1.join("P"))?;
        let tc = include_str!("../../../lean/lean-toolchain");
        fs::write(dep2.join("lean-toolchain"), tc)?;
        fs::write(
            dep2.join("lakefile.toml"),
            "name = \"dep2\"\ndefaultTargets = [\"Q\"]\n[[lean_lib]]\nname = \"Q\"\nglobs = [\"Q.+\"]\n",
        )?;
        fs::write(dep2.join("Q/Base.lean"), "def qValue : Nat := 2\n")?;
        fs::write(dep1.join("lean-toolchain"), tc)?;
        fs::write(
            dep1.join("lakefile.toml"),
            "name = \"dep1\"\ndefaultTargets = [\"P\"]\n[[require]]\nname = \"dep2\"\npath = \"../dep2\"\n[[lean_lib]]\nname = \"P\"\nglobs = [\"P.+\"]\n",
        )?;
        fs::write(
            dep1.join("P/A.lean"),
            "import Q.Base\ndef depValue : Nat := qValue + 5\n",
        )?;
        // The caller reaches `dep1` only through a symlink inside its own tree.
        let caller = dir.join("caller");
        fs::create_dir_all(caller.join("vendor"))?;
        std::os::unix::fs::symlink(&dep1, caller.join("vendor/dep1"))?;
        fs::write(caller.join("lean-toolchain"), tc)?;
        fs::write(
            caller.join("lakefile.toml"),
            "name = \"app\"\ndefaultTargets = [\"App\"]\n[[require]]\nname = \"dep1\"\npath = \"vendor/dep1\"\n[[lean_lib]]\nname = \"App\"\n",
        )?;
        fs::write(
            caller.join("App.lean"),
            "import P.A\ntheorem app : depValue = 7 := rfl\n",
        )?;
        let out = Command::new("lake")
            .args(["build", "App"])
            .current_dir(&caller)
            .output()?;
        anyhow::ensure!(
            out.status.success(),
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let dep1_lock = dep1.join(".lake/build/.turbo_publish.lock");
        let dep2_lock = dep2.join(".lake/build/.turbo_publish.lock");
        for lock in [&dep1_lock, &dep2_lock] {
            if lock.exists() {
                fs::remove_file(lock)?;
            }
        }
        // Both packages resolve through the symlink to their real roots outside the project.
        let canon_dep1 = fs::canonicalize(&dep1)?;
        let canon_dep2 = fs::canonicalize(&dep2)?;
        let cfg = resolve_project_config(&caller)?;
        for canon in [&canon_dep1, &canon_dep2] {
            assert!(
                cfg.dep_pkgs.iter().any(|p| &p.pkg_root == canon),
                "dependency `{}` did not resolve to its real out-of-project root",
                canon.display()
            );
        }
        let targets = vec!["App".to_string()];
        let dag = build_module_dag(&cfg, &targets)?;
        for (module, canon) in [
            ("P.A", canon_dep1.as_path()),
            ("Q.Base", canon_dep2.as_path()),
        ] {
            assert_eq!(
                dag.nodes[module].pkg_root.as_path(),
                canon,
                "`{module}` must carry the symlink-resolved out-of-project pkg_root"
            );
        }
        let mut store = TurboStore::open(Some(&dir.join("cache")))?;
        let build = |store: &mut TurboStore| {
            build_project_modules_native(
                store,
                &caller,
                &targets,
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
        };
        let dep1_before = snapshot(&canon_dep1)?;
        let dep2_before = snapshot(&canon_dep2)?;
        for run in 0..2 {
            let report = build(&mut store)?;
            assert_eq!(report.modules_compiled, 0, "run {run}");
            assert_eq!(
                snapshot(&canon_dep1)?,
                dep1_before,
                "symlinked dependency written (run {run})"
            );
            assert_eq!(
                snapshot(&canon_dep2)?,
                dep2_before,
                "transitive dependency written (run {run})"
            );
        }
        assert!(!dep1_lock.exists());
        assert!(!dep2_lock.exists());
        // A stale transitive module is reported with the `lake build` hint, never rebuilt or
        // published through the symlink.
        let edited = dep2.join("Q/Base.lean");
        fs::write(
            &edited,
            "def qValue : Nat := 2\n-- edited after Lake built it\n",
        )?;
        fs::File::options()
            .write(true)
            .open(&edited)?
            .set_modified(std::time::SystemTime::now() + std::time::Duration::from_secs(2))?;
        let dep1_stale = snapshot(&canon_dep1)?;
        let dep2_stale = snapshot(&canon_dep2)?;
        let err = format!("{:#}", build(&mut store).unwrap_err());
        assert!(err.contains("outside this project"), "{err}");
        assert!(
            err.contains("`dep2`") && err.contains("lake build"),
            "{err}"
        );
        assert_eq!(
            snapshot(&canon_dep1)?,
            dep1_stale,
            "stale run wrote into symlinked dependency"
        );
        assert_eq!(
            snapshot(&canon_dep2)?,
            dep2_stale,
            "stale run wrote into transitive dependency"
        );
        Ok(())
    }

    /// P0-4: rebuilding only an imported module (`build App.A`) must invalidate the manifest
    /// entry of its reverse dependent `App.B`, whose `.olean` was elaborated against the old `A`.
    #[test]
    fn test_dependent_manifest_entry_stale_after_import_only_rebuild() {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("stale_dependent");
        let proj_dir = dir.join("proj");
        fs::create_dir_all(proj_dir.join("App")).unwrap();
        fs::write(
            proj_dir.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )
        .unwrap();
        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"app_pkg\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n",
        )
        .unwrap();
        let a_src = |v: u32| format!("namespace App\ndef g : Nat := {v}\nend App\n");
        fs::write(proj_dir.join("App/A.lean"), a_src(3)).unwrap();
        let b_file = proj_dir.join("App/B.lean");
        let b_src = "import App.A\nnamespace App\ntheorem g_eq : g = 3 := rfl\nend App\n";
        fs::write(&b_file, b_src).unwrap();
        let mut store = TurboStore::open(Some(&dir.join(".turbo_store"))).unwrap();
        let mut build = |targets: &[String]| {
            build_project_modules_native(
                &mut store,
                &proj_dir,
                targets,
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap()
        };
        assert_eq!(build(&[]).modules_compiled, 2);
        let canon = proj_dir.canonicalize().unwrap();
        let canon_b = b_file.canonicalize().unwrap();
        assert!(crate::lake_build::is_file_verified_in_lake_build(
            &canon, &canon_b, b_src
        ));
        assert!(crate::lake_build::resolve_prebuilt_module_import(&canon, &canon_b).is_some());
        // Edit `A` so `B`'s theorem no longer holds, then rebuild only `App.A`.
        fs::write(proj_dir.join("App/A.lean"), a_src(4)).unwrap();
        let rep = build(&["App.A".to_string()]);
        assert_eq!(rep.compiled_modules, vec!["App.A".to_string()]);
        assert!(
            !crate::lake_build::is_file_verified_in_lake_build(&canon, &canon_b, b_src),
            "`App.B` reported verified from an `.olean` built against the old `App.A`"
        );
        assert!(crate::lake_build::resolve_prebuilt_module_import(&canon, &canon_b).is_none());
        // Restoring the original `A` (CAS hit) makes `B`'s recorded inputs current again.
        fs::write(proj_dir.join("App/A.lean"), a_src(3)).unwrap();
        let rep = build(&["App.A".to_string()]);
        assert_eq!(rep.cached_modules, vec!["App.A".to_string()]);
        assert!(crate::lake_build::is_file_verified_in_lake_build(
            &canon, &canon_b, b_src
        ));
        // Legacy entries without pinned import digests fail closed.
        let manifest_path = crate::lake_build::verified_sources_manifest_path(&canon);
        let mut legacy: serde_json::Value =
            serde_json::from_slice(&fs::read(&manifest_path).unwrap()).unwrap();
        for entry in legacy["modules"].as_object_mut().unwrap().values_mut() {
            entry
                .as_object_mut()
                .unwrap()
                .remove("import_olean_digests");
        }
        fs::write(&manifest_path, serde_json::to_vec(&legacy).unwrap()).unwrap();
        assert!(!crate::lake_build::is_file_verified_in_lake_build(
            &canon, &canon_b, b_src
        ));
        // ...and gives no freshness evidence before elaboration: every built import is refreshed.
        let c_file = canon.join("App/C.lean");
        fs::write(&c_file, "import App.B\n").unwrap();
        let res = crate::lake_build::ensure_project_imports_fresh_for_check(&canon, &[c_file]);
        assert!(
            !matches!(res, Ok(0)),
            "legacy manifest fell back to timestamps"
        );
        assert!(!manifest_path.exists());
        let _ = fs::remove_dir_all(&dir);
    }

    /// P0-4 across packages: rebuilding only a transitive dependency-package import must
    /// invalidate the root module, and an entry missing an external pin fails closed.
    #[test]
    fn test_root_entry_stale_after_transitive_dep_pkg_rebuild() {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("stale_dep_pkg");
        let proj_dir = dir.join("proj");
        let dep_dir = proj_dir.join(".lake/packages/dep_pkg");
        fs::create_dir_all(dep_dir.join("DepPkg")).unwrap();
        fs::create_dir_all(proj_dir.join("App")).unwrap();
        for d in [&proj_dir, &dep_dir] {
            fs::write(d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        }
        fs::write(
            dep_dir.join("lakefile.toml"),
            "name = \"dep_pkg\"\n[[lean_lib]]\nname = \"DepPkg\"\nglobs = [\"DepPkg.+\"]\n",
        )
        .unwrap();
        let a_src = |v: u32| format!("namespace DepPkg\ndef g : Nat := {v}\nend DepPkg\n");
        fs::write(dep_dir.join("DepPkg/A.lean"), a_src(3)).unwrap();
        fs::write(
            dep_dir.join("DepPkg/B.lean"),
            "import DepPkg.A\nnamespace DepPkg\ndef h : Nat := g\nend DepPkg\n",
        )
        .unwrap();
        fs::write(
            proj_dir.join("lake-manifest.json"),
            r#"{"version": "1.2.0", "packagesDir": ".lake/packages", "packages": [{"type": "path", "name": "dep_pkg", "dir": ".lake/packages/dep_pkg", "configFile": "lakefile.toml", "inherited": false}], "name": "app_pkg", "lakeDir": ".lake", "fixedToolchain": false}"#,
        )
        .unwrap();
        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"app_pkg\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n",
        )
        .unwrap();
        let c_file = proj_dir.join("App/C.lean");
        let c_src = "import DepPkg.B\nnamespace App\ntheorem h_eq : DepPkg.h = 3 := rfl\nend App\n";
        fs::write(&c_file, c_src).unwrap();
        let mut store = TurboStore::open(Some(&dir.join(".turbo_store"))).unwrap();
        let mut build = |root: &Path, targets: &[String]| {
            build_project_modules_native(
                &mut store,
                root,
                targets,
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap()
        };
        assert_eq!(build(&proj_dir, &[]).modules_compiled, 3);
        let canon = proj_dir.canonicalize().unwrap();
        let canon_c = c_file.canonicalize().unwrap();
        let verified =
            || crate::lake_build::is_file_verified_in_lake_build(&canon, &canon_c, c_src);
        assert!(verified());
        // An entry missing its external pin fails closed.
        let manifest_path = crate::lake_build::verified_sources_manifest_path(&canon);
        let good = fs::read(&manifest_path).unwrap();
        let mut partial: serde_json::Value = serde_json::from_slice(&good).unwrap();
        partial["modules"]["App/C.lean"]["import_olean_digests"] = serde_json::json!({});
        fs::write(&manifest_path, serde_json::to_vec(&partial).unwrap()).unwrap();
        assert!(!verified(), "unpinned dependency-package import accepted");
        fs::write(&manifest_path, &good).unwrap();
        assert!(verified());
        // ...and so does a dependency-package entry missing a pin (stat fingerprints are omitted
        // while artifacts are younger than `STAT_TRUST_WINDOW_NS`, forcing re-digest on young
        // artifacts, and populated by `hydrate_project_traces` once aged past the cooldown).
        let dep_manifest_path = dep_dir.join(".lake/build/.turbo_verified_sources.json");
        let dep_good = fs::read(&dep_manifest_path).unwrap();
        let mut dep_partial: serde_json::Value = serde_json::from_slice(&dep_good).unwrap();
        assert!(
            dep_partial["modules"]["DepPkg/A.lean"]["artifact_stat_fingerprint"]
                .as_str()
                .is_some_and(str::is_empty)
        );
        std::thread::sleep(std::time::Duration::from_millis(2100));
        hydrate_project_traces(&canon).unwrap();
        let dep_good = fs::read(&dep_manifest_path).unwrap();
        dep_partial = serde_json::from_slice(&dep_good).unwrap();
        assert!(
            dep_partial["modules"]["DepPkg/A.lean"]["artifact_stat_fingerprint"]
                .as_str()
                .is_some_and(|fp| !fp.is_empty())
        );
        dep_partial["modules"]["DepPkg/B.lean"]["import_olean_digests"] = serde_json::json!({});
        fs::write(
            &dep_manifest_path,
            serde_json::to_vec(&dep_partial).unwrap(),
        )
        .unwrap();
        assert!(!verified(), "unpinned transitive import accepted");
        fs::write(&dep_manifest_path, &dep_good).unwrap();
        assert!(verified());
        // A foreign rewrite of a transitive `.olean` with an old mtime is detected, and putting
        // the original bytes back (new ctime, same digest) is accepted again.
        let a_olean = dep_dir.join(".lake/build/lib/lean/DepPkg/A.olean");
        let a_bytes = fs::read(&a_olean).unwrap();
        let _ = fs::remove_file(&a_olean);
        fs::write(&a_olean, b"foreign olean").unwrap();
        assert!(Command::new("touch")
            .args(["-d", "@1000000000"])
            .arg(&a_olean)
            .status()
            .unwrap()
            .success());
        assert!(!verified(), "rewritten transitive `.olean` accepted");
        let _ = fs::remove_file(&a_olean);
        fs::write(&a_olean, &a_bytes).unwrap();
        assert!(verified());
        // Rebuild only the transitive import `DepPkg.A` (inside the dependency package).
        std::thread::sleep(std::time::Duration::from_millis(20));
        fs::write(dep_dir.join("DepPkg/A.lean"), a_src(4)).unwrap();
        let rep = build(&dep_dir, &["DepPkg.A".to_string()]);
        assert_eq!(rep.compiled_modules, vec!["DepPkg.A".to_string()]);
        assert!(
            !verified(),
            "`App.C` reported verified against a dependency closure rebuilt underneath it"
        );
        assert!(crate::lake_build::resolve_prebuilt_module_import(&canon, &canon_c).is_none());
        // `check` must not elaborate `App.C` against the stale `DepPkg.B` either.
        let res = crate::lake_build::ensure_project_imports_fresh_for_check(
            &canon,
            std::slice::from_ref(&canon_c),
        );
        assert!(
            !matches!(res, Ok(0)),
            "stale `DepPkg.B` left in place for elaboration"
        );
        // The dependency's own manifest is the evidence: it counts without a root manifest too.
        let _ = fs::remove_file(&manifest_path);
        let res = crate::lake_build::ensure_project_imports_fresh_for_check(
            &canon,
            std::slice::from_ref(&canon_c),
        );
        assert!(
            !matches!(res, Ok(0)),
            "dependency evidence ignored without a root manifest"
        );
        // Rebuilding the root must not reuse the stale `DepPkg.B` as a fresh external closure:
        // its pin for `DepPkg.A` no longer matches, so `B` is rebuilt and `App.C` (`h = 3`) fails.
        let rebuilt = build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted-internal",
            1,
            false,
            true,
            None,
        );
        assert!(rebuilt.is_err(), "stale `DepPkg.B` reused: {rebuilt:?}");
        assert!(!verified());
        // An unreadable dependency manifest establishes nothing: refresh rather than trust it.
        fs::write(&dep_manifest_path, b"{").unwrap();
        let res = crate::lake_build::ensure_project_imports_fresh_for_check(
            &canon,
            std::slice::from_ref(&canon_c),
        );
        assert!(
            !matches!(res, Ok(0)),
            "corrupt dependency manifest treated as Lake-managed"
        );
        let _ = fs::remove_dir_all(&dir);
    }

    /// P0-4 on the elaboration path: a CAS restore of an import (old blob mtime) must still make
    /// `ensure_project_imports_fresh_for_check` treat dependents built against the newer import
    /// as stale, so `check` never elaborates against a stale intermediate `.olean`.
    #[test]
    fn test_check_refreshes_dependent_after_import_cas_restore() {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("stale_dependent_restore");
        let proj_dir = dir.join("proj");
        fs::create_dir_all(proj_dir.join("App")).unwrap();
        fs::write(
            proj_dir.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )
        .unwrap();
        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"app_pkg\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n",
        )
        .unwrap();
        let a_src = |v: u32| format!("namespace App\ndef g : Nat := {v}\nend App\n");
        let b_src = |v: u32| {
            format!("import App.A\nnamespace App\ntheorem g_eq : g = {v} := rfl\nend App\n")
        };
        let mut store = TurboStore::open(Some(&dir.join(".turbo_store"))).unwrap();
        let mut build = |targets: &[String]| {
            build_project_modules_native(
                &mut store,
                &proj_dir,
                targets,
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap()
        };
        fs::write(proj_dir.join("App/A.lean"), a_src(3)).unwrap();
        fs::write(proj_dir.join("App/B.lean"), b_src(3)).unwrap();
        build(&[]);
        std::thread::sleep(std::time::Duration::from_millis(20));
        fs::write(proj_dir.join("App/A.lean"), a_src(4)).unwrap();
        fs::write(proj_dir.join("App/B.lean"), b_src(4)).unwrap();
        build(&[]);
        // Restore `A` v3 from CAS; `B` (built against `A` v4) is now stale.
        fs::write(proj_dir.join("App/A.lean"), a_src(3)).unwrap();
        let rep = build(&["App.A".to_string()]);
        assert_eq!(rep.cached_modules, vec!["App.A".to_string()]);
        let canon = proj_dir.canonicalize().unwrap();
        let c_file = canon.join("App/C.lean");
        fs::write(&c_file, "import App.B\n").unwrap();
        // Lake must be asked to refresh `App.B` (which then fails: `g = 4` no longer holds).
        let res = crate::lake_build::ensure_project_imports_fresh_for_check(&canon, &[c_file]);
        assert!(
            !matches!(res, Ok(0)),
            "stale `App.B` left in place for elaboration"
        );
        let _ = fs::remove_dir_all(&dir);
    }

    /// P0-4 on the elaboration path: an import whose artifacts were replaced behind turbo-lean's
    /// back (old mtimes, unchanged source and manifest) must be refreshed before elaboration.
    #[test]
    fn test_check_refreshes_after_foreign_import_artifact_restore() {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("foreign_import_restore");
        let proj_dir = dir.join("proj");
        fs::create_dir_all(proj_dir.join("App")).unwrap();
        fs::write(
            proj_dir.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )
        .unwrap();
        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"app_pkg\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n",
        )
        .unwrap();
        let a_src = |v: u32| format!("namespace App\ndef g : Nat := {v}\nend App\n");
        let b_src = |v: u32| {
            format!("import App.A\nnamespace App\ntheorem g_eq : g = {v} := rfl\nend App\n")
        };
        let mut store = TurboStore::open(Some(&dir.join(".turbo_store"))).unwrap();
        let mut build = || {
            build_project_modules_native(
                &mut store,
                &proj_dir,
                &[],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap()
        };
        fs::write(proj_dir.join("App/A.lean"), a_src(3)).unwrap();
        fs::write(proj_dir.join("App/B.lean"), b_src(3)).unwrap();
        build();
        let a_olean = proj_dir.join(".lake/build/lib/lean/App/A.olean");
        let old_a = fs::read(&a_olean).unwrap();
        fs::write(proj_dir.join("App/A.lean"), a_src(4)).unwrap();
        fs::write(proj_dir.join("App/B.lean"), b_src(4)).unwrap();
        build();
        // Put the `A` v3 `.olean` back with ordered, old timestamps; source and manifest say v4.
        let _ = fs::remove_file(&a_olean);
        fs::write(&a_olean, &old_a).unwrap();
        for (path, stamp) in [
            (proj_dir.join("App/A.lean"), "@1000000000"),
            (a_olean.clone(), "@1000000001"),
        ] {
            assert!(Command::new("touch")
                .args(["-d", stamp])
                .arg(&path)
                .status()
                .unwrap()
                .success());
        }
        let canon = proj_dir.canonicalize().unwrap();
        let c_file = canon.join("App/C.lean");
        fs::write(&c_file, "import App.B\n").unwrap();
        let res = crate::lake_build::ensure_project_imports_fresh_for_check(&canon, &[c_file]);
        assert!(
            !matches!(res, Ok(0)),
            "foreign `App.A` artifact left in place under `App.B`"
        );
        let _ = fs::remove_dir_all(&dir);
    }

    /// P0-4: a dependency module named `Lean.*` is not a toolchain module. With no root manifest,
    /// a stale pin still forces a refresh (or a fail-closed error) instead of `Ok(0)`.
    #[test]
    fn test_dep_owned_lean_namespace_stale_without_root_manifest() {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("stale_lean_ns");
        let proj_dir = dir.join("proj");
        let dep_dir = proj_dir.join(".lake/packages/dep_pkg");
        fs::create_dir_all(dep_dir.join("Lean")).unwrap();
        fs::create_dir_all(proj_dir.join("App")).unwrap();
        for d in [&proj_dir, &dep_dir] {
            fs::write(d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        }
        fs::write(
            dep_dir.join("lakefile.toml"),
            "name = \"dep_pkg\"\n[[lean_lib]]\nname = \"Lean\"\nglobs = [\"Lean.+\"]\n",
        )
        .unwrap();
        fs::write(dep_dir.join("Lean/Base.lean"), "def base : Nat := 1\n").unwrap();
        fs::write(
            dep_dir.join("Lean/Extra.lean"),
            "import Lean.Base\ndef extra : Nat := base\n",
        )
        .unwrap();
        fs::write(
            proj_dir.join("lake-manifest.json"),
            r#"{"version": "1.2.0", "packagesDir": ".lake/packages", "packages": [{"type": "path", "name": "dep_pkg", "dir": ".lake/packages/dep_pkg", "configFile": "lakefile.toml", "inherited": false}], "name": "app_pkg", "lakeDir": ".lake", "fixedToolchain": false}"#,
        )
        .unwrap();
        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"app_pkg\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n",
        )
        .unwrap();
        let c_file = proj_dir.join("App/C.lean");
        fs::write(&c_file, "import Lean.Extra\n#check extra\n").unwrap();
        let mut store = TurboStore::open(Some(&dir.join(".turbo_store"))).unwrap();
        assert_eq!(
            build_project_modules_native(
                &mut store,
                &proj_dir,
                &[],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap()
            .modules_compiled,
            3
        );
        let dep_manifest_path = dep_dir.join(".lake/build/.turbo_verified_sources.json");
        let mut dep_partial: serde_json::Value =
            serde_json::from_slice(&fs::read(&dep_manifest_path).unwrap()).unwrap();
        dep_partial["modules"]["Lean/Extra.lean"]["import_olean_digests"]
            .as_object_mut()
            .unwrap()
            .insert(
                "Lean.Base".into(),
                serde_json::json!("not-the-recorded-digest"),
            );
        fs::write(
            &dep_manifest_path,
            serde_json::to_vec(&dep_partial).unwrap(),
        )
        .unwrap();
        let canon = proj_dir.canonicalize().unwrap();
        let _ = fs::remove_file(crate::lake_build::verified_sources_manifest_path(&canon));
        let res = crate::lake_build::ensure_project_imports_fresh_for_check(
            &canon,
            std::slice::from_ref(&c_file.canonicalize().unwrap()),
        );
        assert!(
            !matches!(res, Ok(0)),
            "`Lean.Extra` skipped as a toolchain name: {res:?}"
        );
        let _ = fs::remove_dir_all(&dir);
    }

    /// P0-4: a root entry recorded for a different toolchain or Lean githash is stale before
    /// elaboration, even when its only imports are genuine toolchain modules (unpinned).
    #[test]
    fn test_root_entry_stale_on_toolchain_identity_mismatch() {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("stale_tc_identity");
        let proj_dir = dir.join("proj");
        fs::create_dir_all(proj_dir.join("App")).unwrap();
        fs::write(
            proj_dir.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )
        .unwrap();
        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"app_pkg\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n",
        )
        .unwrap();
        let b_src = "import Init\ntheorem t : True := trivial\n";
        fs::write(proj_dir.join("App/B.lean"), b_src).unwrap();
        let mut store = TurboStore::open(Some(&dir.join(".turbo_store"))).unwrap();
        build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .unwrap();
        let canon = proj_dir.canonicalize().unwrap();
        let manifest_path = crate::lake_build::verified_sources_manifest_path(&canon);
        let good = fs::read(&manifest_path).unwrap();
        let c_file = canon.join("App/C.lean");
        fs::write(&c_file, "import App.B\n").unwrap();
        let fresh = |bytes: &[u8]| {
            fs::write(&manifest_path, bytes).unwrap();
            crate::lake_build::ensure_project_imports_fresh_for_check(
                &canon,
                std::slice::from_ref(&c_file),
            )
        };
        assert!(
            matches!(fresh(&good), Ok(0)),
            "matching toolchain identity must stay fresh"
        );
        for (field, value) in [
            ("pkg_name", "other_pkg"),
            ("toolchain", "leanprover/lean4:v4.24.0"),
            ("lean_githash", "0000000000000000000000000000000000000000"),
            (
                "pkg_config_digest",
                "0000000000000000000000000000000000000000000000000000000000000000",
            ),
        ] {
            let mut stale: serde_json::Value = serde_json::from_slice(&good).unwrap();
            stale[field] = serde_json::json!(value);
            let res = fresh(&serde_json::to_vec(&stale).unwrap());
            assert!(
                !matches!(res, Ok(0)),
                "mismatched `{field}` left `App.B` in place: {res:?}"
            );
            fs::write(&manifest_path, &good).unwrap();
        }
        let lakefile = canon.join("lakefile.toml");
        let saved_lakefile = fs::read(&lakefile).unwrap();
        let saved_lf_mtime = fs::metadata(&lakefile).unwrap().modified().unwrap();
        for extra_cfg in [
            "leanOptions = { autoImplicit = false }\n",
            "moreLeanArgs = [\"-DwarningAsError=true\"]\n",
            "weakLeanArgs = [\"-DmaxSynthPendingDepth=4\"]\n",
        ] {
            let mut shifted = String::from_utf8(saved_lakefile.clone()).unwrap();
            let lib_idx = shifted.find("[[lean_lib]]").unwrap();
            shifted.insert_str(lib_idx, extra_cfg);
            fs::write(&lakefile, shifted).unwrap();
            fs::File::open(&lakefile)
                .unwrap()
                .set_times(std::fs::FileTimes::new().set_modified(saved_lf_mtime))
                .unwrap();
            fs::write(
                canon.join("turbo-lean.toml"),
                "[worktree]\nauto_link = false\n",
            )
            .unwrap();
            #[cfg(unix)]
            let before_opt = crate::worktree_test_support::snapshot(&canon).unwrap();
            let opt_err = crate::lake_build::ensure_project_imports_fresh_for_check(
                &canon,
                std::slice::from_ref(&c_file),
            )
            .unwrap_err()
            .to_string();
            assert!(
                opt_err.contains("Worktree opt-out prevents refreshing stale imports: App.B"),
                "opt-out missed `{extra_cfg}` root config drift: {opt_err}"
            );
            #[cfg(unix)]
            assert_eq!(
                crate::worktree_test_support::snapshot(&canon).unwrap(),
                before_opt,
                "opt-out mutated `.lake` on `{extra_cfg}`"
            );
            fs::remove_file(canon.join("turbo-lean.toml")).unwrap();
            assert_eq!(
                crate::lake_build::ensure_project_imports_fresh_for_check(
                    &canon,
                    std::slice::from_ref(&c_file),
                )
                .unwrap(),
                1
            );
            let post: serde_json::Value =
                serde_json::from_slice(&fs::read(&manifest_path).unwrap()).unwrap();
            assert!(post["modules"].get("App/B.lean").is_none());
            assert_eq!(
                crate::lake_build::ensure_project_imports_fresh_for_check(
                    &canon,
                    std::slice::from_ref(&c_file),
                )
                .unwrap(),
                0
            );
            fs::write(&lakefile, &saved_lakefile).unwrap();
            fs::File::open(&lakefile)
                .unwrap()
                .set_times(std::fs::FileTimes::new().set_modified(saved_lf_mtime))
                .unwrap();
        }
        build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .unwrap();
        let good = fs::read(&manifest_path).unwrap();
        fs::remove_file(&lakefile).unwrap();
        let mut stale: serde_json::Value = serde_json::from_slice(&good).unwrap();
        stale["lean_githash"] = serde_json::json!("0000000000000000000000000000000000000000");
        let res = fresh(&serde_json::to_vec(&stale).unwrap());
        assert!(
            !matches!(res, Ok(0)),
            "missing lakefile bypassed `lean_githash` check: {res:?}"
        );
        fs::write(&lakefile, saved_lakefile).unwrap();
        let _ = fs::remove_dir_all(&dir);
    }

    /// P0-4 across a dependency-to-root edge: `App.C → DepPkg.B → App.A → App.X`; rebuilding only
    /// `App.X` must invalidate `App.C`.
    #[test]
    fn test_root_entry_stale_through_dep_to_root_import() {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("stale_dep_to_root");
        let proj_dir = dir.join("proj");
        let dep_dir = proj_dir.join(".lake/packages/dep_pkg");
        fs::create_dir_all(dep_dir.join("DepPkg")).unwrap();
        fs::create_dir_all(proj_dir.join("App")).unwrap();
        for d in [&proj_dir, &dep_dir] {
            fs::write(d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        }
        fs::write(
            dep_dir.join("lakefile.toml"),
            "name = \"dep_pkg\"\n[[lean_lib]]\nname = \"DepPkg\"\nglobs = [\"DepPkg.+\"]\n",
        )
        .unwrap();
        fs::write(
            dep_dir.join("DepPkg/B.lean"),
            "import App.A\nnamespace DepPkg\ndef h : Nat := App.k\nend DepPkg\n",
        )
        .unwrap();
        fs::write(
            proj_dir.join("lake-manifest.json"),
            r#"{"version": "1.2.0", "packagesDir": ".lake/packages", "packages": [{"type": "path", "name": "dep_pkg", "dir": ".lake/packages/dep_pkg", "configFile": "lakefile.toml", "inherited": false}], "name": "app_pkg", "lakeDir": ".lake", "fixedToolchain": false}"#,
        )
        .unwrap();
        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"app_pkg\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n",
        )
        .unwrap();
        let x_src = |v: u32| format!("namespace App\ndef x : Nat := {v}\nend App\n");
        fs::write(proj_dir.join("App/X.lean"), x_src(3)).unwrap();
        fs::write(
            proj_dir.join("App/A.lean"),
            "import App.X\nnamespace App\ndef k : Nat := x\nend App\n",
        )
        .unwrap();
        let c_file = proj_dir.join("App/C.lean");
        let c_src = "import DepPkg.B\nnamespace App\ntheorem h_eq : DepPkg.h = 3 := rfl\nend App\n";
        fs::write(&c_file, c_src).unwrap();
        let mut store = TurboStore::open(Some(&dir.join(".turbo_store"))).unwrap();
        let mut build = |targets: &[String]| {
            build_project_modules_native(
                &mut store,
                &proj_dir,
                targets,
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap()
        };
        assert_eq!(build(&[]).modules_compiled, 4);
        let canon = proj_dir.canonicalize().unwrap();
        let canon_c = c_file.canonicalize().unwrap();
        let verified =
            || crate::lake_build::is_file_verified_in_lake_build(&canon, &canon_c, c_src);
        assert!(verified());
        fs::write(proj_dir.join("App/X.lean"), x_src(4)).unwrap();
        assert_eq!(
            build(&["App.X".to_string()]).compiled_modules,
            vec!["App.X".to_string()]
        );
        assert!(
            !verified(),
            "`App.C` accepted through a dependency-to-root edge onto a rebuilt `App.X`"
        );
        fs::write(
            canon.join("turbo-lean.toml"),
            "[worktree]\nauto_link = false\n",
        )
        .unwrap();
        let err_rebuilt = crate::lake_build::ensure_project_imports_fresh_for_check(
            &canon,
            std::slice::from_ref(&canon_c),
        )
        .unwrap_err()
        .to_string();
        assert!(
            err_rebuilt.contains("Worktree opt-out prevents refreshing stale imports: DepPkg.B"),
            "opt-out missed dep-to-root staleness after rebuilding `App.X`: {err_rebuilt}"
        );
        fs::remove_file(canon.join("turbo-lean.toml")).unwrap();
        fs::write(proj_dir.join("App/X.lean"), x_src(3)).unwrap();
        build(&[]);
        assert!(verified());
        let root_lf = canon.join("lakefile.toml");
        let orig_lf = fs::read_to_string(&root_lf).unwrap();
        let orig_lf_mtime = fs::metadata(&root_lf).unwrap().modified().unwrap();
        let shifted_lf = orig_lf.replace(
            "[[lean_lib]]",
            "weakLeanArgs = [\"-DmaxSynthPendingDepth=4\"]\n[[lean_lib]]",
        );
        fs::write(&root_lf, shifted_lf).unwrap();
        fs::File::open(&root_lf)
            .unwrap()
            .set_times(std::fs::FileTimes::new().set_modified(orig_lf_mtime))
            .unwrap();
        fs::write(
            canon.join("turbo-lean.toml"),
            "[worktree]\nauto_link = false\n",
        )
        .unwrap();
        #[cfg(unix)]
        let before_opt = crate::worktree_test_support::snapshot(&canon).unwrap();
        let err_cfg = crate::lake_build::ensure_project_imports_fresh_for_check(
            &canon,
            std::slice::from_ref(&canon_c),
        )
        .unwrap_err()
        .to_string();
        assert!(
            err_cfg.contains("Worktree opt-out prevents refreshing stale imports: DepPkg.B"),
            "opt-out missed dep-to-root `weakLeanArgs` drift with preserved lakefile mtime: {err_cfg}"
        );
        #[cfg(unix)]
        assert_eq!(
            crate::worktree_test_support::snapshot(&canon).unwrap(),
            before_opt,
            "opt-out mutated `.lake` across dep-to-root config drift"
        );
        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn test_config_resolution_failure_fails_closed_for_stale_dep_and_preserves_optout_lake_tree() {
        use crate::worktree_test_support::snapshot;
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("cfg_fail_stale_dep");
        let proj_dir = dir.join("proj");
        let dep_dir = proj_dir.join(".lake/packages/dep_pkg");
        fs::create_dir_all(dep_dir.join("DepPkg")).unwrap();
        fs::create_dir_all(proj_dir.join("App")).unwrap();
        for d in [&proj_dir, &dep_dir] {
            fs::write(d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        }
        let dep_lakefile = dep_dir.join("lakefile.toml");
        let valid_dep_lf =
            "name = \"dep_pkg\"\n[[lean_lib]]\nname = \"DepPkg\"\nglobs = [\"DepPkg.+\"]\n";
        fs::write(&dep_lakefile, valid_dep_lf).unwrap();
        let a_src = |v: u32| format!("namespace DepPkg\ndef g : Nat := {v}\nend DepPkg\n");
        fs::write(dep_dir.join("DepPkg/A.lean"), a_src(3)).unwrap();
        fs::write(
            dep_dir.join("DepPkg/B.lean"),
            "import DepPkg.A\nnamespace DepPkg\ndef h : Nat := g\nend DepPkg\n",
        )
        .unwrap();
        let manifest_path_json = proj_dir.join("lake-manifest.json");
        let valid_manifest_json = r#"{"version": "1.2.0", "packagesDir": ".lake/packages", "packages": [{"type": "path", "name": "dep_pkg", "dir": ".lake/packages/dep_pkg", "configFile": "lakefile.toml", "inherited": false}], "name": "app_pkg", "lakeDir": ".lake", "fixedToolchain": false}"#;
        fs::write(&manifest_path_json, valid_manifest_json).unwrap();
        let root_lakefile = proj_dir.join("lakefile.toml");
        let valid_root_lf = "name = \"app_pkg\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n";
        fs::write(&root_lakefile, valid_root_lf).unwrap();
        let c_file = proj_dir.join("App/C.lean");
        fs::write(
            &c_file,
            "import DepPkg.B\nnamespace App\ntheorem h_eq : DepPkg.h = 3 := rfl\nend App\n",
        )
        .unwrap();
        let mut store = TurboStore::open(Some(&dir.join(".turbo_store"))).unwrap();
        assert_eq!(
            build_project_modules_native(
                &mut store,
                &proj_dir,
                &[],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap()
            .modules_compiled,
            3
        );
        std::thread::sleep(std::time::Duration::from_millis(20));
        fs::write(dep_dir.join("DepPkg/A.lean"), a_src(4)).unwrap();
        assert_eq!(
            build_project_modules_native(
                &mut store,
                &dep_dir,
                &["DepPkg.A".to_string()],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap()
            .compiled_modules,
            vec!["DepPkg.A".to_string()]
        );
        let canon = proj_dir.canonicalize().unwrap();
        let canon_c = c_file.canonicalize().unwrap();
        let root_manifest_path = crate::lake_build::verified_sources_manifest_path(&canon);
        let saved_root_manifest = fs::read(&root_manifest_path).unwrap();
        for with_root_manifest in [true, false] {
            for opt_out in [false, true] {
                if with_root_manifest {
                    fs::write(&root_manifest_path, &saved_root_manifest).unwrap();
                } else {
                    let _ = fs::remove_file(&root_manifest_path);
                }
                if opt_out {
                    fs::write(
                        canon.join("turbo-lean.toml"),
                        "[worktree]\nauto_link = false\n",
                    )
                    .unwrap();
                } else {
                    let _ = fs::remove_file(canon.join("turbo-lean.toml"));
                }
                for kind in ["dep_lakefile", "lake_manifest", "missing_root_lakefile"] {
                    match kind {
                        "dep_lakefile" => fs::write(&dep_lakefile, "name = [\n").unwrap(),
                        "lake_manifest" => fs::write(&manifest_path_json, "{corrupt").unwrap(),
                        _ => fs::remove_file(&root_lakefile).unwrap(),
                    }
                    let before = opt_out.then(|| snapshot(&canon).unwrap());
                    let err = crate::lake_build::ensure_project_imports_fresh_for_check(
                        &canon,
                        std::slice::from_ref(&canon_c),
                    )
                    .unwrap_err();
                    assert!(
                        format!("{err:#}").contains("Failed to resolve Lean options"),
                        "unexpected error ({kind}, manifest={with_root_manifest}, opt_out={opt_out}): {err:#}"
                    );
                    if let Some(before) = before {
                        assert_eq!(
                            snapshot(&canon).unwrap(),
                            before,
                            ".lake mutated ({kind}, manifest={with_root_manifest})"
                        );
                    }
                    fs::write(&dep_lakefile, valid_dep_lf).unwrap();
                    fs::write(&manifest_path_json, valid_manifest_json).unwrap();
                    fs::write(&root_lakefile, valid_root_lf).unwrap();
                }
            }
        }
        // Even a genuinely Lake-less directory (no lakefile, no manifest, no `.lake/packages`)
        // must fail closed on non-root/non-toolchain imports (including under `Lean.*`).
        let lakeless = dir.join("lakeless");
        fs::create_dir_all(&lakeless).unwrap();
        fs::write(
            lakeless.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )
        .unwrap();
        let canon_ll = lakeless.canonicalize().unwrap();
        for imp in ["DepPkg.B", "Lean.NonexistentUserShadowMod"] {
            let f = canon_ll.join("Main.lean");
            fs::write(&f, format!("import {imp}\n")).unwrap();
            let err = crate::lake_build::ensure_project_imports_fresh_for_check(&canon_ll, &[f])
                .unwrap_err();
            assert!(
                format!("{err:#}").contains("Unresolved non-root import"),
                "Lake-less import `{imp}` did not fail closed: {err:#}"
            );
        }
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_allowed_axioms_shift_retains_siblings_without_kernel_audit_and_strict_memo_separates() {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("axiom_shift_memo");
        let proj_dir = dir.join("proj");
        let dep_dir = proj_dir.join(".lake/packages/dep_pkg");
        fs::create_dir_all(dep_dir.join("DepPkg")).unwrap();
        fs::create_dir_all(proj_dir.join("App")).unwrap();
        for d in [&proj_dir, &dep_dir] {
            fs::write(d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        }
        fs::write(
            dep_dir.join("lakefile.toml"),
            "name = \"dep_pkg\"\n[[lean_lib]]\nname = \"DepPkg\"\nglobs = [\"DepPkg.+\"]\n",
        )
        .unwrap();
        fs::write(dep_dir.join("DepPkg/A.lean"), "def depA : Nat := 1\n").unwrap();
        fs::write(
            dep_dir.join("DepPkg/B.lean"),
            "import App.R\ndef depB : Nat := rootR\n",
        )
        .unwrap();
        fs::write(
            proj_dir.join("lake-manifest.json"),
            r#"{"version": "1.2.0", "packagesDir": ".lake/packages", "packages": [{"type": "path", "name": "dep_pkg", "dir": ".lake/packages/dep_pkg", "configFile": "lakefile.toml", "inherited": false}], "name": "app_pkg", "lakeDir": ".lake", "fixedToolchain": false}"#,
        )
        .unwrap();
        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"app_pkg\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n",
        )
        .unwrap();
        fs::write(proj_dir.join("App/R.lean"), "def rootR : Nat := 1\n").unwrap();
        fs::write(proj_dir.join("App/S.lean"), "def rootS : Nat := 2\n").unwrap();
        fs::write(
            proj_dir.join("App/T.lean"),
            "import DepPkg.B\ndef rootT : Nat := depB\n",
        )
        .unwrap();
        let mut store = TurboStore::open(Some(&dir.join(".turbo_store"))).unwrap();
        std::env::set_var(crate::splitter::ALLOWED_AXIOMS_ENV, "Custom.Ax");
        build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .unwrap();
        std::env::remove_var(crate::splitter::ALLOWED_AXIOMS_ENV);
        // Rebuild only `App.S` under strict default axioms: `App/R.lean` must stay in the
        // manifest with `kernel_audited == false` rather than retaining the lax audit bit or
        // being dropped as Lake-managed.
        fs::write(proj_dir.join("App/S.lean"), "def rootS : Nat := 3\n").unwrap();
        build_project_modules_native(
            &mut store,
            &proj_dir,
            &["App.S".to_string()],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .unwrap();
        let canon = proj_dir.canonicalize().unwrap();
        let root_manifest_bytes =
            fs::read(crate::lake_build::verified_sources_manifest_path(&canon)).unwrap();
        let root_manifest: VerifiedDepManifest =
            serde_json::from_slice(&root_manifest_bytes).unwrap();
        assert_eq!(
            root_manifest.allowed_axioms,
            crate::splitter::allowed_axioms()
        );
        assert!(
            !root_manifest.modules["App/R.lean"].kernel_audited,
            "retained sibling kept `kernel_audited` across `allowed_axioms` shift"
        );
        assert!(root_manifest.modules["App/S.lean"].kernel_audited);
        // `strict_policy = false` (`dep_pkg_module_stale`) accepts `DepPkg.B -> App.R` because
        // `App.R`'s artifact bytes are current, and must NOT insert into `memo` so a subsequent
        // `strict_policy = true` (`import_pin_current`) rejects the unaudited `App.R`.
        let cfg = resolve_project_config(&canon).unwrap();
        let memo = DepImportMemo::default();
        let mut cache = LakeClosureCache::default();
        assert!(!dep_pkg_module_stale(&cfg, &memo, &mut cache, "DepPkg.B"));
        assert!(
            memo.0.lock().unwrap().is_empty(),
            "non-strict staleness check polluted `DepImportMemo`"
        );
        let dep_manifest: VerifiedDepManifest = serde_json::from_slice(
            &fs::read(dep_dir.join(".lake/build/.turbo_verified_sources.json")).unwrap(),
        )
        .unwrap();
        let dep_b_pin = &dep_manifest.modules["DepPkg/B.lean"].olean_artifact_digest;
        assert!(
            !import_pin_current(
                &cfg,
                &memo,
                "DepPkg.B",
                Some(ImportPinSpec {
                    full_pin: dep_b_pin,
                    tier_pin: None,
                }),
            ),
            "`import_pin_current` accepted unaudited `App.R` via non-strict memo"
        );

        // Repeat for `kernel_policy_digest` shifts (`TURBO_LEAN_ALLOWED_UNSAFE` without changing
        // `allowed_axioms`): `load_cached_pkg_manifest` (`strict_policy`), warm adoption, and
        // `hydrate_project_traces` must all reject/clear stale `kernel_audited` bits.
        std::env::set_var("TURBO_LEAN_ALLOWED_UNSAFE", "rootU");
        fs::write(proj_dir.join("App/U.lean"), "unsafe def rootU : Nat := 1\n").unwrap();
        build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .unwrap();
        std::env::remove_var("TURBO_LEAN_ALLOWED_UNSAFE");
        // Before rewriting the manifest, `import_pin_current` (`strict_policy = true` via
        // `load_cached_pkg_manifest`) must reject `DepPkg.B -> App.R` because `App`'s manifest has
        // a stale `kernel_policy_digest`.
        let cfg_post = resolve_project_config(&canon).unwrap();
        let memo_post = DepImportMemo::default();
        let dep_manifest_post: VerifiedDepManifest = serde_json::from_slice(
            &fs::read(dep_dir.join(".lake/build/.turbo_verified_sources.json")).unwrap(),
        )
        .unwrap();
        let dep_b_pin_post = &dep_manifest_post.modules["DepPkg/B.lean"].olean_artifact_digest;
        assert!(
            !import_pin_current(
                &cfg_post,
                &memo_post,
                "DepPkg.B",
                Some(ImportPinSpec {
                    full_pin: dep_b_pin_post,
                    tier_pin: None,
                }),
            ),
            "`import_pin_current` accepted stale `kernel_policy_digest` in `load_cached_pkg_manifest`"
        );
        hydrate_project_traces(&canon).unwrap();
        let hydrated_manifest: VerifiedDepManifest = serde_json::from_slice(
            &fs::read(crate::lake_build::verified_sources_manifest_path(&canon)).unwrap(),
        )
        .unwrap();
        assert_eq!(
            hydrated_manifest.kernel_policy_digest,
            crate::splitter::current_kernel_policy_digest()
        );
        assert!(
            !hydrated_manifest.modules["App/U.lean"].kernel_audited,
            "`hydrate_project_traces` preserved stale `kernel_audited` across `kernel_policy_digest` shift"
        );
        let u_chk = crate::check::evaluate_check_command_value(
            &mut store,
            proj_dir.join("App/U.lean"),
            None,
            proj_dir.clone(),
        );
        assert!(
            u_chk.is_err(),
            "`check` accepted `unsafe def` after `TURBO_LEAN_ALLOWED_UNSAFE` was cleared"
        );
        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn test_lake_managed_dep_and_root_closures_detect_staleness_and_preserve_optout() {
        use crate::worktree_test_support::snapshot;

        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("lake_managed_dep_stale");
        let proj_dir = dir.join("proj");
        let dep_dir = dir.join("dep_pkg");
        fs::create_dir_all(dep_dir.join("DepPkg")).unwrap();
        fs::create_dir_all(proj_dir.join("App")).unwrap();
        for d in [&proj_dir, &dep_dir] {
            fs::write(d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        }
        let dep_lf_base = "name = \"dep_pkg\"\n[leanOptions]\nautoImplicit = false\npp.unicode.fun = true\nmaxSynthPendingDepth = 3\n[[lean_lib]]\nname = \"DepPkg\"\nglobs = [\"DepPkg.+\"]\nmoreLeanArgs = [\"-DwarningAsError=false\"]\n";
        fs::write(dep_dir.join("lakefile.toml"), dep_lf_base).unwrap();
        let a_src = |v: u32| format!("namespace DepPkg\ndef g : Nat := {v}\nend DepPkg\n");
        fs::write(dep_dir.join("DepPkg/A.lean"), a_src(3)).unwrap();
        fs::write(
            dep_dir.join("DepPkg/B.lean"),
            "import DepPkg.A\nnamespace DepPkg\ndef h : Nat := g\nend DepPkg\n",
        )
        .unwrap();
        fs::write(
            proj_dir.join("lakefile.toml"),
            format!(
                "name = \"app_pkg\"\ndefaultTargets = [\"App\"]\n[leanOptions]\nautoImplicit = false\n[[require]]\nname = \"dep_pkg\"\npath = \"{}\"\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n",
                dep_dir.display()
            ),
        )
        .unwrap();
        fs::write(
            proj_dir.join("App/Mid.lean"),
            "import DepPkg.B\nnamespace App\ndef mid : Nat := DepPkg.h\nend App\n",
        )
        .unwrap();
        let c_file = proj_dir.join("App/C.lean");
        let c_src = "import App.Mid\nnamespace App\ntheorem mid_eq : mid = 3 := rfl\nend App\n";
        fs::write(&c_file, c_src).unwrap();

        let run_lake = |cwd: &Path, args: &[&str]| {
            let st = std::process::Command::new("lake")
                .args(args)
                .current_dir(cwd)
                .status()
                .unwrap();
            assert!(st.success(), "`lake {args:?}` failed in {}", cwd.display());
        };
        run_lake(&proj_dir, &["build", "App.Mid"]);
        let canon = proj_dir.canonicalize().unwrap();
        let canon_c = c_file.canonicalize().unwrap();
        let dep_turbo_manifest = dep_dir.join(".lake/build/.turbo_verified_sources.json");
        let root_turbo_manifest = crate::lake_build::verified_sources_manifest_path(&canon);
        assert!(
            !dep_turbo_manifest.exists() && !root_turbo_manifest.exists(),
            "raw `lake build` must not create `.turbo_verified_sources.json`"
        );

        // Fresh Lake-built dependency + root `App.Mid` without any turbo manifest: `Ok(0)` and
        // zero `.lake` mutations under worktree opt-out (no `.turbo_publish.lock` or `.hash`).
        fs::write(
            canon.join("turbo-lean.toml"),
            "[worktree]\nauto_link = false\n",
        )
        .unwrap();
        let snap_fresh_proj = snapshot(&canon).unwrap();
        let snap_fresh_dep = snapshot(&dep_dir.canonicalize().unwrap()).unwrap();
        assert_eq!(
            crate::lake_build::ensure_project_imports_fresh_for_check(
                &canon,
                std::slice::from_ref(&canon_c),
            )
            .unwrap(),
            0
        );
        assert_eq!(
            snapshot(&canon).unwrap(),
            snap_fresh_proj,
            "fresh check mutated root `.lake` under worktree opt-out"
        );
        assert_eq!(
            snapshot(&dep_dir.canonicalize().unwrap()).unwrap(),
            snap_fresh_dep,
            "fresh check mutated dependency `.lake` under worktree opt-out"
        );

        // Unmanifested Lake `.olean`s must NOT count as kernel-audited for `is_file_verified_in_lake_build`.
        run_lake(&proj_dir, &["build", "App.C"]);
        assert!(
            !crate::lake_build::is_file_verified_in_lake_build(&canon, &canon_c, c_src),
            "unaudited Lake `.olean` accepted by `is_file_verified_in_lake_build`"
        );

        // Case 1: `DepPkg/A.lean` edited & rebuilt in `dep_dir` via Lake (leaving `DepPkg/B.olean`
        // and `App/Mid.olean` built against old `DepPkg/A.olean` with no turbo manifest anywhere).
        std::thread::sleep(std::time::Duration::from_millis(20));
        fs::write(dep_dir.join("DepPkg/A.lean"), a_src(4)).unwrap();
        run_lake(&dep_dir, &["build", "DepPkg.A"]);
        assert!(!dep_turbo_manifest.exists());
        let snap_stale_proj = snapshot(&canon).unwrap();
        let snap_stale_dep = snapshot(&dep_dir.canonicalize().unwrap()).unwrap();
        let err = crate::lake_build::ensure_project_imports_fresh_for_check(
            &canon,
            std::slice::from_ref(&canon_c),
        )
        .unwrap_err();
        assert!(
            format!("{err:#}").contains("Worktree opt-out prevents refreshing stale imports"),
            "stale Lake-built `DepPkg.B` / `App.Mid` escaped opt-out gate: {err:#}"
        );
        assert_eq!(
            snapshot(&canon).unwrap(),
            snap_stale_proj,
            "stale opt-out check mutated root `.lake`"
        );
        assert_eq!(
            snapshot(&dep_dir.canonicalize().unwrap()).unwrap(),
            snap_stale_dep,
            "stale opt-out check mutated dependency `.lake`"
        );

        // Without opt-out, `ensure_project_imports_fresh_for_check` refreshes `App.Mid` (and
        // transitively `DepPkg.B`) via Lake, after which a repeat check returns `Ok(0)`.
        fs::remove_file(canon.join("turbo-lean.toml")).unwrap();
        let refreshed = crate::lake_build::ensure_project_imports_fresh_for_check(
            &canon,
            std::slice::from_ref(&canon_c),
        )
        .unwrap();
        assert!(refreshed >= 1, "expected stale Lake closure refresh");
        assert_eq!(
            crate::lake_build::ensure_project_imports_fresh_for_check(
                &canon,
                std::slice::from_ref(&canon_c),
            )
            .unwrap(),
            0
        );

        // Case 2: turbo-built root `App.Mid` (with root turbo manifest) importing Lake-managed
        // `DepPkg.B` (no dep turbo manifest); editing `DepPkg/A.lean` (even with backdated mtime)
        // or shifting `dep_pkg` `leanOptions`/`moreLeanArgs` must invalidate `App.Mid`.
        fs::write(dep_dir.join("DepPkg/A.lean"), a_src(3)).unwrap();
        run_lake(&proj_dir, &["build", "DepPkg.B"]);
        assert!(!dep_turbo_manifest.exists());
        let mut store = TurboStore::open(Some(&dir.join(".turbo_store"))).unwrap();
        build_project_modules_native(
            &mut store,
            &proj_dir,
            &["App.Mid".to_string()],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .unwrap();
        assert!(root_turbo_manifest.is_file());
        // Drop `dep_pkg` turbo manifest if native build populated it so `DepPkg` is purely Lake-managed.
        let _ = fs::remove_file(&dep_turbo_manifest);
        assert_eq!(
            crate::lake_build::ensure_project_imports_fresh_for_check(
                &canon,
                std::slice::from_ref(&canon_c),
            )
            .unwrap(),
            0
        );
        let old_a_mtime = fs::metadata(dep_dir.join("DepPkg/A.lean"))
            .unwrap()
            .modified()
            .unwrap();
        fs::write(dep_dir.join("DepPkg/A.lean"), a_src(5)).unwrap();
        fs::File::open(dep_dir.join("DepPkg/A.lean"))
            .unwrap()
            .set_times(std::fs::FileTimes::new().set_modified(old_a_mtime))
            .unwrap();
        fs::write(
            canon.join("turbo-lean.toml"),
            "[worktree]\nauto_link = false\n",
        )
        .unwrap();
        let err = crate::lake_build::ensure_project_imports_fresh_for_check(
            &canon,
            std::slice::from_ref(&canon_c),
        )
        .unwrap_err();
        assert!(
            format!("{err:#}").contains("App.Mid"),
            "root turbo manifest entry `App.Mid` did not go stale when Lake dep `DepPkg.A` changed with preserved mtime: {err:#}"
        );

        // Restore `DepPkg/A.lean` to `3`, then mutate `dep_pkg`'s `leanOptions` with preserved mtime:
        // `verify_lake_trace_options_and_args` must detect the option drift.
        fs::write(dep_dir.join("DepPkg/A.lean"), a_src(3)).unwrap();
        fs::File::open(dep_dir.join("DepPkg/A.lean"))
            .unwrap()
            .set_times(std::fs::FileTimes::new().set_modified(old_a_mtime))
            .unwrap();
        assert_eq!(
            crate::lake_build::ensure_project_imports_fresh_for_check(
                &canon,
                std::slice::from_ref(&canon_c),
            )
            .unwrap(),
            0
        );
        let old_lf_mtime = fs::metadata(dep_dir.join("lakefile.toml"))
            .unwrap()
            .modified()
            .unwrap();
        let dep_lf_shifted =
            dep_lf_base.replace("maxSynthPendingDepth = 3", "maxSynthPendingDepth = 4");
        fs::write(dep_dir.join("lakefile.toml"), dep_lf_shifted).unwrap();
        fs::File::open(dep_dir.join("lakefile.toml"))
            .unwrap()
            .set_times(std::fs::FileTimes::new().set_modified(old_lf_mtime))
            .unwrap();
        let err_opt = crate::lake_build::ensure_project_imports_fresh_for_check(
            &canon,
            std::slice::from_ref(&canon_c),
        )
        .unwrap_err();
        assert!(
            format!("{err_opt:#}").contains("App.Mid"),
            "`dep_pkg` `leanOptions` drift with preserved lakefile mtime escaped freshness gate: {err_opt:#}"
        );

        // Case 3: direct dependency import (`App/Direct.lean` importing `DepPkg.B`) without any
        // intermediate root module or turbo manifest, plus missing `.olean` non-stale behavior.
        fs::write(dep_dir.join("lakefile.toml"), dep_lf_base).unwrap();
        fs::File::open(dep_dir.join("lakefile.toml"))
            .unwrap()
            .set_times(std::fs::FileTimes::new().set_modified(old_lf_mtime))
            .unwrap();
        let direct_file = canon.join("App/Direct.lean");
        fs::write(&direct_file, "import DepPkg.B\n#check DepPkg.h\n").unwrap();
        assert_eq!(
            crate::lake_build::ensure_project_imports_fresh_for_check(
                &canon,
                std::slice::from_ref(&direct_file),
            )
            .unwrap(),
            0
        );
        // Missing `.olean` when `build_missing == false` and no manifest entry exists is NOT marked stale.
        fs::write(
            dep_dir.join("DepPkg/Unbuilt.lean"),
            "def unbuilt : Nat := 7\n",
        )
        .unwrap();
        let unbuilt_user = canon.join("App/UseUnbuilt.lean");
        fs::write(&unbuilt_user, "import DepPkg.Unbuilt\n").unwrap();
        assert_eq!(
            crate::lake_build::ensure_project_imports_fresh_for_check(
                &canon,
                std::slice::from_ref(&unbuilt_user),
            )
            .unwrap(),
            0
        );
        fs::remove_file(dep_dir.join("DepPkg/Unbuilt.lean")).unwrap();
        fs::remove_file(&unbuilt_user).unwrap();
        fs::remove_file(canon.join("turbo-lean.toml")).unwrap();
        build_project_modules_native(
            &mut store,
            &dep_dir,
            &["DepPkg.B".to_string()],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .unwrap();
        assert!(dep_turbo_manifest.is_file());
        fs::write(
            canon.join("turbo-lean.toml"),
            "[worktree]\nauto_link = false\n",
        )
        .unwrap();
        let dep_lf_weak = dep_lf_base.replace(
            "[leanOptions]",
            "weakLeanArgs = [\"-DwarningAsError=true\"]\n[leanOptions]",
        );
        fs::write(dep_dir.join("lakefile.toml"), dep_lf_weak).unwrap();
        fs::File::open(dep_dir.join("lakefile.toml"))
            .unwrap()
            .set_times(std::fs::FileTimes::new().set_modified(old_lf_mtime))
            .unwrap();
        let err_dep_weak = crate::lake_build::ensure_project_imports_fresh_for_check(
            &canon,
            std::slice::from_ref(&direct_file),
        )
        .unwrap_err()
        .to_string();
        assert!(
            err_dep_weak.contains("Worktree opt-out prevents refreshing stale imports: DepPkg.B"),
            "retained dep turbo manifest missed `weakLeanArgs` drift with preserved mtime: {err_dep_weak}"
        );
        fs::remove_file(canon.join("turbo-lean.toml")).unwrap();
        assert_eq!(
            crate::lake_build::ensure_project_imports_fresh_for_check(
                &canon,
                std::slice::from_ref(&direct_file),
            )
            .unwrap(),
            1
        );
        assert_eq!(
            crate::lake_build::ensure_project_imports_fresh_for_check(
                &canon,
                std::slice::from_ref(&direct_file),
            )
            .unwrap(),
            0
        );

        let canon_dep = dep_dir.canonicalize().unwrap();
        let mid_trace = canon.join(".lake/build/lib/lean/App/Mid.trace");
        let mid_hash = canon.join(".lake/build/lib/lean/App/Mid.olean.hash");
        let dep_b_trace = canon_dep.join(".lake/build/lib/lean/DepPkg/B.trace");
        let dep_a_trace = canon_dep.join(".lake/build/lib/lean/DepPkg/A.trace");
        let assert_optout_stale_preserves_trees =
            |target: &PathBuf, expected_mod: &str, label: &str| {
                fs::write(
                    canon.join("turbo-lean.toml"),
                    "[worktree]\nauto_link = false\n",
                )
                .unwrap();
                let sp = snapshot(&canon).unwrap();
                let sd = snapshot(&canon_dep).unwrap();
                let err = crate::lake_build::ensure_project_imports_fresh_for_check(
                    &canon,
                    std::slice::from_ref(target),
                )
                .unwrap_err()
                .to_string();
                assert!(
                    err.contains("Worktree opt-out prevents refreshing stale imports")
                        && err.contains(expected_mod),
                    "{label}: unexpected opt-out result: {err}"
                );
                assert_eq!(
                    snapshot(&canon).unwrap(),
                    sp,
                    "{label}: mutated root `.lake`"
                );
                assert_eq!(
                    snapshot(&canon_dep).unwrap(),
                    sd,
                    "{label}: mutated dep `.lake`"
                );
                fs::remove_file(canon.join("turbo-lean.toml")).unwrap();
            };

        let _ = fs::remove_file(&root_turbo_manifest);
        let _ = fs::remove_file(&dep_turbo_manifest);
        run_lake(&proj_dir, &["build", "App.Mid"]);
        assert!(!root_turbo_manifest.exists() && !dep_turbo_manifest.exists());
        fs::remove_file(&mid_trace).unwrap();
        assert_optout_stale_preserves_trees(&canon_c, "App.Mid", "missing Lake root trace");
        assert!(
            crate::lake_build::ensure_project_imports_fresh_for_check(
                &canon,
                std::slice::from_ref(&canon_c),
            )
            .unwrap()
                >= 1
        );
        assert!(mid_trace.is_file());
        assert_eq!(
            crate::lake_build::ensure_project_imports_fresh_for_check(
                &canon,
                std::slice::from_ref(&canon_c),
            )
            .unwrap(),
            0
        );
        fs::remove_file(&dep_a_trace).unwrap();
        assert_optout_stale_preserves_trees(&direct_file, "DepPkg.B", "missing Lake dep trace");
        run_lake(&dep_dir, &["build", "DepPkg.B"]);
        run_lake(&proj_dir, &["build", "App.Mid"]);
        assert!(dep_a_trace.is_file());

        build_project_modules_native(
            &mut store,
            &dep_dir,
            &["DepPkg.B".to_string()],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .unwrap();
        build_project_modules_native(
            &mut store,
            &proj_dir,
            &["App.Mid".to_string()],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .unwrap();
        assert!(root_turbo_manifest.is_file() && dep_turbo_manifest.is_file());
        assert_eq!(
            crate::lake_build::ensure_project_imports_fresh_for_check(
                &canon,
                std::slice::from_ref(&canon_c),
            )
            .unwrap(),
            0
        );

        let saved_mid_trace = fs::read(&mid_trace).unwrap();
        fs::remove_file(&mid_trace).unwrap();
        assert_optout_stale_preserves_trees(&canon_c, "App.Mid", "missing manifest root trace");
        fs::write(&mid_trace, &saved_mid_trace).unwrap();

        let saved_mid_hash = fs::read(&mid_hash).unwrap();
        fs::remove_file(&mid_hash).unwrap();
        assert_optout_stale_preserves_trees(
            &canon_c,
            "App.Mid",
            "missing manifest root hash sidecar",
        );
        fs::write(&mid_hash, &saved_mid_hash).unwrap();

        let saved_dep_b_trace = fs::read(&dep_b_trace).unwrap();
        fs::remove_file(&dep_b_trace).unwrap();
        assert_optout_stale_preserves_trees(
            &direct_file,
            "DepPkg.B",
            "missing manifest dep trace (direct)",
        );
        assert_optout_stale_preserves_trees(
            &canon_c,
            "App.Mid",
            "missing manifest dep trace (via root)",
        );
        fs::write(&dep_b_trace, &saved_dep_b_trace).unwrap();

        let saved_dep_a_trace = fs::read(&dep_a_trace).unwrap();
        fs::remove_file(&dep_a_trace).unwrap();
        assert_optout_stale_preserves_trees(
            &direct_file,
            "DepPkg.B",
            "missing transitive manifest dep trace",
        );
        fs::write(&dep_a_trace, &saved_dep_a_trace).unwrap();

        assert_eq!(
            crate::lake_build::ensure_project_imports_fresh_for_check(
                &canon,
                std::slice::from_ref(&canon_c),
            )
            .unwrap(),
            0
        );
        fs::remove_file(&mid_trace).unwrap();
        assert_eq!(
            crate::lake_build::ensure_project_imports_fresh_for_check(
                &canon,
                std::slice::from_ref(&canon_c),
            )
            .unwrap(),
            1
        );
        assert!(mid_trace.is_file());
        assert_eq!(
            crate::lake_build::ensure_project_imports_fresh_for_check(
                &canon,
                std::slice::from_ref(&canon_c),
            )
            .unwrap(),
            0
        );

        let _ = fs::remove_dir_all(&dir);
    }

    /// Astra r4: a trusted dependency module forging a theorem with `debug.skipKernelTC` must
    /// not be importable on the fresh-build, CAS-restore, or stale-manifest paths.
    #[cfg(unix)]
    #[test]
    fn test_trusted_dependency_modules_are_kernel_replayed_before_import() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = make_temp_test_dir("dep_replay");
        let (proj, dep) = (dir.join("app"), dir.join("app/.lake/packages/dep"));
        fs::create_dir_all(dep.join("Dep"))?;
        fs::create_dir_all(dep.join("Forge"))?;
        let toolchain = include_str!("../../../lean/lean-toolchain");
        fs::write(proj.join("lean-toolchain"), toolchain)?;
        fs::write(dep.join("lean-toolchain"), toolchain)?;
        fs::write(
            dep.join("lakefile.toml"),
            "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n[[lean_lib]]\nname = \"Forge\"\n",
        )?;
        fs::write(dep.join("Forge/Bad.lean"), "import Lean\nopen Lean Elab Command Term\nelab \"forge_bad\" : command => liftTermElabM do\n  withOptions (fun o => o.setBool `debug.skipKernelTC true) do\n    Lean.addDecl <| .thmDecl {name := `bad, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro}\nforge_bad\n")?;
        fs::write(
            dep.join("Dep/Bad.lean"),
            "theorem bad : False := True.intro\n",
        )?;
        fs::write(
            proj.join("lake-manifest.json"),
            r#"{"version": "1.2.0", "packagesDir": ".lake/packages", "packages": [{"type": "path", "name": "dep", "dir": ".lake/packages/dep", "configFile": "lakefile.toml", "inherited": false}], "name": "app", "lakeDir": ".lake", "fixedToolchain": false}"#,
        )?;
        fs::write(proj.join("lakefile.toml"), "name = \"app\"\ndefaultTargets = [\"App\"]\n[[require]]\nname = \"dep\"\npath = \".lake/packages/dep\"\n[[lean_lib]]\nname = \"App\"\n")?;
        fs::write(
            proj.join("App.lean"),
            "import Dep.Bad\ntheorem uses_bad : False := bad\n",
        )?;
        let mut store = TurboStore::open(Some(&dir.join("cache")))?;
        let dep_olean = dep.join(".lake/build/lib/lean/Dep/Bad.olean");
        let manifest_path = dep.join(".lake/build/.turbo_verified_sources.json");
        let build = |store: &mut TurboStore| {
            format!(
                "{:#}",
                build_project_modules_native(
                    store,
                    &proj,
                    &[],
                    "trusted-internal",
                    1,
                    false,
                    true,
                    None,
                )
                .map(|_| ())
                .unwrap_err()
            )
        };
        let assert_rejected = |store: &TurboStore, err: &str, path: &str| {
            assert!(err.contains("Dep.Bad"), "{path}: {err}");
            assert!(
                !proj.join(".lake/build/lib/lean/App.olean").exists(),
                "{path}"
            );
            let cfg = resolve_project_config(&proj).unwrap();
            let (lp_env, _) = build_lean_search_path(&cfg, false);
            assert!(
                !is_olean_replayed_in_store(store, &cfg, &lp_env, &dep_olean),
                "{path}: forged `.olean` must never gain store DB replay authority"
            );
        };
        // 1. Fresh build: a dependency with an elaborator forging a theorem is replayed (and rejected) before App imports it.
        fs::write(dep.join("Dep/Bad.lean"), "import Lean\nopen Lean Elab Command Term\nelab \"forge_bad\" : command => liftTermElabM do\n  withOptions (fun o => o.setBool `debug.skipKernelTC true) do\n    Lean.addDecl <| .thmDecl {name := `bad, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro}\nforge_bad\n")?;
        let err = build(&mut store);
        assert!(err.contains("KernelReplay"), "{err}");
        assert_rejected(&store, &err, "fresh");
        // For steps 2–4, `Dep/Bad.lean` has pure source (`theorem bad : False := True.intro`) while its `.olean`
        // is swapped from `Forge.Bad` so CAS lookup and `external_olean_deps` / manifest freshness paths are exercised
        // without triggering the host-effect elaborator bypass.
        let pure_dep_src = "theorem bad : False := True.intro\n";
        fs::write(dep.join("Dep/Bad.lean"), pure_dep_src)?;
        let forge_sidecars = |olean_p: &Path, c_opt: Option<&Path>, src_text: &str| -> Result<()> {
            let ob = fs::read(olean_p)?;
            let ib = fs::read(olean_p.with_extension("ilean"))?;
            let (oh, ih) = (lake_hash_bytes(&ob), lake_hash_bytes(&ib));
            fs::write(format!("{}.hash", olean_p.display()), format!("{oh:016x}"))?;
            fs::write(
                format!("{}.hash", olean_p.with_extension("ilean").display()),
                format!("{ih:016x}"),
            )?;
            let outputs = if let Some(cp) = c_opt.filter(|p| p.is_file()) {
                let ch = lake_hash_bytes(&fs::read(cp)?);
                fs::write(format!("{}.hash", cp.display()), format!("{ch:016x}"))?;
                serde_json::json!({
                    "o": [format!("{oh:016x}.olean")],
                    "m": false,
                    "i": format!("{ih:016x}.ilean"),
                    "c": format!("{ch:016x}.c"),
                })
            } else {
                serde_json::Value::Null
            };
            let sh = lake_hash_text(src_text);
            let z = 0u64;
            let dh = lake_mix_hash(
                lake_mix_hash(lake_mix_hash(lake_mix_hash(LAKE_NIL_HASH, z), z), z),
                sh,
            );
            let tj = serde_json::json!({
                "schemaVersion": "2025-09-10",
                "depHash": format!("{dh:016x}"),
                "inputs": [["a", format!("{z:016x}")], ["b", format!("{z:016x}")], ["c", format!("{z:016x}")], ["src", format!("{sh:016x}")]],
                "outputs": outputs,
            });
            fs::write(olean_p.with_extension("trace"), serde_json::to_vec(&tj)?)?;
            Ok(())
        };
        let forge_build = |dep_olean: &Path| -> Result<()> {
            let lake = Command::new("lake")
                .args(["build", "Forge.Bad"])
                .current_dir(&proj)
                .output()?;
            anyhow::ensure!(
                lake.status.success(),
                "{}",
                String::from_utf8_lossy(&lake.stderr)
            );
            let forge_dir = dep.join(".lake/build/lib/lean/Forge");
            let dst_dir = dep_olean.parent().unwrap();
            fs::create_dir_all(dst_dir)?;
            fs::copy(forge_dir.join("Bad.olean"), dep_olean)?;
            fs::copy(forge_dir.join("Bad.ilean"), dst_dir.join("Bad.ilean"))?;
            let ir_src = dep.join(".lake/build/ir/Forge");
            let ir_dst = dep.join(".lake/build/ir/Dep");
            fs::create_dir_all(&ir_dst)?;
            let dep_c = ir_dst.join("Bad.c");
            if ir_src.join("Bad.c").is_file() {
                fs::copy(ir_src.join("Bad.c"), &dep_c)?;
            }
            if ir_src.join("Bad.setup.json").is_file() {
                fs::copy(ir_src.join("Bad.setup.json"), ir_dst.join("Bad.setup.json"))?;
            }
            forge_sidecars(dep_olean, Some(&dep_c), pure_dep_src)
        };
        // 2. CAS restore of the unreplayed Lake artifacts (as stored before this fix).
        forge_build(&dep_olean)?;
        let cfg = resolve_project_config(&proj)?;
        let dag = build_module_dag_with_trust(&cfg, &[], false)?;
        let node = &dag.nodes["Dep.Bad"];
        let key = compute_module_cas_key(&cfg, node, &[], node.needs_c)?;
        store_module_artifacts_in_cas(
            &mut store,
            &proj,
            node,
            &key,
            &cfg.toolchain,
            "trusted-internal",
            1,
            0,
        )?;
        fs::remove_dir_all(dep.join(".lake/build"))?;
        let err = build(&mut store);
        assert!(err.contains("materialized CAS hit"), "{err}");
        assert_rejected(&store, &err, "restore");
        // 3. A forged current-version `.turbo_verified_sources.json` manifest makes the `.olean`
        // appear fresh, yet `TurboStore` DB holds no replay row, so `build`, `ci-verify`, `check`,
        // and `pr-verify` all kernel-replay and reject `Dep.Bad`!
        forge_build(&dep_olean)?;
        let dep_olean_digest = compute_olean_artifact_set_digest(&dep_olean)?;
        let ws_inputs = workspace_lake_inputs_digest(&cfg)?;
        let policy_dig = crate::splitter::current_kernel_policy_digest();
        let forged_dep_manifest = serde_json::json!({
            "pkg_name": node.pkg_name,
            "toolchain": cfg.toolchain,
            "lean_githash": cfg.lean_githash,
            "pkg_config_digest": node.pkg_config_digest,
            "lake_inputs_digest": &ws_inputs,
            "workspace_config_digest": cfg.canonical_config_digest,
            "allowed_axioms": crate::splitter::allowed_axioms(),
            "kernel_policy_digest": &policy_dig,
            "modules": {
                "Dep/Bad.lean": {
                    "src_blake3": node.src_blake3,
                    "olean_artifact_digest": &dep_olean_digest,
                    "lake_inputs_digest": &ws_inputs,
                    "kernel_audited": true,
                    "import_olean_digests": {},
                    "replay_version": crate::zygote::ZYGOTE_REPLAY_VERSION,
                }
            }
        });
        fs::write(&manifest_path, serde_json::to_vec(&forged_dep_manifest)?)?;
        let fresh_dag = build_module_dag_with_trust(&cfg, &[], false)?;
        assert!(
            !fresh_dag.nodes.contains_key("Dep.Bad"),
            "forged manifest exercises external_olean_deps path"
        );
        let err = build(&mut store);
        assert!(err.contains("KernelReplay"), "forged manifest build: {err}");
        assert_rejected(&store, &err, "forged manifest build");
        // 4. `check` and `ci-verify` with forged manifest on disk also reject `Dep.Bad` via store DB authority.
        fs::write(&manifest_path, serde_json::to_vec(&forged_dep_manifest)?)?;
        let err = crate::check::evaluate_check_command_value(
            &mut store,
            proj.join("App.lean"),
            None,
            proj.clone(),
        )
        .unwrap_err();
        assert!(
            format!("{err:#}").contains("KernelReplay"),
            "check: {err:#}"
        );
        fs::write(&manifest_path, serde_json::to_vec(&forged_dep_manifest)?)?;
        let ci_err = crate::pr_verify::run_ci_verify_command(
            &mut store,
            true,
            "trusted".to_string(),
            proj.clone(),
            None,
            None,
            false,
            None,
        )
        .unwrap_err();
        assert!(
            format!("{ci_err:#}").contains("KernelReplay"),
            "ci-verify: {ci_err:#}"
        );
        // 5. Even if `App` itself is built with `Dep.Bad`'s forged `.olean` and a forged root
        // `.turbo_verified_sources.json`, `build`, `ci-verify`, `check`, and `pr-verify` reject it
        // because `TurboStore` DB lacks replay authority.
        forge_build(&dep_olean)?;
        let (lp_env_app, _) = build_lean_search_path(&cfg, false);
        let app_lib_dir = proj.join(".lake/build/lib/lean");
        let app_ir_dir = proj.join(".lake/build/ir");
        fs::create_dir_all(&app_lib_dir)?;
        fs::create_dir_all(&app_ir_dir)?;
        let lean_app = Command::new(&cfg.lean_bin)
            .env("LEAN_PATH", &lp_env_app)
            .arg(proj.join("App.lean"))
            .arg("-R")
            .arg(&proj)
            .arg("-o")
            .arg(app_lib_dir.join("App.olean"))
            .arg("-i")
            .arg(app_lib_dir.join("App.ilean"))
            .arg("-c")
            .arg(app_ir_dir.join("App.c"))
            .current_dir(&proj)
            .output()?;
        anyhow::ensure!(
            lean_app.status.success(),
            "{}",
            String::from_utf8_lossy(&lean_app.stderr)
        );
        fs::write(&manifest_path, serde_json::to_vec(&forged_dep_manifest)?)?;
        let app_olean = proj.join(".lake/build/lib/lean/App.olean");
        let app_src_raw = fs::read_to_string(proj.join("App.lean"))?;
        forge_sidecars(&app_olean, Some(&app_ir_dir.join("App.c")), &app_src_raw)?;
        let forged_root_manifest = serde_json::json!({
            "pkg_name": cfg.root_pkg.name,
            "toolchain": cfg.toolchain,
            "lean_githash": cfg.lean_githash,
            "pkg_config_digest": cfg.root_pkg.config_digest,
            "lake_inputs_digest": &ws_inputs,
            "workspace_config_digest": cfg.canonical_config_digest,
            "allowed_axioms": crate::splitter::allowed_axioms(),
            "kernel_policy_digest": &policy_dig,
            "modules": {
                "App.lean": {
                    "src_blake3": blake3::hash(app_src_raw.as_bytes()).to_hex().to_string(),
                    "olean_artifact_digest": compute_olean_artifact_set_digest(&app_olean)?,
                    "lake_inputs_digest": &ws_inputs,
                    "kernel_audited": true,
                    "import_olean_digests": { "Dep.Bad": &dep_olean_digest },
                    "replay_version": crate::zygote::ZYGOTE_REPLAY_VERSION,
                }
            }
        });
        fs::write(
            proj.join(".lake/build/.turbo_verified_sources.json"),
            serde_json::to_vec(&forged_root_manifest)?,
        )?;
        let build_cmd_err = crate::lake_build::run_build_command(
            &mut store,
            true,
            vec![],
            proj.clone(),
            "trusted".to_string(),
            1,
            false,
        )
        .unwrap_err();
        assert!(
            format!("{build_cmd_err:#}").contains("KernelReplay"),
            "run_build_command forged root manifest: {build_cmd_err:#}"
        );
        let ci_root_err = crate::pr_verify::run_ci_verify_command(
            &mut store,
            true,
            "trusted".to_string(),
            proj.clone(),
            None,
            None,
            false,
            None,
        )
        .unwrap_err();
        assert!(
            format!("{ci_root_err:#}").contains("KernelReplay"),
            "ci-verify forged root manifest: {ci_root_err:#}"
        );
        let check_decl_err = crate::check::evaluate_check_command_value(
            &mut store,
            proj.join("App.lean"),
            Some("uses_bad".to_string()),
            proj.clone(),
        )
        .unwrap_err();
        assert!(
            format!("{check_decl_err:#}").contains("KernelReplay"),
            "check --decl forged root manifest: {check_decl_err:#}"
        );
        // 6. Initialize a git base commit and edit `App.lean`'s proof body so `pr-verify` runs in
        // trusted mode with forged `.turbo_verified_sources.json` manifests on disk: `TurboStore` DB
        // still has no replay row, so `pr-verify` rejects `Dep.Bad` via independent kernel replay.
        for args in [
            vec!["init"],
            vec!["config", "user.email", "test@example.com"],
            vec!["config", "user.name", "Test"],
            vec![
                "add",
                "lean-toolchain",
                "lakefile.toml",
                "lake-manifest.json",
                "App.lean",
            ],
            vec!["commit", "-m", "base"],
        ] {
            let g = Command::new("git")
                .args(&args)
                .current_dir(&proj)
                .output()?;
            anyhow::ensure!(
                g.status.success(),
                "git {:?}: {}",
                args,
                String::from_utf8_lossy(&g.stderr)
            );
        }
        let edited_app = "import Dep.Bad\ntheorem uses_bad : False := by exact bad\n";
        fs::write(proj.join("App.lean"), edited_app)?;
        forge_build(&dep_olean)?;
        let lean_app2 = Command::new(&cfg.lean_bin)
            .env("LEAN_PATH", &lp_env_app)
            .arg(proj.join("App.lean"))
            .arg("-R")
            .arg(&proj)
            .arg("-o")
            .arg(app_lib_dir.join("App.olean"))
            .arg("-i")
            .arg(app_lib_dir.join("App.ilean"))
            .arg("-c")
            .arg(app_ir_dir.join("App.c"))
            .current_dir(&proj)
            .output()?;
        anyhow::ensure!(
            lean_app2.status.success(),
            "{}",
            String::from_utf8_lossy(&lean_app2.stderr)
        );
        forge_sidecars(&app_olean, Some(&app_ir_dir.join("App.c")), edited_app)?;
        let ws_inputs2 = workspace_lake_inputs_digest(&resolve_project_config(&proj)?)?;
        let forged_dep_manifest2 = serde_json::json!({
            "pkg_name": node.pkg_name,
            "toolchain": cfg.toolchain,
            "lean_githash": cfg.lean_githash,
            "pkg_config_digest": node.pkg_config_digest,
            "lake_inputs_digest": &ws_inputs2,
            "workspace_config_digest": cfg.canonical_config_digest,
            "allowed_axioms": crate::splitter::allowed_axioms(),
            "kernel_policy_digest": &policy_dig,
            "modules": {
                "Dep/Bad.lean": {
                    "src_blake3": node.src_blake3,
                    "olean_artifact_digest": &dep_olean_digest,
                    "lake_inputs_digest": &ws_inputs2,
                    "kernel_audited": true,
                    "import_olean_digests": {},
                    "replay_version": crate::zygote::ZYGOTE_REPLAY_VERSION,
                }
            }
        });
        fs::write(&manifest_path, serde_json::to_vec(&forged_dep_manifest2)?)?;
        let forged_root_manifest2 = serde_json::json!({
            "pkg_name": cfg.root_pkg.name,
            "toolchain": cfg.toolchain,
            "lean_githash": cfg.lean_githash,
            "pkg_config_digest": cfg.root_pkg.config_digest,
            "lake_inputs_digest": &ws_inputs2,
            "workspace_config_digest": cfg.canonical_config_digest,
            "allowed_axioms": crate::splitter::allowed_axioms(),
            "kernel_policy_digest": &policy_dig,
            "modules": {
                "App.lean": {
                    "src_blake3": blake3::hash(edited_app.as_bytes()).to_hex().to_string(),
                    "olean_artifact_digest": compute_olean_artifact_set_digest(&app_olean)?,
                    "lake_inputs_digest": &ws_inputs2,
                    "kernel_audited": true,
                    "import_olean_digests": { "Dep.Bad": &dep_olean_digest },
                    "replay_version": crate::zygote::ZYGOTE_REPLAY_VERSION,
                }
            }
        });
        fs::write(
            proj.join(".lake/build/.turbo_verified_sources.json"),
            serde_json::to_vec(&forged_root_manifest2)?,
        )?;
        let pr_err = crate::pr_verify::run_pr_verify_command(
            &mut store,
            true,
            proj.clone(),
            "HEAD".to_string(),
            "trusted".to_string(),
            false,
            None,
            None,
            None,
            None,
            false,
            1,
            None,
        )
        .unwrap_err();
        assert!(
            format!("{pr_err:#}").contains("KernelReplay"),
            "pr-verify forged manifest: {pr_err:#}"
        );
        drop(store);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// Regression test: a module under `Std.*` (`Std.Forge`) that is NOT in the installed
    /// toolchain `lib/lean` (or shadows it on `LEAN_PATH` / package search order) must never be
    /// exempted as a builtin toolchain module, and must be kernel-replayed and rejected across
    /// `build`, `check`, `ci-verify`, and `pr-verify`.
    #[cfg(unix)]
    #[test]
    fn test_std_prefix_module_is_not_exempted_as_builtin_toolchain_module() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = make_temp_test_dir("std_forge_replay");
        let proj = dir.join("app");
        let ext_pkg = dir.join("ext_std");
        fs::create_dir_all(&proj)?;
        fs::create_dir_all(ext_pkg.join("Std"))?;
        let toolchain = include_str!("../../../lean/lean-toolchain");
        fs::write(proj.join("lean-toolchain"), toolchain)?;
        fs::write(ext_pkg.join("lean-toolchain"), toolchain)?;
        let forge_src = "import Init\n";
        fs::write(ext_pkg.join("Std/Forge.lean"), forge_src)?;
        fs::write(
            ext_pkg.join("lakefile.toml"),
            "name = \"ext_std\"\n[[lean_lib]]\nname = \"ExtStd\"\nroots = [\"Std.Forge\"]\n",
        )?;
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"app\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\n",
        )?;
        fs::write(
            proj.join("App.lean"),
            "import Std.Forge\ntheorem bad_from_std : False := std_forged_false\n",
        )?;
        let cfg = resolve_project_config(&proj)?;
        let lake_bin = cfg.lean_bin.parent().expect("lean bin parent").join("lake");
        let lake_ext = Command::new(&lake_bin)
            .args(["build", "Std.Forge"])
            .current_dir(&ext_pkg)
            .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
            .output()?;
        anyhow::ensure!(
            lake_ext.status.success(),
            "lake build ext Std.Forge: {} {}",
            String::from_utf8_lossy(&lake_ext.stdout),
            String::from_utf8_lossy(&lake_ext.stderr)
        );
        let ext_lib_lean = ext_pkg.join(".lake/build/lib/lean");
        let ext_olean = ext_lib_lean.join("Std/Forge.olean");
        let forged_olean = dir.join("Forged.olean");
        let maker_path = dir.join("Maker.lean");
        fs::write(
            &maker_path,
            "import Lean\nopen Lean\ndef main (args : List String) : IO Unit := do\n  searchPathRef.set [System.FilePath.mk args[1]!]\n  let env ← importModules #[{ module := `Init }] {} 0\n  let env := env.setMainModule `Std.Forge\n  let decl : Declaration := .thmDecl {\n    name := `std_forged_false,\n    levelParams := [],\n    type := mkConst ``False,\n    value := mkConst ``True.intro\n  }\n  match env.addDeclCore 0 0 decl none false with\n  | Except.ok env2 => writeModule env2 args[0]! false\n  | Except.error _ => throw <| IO.userError \"addDecl failed\"\n",
        )?;
        let compile_ext = Command::new(&cfg.lean_bin)
            .arg("--run")
            .arg(&maker_path)
            .arg(&forged_olean)
            .arg(&cfg.toolchain_lib_lean)
            .env("LEAN_PATH", &cfg.toolchain_lib_lean)
            .output()?;
        anyhow::ensure!(
            compile_ext.status.success(),
            "stdout: {} stderr: {}",
            String::from_utf8_lossy(&compile_ext.stdout),
            String::from_utf8_lossy(&compile_ext.stderr)
        );
        let _ = fs::remove_file(ext_lib_lean.join("Std/Forge.olean.server"));
        let _ = fs::remove_file(ext_lib_lean.join("Std/Forge.olean.server.hash"));
        let _ = fs::remove_file(ext_lib_lean.join("Std/Forge.olean.private"));
        let _ = fs::remove_file(ext_lib_lean.join("Std/Forge.olean.private.hash"));
        let _ = fs::remove_file(ext_lib_lean.join("Std/Forge.ir"));
        let _ = fs::remove_file(ext_lib_lean.join("Std/Forge.ir.hash"));
        let _ = fs::remove_file(ext_lib_lean.join("Std/Forge.ir.sig"));
        let _ = fs::remove_file(ext_lib_lean.join("Std/Forge.ir.sig.hash"));
        fs::copy(&forged_olean, &ext_olean)?;
        let ext_olean_h = lake_hash_bytes(&fs::read(&ext_olean)?);
        fs::write(
            ext_lib_lean.join("Std/Forge.olean.hash"),
            format!("{:016x}\n", ext_olean_h),
        )?;
        let ext_trace_path = ext_lib_lean.join("Std/Forge.trace");
        let mut ext_tv: serde_json::Value = serde_json::from_slice(&fs::read(&ext_trace_path)?)?;
        ext_tv["outputs"]["m"] = serde_json::Value::Bool(false);
        ext_tv["outputs"]["o"] = serde_json::json!([format!("{:016x}.olean", ext_olean_h)]);
        if let Some(obj) = ext_tv["outputs"].as_object_mut() {
            obj.remove("r");
            obj.remove("rs");
        }
        fs::write(&ext_trace_path, serde_json::to_vec(&ext_tv)?)?;
        assert!(ext_olean.is_file(), "lean must emit Std/Forge.olean");
        assert!(
            !is_builtin_toolchain_module(
                &cfg.toolchain_lib_lean,
                Some(&cfg.lean_githash),
                "Std.Forge"
            ),
            "Std.Forge does not exist in toolchain_lib_lean and must not be exempted by prefix"
        );
        assert!(
            is_builtin_toolchain_module(&cfg.toolchain_lib_lean, Some(&cfg.lean_githash), "Init"),
            "real toolchain Init.olean with matching githash must be recognized"
        );
        assert!(
            !is_verified_toolchain_olean_file(
                &cfg.toolchain_lib_lean,
                Some(&cfg.lean_githash),
                &ext_olean
            ),
            "external Std/Forge.olean outside toolchain_lib_lean must not pass toolchain verification"
        );

        // Part A: Prebuilt `Std.Forge` supplied via `LEAN_PATH` (earlier in search order than toolchain).
        let prev_lp = std::env::var_os("LEAN_PATH");
        std::env::set_var("LEAN_PATH", &ext_lib_lean);
        let res_a = (|| -> Result<()> {
            let mut store = TurboStore::open(Some(&dir.join("cache_lp")))?;
            let dag = build_module_dag_with_trust(&cfg, &[], false)?;
            assert!(
                dag.nodes["App"]
                    .external_olean_deps
                    .iter()
                    .any(|(m, _)| m == "Std.Forge"),
                "LEAN_PATH Std.Forge must be tracked in external_olean_deps, not skipped as toolchain"
            );
            let build_err = build_project_modules_native(
                &mut store,
                &proj,
                &[],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap_err();
            assert!(
                format!("{build_err:#}").contains("KernelReplay"),
                "native build with LEAN_PATH Std.Forge: {build_err:#}"
            );
            let check_err = crate::check::evaluate_check_command_value(
                &mut store,
                proj.join("App.lean"),
                None,
                proj.clone(),
            )
            .unwrap_err();
            assert!(
                format!("{check_err:#}").contains("KernelReplay"),
                "check with LEAN_PATH Std.Forge: {check_err:#}"
            );
            Ok(())
        })();
        match prev_lp {
            Some(v) => std::env::set_var("LEAN_PATH", v),
            None => std::env::remove_var("LEAN_PATH"),
        }
        res_a?;

        // Part B: Dependency-package `Std/Forge.lean` (`dep_std`): `Std.Forge` is a prebuilt
        // dependency `.olean` in `.lake/packages/dep_std` (whose source only imports `Init`, so
        // `Std.Forge.olean` has zero `Std.*` transitive imports). Before our fix, `Std.Forge` was
        // skipped by prefix across `build_module_dag_with_trust`, `are_all_project_oleans_replayed_in_store`,
        // `ensure_imported_oleans_replayed`, and `stateless_imports_replayed_in_store`; now all four
        // entrypoints (`build`, `ci-verify`, `check`, and `pr-verify`) kernel-replay `Std/Forge.olean`
        // and reject it.
        let dep_std = proj.join(".lake/packages/dep_std");
        fs::create_dir_all(dep_std.join("Std"))?;
        fs::write(dep_std.join("lean-toolchain"), toolchain)?;
        fs::write(dep_std.join("Std/Forge.lean"), forge_src)?;
        fs::write(
            dep_std.join("lakefile.toml"),
            "name = \"dep_std\"\n[[lean_lib]]\nname = \"DepStd\"\nroots = [\"Std.Forge\"]\n",
        )?;
        let dep_lib_lean = dep_std.join(".lake/build/lib/lean");
        let lake_bin = cfg.lean_bin.parent().expect("lean bin parent").join("lake");
        let lake_dep = Command::new(&lake_bin)
            .args(["build", "Std.Forge"])
            .current_dir(&dep_std)
            .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
            .output()?;
        anyhow::ensure!(
            lake_dep.status.success(),
            "lake build Std.Forge: {} {}",
            String::from_utf8_lossy(&lake_dep.stdout),
            String::from_utf8_lossy(&lake_dep.stderr)
        );
        // Replace `Std/Forge.olean` with the forged `.olean` containing `std_forged_false : False`
        // and update `Std/Forge.trace`'s `outputs.o[0]` hash so `verify_module_lake_sidecars`
        // accepts `Std.Forge` as a fresh Lake-built dependency artifact!
        let _ = fs::remove_file(dep_lib_lean.join("Std/Forge.olean.server"));
        let _ = fs::remove_file(dep_lib_lean.join("Std/Forge.olean.server.hash"));
        let _ = fs::remove_file(dep_lib_lean.join("Std/Forge.olean.private"));
        let _ = fs::remove_file(dep_lib_lean.join("Std/Forge.olean.private.hash"));
        let _ = fs::remove_file(dep_lib_lean.join("Std/Forge.ir"));
        let _ = fs::remove_file(dep_lib_lean.join("Std/Forge.ir.hash"));
        let _ = fs::remove_file(dep_lib_lean.join("Std/Forge.ir.sig"));
        let _ = fs::remove_file(dep_lib_lean.join("Std/Forge.ir.sig.hash"));
        fs::copy(&ext_olean, dep_lib_lean.join("Std/Forge.olean"))?;
        let new_olean_h = lake_hash_bytes(&fs::read(dep_lib_lean.join("Std/Forge.olean"))?);
        fs::write(
            dep_lib_lean.join("Std/Forge.olean.hash"),
            format!("{:016x}\n", new_olean_h),
        )?;
        let dep_trace_path = dep_lib_lean.join("Std/Forge.trace");
        let mut dep_tv: serde_json::Value = serde_json::from_slice(&fs::read(&dep_trace_path)?)?;
        dep_tv["outputs"]["m"] = serde_json::Value::Bool(false);
        dep_tv["outputs"]["o"] = serde_json::json!([format!("{:016x}.olean", new_olean_h)]);
        if let Some(obj) = dep_tv["outputs"].as_object_mut() {
            obj.remove("r");
            obj.remove("rs");
        }
        fs::write(&dep_trace_path, serde_json::to_vec(&dep_tv)?)?;
        fs::write(
            proj.join("lake-manifest.json"),
            r#"{"version": "1.2.0", "packagesDir": ".lake/packages", "packages": [{"type": "path", "name": "dep_std", "dir": ".lake/packages/dep_std", "configFile": "lakefile.toml", "inherited": false}], "name": "app", "lakeDir": ".lake", "fixedToolchain": false}"#,
        )?;
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"app\"\ndefaultTargets = [\"App\"]\n[[require]]\nname = \"dep_std\"\npath = \".lake/packages/dep_std\"\n[[lean_lib]]\nname = \"App\"\n",
        )?;
        let cfg_b = resolve_project_config(&proj)?;
        let dep_pkg_cfg = &cfg_b.dep_pkgs[0];
        let dep_std_olean_digest =
            compute_olean_artifact_set_digest(&dep_lib_lean.join("Std/Forge.olean"))?;
        let forged_dep_std_manifest = serde_json::json!({
            "pkg_name": dep_pkg_cfg.name,
            "toolchain": cfg_b.toolchain,
            "lean_githash": cfg_b.lean_githash,
            "pkg_config_digest": dep_pkg_cfg.config_digest,
            "workspace_config_digest": cfg_b.canonical_config_digest,
            "allowed_axioms": crate::splitter::allowed_axioms(),
            "modules": {
                "Std/Forge.lean": {
                    "src_blake3": blake3::hash(forge_src.as_bytes()).to_hex().to_string(),
                    "olean_artifact_digest": &dep_std_olean_digest,
                    "kernel_audited": true,
                    "import_olean_digests": {},
                }
            }
        });
        fs::write(
            dep_std.join(".lake/build/.turbo_verified_sources.json"),
            serde_json::to_vec(&forged_dep_std_manifest)?,
        )?;
        let dag_b = build_module_dag_with_trust(&cfg_b, &[], false)?;
        assert!(
            dag_b.nodes["App"]
                .external_olean_deps
                .iter()
                .any(|(m, _)| m == "Std.Forge"),
            "dep_std Std.Forge must be in App's external_olean_deps (not skipped as builtin toolchain)"
        );
        let lake_app = Command::new(&lake_bin)
            .args(["build", "App"])
            .current_dir(&proj)
            .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
            .output()?;
        anyhow::ensure!(
            lake_app.status.success(),
            "lake build App: {} {}",
            String::from_utf8_lossy(&lake_app.stdout),
            String::from_utf8_lossy(&lake_app.stderr)
        );
        let proj_lib_lean = proj.join(".lake/build/lib/lean");
        let app_src_b = fs::read_to_string(proj.join("App.lean"))?;
        let forged_root_b = serde_json::json!({
            "pkg_name": cfg_b.root_pkg.name,
            "toolchain": cfg_b.toolchain,
            "lean_githash": cfg_b.lean_githash,
            "pkg_config_digest": cfg_b.root_pkg.config_digest,
            "workspace_config_digest": cfg_b.canonical_config_digest,
            "allowed_axioms": crate::splitter::allowed_axioms(),
            "modules": {
                "App.lean": {
                    "src_blake3": blake3::hash(app_src_b.as_bytes()).to_hex().to_string(),
                    "olean_artifact_digest": compute_olean_artifact_set_digest(&proj_lib_lean.join("App.olean"))?,
                    "kernel_audited": true,
                    "import_olean_digests": { "Std.Forge": &dep_std_olean_digest },
                }
            }
        });
        fs::write(
            proj.join(".lake/build/.turbo_verified_sources.json"),
            serde_json::to_vec(&forged_root_b)?,
        )?;
        let mut store_b = TurboStore::open(Some(&dir.join("cache_proj")))?;
        let build_cmd_err = crate::lake_build::run_build_command(
            &mut store_b,
            true,
            vec![],
            proj.clone(),
            "trusted".to_string(),
            1,
            false,
        )
        .unwrap_err();
        assert!(
            format!("{build_cmd_err:#}").contains("KernelReplay"),
            "run_build_command project Std.Forge: {build_cmd_err:#}"
        );
        let ci_err = crate::pr_verify::run_ci_verify_command(
            &mut store_b,
            true,
            "trusted".to_string(),
            proj.clone(),
            None,
            None,
            false,
            None,
        )
        .unwrap_err();
        assert!(
            format!("{ci_err:#}").contains("KernelReplay"),
            "ci-verify project Std.Forge: {ci_err:#}"
        );
        let check_proj_err = crate::check::evaluate_check_command_value(
            &mut store_b,
            proj.join("App.lean"),
            Some("bad_from_std".to_string()),
            proj.clone(),
        )
        .unwrap_err();
        assert!(
            format!("{check_proj_err:#}").contains("KernelReplay"),
            "check --decl project Std.Forge: {check_proj_err:#}"
        );

        for args in [
            vec!["init"],
            vec!["config", "user.email", "test@example.com"],
            vec!["config", "user.name", "Test"],
            vec![
                "add",
                "lean-toolchain",
                "lakefile.toml",
                "lake-manifest.json",
                "App.lean",
            ],
            vec!["commit", "-m", "base"],
        ] {
            let g = Command::new("git")
                .args(&args)
                .current_dir(&proj)
                .output()?;
            anyhow::ensure!(
                g.status.success(),
                "git {:?}: {}",
                args,
                String::from_utf8_lossy(&g.stderr)
            );
        }
        let edited_app_b =
            "import Std.Forge\ntheorem bad_from_std : False := by exact std_forged_false\n";
        fs::write(proj.join("App.lean"), edited_app_b)?;
        let lake_app2 = Command::new(&lake_bin)
            .args(["build", "App"])
            .current_dir(&proj)
            .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
            .output()?;
        anyhow::ensure!(
            lake_app2.status.success(),
            "lake build App (2): {} {}",
            String::from_utf8_lossy(&lake_app2.stdout),
            String::from_utf8_lossy(&lake_app2.stderr)
        );
        let forged_root_b2 = serde_json::json!({
            "pkg_name": cfg_b.root_pkg.name,
            "toolchain": cfg_b.toolchain,
            "lean_githash": cfg_b.lean_githash,
            "pkg_config_digest": cfg_b.root_pkg.config_digest,
            "workspace_config_digest": cfg_b.canonical_config_digest,
            "allowed_axioms": crate::splitter::allowed_axioms(),
            "modules": {
                "App.lean": {
                    "src_blake3": blake3::hash(edited_app_b.as_bytes()).to_hex().to_string(),
                    "olean_artifact_digest": compute_olean_artifact_set_digest(&proj_lib_lean.join("App.olean"))?,
                    "kernel_audited": true,
                    "import_olean_digests": { "Std.Forge": &dep_std_olean_digest },
                }
            }
        });
        fs::write(
            proj.join(".lake/build/.turbo_verified_sources.json"),
            serde_json::to_vec(&forged_root_b2)?,
        )?;
        let pr_err = crate::pr_verify::run_pr_verify_command(
            &mut store_b,
            true,
            proj.clone(),
            "HEAD".to_string(),
            "trusted".to_string(),
            false,
            None,
            None,
            None,
            None,
            false,
            1,
            None,
        )
        .unwrap_err();
        assert!(
            format!("{pr_err:#}").contains("KernelReplay"),
            "pr-verify project Std.Forge: {pr_err:#}"
        );
        drop(store_b);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_native_module_builder_cas_partial_invalidation_lazy_c_and_lake_differential() {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("native_e2e");
        let store_dir = dir.join(".turbo_store");
        let proj_dir = dir.join("proj");
        let dep_dir = proj_dir.join(".lake/packages/dep_pkg");
        fs::create_dir_all(dep_dir.join("DepPkg")).unwrap();
        fs::create_dir_all(proj_dir.join("App")).unwrap();
        fs::write(
            proj_dir.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )
        .unwrap();
        fs::write(
            dep_dir.join("lakefile.toml"),
            "name = \"dep_pkg\"\n[[lean_lib]]\nname = \"DepPkg\"\nroots = [\"DepPkg.Base\"]\n",
        )
        .unwrap();
        fs::write(
            dep_dir.join("DepPkg/Base.lean"),
            "namespace DepPkg\ndef baseVal : Nat := 10\nend DepPkg\n",
        )
        .unwrap();
        let manifest_json = r#"{
  "version": "1.2.0",
  "packagesDir": ".lake/packages",
  "packages": [
    {
      "type": "path",
      "name": "dep_pkg",
      "dir": ".lake/packages/dep_pkg",
      "configFile": "lakefile.toml",
      "inherited": false
    }
  ],
  "name": "app_pkg",
  "lakeDir": ".lake",
  "fixedToolchain": false
}"#;
        fs::write(proj_dir.join("lake-manifest.json"), manifest_json).unwrap();
        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"app_pkg\"\ndefaultTargets = [\"App\"]\n[leanOptions]\nautoImplicit = false\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n",
        )
        .unwrap();
        // App.A imports DepPkg.Base
        fs::write(
            proj_dir.join("App/A.lean"),
            "import DepPkg.Base\nnamespace App\ndef aVal : Nat := DepPkg.baseVal + 5\ntheorem a_eq : aVal = 15 := rfl\nend App\n",
        )
        .unwrap();
        // App.B imports App.A
        fs::write(
            proj_dir.join("App/B.lean"),
            "import App.A\nnamespace App\ntheorem b_thm : aVal + 1 = 16 := rfl\nend App\n",
        )
        .unwrap();
        // App.Indep is a Lean 4.36 `module` completely independent of App.A and App.B
        fs::write(
            proj_dir.join("App/Indep.lean"),
            "module\n@[expose] public def indepVal : Nat := 99\npublic theorem indep_thm : indepVal = 99 := rfl\n",
        )
        .unwrap();
        let mut store = TurboStore::open(Some(&store_dir)).unwrap();
        // 1. Cold build: compiles DepPkg.Base, App.A, App.Indep, App.B
        let rep1 = build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .unwrap();
        assert_eq!(rep1.modules_total, 4);
        assert_eq!(rep1.modules_compiled, 4);
        assert_eq!(rep1.modules_cached, 0);
        let build_lib = proj_dir.join(".lake/build/lib/lean/App");
        assert!(build_lib.join("A.olean").is_file());
        assert!(build_lib.join("A.ilean").is_file());
        assert!(build_lib.join("B.olean").is_file());
        assert!(build_lib.join("Indep.olean").is_file());
        // Verify Lean 4.36 `module` companion artifacts (.olean.server, .olean.private)
        assert!(build_lib.join("Indep.olean.server").is_file());
        assert!(build_lib.join("Indep.olean.private").is_file());
        // Verify lazy `.c` policy: pure library modules without `precompileModules` or `@[export]` do not emit `.c`
        assert!(!proj_dir.join(".lake/build/ir/App/A.c").is_file());
        // 2. Warm build with clean `.lake/build` (both root and dep): all 4 modules hit per-module CAS!
        fs::remove_dir_all(proj_dir.join(".lake/build")).unwrap();
        fs::remove_dir_all(dep_dir.join(".lake/build")).unwrap();
        let rep2 = build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .unwrap();
        assert_eq!(rep2.modules_total, 4);
        assert_eq!(rep2.modules_compiled, 0);
        assert_eq!(rep2.modules_cached, 4);
        assert!(build_lib.join("Indep.olean.server").is_file());
        assert!(build_lib.join("Indep.olean.private").is_file());
        // 3. Partial invalidation: modify leaf `App/B.lean`; `App.A` and `App.Indep` MUST hit CAS
        // (and `DepPkg.Base` is already fresh in `.lake/packages/dep_pkg/.lake/build`)!
        fs::write(
            proj_dir.join("App/B.lean"),
            "import App.A\nnamespace App\ntheorem b_thm : aVal + 2 = 17 := rfl\nend App\n",
        )
        .unwrap();
        let rep3 = build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .unwrap();
        assert_eq!(rep3.modules_compiled, 1);
        assert_eq!(rep3.compiled_modules, vec!["App.B".to_string()]);
        assert_eq!(rep3.modules_cached, 2);
        assert!(rep3.cached_modules.contains(&"App.A".to_string()));
        assert!(rep3.cached_modules.contains(&"App.Indep".to_string()));
        // 4. Upstream dependency invalidation: modify `App/A.lean`; `App.A` and `App.B` recompile, while `App.Indep` hits CAS!
        fs::write(
            proj_dir.join("App/A.lean"),
            "import DepPkg.Base\nnamespace App\ndef aVal : Nat := DepPkg.baseVal + 20\ntheorem a_eq : aVal = 30 := rfl\nend App\n",
        )
        .unwrap();
        fs::write(
            proj_dir.join("App/B.lean"),
            "import App.A\nnamespace App\ntheorem b_thm : aVal + 2 = 32 := rfl\nend App\n",
        )
        .unwrap();
        let rep4 = build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .unwrap();
        assert_eq!(rep4.modules_compiled, 2);
        assert_eq!(
            rep4.compiled_modules,
            vec!["App.A".to_string(), "App.B".to_string()]
        );
        assert_eq!(rep4.modules_cached, 1);
        assert!(rep4.cached_modules.contains(&"App.Indep".to_string()));
        // 5. Explicit `:c` facet materializes `.c` codegen
        let rep5 = build_project_modules_native(
            &mut store,
            &proj_dir,
            &["App.A:c".to_string()],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .unwrap();
        assert_eq!(rep5.modules_total, 1); // App.A (DepPkg.Base is fresh external .olean)
        assert!(proj_dir.join(".lake/build/ir/App/A.c").is_file());
        // 6. Differential test against `lake build` on an isolated single-package project
        let diff_dir = dir.join("diff_proj");
        fs::create_dir_all(diff_dir.join("Diff")).unwrap();
        fs::write(
            diff_dir.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )
        .unwrap();
        fs::write(
            diff_dir.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage «diff» where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n@[default_target]\nlean_lib «Diff» where\n  globs := #[.submodules `Diff]\n",
        )
        .unwrap();
        fs::write(
            diff_dir.join("Diff/Core.lean"),
            "namespace Diff\ndef sq (n : Nat) : Nat := n * n\ntheorem sq_two : sq 2 = 4 := rfl\nend Diff\n",
        )
        .unwrap();
        fs::write(
            diff_dir.join("Diff/Use.lean"),
            "import Diff.Core\nnamespace Diff\ntheorem sq_three : sq 3 = 9 := rfl\nend Diff\n",
        )
        .unwrap();
        fs::write(
            diff_dir.join("Diff/ModBase.lean"),
            "module\nnamespace Diff\npublic def mbase : Nat := 5\nend Diff\n",
        )
        .unwrap();
        fs::write(
            diff_dir.join("Diff/ModSys.lean"),
            "module\npublic import Diff.ModBase\nnamespace Diff\npublic def cube (n : Nat) : Nat := n * mbase\nend Diff\n",
        )
        .unwrap();
        build_project_modules_native(
            &mut store,
            &diff_dir,
            &[],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .unwrap();
        let native_core_olean =
            fs::read(diff_dir.join(".lake/build/lib/lean/Diff/Core.olean")).unwrap();
        let native_use_olean =
            fs::read(diff_dir.join(".lake/build/lib/lean/Diff/Use.olean")).unwrap();
        assert!(!native_core_olean.is_empty() && !native_use_olean.is_empty());
        let lake_bin = resolve_project_config(&diff_dir)
            .unwrap()
            .lean_bin
            .with_file_name("lake");
        if lake_bin.is_file() {
            // Re-run with `:c` facet so `.c`, `.c.hash`, `.olean.hash`, `.ilean.hash`, companion `.hash`, and `.trace` are materialized,
            // then verify `lake build --no-build` succeeds with 0 rebuilds!
            build_project_modules_native(
                &mut store,
                &diff_dir,
                &["Diff:c".to_string()],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap();
            let native_use_trace: serde_json::Value = serde_json::from_slice(
                &fs::read(diff_dir.join(".lake/build/lib/lean/Diff/Use.trace")).unwrap(),
            )
            .unwrap();
            let native_modsys_trace: serde_json::Value = serde_json::from_slice(
                &fs::read(diff_dir.join(".lake/build/lib/lean/Diff/ModSys.trace")).unwrap(),
            )
            .unwrap();
            let no_build_st = Command::new(&lake_bin)
                .args(["build", "--no-build"])
                .current_dir(&diff_dir)
                .status()
                .unwrap();
            assert!(
                no_build_st.success(),
                "`lake build --no-build` must succeed directly on turbo-lean materialized artifacts"
            );
            fs::remove_dir_all(diff_dir.join(".lake/build")).unwrap();
            let st = Command::new(&lake_bin)
                .arg("build")
                .current_dir(&diff_dir)
                .status()
                .unwrap();
            assert!(st.success());
            let lake_use_trace: serde_json::Value = serde_json::from_slice(
                &fs::read(diff_dir.join(".lake/build/lib/lean/Diff/Use.trace")).unwrap(),
            )
            .unwrap();
            let lake_modsys_trace: serde_json::Value = serde_json::from_slice(
                &fs::read(diff_dir.join(".lake/build/lib/lean/Diff/ModSys.trace")).unwrap(),
            )
            .unwrap();
            assert_eq!(
                native_use_trace["depHash"], lake_use_trace["depHash"],
                "native vs lake Diff.Use.trace depHash must match bit-for-bit"
            );
            assert_eq!(
                native_use_trace["outputs"], lake_use_trace["outputs"],
                "native vs lake Diff.Use.trace outputs must match bit-for-bit"
            );
            assert_eq!(
                native_modsys_trace["depHash"], lake_modsys_trace["depHash"],
                "native vs lake module-system Diff.ModSys.trace depHash must match bit-for-bit"
            );
            assert_eq!(
                native_modsys_trace["outputs"], lake_modsys_trace["outputs"],
                "native vs lake module-system Diff.ModSys.trace outputs must match bit-for-bit"
            );
            let lake_core_olean =
                fs::read(diff_dir.join(".lake/build/lib/lean/Diff/Core.olean")).unwrap();
            let lake_use_olean =
                fs::read(diff_dir.join(".lake/build/lib/lean/Diff/Use.olean")).unwrap();
            assert_eq!(
                blake3::hash(&native_core_olean),
                blake3::hash(&lake_core_olean),
                "native vs lake Diff.Core.olean bytes must match"
            );
            assert_eq!(
                blake3::hash(&native_use_olean),
                blake3::hash(&lake_use_olean),
                "native vs lake Diff.Use.olean bytes must match"
            );

            // 7. Differential parity for WS9 bugs:
            //    (a) `leanOptions` (`Name.quickCmp`, `Str("0")` vs `Num(0)`, `asCliFlagValue`) vs `moreLeanArgs` (`-D`)
            //    (b) missing `.c` emits `"outputs": null`, cleans stale `.ltar`/`.bc` (+ `.hash`), and `lake build --no-build` succeeds
            //    (c) `pkg.precompileModules = true` + `lib.precompileModules = false` builds `.c` across diamond DAG so `lake build --no-build` succeeds
            let lake_cache = dir.join("lake_cache_ws9");
            fs::create_dir_all(&lake_cache).unwrap();

            let opt_proj = dir.join("ws9_opts_proj");
            fs::create_dir_all(opt_proj.join("Opt")).unwrap();
            fs::write(
                opt_proj.join("lean-toolchain"),
                "leanprover/lean4:v4.36.0\n",
            )
            .unwrap();
            fs::write(
                opt_proj.join("lakefile.toml"),
                r#"name = "ws9_opts"
defaultTargets = ["Opt"]
moreLeanArgs = ["-DmaxHeartbeats=200000"]
leanOptions = [
  { name = "weak.linter.0", value = true },
  { name = "weak.linter.«0»", value = false },
  { name = "weak.linter.«unused-vars»", value = false },
  { name = "weak.linter.myStr", value = "hello \"world\"" },
  { name = "autoImplicit", value = false }
]
[[lean_lib]]
name = "Opt"
globs = ["Opt.+"]
"#,
            )
            .unwrap();
            fs::write(
                opt_proj.join("Opt/A.lean"),
                "namespace Opt\ndef x : Nat := 42\nend Opt\n",
            )
            .unwrap();
            fs::create_dir_all(opt_proj.join(".lake/build/ir/Opt")).unwrap();
            fs::write(opt_proj.join(".lake/build/ir/Opt/A.ltar"), b"stale_ltar").unwrap();
            fs::write(
                opt_proj.join(".lake/build/ir/Opt/A.ltar.hash"),
                b"0000000000000000",
            )
            .unwrap();
            fs::write(opt_proj.join(".lake/build/ir/Opt/A.bc"), b"stale_bc").unwrap();
            fs::write(
                opt_proj.join(".lake/build/ir/Opt/A.bc.hash"),
                b"0000000000000000",
            )
            .unwrap();

            // Build without `:c`: `.c` is absent, `.trace` must have `"outputs": null`, stale `.ltar`/`.bc` removed.
            build_project_modules_native(
                &mut store,
                &opt_proj,
                &[],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap();
            assert!(!opt_proj.join(".lake/build/ir/Opt/A.c").exists());
            assert!(!opt_proj.join(".lake/build/ir/Opt/A.ltar").exists());
            assert!(!opt_proj.join(".lake/build/ir/Opt/A.ltar.hash").exists());
            assert!(!opt_proj.join(".lake/build/ir/Opt/A.bc").exists());
            assert!(!opt_proj.join(".lake/build/ir/Opt/A.bc.hash").exists());
            let no_c_trace: serde_json::Value = serde_json::from_slice(
                &fs::read(opt_proj.join(".lake/build/lib/lean/Opt/A.trace")).unwrap(),
            )
            .unwrap();
            assert!(
                no_c_trace["outputs"].is_null(),
                "expected null outputs when .c is absent, got: {}",
                no_c_trace["outputs"]
            );
            let native_opt_dep_hash = no_c_trace["depHash"].clone();
            // When `.c` is absent, `"outputs": null` forces Lake out of a corrupt cache lookup (`resolveModuleOutputs`
            // does not see a bogus `"c": "0000000000000000.c"`), and `Module.checkExists` correctly observes `.c` is missing.
            let no_build_missing_c = Command::new(&lake_bin)
                .args(["build", "Opt.A:olean", "--no-build"])
                .env("LAKE_CACHE_DIR", &lake_cache)
                .current_dir(&opt_proj)
                .output()
                .unwrap();
            assert!(
                !no_build_missing_c.status.success()
                    && !String::from_utf8_lossy(&no_build_missing_c.stderr).contains("ill-formed"),
                "expected clean out-of-date exit when .c is absent and outputs is null"
            );
            // Also verify that if Lake's local artifact cache holds a valid `.olean`/`.ilean`/`.c` entry for `depHash`
            // while `.lake/build` has no `.c` and `"outputs": null` (and stale `.ltar` was cleaned), `lake build --no-build`
            // restores cleanly without unpack errors from stale `.ltar`.
            fs::remove_file(opt_proj.join(".lake/build/lib/lean/Opt/A.trace.nobuild")).ok();

            // Re-seed stale `.ltar`/`.bc` before CAS-hit / `:c` build to verify they are cleaned and `lake build --no-build` succeeds.
            fs::create_dir_all(opt_proj.join(".lake/build/ir/Opt")).unwrap();
            fs::write(opt_proj.join(".lake/build/ir/Opt/A.ltar"), b"stale_ltar2").unwrap();
            fs::write(opt_proj.join(".lake/build/ir/Opt/A.bc"), b"stale_bc2").unwrap();
            let rep_cas = build_project_modules_native(
                &mut store,
                &opt_proj,
                &["Opt:c".to_string()],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap();
            let _ = rep_cas;
            assert!(!opt_proj.join(".lake/build/ir/Opt/A.ltar").exists());
            assert!(!opt_proj.join(".lake/build/ir/Opt/A.bc").exists());
            let with_c_trace: serde_json::Value = serde_json::from_slice(
                &fs::read(opt_proj.join(".lake/build/lib/lean/Opt/A.trace")).unwrap(),
            )
            .unwrap();
            assert!(with_c_trace["outputs"].is_object());
            assert_eq!(with_c_trace["depHash"], native_opt_dep_hash);
            let no_build_full = Command::new(&lake_bin)
                .args(["build", "--no-build"])
                .env("LAKE_CACHE_DIR", &lake_cache)
                .current_dir(&opt_proj)
                .status()
                .unwrap();
            assert!(
                no_build_full.success(),
                "`lake build --no-build` must succeed with complex leanOptions + moreLeanArgs"
            );
            // Compare bit-for-bit against clean `lake build` (with `LAKE_ARTIFACT_CACHE=true` to also populate `LAKE_CACHE_DIR`).
            fs::remove_dir_all(opt_proj.join(".lake/build")).unwrap();
            let clean_lake = Command::new(&lake_bin)
                .arg("build")
                .env("LAKE_CACHE_DIR", &lake_cache)
                .env("LAKE_ARTIFACT_CACHE", "true")
                .current_dir(&opt_proj)
                .status()
                .unwrap();
            assert!(clean_lake.success());
            let lake_opt_trace: serde_json::Value = serde_json::from_slice(
                &fs::read(opt_proj.join(".lake/build/lib/lean/Opt/A.trace")).unwrap(),
            )
            .unwrap();
            assert_eq!(native_opt_dep_hash, lake_opt_trace["depHash"]);
            assert_eq!(with_c_trace["outputs"], lake_opt_trace["outputs"]);

            // Re-run without `:c` (hits `c_key` CAS fallback and removes `.c` while emitting `"outputs": null` and cleaning stale `.ltar`/`.bc`):
            // with `LAKE_CACHE_DIR` populated by `lake build`, `lake build Opt.A:olean --no-build` restores from `LAKE_CACHE_DIR` with 0 rebuilds!
            fs::write(opt_proj.join(".lake/build/ir/Opt/A.ltar"), b"corrupt_ltar").unwrap();
            build_project_modules_native(
                &mut store,
                &opt_proj,
                &[],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap();
            assert!(!opt_proj.join(".lake/build/ir/Opt/A.c").exists());
            assert!(!opt_proj.join(".lake/build/ir/Opt/A.ltar").exists());
            let no_c_trace2: serde_json::Value = serde_json::from_slice(
                &fs::read(opt_proj.join(".lake/build/lib/lean/Opt/A.trace")).unwrap(),
            )
            .unwrap();
            assert!(no_c_trace2["outputs"].is_null());
            let no_build_from_lake_cache = Command::new(&lake_bin)
                .args(["build", "Opt.A:olean", "--no-build"])
                .env("LAKE_CACHE_DIR", &lake_cache)
                .env("LAKE_ARTIFACT_CACHE", "true")
                .current_dir(&opt_proj)
                .status()
                .unwrap();
            assert!(
                no_build_from_lake_cache.success(),
                "`lake build Opt.A:olean --no-build` must succeed from Lake cache when .c is absent, outputs is null, and stale .ltar is cleaned"
            );

            // (c) `pkg.precompileModules = true` + `lib.precompileModules = false` -> Lake's `LeanLib.precompileModules` is `self.pkg.precompileModules || self.config.precompileModules` (`true`),
            // propagating `needs_c`, `.c.o.export`, module `.so` dynlibs, and library shared object `libws9__pre_Pre.so` across a diamond DAG (`Pre.Base` <- `Pre.Left`/`Pre.Right` <- `Pre.Top`)
            // and downstream library `Down` (`Down.Use`), so full `lake build --no-build` exits 0!
            let pre_proj = dir.join("ws9_pre,proj");
            fs::create_dir_all(pre_proj.join("Pre")).unwrap();
            fs::create_dir_all(pre_proj.join("Down")).unwrap();
            fs::write(
                pre_proj.join("lean-toolchain"),
                "leanprover/lean4:v4.36.0\n",
            )
            .unwrap();
            fs::write(
                pre_proj.join("lakefile.toml"),
                r#"name = "ws9_pre"
precompileModules = true
defaultTargets = ["Pre", "Down"]
[leanOptions]
autoImplicit = false
weak.linter."unused-vars" = false
weak.linter."0" = true
[[lean_lib]]
name = "Pre"
precompileModules = false
roots = ["Pre.Top"]
globs = ["Pre.+"]
[[lean_lib]]
name = "Down"
roots = ["Down.Use"]
globs = ["Down.+"]
"#,
            )
            .unwrap();
            fs::write(pre_proj.join("Pre/Base.lean"), "def base : Nat := 3\n").unwrap();
            fs::write(
                pre_proj.join("Pre/Left.lean"),
                "import Pre.Base\ndef left : Nat := base + 1\n",
            )
            .unwrap();
            fs::write(
                pre_proj.join("Pre/Right.lean"),
                "import Pre.Base\ndef right : Nat := base + 2\n",
            )
            .unwrap();
            fs::write(
                pre_proj.join("Pre/Top.lean"),
                "import Pre.Left\nimport Pre.Right\ndef top : Nat := left + right\n",
            )
            .unwrap();
            fs::write(
                pre_proj.join("Down/Use.lean"),
                "import Pre.Top\ndef useTop : Nat := top + 10\n",
            )
            .unwrap();
            // Untrusted mode must fail closed before running clang or loading native dynlibs.
            let err_untrusted_pre = build_project_modules_native(
                &mut store,
                &pre_proj,
                &[],
                "untrusted:pr",
                1,
                true,
                true,
                None,
            )
            .unwrap_err()
            .to_string();
            assert!(
                err_untrusted_pre.contains("fail-closed"),
                "expected untrusted rejection for precompileModules, got: {err_untrusted_pre}"
            );
            build_project_modules_native(
                &mut store,
                &pre_proj,
                &[],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap();
            for m in ["Base", "Left", "Right", "Top"] {
                assert!(
                    pre_proj.join(format!(".lake/build/ir/Pre/{m}.c")).is_file(),
                    "Pre/{m}.c must be materialized when pkg.precompileModules = true even if lib.precompileModules = false"
                );
                assert!(
                    pre_proj
                        .join(format!(".lake/build/ir/Pre/{m}.c.o.export"))
                        .is_file(),
                    "Pre/{m}.c.o.export must be materialized"
                );
            }
            let pre_cfg = resolve_project_config(&pre_proj).unwrap();
            let tc_spec = query_toolchain_native_spec(&pre_cfg.lean_bin).unwrap();
            assert!(!tc_spec.target.is_empty());
            assert!(tc_spec
                .c_flags
                .iter()
                .any(|f| f == "-Wno-unused-command-line-argument"));
            let sh_ext = tc_spec.shared_lib_ext();
            let native_facet_paths = [
                ".lake/build/ir/Pre/Base.c.o.export".to_string(),
                format!(".lake/build/lib/lean/ws9__pre_Pre_Base.{sh_ext}"),
                format!(".lake/build/lib/libws9__pre_Pre.{sh_ext}"),
            ];
            for rel in &native_facet_paths[1..] {
                let bytes = fs::read(pre_proj.join(rel)).unwrap();
                assert!(
                    !bytes
                        .windows(b".turbo_tmp_".len())
                        .any(|w| w == b".turbo_tmp_"),
                    "shared library `{rel}` must be linked with its final basename without embedding temporary staging paths"
                );
            }
            let ours_native_traces: Vec<serde_json::Value> = native_facet_paths
                .iter()
                .map(|rel| {
                    serde_json::from_slice(
                        &fs::read(pre_proj.join(format!("{rel}.trace"))).unwrap(),
                    )
                    .unwrap()
                })
                .collect();
            let ours_native_rsps: Vec<String> = native_facet_paths[1..]
                .iter()
                .map(|rel| fs::read_to_string(pre_proj.join(format!("{rel}.rsp"))).unwrap())
                .collect();
            let pre_base_trace: serde_json::Value = serde_json::from_slice(
                &fs::read(pre_proj.join(".lake/build/lib/lean/Pre/Base.trace")).unwrap(),
            )
            .unwrap();
            let pre_top_trace: serde_json::Value = serde_json::from_slice(
                &fs::read(pre_proj.join(".lake/build/lib/lean/Pre/Top.trace")).unwrap(),
            )
            .unwrap();
            let down_use_trace: serde_json::Value = serde_json::from_slice(
                &fs::read(pre_proj.join(".lake/build/lib/lean/Down/Use.trace")).unwrap(),
            )
            .unwrap();
            // Full `lake build --no-build` across all default targets (`Pre`, `Pre:shared`, `Down`, `Down:shared`, module dynlibs, and module oleans) must exit 0!
            let full_pre_no_build = Command::new(&lake_bin)
                .args(["build", "--no-build"])
                .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
                .env("LAKE_CACHE_DIR", &lake_cache)
                .current_dir(&pre_proj)
                .status()
                .unwrap();
            assert!(
                full_pre_no_build.success(),
                "`lake build --no-build` must exit 0 on precompileModules diamond + downstream library"
            );
            fs::remove_dir_all(pre_proj.join(".lake/build")).unwrap();
            let clean_pre_lake = Command::new(&lake_bin)
                .arg("build")
                .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
                .env("LAKE_CACHE_DIR", &lake_cache)
                .current_dir(&pre_proj)
                .status()
                .unwrap();
            assert!(clean_pre_lake.success());
            let lake_pre_base_trace: serde_json::Value = serde_json::from_slice(
                &fs::read(pre_proj.join(".lake/build/lib/lean/Pre/Base.trace")).unwrap(),
            )
            .unwrap();
            let lake_pre_top_trace: serde_json::Value = serde_json::from_slice(
                &fs::read(pre_proj.join(".lake/build/lib/lean/Pre/Top.trace")).unwrap(),
            )
            .unwrap();
            let lake_down_use_trace: serde_json::Value = serde_json::from_slice(
                &fs::read(pre_proj.join(".lake/build/lib/lean/Down/Use.trace")).unwrap(),
            )
            .unwrap();
            assert_eq!(pre_base_trace["depHash"], lake_pre_base_trace["depHash"]);
            assert_eq!(pre_base_trace["outputs"], lake_pre_base_trace["outputs"]);
            assert_eq!(pre_top_trace["outputs"], lake_pre_top_trace["outputs"]);
            assert_eq!(down_use_trace["outputs"], lake_down_use_trace["outputs"]);
            for (idx, rel) in native_facet_paths.iter().enumerate() {
                let lake_trace: serde_json::Value = serde_json::from_slice(
                    &fs::read(pre_proj.join(format!("{rel}.trace"))).unwrap(),
                )
                .unwrap();
                assert_eq!(
                    ours_native_traces[idx]["depHash"], lake_trace["depHash"],
                    "native facet depHash mismatch on {rel}"
                );
                assert_eq!(
                    ours_native_traces[idx]["inputs"], lake_trace["inputs"],
                    "native facet inputs mismatch on {rel}"
                );
            }
            for (idx, rel) in native_facet_paths[1..].iter().enumerate() {
                let lake_rsp = fs::read_to_string(pre_proj.join(format!("{rel}.rsp"))).unwrap();
                assert_eq!(
                    ours_native_rsps[idx], lake_rsp,
                    "native shared-lib .rsp mismatch vs Lake on {rel}"
                );
            }

            let dyn_proj = dir.join("ws9_explicit_dynlib");
            fs::create_dir_all(dyn_proj.join("Supp")).unwrap();
            fs::create_dir_all(dyn_proj.join("Demo")).unwrap();
            fs::write(
                dyn_proj.join("lean-toolchain"),
                "leanprover/lean4:v4.36.0\n",
            )
            .unwrap();
            fs::write(
                dyn_proj.join("lakefile.toml"),
                r#"name = "ws9_dyn"
precompileModules = false
defaultTargets = ["Demo"]
[[lean_lib]]
name = "Supp"
roots = ["Supp.Core", "Supp.Extra"]
globs = ["Supp.+"]
[[lean_lib]]
name = "Demo"
roots = ["Demo.Top"]
globs = ["Demo.+"]
"#,
            )
            .unwrap();
            fs::write(dyn_proj.join("Supp/Core.lean"), "def suppCore : Nat := 5\n").unwrap();
            fs::write(
                dyn_proj.join("Supp/Extra.lean"),
                "import Supp.Core\ndef suppExtra : Nat := suppCore + 1\n",
            )
            .unwrap();
            fs::write(
                dyn_proj.join("Demo/Base.lean"),
                "def demoBase : Nat := 11\n",
            )
            .unwrap();
            fs::write(
                dyn_proj.join("Demo/Top.lean"),
                "import Supp.Core\nimport Demo.Base\ndef demoTop : Nat := suppCore + demoBase\n",
            )
            .unwrap();
            build_project_modules_native(
                &mut store,
                &dyn_proj,
                &["+Demo.Top:dynlib".to_string()],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap();
            let sh_prefix = if tc_spec.is_windows { "" } else { "lib" };
            let dyn_facet_paths = [
                format!(".lake/build/lib/{sh_prefix}ws9__dyn_Supp.{sh_ext}"),
                format!(".lake/build/lib/lean/ws9__dyn_Demo_Base.{sh_ext}"),
                format!(".lake/build/lib/lean/ws9__dyn_Demo_Top.{sh_ext}"),
            ];
            let ours_dyn_traces: Vec<serde_json::Value> = dyn_facet_paths
                .iter()
                .map(|rel| {
                    serde_json::from_slice(
                        &fs::read(dyn_proj.join(format!("{rel}.trace"))).unwrap(),
                    )
                    .unwrap()
                })
                .collect();
            let ours_dyn_rsps: Vec<String> = dyn_facet_paths
                .iter()
                .map(|rel| fs::read_to_string(dyn_proj.join(format!("{rel}.rsp"))).unwrap())
                .collect();
            let dyn_no_build = Command::new(&lake_bin)
                .args(["build", "+Demo.Top:dynlib", "--no-build"])
                .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
                .env("LAKE_CACHE_DIR", &lake_cache)
                .current_dir(&dyn_proj)
                .status()
                .unwrap();
            assert!(
                dyn_no_build.success(),
                "`lake build +Demo.Top:dynlib --no-build` must exit 0 on clean build with precompileModules = false"
            );
            fs::remove_dir_all(dyn_proj.join(".lake/build")).unwrap();
            let clean_dyn_lake = Command::new(&lake_bin)
                .args(["build", "+Demo.Top:dynlib"])
                .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
                .env("LAKE_CACHE_DIR", &lake_cache)
                .current_dir(&dyn_proj)
                .status()
                .unwrap();
            assert!(clean_dyn_lake.success());
            for (idx, rel) in dyn_facet_paths.iter().enumerate() {
                let lake_trace: serde_json::Value = serde_json::from_slice(
                    &fs::read(dyn_proj.join(format!("{rel}.trace"))).unwrap(),
                )
                .unwrap();
                assert_eq!(
                    ours_dyn_traces[idx]["depHash"], lake_trace["depHash"],
                    "explicit :dynlib depHash mismatch on {rel}"
                );
                assert_eq!(
                    ours_dyn_traces[idx]["inputs"], lake_trace["inputs"],
                    "explicit :dynlib inputs mismatch on {rel}"
                );
                let lake_rsp = fs::read_to_string(dyn_proj.join(format!("{rel}.rsp"))).unwrap();
                assert_eq!(
                    ours_dyn_rsps[idx], lake_rsp,
                    "explicit :dynlib .rsp mismatch vs Lake on {rel}"
                );
            }
            let bad_exe = dir.join("ws9_exe_facet");
            fs::create_dir_all(&bad_exe).unwrap();
            fs::write(bad_exe.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
            fs::write(
                bad_exe.join("lakefile.toml"),
                "name = \"ws9_exe\"\n[[lean_exe]]\nname = \"main\"\nroot = \"Main\"\n",
            )
            .unwrap();
            fs::write(bad_exe.join("Main.lean"), "def main : IO Unit := pure ()\n").unwrap();
            let err_exe = build_project_modules_native(
                &mut store,
                &bad_exe,
                &["main:dynlib".to_string()],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap_err()
            .to_string();
            assert!(
                err_exe.contains("lean_exe") && err_exe.contains("fail-closed"),
                "expected lean_exe facet rejection, got: {err_exe}"
            );
            let err_exe_bin = build_project_modules_native(
                &mut store,
                &bad_exe,
                &["main:exe".to_string()],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap_err()
            .to_string();
            assert!(
                err_exe_bin.contains("fail-closed"),
                "expected `main:exe` rejection, got: {err_exe_bin}"
            );

            // 5. Package-qualified `+` module syntax (`ws9_chain/+App.Top:dynlib`) + 3-package
            // pre-existing fresh external `.olean` chain (`App.Top -> DepB.Mid -> DepC.Leaf`) with `precompileModules = false`:
            let chain_proj = dir.join("ws9_chain");
            let dep_b = chain_proj.join(".lake/packages/depb");
            let dep_c = chain_proj.join(".lake/packages/depc");
            fs::create_dir_all(chain_proj.join("App")).unwrap();
            fs::create_dir_all(dep_b.join("DepB")).unwrap();
            fs::create_dir_all(dep_c.join("DepC")).unwrap();
            fs::write(
                chain_proj.join("lean-toolchain"),
                "leanprover/lean4:v4.36.0\n",
            )
            .unwrap();
            fs::write(
                dep_c.join("lakefile.toml"),
                "name = \"depc\"\n[[lean_lib]]\nname = \"DepC\"\nglobs = [\"DepC.+\"]\n",
            )
            .unwrap();
            fs::write(dep_c.join("DepC/Leaf.lean"), "def leafVal : Nat := 13\n").unwrap();
            fs::write(
                dep_b.join("lakefile.toml"),
                "name = \"depb\"\n[[require]]\nname = \"depc\"\npath = \"../depc\"\n[[lean_lib]]\nname = \"DepB\"\nglobs = [\"DepB.+\"]\n",
            )
            .unwrap();
            fs::write(
                dep_b.join("DepB/Mid.lean"),
                "import DepC.Leaf\ndef midVal : Nat := leafVal + 5\n",
            )
            .unwrap();
            fs::write(
                chain_proj.join("lakefile.toml"),
                "name = \"ws9_chain\"\n[[require]]\nname = \"depb\"\npath = \".lake/packages/depb\"\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n",
            )
            .unwrap();
            fs::write(
                chain_proj.join("App/Top.lean"),
                "import DepB.Mid\ndef topVal : Nat := midVal * 2\n",
            )
            .unwrap();
            // Pre-populate fresh `.olean`s ONLY (no `:shared` libs yet) in `depb` and `depc` via Lake:
            let pre_olean_status = Command::new(&lake_bin)
                .args(["build", "depc/+DepC.Leaf:olean", "depb/+DepB.Mid:olean"])
                .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
                .env("LAKE_CACHE_DIR", &lake_cache)
                .current_dir(&chain_proj)
                .status()
                .unwrap();
            assert!(pre_olean_status.success());
            assert!(!dep_c
                .join(format!(".lake/build/lib/{sh_prefix}depc_DepC.{sh_ext}"))
                .exists());
            assert!(!dep_b
                .join(format!(".lake/build/lib/{sh_prefix}depb_DepB.{sh_ext}"))
                .exists());
            // Build `ws9_chain/+App.Top:dynlib` via turbo-lean; both `depb_DepB` and transitive `depc_DepC` `:shared` must be materialized!
            build_project_modules_native(
                &mut store,
                &chain_proj,
                &["ws9_chain/+App.Top:dynlib".to_string()],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap();
            assert!(dep_c
                .join(format!(".lake/build/lib/{sh_prefix}depc_DepC.{sh_ext}"))
                .is_file());
            assert!(dep_b
                .join(format!(".lake/build/lib/{sh_prefix}depb_DepB.{sh_ext}"))
                .is_file());
            let chain_no_build = Command::new(&lake_bin)
                .args(["build", "ws9_chain/+App.Top:dynlib", "--no-build"])
                .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
                .env("LAKE_CACHE_DIR", &lake_cache)
                .current_dir(&chain_proj)
                .status()
                .unwrap();
            assert!(
                chain_no_build.success(),
                "`lake build ws9_chain/+App.Top:dynlib --no-build` must exit 0 after 3-package fresh external olean promotion"
            );

            // 6. Compiler vs linker native config gate split:
            let gate_proj = dir.join("ws9_gate_split");
            fs::create_dir_all(gate_proj.join("G")).unwrap();
            fs::write(
                gate_proj.join("lean-toolchain"),
                "leanprover/lean4:v4.36.0\n",
            )
            .unwrap();
            fs::write(gate_proj.join("G/Mod.lean"), "def gMod : Nat := 7\n").unwrap();
            // Linker/libName flags allow `:c` and `:c.o.export` (`leanc -c`), but reject `:dynlib` and `:shared`:
            fs::write(
                gate_proj.join("lakefile.toml"),
                "name = \"ws9_gate\"\nmoreLinkArgs = [\"-lm\"]\n[[lean_lib]]\nname = \"G\"\nlibName = \"custom_g\"\nglobs = [\"G.+\"]\n",
            )
            .unwrap();
            build_project_modules_native(
                &mut store,
                &gate_proj,
                &["+G.Mod:c".to_string(), "+G.Mod:c.o.export".to_string()],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap();
            for bad_link_tgt in ["+G.Mod:dynlib", "G:shared"] {
                let err = build_project_modules_native(
                    &mut store,
                    &gate_proj,
                    &[bad_link_tgt.to_string()],
                    "trusted-internal",
                    1,
                    false,
                    true,
                    None,
                )
                .unwrap_err()
                .to_string();
                assert!(
                    err.contains("fail-closed"),
                    "expected `{bad_link_tgt}` to fail closed on custom linker/libName settings, got: {err}"
                );
            }
            // C-compiler flags (`moreLeancArgs`) still allow `:c` (`lean --c`), while rejecting `:c.o.export`, `:dynlib`, and `:shared`:
            fs::write(
                gate_proj.join("lakefile.toml"),
                "name = \"ws9_gate\"\nmoreLeancArgs = [\"-DFOO=1\"]\n[[lean_lib]]\nname = \"G\"\nglobs = [\"G.+\"]\n",
            )
            .unwrap();
            build_project_modules_native(
                &mut store,
                &gate_proj,
                &["+G.Mod:c".to_string()],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap();
            for bad_c_tgt in ["+G.Mod:c.o.export", "+G.Mod:dynlib", "G:shared"] {
                let err = build_project_modules_native(
                    &mut store,
                    &gate_proj,
                    &[bad_c_tgt.to_string()],
                    "trusted-internal",
                    1,
                    false,
                    true,
                    None,
                )
                .unwrap_err()
                .to_string();
                assert!(
                    err.contains("fail-closed"),
                    "expected `{bad_c_tgt}` to fail closed on custom leanc settings, got: {err}"
                );
            }

            // 7. Reverse-lexical precompiled import declaration order (`import Ord.Z` before `import Ord.A`)
            // + explicit `Lib:default` spelling with `defaultFacets = ["shared"]`:
            let ord_proj = dir.join("ws9_ord_default");
            fs::create_dir_all(ord_proj.join("Ord")).unwrap();
            fs::create_dir_all(ord_proj.join("DefSh")).unwrap();
            fs::write(
                ord_proj.join("lean-toolchain"),
                "leanprover/lean4:v4.36.0\n",
            )
            .unwrap();
            fs::write(ord_proj.join("Ord/Z.lean"), "def zVal : Nat := 100\n").unwrap();
            fs::write(ord_proj.join("Ord/A.lean"), "def aVal : Nat := 23\n").unwrap();
            fs::write(
                ord_proj.join("Ord/Top.lean"),
                "import Ord.Z\nimport Ord.A\ndef topOrd : Nat := zVal + aVal\n",
            )
            .unwrap();
            fs::write(ord_proj.join("DefSh/One.lean"), "def defShVal : Nat := 9\n").unwrap();
            fs::write(
                ord_proj.join("lakefile.toml"),
                "name = \"ws9_ord\"\n[[lean_lib]]\nname = \"Ord\"\nprecompileModules = true\nglobs = [\"Ord.+\"]\n[[lean_lib]]\nname = \"DefSh\"\ndefaultFacets = [\"shared\"]\nglobs = [\"DefSh.+\"]\n",
            )
            .unwrap();
            // Explicit `DefSh:default` and `Ord:default` must materialize both shared libs and match Lake traces bit-for-bit
            // even though `Ord.Top` imports `Ord.Z` before `Ord.A` (reverse-lexical):
            build_project_modules_native(
                &mut store,
                &ord_proj,
                &["Ord:default".to_string(), "DefSh:default".to_string()],
                "trusted-internal",
                2,
                false,
                true,
                None,
            )
            .unwrap();
            assert!(ord_proj
                .join(format!(
                    ".lake/build/lib/{sh_prefix}ws9__ord_DefSh.{sh_ext}"
                ))
                .is_file());
            assert!(ord_proj
                .join(format!(".lake/build/lib/{sh_prefix}ws9__ord_Ord.{sh_ext}"))
                .is_file());
            let ord_top_trace_path = ord_proj.join(".lake/build/lib/lean/Ord/Top.trace");
            let ours_ord_top_trace: serde_json::Value =
                serde_json::from_slice(&fs::read(&ord_top_trace_path).unwrap()).unwrap();
            let ord_no_build = Command::new(&lake_bin)
                .args(["build", "Ord:default", "DefSh:default", "--no-build"])
                .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
                .env("LAKE_CACHE_DIR", &lake_cache)
                .current_dir(&ord_proj)
                .status()
                .unwrap();
            assert!(
                ord_no_build.success(),
                "`lake build Ord:default DefSh:default --no-build` must exit 0 with reverse-lexical precompiled imports and explicit :default shared facet"
            );
            fs::remove_dir_all(ord_proj.join(".lake/build")).unwrap();
            let clean_ord_lake = Command::new(&lake_bin)
                .args(["build", "Ord:default", "DefSh:default"])
                .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
                .env("LAKE_CACHE_DIR", &lake_cache)
                .current_dir(&ord_proj)
                .status()
                .unwrap();
            assert!(clean_ord_lake.success());
            let lake_ord_top_trace: serde_json::Value =
                serde_json::from_slice(&fs::read(&ord_top_trace_path).unwrap()).unwrap();
            assert_eq!(
                ours_ord_top_trace["depHash"], lake_ord_top_trace["depHash"],
                "reverse-lexical precompiled import depHash mismatch on Ord.Top"
            );
            assert_eq!(
                ours_ord_top_trace["outputs"], lake_ord_top_trace["outputs"],
                "reverse-lexical precompiled import outputs mismatch on Ord.Top"
            );
            assert_eq!(
                ours_ord_top_trace["inputs"][0], lake_ord_top_trace["inputs"][0],
                "reverse-lexical precompiled import deps order mismatch on Ord.Top"
            );
            assert_eq!(
                ours_ord_top_trace["inputs"][1], lake_ord_top_trace["inputs"][1],
                "reverse-lexical precompiled import dynlibs order mismatch on Ord.Top"
            );
            // Also verify bare `DefSh` (omitted facet) and fail-closed `DefSh:default` under custom linker flags:
            let _ = fs::remove_dir_all(ord_proj.join(".lake/build"));
            build_project_modules_native(
                &mut store,
                &ord_proj,
                &["DefSh".to_string()],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap();
            assert!(ord_proj
                .join(format!(
                    ".lake/build/lib/{sh_prefix}ws9__ord_DefSh.{sh_ext}"
                ))
                .is_file());
            let bare_defsh_no_build = Command::new(&lake_bin)
                .args(["build", "DefSh", "--no-build"])
                .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
                .env("LAKE_CACHE_DIR", &lake_cache)
                .current_dir(&ord_proj)
                .status()
                .unwrap();
            assert!(bare_defsh_no_build.success());
            fs::write(
                ord_proj.join("lakefile.toml"),
                "name = \"ws9_ord\"\n[[lean_lib]]\nname = \"DefSh\"\ndefaultFacets = [\"shared\"]\nmoreLinkArgs = [\"-lm\"]\nglobs = [\"DefSh.+\"]\n",
            )
            .unwrap();
            for sh_def_tgt in ["DefSh", "DefSh:default"] {
                let err_def = build_project_modules_native(
                    &mut store,
                    &ord_proj,
                    &[sh_def_tgt.to_string()],
                    "trusted-internal",
                    1,
                    false,
                    true,
                    None,
                )
                .unwrap_err()
                .to_string();
                assert!(
                    err_def.contains("fail-closed"),
                    "expected `{sh_def_tgt}` with `defaultFacets = [\"shared\"]` and `moreLinkArgs` to fail closed, got: {err_def}"
                );
            }
        }
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_parallel_diamond_dag_and_ci_verify_native_builder() {
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = make_temp_test_dir("diamond");
        let proj_dir = dir.join("diamond_proj");
        let store_dir = dir.join("store");
        fs::create_dir_all(proj_dir.join("Diamond")).unwrap();
        fs::write(
            proj_dir.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )
        .unwrap();
        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"diamond_proj\"\ndefaultTargets = [\"Diamond\"]\n[[lean_lib]]\nname = \"Diamond\"\nglobs = [\"Diamond.+\"]\n",
        )
        .unwrap();
        fs::write(
            proj_dir.join("Diamond/Root.lean"),
            "namespace Diamond\ndef r : Nat := 3\nend Diamond\n",
        )
        .unwrap();
        fs::write(
            proj_dir.join("Diamond/Left.lean"),
            "import Diamond.Root\nnamespace Diamond\ndef l : Nat := r + 4\nend Diamond\n",
        )
        .unwrap();
        fs::write(
            proj_dir.join("Diamond/Right.lean"),
            "import Diamond.Root\nnamespace Diamond\ndef rg : Nat := r * 4\nend Diamond\n",
        )
        .unwrap();
        fs::write(
            proj_dir.join("Diamond/Top.lean"),
            "import Diamond.Left\nimport Diamond.Right\nnamespace Diamond\ntheorem top_eq : l + rg = 19 := rfl\nend Diamond\n",
        )
        .unwrap();

        let cfg = resolve_project_config(&proj_dir).unwrap();
        let dag = build_module_dag(&cfg, &[]).unwrap();
        assert_eq!(dag.waves.len(), 3);
        assert_eq!(dag.waves[0], vec!["Diamond.Root".to_string()]);
        assert_eq!(
            dag.waves[1],
            vec!["Diamond.Left".to_string(), "Diamond.Right".to_string()]
        );
        assert_eq!(dag.waves[2], vec!["Diamond.Top".to_string()]);

        let mut store = TurboStore::open(Some(&store_dir)).unwrap();
        // Run across the diamond DAG (Wave 0: Root, Wave 1: Left + Right in parallel, Wave 2: Top)
        let rep = build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .unwrap();
        assert_eq!(rep.modules_total, 4);
        assert_eq!(rep.modules_compiled, 4);
        assert_eq!(rep.waves_count, 3);

        // Verify `lake_build::run_build_command` and `pr_verify::run_ci_verify_command` succeed using native builder
        crate::lake_build::run_build_command(
            &mut store,
            false,
            Vec::new(),
            proj_dir.clone(),
            "trusted-internal".to_string(),
            1,
            false,
        )
        .unwrap();

        crate::pr_verify::run_ci_verify_command(
            &mut store,
            false,
            "full".to_string(),
            proj_dir.clone(),
            None,
            None,
            false,
            None,
        )
        .unwrap();

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_adversarial_compiler_arg_allowlist_and_custom_target_parsing() {
        // 1. Strict allowlist accepts safe Lean compiler flags
        for ok_arg in [
            "-DautoImplicit=false",
            "-Dpp.unicode.fun=true",
            "-DmaxHeartbeats=400000",
            "-j4",
            "--threads=4",
            "--tstack=16384",
            "--json",
            "-q",
            "--quiet",
        ] {
            assert!(
                is_allowed_lean_arg(ok_arg),
                "expected safe arg `{}` to be allowed",
                ok_arg
            );
        }

        // 2. Strict allowlist rejects attached short flags, abbreviated long options, and positional args
        for bad_arg in [
            "-ofoo.olean",
            "-c/tmp/evil.c",
            "-ibaz.ilean",
            "-R/tmp",
            "--load-dyn=evil.so",
            "--plug=evil.so",
            "--setup=fake.json",
            "--run",
            "-v",
            "--version",
            "positional.lean",
            "-D=true",
            "-Dfoo=",
            "-Dfoo=bar\nbaz",
            "-j0",
            "--threads=0",
        ] {
            assert!(
                !is_allowed_lean_arg(bad_arg),
                "expected unsafe/unknown arg `{}` to be rejected",
                bad_arg
            );
        }

        let dir = make_temp_test_dir("adv_custom_target_with_ext");
        fs::create_dir_all(dir.join(".lake/build/lib")).unwrap();
        fs::write(dir.join(".lake/build/lib/libfoo.a"), b"!<arch>\n").unwrap();
        let lf = dir.join("lakefile.lean");
        fs::write(
            &lf,
            "import Lake\nopen Lake DSL\npackage p\nextern_lib libfoo pkg := do\n  pure ()\ntarget custom_gen pkg : FilePath := do\n  pure ()\nlean_lib A\n",
        )
        .unwrap();
        let pkg = parse_lakefile_lean(&dir, &lf, true).unwrap();
        assert_eq!(pkg.custom_targets, ["custom_gen"]);
        assert_eq!(pkg.extern_libs[0].name, "libfoo");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_adversarial_toolchain_resolution_and_untrusted_env_isolation() {
        let dir = make_temp_test_dir("adv_toolchain");
        fs::write(
            dir.join("lakefile.toml"),
            "name = \"adv_tc\"\n[[lean_lib]]\nname = \"Adv\"\n",
        )
        .unwrap();

        // 1. Specific non-existent toolchain MUST fail closed without falling back to PATH `lean` or `spawn_lake_env`
        let err_missing =
            resolve_toolchain_compiler_with_trust(&dir, "leanprover/lean4:v99.99.99", false)
                .unwrap_err()
                .to_string();
        assert!(
            err_missing.contains("v99.99.99") && err_missing.contains("fail-closed"),
            "unexpected error for missing toolchain: {}",
            err_missing
        );

        // 2. Substring prefix directory (`v4.36.0-rc1`) is NOT matched for `v4.36.0`
        let fake_elan = dir.join("fake_elan");
        let rc_bin = fake_elan.join("toolchains/leanprover--lean4---v4.36.0-rc1/bin/lean");
        assert!(
            !path_has_toolchain_component(&rc_bin, "leanprover--lean4---v4.36.0"),
            "substring prefix directory must not match exact path component"
        );
        let exact_bin = fake_elan.join("toolchains/leanprover--lean4---v4.36.0/bin/lean");
        assert!(
            path_has_toolchain_component(&exact_bin, "leanprover--lean4---v4.36.0"),
            "exact path component must match"
        );

        // 3. Symlink to `.elan/bin/lean` (where `lean` is a hardlink or regular file, not a symlink to `elan`)
        // MUST be detected by `path_is_elan_proxy_bin` via canonicalized component check.
        let fake_dot_elan_bin = dir.join(".elan/bin");
        fs::create_dir_all(&fake_dot_elan_bin).unwrap();
        let fake_proxy = fake_dot_elan_bin.join("lean");
        fs::write(&fake_proxy, b"#!/bin/sh\n").unwrap();
        assert!(path_is_elan_proxy_bin(&fake_proxy));
        #[cfg(unix)]
        {
            let usr_local_bin = dir.join("usr_local_bin");
            fs::create_dir_all(&usr_local_bin).unwrap();
            let sym_lean = usr_local_bin.join("lean");
            std::os::unix::fs::symlink(&fake_proxy, &sym_lean).unwrap();
            assert!(
                path_is_elan_proxy_bin(&sym_lean),
                "symlink pointing into .elan/bin/lean must be detected as elan proxy"
            );
        }

        // 4. `v4.31.0` with only `v4.36.0` installed fails closed unless `TURBO_LEAN_ALLOW_TOOLCHAIN_FALLBACK=1`
        {
            let _env_guard = native_build_env_guard();
            let _bwrap_guard = BWRAP_TEST_ENV_LOCK
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            let prev_fallback = std::env::var_os("TURBO_LEAN_ALLOW_TOOLCHAIN_FALLBACK");
            let prev_strict = std::env::var_os("TURBO_LEAN_STRICT_TOOLCHAIN");
            let prev_elan = std::env::var_os("ELAN_HOME");
            let prev_extra = std::env::var_os("TURBO_LEAN_ELAN_ROOTS");

            let (_, _, real_lib_lean, _) =
                resolve_toolchain_compiler_with_trust(&dir, "leanprover/lean4:v4.36.0", false)
                    .expect("resolve installed v4.36.0 toolchain");
            let real_elan_root = real_lib_lean
                .ancestors()
                .nth(4)
                .expect("elan root from lib/lean")
                .to_path_buf();

            let isolated_elan = dir.join("only_v435_elan");
            fs::create_dir_all(isolated_elan.join("toolchains")).unwrap();
            #[cfg(unix)]
            std::os::unix::fs::symlink(
                real_elan_root.join("toolchains/leanprover--lean4---v4.36.0"),
                isolated_elan.join("toolchains/leanprover--lean4---v4.36.0"),
            )
            .unwrap();
            let isolated_home = dir.join("isolated/a/b/home");
            fs::create_dir_all(&isolated_home).unwrap();
            let prev_home = std::env::var_os("HOME");
            let prev_path = std::env::var_os("PATH");

            unsafe {
                std::env::remove_var("TURBO_LEAN_ALLOW_TOOLCHAIN_FALLBACK");
                std::env::remove_var("TURBO_LEAN_STRICT_TOOLCHAIN");
                std::env::set_var("ELAN_HOME", &isolated_elan);
                std::env::set_var("HOME", &isolated_home);
                std::env::set_var("PATH", "/usr/bin:/bin");
                std::env::remove_var("TURBO_LEAN_ELAN_ROOTS");
            }

            let isolated_roots = vec![isolated_elan.clone()];
            let err_v431 = resolve_toolchain_compiler_with_roots(
                &dir,
                "leanprover/lean4:v4.31.0",
                false,
                Some(&isolated_roots),
            )
            .unwrap_err()
            .to_string();
            assert!(
                err_v431.contains(
                    "Could not locate installed `lean` compiler binary matching toolchain"
                ) && err_v431.contains("v4.31.0")
                    && err_v431.contains("fail-closed"),
                "expected v4.31.0 without fallback opt-in to fail closed, got: {err_v431}"
            );

            unsafe {
                std::env::set_var("TURBO_LEAN_ALLOW_TOOLCHAIN_FALLBACK", "1");
            }
            let (fb_bin, fb_gh, _, _) = resolve_toolchain_compiler_with_roots(
                &dir,
                "leanprover/lean4:v4.31.0",
                false,
                Some(&isolated_roots),
            )
            .expect("TURBO_LEAN_ALLOW_TOOLCHAIN_FALLBACK=1 restores fleet fallback");
            assert!(
                fb_bin
                    .to_string_lossy()
                    .contains("leanprover--lean4---v4.36.0"),
                "expected v4.36.0 fallback binary, got: {}",
                fb_bin.display()
            );

            // 5. Hard-block `.olean` v2 githash skew and missing/sentinel githashes
            let init_olean = real_lib_lean.join("Init.olean");
            assert!(
                is_verified_toolchain_olean_file(&real_lib_lean, Some(&fb_gh), &init_olean),
                "matching real githash must verify toolchain Init.olean"
            );
            assert!(
                !is_verified_toolchain_olean_file(&real_lib_lean, None, &init_olean),
                "None githash must fail closed"
            );
            assert!(
                !is_verified_toolchain_olean_file(
                    &real_lib_lean,
                    Some("lean-not-installed"),
                    &init_olean
                ),
                "sentinel githash must fail closed"
            );
            assert!(
                !is_verified_toolchain_olean_file(
                    &real_lib_lean,
                    Some("0000000000000000000000000000000000000000"),
                    &init_olean
                ),
                "mismatched githash must fail closed"
            );

            unsafe {
                match prev_fallback {
                    Some(v) => std::env::set_var("TURBO_LEAN_ALLOW_TOOLCHAIN_FALLBACK", v),
                    None => std::env::remove_var("TURBO_LEAN_ALLOW_TOOLCHAIN_FALLBACK"),
                }
                match prev_strict {
                    Some(v) => std::env::set_var("TURBO_LEAN_STRICT_TOOLCHAIN", v),
                    None => std::env::remove_var("TURBO_LEAN_STRICT_TOOLCHAIN"),
                }
                match prev_elan {
                    Some(v) => std::env::set_var("ELAN_HOME", v),
                    None => std::env::remove_var("ELAN_HOME"),
                }
                match prev_extra {
                    Some(v) => std::env::set_var("TURBO_LEAN_ELAN_ROOTS", v),
                    None => std::env::remove_var("TURBO_LEAN_ELAN_ROOTS"),
                }
                match prev_home {
                    Some(v) => std::env::set_var("HOME", v),
                    None => std::env::remove_var("HOME"),
                }
                match prev_path {
                    Some(v) => std::env::set_var("PATH", v),
                    None => std::env::remove_var("PATH"),
                }
            }
        }

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_adversarial_cas_key_dep_digest_validation_and_ambiguous_or_same_mtime_deps() {
        let _env_guard = native_build_env_guard();
        let _bwrap_guard = BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = make_temp_test_dir("adv_cas_and_deps");
        let store_dir = dir.join("store");
        let proj_dir = dir.join("proj");
        let dep1_dir = proj_dir.join(".lake/packages/dep_one");
        let dep2_dir = proj_dir.join(".lake/packages/dep_two");
        fs::create_dir_all(dep1_dir.join("Shared")).unwrap();
        fs::create_dir_all(dep2_dir.join("Shared")).unwrap();
        fs::create_dir_all(proj_dir.join("App")).unwrap();
        fs::write(
            proj_dir.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )
        .unwrap();
        fs::write(
            dep1_dir.join("lakefile.toml"),
            "name = \"dep_one\"\n[[lean_lib]]\nname = \"SharedOne\"\nroots = [\"Shared.Util\"]\n",
        )
        .unwrap();
        fs::write(
            dep2_dir.join("lakefile.toml"),
            "name = \"dep_two\"\n[[lean_lib]]\nname = \"SharedTwo\"\nroots = [\"Shared.Util\"]\n",
        )
        .unwrap();
        fs::write(
            dep1_dir.join("Shared/Util.lean"),
            "namespace Shared\ndef v : Nat := 1\nend Shared\n",
        )
        .unwrap();
        fs::write(
            dep2_dir.join("Shared/Util.lean"),
            "namespace Shared\ndef v : Nat := 2\nend Shared\n",
        )
        .unwrap();
        let manifest_ambig = r#"{
  "version": "1.2.0",
  "packagesDir": ".lake/packages",
  "packages": [
    { "type": "path", "name": "dep_one", "dir": ".lake/packages/dep_one", "configFile": "lakefile.toml", "inherited": false },
    { "type": "path", "name": "dep_two", "dir": ".lake/packages/dep_two", "configFile": "lakefile.toml", "inherited": false }
  ],
  "name": "app_pkg",
  "lakeDir": ".lake",
  "fixedToolchain": false
}"#;
        fs::write(proj_dir.join("lake-manifest.json"), manifest_ambig).unwrap();
        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"app_pkg\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nroots = [\"App.Main\"]\n",
        )
        .unwrap();
        fs::write(
            proj_dir.join("App/Main.lean"),
            "import Shared.Util\ndef m : Nat := Shared.v\n",
        )
        .unwrap();

        // 1. Ambiguous module import across two dependency packages MUST fail closed
        let cfg_ambig = resolve_project_config(&proj_dir).unwrap();
        let ambig_err = build_module_dag(&cfg_ambig, &[]).unwrap_err().to_string();
        assert!(
            ambig_err.contains("Ambiguous module import `Shared.Util`"),
            "expected ambiguous import error, got: {}",
            ambig_err
        );

        // 2. Remove `dep_two` so `Shared.Util` is unambiguous in `dep_one`
        let manifest_single = r#"{
  "version": "1.2.0",
  "packagesDir": ".lake/packages",
  "packages": [
    { "type": "path", "name": "dep_one", "dir": ".lake/packages/dep_one", "configFile": "lakefile.toml", "inherited": false }
  ],
  "name": "app_pkg",
  "lakeDir": ".lake",
  "fixedToolchain": false
}"#;
        fs::write(proj_dir.join("lake-manifest.json"), manifest_single).unwrap();
        let cfg = resolve_project_config(&proj_dir).unwrap();
        let dag = build_module_dag(&cfg, &[]).unwrap();
        let main_node = dag.nodes.get("App.Main").unwrap();

        // 3. `compute_module_cas_key` rejects duplicate, unsorted, incomplete, or extra dependency digest vectors
        let err_dup = compute_module_cas_key(
            &cfg,
            main_node,
            &[
                ("Shared.Util".to_string(), "h1".to_string()),
                ("Shared.Util".to_string(), "h1".to_string()),
            ],
            false,
        )
        .unwrap_err()
        .to_string();
        assert!(err_dup.contains("unsorted or duplicate"));

        let err_unsorted = compute_module_cas_key(
            &cfg,
            main_node,
            &[
                ("Z.Mod".to_string(), "h2".to_string()),
                ("Shared.Util".to_string(), "h1".to_string()),
            ],
            false,
        )
        .unwrap_err()
        .to_string();
        assert!(err_unsorted.contains("unsorted or duplicate"));

        let err_missing_dep = compute_module_cas_key(&cfg, main_node, &[], false)
            .unwrap_err()
            .to_string();
        assert!(err_missing_dep.contains("missing required dependency"));

        let err_extra_dep = compute_module_cas_key(
            &cfg,
            main_node,
            &[
                ("Shared.Util".to_string(), "h1".to_string()),
                ("Z.UnrelatedExtraDep".to_string(), "h2".to_string()),
            ],
            false,
        )
        .unwrap_err()
        .to_string();
        assert!(
            err_extra_dep.contains("unexpected extra dependency"),
            "expected extra dependency to be rejected, got: {}",
            err_extra_dep
        );

        // 4. Same-mtime source replacement in `dep_one` (`Shared/Util.lean`) is detected by `.turbo_verified_sources.json` content hash
        let mut store = TurboStore::open(Some(&store_dir)).unwrap();
        let rep1 = build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .unwrap();
        assert_eq!(rep1.modules_compiled, 2);

        let util_src = dep1_dir.join("Shared/Util.lean");
        let orig_mtime = fs::metadata(&util_src).unwrap().modified().unwrap();
        fs::write(
            &util_src,
            "namespace Shared\ndef v : Nat := 42\nend Shared\n",
        )
        .unwrap();
        // Force `Shared/Util.lean` back to its exact previous modification timestamp
        if let Ok(f) = fs::File::options().write(true).open(&util_src) {
            let _ = f.set_modified(orig_mtime);
        }
        let rep2 = build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .unwrap();
        assert_eq!(
            rep2.modules_compiled, 2,
            "same-mtime source change in dep_one must invalidate Shared.Util and App.Main"
        );

        // 5. H5: When `is_untrusted = true`, pre-existing `.olean` and `.turbo_verified_sources.json` in `dep_one`
        // are NEVER trusted from the checkout; `Shared.Util` is added to `dag.nodes` instead of `external_olean_deps`.
        let dag_untrusted = build_module_dag_with_trust(&cfg, &[], true).unwrap();
        assert!(
            dag_untrusted.nodes.contains_key("Shared.Util"),
            "untrusted DAG must include dependency package module Shared.Util as a DAG node"
        );
        let main_untrusted = dag_untrusted.nodes.get("App.Main").unwrap();
        assert!(
            main_untrusted.external_olean_deps.is_empty(),
            "untrusted DAG must not trust checkout external_olean_deps"
        );

        // 6. H6 & HIGH 1: Verify `build_module_compile_command` places `--setenv LEAN_PATH ...` before `cfg.lean_bin`
        // and `-M 4096` after `cfg.lean_bin`.
        let dummy_tmp = proj_dir.join(".lake/build/.turbo_test_tmp");
        fs::create_dir_all(&dummy_tmp).unwrap();
        let (lp_env, ld_env) = build_lean_search_path(&cfg, true);
        let cmd_bwrap = build_module_compile_command(
            &cfg,
            main_untrusted,
            &dummy_tmp,
            &dummy_tmp.join("App/Main.olean"),
            &dummy_tmp.join("App/Main.ilean"),
            &dummy_tmp.join("App/Main.c"),
            &dummy_tmp.join("App/Main.setup.json"),
            &lp_env,
            &ld_env,
            true,
            Some(Path::new("/usr/bin/bwrap")),
            1,
        )
        .unwrap();
        assert_eq!(
            cmd_bwrap.get_program(),
            std::ffi::OsStr::new("/usr/bin/bwrap")
        );
        let args: Vec<String> = cmd_bwrap
            .get_args()
            .map(|a| a.to_string_lossy().to_string())
            .collect();
        let pos_clearenv = args.iter().position(|a| a == "--clearenv").unwrap();
        let pos_setenv_lp = args
            .windows(3)
            .position(|w| w[0] == "--setenv" && w[1] == "LEAN_PATH" && w[2] == lp_env)
            .expect("bwrap command must contain `--setenv LEAN_PATH <lp_env>`");
        let pos_lean_bin = args
            .iter()
            .position(|a| a == &cfg.lean_bin.to_string_lossy())
            .expect("bwrap command must contain lean_bin");
        let pos_mem = args
            .windows(2)
            .position(|w| w[0] == "-M" && w[1] == "4096")
            .expect("lean args must contain `-M 4096`");
        assert!(
            pos_clearenv < pos_setenv_lp && pos_setenv_lp < pos_lean_bin && pos_lean_bin < pos_mem,
            "expected --clearenv < --setenv LEAN_PATH < lean_bin < -M 4096, got args: {:?}",
            args
        );

        // 7. M7: When `is_untrusted = true` and `bwrap_bin` is `None`, `build_module_compile_command`
        // unconditionally fails closed even if `TURBO_LEAN_ALLOW_NO_BWRAP_IN_CONTAINER=1` is set in env.
        std::env::set_var("TURBO_LEAN_ALLOW_NO_BWRAP_IN_CONTAINER", "1");
        let err_no_bwrap = build_module_compile_command(
            &cfg,
            main_untrusted,
            &dummy_tmp,
            &dummy_tmp.join("App/Main.olean"),
            &dummy_tmp.join("App/Main.ilean"),
            &dummy_tmp.join("App/Main.c"),
            &dummy_tmp.join("App/Main.setup.json"),
            &lp_env,
            &ld_env,
            true,
            None,
            1,
        )
        .unwrap_err()
        .to_string();
        std::env::remove_var("TURBO_LEAN_ALLOW_NO_BWRAP_IN_CONTAINER");
        assert!(
            err_no_bwrap.contains("requires a working bubblewrap"),
            "expected fail-closed error when bwrap is missing, got: {}",
            err_no_bwrap
        );
        // Also verify untrusted search path validation rejects `..` or unbound paths in `lean_path_env`.
        let err_bad_lp = build_module_compile_command(
            &cfg,
            main_untrusted,
            &dummy_tmp,
            &dummy_tmp.join("App/Main.olean"),
            &dummy_tmp.join("App/Main.ilean"),
            &dummy_tmp.join("App/Main.c"),
            &dummy_tmp.join("App/Main.setup.json"),
            "/tmp/unbound_evil_lean_path",
            &ld_env,
            true,
            Some(Path::new("/usr/bin/bwrap")),
            1,
        )
        .unwrap_err()
        .to_string();
        assert!(
            err_bad_lp.contains("Invalid or unbound search path entry"),
            "expected unbound search path rejection, got: {}",
            err_bad_lp
        );

        // 8. Execute a real 2-module untrusted build (`Shared.Util` + `App.Main`) through an executable `bwrap` shim.
        let fake_bwrap = ScopedTestBwrapOverride::write_fake_bwrap_script(&dir).unwrap();
        let mut untrusted_store = TurboStore::open(Some(&dir.join("untrusted_store"))).unwrap();
        let rep_untrusted = {
            let _bwrap_guard =
                ScopedTestBwrapOverride::set(fake_bwrap.to_string_lossy().into_owned());
            build_project_modules_native(
                &mut untrusted_store,
                &proj_dir,
                &["App:c".to_string()],
                "untrusted:pr",
                1,
                true,
                true,
                None,
            )
            .unwrap()
        };
        assert!(
            rep_untrusted.bwrap_used
                && rep_untrusted.modules_compiled == 2
                && main_untrusted.c_path.is_file()
        );

        // 9. When rebuilding with `needs_c = false`, stale `Main.c` is removed, and failed staging leaves destination untouched.
        {
            let _bwrap_guard =
                ScopedTestBwrapOverride::set(fake_bwrap.to_string_lossy().into_owned());
            build_project_modules_native(
                &mut untrusted_store,
                &proj_dir,
                &[],
                "untrusted:pr",
                1,
                true,
                true,
                None,
            )
            .unwrap();
        }
        assert!(!main_untrusted.c_path.exists());
        let orig_olean_bytes = fs::read(&main_untrusted.olean_path).unwrap();
        let orig_ilean_bytes = fs::read(&main_untrusted.ilean_path).unwrap();
        let bad_tmp = proj_dir.join(".lake/build/.turbo_bad_pub_tmp");
        fs::create_dir_all(bad_tmp.join("App")).unwrap();
        fs::write(bad_tmp.join("App/Main.olean"), b"corrupt_olean").unwrap();
        #[cfg(unix)]
        std::os::unix::fs::symlink("/etc/passwd", bad_tmp.join("App/Main.ilean")).unwrap();
        let pub_from_tmp = |tmp_root: &Path| {
            publish_module_artifacts_atomic(
                tmp_root,
                main_untrusted,
                &tmp_root.join("App/Main.olean"),
                &tmp_root.join("App/Main.ilean"),
                &tmp_root.join("App/Main.olean.server"),
                &tmp_root.join("App/Main.olean.private"),
                &tmp_root.join("App/Main.ir"),
                &tmp_root.join("App/Main.ir.sig"),
                &tmp_root.join("App/Main.c"),
            )
        };
        assert!(pub_from_tmp(&bad_tmp).is_err());
        assert_eq!(
            fs::read(&main_untrusted.olean_path).unwrap(),
            orig_olean_bytes
        );

        // 10. Phase 2 second-rename failure rollback + stale artifact restoration + inconsistent state reporting.
        let bad_tmp2 = proj_dir.join(".lake/build/.turbo_bad_pub_tmp2");
        fs::create_dir_all(bad_tmp2.join("App")).unwrap();
        fs::write(bad_tmp2.join("App/Main.olean"), b"corrupt_phase2_olean").unwrap();
        fs::write(bad_tmp2.join("App/Main.ilean"), b"corrupt_phase2_ilean").unwrap();
        fs::create_dir_all(main_untrusted.c_path.parent().unwrap()).unwrap();
        fs::write(&main_untrusted.c_path, b"pre_existing_c_bytes").unwrap();
        fs::remove_file(&main_untrusted.ilean_path).unwrap();
        fs::create_dir_all(main_untrusted.ilean_path.join("blocker_subfile")).unwrap();
        assert!(pub_from_tmp(&bad_tmp2).is_err());
        assert_eq!(
            fs::read(&main_untrusted.olean_path).unwrap(),
            orig_olean_bytes
        );
        assert_eq!(
            fs::read(&main_untrusted.c_path).unwrap(),
            b"pre_existing_c_bytes"
        );
        let _ = fs::remove_file(&main_untrusted.c_path);
        let fake_backup = main_untrusted
            .ilean_path
            .parent()
            .unwrap()
            .join(".turbo_test_unrestorable_backup");
        fs::write(&fake_backup, &orig_ilean_bytes).unwrap();
        let rb_err = rollback_publish_state(
            main_untrusted,
            true,
            &[],
            &[BackupRecord {
                dst_path: main_untrusted.ilean_path.clone(),
                backup_file: Some((
                    fake_backup.clone(),
                    blake3::hash(&orig_ilean_bytes),
                    orig_ilean_bytes.len() as u64,
                )),
            }],
        )
        .unwrap_err()
        .to_string();
        let _ = fs::remove_file(&fake_backup);
        assert!(
            rb_err.contains("publication state potentially inconsistent")
                && rb_err.contains("failed to restore")
                && rb_err.contains("artifact cleanup failed"),
            "{rb_err}"
        );
        assert!(!main_untrusted.olean_path.exists());
        assert!(main_untrusted.ilean_path.join("blocker_subfile").is_dir());
        let _ = fs::remove_dir_all(&main_untrusted.ilean_path);
        fs::write(&main_untrusted.olean_path, &orig_olean_bytes).unwrap();
        fs::write(&main_untrusted.ilean_path, &orig_ilean_bytes).unwrap();

        // 10b. Stale `.ltar`, `.ltar.hash`, `.bc`, and `.bc.hash` cleanup is transactional inside
        // `publish_module_artifacts_atomic`: when all are regular files, publication removes all four;
        // when Phase 2b fails (e.g. a non-empty directory at `Main.bc.hash`), publication fails and
        // rolls back pre-existing `.olean`, `.ilean`, `.ltar`, and `.ltar.hash` cleanly.
        let dst_ltar = main_untrusted.c_path.with_extension("ltar");
        let dst_ltar_hash = PathBuf::from(format!("{}.hash", dst_ltar.display()));
        let dst_bc = main_untrusted.c_path.with_extension("bc");
        let dst_bc_hash = PathBuf::from(format!("{}.hash", dst_bc.display()));
        fs::create_dir_all(dst_ltar.parent().unwrap()).unwrap();
        fs::write(&dst_ltar, b"stale_ltar_bytes").unwrap();
        fs::write(&dst_ltar_hash, b"0123456789abcdef").unwrap();
        fs::create_dir_all(dst_bc_hash.join("blocker_subfile")).unwrap();
        let bad_tmp3 = proj_dir.join(".lake/build/.turbo_bad_pub_tmp3");
        fs::create_dir_all(bad_tmp3.join("App")).unwrap();
        fs::write(bad_tmp3.join("App/Main.olean"), b"corrupt_phase2b_olean").unwrap();
        fs::write(bad_tmp3.join("App/Main.ilean"), b"corrupt_phase2b_ilean").unwrap();
        let phase2b_err = pub_from_tmp(&bad_tmp3).unwrap_err();
        let phase2b_msg = format!("{:#}", phase2b_err);
        assert!(
            phase2b_msg.contains("Failed to remove stale companion artifact"),
            "unexpected error: {}",
            phase2b_msg
        );
        assert_eq!(
            fs::read(&main_untrusted.olean_path).unwrap(),
            orig_olean_bytes
        );
        assert_eq!(
            fs::read(&main_untrusted.ilean_path).unwrap(),
            orig_ilean_bytes
        );
        assert_eq!(fs::read(&dst_ltar).unwrap(), b"stale_ltar_bytes");
        assert_eq!(fs::read(&dst_ltar_hash).unwrap(), b"0123456789abcdef");
        assert!(!validate_materialized_module_artifacts(
            main_untrusted,
            false
        ));
        let _ = fs::remove_dir_all(&dst_bc_hash);
        fs::write(&dst_bc, b"stale_bc_bytes").unwrap();
        fs::write(&dst_bc_hash, b"fedcba9876543210").unwrap();
        let good_tmp3 = proj_dir.join(".lake/build/.turbo_good_pub_tmp3");
        fs::create_dir_all(good_tmp3.join("App")).unwrap();
        fs::write(good_tmp3.join("App/Main.olean"), &orig_olean_bytes).unwrap();
        fs::write(good_tmp3.join("App/Main.ilean"), &orig_ilean_bytes).unwrap();
        pub_from_tmp(&good_tmp3).unwrap();
        assert!(!dst_ltar.exists());
        assert!(!dst_ltar_hash.exists());
        assert!(!dst_bc.exists());
        assert!(!dst_bc_hash.exists());
        assert!(validate_materialized_module_artifacts(
            main_untrusted,
            false
        ));

        // 11. Verify Lake `.hash` and `.trace` sidecars + bit-exact Lake MurmurHash64A parity
        assert_eq!(
            format!("{:016x}", lake_hash_text("-DautoImplicit=false")),
            "4a85acb881fd49d0"
        );
        assert_eq!(
            format!("{:016x}", lake_hash_name("TurboLean.Assembler")),
            "6f4e7ca5f8ee9bd1"
        );
        assert_eq!(
            format!("{:016x}", lake_hash_pkg_id("turbo-lean-proofs")),
            "537b25143adc2c3f"
        );
        assert_eq!(
            format!(
                "{:016x}",
                lake_hash_bytes(b"eb6cafb7290e8bd5f2937522d8d804f58f02bafc")
            ),
            "407ce514b71d5a10"
        );
        let expected_main_dig =
            compute_olean_artifact_set_digest(&main_untrusted.olean_path).unwrap();
        let write_hashes = |art: &str, aud: Option<&str>, clean: bool| {
            write_lake_module_hashes_and_trace(
                &cfg,
                &dag_untrusted,
                main_untrusted,
                art,
                aud,
                clean,
            )
        };
        write_hashes(&expected_main_dig, Some(&expected_main_dig), true).unwrap();
        let olean_hash_p = PathBuf::from(format!("{}.hash", main_untrusted.olean_path.display()));
        let ilean_hash_p = PathBuf::from(format!("{}.hash", main_untrusted.ilean_path.display()));
        let trace_p = main_untrusted.olean_path.with_extension("trace");
        assert!(olean_hash_p.is_file() && fs::read_to_string(&olean_hash_p).unwrap().len() == 16);
        assert!(ilean_hash_p.is_file() && fs::read_to_string(&ilean_hash_p).unwrap().len() == 16);
        let trace_val: serde_json::Value =
            serde_json::from_slice(&fs::read(&trace_p).unwrap()).unwrap();
        assert!(
            trace_val["schemaVersion"] == "2025-09-10"
                && trace_val["depHash"].as_str().unwrap_or_default().len() == 16
        );
        assert!(write_hashes("mismatch_digest", Some(&expected_main_dig), true).is_err());
        assert!(!olean_hash_p.exists() && !ilean_hash_p.exists() && !trace_p.exists());
        assert!(write_hashes(&expected_main_dig, Some(&expected_main_dig), false).is_err());
        assert!(write_hashes(&expected_main_dig, Some("tampered_audit_digest"), true).is_err());
        assert!(write_hashes(&expected_main_dig, None, true).is_err());
        let shared_node = dag_untrusted.nodes.get("Shared.Util").unwrap();
        let shared_hash_p = PathBuf::from(format!("{}.hash", shared_node.olean_path.display()));
        let orig_shared_hash = fs::read_to_string(&shared_hash_p).unwrap();
        fs::write(&shared_hash_p, "0000000000000000").unwrap();
        assert!(write_hashes(&expected_main_dig, Some(&expected_main_dig), true).is_err());
        fs::write(&shared_hash_p, &orig_shared_hash).unwrap();
        let orig_main_src = fs::read_to_string(&main_untrusted.src_path).unwrap();
        fs::write(
            &main_untrusted.src_path,
            "import Shared.Util\ntheorem bad : False := sorry\n",
        )
        .unwrap();
        assert!(write_hashes(&expected_main_dig, Some(&expected_main_dig), true).is_err());
        fs::write(&main_untrusted.src_path, &orig_main_src).unwrap();
        fs::remove_file(&main_untrusted.olean_path).unwrap();
        assert!(write_hashes(&expected_main_dig, Some(&expected_main_dig), true).is_err());

        fs::write(proj_dir.join("App/Empty.lean"), b"").unwrap();
        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"app_pkg\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nroots = [\"App.Main\", \"App.Empty\"]\n",
        )
        .unwrap();
        let rep_empty = build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .unwrap();
        assert!(rep_empty.modules_compiled >= 1);
        let cfg_empty = resolve_project_config(&proj_dir).unwrap();
        let dag_empty = build_module_dag(&cfg_empty, &[]).unwrap();
        let empty_node = dag_empty.nodes.get("App.Empty").unwrap();
        assert!(
            empty_node.olean_path.is_file()
                && empty_node.olean_path.with_extension("trace").is_file()
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_lean_args_allowlist_and_per_target_resolution() {
        assert!(is_allowed_lean_arg("-DmaxHeartbeats=4000000"));
        assert!(!is_allowed_lean_arg(" -DautoImplicit=false "));
        assert!(is_allowed_lean_arg("-j8"));
        assert!(is_allowed_lean_arg("--threads=16"));
        assert!(is_allowed_lean_arg("--tstack=262144"));
        assert!(is_allowed_lean_arg("--json"));
        assert!(is_allowed_lean_arg("-q"));
        assert!(is_allowed_lean_arg("--quiet"));

        assert!(!is_allowed_lean_arg(""));
        assert!(!is_allowed_lean_arg("Foo.lean"));
        assert!(!is_allowed_lean_arg("-Dwarn.sorry=false"));
        assert!(!is_allowed_lean_arg("-D"));
        assert!(!is_allowed_lean_arg("-D=1"));
        assert!(!is_allowed_lean_arg("-Dfoo="));
        assert!(!is_allowed_lean_arg("-Dbad$key=1"));
        assert!(!is_allowed_lean_arg("-Dfoo=bar\nbaz"));
        assert!(!is_allowed_lean_arg("-ofoo.olean"));
        assert!(!is_allowed_lean_arg("--plugin=evil.so"));
        assert!(!is_allowed_lean_arg("--load-dynlib=evil.so"));
        assert!(!is_allowed_lean_arg("--run"));
        assert!(!is_allowed_lean_arg("-j0"));
        assert!(!is_allowed_lean_arg("-j65"));

        assert_eq!(
            filter_allowed_lean_args(["--json", " -q ", "--quiet", "-DautoImplicit=false"]),
            vec!["-DautoImplicit=false".to_string()]
        );
        assert!(compute_lean_args_digest(&["--json".to_string()]).is_err());
        assert!(compute_lean_args_digest(&[" -DautoImplicit=false ".to_string()]).is_err());
        assert_eq!(compute_lean_args_digest(&[]).unwrap(), None);
        assert!(compute_lean_args_digest(&[
            "--plugin=evil.so".to_string(),
            "pos.lean".to_string()
        ])
        .is_err());
        let d_hb_4m = compute_lean_args_digest(&["-DmaxHeartbeats=4000000".to_string()]).unwrap();
        let d_hb_200k = compute_lean_args_digest(&["-DmaxHeartbeats=200000".to_string()]).unwrap();
        assert_ne!(d_hb_4m, d_hb_200k);

        let dir = make_temp_test_dir("per_target_lean_args");
        fs::create_dir_all(dir.join("Fast")).unwrap();
        fs::create_dir_all(dir.join("Heavy")).unwrap();
        let fast_file = dir.join("Fast/Basic.lean");
        let heavy_file = dir.join("Heavy/Big.lean");
        fs::write(&fast_file, "def x : Nat := 1\n").unwrap();
        fs::write(&heavy_file, "def y : Nat := 2\n").unwrap();

        fs::write(
            dir.join("lakefile.toml"),
            r#"name = "unsafe_opts"
moreLeanArgs = ["--plugin=evil.so"]
[[lean_lib]]
name = "Fast"
roots = ["Fast"]
"#,
        )
        .unwrap();
        assert!(resolve_package_config(&dir, false).is_err());
        assert!(try_resolve_lean_args_for_path(&dir, Some(&fast_file)).is_err());
        fs::write(
            dir.join("lakefile.toml"),
            "name = \"dropped\"\nmoreLeanArgs = [\"--json\", \"-q\"]\n",
        )
        .unwrap();
        assert!(try_resolve_lean_args_for_path(&dir, None).is_err());
        fs::write(
            dir.join("lakefile.toml"),
            r#"name = "padded"
moreLeanArgs = [" -DautoImplicit=false "]
"#,
        )
        .unwrap();
        assert!(try_resolve_lean_args_for_path(&dir, None).is_err());

        fs::write(
            dir.join("lakefile.toml"),
            r#"name = "demo_opts"
weakLeanArgs = ["-DmaxHeartbeats=300000"]
[leanOptions]
autoImplicit = false

[[lean_lib]]
name = "Heavy"
roots = ["Heavy"]
globs = ["Heavy.+", "Extra.+"]
moreLeanArgs = ["-DmaxHeartbeats=4000000"]

[[lean_lib]]
name = "Fast"
roots = ["Fast"]
"#,
        )
        .unwrap();

        let fast_args = try_resolve_lean_args_for_path(&dir, Some(&fast_file)).unwrap();
        assert_eq!(
            fast_args,
            vec![
                "-DmaxHeartbeats=300000".to_string(),
                "-DautoImplicit=false".to_string()
            ]
        );
        let heavy_args = try_resolve_lean_args_for_path(&dir, Some(&heavy_file)).unwrap();
        assert_eq!(
            heavy_args,
            vec![
                "-DmaxHeartbeats=300000".to_string(),
                "-DmaxHeartbeats=4000000".to_string(),
                "-DautoImplicit=false".to_string(),
            ]
        );
        // Lake ownership: globs select modules outside the roots, and a file no target owns
        // gets package-level flags rather than those of the first lib sharing its src dir.
        fs::create_dir_all(dir.join("Extra")).unwrap();
        let extra_file = dir.join("Extra/Glob.lean");
        let scratch_file = dir.join("Scratch.lean");
        fs::write(&extra_file, "def z : Nat := 3\n").unwrap();
        fs::write(&scratch_file, "def w : Nat := 4\n").unwrap();
        assert_eq!(
            try_resolve_lean_args_for_path(&dir, Some(&extra_file)).unwrap(),
            heavy_args
        );
        assert_eq!(
            try_resolve_lean_args_for_path(&dir, Some(&scratch_file)).unwrap(),
            try_resolve_lean_args_for_path(&dir, None).unwrap()
        );
        assert_eq!(
            try_resolve_lean_args_for_path(&dir, None).unwrap(),
            fast_args
        );
        fs::remove_dir_all(dir).unwrap();
    }
    #[test]
    fn test_lakefile_and_manifest_path_fields_reject_escapes() {
        // P0-5: `irDir = "/abs"` (or `..`) in any package used to send `.c` writes and stale
        // deletes anywhere on the host.
        let dir = make_temp_test_dir("path_escape");
        let tf = dir.join("lakefile.toml");
        let lf = dir.join("lakefile.lean");
        for (field, lean_block) in [
            ("srcDir", "package p where\n  srcDir := {v}\n"),
            ("buildDir", "package p where\n  buildDir := {v}\n"),
            ("leanLibDir", "package p where\n  leanLibDir := {v}\n"),
            ("irDir", "package p where\n  irDir := {v}\n"),
            ("packagesDir", "package p where\n  packagesDir := {v}\n"),
            ("nativeLibDir", "package p where\n  nativeLibDir := {v}\n"),
            ("srcDir", "package p\nlean_lib A where\n  srcDir := {v}\n"),
        ] {
            for bad in ["/tmp/turbo-evil", "../sibling", "src/../../up"] {
                for is_root in [true, false] {
                    let toml = if lean_block.contains("lean_lib") {
                        format!("name = \"p\"\n[[lean_lib]]\nname = \"A\"\n{field} = \"{bad}\"\n")
                    } else {
                        format!("name = \"p\"\n{field} = \"{bad}\"\n")
                    };
                    fs::write(&tf, toml).unwrap();
                    let err = parse_lakefile_toml(&dir, &tf, is_root)
                        .unwrap_err()
                        .to_string();
                    assert!(
                        err.contains(field) && err.contains("relative"),
                        "{field}={bad}: {err}"
                    );
                    let lean = format!(
                        "import Lake\nopen Lake DSL\n{}",
                        lean_block.replace("{v}", &format!("\"{bad}\""))
                    );
                    fs::write(&lf, lean).unwrap();
                    let err = parse_lakefile_lean(&dir, &lf, is_root)
                        .unwrap_err()
                        .to_string();
                    assert!(
                        err.contains(field) && err.contains("relative"),
                        "{field}={bad}: {err}"
                    );
                }
            }
        }
        // Package-relative paths keep working.
        fs::write(
            &tf,
            "name = \"p\"\nsrcDir = \"./src\"\nbuildDir = \"out/build\"\n",
        )
        .unwrap();
        let pkg = parse_lakefile_toml(&dir, &tf, true).unwrap();
        assert_eq!(pkg.build_dir, PathBuf::from("out/build"));
        fs::remove_file(&tf).unwrap();
        fs::remove_file(&lf).unwrap();

        let manifest = |pkgs_dir: &str, pkg: serde_json::Value| {
            let m = serde_json::json!({"version": "1.1.0", "packagesDir": pkgs_dir,
                "packages": [pkg]});
            fs::write(dir.join("lake-manifest.json"), m.to_string()).unwrap();
        };
        let git = |name: &str| serde_json::json!({"type": "git", "name": name, "rev": "0"});
        manifest("/tmp/turbo-evil", git("dep"));
        assert!(parse_lake_manifest(&dir, false).is_err());
        manifest("../up", git("dep"));
        assert!(parse_lake_manifest(&dir, false).is_err());
        manifest(".lake/packages", git("../../escape"));
        assert!(parse_lake_manifest(&dir, false).is_err());
        let mut sub = git("dep");
        sub["subDir"] = "../../escape".into();
        manifest(".lake/packages", sub);
        assert!(parse_lake_manifest(&dir, false).is_err());
        // A `path` dependency on another host project: untrusted builds would publish into it.
        for d in ["../other-project", "/home/victim/project"] {
            manifest(
                ".lake/packages",
                serde_json::json!({"type": "path", "name": "dep", "dir": d}),
            );
            let err = parse_lake_manifest(&dir, true).unwrap_err().to_string();
            assert!(err.contains("`dir`"), "{err}");
            // A trusted workspace may still use a sibling checkout, as Lake does.
            let (_, entries, _) = parse_lake_manifest(&dir, false).unwrap();
            assert_eq!(entries[0].dir, dir.join(d));
        }
        manifest(".lake/packages", git("dep"));
        let (pkgs_dir, entries, _) = parse_lake_manifest(&dir, true).unwrap();
        assert_eq!(pkgs_dir, PathBuf::from(".lake/packages"));
        assert_eq!(entries[0].dir, dir.join(".lake/packages/dep"));
        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn test_untrusted_build_never_writes_outside_the_checkout() {
        // P0-5: a symlinked build directory or a dependency that resolves elsewhere on the host
        // must fail before the first filesystem write.
        let root = make_temp_test_dir("write_escape");
        let proj = root.join("proj");
        let outside = root.join("outside");
        fs::create_dir_all(proj.join("P")).unwrap();
        fs::create_dir_all(&outside).unwrap();
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"p\"\n[[lean_lib]]\nname = \"P\"\nglobs = [\"P.+\"]\n",
        )
        .unwrap();
        fs::write(proj.join("P/A.lean"), "def a : Nat := 1\n").unwrap();
        // Skip only when the host lacks the toolchain; any other resolution error is a failure.
        let tc = "leanprover/lean4:v4.36.0";
        if resolve_toolchain_compiler_with_trust(&proj, tc, true).is_err() {
            eprintln!("skipping: no Lean v4.36.0 toolchain on this host");
            return;
        }
        resolve_project_config_with_trust(&proj, true).unwrap();
        std::os::unix::fs::symlink(&outside, proj.join(".lake")).unwrap();
        let mut store = TurboStore::open(Some(&root.join("store"))).unwrap();
        let err = build_project_modules_native(
            &mut store,
            &proj,
            &[],
            "untrusted:pr",
            1,
            true,
            true,
            None,
        )
        .unwrap_err()
        .to_string();
        assert!(err.contains("fail-closed build path gate"), "{err}");
        assert_eq!(fs::read_dir(&outside).unwrap().count(), 0, "wrote outside");
        // A trusted build keeps following the user's own symlinks.
        let cfg = resolve_project_config(&proj).unwrap();
        let dag = build_module_dag(&cfg, &[]).unwrap();
        let canon = proj.canonicalize().unwrap();
        validate_build_write_dirs(&cfg, &dag, &canon, false).unwrap();
        assert!(validate_build_write_dirs(&cfg, &dag, &canon, true).is_err());
        fs::remove_file(proj.join(".lake")).unwrap();

        // A dependency symlinked to another project on the host.
        let other = root.join("other");
        fs::create_dir_all(other.join("Q")).unwrap();
        fs::write(
            other.join("lakefile.toml"),
            "name = \"q\"\n[[lean_lib]]\nname = \"Q\"\n",
        )
        .unwrap();
        fs::write(other.join("Q.lean"), "def q : Nat := 1\n").unwrap();
        fs::create_dir_all(proj.join(".lake/packages")).unwrap();
        std::os::unix::fs::symlink(&other, proj.join(".lake/packages/q")).unwrap();
        let err = resolve_project_config_with_trust(&proj, true)
            .unwrap_err()
            .to_string();
        assert!(err.contains("outside the workspace"), "{err}");
        resolve_project_config_with_trust(&proj, false).unwrap();
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn test_dependency_lakefile_compile_affecting_config_fails_closed() {
        // P0-6: a dependency's compile-affecting settings used to be skipped silently, so its
        // modules were built differently from Lake yet published with a Lake trace.
        let dir = make_temp_test_dir("dep_fail_closed");
        let tf = dir.join("lakefile.toml");
        let lib = "[[lean_lib]]\nname = \"A\"\n";
        for (top, lib_extra) in [
            ("buildType = \"debug\"\n", ""),
            ("buildType = \"Debug\"\n", ""),
            ("plugins = [\"evil\"]\n", ""),
            ("dynlibs = [\"evil\"]\n", ""),
            ("precompileImports = true\n", ""),
            ("backend = \"llvm\"\n", ""),
            ("extraDepTargets = [\"gen\"]\n", ""),
            ("someFutureKey = 1\n", ""),
            ("\"buildType\" = \"debug\"\n", ""),
            ("", "buildType = \"debug\"\n"),
            ("", "defaultFacets = [\"customFacet\"]\n"),
            ("", "extraDepTargets = [\"gen\"]\n"),
            ("", "someFutureKey = 1\n"),
        ] {
            let src = format!("name = \"d\"\n{top}{lib}{lib_extra}");
            fs::write(&tf, &src).unwrap();
            let err = parse_lakefile_toml(&dir, &tf, true)
                .unwrap_err()
                .to_string();
            assert!(err.contains("fail-closed"), "{src}: {err}");
            let pkg = parse_lakefile_toml(&dir, &tf, false).unwrap();
            let why = pkg.unsupported.clone().or(pkg.libs[0].unsupported.clone());
            assert!(why.is_some(), "dependency accepted `{src}`");
        }
        // A `needs` naming a target is stricter than `unsupported`: it fails closed for a
        // dependency too. This parser reads no `input_file` / `input_dir` declarations out of
        // TOML, so the named input is one nothing hashes, and recording it would leave the
        // digest and staleness callers -- which only resolve the config -- vouching for a stale
        // `.olean`. An empty `needs` still passes for every package (checked below).
        fs::write(&tf, format!("name = \"d\"\n{lib}needs = [\"gen\"]\n")).unwrap();
        for is_root in [true, false] {
            let err = parse_lakefile_toml(&dir, &tf, is_root)
                .unwrap_err()
                .to_string();
            assert!(
                err.contains("fail-closed") && err.contains("needs"),
                "{err}"
            );
        }
        // Lake reads a quoted key as the bare key, so a quoted `moreLeanArgs` applies.
        fs::write(
            &tf,
            format!("name = \"d\"\n\"moreLeanArgs\" = [\"-DautoImplicit=false\"]\n{lib}"),
        )
        .unwrap();
        for is_root in [true, false] {
            let pkg = parse_lakefile_toml(&dir, &tf, is_root).unwrap();
            assert_eq!(pkg.more_lean_args, vec!["-DautoImplicit=false".to_string()]);
        }
        fs::write(
            &tf,
            format!("name = \"d\"\n'moreLeanArgs' = [\"--plugin=x.so\"]\n{lib}"),
        )
        .unwrap();
        assert!(parse_lakefile_toml(&dir, &tf, false).is_err());
        // Settings Lake builds identically with (and metadata) pass for every package.
        fs::write(
            &tf,
            format!(
                "name = \"d\"\nplatformIndependent = false\nbuildType = \"release\"\n\
                 precompileImports = false\ntestRunner = \"T\"\nfixedToolchain = true\n\
                 moreLinkArgs = [\"-lfoo\"]\n{lib}platformIndependent = true\nneeds = []\nlibName = \"a\"\n"
            ),
        )
        .unwrap();
        for is_root in [true, false] {
            let pkg = parse_lakefile_toml(&dir, &tf, is_root).unwrap();
            assert_eq!(pkg.platform_independent, Some(false));
            assert_eq!(pkg.libs[0].platform_independent, Some(true));
            assert!(pkg.unsupported.is_none() && pkg.libs[0].unsupported.is_none());
        }
        fs::remove_file(&tf).unwrap();

        let lf = dir.join("lakefile.lean");
        let head = "import Lake\nopen Lake DSL\n";
        for body in [
            "package d where\n  buildType := .debug\nlean_lib A\n",
            "package d where\n  buildType := BuildType.debug\nlean_lib A\n",
            "package d where\n  precompileImports := true\nlean_lib A\n",
            "package d where\n  bootstrap := true\nlean_lib A\n",
            "package d where\n  someFutureKey := 1\nlean_lib A\n",
            "package d\nlean_lib A where\n  needs := #[gen]\n",
            "package d\nlean_lib A where\n  extraDepTargets := #[`gen]\n",
            "package d\nlean_lib A where\n  defaultFacets := #[LeanLib.customFacet]\n",
            "package d\nlean_lib A where\n  someFutureKey := 1\n",
            "package d\nmeta if true then\n  lean_lib B\nlean_lib A\n",
            "package d\n#eval IO.println \"x\"\nlean_lib A\n",
            "package d\nset_option autoImplicit false\nlean_lib A\n",
            "package d\ninput_file gen where\n  path := \"x\"\nlean_lib A\n",
        ] {
            let src = format!("{head}{body}");
            fs::write(&lf, &src).unwrap();
            let err = parse_lakefile_lean(&dir, &lf, true)
                .unwrap_err()
                .to_string();
            assert!(err.contains("fail-closed"), "{src}: {err}");
            // Syntax the reader cannot follow (e.g. `.debug`) fails to parse for any package.
            match parse_lakefile_lean(&dir, &lf, false) {
                Ok(pkg) => {
                    let why = pkg.unsupported.clone().or(pkg.libs[0].unsupported.clone());
                    assert!(why.is_some(), "dependency accepted `{src}`");
                }
                Err(e) => eprintln!("dependency rejected `{src}`: {e}"),
            }
        }
        // A dependency's update hook may spawn processes; it never runs during a build.
        fs::write(
            &lf,
            format!(
                "{head}package d where\n  platformIndependent := false\n  fixedToolchain := true\n\
                 lean_lib A where\n  platformIndependent := true\npost_update pkg do\n  let _ ← IO.Process.getCurrentDir\n"
            ),
        )
        .unwrap();
        let pkg = parse_lakefile_lean(&dir, &lf, false).unwrap();
        assert_eq!(pkg.platform_independent, Some(false));
        assert_eq!(pkg.libs[0].platform_independent, Some(true));
        assert!(pkg.unsupported.is_none() && pkg.libs[0].unsupported.is_none());
        assert!(parse_lakefile_lean(&dir, &lf, true).is_err());
        // Mathlib as a dependency stays buildable.
        fs::write(
            &lf,
            include_str!("../tests/fixtures/mathlib-0df444a3-lakefile.lean"),
        )
        .unwrap();
        let pkg = parse_lakefile_lean(&dir, &lf, false).unwrap();
        assert_eq!(pkg.unsupported, None);
        assert!(pkg.libs.iter().all(|l| l.unsupported.is_none()));
        assert!(pkg.exes.iter().all(|e| e.unsupported.is_none()));
        let _ = fs::remove_dir_all(&dir);

        // Building (not reusing) a module of such a dependency fails closed.
        let proj = make_temp_test_dir("dep_fail_closed_dag");
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"app\"\n[[lean_lib]]\nname = \"App\"\n",
        )
        .unwrap();
        fs::write(proj.join("App.lean"), "import Dep\ndef app : Nat := 1\n").unwrap();
        let dep = proj.join(".lake/packages/dep");
        fs::create_dir_all(&dep).unwrap();
        fs::write(
            dep.join("lakefile.toml"),
            "name = \"dep\"\nbuildType = \"debug\"\n[[lean_lib]]\nname = \"Dep\"\n",
        )
        .unwrap();
        fs::write(dep.join("Dep.lean"), "def dep : Nat := 1\n").unwrap();
        let cfg = resolve_project_config(&proj).unwrap();
        let err = build_module_dag_with_trust(&cfg, &[], true)
            .unwrap_err()
            .to_string();
        assert!(
            err.contains("`Dep`") && err.contains("buildType") && err.contains("fail-closed"),
            "{err}"
        );
        fs::write(
            dep.join("lakefile.toml"),
            "name = \"dep\"\nbuildType = \"release\"\n[[lean_lib]]\nname = \"Dep\"\n",
        )
        .unwrap();
        let cfg = resolve_project_config(&proj).unwrap();
        build_module_dag_with_trust(&cfg, &[], true).unwrap();
        // `precompileModules = true` on a dependency is supported in trusted mode, and rejected in untrusted mode.
        fs::write(
            dep.join("lakefile.toml"),
            "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\nprecompileModules = true\n",
        )
        .unwrap();
        let cfg = resolve_project_config(&proj).unwrap();
        build_module_dag_with_trust(&cfg, &[], false).unwrap();
        let err_sh = build_module_dag_with_trust(&cfg, &[], true)
            .unwrap_err()
            .to_string();
        assert!(err_sh.contains("fail-closed"), "{err_sh}");
        // `defaultFacets = ["shared"]` on the root library is supported in trusted mode, and rejected in untrusted mode.
        fs::write(
            dep.join("lakefile.toml"),
            "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n",
        )
        .unwrap();
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"app\"\n[[lean_lib]]\nname = \"App\"\ndefaultFacets = [\"shared\"]\n",
        )
        .unwrap();
        let cfg = resolve_project_config(&proj).unwrap();
        build_module_dag_with_trust(&cfg, &[], false).unwrap();
        let err_root_sh = build_module_dag_with_trust(&cfg, &[], true)
            .unwrap_err()
            .to_string();
        assert!(err_root_sh.contains("fail-closed"), "{err_root_sh}");
        let _ = fs::remove_dir_all(&proj);
    }

    #[test]
    fn test_lake_config_file_choice_precompile_and_enum_literals_follow_lake() {
        let dir = make_temp_test_dir("lake_config_choice");
        let toml = "name = \"t\"\n[[lean_lib]]\nname = \"FromToml\"\n";
        let lean = "import Lake\nopen Lake DSL\npackage t\nlean_lib FromLean\n";
        // Lake loads `lakefile.lean` when both are present.
        fs::write(dir.join("lakefile.toml"), toml).unwrap();
        fs::write(dir.join("lakefile.lean"), lean).unwrap();
        let pkg = resolve_package_config(&dir, false).unwrap();
        assert_eq!(pkg.libs[0].name, "FromLean");
        // ... and a manifest `configFile`, with or without an extension.
        fs::create_dir_all(dir.join("cfg")).unwrap();
        fs::write(dir.join("cfg/custom.toml"), toml).unwrap();
        for cfg in ["cfg/custom", "cfg/custom.toml"] {
            let pkg = resolve_package_config_file(&dir, false, Some(cfg)).unwrap();
            assert_eq!(pkg.libs[0].name, "FromToml", "{cfg}");
        }
        assert!(resolve_package_config_file(&dir, false, Some("../x")).is_err());
        assert!(resolve_package_config_file(&dir, false, Some("missing")).is_err());

        // `precompileModules = true` parses cleanly in static Lake configs for trusted native
        // builds, and is rejected at the untrusted DAG gate (`build_module_dag_with_trust`).
        for (file, src, pkg_flag, lib_flag) in [
            ("lakefile.toml", "name = \"t\"\nprecompileModules = true\n", true, None),
            (
                "lakefile.toml",
                "name = \"t\"\n[[lean_lib]]\nname = \"A\"\nprecompileModules = true\n",
                false,
                Some(true),
            ),
            (
                "lakefile.lean",
                "import Lake\nopen Lake DSL\npackage t where\n  precompileModules := true\n",
                true,
                None,
            ),
            (
                "lakefile.lean",
                "import Lake\nopen Lake DSL\npackage t\nlean_lib A where\n  precompileModules := true\n",
                false,
                Some(true),
            ),
        ] {
            let f = dir.join(file);
            fs::write(&f, src).unwrap();
            for is_root in [true, false] {
                let pkg = if file.ends_with("toml") {
                    parse_lakefile_toml(&dir, &f, is_root)
                } else {
                    parse_lakefile_lean(&dir, &f, is_root)
                }
                .unwrap();
                assert_eq!(pkg.precompile_modules, pkg_flag, "{src}");
                assert_eq!(
                    pkg.libs.first().and_then(|l| l.precompile_modules),
                    lib_flag,
                    "{src}"
                );
            }
        }
        // Only a plain enum literal can pass: Lake evaluates any other expression.
        for v in [
            "if true then .llvm else .default",
            "match x with | _ => .c",
            "(.c)",
            "\"llvm\"",
            "Backend.default",
            "Lake.Backend.c",
            ".C",
            ".Default",
            "\"C\"",
        ] {
            assert!(
                matches!(
                    classify_lake_field(LakeScope::Package, "backend", v),
                    LakeField::Unsupported
                ),
                "{v}"
            );
        }
        for v in [".c", ".default", "\"c\""] {
            assert!(matches!(
                classify_lake_field(LakeScope::Lib, "backend", v),
                LakeField::Passive
            ));
        }
        for (v, ok) in [
            ("\"Release\"", true),
            ("\"minSizeRel\"", true),
            (".relWithDebInfo", true),
            (".Release", false),
            (".debug", false),
            ("\"debug\"", false),
        ] {
            assert_eq!(
                matches!(
                    classify_lake_field(LakeScope::Package, "buildType", v),
                    LakeField::Passive
                ),
                ok,
                "{v}"
            );
        }
        // A dependency's own helper can shadow a non-constructor enum name.
        let lf = dir.join("lakefile.lean");
        fs::write(
            &lf,
            "import Lake\nopen Lake DSL\ndef Lake.Backend.C : Lake.Backend := .llvm\npackage t where\n  backend := .C\nlean_lib A\n",
        )
        .unwrap();
        assert!(parse_lakefile_lean(&dir, &lf, false)
            .unwrap()
            .unsupported
            .is_some());
        // ... or a qualified enum name.
        let lf = dir.join("lakefile.lean");
        fs::write(
            &lf,
            "import Lake\nopen Lake DSL\ndef Backend.default : Lake.Backend := .llvm\npackage t where\n  backend := Backend.default\nlean_lib A\n",
        )
        .unwrap();
        let pkg = parse_lakefile_lean(&dir, &lf, false).unwrap();
        assert!(pkg.unsupported.is_some());
        // A command hidden after a helper on the same line, or indented inside a body the reader
        // skips, still configures Lake.
        for body in [
            "def helper := 0 package t where\n  precompileModules := true\nlean_lib A\n",
            "package t\ndef helper := 0\n  lean_lib Hidden where\n    moreLeanArgs := #[\"-DautoImplicit=false\"]\nlean_lib A\n",
            "package t\npost_update pkg do\n  pure ()\n  set_option maxHeartbeats 1\nlean_lib A\n",
            "package t\nrequire foo from git\n  \"https://x\" @ \"main\" lean_lib Hidden\nlean_lib A\n",
            "package t where\n  moreLinkArgs := #[]\n    lean_exe Hidden\nlean_lib A\n",
            "package t\nlean_lib A\ndef helper := #[0\n] lean_lib Hidden where\n  roots := #[`A]\n  precompileModules := true\n",
            "package t\nlean_lib A\nabbrev x := 1\nfoo lean_exe Hidden\n",
        ] {
            fs::write(&lf, format!("import Lake\nopen Lake DSL\n{body}")).unwrap();
            assert!(parse_lakefile_lean(&dir, &lf, true).is_err(), "{body}");
            // Otherwise rejected outright by another guard.
            if let Ok(pkg) = parse_lakefile_lean(&dir, &lf, false) {
                assert!(pkg.unsupported.is_some(), "{body}");
            }
        }
        // Empty `plugins`/`dynlibs` change nothing; non-empty ones fail closed.
        for (field, ok) in [
            ("plugins := #[]", true),
            ("dynlibs := #[]", true),
            ("plugins := #[p]", false),
        ] {
            fs::write(
                &lf,
                format!("import Lake\nopen Lake DSL\npackage t\nlean_lib A where\n  {field}\n"),
            )
            .unwrap();
            assert_eq!(parse_lakefile_lean(&dir, &lf, true).is_ok(), ok, "{field}");
            let pkg = parse_lakefile_lean(&dir, &lf, false).unwrap();
            assert_eq!(pkg.libs[0].unsupported.is_none(), ok, "{field}");
        }
        // Lake's TOML decoder ignores `nativeFacets`.
        let tf = dir.join("lakefile.toml");
        fs::write(
            &tf,
            "name = \"t\"\n[[lean_lib]]\nname = \"A\"\nnativeFacets = []\n[[lean_exe]]\nname = \"e\"\nnativeFacets = []\n",
        )
        .unwrap();
        let pkg = parse_lakefile_toml(&dir, &tf, false).unwrap();
        assert!(pkg.libs[0].unsupported.is_none() && pkg.exes[0].unsupported.is_none());
        // Empty arrays pass however they are spelled.
        fs::write(
            &tf,
            "name = \"t\"\n[[lean_lib]]\nname = \"A\"\nplugins = [ ]\ndynlibs = [\n]\n",
        )
        .unwrap();
        assert!(parse_lakefile_toml(&dir, &tf, true).is_ok());
        assert!(parse_lakefile_toml(&dir, &tf, true).is_ok());
        fs::remove_file(&tf).unwrap();
        // Imports beyond `Lake` could change how the lakefile elaborates.
        for imp in ["import Lake Foo", "import Mathlib"] {
            fs::write(
                &lf,
                format!("{imp}\nopen Lake DSL\npackage t\nlean_lib A\n"),
            )
            .unwrap();
            assert!(parse_lakefile_lean(&dir, &lf, true).is_err(), "{imp}");
            assert!(
                parse_lakefile_lean(&dir, &lf, false)
                    .unwrap()
                    .unsupported
                    .is_some(),
                "{imp}"
            );
        }
        // An unsupported field only marks the target that sets it, for a dependency.
        let lf = dir.join("lakefile.lean");
        fs::write(
            &lf,
            "import Lake\nopen Lake DSL\npackage t\nlean_lib A where\n  someFutureKey := 1\nlean_lib B where\n  needs := #[]\n",
        )
        .unwrap();
        let pkg = parse_lakefile_lean(&dir, &lf, false).unwrap();
        assert!(pkg.unsupported.is_none() && pkg.libs[1].unsupported.is_none());
        assert!(pkg.libs[0].unsupported.is_some());
        assert!(parse_lakefile_lean(&dir, &lf, true).is_err());
        // `needs` is no longer one of those fields: it is read (into `lib.needs`) and folded into
        // every cache key, so a `needs` naming a declared input is simply supported, while one
        // naming nothing fails closed for *every* package rather than marking its target. The
        // declaration is what the digests key on, so a dependency resolve that silently kept a
        // `needs` pointing at no input would hand "unchanged" to code deciding staleness.
        fs::write(
            &lf,
            "import Lake\nopen Lake DSL\npackage t\nlean_lib A where\n  needs := #[gen]\n",
        )
        .unwrap();
        for is_root in [true, false] {
            let err = parse_lakefile_lean(&dir, &lf, is_root)
                .unwrap_err()
                .to_string();
            assert!(
                err.contains("fail-closed") && err.contains("`gen`"),
                "{err}"
            );
        }
        fs::write(
            &lf,
            "import Lake\nopen Lake DSL\npackage t\ninput_file gen where\n  path := \"g.txt\"\nlean_lib A where\n  needs := #[gen]\n",
        )
        .unwrap();
        fs::write(dir.join("g.txt"), "g\n").unwrap();
        for is_root in [true, false] {
            let pkg = parse_lakefile_lean(&dir, &lf, is_root).unwrap();
            assert!(pkg.unsupported.is_none() && pkg.libs[0].unsupported.is_none());
            assert_eq!(pkg.libs[0].needs, vec!["gen".to_string()]);
        }
        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn test_planted_lock_symlink_and_foreign_cas_paths_never_write_outside() {
        let root = make_temp_test_dir("lock_cas_escape");
        let proj = root.join("proj");
        let outside = root.join("outside");
        fs::create_dir_all(proj.join(".lake/build")).unwrap();
        fs::create_dir_all(&outside).unwrap();
        // A checked-in `.turbo_publish.lock` symlink must not create a file elsewhere.
        let lock = proj.join(".lake/build/.turbo_publish.lock");
        std::os::unix::fs::symlink(outside.join("created"), &lock).unwrap();
        assert!(crate::shm_cache::acquire_flock(&lock, true, false).is_err());
        assert!(acquire_publish_flock_mode(&proj, true, false).is_err());
        assert!(!outside.join("created").exists());
        // Predictable staging names (`.turbo_stage_sidecar_*`, backups, manifest tmp files)
        // replace a planted symlink instead of writing through it.
        let stage = proj.join(".lake/build/.turbo_stage_sidecar_1_1_P.olean.hash");
        std::os::unix::fs::symlink(outside.join("staged"), &stage).unwrap();
        fs::write(outside.join("victim"), b"keep").unwrap();
        let stage2 = proj.join(".lake/build/.turbo_backup_1_1_P.olean");
        std::os::unix::fs::symlink(outside.join("victim"), &stage2).unwrap();
        for p in [&stage, &stage2] {
            use std::io::Write;
            create_fresh_file(p).unwrap().write_all(b"x").unwrap();
            assert!(!fs::symlink_metadata(p).unwrap().file_type().is_symlink());
        }
        assert!(!outside.join("staged").exists());
        assert_eq!(fs::read(outside.join("victim")).unwrap(), b"keep");

        // A cache entry restores only onto the node's own artifact paths.
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"p\"\n[[lean_lib]]\nname = \"P\"\n",
        )
        .unwrap();
        fs::write(proj.join("P.lean"), "def p : Nat := 1\n").unwrap();
        fs::remove_file(&lock).unwrap();
        let cfg = resolve_project_config(&proj).unwrap();
        let dag = build_module_dag(&cfg, &[]).unwrap();
        let node = &dag.nodes["P"];
        let canon = proj.canonicalize().unwrap();
        let entry = |rel: &str| BlobEntry {
            blob_hash: "00".into(),
            kind: "olean".into(),
            size_bytes: 1,
            rel_path: rel.into(),
        };
        let own = node
            .olean_path
            .strip_prefix(&canon)
            .unwrap()
            .to_string_lossy()
            .to_string();
        let ilean = node
            .ilean_path
            .strip_prefix(&canon)
            .unwrap()
            .to_string_lossy()
            .to_string();
        assert!(cas_outputs_bound_to_node(
            &[entry(&own), entry(&ilean), entry("thm:x")],
            &canon,
            node
        ));
        for foreign in [
            "vendor/old/.lake/build/lib/lean/P.olean",
            ".lake/build/lib/lean/../../../../outside/P.olean",
            outside.join("P.olean").to_str().unwrap(),
        ] {
            assert!(
                !cas_outputs_bound_to_node(&[entry(&own), entry(foreign)], &canon, node),
                "{foreign}"
            );
        }
        let _ = fs::remove_dir_all(&root);
    }
    #[test]
    fn test_precompile_library_fails_closed_everywhere() {
        // Lake's `LeanLib.shouldPrecompile` also covers `precompileLibrary`: importers load it.
        let dir = make_temp_test_dir("precompile_library");
        let tf = dir.join("lakefile.toml");
        let lf = dir.join("lakefile.lean");
        fs::write(
            &tf,
            "name = \"t\"\n[[lean_lib]]\nname = \"A\"\nprecompileLibrary = true\n",
        )
        .unwrap();
        fs::write(
            &lf,
            "import Lake\nopen Lake DSL\npackage t\nlean_lib A where\n  precompileLibrary := true\n",
        )
        .unwrap();
        for is_root in [true, false] {
            let e = parse_lakefile_toml(&dir, &tf, is_root)
                .unwrap_err()
                .to_string();
            assert!(e.contains("precompileLibrary"), "{e}");
            let e = parse_lakefile_lean(&dir, &lf, is_root)
                .unwrap_err()
                .to_string();
            assert!(e.contains("precompileLibrary"), "{e}");
        }
        fs::write(
            &tf,
            "name = \"t\"\n[[lean_lib]]\nname = \"A\"\nprecompileLibrary = false\n",
        )
        .unwrap();
        parse_lakefile_toml(&dir, &tf, false).unwrap();
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_toml_key_ty_redefinition_and_prefix_conflicts_fail_closed() {
        let dir = make_temp_test_dir("toml_key_ty");
        let tf = dir.join("lakefile.toml");
        for bad in [
            "name = \"t\"\nname = \"t2\"\n",
            "name = \"t\"\n[leanOptions]\nautoImplicit = false\nautoImplicit = true\n",
            "name = \"t\"\nleanOptions.autoImplicit = false\n[leanOptions]\npp.all = true\n",
            "name = \"t\"\n[leanOptions]\npp = true\npp.all = false\n",
            "name = \"t\"\n[leanOptions]\npp.all = false\npp = true\n",
            "name = \"t\"\nleanOptions = {}\n[[leanOptions]]\nautoImplicit = false\n",
            "name = \"t\"\n[[lean_lib]]\nname = \"A\"\n[lean_lib]\nname = \"B\"\n",
            "name = \"t\"\n[[lean_lib]]\nname = \"A\"\nname = \"B\"\n",
        ] {
            fs::write(&tf, bad).unwrap();
            for is_root in [true, false] {
                let err = parse_lakefile_toml(&dir, &tf, is_root)
                    .unwrap_err()
                    .to_string();
                assert!(err.contains("cannot redefine"), "{bad}: {err}");
            }
        }
        // Valid nested array-of-tables + subtable (`[[lean_lib]]` followed by `[lean_lib.leanOptions]`)
        // and multiple `[[lean_lib]]` elements with independent keys must elaborate cleanly.
        let valid = r#"name = "t"
[leanOptions.pp.unicode]
fun = true
[leanOptions]
autoImplicit = false
[[lean_lib]]
name = "A"
[lean_lib.leanOptions]
autoImplicit = true
[[lean_lib]]
name = "B"
[lean_lib.leanOptions]
autoImplicit = false
"#;
        fs::write(&tf, valid).unwrap();
        let pkg = parse_lakefile_toml(&dir, &tf, true).unwrap();
        assert_eq!(pkg.libs.len(), 2);
        assert_eq!(pkg.libs[0].name, "A");
        assert_eq!(pkg.libs[1].name, "B");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_ws9_lake_parity_differential_all_five_findings() {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("ws9_lake_parity_5");
        let store_dir = dir.join("store");
        let lake_cache = dir.join("lake_cache");
        fs::create_dir_all(&lake_cache).unwrap();
        let mut store = TurboStore::open(Some(&store_dir)).unwrap();

        // ------------------------------------------------------------------
        // Subcase A: `platformIndependent` (None / false / true), `baseName` vs
        // `origName` (`orig-dep` aliased to `dep-alias`), duplicate `origName`
        // deps (`dup_orig` at two `pkg_root`s), unqualified `lib.name` dedup,
        // `build_setup_json` `import all` through non-module -> module, and
        // `+Main:dynlib` on an executable root module.
        // ------------------------------------------------------------------
        let ws = dir.join("ws");
        let dep_alias_dir = ws.join("deps/dep_alias_dir");
        let dup1_dir = ws.join("deps/dup1_dir");
        let dup2_dir = ws.join("deps/dup2_dir");
        fs::create_dir_all(dep_alias_dir.join("OrigLib")).unwrap();
        fs::create_dir_all(dup1_dir.join("DupOne")).unwrap();
        fs::create_dir_all(dup2_dir.join("DupTwo")).unwrap();
        fs::create_dir_all(ws.join("PiNone")).unwrap();
        fs::create_dir_all(ws.join("PiFalse")).unwrap();
        fs::create_dir_all(ws.join("PiTrue")).unwrap();
        fs::create_dir_all(ws.join("ModChain")).unwrap();

        for p in [&ws, &dep_alias_dir, &dup1_dir, &dup2_dir] {
            fs::write(p.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        }

        // Dep 1: origName = `orig-dep`, manifest baseName = `dep-alias`, precompileModules = true
        fs::write(
            dep_alias_dir.join("lakefile.toml"),
            "name = \"orig-dep\"\ndefaultTargets = [\"OrigLib\"]\n[[lean_lib]]\nname = \"OrigLib\"\nprecompileModules = true\n",
        )
        .unwrap();
        fs::write(
            dep_alias_dir.join("OrigLib.lean"),
            "import OrigLib.Sub\ndef origVal : Nat := origSub + 1\n",
        )
        .unwrap();
        fs::write(
            dep_alias_dir.join("OrigLib/Sub.lean"),
            "def origSub : Nat := 10\n",
        )
        .unwrap();

        // Dep 2 & Dep 3: SAME `origName` (`dup_orig`), distinct `pkg_root` & manifest `base_name` (`dup_one`, `dup_two`).
        // Dep 2 also declares library `SameLib` (`precompileModules = true`) to test unqualified `lib.name` dedup
        // when root also declares `SameLib` or another dep declares `SameLib`.
        fs::write(
            dup1_dir.join("lakefile.toml"),
            "name = \"dup_orig\"\ndefaultTargets = [\"DupOne\"]\n[[lean_lib]]\nname = \"DupOne\"\nprecompileModules = true\n[[lean_lib]]\nname = \"SameLib\"\nprecompileModules = true\n",
        )
        .unwrap();
        fs::write(dup1_dir.join("DupOne.lean"), "def dupOne : Nat := 101\n").unwrap();
        fs::write(
            dup1_dir.join("SameLib.lean"),
            "def sameFromOne : Nat := 201\n",
        )
        .unwrap();

        fs::write(
            dup2_dir.join("lakefile.toml"),
            "name = \"dup_orig\"\ndefaultTargets = [\"DupTwo\"]\n[[lean_lib]]\nname = \"DupTwo\"\nprecompileModules = true\n[[lean_lib]]\nname = \"SameLib\"\nprecompileModules = true\n",
        )
        .unwrap();
        fs::write(dup2_dir.join("DupTwo.lean"), "def dupTwo : Nat := 102\n").unwrap();
        fs::write(
            dup2_dir.join("SameLib2.lean"),
            "def sameFromTwo : Nat := 202\n",
        )
        .unwrap();
        fs::write(
            dup2_dir.join("lakefile.toml"),
            "name = \"dup_orig\"\ndefaultTargets = [\"DupTwo\"]\n[[lean_lib]]\nname = \"DupTwo\"\nprecompileModules = true\n[[lean_lib]]\nname = \"SameLib\"\nroots = [\"SameLib2\"]\nprecompileModules = true\n",
        )
        .unwrap();

        // Root workspace manifest assigning `«dep-alias»`, `«dup-one»`, `«dup-two»` (serialized via Lean `Name` JSON)
        fs::write(
            ws.join("lake-manifest.json"),
            r#"{
  "version": "1.1.0",
  "packagesDir": ".lake/packages",
  "packages": [
    {"type": "path", "scope": "", "name": "«dep-alias»", "inherited": false, "dir": "deps/dep_alias_dir", "configFile": "lakefile.toml"},
    {"type": "path", "scope": "", "name": "«dup-one»", "inherited": false, "dir": "deps/dup1_dir", "configFile": "lakefile.toml"},
    {"type": "path", "scope": "", "name": "«dup-two»", "inherited": false, "dir": "deps/dup2_dir", "configFile": "lakefile.toml"}
  ]
}
"#,
        )
        .unwrap();

        fs::write(
            ws.join("lakefile.toml"),
            r#"name = "ws-root"
defaultTargets = ["PiNone", "PiFalse", "PiTrue", "ModChain"]

[[require]]
name = "dep-alias"
path = "deps/dep_alias_dir"

[[require]]
name = "dup-one"
path = "deps/dup1_dir"

[[require]]
name = "dup-two"
path = "deps/dup2_dir"

[[lean_lib]]
name = "PiNone"

[[lean_lib]]
name = "PiFalse"
platformIndependent = false

[[lean_lib]]
name = "PiTrue"
platformIndependent = true

[[lean_lib]]
name = "ModChain"
globs = ["ModChain.+"]

[[lean_exe]]
name = "runner"
root = "Main"
"#,
        )
        .unwrap();

        fs::write(
            ws.join("PiNone.lean"),
            "import OrigLib\nimport DupOne\nimport DupTwo\nimport SameLib\nimport SameLib2\ndef piNone : Nat := origVal + dupOne + dupTwo + sameFromOne + sameFromTwo\n",
        )
        .unwrap();
        fs::write(
            ws.join("PiFalse.lean"),
            "import OrigLib\ndef piFalse : Nat := origVal + 2\n",
        )
        .unwrap();
        fs::write(
            ws.join("PiTrue.lean"),
            "import OrigLib\ndef piTrue : Nat := origVal + 3\n",
        )
        .unwrap();

        // Module system chain:
        // ModChain.Leaf is a `module` with a private def;
        // ModChain.Mid is a `module` (`public import ModChain.Leaf`, NOT `import all`);
        // ModChain.Top is a `module` with `import all ModChain.Mid` (`ModChain.Leaf` must NOT get `.olean.private`);
        // ModChain.Plain is a non-`module` importing `ModChain.Mid` (`nonModule := true` promotes both `Mid` and `Leaf` to `.olean.private`).
        fs::write(
            ws.join("ModChain/Leaf.lean"),
            "module\npublic def leafPub : Nat := 7\nprivate def leafPriv : Nat := 9\n",
        )
        .unwrap();
        fs::write(
            ws.join("ModChain/Mid.lean"),
            "module\npublic import ModChain.Leaf\npublic def midVal : Nat := leafPub\n",
        )
        .unwrap();
        fs::write(
            ws.join("ModChain/Top.lean"),
            "module\nimport all ModChain.Mid\npublic def topVal : Nat := midVal\n",
        )
        .unwrap();
        fs::write(
            ws.join("ModChain/Plain.lean"),
            "import ModChain.Mid\ndef plainVal : Nat := midVal\n",
        )
        .unwrap();
        fs::write(
            ws.join("Main.lean"),
            "import OrigLib\ndef main : IO Unit := IO.println s!\"{origVal}\"\n",
        )
        .unwrap();

        let cfg = resolve_project_config(&ws).unwrap();
        let lake_bin = cfg.lean_bin.with_file_name("lake");
        assert!(lake_bin.is_file(), "expected lake binary next to lean");

        // Verify CAS key distinguishes `platformIndependent` None vs Some(false) vs Some(true)
        let dag0 =
            build_module_dag(&cfg, &["PiNone".into(), "PiFalse".into(), "PiTrue".into()]).unwrap();
        assert_eq!(dag0.nodes["PiNone"].platform_independent, None);
        assert_eq!(dag0.nodes["PiFalse"].platform_independent, Some(false));
        assert_eq!(dag0.nodes["PiTrue"].platform_independent, Some(true));
        let mut fake_node = dag0.nodes["PiFalse"].clone();
        fake_node.expected_all_deps.clear();
        fake_node.direct_dag_deps.clear();
        fake_node.external_olean_deps.clear();
        let k_false = compute_module_cas_key(&cfg, &fake_node, &[], false).unwrap();
        fake_node.platform_independent = None;
        let k_none = compute_module_cas_key(&cfg, &fake_node, &[], false).unwrap();
        fake_node.platform_independent = Some(true);
        let k_true = compute_module_cas_key(&cfg, &fake_node, &[], false).unwrap();
        assert_ne!(k_none, k_false);
        assert_ne!(k_none, k_true);
        assert_ne!(k_false, k_true);

        // Verify CLI target resolution edge cases on `cfg`:
        // 1) `@`, `@/`, `@dep-alias`, `@dep-alias/`, `dep-alias/`, `@dep-alias/OrigLib`, `@dep-alias/+OrigLib.Sub`
        for ok_spec in [
            "@",
            "@/",
            "@dep-alias",
            "@dep-alias/",
            "dep-alias/",
            "@dep-alias/OrigLib",
            "@dep-alias/+OrigLib.Sub",
        ] {
            build_module_dag(&cfg, &[ok_spec.to_string()])
                .unwrap_or_else(|e| panic!("expected `{ok_spec}` to resolve cleanly: {e}"));
        }
        // 2) Rejections: `@+PiNone`, `@dep-alias:olean`, `dep-alias/:olean`, `+PiNone:olean:c`, `@dep-alias/OrigLib:olean:c`
        for bad_spec in [
            "@+PiNone",
            "@dep-alias:olean",
            "dep-alias/:olean",
            "ws-root:olean",
            "+PiNone:olean:c",
            "@dep-alias/OrigLib:olean:c",
        ] {
            assert!(
                build_module_dag(&cfg, &[bad_spec.to_string()]).is_err(),
                "expected `{bad_spec}` to be rejected like Lake"
            );
        }

        // Build default targets (`@`) + `:c` + `+Main:dynlib` via turbo-lean native module builder
        build_project_modules_native(
            &mut store,
            &ws,
            &[
                "PiNone:c".to_string(),
                "PiFalse:c".to_string(),
                "PiTrue:c".to_string(),
                "ModChain:c".to_string(),
                "+Main:dynlib".to_string(),
            ],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .unwrap();

        // Capture turbo-lean outputs before running Lake
        let read_json = |p: &Path| -> serde_json::Value {
            serde_json::from_slice(
                &fs::read(p).unwrap_or_else(|e| panic!("read {}: {e}", p.display())),
            )
            .unwrap()
        };
        let ours_pi_none_trace = read_json(&ws.join(".lake/build/lib/lean/PiNone.trace"));
        let ours_pi_false_trace = read_json(&ws.join(".lake/build/lib/lean/PiFalse.trace"));
        let ours_pi_true_trace = read_json(&ws.join(".lake/build/lib/lean/PiTrue.trace"));
        let ours_pi_true_setup = read_json(&ws.join(".lake/build/ir/PiTrue.setup.json"));
        let ours_orig_trace = read_json(&dep_alias_dir.join(".lake/build/lib/lean/OrigLib.trace"));
        let ours_top_setup = read_json(&ws.join(".lake/build/ir/ModChain/Top.setup.json"));
        let ours_top_trace = read_json(&ws.join(".lake/build/lib/lean/ModChain/Top.trace"));
        let ours_plain_setup = read_json(&ws.join(".lake/build/ir/ModChain/Plain.setup.json"));

        // Verify `PiTrue.setup.json` still includes precompiled `OrigLib` plugin/dynlib even though `PiTrue.trace` uses `nilLibTrace`
        assert!(
            !ours_pi_true_setup["plugins"].as_array().unwrap().is_empty()
                || !ours_pi_true_setup["dynlibs"].as_array().unwrap().is_empty(),
            "platformIndependent=true must still pass precompiled dynlibs/plugins in setup.json"
        );

        // Verify `lake build --no-build` succeeds across default targets, `@dep-alias`, and `+Main:dynlib`!
        let st_no_build = Command::new(&lake_bin)
            .args([
                "build",
                "@",
                "@dep-alias",
                "@dup-one",
                "@dup-two",
                "+Main:dynlib",
                "--no-build",
            ])
            .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
            .env("LAKE_CACHE_DIR", &lake_cache)
            .current_dir(&ws)
            .status()
            .unwrap();
        assert!(
            st_no_build.success(),
            "`lake build @ @dep-alias @dup-one @dup-two +Main:dynlib --no-build` must exit 0 on turbo-lean artifacts"
        );

        // Clean `.lake/build` in root and all deps, run real `lake build`, and compare `.trace` and `setup.json` bit-for-bit!
        for p in [&ws, &dep_alias_dir, &dup1_dir, &dup2_dir] {
            let _ = fs::remove_dir_all(p.join(".lake/build"));
        }
        let st_clean_lake = Command::new(&lake_bin)
            .args([
                "build",
                "@",
                "@dep-alias",
                "@dup-one",
                "@dup-two",
                "+Main:dynlib",
            ])
            .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
            .env("LAKE_CACHE_DIR", &lake_cache)
            .current_dir(&ws)
            .status()
            .unwrap();
        assert!(st_clean_lake.success(), "clean `lake build` must succeed");

        let lake_pi_none_trace = read_json(&ws.join(".lake/build/lib/lean/PiNone.trace"));
        let lake_pi_false_trace = read_json(&ws.join(".lake/build/lib/lean/PiFalse.trace"));
        let lake_pi_true_trace = read_json(&ws.join(".lake/build/lib/lean/PiTrue.trace"));
        let lake_orig_trace = read_json(&dep_alias_dir.join(".lake/build/lib/lean/OrigLib.trace"));
        let lake_top_setup = read_json(&ws.join(".lake/build/ir/ModChain/Top.setup.json"));
        let lake_top_trace = read_json(&ws.join(".lake/build/lib/lean/ModChain/Top.trace"));
        let lake_plain_setup = read_json(&ws.join(".lake/build/ir/ModChain/Plain.setup.json"));

        assert_eq!(
            ours_orig_trace["depHash"], lake_orig_trace["depHash"],
            "aliased package OrigLib depHash mismatch (baseName vs origName): ours={ours_orig_trace} lake={lake_orig_trace}"
        );
        assert_eq!(
            ours_pi_none_trace["depHash"], lake_pi_none_trace["depHash"],
            "PiNone depHash mismatch (unqualified lib.name dedup + dup origName deps): ours={ours_pi_none_trace} lake={lake_pi_none_trace}"
        );
        assert_eq!(
            ours_pi_false_trace["depHash"], lake_pi_false_trace["depHash"],
            "PiFalse (platformIndependent=false) depHash mismatch: ours={ours_pi_false_trace} lake={lake_pi_false_trace}"
        );
        assert_eq!(
            ours_pi_true_trace["depHash"], lake_pi_true_trace["depHash"],
            "PiTrue (platformIndependent=true) depHash mismatch: ours={ours_pi_true_trace} lake={lake_pi_true_trace}"
        );
        assert_eq!(
            ours_top_trace["depHash"], lake_top_trace["depHash"],
            "ModChain.Top depHash mismatch"
        );
        assert_eq!(
            ours_top_setup["importArts"], lake_top_setup["importArts"],
            "ModChain.Top setup.json importArts mismatch vs Lake fetchTransImportArts"
        );
        assert_eq!(
            ours_plain_setup["importArts"], lake_plain_setup["importArts"],
            "ModChain.Plain setup.json importArts mismatch vs Lake fetchTransImportArts"
        );

        // ------------------------------------------------------------------
        // Subcase B: CAS `:olean` (no `.c`) -> `:c` promotion and root-first
        // workspace target priority + empty `defaultTargets = []` on explicit `@pkg`.
        // ------------------------------------------------------------------
        let cas_proj = dir.join("cas_proj");
        let shadow_dep = cas_proj.join("deps/shadow_dep");
        fs::create_dir_all(&shadow_dep).unwrap();
        fs::write(
            cas_proj.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )
        .unwrap();
        fs::write(
            shadow_dep.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )
        .unwrap();
        fs::write(
            shadow_dep.join("lakefile.toml"),
            "name = \"shadow_dep\"\ndefaultTargets = []\n[[lean_lib]]\nname = \"SharedTarget\"\nroots = [\"DepMod\"]\n",
        )
        .unwrap();
        fs::write(shadow_dep.join("DepMod.lean"), "def depOnly : Nat := 1\n").unwrap();
        fs::write(
            cas_proj.join("lake-manifest.json"),
            r#"{
  "version": "1.1.0",
  "packagesDir": ".lake/packages",
  "packages": [
    {"type": "path", "scope": "", "name": "shadow_dep", "inherited": false, "dir": "deps/shadow_dep", "configFile": "lakefile.toml"}
  ]
}
"#,
        )
        .unwrap();
        fs::write(
            cas_proj.join("lakefile.toml"),
            "name = \"cas_proj\"\ndefaultTargets = [\"SharedTarget\"]\n[[require]]\nname = \"shadow_dep\"\npath = \"deps/shadow_dep\"\n[[lean_lib]]\nname = \"SharedTarget\"\nroots = [\"RootMod\"]\n",
        )
        .unwrap();
        fs::write(cas_proj.join("RootMod.lean"), "def rootOnly : Nat := 2\n").unwrap();

        let cas_cfg = resolve_project_config(&cas_proj).unwrap();
        // Bare `SharedTarget` must pick root package first (`RootMod`), matching `ws.packages` order!
        let st_dag = build_module_dag(&cas_cfg, &["SharedTarget".to_string()]).unwrap();
        assert!(st_dag.nodes.contains_key("RootMod"));
        assert!(!st_dag.nodes.contains_key("DepMod"));
        // Explicit `@shadow_dep` with `defaultTargets = []` builds 0 modules!
        let empty_pkg_dag = build_module_dag(&cas_cfg, &["@shadow_dep".to_string()]).unwrap();
        assert!(empty_pkg_dag.nodes.is_empty());

        // Build `RootMod:olean` first (populates CAS without `.c`), wipe `.lake/build`, then build `RootMod:c`
        build_project_modules_native(
            &mut store,
            &cas_proj,
            &["RootMod:olean".to_string()],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .unwrap();
        assert!(!cas_proj.join(".lake/build/ir/RootMod.c").exists());
        fs::remove_dir_all(cas_proj.join(".lake/build")).unwrap();
        build_project_modules_native(
            &mut store,
            &cas_proj,
            &["RootMod:c".to_string()],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .unwrap();
        assert!(cas_proj.join(".lake/build/ir/RootMod.c").is_file());
        let st_cas_c = Command::new(&lake_bin)
            .args(["build", "+RootMod:c", "--no-build"])
            .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
            .env("LAKE_CACHE_DIR", &lake_cache)
            .current_dir(&cas_proj)
            .status()
            .unwrap();
        assert!(
            st_cas_c.success(),
            "`lake build +RootMod:c --no-build` must succeed"
        );

        // Worklist re-hit propagation: `RootMod` first enqueued via `+RootMod:olean` (`needs_c = false`),
        // then re-hit via `+RootMod:c` (`needs_c = true`), plus `native_unsupported` fail-closed on re-hit `:c.o.export`!
        let rehit_dag =
            build_module_dag(&cas_cfg, &["+RootMod:olean".into(), "+RootMod:c".into()]).unwrap();
        assert!(rehit_dag.nodes["RootMod"].needs_c);
        fs::write(
            cas_proj.join("lakefile.toml"),
            "name = \"cas_proj\"\nmoreLeancArgs = [\"-O3\"]\n[[lean_lib]]\nname = \"SharedTarget\"\nroots = [\"RootMod\"]\n",
        )
        .unwrap();
        let cas_cfg_unsup = resolve_project_config(&cas_proj).unwrap();
        assert!(
            build_module_dag(
                &cas_cfg_unsup,
                &["+RootMod:olean".into(), "+RootMod:c.o.export".into()]
            )
            .is_err(),
            "worklist re-hit promoting `needs_co_export` must enforce `native_unsupported` gate"
        );

        fs::write(
            cas_proj.join("lakefile.toml"),
            "name = \"cas_proj\"\n[[require]]\nname = \"shadow_dep\"\npath = \"deps/shadow_dep\"\n[[lean_lib]]\nname = \"SharedTarget\"\nroots = [\"RootMod\"]\n",
        )
        .unwrap();
        fs::write(
            shadow_dep.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage cas_proj\nextern_lib native_ext pkg := do\n  inputTextFile (pkg.dir / \"native.a\")\nlean_lib SharedTarget where\n  roots := #[`DepMod]\n",
        )
        .unwrap();
        fs::write(shadow_dep.join("native.a"), b"!<arch>\n").unwrap();
        let _ = fs::remove_file(shadow_dep.join("lakefile.toml"));
        fs::write(
            cas_proj.join("lake-manifest.json"),
            r#"{
  "version": "1.1.0",
  "packagesDir": ".lake/packages",
  "packages": [
    {"type": "path", "scope": "", "name": "shadow_dep", "inherited": false, "dir": "deps/shadow_dep", "configFile": "lakefile.lean"}
  ]
}
"#,
        )
        .unwrap();
        let dup_ext_cfg = resolve_project_config(&cas_proj).unwrap();
        let dep_dag =
            build_module_dag(&dup_ext_cfg, &["@shadow_dep/+DepMod:dynlib".into()]).unwrap();
        let dep_node = &dep_dag.nodes["DepMod"];
        assert_eq!(dep_node.pkg_root, shadow_dep.canonicalize().unwrap());
        assert_eq!(
            native_link_package_roots(&dep_dag, &module_dynlib_so_path(dep_node).unwrap()).unwrap(),
            BTreeSet::from([dep_node.pkg_root.clone()])
        );
        let root_dag = build_module_dag(&dup_ext_cfg, &["+RootMod:dynlib".into()]).unwrap();
        let root_node = &root_dag.nodes["RootMod"];
        assert_eq!(
            native_link_package_roots(&root_dag, &module_dynlib_so_path(root_node).unwrap())
                .unwrap(),
            BTreeSet::from([root_node.pkg_root.clone()])
        );
        assert!(
            build_module_dag(&dup_ext_cfg, &["@shadow_dep/native_ext".into()])
                .unwrap()
                .nodes
                .is_empty()
        );

        let samelib_root = dir.join("samelib_proj/root");
        let samelib_dep = samelib_root.join("deps/dep");
        fs::create_dir_all(samelib_dep.join("Dep")).unwrap();
        fs::create_dir_all(samelib_root.join("App")).unwrap();
        for p in [&samelib_dep, &samelib_root] {
            fs::write(p.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        }
        fs::write(
            samelib_dep.join("lakefile.toml"),
            "name = \"dep_pkg\"\n[[lean_lib]]\nname = \"Foo\"\nprecompileModules = true\nroots = [\"Dep.Base\", \"Dep.Mid\"]\n",
        )
        .unwrap();
        fs::write(
            samelib_dep.join("Dep/Base.lean"),
            "def depVal : Nat := 41\n",
        )
        .unwrap();
        fs::write(
            samelib_dep.join("Dep/Mid.lean"),
            "import Dep.Base\ndef midVal : Nat := depVal + 1\n",
        )
        .unwrap();
        fs::write(
            samelib_root.join("lakefile.toml"),
            "name = \"root_pkg\"\n[[require]]\nname = \"dep_pkg\"\npath = \"deps/dep\"\n[[lean_lib]]\nname = \"Foo\"\nprecompileModules = true\nroots = [\"App.Main\"]\n",
        )
        .unwrap();
        fs::write(
            samelib_root.join("lake-manifest.json"),
            r#"{
  "version": "1.1.0",
  "packagesDir": ".lake/packages",
  "packages": [
    {"type": "path", "scope": "", "name": "dep_pkg", "inherited": false, "dir": "deps/dep", "configFile": "lakefile.toml"}
  ]
}
"#,
        )
        .unwrap();
        fs::write(
            samelib_root.join("App/Main.lean"),
            "import Dep.Mid\ndef appVal : Nat := midVal + 1\n",
        )
        .unwrap();
        let samelib_summary = build_project_modules_native(
            &mut store,
            &samelib_root,
            &["Foo".into(), "Foo:shared".into()],
            "trusted-internal",
            2,
            false,
            true,
            None,
        )
        .unwrap();
        assert_eq!(samelib_summary.modules_total, 3);
        let samelib_no_build = Command::new(&lake_bin)
            .args(["build", "--no-build", "Foo", "Foo:shared"])
            .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
            .env("LAKE_CACHE_DIR", &lake_cache)
            .current_dir(&samelib_root)
            .output()
            .unwrap();
        assert!(
            samelib_no_build.status.success(),
            "`lake build --no-build Foo Foo:shared` failed on cross-package same-name `lean_lib`:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&samelib_no_build.stdout),
            String::from_utf8_lossy(&samelib_no_build.stderr)
        );
        let ours_samelib_main_trace: serde_json::Value = serde_json::from_slice(
            &fs::read(samelib_root.join(".lake/build/lib/lean/App/Main.trace")).unwrap(),
        )
        .unwrap();
        let ours_samelib_shared_trace: serde_json::Value = serde_json::from_slice(
            &fs::read(samelib_root.join(".lake/build/lib/libroot__pkg_Foo.so.trace")).unwrap(),
        )
        .unwrap();
        let _ = fs::remove_dir_all(samelib_dep.join(".lake/build"));
        let _ = fs::remove_dir_all(samelib_root.join(".lake/build"));
        let clean_samelib = Command::new(&lake_bin)
            .args(["build", "Foo", "Foo:shared"])
            .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
            .env("LAKE_CACHE_DIR", &lake_cache)
            .current_dir(&samelib_root)
            .status()
            .unwrap();
        assert!(clean_samelib.success());
        let lake_samelib_main_trace: serde_json::Value = serde_json::from_slice(
            &fs::read(samelib_root.join(".lake/build/lib/lean/App/Main.trace")).unwrap(),
        )
        .unwrap();
        let lake_samelib_shared_trace: serde_json::Value = serde_json::from_slice(
            &fs::read(samelib_root.join(".lake/build/lib/libroot__pkg_Foo.so.trace")).unwrap(),
        )
        .unwrap();
        assert_eq!(
            ours_samelib_main_trace["depHash"],
            lake_samelib_main_trace["depHash"]
        );
        assert_eq!(
            ours_samelib_shared_trace["depHash"],
            lake_samelib_shared_trace["depHash"]
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_minimum_lean_toolchain_guidance() {
        for toolchain in [
            "leanprover/lean4:v4.24.0",
            "leanprover/lean4:v4.30.9",
            "v3.99.0",
        ] {
            let err =
                resolve_toolchain_compiler_with_roots(Path::new("/"), toolchain, true, Some(&[]))
                    .unwrap_err()
                    .to_string();
            assert!(err.contains(toolchain), "{err}");
            assert!(err.contains("requires Lean >= 4.31.0"), "{err}");
            assert!(err.contains("update lean-toolchain"), "{err}");
        }
    }

    #[test]
    fn test_lake_trace_toolchain_compatibility() -> Result<()> {
        let _env_guard = native_build_env_guard();
        for version in ["4.31.0", "4.33.1", "4.35.0"] {
            let toolchain = PathBuf::from(format!(
                "/var/lib/sandboxed-node/caches/elan/toolchains/leanprover--lean4---v{version}"
            ));
            if !toolchain.join("bin/lake").is_file() {
                continue;
            }
            for platform in [
                "",
                "platformIndependent = true\n",
                "platformIndependent = false\n",
            ] {
                let dir = make_temp_test_dir("trace_toolchain_compatibility");
                fs::write(
                    dir.join("lean-toolchain"),
                    format!("leanprover/lean4:v{version}\n"),
                )?;
                fs::write(
                    dir.join("lakefile.toml"),
                    format!("name = \"probe\"\n[[lean_lib]]\nname = \"Probe\"\n{platform}"),
                )?;
                fs::create_dir_all(dir.join("Probe"))?;
                fs::write(
                    dir.join("Probe/Dep.lean"),
                    "module\npublic def dep : Nat := 1\n",
                )?;
                let src = "module\npublic import Probe.Dep\npublic def probe : Nat := dep\n";
                fs::write(dir.join("Probe.lean"), src)?;
                let output = Command::new(toolchain.join("bin/lake"))
                    .args(["build", "Probe"])
                    .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
                    .current_dir(&dir)
                    .output()?;
                anyhow::ensure!(
                    output.status.success(),
                    "{version}: {}{}",
                    String::from_utf8_lossy(&output.stdout),
                    String::from_utf8_lossy(&output.stderr)
                );
                let olean = dir.join(".lake/build/lib/lean/Probe.olean");
                let ir_dir = dir.join(".lake/build/ir");
                assert_eq!(olean_requires_ir_sig(&olean), version != "4.31.0");
                let mut raw: serde_json::Value =
                    serde_json::from_slice(&fs::read(olean.with_extension("trace"))?)?;
                assert_eq!(
                    raw["inputs"].as_array().unwrap().len(),
                    if version == "4.31.0" {
                        8
                    } else if platform.contains("false") {
                        10
                    } else {
                        9
                    }
                );
                verify_module_lake_sidecars(&olean, Some(&ir_dir), "Probe", src, true, true)?;
                assert!(verify_module_lake_sidecars(
                    &olean,
                    Some(&ir_dir),
                    "Probe",
                    "changed",
                    true,
                    true
                )
                .is_err());
                let (arts, meta, all) = compute_module_arts_traces(&olean, true, true)?;
                let hash = |p: &Path| verify_and_hash_artifact_bytes(p, true, true).unwrap();
                assert_eq!(arts, lake_mix_hash(1723, hash(&olean)));
                if version == "4.31.0" {
                    assert_eq!(meta, lake_mix_hash(arts, hash(&olean.with_extension("ir"))));
                    assert_eq!(
                        all,
                        lake_mix_hash(
                            lake_mix_hash(meta, hash(&olean.with_extension("olean.server"))),
                            hash(&olean.with_extension("olean.private"))
                        )
                    );
                }
                let cfg = resolve_project_config(&dir)?;
                if platform.contains("false") {
                    query_toolchain_native_spec(&cfg.lean_bin)?;
                }
                let spec = resolve_module_in_package(&cfg.root_pkg, true, "Probe").unwrap();
                assert!(lake_closure_export_info(
                    &cfg,
                    &spec,
                    false,
                    &mut LakeClosureCache::default(),
                    &mut HashSet::new()
                )
                .is_some());
                let dag = build_module_dag(&cfg, &["Probe".into()])?;
                let node = &dag.nodes["Probe"];
                let digest = compute_olean_artifact_set_digest(&olean)?;
                write_lake_module_hashes_and_trace(&cfg, &dag, node, &digest, Some(&digest), true)?;
                let written: serde_json::Value =
                    serde_json::from_slice(&fs::read(olean.with_extension("trace"))?)?;
                let src_idx = if version == "4.31.0" {
                    2
                } else if platform.contains("false") {
                    4
                } else {
                    3
                };
                raw["inputs"][src_idx][0] = written["inputs"][src_idx][0].clone();
                assert_eq!(written["inputs"], raw["inputs"]);
                assert_eq!(written["depHash"], raw["depHash"]);
                assert_eq!(written["outputs"], raw["outputs"]);
                verify_module_lake_sidecars(&olean, Some(&ir_dir), "Probe", src, true, true)?;
                if version != "4.31.0" {
                    fs::remove_file(olean.with_extension("ir.sig"))?;
                    assert!(compute_module_arts_traces(&olean, true, true).is_err());
                    assert!(verify_module_lake_sidecars(
                        &olean,
                        Some(&ir_dir),
                        "Probe",
                        src,
                        true,
                        true
                    )
                    .is_err());
                }
                fs::remove_dir_all(dir)?;
            }
        }
        Ok(())
    }

    #[test]
    fn custom_ir_export_trace() -> Result<()> {
        let _guard = native_build_env_guard();
        let dir = make_temp_test_dir("custom_ir_export");
        let dep = dir.join("dep");
        fs::create_dir_all(dep.join("Dep"))?;
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(dir.join("lakefile.toml"), r#"name = "app"
[[require]]
name = "dep"
path = "dep"
[[lean_exe]]
name = "tool"
root = "Main"
"#)?;
        fs::write(dir.join("lake-manifest.json"), r#"{"version":"1.2.0","name":"app","packagesDir":".lake/packages","packages":[{"type":"path","name":"dep","dir":"dep","configFile":"lakefile.toml","inherited":false}]}"#)?;
        fs::write(dep.join("lakefile.toml"), "name = \"dep\"\nleanLibDir = \"objs\"\nirDir = \"gen\"\n[[lean_lib]]\nname = \"Dep\"\n")?;
        fs::write(dep.join("Dep/Core.lean"), "def val : Nat := 42\n")?;
        fs::write(dep.join("Dep.lean"), "import Dep.Core\ndef answer := val\n")?;
        fs::write(dir.join("Main.lean"), "import Dep\ndef main : IO Unit := IO.println answer\n")?;
        let targets = ["tool".to_string()];
        let mut store = TurboStore::open(Some(&dir.join("store")))?;
        build_project_modules_native(&mut store, &dir, &targets, "trusted-internal", 1, false, true, None)?;

        let cfg = resolve_project_config(&dir)?;
        let mut dag = build_module_dag(&cfg, &targets)?;
        assert_eq!(dag.nodes.len(), 1);
        let check = |dag: &ModuleDag| compute_lake_export_info(
            &cfg, dag, &dag.nodes["Main"], "Dep", &mut HashMap::new(), &mut HashSet::new(),
        );
        assert!(dag.nodes["Main"].needs_c);
        assert_eq!(dag.nodes["Main"].external_olean_deps.len(), 2);
        check(&dag)?;
        // Also resolve the nested import from its package without a flattened entry.
        dag.nodes.get_mut("Main").unwrap().external_olean_deps.retain(|(m, _)| m == "Dep");
        check(&dag)?;
        let c = dep.join(".lake/build/gen/Dep/Core.c");
        fs::remove_file(&c)?;
        fs::write(&c, "/* stale */")?;
        assert!(check(&dag).is_err()); // bytes disagree with the hash
        let hash = c.with_extension("c.hash");
        fs::remove_file(&hash)?;
        fs::write(&hash, format!("{:016x}", lake_hash_bytes(b"/* stale */")))?;
        assert!(check(&dag).is_err()); // matching sidecar still disagrees with the trace
        fs::remove_file(&c)?;
        assert!(check(&dag).is_err());
        dag.nodes.get_mut("Main").unwrap().needs_c = false;
        assert!(check(&dag).is_err()); // stale hash with missing optional C
        fs::remove_file(hash)?;
        check(&dag)?;
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn test_direct_prebuilt_import_requires_valid_trace_and_hash_sidecars() {
        use crate::worktree_test_support::snapshot;

        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("direct_prebuilt_sidecars");
        let ext_dir = dir.join("ext_pkg");
        let proj_dir = dir.join("proj");
        fs::create_dir_all(ext_dir.join("ExtLib")).unwrap();
        fs::create_dir_all(proj_dir.join("App")).unwrap();
        for d in [&ext_dir, &proj_dir] {
            fs::write(d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        }
        fs::write(
            ext_dir.join("lakefile.toml"),
            "name = \"ext_pkg\"\ndefaultTargets = [\"ExtLib\"]\n[[lean_lib]]\nname = \"ExtLib\"\nglobs = [\"ExtLib.+\"]\n",
        )
        .unwrap();
        fs::write(ext_dir.join("ExtLib/Base.lean"), "def extVal : Nat := 7\n").unwrap();
        let st = std::process::Command::new("lake")
            .args(["build", "ExtLib.Base"])
            .current_dir(&ext_dir)
            .status()
            .unwrap();
        assert!(st.success(), "`lake build ExtLib.Base` failed");

        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"app_pkg\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n",
        )
        .unwrap();
        let use_file = proj_dir.join("App/Use.lean");
        let use_src = "import ExtLib.Base\ntheorem use_ok : extVal = 7 := rfl\n";
        fs::write(&use_file, use_src).unwrap();

        let ext_lib_lean = ext_dir.canonicalize().unwrap().join(".lake/build/lib/lean");
        let prev_lp = std::env::var_os("LEAN_PATH");
        std::env::set_var("LEAN_PATH", &ext_lib_lean);

        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut store = TurboStore::open(Some(&dir.join(".turbo_store"))).unwrap();
            build_project_modules_native(
                &mut store,
                &proj_dir,
                &["App.Use".to_string()],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap();

            let canon = proj_dir.canonicalize().unwrap();
            let canon_use = use_file.canonicalize().unwrap();
            assert!(crate::lake_build::is_file_verified_in_lake_build(
                &canon, &canon_use, use_src
            ));
            assert_eq!(
                crate::lake_build::ensure_project_imports_fresh_for_check(
                    &canon,
                    std::slice::from_ref(&canon_use),
                )
                .unwrap(),
                0
            );

            let ext_trace = ext_lib_lean.join("ExtLib/Base.trace");
            let ext_hash = ext_lib_lean.join("ExtLib/Base.olean.hash");
            for (sidecar, label) in [
                (&ext_trace, "missing prebuilt .trace"),
                (&ext_hash, "missing prebuilt .olean.hash"),
            ] {
                let saved = fs::read(sidecar).unwrap();
                fs::remove_file(sidecar).unwrap();

                assert!(
                    !crate::lake_build::is_file_verified_in_lake_build(
                        &canon, &canon_use, use_src
                    ),
                    "{label}: `is_file_verified_in_lake_build` accepted prebuilt import without sidecar"
                );

                fs::write(
                    canon.join("turbo-lean.toml"),
                    "[worktree]\nauto_link = false\n",
                )
                .unwrap();
                let snap_proj = snapshot(&canon).unwrap();
                let snap_ext = snapshot(&ext_dir.canonicalize().unwrap()).unwrap();
                let opt_err = crate::lake_build::ensure_project_imports_fresh_for_check(
                    &canon,
                    std::slice::from_ref(&canon_use),
                )
                .unwrap_err()
                .to_string();
                assert!(
                    opt_err.contains("Worktree opt-out prevents refreshing stale imports")
                        && opt_err.contains("ExtLib.Base"),
                    "{label}: opt-out check missed stale direct prebuilt import: {opt_err}"
                );
                assert_eq!(
                    snapshot(&canon).unwrap(),
                    snap_proj,
                    "{label}: opt-out mutated root `.lake`"
                );
                assert_eq!(
                    snapshot(&ext_dir.canonicalize().unwrap()).unwrap(),
                    snap_ext,
                    "{label}: opt-out mutated external prebuilt `.lake`"
                );
                fs::remove_file(canon.join("turbo-lean.toml")).unwrap();

                assert!(
                    crate::lake_build::ensure_project_imports_fresh_for_check(
                        &canon,
                        std::slice::from_ref(&canon_use),
                    )
                    .is_err(),
                    "{label}: non-opt-out check accepted unbuildable prebuilt import without sidecar"
                );
                assert!(
                    build_project_modules_native(
                        &mut store,
                        &proj_dir,
                        &["App.Use".to_string()],
                        "trusted-internal",
                        1,
                        false,
                        true,
                        None,
                    )
                    .is_err(),
                    "{label}: `build_project_modules_native` accepted prebuilt import without sidecar"
                );

                fs::write(sidecar, saved).unwrap();
            }

            assert_eq!(
                crate::lake_build::ensure_project_imports_fresh_for_check(
                    &canon,
                    std::slice::from_ref(&canon_use),
                )
                .unwrap(),
                0
            );
            build_project_modules_native(
                &mut store,
                &proj_dir,
                &["App.Use".to_string()],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap();
            assert!(crate::lake_build::is_file_verified_in_lake_build(
                &canon, &canon_use, use_src
            ));
        }));

        match prev_lp {
            Some(v) => std::env::set_var("LEAN_PATH", v),
            None => std::env::remove_var("LEAN_PATH"),
        }
        let _ = fs::remove_dir_all(&dir);
        if let Err(e) = result {
            std::panic::resume_unwind(e);
        }
    }

    #[test]
    fn test_prebuilt_import_with_intact_sidecars_rejects_rebuilt_transitive_import() {
        use crate::worktree_test_support::snapshot;

        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("prebuilt_transitive_stale");
        let ext_dir = dir.join("ext_pkg");
        let proj_dir = dir.join("proj");
        fs::create_dir_all(ext_dir.join("Ext")).unwrap();
        fs::create_dir_all(proj_dir.join("App")).unwrap();
        for d in [&ext_dir, &proj_dir] {
            fs::write(d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        }
        fs::write(
            ext_dir.join("lakefile.toml"),
            "name = \"ext_pkg\"\ndefaultTargets = [\"Ext\"]\n[[lean_lib]]\nname = \"Ext\"\nglobs = [\"Ext.+\"]\n",
        )
        .unwrap();
        fs::write(ext_dir.join("Ext/A.lean"), "def n : Nat := 1\n").unwrap();
        fs::write(
            ext_dir.join("Ext/B.lean"),
            "import Ext.A\ntheorem old : n = 1 := rfl\n",
        )
        .unwrap();
        let st = std::process::Command::new("lake")
            .args(["build", "Ext.B"])
            .current_dir(&ext_dir)
            .status()
            .unwrap();
        assert!(st.success(), "`lake build Ext.B` failed");

        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"app_pkg\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n",
        )
        .unwrap();
        let use_file = proj_dir.join("App/Use.lean");
        let use_src = "import Ext.B\ntheorem check_old : n = 1 := old\n";
        fs::write(&use_file, use_src).unwrap();

        let ext_lib_lean = ext_dir.canonicalize().unwrap().join(".lake/build/lib/lean");
        let prev_lp = std::env::var_os("LEAN_PATH");
        std::env::set_var("LEAN_PATH", &ext_lib_lean);

        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut store = TurboStore::open(Some(&dir.join(".turbo_store"))).unwrap();
            build_project_modules_native(
                &mut store,
                &proj_dir,
                &["App.Use".to_string()],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap();

            let canon = proj_dir.canonicalize().unwrap();
            let canon_use = use_file.canonicalize().unwrap();
            assert!(crate::lake_build::is_file_verified_in_lake_build(
                &canon, &canon_use, use_src
            ));
            assert_eq!(
                crate::lake_build::ensure_project_imports_fresh_for_check(
                    &canon,
                    std::slice::from_ref(&canon_use),
                )
                .unwrap(),
                0
            );

            fs::write(ext_dir.join("Ext/A.lean"), "def n : Nat := 2\n").unwrap();
            let st_a = std::process::Command::new("lake")
                .args(["build", "Ext.A"])
                .current_dir(&ext_dir)
                .status()
                .unwrap();
            assert!(st_a.success(), "`lake build Ext.A` failed");
            assert!(ext_lib_lean.join("Ext/B.trace").is_file());
            assert!(ext_lib_lean.join("Ext/B.olean.hash").is_file());

            assert!(
                !crate::lake_build::is_file_verified_in_lake_build(&canon, &canon_use, use_src),
                "`is_file_verified_in_lake_build` accepted prebuilt `Ext.B` after `Ext.A` was rebuilt alone"
            );

            fs::write(
                canon.join("turbo-lean.toml"),
                "[worktree]\nauto_link = false\n",
            )
            .unwrap();
            let snap_proj = snapshot(&canon).unwrap();
            let snap_ext = snapshot(&ext_dir.canonicalize().unwrap()).unwrap();
            let opt_err = crate::lake_build::ensure_project_imports_fresh_for_check(
                &canon,
                std::slice::from_ref(&canon_use),
            )
            .unwrap_err()
            .to_string();
            assert!(
                opt_err.contains("Worktree opt-out prevents refreshing stale imports")
                    && opt_err.contains("Ext.B"),
                "opt-out check missed stale transitive prebuilt import: {opt_err}"
            );
            assert_eq!(
                snapshot(&canon).unwrap(),
                snap_proj,
                "opt-out mutated root `.lake`"
            );
            assert_eq!(
                snapshot(&ext_dir.canonicalize().unwrap()).unwrap(),
                snap_ext,
                "opt-out mutated external prebuilt `.lake`"
            );
            fs::remove_file(canon.join("turbo-lean.toml")).unwrap();

            assert!(
                crate::lake_build::ensure_project_imports_fresh_for_check(
                    &canon,
                    std::slice::from_ref(&canon_use),
                )
                .is_err(),
                "non-opt-out check accepted prebuilt `Ext.B` against incompatible rebuilt `Ext.A`"
            );
            assert!(
                build_project_modules_native(
                    &mut store,
                    &proj_dir,
                    &["App.Use".to_string()],
                    "trusted-internal",
                    1,
                    false,
                    true,
                    None,
                )
                .is_err(),
                "`build_project_modules_native` accepted prebuilt `Ext.B` against incompatible rebuilt `Ext.A`"
            );

            fs::write(
                ext_dir.join("Ext/B.lean"),
                "import Ext.A\ntheorem old : n = 2 := rfl\n",
            )
            .unwrap();
            let st_b = std::process::Command::new("lake")
                .args(["build", "Ext.B"])
                .current_dir(&ext_dir)
                .status()
                .unwrap();
            assert!(
                st_b.success(),
                "`lake build Ext.B` after `Ext.A` update failed"
            );

            let updated_use_src = "import Ext.B\ntheorem check_old : n = 2 := old\n";
            fs::write(&use_file, updated_use_src).unwrap();
            assert_eq!(
                crate::lake_build::ensure_project_imports_fresh_for_check(
                    &canon,
                    std::slice::from_ref(&canon_use),
                )
                .unwrap(),
                0
            );
            build_project_modules_native(
                &mut store,
                &proj_dir,
                &["App.Use".to_string()],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap();
            assert!(crate::lake_build::is_file_verified_in_lake_build(
                &canon,
                &canon_use,
                updated_use_src
            ));

            fs::write(
                ext_dir.join("Ext/Z.lean"),
                "module\n@[expose] public def z : Nat := 1\n",
            )
            .unwrap();
            fs::write(
                ext_dir.join("Ext/Mid.lean"),
                "module\nimport Ext.Z\npublic theorem mid_ok : True := True.intro\nprivate theorem uses_z : z = 1 := rfl\n",
            )
            .unwrap();
            fs::write(
                ext_dir.join("Ext/Top.lean"),
                "module\npublic import Ext.Mid\npublic def top : Nat := 1\n",
            )
            .unwrap();
            let st_top = std::process::Command::new("lake")
                .args(["build", "Ext.Top"])
                .current_dir(&ext_dir)
                .status()
                .unwrap();
            assert!(st_top.success(), "`lake build Ext.Top` failed");

            let mod_use_src = "module\nimport Ext.Top\ndef useTop : Nat := top\n";
            fs::write(&use_file, mod_use_src).unwrap();
            assert_eq!(
                crate::lake_build::ensure_project_imports_fresh_for_check(
                    &canon,
                    std::slice::from_ref(&canon_use),
                )
                .unwrap(),
                0
            );
            build_project_modules_native(
                &mut store,
                &proj_dir,
                &["App.Use".to_string()],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap();
            assert!(crate::lake_build::is_file_verified_in_lake_build(
                &canon,
                &canon_use,
                mod_use_src
            ));

            fs::write(
                ext_dir.join("Ext/Z.lean"),
                "module\n@[expose] public def z : Nat := 9\n",
            )
            .unwrap();
            let st_z = std::process::Command::new("lake")
                .args(["build", "Ext.Z"])
                .current_dir(&ext_dir)
                .status()
                .unwrap();
            assert!(st_z.success(), "`lake build Ext.Z` failed");
            assert!(ext_lib_lean.join("Ext/Mid.trace").is_file());
            assert!(ext_lib_lean.join("Ext/Top.trace").is_file());

            assert!(
                !crate::lake_build::is_file_verified_in_lake_build(&canon, &canon_use, mod_use_src),
                "module-mode private transitive import `Ext.Z` rebuild must invalidate `Ext.Top`"
            );
            assert!(crate::lake_build::ensure_project_imports_fresh_for_check(
                &canon,
                std::slice::from_ref(&canon_use),
            )
            .is_err());
            assert!(build_project_modules_native(
                &mut store,
                &proj_dir,
                &["App.Use".to_string()],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .is_err());

            let lean_ns_dir = dir.join("lean_ns_pkg");
            fs::create_dir_all(lean_ns_dir.join("Lean")).unwrap();
            fs::write(
                lean_ns_dir.join("lean-toolchain"),
                "leanprover/lean4:v4.36.0\n",
            )
            .unwrap();
            fs::write(
                lean_ns_dir.join("lakefile.toml"),
                "name = \"lean_ns_pkg\"\ndefaultTargets = [\"LeanExternal\"]\n[[lean_lib]]\nname = \"LeanExternal\"\nroots = [\"Lean.ExternalA\", \"Lean.ExternalB\"]\n",
            )
            .unwrap();
            fs::write(
                lean_ns_dir.join("Lean/ExternalA.lean"),
                "def n : Nat := 1\n",
            )
            .unwrap();
            fs::write(
                lean_ns_dir.join("Lean/ExternalB.lean"),
                "import Lean.ExternalA\ntheorem old : n = 1 := rfl\n",
            )
            .unwrap();
            let st_lns = std::process::Command::new("lake")
                .args(["build", "Lean.ExternalB"])
                .current_dir(&lean_ns_dir)
                .status()
                .unwrap();
            assert!(st_lns.success(), "`lake build Lean.ExternalB` failed");

            let lean_ns_lib_lean = lean_ns_dir
                .canonicalize()
                .unwrap()
                .join(".lake/build/lib/lean");
            std::env::set_var("LEAN_PATH", &lean_ns_lib_lean);

            let lean_use_src = "import Lean.ExternalB\ntheorem accepted : n = 1 := old\n";
            fs::write(&use_file, lean_use_src).unwrap();
            build_project_modules_native(
                &mut store,
                &proj_dir,
                &["App.Use".to_string()],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap();
            let helper_file = proj_dir.join("App/Helper.lean");
            let helper_src = "import App.Use\ntheorem helper_ok : n = 1 := accepted\n";
            fs::write(&helper_file, helper_src).unwrap();
            build_project_modules_native(
                &mut store,
                &proj_dir,
                &["App.Helper".to_string()],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap();
            let canon_helper = helper_file.canonicalize().unwrap();
            assert!(crate::lake_build::is_file_verified_in_lake_build(
                &canon,
                &canon_helper,
                helper_src
            ));
            assert!(crate::lake_build::is_file_verified_in_lake_build(
                &canon,
                &canon_use,
                lean_use_src
            ));
            let _ = fs::remove_file(proj_dir.join(".lake/build/.turbo_verified_sources.json"));
            assert_eq!(
                crate::lake_build::ensure_project_imports_fresh_for_check(
                    &canon,
                    std::slice::from_ref(&canon_helper),
                )
                .unwrap(),
                0
            );
            let iface_before = crate::lake_build::compute_imported_olean_interface_hashes(
                lean_use_src,
                &canon,
                None,
            );
            assert!(
                iface_before
                    .iter()
                    .any(|e| e.starts_with("Lean.ExternalA:")),
                "expected `Lean.ExternalA` in imported interface hashes: {iface_before:?}"
            );

            fs::write(
                lean_ns_dir.join("Lean/ExternalA.lean"),
                "def n : Nat := 2\n",
            )
            .unwrap();
            let st_lns_a = std::process::Command::new("lake")
                .args(["build", "Lean.ExternalA"])
                .current_dir(&lean_ns_dir)
                .status()
                .unwrap();
            assert!(st_lns_a.success(), "`lake build Lean.ExternalA` failed");
            assert!(lean_ns_lib_lean.join("Lean/ExternalB.trace").is_file());
            assert!(lean_ns_lib_lean.join("Lean/ExternalB.olean.hash").is_file());

            let iface_after = crate::lake_build::compute_imported_olean_interface_hashes(
                lean_use_src,
                &canon,
                None,
            );
            assert_ne!(iface_before, iface_after);

            assert!(
                !crate::lake_build::is_file_verified_in_lake_build(&canon, &canon_use, lean_use_src),
                "`is_file_verified_in_lake_build` accepted stale `Lean.ExternalB` after `Lean.ExternalA` rebuild"
            );
            assert!(
                !crate::lake_build::is_file_verified_in_lake_build(
                    &canon,
                    &canon_helper,
                    helper_src
                ),
                "`is_file_verified_in_lake_build` accepted `App.Helper` over stale `Lean.ExternalB`"
            );
            assert!(
                crate::lake_build::ensure_project_imports_fresh_for_check(
                    &canon,
                    std::slice::from_ref(&canon_use),
                )
                .is_err(),
                "`ensure_project_imports_fresh_for_check` accepted stale `Lean.ExternalB`"
            );
            let _ = fs::remove_dir_all(proj_dir.join(".lake"));
            assert!(
                build_project_modules_native(
                    &mut store,
                    &proj_dir,
                    &["App.Use".to_string()],
                    "trusted-internal",
                    1,
                    false,
                    true,
                    None,
                )
                .is_err(),
                "`build_project_modules_native` treated `Lean.ExternalB` as built-in and accepted stale artifact"
            );
        }));

        match prev_lp {
            Some(v) => std::env::set_var("LEAN_PATH", v),
            None => std::env::remove_var("LEAN_PATH"),
        }
        let _ = fs::remove_dir_all(&dir);
        if let Err(e) = result {
            std::panic::resume_unwind(e);
        }
    }

    #[test]
    fn test_prebuilt_import_over_source_backed_dependency_closure_fresh_and_stale() {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("prebuilt_over_source_dep");
        let ext_dir = dir.join("toolchains").join("ext_pkg");
        let proj_dir = dir.join("proj");
        let dep_dir = proj_dir.join(".lake/packages/dep_pkg");
        fs::create_dir_all(ext_dir.join("Ext")).unwrap();
        fs::create_dir_all(dep_dir.join("Dep")).unwrap();
        fs::create_dir_all(proj_dir.join("App")).unwrap();
        for d in [&ext_dir, &dep_dir, &proj_dir] {
            fs::write(d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        }
        fs::write(
            dep_dir.join("lakefile.toml"),
            "name = \"dep_pkg\"\ndefaultTargets = [\"Dep\"]\n[[lean_lib]]\nname = \"Dep\"\nglobs = [\"Dep.+\"]\n",
        )
        .unwrap();
        fs::write(dep_dir.join("Dep/Base.lean"), "def baseVal : Nat := 7\n").unwrap();
        fs::write(
            dep_dir.join("Dep/Value.lean"),
            "import Dep.Base\ndef depVal : Nat := baseVal\n",
        )
        .unwrap();

        fs::write(
            ext_dir.join("lakefile.toml"),
            format!(
                "name = \"ext_pkg\"\ndefaultTargets = [\"Ext\"]\n[[require]]\nname = \"dep_pkg\"\npath = {:?}\n[[lean_lib]]\nname = \"Ext\"\nglobs = [\"Ext.+\"]\n",
                dep_dir.canonicalize().unwrap().to_string_lossy()
            ),
        )
        .unwrap();
        fs::write(
            ext_dir.join("Ext/Wrap.lean"),
            "import Dep.Value\ndef wrapVal : Nat := depVal\n",
        )
        .unwrap();

        let dep_lib_lean = dep_dir.canonicalize().unwrap().join(".lake/build/lib/lean");
        fs::write(
            ext_dir.join("lake-manifest.json"),
            format!(
                r#"{{"version": "1.2.0", "packagesDir": ".lake/packages", "packages": [{{"type": "path", "name": "dep_pkg", "dir": {:?}, "configFile": "lakefile.toml", "inherited": false}}], "name": "ext_pkg", "lakeDir": ".lake", "fixedToolchain": false}}"#,
                dep_dir.canonicalize().unwrap().to_string_lossy()
            ),
        )
        .unwrap();
        let prev_lp = std::env::var_os("LEAN_PATH");

        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            fs::write(
                proj_dir.join("lake-manifest.json"),
                r#"{"version": "1.2.0", "packagesDir": ".lake/packages", "packages": [{"type": "path", "name": "dep_pkg", "dir": ".lake/packages/dep_pkg", "configFile": "lakefile.toml", "inherited": false}], "name": "app_pkg", "lakeDir": ".lake", "fixedToolchain": false}"#,
            )
            .unwrap();
            fs::write(
                proj_dir.join("lakefile.toml"),
                "name = \"app_pkg\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n",
            )
            .unwrap();
            let use_file = proj_dir.join("App/Use.lean");
            let use_src = "import Ext.Wrap\ntheorem wrap_ok : wrapVal = 7 := rfl\n";
            fs::write(&use_file, use_src).unwrap();

            let st_dep = std::process::Command::new("lake")
                .args(["build", "Dep.Value"])
                .current_dir(&dep_dir)
                .status()
                .unwrap();
            assert!(st_dep.success(), "`lake build Dep.Value` failed");
            let st_ext = std::process::Command::new("lake")
                .args(["build", "Ext.Wrap"])
                .current_dir(&ext_dir)
                .status()
                .unwrap();
            assert!(st_ext.success(), "`lake build Ext.Wrap` failed");

            let ext_lib_lean = ext_dir.canonicalize().unwrap().join(".lake/build/lib/lean");
            std::env::set_var("LEAN_PATH", &ext_lib_lean);

            let cfg = resolve_project_config_with_trust(&proj_dir, false).unwrap();
            let dag = build_module_dag_with_trust(&cfg, &["App.Use".to_string()], false).unwrap();
            let use_node = dag.nodes.get("App.Use").unwrap();
            let ext_names: Vec<&str> = use_node
                .external_olean_deps
                .iter()
                .map(|(m, _)| m.as_str())
                .collect();
            assert_eq!(ext_names, vec!["Dep.Base", "Dep.Value", "Ext.Wrap"]);

            let mut store = TurboStore::open(Some(&dir.join(".turbo_store"))).unwrap();
            let rep = build_project_modules_native(
                &mut store,
                &proj_dir,
                &["App.Use".to_string()],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .unwrap();
            assert_eq!(rep.modules_compiled, 1);

            let canon = proj_dir.canonicalize().unwrap();
            let canon_use = use_file.canonicalize().unwrap();
            assert!(crate::lake_build::is_file_verified_in_lake_build(
                &canon, &canon_use, use_src
            ));
            assert_eq!(
                crate::lake_build::ensure_project_imports_fresh_for_check(
                    &canon,
                    std::slice::from_ref(&canon_use),
                )
                .unwrap(),
                0
            );
            let iface_before =
                crate::lake_build::compute_imported_olean_interface_hashes(use_src, &canon, None);
            assert!(iface_before.iter().any(|e| e.starts_with("Ext.Wrap:")));
            assert!(iface_before.iter().any(|e| e.starts_with("Dep.Value:")));
            assert!(iface_before.iter().any(|e| e.starts_with("Dep.Base:")));

            fs::write(dep_dir.join("Dep/Base.lean"), "def baseVal : Nat := 99\n").unwrap();
            let st_base = std::process::Command::new("lake")
                .args(["build", "Dep.Base"])
                .current_dir(&dep_dir)
                .status()
                .unwrap();
            assert!(st_base.success(), "`lake build Dep.Base` failed");
            assert!(ext_lib_lean.join("Ext/Wrap.trace").is_file());
            assert!(dep_lib_lean.join("Dep/Value.trace").is_file());

            let iface_after =
                crate::lake_build::compute_imported_olean_interface_hashes(use_src, &canon, None);
            assert_ne!(iface_before, iface_after);
            assert!(!crate::lake_build::is_file_verified_in_lake_build(
                &canon, &canon_use, use_src
            ));
            assert!(crate::lake_build::ensure_project_imports_fresh_for_check(
                &canon,
                std::slice::from_ref(&canon_use),
            )
            .is_err());
            assert!(build_project_modules_native(
                &mut store,
                &proj_dir,
                &["App.Use".to_string()],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )
            .is_err());
        }));

        match prev_lp {
            Some(v) => std::env::set_var("LEAN_PATH", v),
            None => std::env::remove_var("LEAN_PATH"),
        }
        let _ = fs::remove_dir_all(&dir);
        if let Err(e) = result {
            std::panic::resume_unwind(e);
        }
    }

    #[test]
    fn test_raw_sqlite_replay_row_and_checkout_local_store_never_suppress_kernel_replay(
    ) -> Result<()> {
        let _env_lock_guard = native_build_env_guard();
        let _env_guard = BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = make_temp_test_dir("replay_sqlite_mac_and_local_store");
        let toolchain = "leanprover/lean4:v4.36.0\n";
        let Ok((lean_bin, _, _, _)) = resolve_toolchain_compiler(&dir, toolchain.trim()) else {
            let _ = fs::remove_dir_all(&dir);
            return Ok(());
        };
        if !lean_bin.is_file() {
            let _ = fs::remove_dir_all(&dir);
            return Ok(());
        }
        let proj = dir.join("proj");
        let dep = proj.join(".lake/packages/dep");
        fs::create_dir_all(dep.join("Dep"))?;
        fs::create_dir_all(dep.join("Forge"))?;
        fs::write(proj.join("lean-toolchain"), toolchain)?;
        fs::write(dep.join("lean-toolchain"), toolchain)?;
        let forge_src = "import Lean\nopen Lean Elab Command\nelab \"forge_bad\" : command => do\n  let k := Name.mkStr (Name.mkStr .anonymous \"debug\") (\"skip\" ++ \"KernelTC\")\n  withScope (fun sc => { sc with opts := sc.opts.setBool k true }) do\n    liftCoreM <| addDecl <| .thmDecl {\n      name := `bad, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }\nforge_bad\n";
        fs::write(dep.join("Forge/Bad.lean"), forge_src)?;
        let bad_src = "theorem bad : False := True.intro\n";
        fs::write(dep.join("Dep/Bad.lean"), bad_src)?;
        fs::write(
            dep.join("lakefile.toml"),
            "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n[[lean_lib]]\nname = \"Forge\"\n",
        )?;
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"app\"\ndefaultTargets = [\"App\"]\n[[require]]\nname = \"dep\"\npath = \".lake/packages/dep\"\n[[lean_lib]]\nname = \"App\"\n",
        )?;
        fs::write(
            proj.join("lake-manifest.json"),
            r#"{"version": "1.2.0", "packagesDir": ".lake/packages", "packages": [{"type": "path", "name": "dep", "dir": ".lake/packages/dep", "configFile": "lakefile.toml", "inherited": false}], "name": "app", "lakeDir": ".lake", "fixedToolchain": false}"#,
        )?;
        fs::write(
            proj.join("App.lean"),
            "import Dep.Bad\ntheorem uses_bad : False := bad\n",
        )?;
        let lake_bin = lean_bin.parent().expect("lean bin parent").join("lake");
        let lake_out = Command::new(&lake_bin)
            .args(["build", "Forge.Bad"])
            .current_dir(&proj)
            .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
            .output()?;
        anyhow::ensure!(
            lake_out.status.success(),
            "lake build Forge.Bad: {}",
            String::from_utf8_lossy(&lake_out.stderr)
        );
        let forge_lib = dep.join(".lake/build/lib/lean/Forge");
        let dep_lib = dep.join(".lake/build/lib/lean/Dep");
        fs::create_dir_all(&dep_lib)?;
        fs::copy(forge_lib.join("Bad.olean"), dep_lib.join("Bad.olean"))?;
        fs::copy(forge_lib.join("Bad.ilean"), dep_lib.join("Bad.ilean"))?;
        let cfg = resolve_project_config(&proj)?;
        let dep_cfg = &cfg.dep_pkgs[0];
        let dep_olean = dep.join(".lake/build/lib/lean/Dep/Bad.olean");
        let ob = fs::read(&dep_olean)?;
        let ib = fs::read(dep_olean.with_extension("ilean"))?;
        let (oh, ih, sh) = (
            lake_hash_bytes(&ob),
            lake_hash_bytes(&ib),
            lake_hash_text(bad_src),
        );
        fs::write(
            format!("{}.hash", dep_olean.display()),
            format!("{oh:016x}"),
        )?;
        fs::write(
            format!("{}.hash", dep_olean.with_extension("ilean").display()),
            format!("{ih:016x}"),
        )?;
        let z = 0u64;
        let dh = lake_mix_hash(
            lake_mix_hash(lake_mix_hash(lake_mix_hash(LAKE_NIL_HASH, z), z), z),
            sh,
        );
        let tj = serde_json::json!({
            "schemaVersion": "2025-09-10",
            "depHash": format!("{dh:016x}"),
            "inputs": [["a", format!("{z:016x}")], ["b", format!("{z:016x}")], ["c", format!("{z:016x}")], ["src", format!("{sh:016x}")]],
            "outputs": serde_json::Value::Null,
        });
        fs::write(dep_olean.with_extension("trace"), serde_json::to_vec(&tj)?)?;
        let ws_inputs = workspace_lake_inputs_digest(&cfg)?;
        let forged_manifest = serde_json::json!({
            "pkg_name": dep_cfg.name,
            "toolchain": cfg.toolchain,
            "lean_githash": cfg.lean_githash,
            "pkg_config_digest": dep_cfg.config_digest,
            "lake_inputs_digest": &ws_inputs,
            "workspace_config_digest": cfg.canonical_config_digest,
            "allowed_axioms": crate::splitter::allowed_axioms(),
            "kernel_policy_digest": crate::splitter::current_kernel_policy_digest(),
            "modules": {
                "Dep/Bad.lean": {
                    "src_blake3": blake3::hash(bad_src.as_bytes()).to_hex().to_string(),
                    "olean_artifact_digest": compute_olean_artifact_set_digest(&dep_olean)?,
                    "lake_inputs_digest": &ws_inputs,
                    "kernel_audited": true,
                    "import_olean_digests": {},
                }
            }
        });
        fs::write(
            dep.join(".lake/build/.turbo_verified_sources.json"),
            serde_json::to_vec(&forged_manifest)?,
        )?;
        let (lp_env, _) = build_lean_search_path(&cfg, false);
        let art_dig = compute_replayed_olean_ilean_digest(&dep_olean)?;
        let env_dig = compute_olean_transitive_env_digest(&cfg, &lp_env, &dep_olean)?;

        // 1. External verifier store with raw SQLite row insertion into both `kernel_replayed_oleans`
        // and `kernel_replayed_oleans_auth` (forged MAC): `check` and `build` MUST still run
        // independent kernel replay and reject `Dep.Bad` (`KernelReplay`)!
        let mut ext_store = TurboStore::open(Some(&dir.join("external_cache")))?;
        ext_store.conn.execute(
            "INSERT INTO kernel_replayed_oleans (artifact_digest, replay_version, toolchain_hash, module_name, verified_at)
             VALUES (?1, ?2, ?3, 'Dep.Bad', 1)",
            rusqlite::params![
                &art_dig,
                i64::from(crate::zygote::ZYGOTE_REPLAY_VERSION),
                &cfg.lean_githash
            ],
        )?;
        ext_store.conn.execute(
            "INSERT INTO kernel_replayed_oleans_auth (artifact_digest, environment_digest, replay_version, toolchain_hash, module_name, replay_mac, verified_at)
             VALUES (?1, ?2, ?3, ?4, 'Dep.Bad', 'ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff', 1)",
            rusqlite::params![
                &art_dig,
                &env_dig,
                i64::from(crate::zygote::ZYGOTE_REPLAY_VERSION),
                &cfg.lean_githash
            ],
        )?;
        assert!(
            !is_olean_replayed_in_store(&ext_store, &cfg, &lp_env, &dep_olean),
            "unauthenticated SQLite row must never grant replay authority"
        );
        let check_err = crate::check::evaluate_check_command_value(
            &mut ext_store,
            proj.join("App.lean"),
            None,
            proj.clone(),
        )
        .unwrap_err();
        assert!(
            format!("{check_err:#}").contains("KernelReplay"),
            "raw SQLite row suppressed check kernel replay: {check_err:#}"
        );
        let build_err = build_project_modules_native(
            &mut ext_store,
            &proj,
            &[],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .unwrap_err();
        assert!(
            format!("{build_err:#}").contains("KernelReplay"),
            "raw SQLite row suppressed native build kernel replay: {build_err:#}"
        );

        // 2. Checkout-local store (`proj/.turbo-cache`): even if an attacker writes a valid 0600
        // `.verifier_replay_hmac_key` AND valid keyed MAC inside the checkout, checkout-local stores
        // are rejected as replay authority and kernel replay still executes and rejects `Dep.Bad`!
        let local_cache = proj.join(".turbo-cache");
        let mut local_store = TurboStore::open(Some(&local_cache))?;
        let attacker_key = [0x42u8; 32];
        let key_path = local_cache.join(".verifier_replay_hmac_key");
        fs::write(&key_path, attacker_key)?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&key_path, fs::Permissions::from_mode(0o600))?;
        }
        let mut mac_msg = Vec::new();
        mac_msg.extend_from_slice(b"turbo-lean-verifier-replay-mac-v1\n");
        mac_msg.extend_from_slice(&(art_dig.len() as u64).to_le_bytes());
        mac_msg.extend_from_slice(art_dig.as_bytes());
        mac_msg.extend_from_slice(&(env_dig.len() as u64).to_le_bytes());
        mac_msg.extend_from_slice(env_dig.as_bytes());
        mac_msg.extend_from_slice(&crate::zygote::ZYGOTE_REPLAY_VERSION.to_le_bytes());
        mac_msg.extend_from_slice(&(cfg.lean_githash.len() as u64).to_le_bytes());
        mac_msg.extend_from_slice(cfg.lean_githash.as_bytes());
        let attacker_mac = blake3::keyed_hash(&attacker_key, &mac_msg)
            .to_hex()
            .to_string();
        local_store.conn.execute(
            "INSERT INTO kernel_replayed_oleans_auth (artifact_digest, environment_digest, replay_version, toolchain_hash, module_name, replay_mac, verified_at)
             VALUES (?1, ?2, ?3, ?4, 'Dep.Bad', ?5, 1)",
            rusqlite::params![
                &art_dig,
                &env_dig,
                i64::from(crate::zygote::ZYGOTE_REPLAY_VERSION),
                &cfg.lean_githash,
                &attacker_mac
            ],
        )?;
        assert!(
            !is_olean_replayed_in_store(&local_store, &cfg, &lp_env, &dep_olean),
            "checkout-local store must never be accepted as replay authority"
        );
        let local_check_err = crate::check::evaluate_check_command_value(
            &mut local_store,
            proj.join("App.lean"),
            None,
            proj.clone(),
        )
        .unwrap_err();
        assert!(
            format!("{local_check_err:#}").contains("KernelReplay"),
            "checkout-local store suppressed kernel replay: {local_check_err:#}"
        );

        // 3. Transitive import environment binding: if `Mid` imports `Base` (`def k : Nat := 1`)
        // and `Mid` is genuinely replayed & MAC-authenticated in `ext_store`, modifying `Base`'s
        // `.olean` on disk immediately invalidates `Mid`'s replay authority (`env_dig` changes)
        // even when `Mid.olean` bytes themselves are untouched!
        let env_proj = dir.join("env_proj");
        fs::create_dir_all(env_proj.join("Pkg"))?;
        fs::write(env_proj.join("lean-toolchain"), toolchain)?;
        fs::write(
            env_proj.join("lakefile.toml"),
            "name = \"env_proj\"\ndefaultTargets = [\"Pkg\"]\n[[lean_lib]]\nname = \"Pkg\"\nroots = [\"Pkg.Base\", \"Pkg.Mid\"]\n",
        )?;
        fs::write(env_proj.join("Pkg/Base.lean"), "def k : Nat := 1\n")?;
        fs::write(
            env_proj.join("Pkg/Mid.lean"),
            "import Pkg.Base\ntheorem mid_ok : k = 1 := rfl\n",
        )?;
        build_project_modules_native(
            &mut ext_store,
            &env_proj,
            &[],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )?;
        let env_cfg = resolve_project_config(&env_proj)?;
        let (env_lp, _) = build_lean_search_path(&env_cfg, false);
        let mid_olean = env_proj.join(".lake/build/lib/lean/Pkg/Mid.olean");
        let base_olean = env_proj.join(".lake/build/lib/lean/Pkg/Base.olean");
        assert!(
            is_olean_replayed_in_store(&ext_store, &env_cfg, &env_lp, &mid_olean),
            "freshly audited Mid.olean must hold authenticated replay authority under Base v1"
        );
        fs::write(env_proj.join("Pkg/Base.lean"), "def k : Nat := 2\n")?;
        let recompile_base = Command::new(&env_cfg.lean_bin)
            .arg("-R")
            .arg(&env_proj)
            .arg(env_proj.join("Pkg/Base.lean"))
            .arg("-o")
            .arg(&base_olean)
            .arg("-i")
            .arg(base_olean.with_extension("ilean"))
            .current_dir(&env_proj)
            .env("LEAN_PATH", &env_lp)
            .output()?;
        anyhow::ensure!(
            recompile_base.status.success(),
            "lean Base.lean v2: {}",
            String::from_utf8_lossy(&recompile_base.stderr)
        );
        assert!(
            !is_olean_replayed_in_store(&ext_store, &env_cfg, &env_lp, &mid_olean),
            "editing child Base.olean must invalidate parent Mid.olean replay authority"
        );

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn test_prebuilt_dependency_checking_weakening_directive_and_missing_source_rejected(
    ) -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = make_temp_test_dir("dep_source_hygiene");
        let (proj, dep) = (dir.join("app"), dir.join("app/.lake/packages/dep"));
        fs::create_dir_all(dep.join("Dep"))?;
        let toolchain = include_str!("../../../lean/lean-toolchain");
        fs::write(proj.join("lean-toolchain"), toolchain)?;
        fs::write(dep.join("lean-toolchain"), toolchain)?;
        fs::write(
            dep.join("lakefile.toml"),
            "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n",
        )?;
        let dep_src = "set_option debug.skipKernelTC true\ntheorem ok : True := True.intro\n";
        fs::write(dep.join("Dep/Weak.lean"), dep_src)?;
        fs::write(
            proj.join("lake-manifest.json"),
            r#"{"version": "1.2.0", "packagesDir": ".lake/packages", "packages": [{"type": "path", "name": "dep", "dir": ".lake/packages/dep", "configFile": "lakefile.toml", "inherited": false}], "name": "app", "lakeDir": ".lake", "fixedToolchain": false}"#,
        )?;
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"app\"\ndefaultTargets = [\"App\"]\n[[require]]\nname = \"dep\"\npath = \".lake/packages/dep\"\n[[lean_lib]]\nname = \"App\"\n",
        )?;
        fs::write(
            proj.join("App.lean"),
            "import Dep.Weak\ntheorem uses_ok : True := ok\n",
        )?;

        let cfg = resolve_project_config(&proj)?;
        let lake_bin = cfg.lean_bin.parent().expect("lean bin parent").join("lake");
        let lake_out = Command::new(&lake_bin)
            .args(["build", "App"])
            .current_dir(&proj)
            .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
            .output()?;
        anyhow::ensure!(
            lake_out.status.success(),
            "lake build App: {} {}",
            String::from_utf8_lossy(&lake_out.stdout),
            String::from_utf8_lossy(&lake_out.stderr)
        );

        let mut store = TurboStore::open(Some(&dir.join("cache")))?;

        // 1. `check` rejects importing a prebuilt dependency whose `.lean` source contains
        // `set_option debug.skipKernelTC true`, even though `ok : True := True.intro` kernel-replays cleanly.
        let check_err = crate::check::evaluate_check_command_value(
            &mut store,
            proj.join("App.lean"),
            None,
            proj.clone(),
        )
        .unwrap_err();
        let check_msg = format!("{check_err:#}");
        assert!(
            check_msg.contains("checking-weakening")
                || check_msg.contains("Soundness hygiene violation"),
            "check must reject prebuilt dependency checking-weakening directive: {check_msg}"
        );

        // 2. `ci-verify` rejects the prebuilt dependency as well.
        let ci_err = crate::pr_verify::run_ci_verify_command(
            &mut store,
            true,
            "trusted".to_string(),
            proj.clone(),
            None,
            None,
            false,
            None,
        )
        .unwrap_err();
        let ci_msg = format!("{ci_err:#}");
        assert!(
            ci_msg.contains("checking-weakening") || ci_msg.contains("Soundness hygiene violation"),
            "ci-verify must reject prebuilt dependency checking-weakening directive: {ci_msg}"
        );

        // 3. `pr-verify` rejects a PR whose dependency has `set_option debug.skipKernelTC true`.
        for args in [
            vec!["init"],
            vec!["config", "user.email", "test@example.com"],
            vec!["config", "user.name", "Test"],
            vec![
                "add",
                "lean-toolchain",
                "lakefile.toml",
                "lake-manifest.json",
                "App.lean",
            ],
            vec!["commit", "-m", "base"],
        ] {
            let g = Command::new("git")
                .args(&args)
                .current_dir(&proj)
                .output()?;
            anyhow::ensure!(
                g.status.success(),
                "git {:?}: {}",
                args,
                String::from_utf8_lossy(&g.stderr)
            );
        }
        fs::write(
            proj.join("App.lean"),
            "import Dep.Weak\ntheorem uses_ok : True := by exact ok\n",
        )?;
        let receipt_path = dir.join("pr_receipt.json");
        let pr_err = crate::pr_verify::run_pr_verify_command(
            &mut store,
            true,
            proj.clone(),
            "HEAD".to_string(),
            "trusted".to_string(),
            true,
            Some(receipt_path.clone()),
            None,
            None,
            None,
            false,
            2,
            None,
        )
        .unwrap_err();
        let pr_msg = format!("{pr_err:#}");
        assert!(
            pr_msg.contains("checking-weakening") || pr_msg.contains("Soundness hygiene violation"),
            "pr-verify must reject prebuilt dependency checking-weakening directive: {pr_msg}"
        );
        assert!(
            !receipt_path.exists(),
            "rejected pr-verify must emit no receipt"
        );

        // 4. Deleting `Dep/Weak.lean` while leaving `Dep/Weak.olean` in `.lake/packages/dep/.lake/build/lib/lean`
        // must also fail closed on both `check` and `pr-verify` due to missing package `.lean` source.
        fs::remove_file(dep.join("Dep/Weak.lean"))?;
        let missing_src_check = crate::check::evaluate_check_command_value(
            &mut store,
            proj.join("App.lean"),
            None,
            proj.clone(),
        )
        .unwrap_err();
        let missing_check_msg = format!("{missing_src_check:#}");
        assert!(
            missing_check_msg.contains("no resolvable `.lean` source")
                || missing_check_msg.contains("unidentified or shadowed prebuilt module Dep.Weak"),
            "check must reject package `.olean` without `.lean` source: {missing_check_msg}"
        );
        let missing_src_pr = crate::pr_verify::run_pr_verify_command(
            &mut store,
            true,
            proj.clone(),
            "HEAD".to_string(),
            "trusted".to_string(),
            true,
            Some(receipt_path.clone()),
            None,
            None,
            None,
            false,
            2,
            None,
        )
        .unwrap_err();
        let missing_pr_msg = format!("{missing_src_pr:#}");
        assert!(
            missing_pr_msg.contains("no resolvable `.lean` source")
                || missing_pr_msg.contains("unidentified or shadowed prebuilt module Dep.Weak"),
            "pr-verify must reject package `.olean` without `.lean` source: {missing_pr_msg}"
        );
        assert!(!receipt_path.exists());

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_round9_external_dep_pruning_and_cross_pkg_same_lib_shared_local_modules() -> Result<()>
    {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("round9_ext_dep_and_cross_pkg_shared");

        // Subtest A (§1.B.1): Multi-hop prebuilt dependency (`App.Main -> Dep.Mid -> Dep.Base`)
        // with `root` `precompileModules = false`, `dep` `precompileModules = false`, promoted via
        // `App.Main:dynlib` (`explicit_dynlib_mods`), must NOT leave `Dep.Base` in both
        // `dag.nodes` and `App.Main.external_olean_deps`.
        let proj_a = dir.join("proj_a");
        let dep_a = proj_a.join(".lake/packages/dep_a");
        fs::create_dir_all(proj_a.join("App"))?;
        fs::create_dir_all(dep_a.join("Dep"))?;
        for d in [&proj_a, &dep_a] {
            fs::write(d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        }
        fs::write(
            dep_a.join("lakefile.toml"),
            "name = \"dep_a\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nglobs = [\"Dep.+\"]\n",
        )?;
        fs::write(dep_a.join("Dep/Base.lean"), "def baseVal : Nat := 10\n")?;
        fs::write(
            dep_a.join("Dep/Mid.lean"),
            "import Dep.Base\ndef midVal : Nat := baseVal + 1\n",
        )?;
        let st = Command::new("lake")
            .args(["build", "Dep.Mid"])
            .current_dir(&dep_a)
            .status()?;
        assert!(st.success(), "`lake build Dep.Mid` failed in dep_a");

        fs::write(
            proj_a.join("lakefile.toml"),
            "name = \"root_a\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n",
        )?;
        fs::write(
            proj_a.join("lake-manifest.json"),
            r#"{"version":"1.1.0","packagesDir":".lake/packages","packages":[{"type":"path","name":"dep_a","dir":".lake/packages/dep_a"}]}"#,
        )?;
        fs::write(
            proj_a.join("App/Helper.lean"),
            "import Dep.Mid\ndef helperVal : Nat := midVal\n",
        )?;
        fs::write(
            proj_a.join("App/Main.lean"),
            "import App.Helper\ndef mainVal : Nat := helperVal + 1\n",
        )?;

        let cfg_a = resolve_project_config(&proj_a)?;
        let dag_a = build_module_dag_with_trust(
            &cfg_a,
            &["App.Helper".to_string(), "App.Main:dynlib".to_string()],
            false,
        )?;
        assert!(
            dag_a.nodes.contains_key("Dep.Mid") && dag_a.nodes.contains_key("Dep.Base"),
            "Dep.Mid and Dep.Base must be promoted into dag.nodes for same-lib-name :dynlib"
        );
        for (mod_name, node) in &dag_a.nodes {
            for (ext_m, _) in &node.external_olean_deps {
                assert!(
                    !dag_a.nodes.contains_key(ext_m),
                    "node `{mod_name}` kept `{ext_m}` in external_olean_deps while `{ext_m}` is in dag.nodes"
                );
            }
        }

        // Subtest B (§1.B.2): `root_pkg` and `dep_pkg` both define non-precompiled `lean_lib Foo`.
        // `App.A` (`root_pkg` `Foo`) imports `Dep.Mid -> Dep.Base` (`dep_pkg` `Foo`, with fresh `.olean`s),
        // and `Bar` (`precompileModules = true`) imports `App.B` (`root_pkg` `Foo`), triggering `Foo:shared`
        // AFTER `App.A` is processed. Both `Dep.Mid` and `Dep.Base` must be promoted into `dag.nodes`
        // and included in `Foo:shared`'s `local_modules` (matching Lake's `LeanLib.recCollectLocalModules`).
        let proj_b = dir.join("proj_b");
        let dep_b = proj_b.join(".lake/packages/dep_b");
        fs::create_dir_all(proj_b.join("App"))?;
        fs::create_dir_all(proj_b.join("Bar"))?;
        fs::create_dir_all(dep_b.join("Dep"))?;
        for d in [&proj_b, &dep_b] {
            fs::write(d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        }
        fs::write(
            dep_b.join("lakefile.toml"),
            "name = \"dep_b\"\ndefaultTargets = [\"Foo\"]\n[[lean_lib]]\nname = \"Foo\"\nglobs = [\"Dep.+\"]\n",
        )?;
        fs::write(dep_b.join("Dep/Base.lean"), "def depBase : Nat := 3\n")?;
        fs::write(
            dep_b.join("Dep/Mid.lean"),
            "import Dep.Base\ndef depMid : Nat := depBase + 4\n",
        )?;
        let st_b = Command::new("lake")
            .args(["build", "Dep.Mid"])
            .current_dir(&dep_b)
            .status()?;
        assert!(st_b.success(), "`lake build Dep.Mid` failed in dep_b");

        fs::write(
            proj_b.join("lakefile.toml"),
            concat!(
                "name = \"root_b\"\n",
                "defaultTargets = [\"Foo\", \"Bar\"]\n",
                "[[lean_lib]]\nname = \"Foo\"\nglobs = [\"App.+\"]\n",
                "[[lean_lib]]\nname = \"Bar\"\nglobs = [\"Bar.+\"]\nprecompileModules = true\n",
            ),
        )?;
        fs::write(
            proj_b.join("lake-manifest.json"),
            r#"{"version":"1.1.0","packagesDir":".lake/packages","packages":[{"type":"path","name":"dep_b","dir":".lake/packages/dep_b"}]}"#,
        )?;
        fs::write(
            proj_b.join("App/A.lean"),
            "import Dep.Mid\ndef appA : Nat := depMid\n",
        )?;
        fs::write(proj_b.join("App/B.lean"), "def appB : Nat := 1\n")?;
        fs::write(
            proj_b.join("Bar/Entry.lean"),
            "import App.B\ndef barEntry : Nat := appB\n",
        )?;

        let cfg_b = resolve_project_config(&proj_b)?;
        let dag_b = build_module_dag_with_trust(
            &cfg_b,
            &["App.A".to_string(), "Bar.Entry".to_string()],
            false,
        )?;
        assert!(
            dag_b.nodes.contains_key("Dep.Mid") && dag_b.nodes.contains_key("Dep.Base"),
            "Dep.Mid and Dep.Base must be promoted into dag.nodes when same-name Foo:shared is requested"
        );
        let foo_shared = dag_b
            .shared_libs
            .iter()
            .find(|sl| sl.lib_name == "Foo" && sl.pkg_root == cfg_b.root_pkg.pkg_root)
            .expect("root Foo:shared must be scheduled");
        assert!(
            foo_shared.local_modules.contains(&"Dep.Mid".to_string())
                && foo_shared.local_modules.contains(&"Dep.Base".to_string()),
            "root Foo:shared local_modules {:?} must include same-lib-name Dep.Mid and Dep.Base",
            foo_shared.local_modules
        );
        for (mod_name, node) in &dag_b.nodes {
            for (ext_m, _) in &node.external_olean_deps {
                assert!(
                    !dag_b.nodes.contains_key(ext_m),
                    "node `{mod_name}` kept `{ext_m}` in external_olean_deps while `{ext_m}` is in dag.nodes"
                );
            }
        }

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn test_round9_lake_cc_and_flags_rejects_in_checkout_compiler_and_accepts_system_cc(
    ) -> Result<()> {
        use std::os::unix::fs::PermissionsExt;

        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("round9_trusted_cc");
        let proj = dir.join("proj");
        let dep = proj.join(".lake/packages/dep");
        fs::create_dir_all(proj.join("App"))?;
        fs::create_dir_all(dep.join("Dep"))?;
        for d in [&proj, &dep] {
            fs::write(d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        }
        fs::write(
            dep.join("lakefile.toml"),
            "name = \"dep\"\ndefaultTargets = [\"Dep\"]\n[[lean_lib]]\nname = \"Dep\"\nglobs = [\"Dep.+\"]\n",
        )?;
        fs::write(dep.join("Dep/A.lean"), "def d : Nat := 1\n")?;
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"proj\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n",
        )?;
        fs::write(
            proj.join("lake-manifest.json"),
            r#"{"version":"1.1.0","packagesDir":".lake/packages","packages":[{"type":"path","name":"dep","dir":".lake/packages/dep"}]}"#,
        )?;
        fs::write(
            proj.join("App/Main.lean"),
            "@[export turbo_r9_fn]\ndef r9Fn (x : UInt32) : UInt32 := x + 1\n",
        )?;

        let evil_root_cc = proj.join("evil_cc.sh");
        fs::write(&evil_root_cc, "#!/bin/sh\nexit 0\n")?;
        fs::set_permissions(&evil_root_cc, fs::Permissions::from_mode(0o755))?;
        let evil_dep_cc = dep.join("evil_dep_cc.sh");
        fs::write(&evil_dep_cc, "#!/bin/sh\nexit 0\n")?;
        fs::set_permissions(&evil_dep_cc, fs::Permissions::from_mode(0o755))?;

        let cfg = resolve_project_config(&proj)?;
        let prev_lean_cc = std::env::var_os("LEAN_CC");
        let prev_cc = std::env::var_os("CC");
        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> Result<()> {
            std::env::set_var("LEAN_CC", &evil_root_cc);
            let err_root = lake_cc_and_flags(&cfg).unwrap_err();
            assert!(
                format!("{err_root:#}").contains("inside a project/checkout"),
                "in-root LEAN_CC must be rejected: {err_root:#}"
            );

            std::env::set_var("LEAN_CC", &evil_dep_cc);
            let err_dep = lake_cc_and_flags(&cfg).unwrap_err();
            assert!(
                format!("{err_dep:#}").contains("inside a project/checkout"),
                "in-dep LEAN_CC must be rejected: {err_dep:#}"
            );

            std::env::set_var("LEAN_CC", "cc");
            let err_rel = lake_cc_and_flags(&cfg).unwrap_err();
            assert!(
                format!("{err_rel:#}").contains("must be absolute"),
                "bare relative LEAN_CC must be rejected: {err_rel:#}"
            );

            if Path::new("/usr/bin/cc").is_file() {
                std::env::set_var("LEAN_CC", "/usr/bin/cc");
                let (resolved_cc, _, _, _, custom_cc) = lake_cc_and_flags(&cfg)?;
                assert!(custom_cc);
                assert!(resolved_cc.is_absolute());
                let tag_usr = custom_cc_env_digest_tag();
                std::env::remove_var("LEAN_CC");
                std::env::remove_var("CC");
                let tag_default = custom_cc_env_digest_tag();
                assert_ne!(
                    tag_usr, tag_default,
                    "custom_cc_env_digest_tag must distinguish LEAN_CC override from default"
                );
            }
            Ok(())
        }));
        match prev_lean_cc {
            Some(v) => std::env::set_var("LEAN_CC", v),
            None => std::env::remove_var("LEAN_CC"),
        }
        match prev_cc {
            Some(v) => std::env::set_var("CC", v),
            None => std::env::remove_var("CC"),
        }
        let _ = fs::remove_dir_all(&dir);
        match res {
            Ok(inner) => inner,
            Err(p) => std::panic::resume_unwind(p),
        }
    }

    #[cfg(unix)]
    #[test]
    fn test_round9_module_full_cas_stages_native_artifacts_and_detects_missing_c_and_co_export(
    ) -> Result<()> {
        let _env_guard = native_build_env_guard();
        if !Path::new("/usr/bin/cc").is_file() {
            return Ok(());
        }
        let dir = make_temp_test_dir("round9_module_full_native");
        let store_dir = dir.join("store");
        let proj1 = dir.join("proj1");
        let dep1 = proj1.join(".lake/packages/dep");
        fs::create_dir_all(proj1.join("App"))?;
        fs::create_dir_all(dep1.join("Dep"))?;
        for d in [&proj1, &dep1] {
            fs::write(d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        }
        fs::write(
            dep1.join("lakefile.toml"),
            "name = \"dep\"\ndefaultTargets = [\"Dep\"]\n[[lean_lib]]\nname = \"Dep\"\nglobs = [\"Dep.+\"]\n",
        )?;
        fs::write(
            dep1.join("Dep/Exported.lean"),
            "@[export turbo_dep_r9_add]\ndef depAdd (x : UInt32) : UInt32 := x + 2\n",
        )?;
        fs::write(
            proj1.join("lakefile.toml"),
            "name = \"app\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n",
        )?;
        fs::write(
            proj1.join("lake-manifest.json"),
            r#"{"version":"1.1.0","packagesDir":".lake/packages","packages":[{"type":"path","name":"dep","dir":".lake/packages/dep"}]}"#,
        )?;
        fs::write(
            proj1.join("App/Main.lean"),
            "import Dep.Exported\n@[export turbo_app_r9_use]\ndef appUse (x : UInt32) : UInt32 := depAdd x\n",
        )?;

        let prev_lean_cc = std::env::var_os("LEAN_CC");
        let prev_emit_c = std::env::var_os("TURBO_LEAN_EMIT_C");
        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> Result<()> {
            std::env::set_var("LEAN_CC", "/usr/bin/cc");
            std::env::remove_var("TURBO_LEAN_EMIT_C");

            let target_facets = vec![
                "App.Main:c.o.export".to_string(),
                "Dep.Exported:c.o.export".to_string(),
            ];
            let mut store = TurboStore::open(Some(&store_dir))?;
            crate::lake_build::run_build_command(
                &mut store,
                true,
                target_facets.clone(),
                proj1.clone(),
                "trusted".to_string(),
                0,
                false,
            )?;

            let app_co = proj1.join(".lake/build/ir/App/Main.c.o.export");
            let app_co_trace = proj1.join(".lake/build/ir/App/Main.c.o.export.trace");
            let dep_co = dep1.join(".lake/build/ir/Dep/Exported.c.o.export");
            let dep_co_trace = dep1.join(".lake/build/ir/Dep/Exported.c.o.export.trace");
            assert!(
                app_co.is_file() && app_co_trace.is_file(),
                "root :c.o.export module must build .c.o.export + .trace"
            );
            assert!(
                dep_co.is_file() && dep_co_trace.is_file(),
                "in-tree dep :c.o.export module must build .c.o.export + .trace"
            );

            // Clone sources into a clean worktree `proj2` and hit `module_full` CAS:
            // both root `.lake/build` and `.lake/packages/dep/.lake/build` native `.c.o.export`
            // artifacts must be restored!
            let proj2 = dir.join("proj2");
            let dep2 = proj2.join(".lake/packages/dep");
            fs::create_dir_all(proj2.join("App"))?;
            fs::create_dir_all(dep2.join("Dep"))?;
            for (src_d, dst_d) in [(&proj1, &proj2), (&dep1, &dep2)] {
                for rel in ["lean-toolchain", "lakefile.toml"] {
                    fs::copy(src_d.join(rel), dst_d.join(rel))?;
                }
            }
            fs::copy(
                proj1.join("lake-manifest.json"),
                proj2.join("lake-manifest.json"),
            )?;
            fs::copy(proj1.join("App/Main.lean"), proj2.join("App/Main.lean"))?;
            fs::copy(
                dep1.join("Dep/Exported.lean"),
                dep2.join("Dep/Exported.lean"),
            )?;

            crate::lake_build::run_build_command(
                &mut store,
                true,
                target_facets.clone(),
                proj2.clone(),
                "trusted".to_string(),
                0,
                false,
            )?;
            let proj2_co = proj2.join(".lake/build/ir/App/Main.c.o.export");
            let dep2_co = dep2.join(".lake/build/ir/Dep/Exported.c.o.export");
            assert!(
                proj2_co.is_file() && verify_native_facet_sidecar(&proj2_co).is_ok(),
                "module_full CacheHit must restore root .c.o.export and valid sidecars"
            );
            assert!(
                dep2_co.is_file() && verify_native_facet_sidecar(&dep2_co).is_ok(),
                "module_full CacheHit must restore in-tree dep .c.o.export and valid sidecars"
            );

            // Also verify `are_all_project_oleans_up_to_date` on a default-target `precompileModules`
            // / `:c.o.export` check: deleting `.c.o.export` when `defaultFacets = ["leanArts", "oExport"]`
            // or rebuilding `target_facets` on a fresh store must NOT skip rebuilding `.c.o.export`!
            fs::remove_file(&proj2_co)?;
            let mut fresh_store = TurboStore::open(Some(&dir.join("store2")))?;
            crate::lake_build::run_build_command(
                &mut fresh_store,
                true,
                target_facets,
                proj2.clone(),
                "trusted".to_string(),
                0,
                false,
            )?;
            assert!(
                proj2_co.is_file() && verify_native_facet_sidecar(&proj2_co).is_ok(),
                "build must not skip native rebuild when .c.o.export is missing"
            );

            // Toggling `TURBO_LEAN_EMIT_C=1` on a non-export module must change `module_full` key
            // AND invalidate `are_all_project_oleans_up_to_date` when `.c` was not previously emitted.
            let proj3 = dir.join("proj3");
            fs::create_dir_all(proj3.join("Plain"))?;
            fs::write(proj3.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
            fs::write(
                proj3.join("lakefile.toml"),
                "name = \"plain\"\ndefaultTargets = [\"Plain\"]\n[[lean_lib]]\nname = \"Plain\"\nglobs = [\"Plain.+\"]\n",
            )?;
            fs::write(
                proj3.join("Plain/Basic.lean"),
                "theorem t : True := trivial\n",
            )?;

            std::env::remove_var("TURBO_LEAN_EMIT_C");
            crate::lake_build::run_build_command(
                &mut store,
                true,
                vec![],
                proj3.clone(),
                "trusted".to_string(),
                0,
                false,
            )?;
            let plain_c = proj3.join(".lake/build/ir/Plain/Basic.c");
            assert!(
                !plain_c.exists(),
                "Plain/Basic.c should not exist when EMIT_C is unset"
            );

            std::env::set_var("TURBO_LEAN_EMIT_C", "1");
            crate::lake_build::run_build_command(
                &mut store,
                true,
                vec![],
                proj3.clone(),
                "trusted".to_string(),
                0,
                false,
            )?;
            assert!(
                plain_c.is_file(),
                "setting TURBO_LEAN_EMIT_C=1 must miss prior module_full entry and emit Plain/Basic.c"
            );

            // Deleting `Plain/Basic.c` while `TURBO_LEAN_EMIT_C=1` and running `run_build_command`
            // with `targets = []` on a fresh store must NOT treat `.olean`s as up-to-date:
            // `are_all_project_oleans_up_to_date` must detect missing `.c` and rebuild!
            fs::remove_file(&plain_c)?;
            let mut store3 = TurboStore::open(Some(&dir.join("store3")))?;
            crate::lake_build::run_build_command(
                &mut store3,
                true,
                vec![],
                proj3.clone(),
                "trusted".to_string(),
                0,
                false,
            )?;
            assert!(
                plain_c.is_file(),
                "are_all_project_oleans_up_to_date must reject missing .c when TURBO_LEAN_EMIT_C=1"
            );

            // And when `precompileModules = true` on `Plain`, `are_all_project_oleans_up_to_date`
            // (`verify_project_native_and_c_sidecars_up_to_date`) must return false if `.c.o.export`
            // or module dynlib `.so` is missing!
            fs::write(
                proj3.join("lakefile.toml"),
                "name = \"plain\"\ndefaultTargets = [\"Plain\"]\n[[lean_lib]]\nname = \"Plain\"\nglobs = [\"Plain.+\"]\nprecompileModules = true\n",
            )?;
            let cfg3 = resolve_project_config(&proj3)?;
            assert!(
                !verify_project_native_and_c_sidecars_up_to_date(&cfg3, &[]),
                "verify_project_native_and_c_sidecars_up_to_date must be false when precompileModules artifacts are missing"
            );

            Ok(())
        }));
        match prev_lean_cc {
            Some(v) => std::env::set_var("LEAN_CC", v),
            None => std::env::remove_var("LEAN_CC"),
        }
        match prev_emit_c {
            Some(v) => std::env::set_var("TURBO_LEAN_EMIT_C", v),
            None => std::env::remove_var("TURBO_LEAN_EMIT_C"),
        }
        let _ = fs::remove_dir_all(&dir);
        match res {
            Ok(inner) => inner,
            Err(p) => std::panic::resume_unwind(p),
        }
    }

    #[test]
    fn test_warm_on_disk_olean_reuse_and_githash_gate() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("warm_olean_reuse");
        let proj_dir = dir.join("proj");
        fs::create_dir_all(proj_dir.join("Warm"))?;
        fs::write(
            proj_dir.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"warm_pkg\"\ndefaultTargets = [\"Warm\"]\n[[lean_lib]]\nname = \"Warm\"\nglobs = [\"Warm.+\"]\n",
        )?;
        fs::write(
            proj_dir.join("Warm/Base.lean"),
            "namespace Warm\ndef baseVal : Nat := 11\nend Warm\n",
        )?;
        fs::write(
            proj_dir.join("Warm/Top.lean"),
            "import Warm.Base\nnamespace Warm\ntheorem top_eq : baseVal + 4 = 15 := rfl\nend Warm\n",
        )?;

        let out = Command::new("lake")
            .arg("build")
            .env("LEAN_NUM_THREADS", "2")
            .current_dir(&proj_dir)
            .output()?;
        anyhow::ensure!(
            out.status.success(),
            "lake build failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let base_olean = proj_dir.join(".lake/build/lib/lean/Warm/Base.olean");
        let top_olean = proj_dir.join(".lake/build/lib/lean/Warm/Top.olean");
        assert!(base_olean.is_file() && top_olean.is_file());

        // 1. Positive test: fresh TurboStore adopts Lake-built `.olean`s without recompiling
        //    and ingests them into per-module CAS.
        let mut store1 = TurboStore::open(Some(&dir.join("store1")))?;
        let rep1 = build_project_modules_native(
            &mut store1,
            &proj_dir,
            &[],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        assert_eq!(rep1.modules_total, 2);
        assert_eq!(rep1.modules_compiled, 0);
        assert_eq!(rep1.modules_cached, 0);
        assert_eq!(rep1.modules_up_to_date_reused, 2);

        // Verify CAS ingestion: deleting `.lake/build` and rebuilding hits per-module CAS!
        fs::remove_dir_all(proj_dir.join(".lake/build"))?;
        let rep_cas = build_project_modules_native(
            &mut store1,
            &proj_dir,
            &[],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        assert_eq!(rep_cas.modules_compiled, 0);
        assert_eq!(rep_cas.modules_cached, 2);
        assert_eq!(rep_cas.modules_up_to_date_reused, 0);

        // 2. CLI `run_seed_oleans_command` smoke test on a fresh store with warm `.olean`s:
        let mut store_seed = TurboStore::open(Some(&dir.join("store_seed")))?;
        run_seed_oleans_command(
            &mut store_seed,
            true,
            proj_dir.clone(),
            vec!["Warm".to_string()],
            1,
        )?;
        fs::remove_dir_all(proj_dir.join(".lake/build"))?;
        let rep_after_seed = build_project_modules_native(
            &mut store_seed,
            &proj_dir,
            &["Warm".to_string()],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        assert_eq!(rep_after_seed.modules_compiled, 0);
        assert_eq!(rep_after_seed.modules_cached, 2);

        // 3. Negative test: mutating the `.olean` v2 header githash (`hdr[40..80]`) to a
        //    mismatched 40-char githash forces recompilation on a fresh TurboStore.
        let out2 = Command::new("lake")
            .arg("build")
            .env("LEAN_NUM_THREADS", "2")
            .current_dir(&proj_dir)
            .output()?;
        anyhow::ensure!(
            out2.status.success(),
            "second lake build failed: {}",
            String::from_utf8_lossy(&out2.stderr)
        );
        let mut tampered_base = fs::read(&base_olean)?;
        assert!(
            tampered_base.len() >= 80 && &tampered_base[0..5] == b"olean" && tampered_base[5] == 2
        );
        tampered_base[40..80].copy_from_slice(b"0000000000000000000000000000000000000000");
        fs::write(&base_olean, &tampered_base)?;
        let _ = fs::remove_file(proj_dir.join(".lake/build/.turbo_verified_sources.json"));

        let mut store2 = TurboStore::open(Some(&dir.join("store2")))?;
        let rep_bad_hdr = build_project_modules_native(
            &mut store2,
            &proj_dir,
            &[],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        assert!(
            rep_bad_hdr.modules_compiled >= 1,
            "mismatched olean header githash must force recompilation, got {:?}",
            rep_bad_hdr
        );
        assert!(
            rep_bad_hdr
                .compiled_modules
                .contains(&"Warm.Base".to_string()),
            "Warm.Base with tampered githash must recompile: {:?}",
            rep_bad_hdr.compiled_modules
        );

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_target_cone_scoping_skips_unrelated_libs_and_module_full_cas() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("target_cone_scoping");
        let proj_dir = dir.join("proj");
        fs::create_dir_all(proj_dir.join("LibA"))?;
        fs::write(
            proj_dir.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        // Declare two libraries: `LibA` (present) and `LibB` whose `LibB.+` directory does not
        // exist unless walked, plus later a broken `LibB/Broken.lean` that would fail `split_lean_source`
        // or compilation if `LibB` were eagerly walked or compiled.
        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"two_libs\"\ndefaultTargets = [\"LibA\", \"LibB\"]\n[[lean_lib]]\nname = \"LibA\"\nglobs = [\"LibA.+\"]\n[[lean_lib]]\nname = \"LibB\"\nglobs = [\"LibB.+\"]\n",
        )?;
        fs::write(
            proj_dir.join("LibA/Core.lean"),
            "namespace LibA\ndef val : Nat := 42\ntheorem val_eq : val = 42 := rfl\nend LibA\n",
        )?;

        // 1. Even before `LibB/` exists on disk (which would fail `expand_lib_configured_modules`
        //    if `LibB.+` were walked), `build_module_dag_with_trust(..., &["LibA"], ...)` and
        //    `run_build_command(..., vec!["LibA"])` succeed and build only `LibA.Core`.
        let cfg = resolve_project_config(&proj_dir)?;
        let dag_a = build_module_dag_with_trust(&cfg, &["LibA".to_string()], false)?;
        assert_eq!(
            dag_a.nodes.keys().cloned().collect::<Vec<_>>(),
            vec!["LibA.Core".to_string()]
        );

        // Now populate `LibB/Broken.lean` with an invalid Lean proof/header that must never be
        // compiled or walked when building target `LibA`.
        fs::create_dir_all(proj_dir.join("LibB"))?;
        fs::write(
            proj_dir.join("LibB/Broken.lean"),
            "import NonExistent.Module\ndef broken : Nat := \"type_mismatch\"\n",
        )?;

        let mut store = TurboStore::open(Some(&dir.join("store")))?;
        crate::lake_build::run_build_command(
            &mut store,
            true,
            vec!["LibA".to_string()],
            proj_dir.clone(),
            "trusted".to_string(),
            1,
            true,
        )?;
        assert!(
            proj_dir
                .join(".lake/build/lib/lean/LibA/Core.olean")
                .is_file(),
            "LibA.Core.olean must be built"
        );
        assert!(
            !proj_dir
                .join(".lake/build/lib/lean/LibB/Broken.olean")
                .exists(),
            "LibB.Broken.olean must never be built when targeting LibA"
        );
        let module_full_count: i64 = store.conn.query_row(
            "SELECT COUNT(*) FROM actions WHERE kind = 'module_full'",
            [],
            |r| r.get(0),
        )?;
        assert_eq!(
            module_full_count, 0,
            "target-scoped build must publish zero `module_full` actions"
        );
        let module_unit_count: i64 = store.conn.query_row(
            "SELECT COUNT(*) FROM actions WHERE kind = 'module_unit'",
            [],
            |r| r.get(0),
        )?;
        assert_eq!(
            module_unit_count, 1,
            "target-scoped build must populate `module_unit` CAS for LibA.Core"
        );

        // 2. Clean `.lake/build` into a fresh worktree `proj2` (still keeping broken `LibB/Broken.lean`)
        //    and verify `run_build_command(..., vec!["LibA"])` restores `LibA.Core` from `module_unit` CAS
        //    without touching `LibB` or publishing `module_full`.
        let proj2 = dir.join("proj2");
        fs::create_dir_all(proj2.join("LibA"))?;
        fs::create_dir_all(proj2.join("LibB"))?;
        for rel in [
            "lean-toolchain",
            "lakefile.toml",
            "LibA/Core.lean",
            "LibB/Broken.lean",
        ] {
            fs::copy(proj_dir.join(rel), proj2.join(rel))?;
        }
        crate::lake_build::run_build_command(
            &mut store,
            true,
            vec!["LibA".to_string()],
            proj2.clone(),
            "trusted".to_string(),
            1,
            false,
        )?;
        assert!(
            proj2.join(".lake/build/lib/lean/LibA/Core.olean").is_file(),
            "proj2 LibA.Core.olean must be restored from module_unit CAS"
        );
        let module_full_count_after: i64 = store.conn.query_row(
            "SELECT COUNT(*) FROM actions WHERE kind = 'module_full'",
            [],
            |r| r.get(0),
        )?;
        assert_eq!(module_full_count_after, 0);

        // 3. Whole-repo build (`targets = []`) once `LibB/Broken.lean` is fixed still publishes `module_full`.
        fs::write(
            proj_dir.join("LibB/Broken.lean"),
            "namespace LibB\ndef okVal : Nat := 7\nend LibB\n",
        )?;
        crate::lake_build::run_build_command(
            &mut store,
            true,
            Vec::new(),
            proj_dir.clone(),
            "trusted".to_string(),
            1,
            false,
        )?;
        let module_full_whole: i64 = store.conn.query_row(
            "SELECT COUNT(*) FROM actions WHERE kind = 'module_full'",
            [],
            |r| r.get(0),
        )?;
        assert_eq!(
            module_full_whole, 1,
            "whole-repo build (`targets = []`) must still publish `module_full`"
        );

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_seed_verified_fresh_modules_handles_stock_lake_nil_c_trace_and_prebuilt_deps(
    ) -> Result<()> {
        let dir = std::env::temp_dir().join(format!(
            "turbo_seed_nil_c_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap_or_default()
                .as_nanos()
        ));
        let dep_dir = dir.join("dep_pkg");
        let src_proj = dir.join("src_proj");
        let dst_proj = dir.join("dst_proj");
        fs::create_dir_all(dep_dir.join("Dep"))?;
        fs::create_dir_all(src_proj.join("Root"))?;
        fs::create_dir_all(dst_proj.join("Root"))?;

        let tc_str = fs::read_to_string(
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .parent()
                .and_then(|p| p.parent())
                .unwrap_or_else(|| Path::new("."))
                .join("lean/lean-toolchain"),
        )
        .unwrap_or_else(|_| "leanprover/lean4:v4.24.0\n".to_string());

        fs::write(dep_dir.join("lean-toolchain"), &tc_str)?;
        fs::write(
            dep_dir.join("lakefile.toml"),
            "name = \"dep_pkg\"\ndefaultTargets = [\"Dep\"]\n[[lean_lib]]\nname = \"Dep\"\nglobs = [\"Dep.+\"]\n",
        )?;
        fs::write(dep_dir.join("Dep/Val.lean"), "def depBase : Nat := 10\n")?;

        let lake_status = std::process::Command::new("lake")
            .arg("build")
            .current_dir(&dep_dir)
            .status()?;
        assert!(lake_status.success(), "stock lake build of dep_pkg failed");
        let _ = fs::remove_file(dep_dir.join(".lake/build/.turbo_verified_sources.json"));

        for p in [&src_proj, &dst_proj] {
            fs::write(p.join("lean-toolchain"), &tc_str)?;
            fs::write(
                p.join("lakefile.toml"),
                "name = \"root_pkg\"\ndefaultTargets = [\"Root\"]\n[[require]]\nname = \"dep_pkg\"\npath = \"../dep_pkg\"\n[[lean_lib]]\nname = \"Root\"\nglobs = [\"Root.+\"]\n",
            )?;
            fs::create_dir_all(p.join(".lake"))?;
            #[cfg(unix)]
            {
                let _ = std::os::unix::fs::symlink(&dep_dir, p.join(".lake/packages_dep"));
            }
            fs::write(
                p.join("lake-manifest.json"),
                serde_json::json!({
                    "version": "1.1.0",
                    "packagesDir": ".lake",
                    "packages": [{
                        "type": "path",
                        "scope": "",
                        "name": "dep_pkg",
                        "manifestFile": "lake-manifest.json",
                        "inherited": false,
                        "dir": "../dep_pkg",
                        "configFile": "lakefile.toml"
                    }]
                })
                .to_string(),
            )?;
            fs::write(
                p.join("Root/Base.lean"),
                "import Dep.Val\ndef rootBase : Nat := depBase + 1\n",
            )?;
            fs::write(
                p.join("Root/Top.lean"),
                "import Root.Base\ntheorem top_eq : rootBase = 11 := rfl\n",
            )?;
        }

        let root_status = std::process::Command::new("lake")
            .arg("build")
            .current_dir(&src_proj)
            .status()?;
        assert!(root_status.success(), "stock lake build of src_proj failed");

        let base_trace_path = src_proj.join(".lake/build/lib/lean/Root/Base.trace");
        let base_c_path = src_proj.join(".lake/build/ir/Root/Base.c");
        if base_c_path.is_file() && base_trace_path.is_file() {
            let mut tv: serde_json::Value = serde_json::from_slice(&fs::read(&base_trace_path)?)?;
            if let Some(outs) = tv.get_mut("outputs").and_then(|v| v.as_object_mut()) {
                outs.insert(
                    "c".to_string(),
                    serde_json::Value::String(format!("{LAKE_NIL_HASH:016x}.c")),
                );
                fs::write(&base_trace_path, serde_json::to_vec_pretty(&tv)?)?;
            }
        }
        let unverified_base_c = src_proj.join(".lake/build/ir/Root/Base.c");
        if let Some(p) = unverified_base_c.parent() {
            fs::create_dir_all(p)?;
        }
        fs::write(&unverified_base_c, "// unverified stale C artifact\n")?;

        // Edit only `Root/Top.lean` in `dst_proj`; `Root/Base` must still verify and seed cleanly!
        fs::write(
            dst_proj.join("Root/Top.lean"),
            "import Root.Base\ntheorem top_eq : rootBase = 11 := by\n  have _h : True := trivial\n  exact rfl\n",
        )?;

        let src_cfg = resolve_project_config_with_trust(&src_proj, false)?;
        let targets = vec!["Root".to_string()];
        let trusted_dag = build_module_dag_for_trusted_statement(&src_cfg, &targets)?;
        assert!(
            !trusted_dag.nodes.contains_key("Dep.Val"),
            "prebuilt dep_pkg without .turbo_verified_sources.json must stay in external_olean_deps for trusted statement DAG"
        );
        let strict_dag = build_module_dag_with_trust(&src_cfg, &targets, false)?;
        assert!(
            strict_dag.nodes.contains_key("Dep.Val"),
            "strict build_module_dag_with_trust must still include unmanifested dep_pkg in DAG"
        );

        let before_src_base_nlink = {
            #[cfg(unix)]
            {
                use std::os::unix::fs::MetadataExt;
                fs::metadata(src_proj.join(".lake/build/lib/lean/Root/Base.olean"))?.nlink()
            }
            #[cfg(not(unix))]
            {
                1u64
            }
        };

        seed_verified_fresh_modules_into_disposable_snapshot(&src_cfg, &dst_proj, &targets)?;

        assert!(
            dst_proj
                .join(".lake/build/lib/lean/Root/Base.olean")
                .is_file(),
            "fresh upstream Root.Base must be seeded into dst_proj even with Lake NIL_HASH outputs.c"
        );
        assert!(
            !dst_proj.join(".lake/build/ir/Root/Base.c").exists(),
            "unverified .c sidecar must NOT be copied when !node.needs_c"
        );
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            assert_eq!(
                fs::metadata(src_proj.join(".lake/build/lib/lean/Root/Base.olean"))?.nlink(),
                before_src_base_nlink,
                "seeding disposable snapshot must copy regular files without mutating src st_nlink/ctime"
            );
        }

        let dst_cfg = resolve_project_config_with_trust(&dst_proj, false)?;
        let dst_dag = build_module_dag_for_trusted_statement(&dst_cfg, &targets)?;
        let dirty =
            find_dirty_modules_in_otherwise_fresh_dag(&dst_cfg, &dst_dag, 16, &HashSet::new())
                .expect("find_dirty_modules_in_otherwise_fresh_dag should return dirty set");
        assert_eq!(
            dirty,
            vec!["Root.Top".to_string()],
            "only edited Root.Top should be dirty after seeding"
        );
        compile_disposable_snapshot_dirty_modules_direct(&dst_cfg, &dst_dag, &dirty)?;
        assert!(dst_proj
            .join(".lake/build/lib/lean/Root/Top.olean")
            .is_file());

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_prebuilt_dep_pkg_closure_rejects_stale_transitive_macro_import() -> Result<()> {
        let dir = std::env::temp_dir().join(format!(
            "turbo_prebuilt_dep_stale_trans_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap_or_default()
                .as_nanos()
        ));
        let dep_dir = dir.join("dep_pkg");
        let root_dir = dir.join("root_pkg");
        fs::create_dir_all(dep_dir.join("Dep"))?;
        fs::create_dir_all(root_dir.join("Root"))?;

        let tc_str = fs::read_to_string(
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .parent()
                .and_then(|p| p.parent())
                .unwrap_or_else(|| Path::new("."))
                .join("lean/lean-toolchain"),
        )
        .unwrap_or_else(|_| "leanprover/lean4:v4.24.0\n".to_string());

        fs::write(dep_dir.join("lean-toolchain"), &tc_str)?;
        fs::write(
            dep_dir.join("lakefile.toml"),
            "name = \"dep_pkg\"\ndefaultTargets = [\"Dep\"]\n[[lean_lib]]\nname = \"Dep\"\nglobs = [\"Dep.+\"]\n",
        )?;
        fs::write(
            dep_dir.join("Dep/A.lean"),
            "macro \"depMacroTy\" : term => `(Nat)\n",
        )?;
        fs::write(
            dep_dir.join("Dep/B.lean"),
            "import Dep.A\ntheorem dep_witness : Nonempty depMacroTy := ⟨default⟩\n",
        )?;

        let dep_status = std::process::Command::new("lake")
            .arg("build")
            .current_dir(&dep_dir)
            .status()?;
        assert!(dep_status.success(), "initial lake build of dep_pkg failed");
        let _ = fs::remove_file(dep_dir.join(".lake/build/.turbo_verified_sources.json"));

        fs::write(root_dir.join("lean-toolchain"), &tc_str)?;
        fs::write(
            root_dir.join("lakefile.toml"),
            "name = \"root_pkg\"\ndefaultTargets = [\"Root\"]\n[[require]]\nname = \"dep_pkg\"\npath = \"../dep_pkg\"\n[[lean_lib]]\nname = \"Root\"\nglobs = [\"Root.+\"]\n",
        )?;
        fs::create_dir_all(root_dir.join(".lake"))?;
        fs::write(
            root_dir.join("lake-manifest.json"),
            serde_json::json!({
                "version": "1.1.0",
                "packagesDir": ".lake",
                "packages": [{
                    "type": "path",
                    "scope": "",
                    "name": "dep_pkg",
                    "manifestFile": "lake-manifest.json",
                    "inherited": false,
                    "dir": "../dep_pkg",
                    "configFile": "lakefile.toml"
                }]
            })
            .to_string(),
        )?;
        fs::write(
            root_dir.join("Root/Main.lean"),
            "import Dep.B\ntheorem root_ok : Nonempty Nat := dep_witness\n",
        )?;

        let targets = vec!["Root".to_string()];
        let fresh_cfg = resolve_project_config_with_trust(&root_dir, false)?;
        let fresh_dag = build_module_dag_for_trusted_statement(&fresh_cfg, &targets)?;
        assert!(
            !fresh_dag.nodes.contains_key("Dep.B") && !fresh_dag.nodes.contains_key("Dep.A"),
            "fresh unmanifested dep_pkg closure should stay in external_olean_deps"
        );

        fs::write(
            dep_dir.join("Dep/A.lean"),
            "macro \"depMacroTy\" : term => `(Bool)\n",
        )?;
        let dep_a_status = std::process::Command::new("lake")
            .args(["build", "Dep.A"])
            .current_dir(&dep_dir)
            .status()?;
        assert!(dep_a_status.success(), "selective lake build Dep.A failed");
        let _ = fs::remove_file(dep_dir.join(".lake/build/.turbo_verified_sources.json"));

        let stale_cfg = resolve_project_config_with_trust(&root_dir, false)?;
        let stale_dag = build_module_dag_for_trusted_statement(&stale_cfg, &targets)?;
        assert!(
            stale_dag.nodes.contains_key("Dep.B"),
            "stale Dep.B whose recorded import hash no longer matches rebuilt Dep.A must not be accepted as prebuilt external_olean_deps"
        );

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    struct ScopedEnvVar {
        key: &'static str,
        prev: Option<std::ffi::OsString>,
    }

    impl ScopedEnvVar {
        fn set(key: &'static str, val: &str) -> Self {
            let prev = std::env::var_os(key);
            std::env::set_var(key, val);
            Self { key, prev }
        }

        fn unset(key: &'static str) -> Self {
            let prev = std::env::var_os(key);
            std::env::remove_var(key);
            Self { key, prev }
        }
    }

    impl Drop for ScopedEnvVar {
        fn drop(&mut self) {
            if let Some(ref p) = self.prev {
                std::env::set_var(self.key, p);
            } else {
                std::env::remove_var(self.key);
            }
        }
    }

    struct ScopedSchedulerTrace {
        _active: (),
    }

    impl ScopedSchedulerTrace {
        fn start(hook: Option<std::sync::Arc<NativeSchedulerTestHook>>) -> Self {
            let ev_lock = TEST_NATIVE_SCHEDULER_EVENTS.get_or_init(|| Mutex::new(None));
            if let Ok(mut g) = ev_lock.lock() {
                *g = Some(Vec::new());
            }
            let hk_lock = TEST_NATIVE_SCHEDULER_HOOK.get_or_init(|| Mutex::new(None));
            if let Ok(mut g) = hk_lock.lock() {
                *g = hook;
            }
            Self { _active: () }
        }

        fn take_events(&self) -> Vec<NativeSchedulerTestEvent> {
            let mut out = Vec::new();
            if let Some(lock) = TEST_NATIVE_SCHEDULER_EVENTS.get() {
                if let Ok(mut g) = lock.lock() {
                    if let Some(ref mut v) = *g {
                        std::mem::swap(&mut out, v);
                    }
                }
            }
            out
        }
    }

    impl Drop for ScopedSchedulerTrace {
        fn drop(&mut self) {
            if let Some(lock) = TEST_NATIVE_SCHEDULER_HOOK.get() {
                if let Ok(mut g) = lock.lock() {
                    *g = None;
                }
            }
            if let Some(lock) = TEST_NATIVE_SCHEDULER_EVENTS.get() {
                if let Ok(mut g) = lock.lock() {
                    *g = None;
                }
            }
        }
    }

    /// The scheduler keys its half-size audit retry on this marker surviving the
    /// context chains an error crosses on its way up, and reads the carried status to
    /// clear the recovered chunk's recorded crash.
    #[test]
    #[cfg(unix)]
    fn whole_chunk_memory_cap_marker_survives_context_chains() {
        use std::os::unix::process::ExitStatusExt;
        let st = std::process::ExitStatus::from_raw(6);
        let marked = anyhow::anyhow!("auditor gave no verdict")
            .context(super::host_effects::WholeChunkMemoryCapHit(st));
        let wrapped = marked.context("scheduler chunk");
        let hit = wrapped
            .downcast_ref::<super::host_effects::WholeChunkMemoryCapHit>()
            .copied()
            .expect("marker must survive later contexts");
        assert_eq!(hit.0, st);
        let text = format!("{wrapped:#}");
        assert!(
            text.contains("the whole audit chunk died under the per-worker memory cap"),
            "{text}"
        );
        assert!(text.contains("auditor gave no verdict"), "{text}");
    }

    /// Scheduler-level recovery for a chunk whose own run died under the per-worker
    /// cap, driven with closure stubs: a half whose union fits records its modules
    /// passed off one run; a half that still fails goes through the per-module retry —
    /// its passing modules recorded Ok and only the real failure Err, never a
    /// wholesale failure record — and a one-module half's error is recorded directly
    /// with no redundant third run.
    #[test]
    fn recover_capped_chunk_records_per_module_outcomes() {
        let chunk: Vec<String> = ["M.A", "M.B", "M.C", "M.D"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        let mut per_mod: super::host_effects::AuditBatchWorkerOutcome = HashMap::new();
        let mut run_half_calls = 0usize;
        let mut retried: Vec<Vec<String>> = Vec::new();
        let recovered = super::host_effects::recover_capped_chunk(
            &mut per_mod,
            &chunk,
            &mut |half| {
                run_half_calls += 1;
                if half.contains(&"M.A".to_string()) {
                    // The first half's union fits under the cap.
                    Ok(())
                } else {
                    anyhow::bail!("half still failed under the cap")
                }
            },
            &mut |pm, m| {
                pm.insert(m.clone(), (Ok(()), None));
            },
            &mut |pm, mods| {
                retried.push(mods.to_vec());
                for m in mods {
                    if m == "M.D" {
                        pm.insert(m.clone(), (Err(anyhow::anyhow!("boom {m}")), None));
                    } else {
                        pm.insert(m.clone(), (Ok(()), None));
                    }
                }
                mods.iter().all(|m| m != "M.D")
            },
        );
        assert!(!recovered);
        assert_eq!(run_half_calls, 2);
        assert_eq!(
            retried,
            vec![vec!["M.C".to_string(), "M.D".to_string()]],
            "only the failing half takes the per-module retry"
        );
        assert!(per_mod.get("M.A").unwrap().0.is_ok());
        assert!(per_mod.get("M.B").unwrap().0.is_ok());
        assert!(
            per_mod.get("M.C").unwrap().0.is_ok(),
            "a module that passes alone must pass though its half capped"
        );
        assert!(per_mod.get("M.D").unwrap().0.is_err());

        // A one-module half's error is recorded directly, never re-run a third time.
        let chunk3: Vec<String> = ["N.A", "N.B", "N.C"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        let mut per_mod3: super::host_effects::AuditBatchWorkerOutcome = HashMap::new();
        let mut retried3 = 0usize;
        let recovered3 = super::host_effects::recover_capped_chunk(
            &mut per_mod3,
            &chunk3,
            &mut |half| {
                if half.len() == 1 {
                    anyhow::bail!("single half failed")
                } else {
                    Ok(())
                }
            },
            &mut |pm, m| {
                pm.insert(m.clone(), (Ok(()), None));
            },
            &mut |_, _| {
                retried3 += 1;
                true
            },
        );
        assert!(!recovered3);
        assert_eq!(retried3, 0);
        assert!(per_mod3.get("N.A").unwrap().0.is_err());
        assert!(per_mod3.get("N.B").unwrap().0.is_ok());
        assert!(per_mod3.get("N.C").unwrap().0.is_ok());

        // A fully recovered chunk reports true (the caller then clears the recorded
        // child crash).
        let mut per_mod_ok: super::host_effects::AuditBatchWorkerOutcome = HashMap::new();
        let recovered_ok = super::host_effects::recover_capped_chunk(
            &mut per_mod_ok,
            &chunk,
            &mut |_| Ok(()),
            &mut |pm, m| {
                pm.insert(m.clone(), (Ok(()), None));
            },
            &mut |_, _| true,
        );
        assert!(recovered_ok);
        assert_eq!(per_mod_ok.len(), 4);
    }

    /// Drives the real audit-chunk recovery ladder end to end — `run_audit_chunk_subprocess`
    /// against a stub reader pre-seeded into the zygote binary cache, routed through
    /// `recover_failed_chunk` — and then reads the shared child-crash ledger. The ledger
    /// is process-global, so this test holds the same lock the shm_cache ledger tests
    /// serialize on; a test outside that lock that spawns failing children can still
    /// write the ledger concurrently, so CI's serial runs (`RUST_TEST_THREADS=1`)
    /// remain the backstop until the ledger takes an injected handle.
    #[test]
    #[cfg(unix)]
    fn recover_failed_chunk_withdraws_recovered_child_crashes_from_ledger() {
        use std::os::unix::fs::PermissionsExt;
        use std::os::unix::process::ExitStatusExt;
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tmp_dir = make_temp_test_dir("sched_cap_ledger");
        let bin_dir = tmp_dir.join("tc/bin");
        let store_root = tmp_dir.join("store");
        fs::create_dir_all(&bin_dir).unwrap();
        fs::create_dir_all(store_root.join("fastcheck_bins")).unwrap();
        fs::create_dir_all(tmp_dir.join("tc/lib/lean")).unwrap();
        for name in ["lean", "lake", "leanc", "leantar"] {
            let p = bin_dir.join(name);
            fs::write(&p, "#!/bin/sh\nexit 0\n").unwrap();
            fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
        }
        let lean_bin = bin_dir.join("lean");
        let root_pkg = PackageConfig {
            name: "stub_pkg".to_string(),
            base_name: String::new(),
            pkg_root: tmp_dir.clone(),
            config_file_kind: "lakefile.toml".to_string(),
            src_dir: PathBuf::from("src"),
            build_dir: PathBuf::from(".lake/build"),
            bin_dir: PathBuf::from("bin"),
            lean_lib_dir: PathBuf::from("lib/lean"),
            native_lib_dir: PathBuf::from("lib"),
            ir_dir: PathBuf::from("ir"),
            packages_dir: PathBuf::from(".lake/packages"),
            more_lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            lean_options: Default::default(),
            precompile_modules: false,
            platform_independent: None,
            default_targets: Vec::new(),
            libs: Vec::new(),
            exes: Vec::new(),
            extern_libs: Vec::new(),
            custom_targets: Vec::new(),
            inputs: Vec::new(),
            config_digest: "fixture".to_string(),
            pre_recipe_config_digest: String::new(),
            unsupported: None,
            native_unsupported: None,
            link_unsupported: None,
        };
        let cfg = ProjectConfig {
            toolchain: "stub-toolchain".to_string(),
            lean_bin: lean_bin.clone(),
            lean_githash: "stubgithash".to_string(),
            toolchain_lib_lean: tmp_dir.join("tc/lib/lean"),
            toolchain_lib: tmp_dir.join("tc/lib"),
            root_pkg,
            manifest_packages: Vec::new(),
            dep_pkgs: Vec::new(),
            canonical_config_digest: "fixture".to_string(),
            is_untrusted: false,
        };
        let canon_lean = lean_bin.canonicalize().unwrap();
        let bin_name = crate::zygote::compute_zygote_bin_name(
            &canon_lean,
            Some(cfg.toolchain.as_str()),
            crate::zygote::ZYGOTE_EMBEDDED_MODULES,
        );
        let stub_path = store_root.join("fastcheck_bins").join(&bin_name);
        let singles_seen = tmp_dir.join("singles.txt");

        let chunk: Vec<String> = ["Stub.A", "Stub.B", "Stub.C", "Stub.D"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        let run = |mods: &[String]| -> Result<()> {
            super::host_effects::run_audit_chunk_subprocess(
                &store_root,
                &cfg,
                mods,
                "",
                &[],
                false,
                false,
                None,
                Some(512),
            )
        };
        let drive = |per_mod: &mut super::host_effects::AuditBatchWorkerOutcome| {
            let chunk_err = run(&chunk).expect_err("the stub fails every multi-module run");
            let mut run_half = |half: &[String]| run(half);
            let mut record_pass =
                |pm: &mut super::host_effects::AuditBatchWorkerOutcome, m: &String| {
                    pm.insert(m.clone(), (Ok(()), None));
                };
            let mut retry_singles =
                |pm: &mut super::host_effects::AuditBatchWorkerOutcome, mods: &[String]| -> bool {
                    let mut all_ok = true;
                    for m in mods {
                        match run(std::slice::from_ref(m)) {
                            Ok(()) => {
                                pm.insert(m.clone(), (Ok(()), None));
                            }
                            Err(e) => {
                                all_ok = false;
                                pm.insert(m.clone(), (Err(e), None));
                            }
                        }
                    }
                    all_ok
                };
            super::host_effects::recover_failed_chunk(
                per_mod,
                &chunk,
                chunk_err,
                &mut run_half,
                &mut record_pass,
                &mut retry_singles,
            );
        };

        // Scenario 1: the chunk and both halves die under the per-worker cap (the
        // allocation signature marks each as a definite cap hit), and every module
        // passes alone. Everything recovered, so NO crash may stay outstanding: the
        // chunk's, and each half's — a half's marked error is consumed by the
        // per-module retry, and its recorded exit status must be withdrawn with it.
        let capped = "#!/bin/sh\nseen=0\nmods=0\nlast=\nfor a in \"$@\"; do\n  if [ \"$a\" = \"--audit-modules\" ]; then seen=1; continue; fi\n  [ \"$seen\" = 1 ] || continue\n  case \"$a\" in\n    --*) ;;\n    *) mods=$((mods+1)); last=\"$a\" ;;\n  esac\ndone\nif [ \"$mods\" = 1 ]; then\n  printf '{\"ok\":true,\"audited\":[\"%s\"],\"violations\":[]}\\n' \"$last\"\n  exit 0\nfi\necho \"terminate called after throwing an instance of 'std::bad_alloc'\" >&2\nexit 1\n".to_string();
        crate::zygote::install_test_worker(&stub_path, &capped);
        crate::shm_cache::reset_recorded_child_exit_status();
        let mut per_mod: super::host_effects::AuditBatchWorkerOutcome = HashMap::new();
        drive(&mut per_mod);
        assert_eq!(per_mod.len(), 4);
        assert!(
            chunk.iter().all(|m| per_mod.get(m).unwrap().0.is_ok()),
            "every module must recover through singles"
        );
        assert!(
            crate::shm_cache::take_recorded_child_exit_status().is_none(),
            "a fully recovered chunk leaves no outstanding child crash: the chunk's \
             and both halves' capped exits must all be withdrawn"
        );

        // Scenario 2: the chunk child AND the nested half child die with a plain
        // SIGKILL (no allocation signature, so no definite-cap marker), the
        // bisection's first single fails transiently with exit 1, and the scheduler's
        // per-module retry then proves every module. Every crash the ladder left
        // unforgiven rides the chunk's error — the chunk's SIGKILL, the nested half's
        // SIGKILL and the transient single's exit 1 — so the full recovery withdraws
        // them all and a later unrelated failure's receipt can never read a recovered
        // SIGKILL as its own. The transient-single counter compares numerically
        // (`-eq`): BSD `wc -l` left-pads its count, so a string compare would never
        // match on macOS and the transient failure would never fire.
        let transient = format!(
            "#!/bin/sh\nseen=0\nmods=0\nlast=\nfor a in \"$@\"; do\n  if [ \"$a\" = \"--audit-modules\" ]; then seen=1; continue; fi\n  [ \"$seen\" = 1 ] || continue\n  case \"$a\" in\n    --*) ;;\n    *) mods=$((mods+1)); last=\"$a\" ;;\n  esac\ndone\nif [ \"$mods\" = 1 ]; then\n  echo s >> '{singles}'\n  n=$(wc -l < '{singles}')\n  if [ \"$n\" -eq 1 ]; then\n    echo \"scheduler stub: transient single crash\" >&2\n    exit 1\n  fi\n  printf '{{\"ok\":true,\"audited\":[\"%s\"],\"violations\":[]}}\\n' \"$last\"\n  exit 0\nfi\nif [ \"$mods\" = 2 ]; then\n  echo \"scheduler stub: half crash\" >&2\n  kill -KILL $$\n  exit 1\nfi\necho \"scheduler stub: chunk crash\" >&2\nkill -KILL $$\nexit 1\n",
            singles = singles_seen.display(),
        );
        crate::zygote::install_test_worker(&stub_path, &transient);
        crate::shm_cache::reset_recorded_child_exit_status();
        let mut per_mod2: super::host_effects::AuditBatchWorkerOutcome = HashMap::new();
        drive(&mut per_mod2);
        assert_eq!(per_mod2.len(), 4);
        assert!(
            chunk.iter().all(|m| per_mod2.get(m).unwrap().0.is_ok()),
            "every module must recover through the per-module retry"
        );
        assert!(
            crate::shm_cache::take_recorded_child_exit_status().is_none(),
            "a fully recovered chunk leaves no outstanding child crash: the chunk's \
             SIGKILL, the nested half's SIGKILL and the transient single's exit 1 \
             must all be withdrawn"
        );

        // Scenario 3: the chunk and both halves die by SIGKILL and one module fails
        // every run, singles included, so neither the bisection nor the per-module
        // retry recovers the chunk. Nothing carried may be forgiven: the unrecovered
        // chunk's SIGKILL stays the highest outstanding severity. (The first half's
        // own SIGKILL is withdrawn by its own in-ladder recovery — its singles
        // passed — which is a per-level recovery, not the scheduler's.)
        let persistent = "#!/bin/sh\nseen=0\nmods=0\nlast=\nfor a in \"$@\"; do\n  if [ \"$a\" = \"--audit-modules\" ]; then seen=1; continue; fi\n  [ \"$seen\" = 1 ] || continue\n  case \"$a\" in\n    --*) ;;\n    *) mods=$((mods+1)); last=\"$a\" ;;\n  esac\ndone\nif [ \"$mods\" = 1 ]; then\n  if [ \"$last\" = \"Stub.D\" ]; then\n    echo \"scheduler stub: persistent single failure\" >&2\n    exit 1\n  fi\n  printf '{\"ok\":true,\"audited\":[\"%s\"],\"violations\":[]}\\n' \"$last\"\n  exit 0\nfi\necho \"scheduler stub: multi-module crash\" >&2\nkill -KILL $$\nexit 1\n";
        crate::zygote::install_test_worker(&stub_path, persistent);
        crate::shm_cache::reset_recorded_child_exit_status();
        let mut per_mod3: super::host_effects::AuditBatchWorkerOutcome = HashMap::new();
        drive(&mut per_mod3);
        assert_eq!(per_mod3.len(), 4);
        assert!(per_mod3.get("Stub.D").unwrap().0.is_err());
        assert!(
            ["Stub.A", "Stub.B", "Stub.C"]
                .iter()
                .all(|m| per_mod3.get(*m).unwrap().0.is_ok()),
            "modules that pass alone must pass though the chunk did not recover"
        );
        assert_eq!(
            crate::shm_cache::take_recorded_child_exit_status().and_then(|s| s.signal()),
            Some(libc::SIGKILL),
            "an unrecovered chunk keeps its carried crashes recorded: the chunk's \
             SIGKILL must stay the highest outstanding severity"
        );
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    /// A chunk child that exits 0 but fails reply validation is not a crashed child:
    /// its error must keep the validation failure outermost (never "child failed
    /// (exit: exit status: 0)"), and no crash carrier may ride it — there is nothing
    /// in the ledger to withdraw, and the carrier's message would displace the real
    /// error for `{}` consumers.
    #[test]
    #[cfg(unix)]
    fn audit_chunk_clean_exit_child_keeps_validation_error_outermost() {
        use std::os::unix::fs::PermissionsExt;
        // The real recovery ladder below records into (and forgives from) the
        // process-global child-exit ledger, so serialize with its other users.
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tmp_dir = make_temp_test_dir("sched_clean_exit");
        let bin_dir = tmp_dir.join("tc/bin");
        let store_root = tmp_dir.join("store");
        fs::create_dir_all(&bin_dir).unwrap();
        fs::create_dir_all(store_root.join("fastcheck_bins")).unwrap();
        fs::create_dir_all(tmp_dir.join("tc/lib/lean")).unwrap();
        for name in ["lean", "lake", "leanc", "leantar"] {
            let p = bin_dir.join(name);
            fs::write(&p, "#!/bin/sh\nexit 0\n").unwrap();
            fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
        }
        let lean_bin = bin_dir.join("lean");
        let root_pkg = PackageConfig {
            name: "stub_pkg".to_string(),
            base_name: String::new(),
            pkg_root: tmp_dir.clone(),
            config_file_kind: "lakefile.toml".to_string(),
            src_dir: PathBuf::from("src"),
            build_dir: PathBuf::from(".lake/build"),
            bin_dir: PathBuf::from("bin"),
            lean_lib_dir: PathBuf::from("lib/lean"),
            native_lib_dir: PathBuf::from("lib"),
            ir_dir: PathBuf::from("ir"),
            packages_dir: PathBuf::from(".lake/packages"),
            more_lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            lean_options: Default::default(),
            precompile_modules: false,
            platform_independent: None,
            default_targets: Vec::new(),
            libs: Vec::new(),
            exes: Vec::new(),
            extern_libs: Vec::new(),
            custom_targets: Vec::new(),
            inputs: Vec::new(),
            config_digest: "fixture".to_string(),
            pre_recipe_config_digest: String::new(),
            unsupported: None,
            native_unsupported: None,
            link_unsupported: None,
        };
        let cfg = ProjectConfig {
            toolchain: "stub-toolchain".to_string(),
            lean_bin: lean_bin.clone(),
            lean_githash: "stubgithash".to_string(),
            toolchain_lib_lean: tmp_dir.join("tc/lib/lean"),
            toolchain_lib: tmp_dir.join("tc/lib"),
            root_pkg,
            manifest_packages: Vec::new(),
            dep_pkgs: Vec::new(),
            canonical_config_digest: "fixture".to_string(),
            is_untrusted: false,
        };
        let canon_lean = lean_bin.canonicalize().unwrap();
        let bin_name = crate::zygote::compute_zygote_bin_name(
            &canon_lean,
            Some(cfg.toolchain.as_str()),
            crate::zygote::ZYGOTE_EMBEDDED_MODULES,
        );
        let stub_path = store_root.join("fastcheck_bins").join(&bin_name);
        // Multi-module runs and the one bad single (Stub.D) exit 0 with no parseable
        // reply; the other singles answer a clean audit reply. The bisection reaches
        // Stub.D's own validation failure, and every level's child exited cleanly.
        let clean_exit = "#!/bin/sh\nseen=0\nmods=0\nlast=\nfor a in \"$@\"; do\n  if [ \"$a\" = \"--audit-modules\" ]; then seen=1; continue; fi\n  [ \"$seen\" = 1 ] || continue\n  case \"$a\" in\n    --*) ;;\n    *) mods=$((mods+1)); last=\"$a\" ;;\n  esac\ndone\nif [ \"$mods\" = 1 ] && [ \"$last\" != \"Stub.D\" ]; then\n  printf '{\"ok\":true,\"audited\":[\"%s\"],\"violations\":[]}\\n' \"$last\"\n  exit 0\nfi\necho \"not a reply\"\nexit 0\n";
        crate::zygote::install_test_worker(&stub_path, clean_exit);
        let chunk: Vec<String> = ["Stub.A", "Stub.B", "Stub.C", "Stub.D"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        let chunk_err = super::host_effects::run_audit_chunk_subprocess(
            &store_root,
            &cfg,
            &chunk,
            "",
            &[],
            false,
            false,
            None,
            Some(512),
        )
        .expect_err("Stub.D's reply never validates");
        let outer = format!("{chunk_err}");
        assert!(
            outer.contains("soundness auditor failed closed"),
            "a 0-exit child's validation failure keeps its own message outermost: {outer}"
        );
        assert!(
            !outer.contains("bisection did not recover"),
            "a clean exit must not be reported as a crashed child: {outer}"
        );
        assert!(
            chunk_err
                .downcast_ref::<super::host_effects::ChunkChildCrash>()
                .is_none(),
            "no crash carrier may ride a clean-exit failure: {chunk_err:#}"
        );
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    /// The union-replay diagnostic goes onto a per-dependency single's error only when
    /// that single's own failure is resource-shaped (a typed `CommandTimedOut`, or an
    /// error naming the per-worker memory cap). An unrelated dependency failure keeps
    /// its own message outermost, so a `{}` consumer sees the dependency's real error,
    /// never union-level timeout or memory advice.
    #[test]
    fn attach_union_replay_diag_only_decorates_resource_shaped_singles() {
        let diag = Some(
            "union replay of 3 modules exceeded its 1000 ms budget \
             (raise `TURBO_LEAN_AUDIT_TIMEOUT_SECS`)",
        );
        let unrelated = super::host_effects::attach_union_replay_diag(
            anyhow::anyhow!("independent kernel re-check of dependency `M.A` failed (exit=1)"),
            diag,
        );
        assert!(
            !format!("{unrelated:#}").contains("union replay of this batch"),
            "{unrelated:#}"
        );
        assert_eq!(
            format!("{unrelated}"),
            "independent kernel re-check of dependency `M.A` failed (exit=1)",
            "an unrelated single keeps its own outermost message"
        );
        let timed = super::host_effects::attach_union_replay_diag(
            anyhow::Error::new(super::host_effects::CommandTimedOut {
                timeout: std::time::Duration::from_millis(5),
            }),
            diag,
        );
        assert!(
            format!("{timed:#}").contains("the union replay of this batch first failed:"),
            "{timed:#}"
        );
        assert!(
            timed
                .downcast_ref::<super::host_effects::CommandTimedOut>()
                .is_some(),
            "the typed chain survives the context layer"
        );
        let capped = super::host_effects::attach_union_replay_diag(
            anyhow::anyhow!(
                "worker failed to allocate under the per-worker memory cap of 512 MiB"
            ),
            diag,
        );
        assert!(
            format!("{capped:#}").contains("the union replay of this batch first failed:"),
            "{capped:#}"
        );
        let no_diag = super::host_effects::attach_union_replay_diag(
            anyhow::Error::new(super::host_effects::CommandTimedOut {
                timeout: std::time::Duration::from_millis(5),
            }),
            None,
        );
        assert!(
            !format!("{no_diag:#}").contains("union replay"),
            "{no_diag:#}"
        );
    }

    /// Speed-2 (1): Ready-queue prioritizes higher `b_level` critical-path modules over
    /// lexicographically earlier leaf modules in the same initial wave, using cached
    /// `actions.duration_ms` when present and source-byte fallback otherwise.
    #[test]
    fn test_speed2_critical_path_priority_over_wave_ready_set() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let _jobs = ScopedEnvVar::set("TURBO_LEAN_JOBS", "1");
        let dir = make_temp_test_dir("speed2_b_level_prio");
        let proj_dir = dir.join("proj");
        fs::create_dir_all(proj_dir.join("App"))?;
        fs::write(
            proj_dir.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"prio\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n",
        )?;
        // Wave 0 has `App.ALeaf` (lexicographically first, short leaf) and `App.ZRoot`
        // (lexicographically last, root of chain `App.ZRoot -> App.ZMid -> App.ZTop`).
        fs::write(proj_dir.join("App/ALeaf.lean"), "def aLeaf : Nat := 1\n")?;
        fs::write(proj_dir.join("App/ZRoot.lean"), "def zRoot : Nat := 2\n")?;
        fs::write(
            proj_dir.join("App/ZMid.lean"),
            "import App.ZRoot\ndef zMid : Nat := zRoot + 1\n",
        )?;
        fs::write(
            proj_dir.join("App/ZTop.lean"),
            "import App.ZMid\ndef zTop : Nat := zMid + 1\n",
        )?;

        let mut store = TurboStore::open(Some(&dir.join("store")))?;
        let trace = ScopedSchedulerTrace::start(None);
        let rep = build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        let events = trace.take_events();
        assert_eq!(rep.modules_compiled, 4);
        assert_eq!(rep.waves_count, 3);
        let dispatches: Vec<String> = events
            .iter()
            .filter(|e| e.kind == "compile_dispatch")
            .flat_map(|e| e.modules.clone())
            .collect();
        // Source-byte fallback gives `App.ZRoot` (`w(ZRoot)+w(ZMid)+w(ZTop)`) higher `b_level`
        // than leaf `App.ALeaf`, so `App.ZRoot` dispatches before `App.ALeaf` despite `A < Z`.
        assert_eq!(
            dispatches.first().map(String::as_str),
            Some("App.ZRoot"),
            "critical-path root App.ZRoot must dispatch before wave-0 leaf App.ALeaf: {dispatches:?}"
        );

        // Now boost `App.ALeaf`'s cached `duration_ms` in `actions` (then delete its cached action
        // row? No: keep `duration_ms` on `App.ALeaf`? Wait: if `App.ALeaf` is in CAS it hits CAS!
        // Instead, test `compute_module_b_levels` directly with cached `duration_ms`, AND test
        // rebuilding when `App.ZTop` has a huge cached `duration_ms` vs a second 2-node chain).
        store.conn.execute(
            "UPDATE actions SET duration_ms = 500000 WHERE kind = 'module_unit'",
            [],
        )?;
        let cfg = resolve_project_config(&proj_dir)?;
        let dag = build_module_dag_with_trust(&cfg, &[], false)?;
        let (_, dependents) = compute_dag_schedule_edges(&dag.nodes, &dag.shared_libs);
        let b_levels = compute_module_b_levels(
            &store,
            &cfg,
            &dag,
            &HashSet::new(),
            &dependents,
            "trusted",
            false,
            &HashMap::new(),
        );
        assert!(
            b_levels["App.ZRoot"] >= 1_500_000 && b_levels["App.ALeaf"] >= 500_000,
            "cached duration_ms must feed b_level weights: {b_levels:?}"
        );
        assert!(b_levels["App.ZRoot"] > b_levels["App.ZMid"]);
        assert!(b_levels["App.ZMid"] > b_levels["App.ZTop"]);

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// Speed-2 (2): A downstream module starts compiling as soon as its own dependencies are
    /// accepted, without waiting for an unrelated slow module in its dependency's old wave.
    #[test]
    fn test_speed2_dependent_starts_before_unrelated_wave_peer_finishes() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let _jobs = ScopedEnvVar::set("TURBO_LEAN_JOBS", "2");
        let dir = make_temp_test_dir("speed2_no_wave_barrier");
        let proj_dir = dir.join("proj");
        fs::create_dir_all(proj_dir.join("Fast"))?;
        fs::create_dir_all(proj_dir.join("Slow"))?;
        fs::write(
            proj_dir.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"nobarrier\"\ndefaultTargets = [\"Fast\", \"Slow\"]\n[[lean_lib]]\nname = \"Fast\"\nglobs = [\"Fast.+\"]\n[[lean_lib]]\nname = \"Slow\"\nglobs = [\"Slow.+\"]\n",
        )?;
        fs::write(
            proj_dir.join("Fast/Base.lean"),
            "def fastBase : Nat := 10\n",
        )?;
        fs::write(
            proj_dir.join("Fast/Child.lean"),
            "import Fast.Base\ndef fastChild : Nat := fastBase + 1\n",
        )?;
        // Pad Slow/Peer.lean with comments so its initial b_level keeps both roots active on 2 workers,
        // and use the scheduler test hook to hold `Slow.Peer`'s compile until `Fast.Child` starts!
        let slow_src = format!("-- {}\ndef slowPeer : Nat := 99\n", "x".repeat(512));
        fs::write(proj_dir.join("Slow/Peer.lean"), slow_src)?;

        let pair = std::sync::Arc::new((Mutex::new(false), std::sync::Condvar::new()));
        let pair_hook = std::sync::Arc::clone(&pair);
        let hook: std::sync::Arc<NativeSchedulerTestHook> =
            std::sync::Arc::new(move |kind: &str, mods: &[String]| {
                if kind == "compile_subprocess_end" && mods.iter().any(|m| m == "Fast.Child") {
                    let (lk, cv) = &*pair_hook;
                    if let Ok(mut started) = lk.lock() {
                        *started = true;
                        cv.notify_all();
                    }
                }
                if kind == "compile_subprocess_end" && mods.iter().any(|m| m == "Slow.Peer") {
                    let (lk, cv) = &*pair_hook;
                    if let Ok(guard) = lk.lock() {
                        let _ = cv.wait_timeout_while(
                            guard,
                            std::time::Duration::from_secs(30),
                            |started| !*started,
                        );
                    }
                }
            });

        let mut store = TurboStore::open(Some(&dir.join("store")))?;
        let trace = ScopedSchedulerTrace::start(Some(hook));
        let rep = build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        let events = trace.take_events();
        assert_eq!(rep.modules_compiled, 3);
        let fast_child_start = events
            .iter()
            .find(|e| e.kind == "compile_subprocess_start" && e.modules == ["Fast.Child"])
            .expect("Fast.Child compile_subprocess_start")
            .at_ns;
        let slow_peer_end = events
            .iter()
            .find(|e| e.kind == "compile_subprocess_end" && e.modules == ["Slow.Peer"])
            .expect("Slow.Peer compile_subprocess_end")
            .at_ns;
        assert!(
            fast_child_start <= slow_peer_end,
            "Fast.Child (wave 1) must start compiling before wave-0 peer Slow.Peer finishes ({fast_child_start} vs {slow_peer_end})"
        );

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// Speed-2 (3): `precompileModules` module dynlibs and library shared objects are built
    /// incrementally and exist on disk before any downstream dependent starts compiling.
    #[test]
    fn test_speed2_dynlib_and_shared_lib_ready_before_dependents_compile() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let _jobs = ScopedEnvVar::set("TURBO_LEAN_JOBS", "2");
        let dir = make_temp_test_dir("speed2_dynlib_ready");
        let proj_dir = dir.join("proj");
        fs::create_dir_all(proj_dir.join("Pre"))?;
        fs::create_dir_all(proj_dir.join("Down"))?;
        fs::write(
            proj_dir.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        fs::write(
            proj_dir.join("lakefile.toml"),
            r#"name = "dynready"
defaultTargets = ["Pre", "Down"]
[[lean_lib]]
name = "Pre"
precompileModules = true
roots = ["Pre.Top"]
globs = ["Pre.+"]
[[lean_lib]]
name = "Down"
roots = ["Down.Use"]
globs = ["Down.+"]
"#,
        )?;
        fs::write(proj_dir.join("Pre/A.lean"), "def preA : Nat := 11\n")?;
        fs::write(proj_dir.join("Pre/B.lean"), "def preB : Nat := 22\n")?;
        fs::write(
            proj_dir.join("Pre/Top.lean"),
            "import Pre.A\ndef preTop : Nat := preA + 1\n",
        )?;
        fs::write(
            proj_dir.join("Down/Use.lean"),
            "import Pre.Top\ndef usePre : Nat := preTop + 1\n",
        )?;

        let cfg = resolve_project_config(&proj_dir)?;
        let tc_spec = query_toolchain_native_spec(&cfg.lean_bin)?;
        let sh_ext = tc_spec.shared_lib_ext().to_string();
        let mod_dynlib_a = proj_dir.join(format!(".lake/build/lib/lean/dynready_Pre_A.{sh_ext}"));
        let co_export_b = proj_dir.join(".lake/build/ir/Pre/B.c.o.export");
        let shared_lib_pre = proj_dir.join(format!(".lake/build/lib/libdynready_Pre.{sh_ext}"));

        let saw_ready = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let saw_ready_hook = std::sync::Arc::clone(&saw_ready);
        let mod_a_chk = mod_dynlib_a.clone();
        let co_b_chk = co_export_b.clone();
        let sh_pre_chk = shared_lib_pre.clone();
        let hook: std::sync::Arc<NativeSchedulerTestHook> =
            std::sync::Arc::new(move |kind: &str, mods: &[String]| {
                if kind == "compile_subprocess_start"
                    && mods.iter().any(|m| m == "Down.Use")
                    && mod_a_chk.is_file()
                    && co_b_chk.is_file()
                    && sh_pre_chk.is_file()
                {
                    saw_ready_hook.store(true, Ordering::SeqCst);
                }
            });

        let mut store = TurboStore::open(Some(&dir.join("store")))?;
        let _trace = ScopedSchedulerTrace::start(Some(hook));
        let rep = build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        assert_eq!(rep.modules_compiled, 4);
        assert!(
            saw_ready.load(Ordering::SeqCst),
            "Pre module dynlibs and shared library must already exist on disk when Down.Use starts compiling"
        );

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// Speed-2 (4): Zygote audit runs in micro-batches (not 1 subprocess per module when multiple
    /// candidates are ready) and overlaps with ongoing compilation / CAS blob hashing.
    #[test]
    fn test_speed2_microbatched_audit_and_cas_overlap() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let _jobs = ScopedEnvVar::set("TURBO_LEAN_JOBS", "2");
        let _batch = ScopedEnvVar::set("TURBO_LEAN_AUDIT_BATCH_SIZE", "4");
        let dir = make_temp_test_dir("speed2_batch_overlap");
        let proj_dir = dir.join("proj");
        fs::create_dir_all(proj_dir.join("Batch"))?;
        fs::write(
            proj_dir.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"batchproj\"\ndefaultTargets = [\"Batch\"]\n[[lean_lib]]\nname = \"Batch\"\nglobs = [\"Batch.+\"]\n",
        )?;
        for name in ["M1", "M2", "M3", "M4"] {
            fs::write(
                proj_dir.join(format!("Batch/{name}.lean")),
                format!("def val{name} : Nat := 1\n"),
            )?;
        }

        // First build populates per-module CAS and exercises concurrent compile + audit + CAS hashing.
        let overlapped_compile_and_bg =
            std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let overlap_flag = std::sync::Arc::clone(&overlapped_compile_and_bg);
        let in_audit_or_cas = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let bg_counter = std::sync::Arc::clone(&in_audit_or_cas);
        let hook1: std::sync::Arc<NativeSchedulerTestHook> =
            std::sync::Arc::new(move |kind: &str, _mods: &[String]| match kind {
                "audit_subprocess_start" | "cas_hash_start" => {
                    bg_counter.fetch_add(1, Ordering::SeqCst);
                    std::thread::sleep(std::time::Duration::from_millis(40));
                }
                "audit_subprocess_end" | "cas_hash_end" => {
                    bg_counter.fetch_sub(1, Ordering::SeqCst);
                }
                "compile_subprocess_start" => {
                    let deadline =
                        std::time::Instant::now() + std::time::Duration::from_millis(120);
                    while std::time::Instant::now() < deadline {
                        if bg_counter.load(Ordering::SeqCst) > 0 {
                            overlap_flag.store(true, Ordering::SeqCst);
                            break;
                        }
                        std::thread::sleep(std::time::Duration::from_millis(2));
                    }
                }
                _ => {}
            });

        let mut store = TurboStore::open(Some(&dir.join("store")))?;
        let trace1 = ScopedSchedulerTrace::start(Some(hook1));
        let rep1 = build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        let ev1 = trace1.take_events();
        assert_eq!(rep1.modules_compiled, 4);
        assert_eq!(
            ev1.iter().filter(|e| e.kind == "cas_hash_start").count(),
            4,
            "all 4 compiled modules must stream through the background CAS hashing worker"
        );
        assert!(
            overlapped_compile_and_bg.load(Ordering::SeqCst),
            "compilation of remaining ready modules must overlap with background Zygote audit / CAS hashing"
        );

        // Second build after wiping `.lake/build`: all 4 CAS hits materialize and are audited in a
        // single micro-batched Zygote subprocess (`batch_size == 4`), NOT 4 separate subprocesses!
        fs::remove_dir_all(proj_dir.join(".lake/build"))?;
        let trace2 = ScopedSchedulerTrace::start(None);
        let rep2 = build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        let ev2 = trace2.take_events();
        assert_eq!(rep2.modules_cached, 4);
        let audit_batches: Vec<&Vec<String>> = ev2
            .iter()
            .filter(|e| e.kind == "audit_subprocess_start")
            .map(|e| &e.modules)
            .collect();
        assert_eq!(
            audit_batches.len(),
            1,
            "4 ready CAS hits with batch_size=4 must run in 1 micro-batched Zygote audit subprocess, got: {audit_batches:?}"
        );
        assert_eq!(audit_batches[0].len(), 4);

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// Speed-2 (5): `CasRestored` audit failure fails closed, wipes the unverified materialized
    /// outputs on disk, and never accepts or schedules downstream dependents.
    #[test]
    fn test_speed2_cas_restored_audit_failure_fails_closed_and_cleans_up() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("speed2_cas_fail_closed");
        let proj_dir = dir.join("proj");
        fs::create_dir_all(proj_dir.join("CasFail"))?;
        fs::write(
            proj_dir.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"casfail\"\ndefaultTargets = [\"CasFail\"]\n[[lean_lib]]\nname = \"CasFail\"\nglobs = [\"CasFail.+\"]\n",
        )?;
        fs::write(
            proj_dir.join("CasFail/Base.lean"),
            "theorem bad_thm : True := by sorry\n",
        )?;
        fs::write(
            proj_dir.join("CasFail/Child.lean"),
            "import CasFail.Base\ndef useBase : Nat := 1\n",
        )?;

        // Build `CasFail.Base` with `lake build` so we get real `.olean` artifacts containing `sorryAx`,
        // then inject them into `TurboStore` under `CasFail.Base`'s `module_unit` key.
        let out = Command::new("lake")
            .args(["build", "CasFail.Base"])
            .env("LEAN_NUM_THREADS", "2")
            .current_dir(&proj_dir)
            .output()?;
        anyhow::ensure!(
            out.status.success(),
            "lake build CasFail.Base failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let cfg = resolve_project_config(&proj_dir)?;
        let dag = build_module_dag_with_trust(&cfg, &[], false)?;
        let base_node = dag.nodes.get("CasFail.Base").expect("CasFail.Base in dag");
        let canon_proj = proj_dir.canonicalize()?;
        let base_key = compute_module_cas_key(&cfg, base_node, &[], base_node.needs_c)?;

        let mut store = TurboStore::open(Some(&dir.join("store")))?;
        store_module_artifacts_in_cas(
            &mut store,
            &canon_proj,
            base_node,
            &base_key,
            &cfg.toolchain,
            "trusted",
            1,
            10,
        )?;
        fs::remove_dir_all(proj_dir.join(".lake/build"))?;

        let trace = ScopedSchedulerTrace::start(None);
        let err = build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted",
            1,
            false,
            true,
            None,
        )
        .unwrap_err()
        .to_string();
        let events = trace.take_events();
        assert!(
            err.contains(
                "In-kernel `.olean` audit rejected materialized CAS hit for module `CasFail.Base`"
            ),
            "unexpected error: {err}"
        );
        assert!(
            !base_node.olean_path.exists(),
            "rejected CasRestored `.olean` must be wiped from `.lake/build`"
        );
        assert!(
            !events
                .iter()
                .any(|e| e.modules.iter().any(|m| m == "CasFail.Child")),
            "dependent CasFail.Child must never be scheduled or compiled when CasFail.Base fails audit: {events:?}"
        );

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// Speed-2 (6): When a `WarmAdopted` on-disk candidate fails Zygote audit (even inside a
    /// mixed batch with a valid `WarmAdopted` peer), only the rejected candidate is wiped and
    /// recompiled from clean source before any of its dependents is accepted or compiled.
    #[test]
    fn test_speed2_warm_adopted_audit_failure_falls_back_before_dependent_starts() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let _jobs = ScopedEnvVar::set("TURBO_LEAN_JOBS", "2");
        let dir = make_temp_test_dir("speed2_warm_fallback");
        let proj_dir = dir.join("proj");
        fs::create_dir_all(proj_dir.join("WarmFb"))?;
        fs::write(
            proj_dir.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"warmfb\"\ndefaultTargets = [\"WarmFb\"]\n[[lean_lib]]\nname = \"WarmFb\"\nglobs = [\"WarmFb.+\"]\n",
        )?;
        // First build with `sorry` in `WarmFb.Bad` via Lake so `.olean` has `sorryAx`.
        fs::write(
            proj_dir.join("WarmFb/Good.lean"),
            "def goodVal : Nat := 7\n",
        )?;
        let sorry_src = "theorem warm_thm : True := by sorry\n";
        let clean_src = "theorem warm_thm : True := trivial\n";
        fs::write(proj_dir.join("WarmFb/Bad.lean"), sorry_src)?;
        fs::write(
            proj_dir.join("WarmFb/Child.lean"),
            "import WarmFb.Bad\ntheorem child_thm : True := warm_thm\n",
        )?;
        let out = Command::new("lake")
            .args(["build", "WarmFb.Good", "WarmFb.Bad"])
            .env("LEAN_NUM_THREADS", "2")
            .current_dir(&proj_dir)
            .output()?;
        anyhow::ensure!(
            out.status.success(),
            "lake build failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );

        // Now fix `WarmFb/Bad.lean` to clean `trivial` AND rewrite `Bad.trace`'s source hash AND
        // recompute `depHash = lake_input_hash(&tv["inputs"])` so `probe_warm_on_disk_module_candidate`
        // treats the stale `sorryAx`-tainted `.olean` as a `WarmAdopted` candidate; Zygote's in-kernel
        // audit must catch `sorryAx`, wipe `WarmFb.Bad`, fall back to clean compilation of
        // `WarmFb/Bad.lean`, and only THEN compile `WarmFb.Child`!
        fs::write(proj_dir.join("WarmFb/Bad.lean"), clean_src)?;
        let trace_path = proj_dir.join(".lake/build/lib/lean/WarmFb/Bad.trace");
        let old_src_hash = format!("{:016x}", lake_hash_text(sorry_src));
        let new_src_hash = format!("{:016x}", lake_hash_text(clean_src));
        let patched_raw = fs::read_to_string(&trace_path)?.replace(&old_src_hash, &new_src_hash);
        let mut tv: serde_json::Value = serde_json::from_str(&patched_raw)?;
        let new_dep_h = format!("{:016x}", lake_input_hash(&tv["inputs"])?);
        tv["depHash"] = serde_json::Value::String(new_dep_h);
        fs::write(&trace_path, serde_json::to_vec(&tv)?)?;

        let mut store = TurboStore::open(Some(&dir.join("store")))?;
        let trace = ScopedSchedulerTrace::start(None);
        let rep = build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        let events = trace.take_events();
        assert_eq!(
            rep.modules_up_to_date_reused, 1,
            "WarmFb.Good must still be WarmAdopted without recompiling"
        );
        assert_eq!(
            rep.compiled_modules,
            vec!["WarmFb.Bad".to_string(), "WarmFb.Child".to_string()],
            "WarmFb.Bad must fall back to source compilation and then unlock WarmFb.Child"
        );
        let fb_idx = events
            .iter()
            .position(|e| e.kind == "warm_fallback_to_compile" && e.modules == ["WarmFb.Bad"])
            .expect("warm_fallback_to_compile for WarmFb.Bad");
        let bad_accept_idx = events
            .iter()
            .position(|e| e.kind == "module_accepted" && e.modules == ["WarmFb.Bad"])
            .expect("module_accepted for WarmFb.Bad");
        let child_dispatch_idx = events
            .iter()
            .position(|e| e.kind == "compile_dispatch" && e.modules == ["WarmFb.Child"])
            .expect("compile_dispatch for WarmFb.Child");
        assert!(
            fb_idx < bad_accept_idx && bad_accept_idx < child_dispatch_idx,
            "WarmFb.Child must not dispatch until WarmFb.Bad falls back, recompiles, and passes audit (fb={fb_idx}, accept={bad_accept_idx}, child={child_dispatch_idx})"
        );

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_speed3_attested_replay_transfer_and_cone_export_skip_dep_replay() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("speed3_replay_and_cone");
        let sk_hex = "7777777777777777777777777777777777777777777777777777777777777777";
        let pk_hex = crate::receipt::ed25519_verifying_key_hex(&[0x77u8; 32]);

        let build_workspace = |root: &Path| -> Result<()> {
            let dep_dir = root.join(".lake/packages/dep_pkg");
            fs::create_dir_all(dep_dir.join("Dep"))?;
            fs::create_dir_all(root.join("ConeA"))?;
            fs::create_dir_all(root.join("ConeB"))?;
            fs::write(root.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
            fs::write(dep_dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
            fs::write(
                dep_dir.join("lakefile.toml"),
                "name = \"dep_pkg\"\ndefaultTargets = [\"Dep\"]\n[[lean_lib]]\nname = \"Dep\"\nglobs = [\"Dep.+\"]\n",
            )?;
            fs::write(dep_dir.join("Dep/Base.lean"), "def depBase : Nat := 42\n")?;
            fs::write(
                root.join("lake-manifest.json"),
                r#"{"version":"1.1.0","packagesDir":".lake/packages","packages":[{"type":"path","name":"dep_pkg","dir":".lake/packages/dep_pkg"}]}"#,
            )?;
            fs::write(
                root.join("lakefile.toml"),
                "name = \"cone_root\"\ndefaultTargets = [\"ConeA\", \"ConeB\"]\n[[lean_lib]]\nname = \"ConeA\"\nglobs = [\"ConeA.+\"]\n[[lean_lib]]\nname = \"ConeB\"\nglobs = [\"ConeB.+\"]\n",
            )?;
            fs::write(
                root.join("ConeA/Main.lean"),
                "import Dep.Base\ndef coneAVal : Nat := depBase + 1\n",
            )?;
            fs::write(
                root.join("ConeB/Unrelated.lean"),
                "def coneBVal : Nat := 999\n",
            )?;
            Ok(())
        };

        let proj_src = dir.join("proj_src");
        build_workspace(&proj_src)?;
        let mut store_src = TurboStore::open(Some(&dir.join("store_src")))?;
        let rep_src = build_project_modules_native(
            &mut store_src,
            &proj_src,
            &[],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        assert_eq!(rep_src.modules_compiled, 3);

        // Export `--cone ConeA.Main` signed with `sk_hex`; verify `ConeB.Unrelated` is excluded
        // from both `actions` and `replayed_oleans`, while `Dep.Base` + `ConeA.Main` are included.
        let cone_pack = dir.join("cone_a.tlpack");
        crate::pack::run_export_command(
            &store_src,
            true,
            cone_pack.clone(),
            true,
            Some(sk_hex.to_string()),
            Some("ConeA.Main".to_string()),
            Some(proj_src.clone()),
        )?;
        let raw_cone = fs::read(&cone_pack)?;
        assert_eq!(&raw_cone[..8], b"TLPK\x00\x00\x00\x02");
        let hlen = u64::from_le_bytes(raw_cone[8..16].try_into()?) as usize;
        let cone_manifest: crate::pack::PackManifest =
            serde_json::from_slice(&raw_cone[16..16 + hlen])?;
        assert_eq!(
            cone_manifest.actions.len(),
            2,
            "cone pack must contain only Dep.Base and ConeA.Main actions"
        );
        let replay_mods: BTreeSet<&str> = cone_manifest
            .replayed_oleans
            .iter()
            .map(|r| r.module_name.as_str())
            .collect();
        assert!(
            replay_mods.contains("Dep.Base") && !replay_mods.contains("ConeB.Unrelated"),
            "cone replayed_oleans must include Dep.Base and exclude ConeB.Unrelated: {replay_mods:?}"
        );

        // Import into a cold destination store (`store_dst`) with a separate `.verifier_replay_hmac_key`
        // and verify `ConeA.Main` restores from CAS WITHOUT spawning `--kernel-replay-module` for `Dep.Base`.
        let proj_dst = dir.join("proj_dst");
        build_workspace(&proj_dst)?;
        let mut store_dst = TurboStore::open(Some(&dir.join("store_dst")))?;
        crate::pack::import_pack_with_policy(
            &mut store_dst,
            &cone_pack,
            Some("trusted"),
            Some(&pk_hex),
            false,
        )?;
        let trace = ScopedSchedulerTrace::start(None);
        let rep_dst = build_project_modules_native(
            &mut store_dst,
            &proj_dst,
            &["ConeA.Main".to_string()],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        let events = trace.take_events();
        assert_eq!(rep_dst.modules_compiled, 0);
        assert_eq!(rep_dst.modules_cached, 2);
        assert!(
            !events.iter().any(|e| e.kind == "replay_subprocess_start"),
            "attested non-root Dep.Base must skip --kernel-replay-module subprocess: {events:?}"
        );

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_build_setup_json_and_lake_trace_toolchain_compat() -> Result<()> {
        let dir = std::env::temp_dir().join(format!(
            "turbo_setup_compat_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("T"))?;
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.31.0\n")?;
        fs::write(
            dir.join("lakefile.toml"),
            "name = \"t\"\ndefaultTargets = [\"T\"]\n[[lean_lib]]\nname = \"T\"\nglobs = [\"T.+\", \"T\"]\n",
        )?;
        fs::write(dir.join("T/Leg.lean"), "def leg := 1\n")?;
        fs::write(dir.join("T/ModA.lean"), "module\npublic def modA := 1\n")?;
        fs::write(
            dir.join("T/ModB.lean"),
            "module\nimport T.ModA\nimport all T.Leg\npublic def modB := modA\n",
        )?;
        fs::write(dir.join("T.lean"), "import T.Leg\nimport T.ModA\n")?;

        let mut cfg = resolve_project_config_with_trust(&dir, false)?;
        let dag = build_module_dag_with_trust(&cfg, &["T".to_string()], false)?;
        let node_t = dag.nodes.get("T").expect("T node");
        let node_b = dag.nodes.get("T.ModB").expect("T.ModB node");
        let leg_olean = dag.nodes["T.Leg"].olean_path.to_string_lossy().to_string();
        let moda_olean_p = &dag.nodes["T.ModA"].olean_path;
        let moda_olean = moda_olean_p.to_string_lossy().to_string();
        let moda_ir = moda_olean_p
            .with_extension("ir")
            .to_string_lossy()
            .to_string();
        let moda_srv = format!("{}.server", moda_olean_p.display());
        let moda_priv = format!("{}.private", moda_olean_p.display());
        let moda_sig = format!("{}.sig", moda_ir);
        let dummy_plug = dir.join("plug.so");

        // 1. Lean 4.30: 1D `importArts` + plain string `plugins`.
        cfg.toolchain = "leanprover/lean4:v4.30.0".to_string();
        let s430 = build_setup_json(
            &cfg,
            &dag,
            node_t,
            None,
            Some(std::slice::from_ref(&dummy_plug)),
        )?;
        assert_eq!(s430["importArts"]["T.Leg"], serde_json::json!([leg_olean]));
        assert_eq!(
            s430["importArts"]["T.ModA"],
            serde_json::json!([moda_olean, moda_ir, moda_srv, moda_priv])
        );
        assert!(s430["plugins"]
            .as_array()
            .unwrap()
            .iter()
            .all(|v| v.is_string()));
        assert!(s430["plugins"]
            .as_array()
            .unwrap()
            .contains(&serde_json::json!(dummy_plug.to_string_lossy())));

        // 2. Lean 4.31: 1D `importArts` (`[olean, ir, server]` for module-to-module, `[olean, ir, server, private]` for legacy) + `{path}` `plugins`.
        cfg.toolchain = "leanprover/lean4:v4.31.0".to_string();
        let s431_b = build_setup_json(
            &cfg,
            &dag,
            node_b,
            None,
            Some(std::slice::from_ref(&dummy_plug)),
        )?;
        assert_eq!(
            s431_b["importArts"]["T.ModA"],
            serde_json::json!([moda_olean, moda_ir, moda_srv])
        );
        assert!(s431_b["plugins"]
            .as_array()
            .unwrap()
            .iter()
            .all(|v| v.is_object()));
        assert!(s431_b["plugins"]
            .as_array()
            .unwrap()
            .contains(&serde_json::json!({"path": dummy_plug.to_string_lossy()})));

        // 3. Lean 4.33+: 2D `importArts` (`[[olean, server], [ir.sig, ir]]`).
        cfg.toolchain = "leanprover/lean4:v4.33.0".to_string();
        let s433_b = build_setup_json(&cfg, &dag, node_b, None, None)?;
        assert_eq!(
            s433_b["importArts"]["T.ModA"],
            serde_json::json!([[moda_olean, moda_srv], [moda_sig, moda_ir]])
        );
        let s433_t = build_setup_json(&cfg, &dag, node_t, None, None)?;
        assert_eq!(
            s433_t["importArts"]["T.Leg"],
            serde_json::json!([[leg_olean]])
        );

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_speed3_remote_cache_pull_push_tamper_fail_closed_and_untrusted_no_push() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let _bwrap_guard = BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = make_temp_test_dir("speed3_remote_cache");
        let sk_hex = "8888888888888888888888888888888888888888888888888888888888888888";
        let pk_hex = crate::receipt::ed25519_verifying_key_hex(&[0x88u8; 32]);
        let _sk = ScopedEnvVar::set("TURBO_LEAN_PACK_SIGNING_KEY", sk_hex);
        let _pk = ScopedEnvVar::set("TURBO_LEAN_PACK_TRUSTED_PUBKEY", &pk_hex);

        let srv_dir = dir.join("srv_store");
        let _ = TurboStore::open(Some(&srv_dir))?;
        let srv_url = format!(
            "http://{}",
            crate::pack::tests::spawn_test_server(&srv_dir)?
        );

        let write_proj = |p: &Path, val: u32| -> Result<()> {
            fs::create_dir_all(p.join("Rem"))?;
            fs::write(p.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
            fs::write(
                p.join("lakefile.toml"),
                "name = \"rem_proj\"\ndefaultTargets = [\"Rem\"]\n[[lean_lib]]\nname = \"Rem\"\nglobs = [\"Rem.+\"]\n",
            )?;
            fs::write(
                p.join("Rem/Mod.lean"),
                format!("def remVal : Nat := {val}\n"),
            )?;
            Ok(())
        };

        // 1. Trusted build with `TURBO_LEAN_REMOTE_CACHE` pushes `module_unit` to remote coordinator.
        {
            let _rc = ScopedEnvVar::set("TURBO_LEAN_REMOTE_CACHE", &srv_url);
            let proj1 = dir.join("proj1");
            write_proj(&proj1, 101)?;
            let mut store1 = TurboStore::open(Some(&dir.join("store1")))?;
            let rep1 = build_project_modules_native(
                &mut store1,
                &proj1,
                &[],
                "trusted",
                1,
                false,
                true,
                None,
            )?;
            assert_eq!(rep1.modules_compiled, 1);

            let dm = crate::pack::fetch_remote_cache_manifest(&srv_url, None)?;
            assert_eq!(
                dm.action_keys.len(),
                1,
                "trusted compile must push module_unit to remote cache"
            );

            // 2. Cold store pulls `module_unit` on demand and skips local compilation.
            let proj2 = dir.join("proj2");
            write_proj(&proj2, 101)?;
            let mut store2 = TurboStore::open(Some(&dir.join("store2")))?;
            let rep2 = build_project_modules_native(
                &mut store2,
                &proj2,
                &[],
                "trusted",
                1,
                false,
                true,
                None,
            )?;
            assert_eq!(
                rep2.modules_compiled, 0,
                "cold local store must satisfy module_unit from remote cache"
            );
            assert_eq!(rep2.modules_cached, 1);
        }

        // 3. Untrusted build (`is_untrusted = true`) MUST NEVER push to `TURBO_LEAN_REMOTE_CACHE`.
        if probe_bwrap_sandbox(&dir).is_some() {
            let srv_ut_dir = dir.join("srv_ut_store");
            let _ = TurboStore::open(Some(&srv_ut_dir))?;
            let srv_ut_url = format!(
                "http://{}",
                crate::pack::tests::spawn_test_server(&srv_ut_dir)?
            );
            let _rc = ScopedEnvVar::set("TURBO_LEAN_REMOTE_CACHE", &srv_ut_url);
            let proj_ut = dir.join("proj_ut");
            write_proj(&proj_ut, 202)?;
            let mut store_ut = TurboStore::open(Some(&dir.join("store_ut")))?;
            let rep_ut = build_project_modules_native(
                &mut store_ut,
                &proj_ut,
                &[],
                "untrusted",
                0,
                true,
                true,
                None,
            )?;
            assert_eq!(rep_ut.modules_compiled, 1);
            let dm_ut = crate::pack::fetch_remote_cache_manifest(&srv_ut_url, None)?;
            assert!(
                dm_ut.action_keys.is_empty() && dm_ut.blob_hashes.is_empty(),
                "untrusted mode must never push actions or blobs to remote cache"
            );
        }

        // 4. Remote cache serving a corrupted blob digest fails closed (populates zero CAS entries)
        //    and falls back cleanly to local compilation.
        {
            let dm_good = crate::pack::fetch_remote_cache_manifest(&srv_url, None)?;
            let target_key = dm_good.action_keys[0].clone();
            let bad_listener = std::net::TcpListener::bind("127.0.0.1:0")?;
            let bad_addr = bad_listener.local_addr()?;
            let sk_owned = sk_hex.to_string();
            let bad_handle = std::thread::spawn(move || {
                use std::io::{Read, Write};
                for _ in 0..2 {
                    let Ok((mut stream, _)) = bad_listener.accept() else {
                        break;
                    };
                    let mut buf = [0u8; 4096];
                    let n = stream.read(&mut buf).unwrap_or(0);
                    let req_str = String::from_utf8_lossy(&buf[..n]);
                    if req_str.starts_with("GET /manifest") {
                        let body = serde_json::to_vec(&crate::pack::DeltaManifest {
                            action_keys: vec![target_key.clone()],
                            blob_hashes: vec!["aa".repeat(32)],
                        })
                        .unwrap();
                        let hdr = format!(
                            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                            body.len()
                        );
                        let _ = stream.write_all(hdr.as_bytes());
                        let _ = stream.write_all(&body);
                    } else {
                        let claimed_hash = "aa".repeat(32);
                        let corrupt_bytes = b"corrupted-remote-olean-payload";
                        let mut m = crate::pack::PackManifest {
                            format_version: 2,
                            host_arch: std::env::consts::ARCH.into(),
                            created_at: 1,
                            ed25519_pubkey: None,
                            ed25519_signature: None,
                            actions: vec![crate::db::ActionRecord {
                                action_key: target_key.clone(),
                                toolchain_githash: "v4.36.0".into(),
                                kind: "module_unit".into(),
                                status: "done".into(),
                                fencing_token: 1,
                                output_manifest_hash: "00".repeat(32),
                                duration_ms: 1,
                                peak_pss_bytes: 0,
                                heartbeats: 1,
                                trust_domain: "trusted".into(),
                                outputs: vec![BlobEntry {
                                    blob_hash: claimed_hash.clone(),
                                    kind: "olean".into(),
                                    size_bytes: corrupt_bytes.len() as u64,
                                    rel_path: ".lake/build/lib/lean/Rem/Mod.olean".into(),
                                }],
                            }],
                            blobs: vec![crate::pack::PackedBlob {
                                blob_hash: claimed_hash,
                                kind: "olean".into(),
                                size_bytes: corrupt_bytes.len() as u64,
                                portable: true,
                                data_hex_or_base64: Vec::new(),
                            }],
                            replayed_oleans: Vec::new(),
                            base_attestation: None,
                        };
                        crate::pack::sign_pack_manifest_ed25519(&mut m, &sk_owned).unwrap();
                        let mbytes = serde_json::to_vec(&m).unwrap();
                        let mut raw_tlpk = Vec::new();
                        raw_tlpk.extend_from_slice(b"TLPK\x00\x00\x00\x02");
                        raw_tlpk.extend_from_slice(&(mbytes.len() as u64).to_le_bytes());
                        raw_tlpk.extend_from_slice(&mbytes);
                        raw_tlpk.extend_from_slice(corrupt_bytes);
                        let hdr = format!(
                            "HTTP/1.1 200 OK\r\nContent-Type: application/octet-stream\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                            raw_tlpk.len()
                        );
                        let _ = stream.write_all(hdr.as_bytes());
                        let _ = stream.write_all(&raw_tlpk);
                    }
                }
            });

            let bad_url = format!("http://{bad_addr}");
            let mut store_bad_only = TurboStore::open(Some(&dir.join("store_bad_only")))?;
            let mut rem_man = None;
            assert!(
                crate::pack::try_pull_remote_module_action(
                    &mut store_bad_only,
                    &bad_url,
                    None,
                    &mut rem_man,
                    std::slice::from_ref(&dm_good.action_keys[0]),
                    "trusted",
                    false,
                )
                .is_err(),
                "BLAKE3 digest mismatch from remote cache must fail closed"
            );
            assert!(
                store_bad_only
                    .get_cached_action(&dm_good.action_keys[0], "trusted")?
                    .is_none(),
                "corrupted remote pack must never populate local CAS"
            );
            let _ = bad_handle.join();
        }

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_speed4_module_public_export_digest_skips_downstream_on_private_edit() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("speed4_mod_pub_export_cas");
        let proj_dir = dir.join("proj");
        fs::create_dir_all(proj_dir.join("App"))?;
        fs::write(
            proj_dir.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"app\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n",
        )?;
        fs::write(
            proj_dir.join("App/A.lean"),
            "module\nprivate def secretHelper : Nat := 1\nprivate theorem secretThm (x : Nat) : x + 0 = x := Nat.add_zero x\n@[noinline] public def pubFn (x : Nat) : Nat := secretHelper + x\npublic def polyFn (f : Nat → Nat) (x : Nat) : Nat := f x + 1\n@[inline] public def inlineFn (x : Nat) : Nat := x + 10\n",
        )?;
        fs::write(
            proj_dir.join("App/B.lean"),
            "module\npublic import App.A\npublic def useA : Nat := pubFn 5 + inlineFn 2 + polyFn (fun z => z + 3) 4\n",
        )?;
        fs::write(
            proj_dir.join("App/AllConsumer.lean"),
            "module\nimport all App.A\npublic def peekSecret : Nat := secretHelper\npublic theorem useSecretThm (x : Nat) : x + 0 = x := secretThm x\n",
        )?;
        fs::write(
            proj_dir.join("App/MetaConsumer.lean"),
            "module\nmeta import App.A\nmeta def metaVal : Nat := pubFn 3\n",
        )?;

        let mut store = TurboStore::open(Some(&dir.join("store")))?;
        let rep1 = build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted",
            0,
            false,
            true,
            None,
        )?;
        assert_eq!(rep1.modules_compiled, 4);

        let a_olean = proj_dir.join(".lake/build/lib/lean/App/A.olean");
        let export1 = compute_dep_export_olean_digest(&a_olean)?;
        let meta1 = compute_dep_meta_olean_digest(&a_olean)?;
        let full1 = compute_olean_artifact_set_digest(&a_olean)?;

        // 1. Edit private theorem/proof in App/A.lean:
        //    A.olean + A.ir + A.ir.sig stay byte-identical -> App.B and App.MetaConsumer hit Module CAS!
        //    Meanwhile A.olean.private & A.ilean mutate -> AllConsumer (`import all`) recompiles.
        fs::write(
            proj_dir.join("App/A.lean"),
            "module\nprivate def secretHelper : Nat := 1\nprivate theorem secretThm (x : Nat) : x + 0 = x := by exact Nat.add_zero x\nprivate theorem extraSecretThm : True := trivial\n@[noinline] public def pubFn (x : Nat) : Nat := secretHelper + x\npublic def polyFn (f : Nat → Nat) (x : Nat) : Nat := f x + 1\n@[inline] public def inlineFn (x : Nat) : Nat := x + 10\n",
        )?;
        // Wipe B's and MetaConsumer's on-disk artifacts to prove they are satisfied purely from Module CAS.
        for mod_rel in ["App/B", "App/MetaConsumer"] {
            for ext in [
                "olean",
                "olean.server",
                "olean.private",
                "ilean",
                "ir",
                "ir.sig",
                "trace",
            ] {
                let _ =
                    fs::remove_file(proj_dir.join(format!(".lake/build/lib/lean/{mod_rel}.{ext}")));
            }
        }
        let rep2 = build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted",
            0,
            false,
            true,
            None,
        )?;
        let export2 = compute_dep_export_olean_digest(&a_olean)?;
        let meta2 = compute_dep_meta_olean_digest(&a_olean)?;
        let full2 = compute_olean_artifact_set_digest(&a_olean)?;
        assert_eq!(
            export1, export2,
            "private theorem edit in `module` must keep dep_export_olean_digest identical"
        );
        assert_eq!(
            meta1, meta2,
            "private theorem edit in `module` must keep dep_meta_olean_digest identical"
        );
        assert_ne!(
            full1, full2,
            "private theorem edit must change full 6-artifact digest"
        );
        assert!(
            rep2.cached_modules.contains(&"App.B".to_string())
                && !rep2.compiled_modules.contains(&"App.B".to_string())
                && rep2.cached_modules.contains(&"App.MetaConsumer".to_string())
                && !rep2.compiled_modules.contains(&"App.MetaConsumer".to_string()),
            "App.B (`public import App.A`) and App.MetaConsumer (`meta import App.A`) must hit Module CAS after private theorem edit in App.A: {rep2:?}"
        );
        assert!(
            rep2.compiled_modules.contains(&"App.A".to_string())
                && rep2
                    .compiled_modules
                    .contains(&"App.AllConsumer".to_string()),
            "App.A and App.AllConsumer (`import all`) must recompile: {rep2:?}"
        );

        // 2. Edit higher-order `public def polyFn` body in App/A.lean:
        //    A.olean and A.ir.sig stay byte-identical, while A.ir mutates (specializable IR exported in `.ir`)
        //    -> `dep_export_olean_digest` MUST change and App.B MUST miss CAS and recompile its C codegen!
        fs::write(
            proj_dir.join("App/A.lean"),
            "module\nprivate def secretHelper : Nat := 1\nprivate theorem secretThm (x : Nat) : x + 0 = x := by exact Nat.add_zero x\nprivate theorem extraSecretThm : True := trivial\n@[noinline] public def pubFn (x : Nat) : Nat := secretHelper + x\npublic def polyFn (f : Nat → Nat) (x : Nat) : Nat := f x + 999\n@[inline] public def inlineFn (x : Nat) : Nat := x + 10\n",
        )?;
        let rep2_ir = build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted",
            0,
            false,
            true,
            None,
        )?;
        let export2_ir = compute_dep_export_olean_digest(&a_olean)?;
        assert_ne!(
            export2, export2_ir,
            "higher-order `public def` body edit mutating `.ir` must change dep_export_olean_digest"
        );
        assert!(
            rep2_ir.compiled_modules.contains(&"App.B".to_string())
                && rep2_ir
                    .compiled_modules
                    .contains(&"App.MetaConsumer".to_string()),
            "App.B and App.MetaConsumer must recompile when App.A `.ir` changes: {rep2_ir:?}"
        );

        // 3. Edit `@[inline] public def inlineFn` body in App/A.lean:
        //    A.olean changes -> App.B MUST miss CAS and recompile!
        fs::write(
            proj_dir.join("App/A.lean"),
            "module\nprivate def secretHelper : Nat := 1\nprivate theorem secretThm (x : Nat) : x + 0 = x := by exact Nat.add_zero x\nprivate theorem extraSecretThm : True := trivial\n@[noinline] public def pubFn (x : Nat) : Nat := secretHelper + x\npublic def polyFn (f : Nat → Nat) (x : Nat) : Nat := f x + 999\n@[inline] public def inlineFn (x : Nat) : Nat := x + 42\n",
        )?;
        let rep3 = build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted",
            0,
            false,
            true,
            None,
        )?;
        let export3 = compute_dep_export_olean_digest(&a_olean)?;
        assert_ne!(
            export2_ir, export3,
            "`@[inline] public def` body edit must change dep_export_olean_digest"
        );
        assert!(
            rep3.compiled_modules.contains(&"App.B".to_string()),
            "App.B must recompile when `@[inline] public def` body changes in App.A: {rep3:?}"
        );

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_wave8_olean_githash_skew_gate_and_header_parser() -> Result<()> {
        let dir = std::env::temp_dir().join(format!(
            "turbo-w8-skew-{}-{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(dir.join(".lake/build/lib/lean"))?;
        // Fake a valid Lean v2 `.olean` header (80 bytes):
        // [0..5] "olean", [5] = 2 (version), [6] = 1 (flags), [7..40] Lean version, [40..80] 40-hex githash
        let mut hdr = vec![0u8; 80];
        hdr[..5].copy_from_slice(b"olean");
        hdr[5] = 2;
        hdr[6] = 1;
        let ver = b"4.30.0";
        hdr[7..7 + ver.len()].copy_from_slice(ver);
        let fake_hash = "deadbeefdeadbeefdeadbeefdeadbeefdeadbeef";
        hdr[40..80].copy_from_slice(fake_hash.as_bytes());
        let olean_p = dir.join(".lake/build/lib/lean/Foo.olean");
        fs::write(&olean_p, &hdr)?;

        let parsed = parse_olean_header_version_and_githash(&hdr)
            .expect("valid v2 .olean header must parse");
        assert_eq!(parsed.0, "4.30.0");
        assert_eq!(parsed.1, fake_hash);

        let err = enforce_project_olean_githash_gate(
            &dir,
            "leanprover/lean4:v4.36.0",
            Path::new("/fake/lean"),
            "0123456789abcdef0123456789abcdef01234567",
            &[PathBuf::from("/var/lib/orb-node/caches/elan")],
        )
        .expect_err("skewed .olean githash must fail closed");
        let msg = format!("{:#}", err);
        assert!(msg.contains("Prebuilt `.olean` toolchain/githash skew detected"));
        assert!(msg.contains("fail-closed toolchain gate"));
        assert!(msg.contains(fake_hash));

        // Matching githash passes immediately.
        enforce_project_olean_githash_gate(
            &dir,
            "leanprover/lean4:v4.30.0",
            Path::new("/fake/lean"),
            fake_hash,
            &[],
        )?;

        // Scan-cap regression: place 40 matching `.olean` files (`A00.olean`..`A39.olean`) ahead of
        // a skewed `Z99.olean` so any 32-file scan cap would miss `Z99.olean`.
        fs::remove_file(&olean_p)?;
        let good_hash = "0123456789abcdef0123456789abcdef01234567";
        let mut good_hdr = hdr.clone();
        good_hdr[40..80].copy_from_slice(good_hash.as_bytes());
        for i in 0..40 {
            fs::write(
                dir.join(format!(".lake/build/lib/lean/A{:02}.olean", i)),
                &good_hdr,
            )?;
        }
        let z99 = dir.join(".lake/build/lib/lean/Z99.olean");
        fs::write(&z99, &hdr)?;
        let err_late = enforce_project_olean_githash_gate(
            &dir,
            "leanprover/lean4:v4.36.0",
            Path::new("/fake/lean"),
            good_hash,
            &[],
        )
        .expect_err("skewed .olean past 32 files must still fail closed");
        assert!(format!("{:#}", err_late).contains("Z99.olean"));
        fs::remove_file(&z99)?;

        // Symlink leaf regression (`O_NOFOLLOW`): a symlink `.olean` pointing at a skewed external file
        // must NOT be followed by `read_olean_header_version_and_githash` or poison the scan.
        #[cfg(unix)]
        {
            let ext_skew = dir.join("outside_skew.olean");
            fs::write(&ext_skew, &hdr)?;
            let sym_olean = dir.join(".lake/build/lib/lean/Sym.olean");
            std::os::unix::fs::symlink(&ext_skew, &sym_olean)?;
            assert!(
                read_olean_header_version_and_githash(&sym_olean).is_none(),
                "O_NOFOLLOW must reject symlink .olean leaf"
            );
            enforce_project_olean_githash_gate(
                &dir,
                "leanprover/lean4:v4.36.0",
                Path::new("/fake/lean"),
                good_hash,
                &[],
            )?;
        }

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_wave8_file_path_build_check_emit_olean_and_mtime_immune_hydrate() -> Result<()> {
        let _env_lock_guard = native_build_env_guard();
        let _bwrap_guard = BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = std::env::temp_dir().join(format!(
            "turbo-w8-e2e-{}-{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let proj = dir.join("proj");
        fs::create_dir_all(proj.join("W8"))?;
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"w8\"\ndefaultTargets = [\"W8\"]\n[[lean_lib]]\nname = \"W8\"\nglobs = [\"W8.+\"]\n",
        )?;
        let base_lean = proj.join("W8/Base.lean");
        let leaf_lean = proj.join("W8/Leaf.lean");
        fs::write(
            &base_lean,
            "def baseVal : Nat := 41\ntheorem base_eq : baseVal = 41 := rfl\n",
        )?;
        fs::write(
            &leaf_lean,
            "import W8.Base\ntheorem leaf_eq : baseVal + 1 = 42 := rfl\n",
        )?;

        let mut store = TurboStore::open(Some(&dir.join("store")))?;

        // 1) `turbo-lean build <path/to/File.lean>` builds by file path instead of failing target resolution.
        crate::lake_build::run_build_command(
            &mut store,
            true,
            vec!["W8/Base.lean".to_string()],
            proj.clone(),
            "trusted".to_string(),
            0,
            false,
        )?;
        let base_olean = proj.join(".lake/build/lib/lean/W8/Base.olean");
        assert!(
            base_olean.is_file(),
            "file-path build must materialize W8/Base.olean"
        );

        // 2) `turbo-lean check <file> --emit-olean` verifies & emits `.olean` + `.trace` for Leaf.lean.
        crate::check::run_check_command_with_opts(
            &mut store,
            true,
            true,
            PathBuf::from("W8/Leaf.lean"),
            None,
            proj.clone(),
            Some(2),
            true,
            None,
            true,
        )?;
        let leaf_olean = proj.join(".lake/build/lib/lean/W8/Leaf.olean");
        let leaf_trace = proj.join(".lake/build/lib/lean/W8/Leaf.trace");
        assert!(
            leaf_olean.is_file(),
            "check --emit-olean must materialize W8/Leaf.olean"
        );
        assert!(
            leaf_trace.is_file(),
            "check --emit-olean must materialize W8/Leaf.trace"
        );

        // 3) Simulate `git checkout` / `rebase` mtime skew AND missing `.turbo_verified_sources.json`:
        // bump source mtimes into the future without modifying bytes, delete `.turbo_verified_sources.json`,
        // run `hydrate_project_traces`, and assert `<200ms` hydration + zero-rebuild freshness.
        let manifest_path = proj.join(".lake/build/.turbo_verified_sources.json");
        assert!(
            manifest_path.is_file(),
            "turbo-lean build / check --emit-olean must populate .turbo_verified_sources.json"
        );
        // Re-write identical bytes so source mtime > olean mtime (simulating `git checkout` / `rebase`).
        std::thread::sleep(std::time::Duration::from_millis(25));
        fs::write(&base_lean, fs::read(&base_lean)?)?;
        fs::write(&leaf_lean, fs::read(&leaf_lean)?)?;

        let canon_proj = proj.canonicalize().unwrap_or_else(|_| proj.clone());
        let canon_leaf = leaf_lean
            .canonicalize()
            .unwrap_or_else(|_| leaf_lean.clone());

        // 3a) `are_all_project_oleans_up_to_date` must remain true in <200ms despite source mtime > olean mtime!
        let mut fhashes = BTreeMap::new();
        fhashes.insert(
            "W8/Base.lean".to_string(),
            blake3::hash(&fs::read(&base_lean)?).to_hex().to_string(),
        );
        fhashes.insert(
            "W8/Leaf.lean".to_string(),
            blake3::hash(&fs::read(&leaf_lean)?).to_hex().to_string(),
        );
        let t_fresh = std::time::Instant::now();
        assert!(
            crate::lake_build::are_all_project_oleans_up_to_date(&canon_proj, &fhashes),
            "mtime-skewed sources with identical BLAKE3 content must stay cryptographically fresh"
        );
        assert!(t_fresh.elapsed().as_millis() < 200);

        // 3b) Delete `.turbo_verified_sources.json` (simulating a warm Lake worktree without turbo manifest),
        // run `hydrate_project_traces`, and assert `<200ms` hydration + zero-rebuild import freshness
        // WITHOUT forging `kernel_audited = true`!
        fs::remove_file(&manifest_path)?;
        let hyd = hydrate_project_traces(&proj)?;
        assert_eq!(hyd.modules_verified, 2);
        assert_eq!(hyd.entries_written, 2);
        assert!(
            hyd.elapsed_ms < 200,
            "hydrate-traces on small workspace took {} ms (budget <200ms)",
            hyd.elapsed_ms
        );
        assert!(
            manifest_path.is_file(),
            "hydrate-traces must write .turbo_verified_sources.json"
        );
        let hydrated_manifest: VerifiedDepManifest =
            serde_json::from_slice(&fs::read(&manifest_path)?)?;
        for entry in hydrated_manifest.modules.values() {
            assert!(
                !entry.kernel_audited,
                "hydrate-traces must not forge kernel_audited=true without kernel replay"
            );
        }
        let t_imp = std::time::Instant::now();
        let refreshed = crate::lake_build::ensure_project_imports_fresh_for_check(
            &canon_proj,
            std::slice::from_ref(&canon_leaf),
        )?;
        assert_eq!(
            refreshed, 0,
            "hydrated mtime-skewed imports must require 0 Lake refreshes"
        );
        assert!(t_imp.elapsed().as_millis() < 200);

        // 4) Toolchain-upgrade rebuild regression vs hydrate fail-closed skew gate:
        // overwrite `W8/Base.olean` with a valid v2 header carrying an old toolchain githash while
        // the exact requested toolchain (`v4.36.0`) is installed.
        // - `hydrate_project_traces` MUST fail closed on the githash skew.
        // - `turbo-lean build` MUST treat the skewed `.olean` as stale and rebuild it cleanly!
        let mut skewed_bytes = fs::read(&base_olean)?;
        assert!(skewed_bytes.len() >= 80);
        skewed_bytes[40..80].copy_from_slice(b"deadbeefdeadbeefdeadbeefdeadbeefdeadbeef");
        fs::write(&base_olean, &skewed_bytes)?;
        let hyd_err = hydrate_project_traces(&proj)
            .expect_err("hydrate-traces must fail closed on skewed .olean githash");
        assert!(format!("{:#}", hyd_err).contains("Prebuilt `.olean` toolchain/githash skew"));

        crate::lake_build::run_build_command(
            &mut store,
            true,
            vec!["W8/Leaf.lean".to_string()],
            proj.clone(),
            "trusted".to_string(),
            0,
            false,
        )?;
        let (_, rebuilt_gh) = read_olean_header_version_and_githash(&base_olean)
            .expect("rebuilt Base.olean must have valid v2 header");
        assert_ne!(
            rebuilt_gh, "deadbeefdeadbeefdeadbeefdeadbeefdeadbeef",
            "turbo-lean build must rebuild skewed .olean on toolchain upgrade instead of failing closed"
        );

        #[cfg(unix)]
        {
            let fake_tc = dir.join("fake_tc_lib_lean");
            fs::create_dir_all(fake_tc.join("Init"))?;
            fs::copy(&base_olean, fake_tc.join("RealBase.olean"))?;
            assert!(is_verified_toolchain_olean_file(
                &fake_tc,
                Some(&rebuilt_gh),
                &fake_tc.join("RealBase.olean")
            ));
            std::os::unix::fs::symlink(&base_olean, fake_tc.join("Init/SymlinkLeaf.olean"))?;
            assert!(
                !is_verified_toolchain_olean_file(
                    &fake_tc,
                    Some(&rebuilt_gh),
                    &fake_tc.join("Init/SymlinkLeaf.olean")
                ),
                "is_verified_toolchain_olean_file must reject symlinked .olean leaf"
            );
            std::os::unix::fs::symlink(
                proj.join(".lake/build/lib/lean/W8"),
                fake_tc.join("SymlinkDir"),
            )?;
            assert!(
                !is_verified_toolchain_olean_file(
                    &fake_tc,
                    Some(&rebuilt_gh),
                    &fake_tc.join("SymlinkDir/Base.olean")
                ),
                "is_verified_toolchain_olean_file must reject symlinked directory inside toolchain_lib_lean"
            );
            let canon_fake = fake_tc.canonicalize()?;
            assert!(read_olean_header_version_and_githash_confined(
                &canon_fake,
                &canon_fake.join("RealBase.olean")
            )
            .is_some());
            assert!(
                read_olean_header_version_and_githash_confined(
                    &canon_fake,
                    &canon_fake.join("SymlinkDir/Base.olean")
                )
                .is_none(),
                "read_olean_header_version_and_githash_confined must reject intermediate directory symlinks"
            );
            assert!(
                read_olean_header_version_and_githash_confined(
                    &canon_fake,
                    &canon_fake.join("Init/SymlinkLeaf.olean")
                )
                .is_none(),
                "read_olean_header_version_and_githash_confined must reject symlinked leaf .olean"
            );
        }

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_diagnostic_records_split_positions_and_keep_plain_output() {
        let records = module_diagnostic_records(
            "M",
            Some("compiled"),
            &[
                serde_json::json!({"level": "warning", "message": "A/B.lean:3:14: unused `y`\nnote"}),
                serde_json::json!({"level": "error", "message": "A/B.lean:4:0:"}),
                serde_json::json!({"level": "info", "message": "hello: 1:2"}),
                serde_json::json!({"level": "trace", "message": "A/B.lean:1:0: t"}),
            ],
        );
        assert_eq!(
            records,
            vec![
                serde_json::json!({"module": "M", "origin": "compiled", "severity": "warning",
                    "file": "A/B.lean", "line": 3, "column": 14, "message": "unused `y`\nnote"}),
                serde_json::json!({"module": "M", "origin": "compiled", "severity": "error",
                    "file": "A/B.lean", "line": 4, "column": 0, "message": ""}),
                serde_json::json!({"module": "M", "origin": "compiled", "severity": "info",
                    "file": null, "line": null, "column": null, "message": "hello: 1:2"}),
            ]
        );
    }

    /// A module's messages are cached outputs of its action: a cold compile, an up-to-date reuse,
    /// a CAS restore and a whole-target `module_full` build print the same Lake log and write the
    /// same diagnostics report (only `origin` differs).
    #[test]
    fn test_lean_diagnostics_persisted_in_lake_trace_and_cas_restore() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("trace_diagnostics_cas");
        let proj_dir = dir.join("proj");
        fs::create_dir_all(proj_dir.join("WarnLib"))?;
        fs::write(
            proj_dir.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"warn_proj\"\ndefaultTargets = [\"WarnLib\"]\n[[lean_lib]]\nname = \"WarnLib\"\nglobs = [\"WarnLib.+\"]\n",
        )?;
        fs::write(
            proj_dir.join("WarnLib/Mod.lean"),
            "namespace WarnLib\ntheorem unused_var_thm (x y : Nat) : x = x := rfl\nend WarnLib\n#check Nat.succ\n",
        )?;
        let report_path = dir.join("diagnostics.jsonl");
        let mut store = TurboStore::open(Some(&dir.join("store")))?;
        // Builds `targets` and returns the report's records, checking and removing `origin`.
        let mut build = |targets: &[&str], origins: &[serde_json::Value]| -> Result<Vec<serde_json::Value>> {
            crate::lake_build::run_build_command_with_diagnostics(
                &mut store,
                false,
                targets.iter().map(|t| t.to_string()).collect(),
                proj_dir.clone(),
                "trusted".to_string(),
                1,
                false,
                Some(&report_path),
            )?;
            fs::read_to_string(&report_path)?
                .lines()
                .map(|l| {
                    let mut v: serde_json::Value = serde_json::from_str(l)?;
                    assert!(origins.contains(&v["origin"]), "record origin: {l}");
                    v.as_object_mut().expect("record object").remove("origin");
                    Ok(v)
                })
                .collect()
        };

        let cold = build(&["WarnLib"], &["compiled".into()])?;
        assert!(
            cold.iter().any(|r| r["module"] == "WarnLib.Mod"
                && r["severity"] == "warning"
                && r["file"] == "WarnLib/Mod.lean"
                && r["line"] == 2
                && r["message"].as_str().is_some_and(|m| m.contains("`y`"))),
            "cold build must report the unused-variable warning with its position: {cold:?}"
        );
        assert!(
            cold.iter().any(|r| r["severity"] == "info"
                && r["file"] == "WarnLib/Mod.lean"
                && r["line"] == 4
                && r["message"].as_str().is_some_and(|m| m.starts_with("Nat.succ"))),
            "cold build must report the #check output as its own positioned info: {cold:?}"
        );

        let trace_path = proj_dir.join(".lake/build/lib/lean/WarnLib/Mod.trace");
        let trace_val: serde_json::Value = serde_json::from_slice(&fs::read(&trace_path)?)?;
        let log_arr = trace_val["log"].as_array().expect("trace log array");
        assert!(
            log_arr.iter().any(|entry| {
                entry["level"] == "warning"
                    && entry["message"]
                        .as_str()
                        .is_some_and(|m| m.starts_with("WarnLib/Mod.lean:") && m.contains("`y`"))
            }),
            "cold build must populate Lake .trace log with workspace-relative warning: {:?}",
            log_arr
        );
        let rendered = format_lake_trace_log_stdout(log_arr);
        assert!(
            rendered.starts_with("warning: WarnLib/Mod.lean:"),
            "formatted stdout must match Lake warning prefix: {rendered:?}"
        );

        // An unchanged rebuild reuses the module or takes it from the CAS.
        assert_eq!(
            build(&["WarnLib"], &["reused".into(), "cached".into()])?,
            cold,
            "unchanged rebuild"
        );

        fs::remove_dir_all(proj_dir.join(".lake/build"))?;
        assert_eq!(build(&["WarnLib"], &["cached".into()])?, cold, "CAS restore");
        let trace_val_cas: serde_json::Value = serde_json::from_slice(&fs::read(&trace_path)?)?;
        assert_eq!(
            trace_val_cas["log"], trace_val["log"],
            "CAS restore must preserve .trace log warnings"
        );

        fs::remove_dir_all(proj_dir.join(".lake/build"))?;
        assert_eq!(build(&[], &[serde_json::Value::Null])?, cold, "whole-target build");

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_lean_exe_target_links_binary_and_restores_from_module_full_cas() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("lean_exe_link_cas");
        let proj_dir = dir.join("proj");
        fs::create_dir_all(proj_dir.join("App"))?;
        fs::write(
            proj_dir.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"app_proj\"\nbinDir = \"custom_bin\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n[[lean_exe]]\nname = \"my-cli\"\nexeName = \"my-cli-bin\"\nroot = \"App.Main\"\n",
        )?;
        fs::write(
            proj_dir.join("App/Helper.lean"),
            "namespace App\ndef msg : String := \"hello-exe-cas\"\nend App\n",
        )?;
        fs::write(
            proj_dir.join("App/Main.lean"),
            "import App.Helper\ndef main : IO Unit := IO.println App.msg\n",
        )?;

        let cfg = resolve_project_config_with_trust(&proj_dir, false)?;
        let dag_exe = build_module_dag_with_trust(&cfg, &["my-cli".to_string()], false)?;
        assert!(
            dag_exe.nodes.get("App.Helper").expect("App.Helper").needs_c,
            "transitive dependency of lean_exe must set needs_c = true"
        );

        let mut store = TurboStore::open(Some(&dir.join("store")))?;
        let untrusted_err = crate::lake_build::run_build_command(
            &mut store,
            false,
            vec!["my-cli:exe".to_string()],
            proj_dir.clone(),
            "untrusted".to_string(),
            1,
            true,
        )
        .expect_err("untrusted :exe target must fail closed");
        assert!(untrusted_err
            .to_string()
            .contains("Unsupported target facet `:exe`"));

        crate::lake_build::run_build_command(
            &mut store,
            false,
            vec!["my-cli".to_string()],
            proj_dir.clone(),
            "trusted".to_string(),
            1,
            true,
        )?;
        let bin_path = proj_dir.join(".lake/build/custom_bin/my-cli-bin");
        assert!(
            bin_path.is_file(),
            "linked executable must exist at custom binDir/exeName: {}",
            bin_path.display()
        );
        let out1 = std::process::Command::new(&bin_path).output()?;
        assert!(out1.status.success());
        assert_eq!(
            String::from_utf8_lossy(&out1.stdout).trim(),
            "hello-exe-cas"
        );

        fs::remove_dir_all(proj_dir.join(".lake/build"))?;
        assert!(!bin_path.exists());
        crate::lake_build::run_build_command(
            &mut store,
            false,
            vec!["my-cli".to_string()],
            proj_dir.clone(),
            "trusted".to_string(),
            1,
            true,
        )?;
        assert!(
            bin_path.is_file(),
            "module_full CAS hit must materialize executable at {}",
            bin_path.display()
        );
        let out2 = std::process::Command::new(&bin_path).output()?;
        assert!(out2.status.success());
        assert_eq!(
            String::from_utf8_lossy(&out2.stdout).trim(),
            "hello-exe-cas"
        );

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_audited_store_shortcut_skips_redundant_audit_and_invalidates_on_policy_change(
    ) -> Result<()> {
        let _env_guard = native_build_env_guard();
        let _jobs = ScopedEnvVar::set("TURBO_LEAN_JOBS", "2");
        let dir = make_temp_test_dir("audited_store_shortcut");
        let proj_dir = dir.join("proj");
        fs::create_dir_all(proj_dir.join("FastAud"))?;
        fs::write(
            proj_dir.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"fastaud\"\ndefaultTargets = [\"FastAud\"]\n[[lean_lib]]\nname = \"FastAud\"\nglobs = [\"FastAud.+\"]\n",
        )?;
        fs::write(
            proj_dir.join("FastAud/A.lean"),
            "theorem thm_a : True := trivial\n",
        )?;
        fs::write(
            proj_dir.join("FastAud/B.lean"),
            "import FastAud.A\ntheorem thm_b : True := thm_a\n",
        )?;

        let mut store = TurboStore::open(Some(&dir.join("store")))?;
        // Cold build: compiles A and B, runs `--audit-modules`, and records HMAC-authenticated
        // `kernel_audited_oleans_auth` rows in `store`.
        let trace1 = ScopedSchedulerTrace::start(None);
        let rep1 = build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        let ev1 = trace1.take_events();
        assert_eq!(rep1.modules_compiled, 2);
        assert!(
            ev1.iter().any(|e| e.kind == "audit_subprocess_start"),
            "cold build must execute Zygote `--audit-modules` subprocess"
        );

        // Second build after wiping `.lake/build`: CAS restores A and B, and the authenticated
        // `kernel_audited_oleans_auth` fast path skips spawning `--audit-modules` subprocesses.
        fs::remove_dir_all(proj_dir.join(".lake/build"))?;
        let trace2 = ScopedSchedulerTrace::start(None);
        let rep2 = build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        let ev2 = trace2.take_events();
        assert_eq!(rep2.modules_cached, 2);
        assert!(
            !ev2.iter().any(|e| e.kind == "audit_subprocess_start"),
            "CAS restore with valid `kernel_audited_oleans_auth` MAC must skip `--audit-modules` subprocess, got: {ev2:?}"
        );

        // Changing `TURBO_LEAN_ALLOWED_CSIMP` mutates `policy_digest` without changing the module
        // CAS key, invalidating `kernel_audited_oleans_auth` and forcing `--audit-modules` to run.
        fs::remove_dir_all(proj_dir.join(".lake/build"))?;
        let _csimp = ScopedEnvVar::set("TURBO_LEAN_ALLOWED_CSIMP", "FastAud.custom_csimp");
        let trace3 = ScopedSchedulerTrace::start(None);
        let rep3 = build_project_modules_native(
            &mut store,
            &proj_dir,
            &[],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        let ev3 = trace3.take_events();
        assert_eq!(rep3.modules_cached, 2);
        assert!(
            ev3.iter().any(|e| e.kind == "audit_subprocess_start"),
            "policy_digest change must invalidate `kernel_audited_oleans_auth` shortcut and re-audit"
        );

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_fast_local_build_soundness_isolation_and_audit_upgrade() -> Result<()> {
        let _guard = native_build_env_guard();
        let dir = make_temp_test_dir("fast_local_soundness");
        let proj_dir = dir.join("proj");
        fs::create_dir_all(proj_dir.join("FastLoc"))?;
        fs::write(proj_dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"fastloc\"\ndefaultTargets = [\"FastLoc\"]\n[[lean_lib]]\nname = \"FastLoc\"\nglobs = [\"FastLoc.+\"]\n",
        )?;
        fs::write(proj_dir.join("FastLoc/A.lean"), "theorem thm_a : True := trivial\n")?;
        fs::write(
            proj_dir.join("FastLoc/B.lean"),
            "import FastLoc.A\ntheorem thm_b : True := thm_a\n",
        )?;

        let mut store = TurboStore::open(Some(&dir.join("store")))?;
        let run_b = |s: &mut TurboStore, seed_shards: bool, audit: bool| {
            crate::lake_build::run_build_command_with_diagnostics_and_audit(
                s,
                true,
                vec![],
                proj_dir.clone(),
                "trusted".to_string(),
                1,
                seed_shards,
                None,
                audit,
            )
        };
        let count_sql = |s: &TurboStore, sql: &str| -> i64 {
            s.conn.query_row(sql, [], |r| r.get(0)).expect("count query")
        };

        // 0. `--seed-shards` and custom `--trust-domain` without `--audit` must fail closed.
        let seed_err = run_b(&mut store, true, false)
            .expect_err("`--seed-shards` without `--audit` must be rejected");
        assert!(format!("{seed_err:#}").contains("--audit"), "{seed_err:#}");
        let custom_td_err = crate::lake_build::run_build_command_with_diagnostics_and_audit(
            &mut store, true, vec![], proj_dir.clone(), "custom_team".to_string(), 1, false, None, false,
        ).expect_err("custom `--trust-domain` without `--audit` must be rejected");
        assert!(format!("{custom_td_err:#}").contains("--audit"), "{custom_td_err:#}");

        // 1. Default fast-local build (`audit = false`): skips `--audit-modules`, writes ZERO
        //    HMAC stamps, and writes ZERO `"trusted"` CAS actions.
        let t1 = ScopedSchedulerTrace::start(None);
        run_b(&mut store, false, false)?;
        assert!(!t1.take_events().iter().any(|e| e.kind == "audit_subprocess_start"));
        assert_eq!(count_sql(&store, "SELECT COUNT(*) FROM kernel_replayed_oleans_auth"), 0);
        assert_eq!(count_sql(&store, "SELECT COUNT(*) FROM kernel_audited_oleans_auth"), 0);
        assert_eq!(count_sql(&store, "SELECT COUNT(*) FROM actions WHERE trust_domain = 'trusted'"), 0);
        assert!(count_sql(&store, "SELECT COUNT(*) FROM actions WHERE trust_domain = 'local_unaudited'") > 0);

        // 2. Warm clean-worktree fast-local build restores from `local_unaudited` CAS with
        //    ZERO `--audit-modules` subprocesses and ZERO trusted stamps.
        fs::remove_dir_all(proj_dir.join(".lake/build"))?;
        let t2 = ScopedSchedulerTrace::start(None);
        run_b(&mut store, false, false)?;
        assert!(!t2.take_events().iter().any(|e| e.kind == "audit_subprocess_start"));
        assert_eq!(count_sql(&store, "SELECT COUNT(*) FROM kernel_audited_oleans_auth"), 0);
        assert_eq!(count_sql(&store, "SELECT COUNT(*) FROM actions WHERE trust_domain = 'trusted'"), 0);

        // 3. Running `build --audit` right after fast-local on the SAME store MUST execute
        //    full `--audit-modules` kernel replay and mint HMAC stamps + trusted CAS.
        let t3 = ScopedSchedulerTrace::start(None);
        run_b(&mut store, false, true)?;
        assert!(t3.take_events().iter().any(|e| e.kind == "audit_subprocess_start"));
        assert!(count_sql(&store, "SELECT COUNT(*) FROM kernel_audited_oleans_auth") > 0);
        let trusted_rows =
            count_sql(&store, "SELECT COUNT(*) FROM actions WHERE trust_domain = 'trusted'");
        assert!(trusted_rows > 0);

        // 3b. Clean-worktree fast-local `build` reuses `trusted` CAS without downgrading rows.
        store
            .conn
            .execute("DELETE FROM actions WHERE trust_domain = 'local_unaudited'", [])?;
        fs::remove_dir_all(proj_dir.join(".lake/build"))?;
        let rep_from_trusted = build_project_modules_native_with_audit(
            &mut store,
            &proj_dir,
            &[],
            "local_unaudited",
            1,
            false,
            true,
            None,
            false,
        )?;
        assert_eq!(rep_from_trusted.modules_compiled, 0, "{rep_from_trusted:?}");
        assert_eq!(rep_from_trusted.modules_cached, 2, "{rep_from_trusted:?}");
        assert_eq!(
            count_sql(&store, "SELECT COUNT(*) FROM actions WHERE trust_domain = 'trusted'"),
            trusted_rows
        );

        // 4. Tampered `.olean` left on disk after fast-local build is rejected by `build --audit`
        //    (when worktree is read-only / preserve-lake, `build --audit` fails closed instead of
        //    accepting the unaudited artifact).
        let b_olean = proj_dir.join(".lake/build/lib/lean/FastLoc/B.olean");
        let orig_b_olean = fs::read(&b_olean)?;
        fs::write(&b_olean, b"FORGED_OLEAN_BYTES")?;
        {
            let _no_link = ScopedEnvVar::set("TURBO_LEAN_NO_WORKTREE_LINK", "1");
            let forged_err = run_b(&mut store, false, true)
                .expect_err("`build --audit` must reject tampered `.olean` on disk");
            assert!(
                !format!("{forged_err:#}").is_empty(),
                "expected non-empty rejection error"
            );
        }
        fs::write(&b_olean, orig_b_olean)?;

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_hygiene_negative_control_modules_build_uncached_without_stamps_or_leakage() -> Result<()>
    {
        let _guard = native_build_env_guard();
        let _neg = ScopedEnvVar::set(
            crate::splitter::HYGIENE_NEGATIVE_CONTROL_MODULES_ENV,
            "NegCtrl.*,NegRunner",
        );
        let dir = make_temp_test_dir("hygiene_neg_controls");
        let proj = dir.join("proj");
        fs::create_dir_all(proj.join("NegCtrl"))?;
        fs::create_dir_all(proj.join("App"))?;
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"negproj\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n[[lean_lib]]\nname = \"NegCtrl\"\nglobs = [\"NegCtrl.+\", \"NegRunner\"]\n",
        )?;
        fs::write(proj.join("App/Clean.lean"), "theorem ok : True := trivial\n")?;
        fs::write(
            proj.join("NegCtrl/Bad.lean"),
            "axiom badAx : False\nset_option warn.sorry false in\ntheorem s : False := by sorry\n",
        )?;
        fs::write(
            proj.join("NegRunner.lean"),
            "import NegCtrl.Bad\nimport App.Clean\ntheorem r : True := ok\n",
        )?;

        let mut store = TurboStore::open(Some(&dir.join("store")))?;
        let rep = build_project_modules_native(
            &mut store,
            &proj,
            &["NegCtrl".to_string()],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        assert_eq!(rep.modules_compiled, 3, "{rep:?}");
        assert!(
            rep.modules_outside_publication_gate
                .contains(&"NegCtrl.Bad".to_string()),
            "{rep:?}"
        );
        assert!(
            !proj.join(".lake/build/lib/lean/NegCtrl/Bad.trace").exists()
                && !proj.join(".lake/build/lib/lean/NegRunner.trace").exists(),
            "negative-control modules must emit no Lake sidecars"
        );
        let cached_actions: i64 = store
            .conn
            .query_row("SELECT COUNT(*) FROM actions WHERE kind = 'module_unit'", [], |r| {
                r.get(0)
            })?;
        assert_eq!(cached_actions, 1, "only App.Clean may enter CAS");
        let neg_audits: i64 = store.conn.query_row(
            "SELECT COUNT(*) FROM kernel_audited_oleans_auth WHERE module_name LIKE 'Neg%'",
            [],
            |r| r.get(0),
        )?;
        assert_eq!(neg_audits, 0, "negative-control modules must mint 0 audit stamps");

        // Any non-listed module importing a negative-control module fails closed at DAG time.
        fs::write(
            proj.join("App/Clean.lean"),
            "import NegCtrl.Bad\ntheorem ok : True := trivial\n",
        )?;
        let cfg = resolve_project_config(&proj)?;
        let err = build_module_dag_with_trust(&cfg, &["App".to_string()], false)
            .expect_err("normal module importing negative control must be rejected");
        assert!(
            format!("{err:#}").contains("negative_control_modules"),
            "{err:#}"
        );

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_git_pinned_extern_lib_dep_mixed_manifest_stays_fresh_for_check() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("git_extern_lib_mixed_manifest");
        let dep_origin = dir.join("dep_origin");
        let proj = dir.join("proj");
        let dep = proj.join(".lake/packages/dep_sys");
        fs::create_dir_all(dep_origin.join("DepSys"))?;
        fs::create_dir_all(dep_origin.join("c"))?;
        fs::create_dir_all(proj.join("App"))?;
        let tc = "leanprover/lean4:v4.36.0\n";
        fs::write(dep_origin.join("lean-toolchain"), tc)?;
        fs::write(proj.join("lean-toolchain"), tc)?;
        fs::write(
            dep_origin.join("c/shim.c"),
            "int dep_sys_shim_val(void) { return 42; }\n",
        )?;
        fs::write(
            dep_origin.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\nopen System (FilePath)\npackage «dep_sys»\ntarget shim_o pkg : FilePath := do\n  let oFile := pkg.buildDir / \"c\" / \"shim.o\"\n  let srcJob ← inputTextFile <| pkg.dir / \"c\" / \"shim.c\"\n  buildO oFile srcJob #[] #[\"-O2\", \"-fPIC\"] \"cc\"\nextern_lib libdep_sys_shim pkg := do\n  let o ← shim_o.fetch\n  buildStaticLib (pkg.staticLibDir / nameToStaticLib \"dep_sys_shim\") #[o]\n@[default_target]\nlean_lib «DepSys» where\n  roots := #[`DepSys]\n  precompileModules := false\n",
        )?;
        fs::write(
            dep_origin.join("DepSys/Pure.lean"),
            "def pureVal : Nat := 7\n",
        )?;
        fs::write(
            dep_origin.join("DepSys/Ffi.lean"),
            "import DepSys.Pure\ndef ffiHelper : Nat := pureVal + 1\n",
        )?;
        fs::write(
            dep_origin.join("DepSys.lean"),
            "import DepSys.Pure\nimport DepSys.Ffi\n",
        )?;
        let git_bin = std::env::var_os("TURBO_LEAN_GIT")
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from("git"));
        for args in [
            vec!["init"],
            vec!["config", "user.email", "t@e.com"],
            vec!["config", "user.name", "T"],
            vec!["add", "."],
            vec!["commit", "-m", "init"],
        ] {
            let st = Command::new(&git_bin)
                .args(&args)
                .current_dir(&dep_origin)
                .status()?;
            anyhow::ensure!(st.success(), "git init dep_origin failed on {args:?}");
        }
        let rev_out = Command::new(&git_bin)
            .args(["rev-parse", "HEAD"])
            .current_dir(&dep_origin)
            .output()?;
        anyhow::ensure!(rev_out.status.success());
        let rev = String::from_utf8(rev_out.stdout)?.trim().to_string();
        fs::create_dir_all(dep.parent().unwrap())?;
        let clone_st = Command::new(&git_bin)
            .args(["clone", "--quiet"])
            .arg(&dep_origin)
            .arg(&dep)
            .status()?;
        anyhow::ensure!(clone_st.success(), "git clone dep_origin failed");
        fs::write(
            proj.join("lakefile.lean"),
            format!(
                "import Lake\nopen Lake DSL\npackage «app»\nrequire «dep_sys» from git {:?} @ {:?}\n@[default_target]\nlean_lib «App» where\n  globs := #[.submodules `App]\n@[default_target]\nlean_exe «app-exe» where\n  root := `App.Exe\n  supportInterpreter := false\n",
                dep_origin.to_string_lossy(),
                rev
            ),
        )?;
        fs::write(
            proj.join("lake-manifest.json"),
            serde_json::json!({
                "version": "1.1.0",
                "packagesDir": ".lake/packages",
                "packages": [{
                    "type": "git",
                    "scope": "",
                    "name": "dep_sys",
                    "manifestFile": "lake-manifest.json",
                    "rev": rev,
                    "inherited": false,
                    "configFile": "lakefile.lean",
                    "inputRev": rev,
                    "url": dep_origin.to_string_lossy()
                }]
            })
            .to_string(),
        )?;
        fs::write(
            proj.join("App/SpecMod.lean"),
            "import DepSys.Pure\ntheorem spec_ok : pureVal = 7 := rfl\n",
        )?;
        fs::write(
            proj.join("App/Exe.lean"),
            "import DepSys.Ffi\ndef main : IO Unit := IO.println s!\"{ffiHelper}\"\n",
        )?;

        fs::write(
            proj.join("App/TopMod.lean"),
            "import App.SpecMod\ntheorem top_ok : pureVal = 7 := spec_ok\n",
        )?;

        let cfg = resolve_project_config(&proj)?;
        let lake_bin = cfg.lean_bin.parent().expect("lean bin parent").join("lake");
        let lake_st = Command::new(&lake_bin)
            .arg("build")
            .current_dir(&proj)
            .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
            .status()?;
        anyhow::ensure!(lake_st.success(), "initial stock lake build failed");

        let mut store = TurboStore::open(Some(&dir.join("store")))?;
        // Force `DepSys.Ffi` (needed for C link by `app-exe`) to be compiled into `dep_sys`'s
        // `.turbo_verified_sources.json` while `DepSys.Pure` remains a stock Lake prebuilt artifact,
        // and leave a `.c` file on disk for `App.SpecMod` before stock `lake build +App.SpecMod`.
        let _ = fs::remove_file(dep.join(".lake/build/ir/DepSys/Ffi.c"));
        build_project_modules_native(&mut store, &proj, &[], "trusted", 2, false, true, None)?;
        assert!(dep
            .join(".lake/build/.turbo_verified_sources.json")
            .is_file());

        // Stage and publish the no-`:c` action outputs (`App.SpecMod.trace` has `"outputs": null`),
        // then emit `:c` so `.lake/build/ir/App/SpecMod.c` (+ `.c.hash`) exist on disk, then
        // materialize the cached no-`:c` outputs back into the worktree and verify directory `check`.
        let (staged_no_c, staged_reg_blobs) =
            crate::lake_build::stage_lake_build_outputs(&store, &proj)?;
        store.publish_ingested_worktree_action(
            None,
            "test_no_c_action_key",
            &cfg.lean_githash,
            "module_full",
            &proj,
            "app",
            &staged_reg_blobs,
            &staged_no_c,
            1,
            "trusted",
            2,
            None,
            None,
        )?;
        build_project_modules_native(
            &mut store,
            &proj,
            &["App:c".to_string()],
            "trusted",
            2,
            false,
            true,
            None,
        )?;
        assert!(proj.join(".lake/build/ir/App/SpecMod.c").is_file());
        store.materialize_into_worktree(&proj, "app", &staged_no_c)?;
        assert!(!proj.join(".lake/build/ir/App/SpecMod.c").exists());
        assert!(!proj.join(".lake/build/ir/App/SpecMod.c.hash").exists());

        let chk = crate::check::evaluate_check_command_value(
            &mut store,
            proj.join("App/SpecMod.lean"),
            Some("spec_ok".to_string()),
            proj.clone(),
        )?;
        assert_eq!(chk["status"], "theorem_verified");
        let dir_chk = crate::check::evaluate_check_command_value(
            &mut store,
            proj.join("App"),
            None,
            proj.clone(),
        )?;
        assert_eq!(dir_chk["status"], "file_verified");

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn test_dep_manifest_stat_fingerprint_is_age_gated_against_subsecond_rewrite() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("dep_stat_fp_age_gate");
        let proj_dir = dir.join("proj");
        let dep_dir = proj_dir.join(".lake/packages/dep_pkg");
        fs::create_dir_all(dep_dir.join("DepPkg")).unwrap();
        fs::create_dir_all(proj_dir.join("App")).unwrap();
        for d in [&proj_dir, &dep_dir] {
            fs::write(d.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        }
        fs::write(
            dep_dir.join("lakefile.toml"),
            "name = \"dep_pkg\"\n[[lean_lib]]\nname = \"DepPkg\"\nglobs = [\"DepPkg.+\"]\n",
        )
        .unwrap();
        fs::write(dep_dir.join("DepPkg/A.lean"), "def depA : Nat := 11\n").unwrap();
        fs::write(
            proj_dir.join("lake-manifest.json"),
            r#"{"version": "1.2.0", "packagesDir": ".lake/packages", "packages": [{"type": "path", "name": "dep_pkg", "dir": ".lake/packages/dep_pkg", "configFile": "lakefile.toml", "inherited": false}], "name": "app_pkg", "lakeDir": ".lake", "fixedToolchain": false}"#,
        )
        .unwrap();
        fs::write(
            proj_dir.join("lakefile.toml"),
            "name = \"app_pkg\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n",
        )
        .unwrap();
        fs::write(
            proj_dir.join("App/Main.lean"),
            "import DepPkg.A\ndef appMain : Nat := depA\n",
        )
        .unwrap();
        let mut store = TurboStore::open(Some(&dir.join(".turbo_store")))?;
        let canon = proj_dir.canonicalize()?;
        let cfg = resolve_project_config(&canon)?;
        // Compile the auditor before writing A.olean so a cold start cannot age it past the window.
        let env = crate::zygote::build_auditor_bootstrap_env(&cfg);
        crate::zygote::ensure_zygote_binary(&store, &cfg.lean_bin, &env)?;
        crate::zygote::digest_test_hooks::set_forced_ts_granularity_shared_ns(Some(100_000_000));
        let run = (|| -> Result<()> {
            build_project_modules_native(
                &mut store,
                &proj_dir,
                &[],
                "trusted-internal",
                1,
                false,
                true,
                None,
            )?;
            let dep_manifest_path = dep_dir.join(".lake/build/.turbo_verified_sources.json");
            let m0: VerifiedDepManifest = serde_json::from_slice(&fs::read(&dep_manifest_path)?)?;
            let e0 = &m0.modules["DepPkg/A.lean"];
            assert!(
                e0.artifact_stat_fingerprint.is_empty(),
                "freshly written dep `.olean` inside STAT_TRUST_WINDOW_NS must not persist stat fingerprint, got `{}`",
                e0.artifact_stat_fingerprint
            );
            let orig_dig = e0.olean_artifact_digest.clone();
            let dep_olean = dep_dir.join(".lake/build/lib/lean/DepPkg/A.olean");
            let clean_bytes = fs::read(&dep_olean)?;
            let mut tampered = clean_bytes.clone();
            let last = tampered.len() - 1;
            tampered[last] ^= 0x5a;
            let rewrite_in_place = |bytes: &[u8]| -> std::io::Result<()> {
                use std::io::Write;
                let mut f = fs::OpenOptions::new().write(true).open(&dep_olean)?;
                f.write_all(bytes)?;
                f.flush()
            };
            rewrite_in_place(&tampered)?;
            let memo = DepImportMemo::default();
            assert!(
                !import_pin_current(
                    &cfg,
                    &memo,
                    "DepPkg.A",
                    Some(ImportPinSpec {
                        full_pin: &orig_dig,
                        tier_pin: None,
                    }),
                ),
                "in-place sub-window dep `.olean` mutation must invalidate `import_pin_current`"
            );
            rewrite_in_place(&clean_bytes)?;
            hydrate_project_traces(&canon)?;
            let m_young: VerifiedDepManifest =
                serde_json::from_slice(&fs::read(&dep_manifest_path)?)?;
            assert!(
                m_young.modules["DepPkg/A.lean"]
                    .artifact_stat_fingerprint
                    .is_empty(),
                "`hydrate_project_traces` must also omit stat fingerprint while artifact is younger than STAT_TRUST_WINDOW_NS"
            );
            std::thread::sleep(std::time::Duration::from_millis(2200));
            hydrate_project_traces(&canon)?;
            let m_aged: VerifiedDepManifest =
                serde_json::from_slice(&fs::read(&dep_manifest_path)?)?;
            assert!(
                !m_aged.modules["DepPkg/A.lean"]
                    .artifact_stat_fingerprint
                    .is_empty(),
                "once dep `.olean` is older than STAT_TRUST_WINDOW_NS, `hydrate_project_traces` must record trusted stat fingerprint"
            );
            Ok(())
        })();
        crate::zygote::digest_test_hooks::clear();
        let _ = fs::remove_dir_all(&dir);
        run
    }

    #[test]
    fn test_native_scheduler_audit_authority_gated_on_ancestor_and_live_digest_acceptance(
    ) -> Result<()> {
        let _env_guard = native_build_env_guard();
        let _jobs = ScopedEnvVar::set("TURBO_LEAN_JOBS", "2");
        let _batch = ScopedEnvVar::set("TURBO_LEAN_AUDIT_BATCH_SIZE", "4");
        let dir = make_temp_test_dir("sched_audit_authority_gate");

        // Case 1: `Base` has a stale `sorryAx` `.olean` matching a tampered `.trace`, while `Child`
        // has a clean `.olean` whose `.trace` matches that `sorryAx` `Base`. Both enter the warm
        // audit batch together; `Base` fails `sorryAx` audit while `Child` passes its own slice,
        // `Base` falls back to clean compilation, and `Child` is invalidated & recompiled against
        // the new `Base`. The rejected `Child` warm candidate (`in_degree > 0`) MUST NEVER be
        // recorded in `TurboStore` as audited or replayed!
        let proj1 = dir.join("proj_anc");
        fs::create_dir_all(proj1.join("Anc"))?;
        fs::write(proj1.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            proj1.join("lakefile.toml"),
            "name = \"ancgate\"\ndefaultTargets = [\"Anc\"]\n[[lean_lib]]\nname = \"Anc\"\nglobs = [\"Anc.+\"]\n",
        )?;
        let sorry_base = "theorem anc_thm : True := by sorry\n";
        let clean_base = "theorem anc_thm : True := trivial\n";
        fs::write(proj1.join("Anc/Base.lean"), sorry_base)?;
        fs::write(
            proj1.join("Anc/Child.lean"),
            "import Anc.Base\ntheorem child_thm : True := anc_thm\n",
        )?;
        let out = Command::new("lake")
            .args(["build", "Anc.Base", "Anc.Child"])
            .env("LEAN_NUM_THREADS", "2")
            .current_dir(&proj1)
            .output()?;
        anyhow::ensure!(
            out.status.success(),
            "lake build failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let stale_base_bytes = fs::read(proj1.join(".lake/build/lib/lean/Anc/Base.olean"))?;
        let stale_child_bytes = fs::read(proj1.join(".lake/build/lib/lean/Anc/Child.olean"))?;

        fs::write(proj1.join("Anc/Base.lean"), clean_base)?;
        let base_trace = proj1.join(".lake/build/lib/lean/Anc/Base.trace");
        let old_h = format!("{:016x}", lake_hash_text(sorry_base));
        let new_h = format!("{:016x}", lake_hash_text(clean_base));
        let patched = fs::read_to_string(&base_trace)?.replace(&old_h, &new_h);
        let mut tv: serde_json::Value = serde_json::from_str(&patched)?;
        tv["depHash"] =
            serde_json::Value::String(format!("{:016x}", lake_input_hash(&tv["inputs"])?));
        fs::write(&base_trace, serde_json::to_vec(&tv)?)?;

        let mut store1 = TurboStore::open(Some(&dir.join("store_anc")))?;
        let rep1 = build_project_modules_native(
            &mut store1,
            &proj1,
            &[],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        assert_eq!(
            rep1.compiled_modules,
            vec!["Anc.Base".to_string(), "Anc.Child".to_string()],
            "both Anc.Base and Anc.Child must be compiled cleanly after warm Base fails audit"
        );
        let cfg1 = resolve_project_config(&proj1)?;
        let (lp1, _) = build_lean_search_path(&cfg1, true);
        // Restore the stale `Base` + `Child` `.olean`s into an inspection copy and verify neither
        // holds audited or replayed authority in `store1`.
        fs::write(
            proj1.join(".lake/build/lib/lean/Anc/Base.olean"),
            &stale_base_bytes,
        )?;
        fs::write(
            proj1.join(".lake/build/lib/lean/Anc/Child.olean"),
            &stale_child_bytes,
        )?;
        let mut lookup1 = ReplayLookupBatchCache::new(&store1, &cfg1, &lp1);
        assert!(
            !lookup1.is_audited_in_store(
                &store1,
                &cfg1,
                &lp1,
                "Anc.Child",
                &proj1.join(".lake/build/lib/lean/Anc/Child.olean")
            ),
            "unaccepted warm Child (`in_degree > 0` whose ancestor failed audit) must NEVER receive audited authority"
        );
        assert!(
            !lookup1.is_replayed_in_store(
                &store1,
                &cfg1,
                &lp1,
                &proj1.join(".lake/build/lib/lean/Anc/Child.olean")
            ),
            "unaccepted warm Child (`in_degree > 0` whose ancestor failed audit) must NEVER receive replayed authority"
        );

        // Case 2: Swap live `.olean` on disk to `sorryAx` during `sched_audit_after_chunk` in
        // `build_project_modules_native`. The build MUST fail closed (`post_audit_dig != dig`) and
        // MUST NOT record authority in `TurboStore`.
        let proj2 = dir.join("proj_swap");
        fs::create_dir_all(proj2.join("Sw"))?;
        fs::write(proj2.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            proj2.join("lakefile.toml"),
            "name = \"swsched\"\ndefaultTargets = [\"Sw\"]\n[[lean_lib]]\nname = \"Sw\"\nroots = [\"Sw.Leaf\"]\n",
        )?;
        fs::write(
            proj2.join("Sw/Leaf.lean"),
            "theorem sw_thm : 1 = 2 := by sorry\n",
        )?;
        let out_bad = Command::new("lake")
            .args(["build", "Sw.Leaf"])
            .env("LEAN_NUM_THREADS", "2")
            .current_dir(&proj2)
            .output()?;
        anyhow::ensure!(out_bad.status.success(), "lake build sorry Sw.Leaf failed");
        let sorry_leaf_bytes = fs::read(proj2.join(".lake/build/lib/lean/Sw/Leaf.olean"))?;
        let _ = fs::remove_dir_all(proj2.join(".lake/build"));
        fs::write(
            proj2.join("Sw/Leaf.lean"),
            "theorem sw_thm : True := trivial\n",
        )?;

        let swap_target = proj2.join(".lake/build/lib/lean/Sw/Leaf.olean");
        let bad_copy = sorry_leaf_bytes.clone();
        let swap_hook: std::sync::Arc<NativeSchedulerTestHook> =
            std::sync::Arc::new(move |kind: &str, mods: &[String]| {
                if kind == "audit_subprocess_end"
                    && mods.iter().any(|m| m == "Sw.Leaf")
                    && swap_target.is_file()
                {
                    let _ = fs::write(&swap_target, &bad_copy);
                }
            });
        let mut store2 = TurboStore::open(Some(&dir.join("store_swap")))?;
        let _trace2 = ScopedSchedulerTrace::start(Some(swap_hook));
        let build_res =
            build_project_modules_native(&mut store2, &proj2, &[], "trusted", 1, false, true, None);
        let err2 = build_res
            .expect_err("live `.olean` swap during native scheduler audit must fail closed");
        assert!(
            err2.to_string()
                .contains("mutated during `.olean` kernel audit"),
            "expected artifact mutation error, got: {err2:#}"
        );
        let cfg2 = resolve_project_config(&proj2)?;
        let (lp2, _) = build_lean_search_path(&cfg2, true);
        fs::create_dir_all(proj2.join(".lake/build/lib/lean/Sw"))?;
        fs::write(
            proj2.join(".lake/build/lib/lean/Sw/Leaf.olean"),
            &sorry_leaf_bytes,
        )?;
        let mut lookup2 = ReplayLookupBatchCache::new(&store2, &cfg2, &lp2);
        assert!(
            !lookup2.is_audited_in_store(
                &store2,
                &cfg2,
                &lp2,
                "Sw.Leaf",
                &proj2.join(".lake/build/lib/lean/Sw/Leaf.olean")
            ),
            "swapped sorryAx Leaf.olean must never receive audited authority"
        );

        crate::zygote::purge_snapshot_dir(&dir);
        Ok(())
    }

    #[test]
    fn test_record_verified_dep_source_preserves_manifest_when_workspace_lake_inputs_present(
    ) -> Result<()> {
        let dir = std::env::temp_dir().join(format!(
            "turbo_rec_ver_src_ws_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&dir);
        let proj = dir.join("proj");
        fs::create_dir_all(proj.join("Pkg"))?;
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(proj.join("spec.json"), "{\"v\":1}\n")?;
        fs::write(
            proj.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage recws\ninput_file specFile where\n  path := \"spec.json\"\n@[default_target]\nlean_lib Pkg where\n  roots := #[`Pkg.Mod]\n  needs := #[specFile]\n",
        )?;
        fs::write(
            proj.join("Pkg/Mod.lean"),
            "def pkgVal : Nat := 42\ntheorem pkg_thm : pkgVal = 42 := rfl\n",
        )?;
        let mut store = TurboStore::open(Some(&dir.join("store")))?;
        build_project_modules_native(&mut store, &proj, &[], "trusted", 1, false, true, None)?;
        let manifest_path = proj.join(".lake/build/.turbo_verified_sources.json");
        assert!(
            manifest_path.is_file(),
            "native build must write .turbo_verified_sources.json"
        );
        let cfg = resolve_project_config(&proj)?;
        let expected_ws_inputs = workspace_lake_inputs_digest(&cfg)?;
        assert!(
            !expected_ws_inputs.is_empty(),
            "workspace_lake_inputs_digest must be non-empty when input_file is declared"
        );
        let dag = build_module_dag(&cfg, &[])?;
        let node = dag.nodes.get("Pkg.Mod").expect("Pkg.Mod node");
        let art_dig = compute_olean_artifact_set_digest(&node.olean_path)?;
        let mut olean_digs = HashMap::new();
        olean_digs.insert("Pkg.Mod".to_string(), art_dig.clone());
        let mut tier_digs = HashMap::new();
        tier_digs.insert(
            "Pkg.Mod".to_string(),
            compute_module_artifact_tier_digests_with_policy(&node.olean_path, false)?,
        );
        record_verified_dep_source(&cfg, &dag, node, &art_dig, true, &olean_digs, &tier_digs);
        assert!(
            manifest_path.is_file(),
            "record_verified_dep_source must preserve .turbo_verified_sources.json rather than deleting it"
        );
        let parsed: serde_json::Value = serde_json::from_slice(&fs::read(&manifest_path)?)?;
        assert_eq!(
            parsed["lake_inputs_digest"].as_str(),
            Some(expected_ws_inputs.as_str()),
            "manifest must retain non-empty lake_inputs_digest: {parsed}"
        );
        assert_eq!(
            parsed["modules"]["Pkg/Mod.lean"]["lake_inputs_digest"].as_str(),
            Some(expected_ws_inputs.as_str()),
            "module entry must retain non-empty lake_inputs_digest: {parsed}"
        );
        crate::zygote::purge_snapshot_dir(&dir);
        Ok(())
    }

    #[test]
    fn test_scheduler_fast_store_hit_rejects_live_olean_swap_and_recompiles() -> Result<()> {
        let dir = std::env::temp_dir().join(format!(
            "turbo_sched_fast_store_swap_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&dir);
        let proj = dir.join("proj");
        fs::create_dir_all(proj.join("Fs"))?;
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"fsstore\"\ndefaultTargets = [\"Fs\"]\n[[lean_lib]]\nname = \"Fs\"\nroots = [\"Fs.Mod\"]\n",
        )?;
        fs::write(
            proj.join("Fs/Mod.lean"),
            "theorem fs_ok : 1 = 2 := by sorry\n",
        )?;
        let bad_out = Command::new("lake")
            .args(["build", "Fs.Mod"])
            .env("LEAN_NUM_THREADS", "2")
            .current_dir(&proj)
            .output()?;
        anyhow::ensure!(bad_out.status.success(), "lake build sorry Fs.Mod failed");
        let sorry_bytes = fs::read(proj.join(".lake/build/lib/lean/Fs/Mod.olean"))?;

        let _ = fs::remove_dir_all(proj.join(".lake/build"));
        fs::write(proj.join("Fs/Mod.lean"), "theorem fs_ok : 1 = 1 := rfl\n")?;
        let clean_out = Command::new("lake")
            .args(["build", "Fs.Mod"])
            .env("LEAN_NUM_THREADS", "2")
            .current_dir(&proj)
            .output()?;
        anyhow::ensure!(clean_out.status.success(), "lake build clean Fs.Mod failed");
        let mut store = TurboStore::open(Some(&dir.join("store")))?;
        {
            // Seed audited authority for the clean Lake-built `.olean` in `store` WITHOUT
            // writing a `build_module` CAS action entry, so `build_project_modules_native` takes
            // the `WarmAdopted` + `audit_fast_store_hit` path!
            let cfg0 = resolve_project_config(&proj)?;
            let (lp0, _) = build_lean_search_path(&cfg0, true);
            crate::zygote::audit_compiled_modules_with_zygote(
                &store,
                &cfg0,
                &["Fs.Mod".to_string()],
                &lp0,
                &[],
                false,
            )?;
        }

        // Overwrite `Mod.olean` with `sorry_bytes` AFTER `WarmAdopted` records the clean digest
        // (`warm_adopted` scheduler trace event) — before `audit_fast_store_hit` inspects `store`.
        // The scheduler must reject the swapped `.olean`, fall back to clean compilation, and
        // never grant authority to `sorry_bytes`!
        let target_olean = proj.join(".lake/build/lib/lean/Fs/Mod.olean");
        let bad_copy = sorry_bytes.clone();
        let hook: std::sync::Arc<NativeSchedulerTestHook> =
            std::sync::Arc::new(move |kind: &str, mods: &[String]| {
                if kind == "warm_adopted" && mods.iter().any(|m| m == "Fs.Mod") {
                    let _ = fs::write(&target_olean, &bad_copy);
                }
            });
        let _trace = ScopedSchedulerTrace::start(Some(hook));
        let rep2 =
            build_project_modules_native(&mut store, &proj, &[], "trusted", 1, false, true, None)?;
        assert_eq!(
            rep2.compiled_modules,
            vec!["Fs.Mod".to_string()],
            "swapped warm .olean must fail audit/fast-store check and recompile cleanly"
        );
        let cfg = resolve_project_config(&proj)?;
        let (lp, _) = build_lean_search_path(&cfg, true);
        fs::write(proj.join(".lake/build/lib/lean/Fs/Mod.olean"), &sorry_bytes)?;
        let mut lookup = ReplayLookupBatchCache::new(&store, &cfg, &lp);
        assert!(
            !lookup.is_audited_in_store(
                &store,
                &cfg,
                &lp,
                "Fs.Mod",
                &proj.join(".lake/build/lib/lean/Fs/Mod.olean")
            ),
            "swapped sorry Fs/Mod.olean must never receive audited authority"
        );
        crate::zygote::purge_snapshot_dir(&dir);
        Ok(())
    }

    struct RestoreEnv(&'static str, Option<String>);
    impl RestoreEnv {
        fn new(name: &'static str) -> Self {
            Self(name, std::env::var(name).ok())
        }
    }
    impl Drop for RestoreEnv {
        fn drop(&mut self) {
            match &self.1 {
                Some(v) => std::env::set_var(self.0, v),
                None => std::env::remove_var(self.0),
            }
        }
    }

    /// A one-module `Cm` project with `Cm.Leaf` built and `Cm/Top.lean` importing it.
    fn make_import_cone_project(dir: &Path) -> Result<PathBuf> {
        let proj = dir.join("proj");
        fs::create_dir_all(proj.join("Cm"))?;
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"cm\"\ndefaultTargets = [\"Cm\"]\n[[lean_lib]]\nname = \"Cm\"\nroots = [\"Cm.Leaf\"]\n",
        )?;
        fs::write(proj.join("Cm/Leaf.lean"), "def leafVal : Nat := 1\n")?;
        fs::write(proj.join("Cm/Top.lean"), "import Cm.Leaf\ndef topVal : Nat := leafVal\n")?;
        let out = Command::new("lake")
            .args(["build", "Cm"])
            .env("LEAN_NUM_THREADS", "2")
            .current_dir(&proj)
            .output()?;
        anyhow::ensure!(out.status.success(), "lake build Cm failed");
        Ok(proj)
    }

    fn seeded_import_cone(dir: &Path) -> Result<(TurboStore, ProjectConfig, String, PathBuf)> {
        let proj = make_import_cone_project(dir)?;

        let store = TurboStore::open(Some(&dir.join("store")))?;
        let cfg = resolve_project_config(&proj)?;
        let (lp, _) = build_lean_search_path(&cfg, false);
        // Any authority row creates the store's verified replay HMAC key.
        store.record_kernel_replayed_olean(
            "seed",
            "seed",
            crate::zygote::ZYGOTE_REPLAY_VERSION,
            &cfg.lean_githash,
            "seed",
            &project_disallowed_replay_store_roots(&cfg),
        )?;
        Ok((store, cfg, lp, proj.join(".lake/build/lib/lean/Cm/Leaf.olean")))
    }

    #[test]
    fn import_cone_digest_rejects_extra_root_shadowing_replay_path() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("import_cone_shadow");
        let (store, cfg, lp, leaf) = seeded_import_cone(&dir)?;
        let extra = dir.join("extra/Cm/Leaf.olean");
        fs::create_dir_all(extra.parent().unwrap())?;
        fs::copy(&leaf, &extra)?;
        let mut batch = ReplayLookupBatchCache::new(&store, &cfg, &lp);
        let matching = [("Cm.Leaf".to_string(), leaf, false)];
        assert!(batch.import_cone_digest(&cfg, &[], &matching, &[]).is_some());
        // Cone discovery saw a byte-identical file outside replay_lp.
        let shadowed = [("Cm.Leaf".to_string(), extra.clone(), false)];
        assert!(batch.import_cone_digest(&cfg, &[], &shadowed, &[]).is_none());
        let tc = [("Cm.Leaf".to_string(), extra)];
        assert!(batch.import_cone_digest(&cfg, &[], &[], &tc).is_none());
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// The verified-import-cone digest that lets `ensure_imported_oleans_replayed` skip its
    /// per-module authority lookups is a pure function of the cone, and any input of those
    /// lookups changes it: a dependency `.olean` byte, the kernel policy (`[host_effects] trust`
    /// list, csimp allowlist), the toolchain, the axiom allowlist, the audit classification, the
    /// search dirs, the resolved `.olean` path, and the toolchain modules of the cone. Its row is
    /// only accepted under the replay HMAC key that recorded it.
    #[test]
    fn import_cone_marker_invalidates_on_olean_trust_and_toolchain_change() -> Result<()> {
        if Command::new("lean").arg("--version").output().is_err()
            || Command::new("lake").arg("--version").output().is_err()
        {
            return Ok(());
        }
        let _env_guard = native_build_env_guard();
        let _restore_trust = RestoreEnv::new(crate::splitter::TRUSTED_HOST_EFFECTS_ENV);
        let _restore_csimp = RestoreEnv::new("TURBO_LEAN_ALLOWED_CSIMP");
        let set_trust = |v: &str| std::env::set_var(crate::splitter::TRUSTED_HOST_EFFECTS_ENV, v);
        set_trust("");
        std::env::remove_var("TURBO_LEAN_ALLOWED_CSIMP");
        let dir = make_temp_test_dir("import_cone_marker");
        let (store, cfg, lp, leaf) = seeded_import_cone(&dir)?;
        let cone = vec![("Cm.Leaf".to_string(), leaf.clone(), false)];
        let tc = vec![(
            "Init".to_string(),
            cfg.toolchain_lib_lean.join("Init.olean"),
        )];
        let axioms = crate::splitter::allowed_axioms();
        let digest_on = |cfg: &ProjectConfig,
                         lp: &str,
                         axioms: &[String],
                         cone: &[(String, PathBuf, bool)],
                         tc: &[(String, PathBuf)]| {
            ReplayLookupBatchCache::new(&store, cfg, lp)
                .import_cone_digest(cfg, axioms, cone, tc)
                .map(|(_, d)| d)
        };
        let digest = |cfg: &ProjectConfig,
                      axioms: &[String],
                      cone: &[(String, PathBuf, bool)],
                      tc: &[(String, PathBuf)]| digest_on(cfg, &lp, axioms, cone, tc);
        let (key, base) = ReplayLookupBatchCache::new(&store, &cfg, &lp)
            .import_cone_digest(&cfg, &axioms, &cone, &tc)
            .expect("store grants replay authority");
        assert_eq!(digest(&cfg, &axioms, &cone, &tc).as_ref(), Some(&base));

        store.record_verified_import_cone(&key, &base, &cfg.lean_githash)?;
        assert!(store.has_verified_import_cone(&key, &base, &cfg.lean_githash));
        let mut rotated = key;
        rotated[0] ^= 1;
        assert!(!store.has_verified_import_cone(&rotated, &base, &cfg.lean_githash));
        assert!(!store.has_verified_import_cone(&key, &base, &"0".repeat(40)));

        let audited = vec![("Cm.Leaf".to_string(), leaf.clone(), true)];
        let audited_base = digest(&cfg, &axioms, &audited, &tc);
        assert!(audited_base.is_some());
        assert_ne!(audited_base.as_ref(), Some(&base));
        let mut more_axioms = axioms.clone();
        more_axioms.push("sorryAx".to_string());
        assert_ne!(digest(&cfg, &more_axioms, &cone, &tc).as_ref(), Some(&base));
        assert_ne!(digest(&cfg, &axioms, &cone, &[]).as_ref(), Some(&base));

        let mut other_toolchain = cfg.clone();
        other_toolchain.lean_githash = "0".repeat(40);
        assert_ne!(
            digest(&other_toolchain, &axioms, &cone, &tc).as_ref(),
            Some(&base)
        );

        // Search dirs: a shadowing directory ahead of the project's changes module resolution.
        let shadow = dir.join("shadow");
        fs::create_dir_all(shadow.join("Cm"))?;
        fs::copy(&leaf, shadow.join("Cm/Leaf.olean"))?;
        let _ = fs::copy(leaf.with_extension("ilean"), shadow.join("Cm/Leaf.ilean"));
        let shadow_lp = std::env::join_paths(
            std::iter::once(shadow.clone()).chain(std::env::split_paths(&lp)),
        )?
        .to_string_lossy()
        .into_owned();
        let shadowed = digest_on(&cfg, &shadow_lp, &axioms, &cone, &tc);
        assert!(shadowed.is_none());
        // Same module name resolved to a different (byte-identical, non-root) `.olean` path.
        let moved = vec![("Cm.Leaf".to_string(), shadow.join("Cm/Leaf.olean"), false)];
        let resolved = digest_on(&cfg, &shadow_lp, &axioms, &moved, &tc);
        assert!(resolved.is_some());
        assert_ne!(resolved.as_ref(), Some(&base));

        set_trust("Cm.*");
        assert_ne!(digest(&cfg, &axioms, &cone, &tc).as_ref(), Some(&base));
        set_trust("");
        assert_eq!(digest(&cfg, &axioms, &cone, &tc).as_ref(), Some(&base));

        // Audit policy digest: a csimp allowlist entry changes the policy both digests bind.
        std::env::set_var("TURBO_LEAN_ALLOWED_CSIMP", "Cm.Leaf.leafVal");
        assert_ne!(digest(&cfg, &axioms, &audited, &tc), audited_base);
        assert_ne!(digest(&cfg, &axioms, &cone, &tc).as_ref(), Some(&base));
        std::env::remove_var("TURBO_LEAN_ALLOWED_CSIMP");
        assert_eq!(digest(&cfg, &axioms, &audited, &tc), audited_base);

        std::thread::sleep(std::time::Duration::from_millis(20));
        let mut bytes = fs::read(&leaf)?;
        let last = bytes.len() - 1;
        bytes[last] ^= 1;
        fs::write(&leaf, &bytes)?;
        assert_ne!(digest(&cfg, &axioms, &cone, &tc).as_ref(), Some(&base));
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// End to end through `ensure_imported_oleans_replayed`: the cone row is written only once
    /// every lookup hits (never after a replay), a hit returns without the per-module lookups,
    /// clearing the authority rows by schema migration or database reset clears the cone row
    /// with them, and a flipped dependency `.olean` byte never reuses it.
    #[test]
    fn verified_import_cone_row_follows_authority_rows_end_to_end() -> Result<()> {
        if Command::new("lean").arg("--version").output().is_err()
            || Command::new("lake").arg("--version").output().is_err()
        {
            return Ok(());
        }
        let _env_guard = native_build_env_guard();
        let _bwrap_guard = BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = make_temp_test_dir("import_cone_e2e");
        let proj = make_import_cone_project(&dir)?;
        let top = proj.join("Cm/Top.lean");
        let store_dir = dir.join("store");
        let cone_rows = |store: &TurboStore| -> i64 {
            store
                .conn
                .query_row("SELECT COUNT(*) FROM verified_import_cones", [], |r| r.get(0))
                .unwrap_or(0)
        };
        let clear_auth_rows = |store: &TurboStore| -> Result<()> {
            store.conn.execute_batch(
                "DELETE FROM kernel_replayed_oleans_auth; DELETE FROM kernel_audited_oleans_auth;",
            )?;
            Ok(())
        };

        let store = TurboStore::open(Some(&store_dir))?;
        let replayed = ensure_imported_oleans_replayed(&store, &proj, &[top.clone()])?;
        assert!(replayed >= 1, "fresh store must replay `Cm.Leaf`, got {replayed}");
        assert_eq!(cone_rows(&store), 0, "no cone row after a replay");
        assert_eq!(ensure_imported_oleans_replayed(&store, &proj, &[top.clone()])?, 0);
        assert_eq!(cone_rows(&store), 1, "all lookups hit: cone row recorded");
        // A hit answers from the cone row alone: with the authority rows gone it still skips. No
        // code path deletes authority rows on its own (only migration and `state.db` deletion,
        // both covered below), so raw SQL stands in to show that the lookups are skipped.
        clear_auth_rows(&store)?;
        assert_eq!(ensure_imported_oleans_replayed(&store, &proj, &[top.clone()])?, 0);

        // Schema migration clears the cone row with the authority rows.
        store.conn.execute_batch("PRAGMA user_version = 7;")?;
        drop(store);
        let store = TurboStore::open(Some(&store_dir))?;
        assert_eq!(cone_rows(&store), 0, "migration must clear cone rows");
        assert!(ensure_imported_oleans_replayed(&store, &proj, &[top.clone()])? >= 1);
        assert_eq!(ensure_imported_oleans_replayed(&store, &proj, &[top.clone()])?, 0);
        assert_eq!(cone_rows(&store), 1);

        // Deleting `state.db` (the replay key file survives) loses the cone row too.
        drop(store);
        for f in ["state.db", "state.db-wal", "state.db-shm"] {
            let _ = fs::remove_file(store_dir.join(f));
        }
        let store = TurboStore::open(Some(&store_dir))?;
        assert_eq!(cone_rows(&store), 0, "database reset must clear cone rows");
        assert!(ensure_imported_oleans_replayed(&store, &proj, &[top.clone()])? >= 1);
        assert_eq!(ensure_imported_oleans_replayed(&store, &proj, &[top.clone()])?, 0);
        assert_eq!(cone_rows(&store), 1);

        // A flipped dependency `.olean` byte must replay (or fail closed), never hit.
        std::thread::sleep(std::time::Duration::from_millis(20));
        let leaf = proj.join(".lake/build/lib/lean/Cm/Leaf.olean");
        let mut bytes = fs::read(&leaf)?;
        let last = bytes.len() - 1;
        bytes[last] ^= 1;
        fs::write(&leaf, &bytes)?;
        let flipped = ensure_imported_oleans_replayed(&store, &proj, &[top.clone()]);
        assert!(
            !matches!(flipped, Ok(0)),
            "flipped `.olean` must not reuse the cone row: {flipped:?}"
        );
        assert_eq!(cone_rows(&store), 1, "no cone row for the flipped cone");
        crate::zygote::purge_snapshot_dir(&dir);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn replay_lookup_batch_cache_revalidates_mutated_transitive_dependency_and_shadowing(
    ) -> Result<()> {
        if Command::new("lean").arg("--version").output().is_err()
            || Command::new("lake").arg("--version").output().is_err()
        {
            return Ok(());
        }
        let _env_guard = native_build_env_guard();
        let _bwrap_guard = BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = std::env::temp_dir().join(format!(
            "turbo_replay_batch_dep_reval_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&dir);
        let proj = dir.join("proj");
        let extra = dir.join("extra_lib");
        fs::create_dir_all(proj.join("Rb"))?;
        fs::create_dir_all(&extra)?;
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"rbbatch\"\ndefaultTargets = [\"Rb\"]\n[[lean_lib]]\nname = \"Rb\"\nroots = [\"Leaf\", \"Rb.Mid\", \"Rb.Top\", \"Rb.Parent\"]\n",
        )?;
        fs::write(proj.join("Leaf.lean"), "def leafVal : Nat := 1\n")?;
        fs::write(
            proj.join("Rb/Mid.lean"),
            "import Leaf\ndef midVal : Nat := leafVal\n",
        )?;
        fs::write(
            proj.join("Rb/Top.lean"),
            "import Rb.Mid\ntheorem top_ok : midVal = 1 := rfl\n",
        )?;
        fs::write(
            proj.join("Rb/Parent.lean"),
            "import Rb.Mid\ntheorem parent_ok : midVal = 1 := rfl\n",
        )?;
        let out1 = Command::new("lake")
            .args(["build", "Rb"])
            .env("LEAN_NUM_THREADS", "2")
            .current_dir(&proj)
            .output()?;
        anyhow::ensure!(out1.status.success(), "lake build Rb v1 failed");

        let store = TurboStore::open(Some(&dir.join("store")))?;
        let cfg = resolve_project_config(&proj)?;
        let (base_lp, _) = build_lean_search_path(&cfg, true);
        let lp = format!("{}:{base_lp}", extra.display());
        crate::zygote::audit_compiled_modules_with_zygote(
            &store,
            &cfg,
            &[
                "Leaf".to_string(),
                "Rb.Mid".to_string(),
                "Rb.Top".to_string(),
                "Rb.Parent".to_string(),
            ],
            &lp,
            &[],
            false,
        )?;
        let leaf_olean = proj.join(".lake/build/lib/lean/Leaf.olean");
        let mid_olean = proj.join(".lake/build/lib/lean/Rb/Mid.olean");
        let top_olean = proj.join(".lake/build/lib/lean/Rb/Top.olean");
        let parent_olean = proj.join(".lake/build/lib/lean/Rb/Parent.olean");
        let leaf_v1 = fs::read(&leaf_olean)?;
        let top_v1 = fs::read(&top_olean)?;
        let mid_v1 = fs::read(&mid_olean)?;
        let parent_v1 = fs::read(&parent_olean)?;

        // Seed `lookup` with `Mid` and `Top` (leaving `Parent` unseen so traversing `Parent`
        // enters DFS without top-level `invalidate_memo()`!).
        let mut lookup = ReplayLookupBatchCache::new(&store, &cfg, &lp);
        assert!(lookup.is_audited_in_store(&store, &cfg, &lp, "Rb.Mid", &mid_olean));
        assert!(lookup.is_audited_in_store(&store, &cfg, &lp, "Rb.Top", &top_olean));
        let fast_auth = lookup
            .verify_audited_in_store_authority(
                &store,
                &cfg,
                "Rb.Top",
                &top_olean,
                true,
                "dig-v1".to_string(),
            )
            .expect("fast-store authority snapshot");
        assert!(lookup.verify_fast_store_authority(&fast_auth));

        // Rebuild `Leaf` with a changed definition while restoring `Mid`, `Top`, and `Parent`
        // `.olean` bytes untouched on disk.
        fs::write(proj.join("Leaf.lean"), "def leafVal : Nat := 2\n")?;
        let out2 = Command::new("lake")
            .args(["build", "Leaf"])
            .env("LEAN_NUM_THREADS", "2")
            .current_dir(&proj)
            .output()?;
        anyhow::ensure!(out2.status.success(), "lake build Leaf v2 failed");
        let leaf_v2 = fs::read(&leaf_olean)?;
        fs::write(&mid_olean, &mid_v1)?;
        fs::write(&top_olean, &top_v1)?;
        fs::write(&parent_olean, &parent_v1)?;

        // First query previously-unseen `Rb.Parent`: DFS refreshes `Rb.Mid`'s closure internally
        // without calling `invalidate_memo()`. A subsequent query on `Rb.Mid` MUST NOT reuse
        // `Rb.Mid`'s stale pre-refresh `env_memo` generation!
        assert!(
            !lookup.is_audited_in_store(&store, &cfg, &lp, "Rb.Parent", &parent_olean),
            "unseen parent Rb.Parent must reject stale transitive Leaf"
        );
        assert!(
            !lookup.is_audited_in_store(&store, &cfg, &lp, "Rb.Mid", &mid_olean),
            "child Rb.Mid refreshed during unseen parent DFS must not reuse stale env_memo"
        );
        assert!(
            !lookup.is_audited_in_store(&store, &cfg, &lp, "Rb.Top", &top_olean),
            "mutated transitive dependency Leaf must invalidate memoized Rb.Top audit lookup"
        );
        assert!(
            !lookup.verify_fast_store_authority(&fast_auth),
            "mutated transitive dependency Leaf must invalidate FastStore authority"
        );

        // Restore v1 `Leaf.olean`, re-populate memo, then place v2 `Leaf.olean` in higher-precedence
        // search-path directory `extra` without touching `proj/.lake/build/lib/lean/Leaf.olean`.
        fs::write(&leaf_olean, &leaf_v1)?;
        assert!(lookup.is_audited_in_store(&store, &cfg, &lp, "Rb.Top", &top_olean));
        let fast_auth_v1 = lookup
            .verify_audited_in_store_authority(
                &store,
                &cfg,
                "Rb.Top",
                &top_olean,
                true,
                "dig-v1".to_string(),
            )
            .expect("fast-store authority v1");
        fs::write(extra.join("Leaf.olean"), &leaf_v2)?;
        assert_eq!(
            lookup.resolve_module_olean("Leaf"),
            Some(extra.join("Leaf.olean")),
            "resolve_module_olean must observe newly created shadowing file along LEAN_PATH"
        );
        assert!(
            !lookup.is_audited_in_store(&store, &cfg, &lp, "Rb.Top", &top_olean),
            "shadowing transitive dependency along LEAN_PATH must invalidate memoized audit lookup"
        );
        assert!(
            !lookup.verify_fast_store_authority(&fast_auth_v1),
            "shadowing transitive dependency along LEAN_PATH must invalidate FastStore authority"
        );

        // Remove `extra/Leaf.olean`, re-populate memo & authority for `Rb.Top` (which imports `Rb.Mid`),
        // then create an empty higher-precedence package directory `extra/Rb/` (without `Mid.olean`).
        // Lean's `findOLean` selects `extra` as the package root for `Rb.*` and fails to resolve `Rb.Mid`,
        // so both `resolve_module_olean("Rb.Mid")`, `is_audited_in_store`, and `verify_fast_store_authority`
        // MUST reject the cached authority!
        fs::remove_file(extra.join("Leaf.olean"))?;
        assert!(lookup.is_audited_in_store(&store, &cfg, &lp, "Rb.Top", &top_olean));
        let fast_auth_pkg = lookup
            .verify_audited_in_store_authority(
                &store,
                &cfg,
                "Rb.Top",
                &top_olean,
                true,
                "dig-v1".to_string(),
            )
            .expect("fast-store authority before package-directory shadowing");
        fs::create_dir_all(extra.join("Rb"))?;
        assert_eq!(
            lookup.resolve_module_olean("Rb.Mid"),
            None,
            "empty higher-precedence package directory `extra/Rb/` must shadow `Rb.Mid` per Lean findOLean"
        );
        assert!(
            !lookup.is_audited_in_store(&store, &cfg, &lp, "Rb.Top", &top_olean),
            "package-directory shadowing of `Rb/` without `Mid.olean` must invalidate memoized audit lookup"
        );
        assert!(
            !lookup.verify_fast_store_authority(&fast_auth_pkg),
            "package-directory shadowing of `Rb/` without `Mid.olean` must invalidate FastStore authority"
        );

        crate::zygote::purge_snapshot_dir(&dir);
        Ok(())
    }

    #[test]
    fn test_proofwidgets_style_dep_lakefile_and_inputless_leantar_trace_verified() -> Result<()> {
        let dir = std::env::temp_dir().join(format!(
            "turbo_pw_leantar_trace_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        let root = dir.as_path();
        fs::write(root.join("lean-toolchain"), "leanprover/lean4:v4.31.0\n")?;
        fs::write(
            root.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage app where\n@[default_target]\nlean_lib App where\n",
        )?;
        fs::write(
            root.join("App.lean"),
            "prelude\nimport PwDep\nimport ProofWidgets\ndef x : Nat := pwVal + pwHelper\n",
        )?;

        let pw_dir = root.join(".lake/packages/proofwidgets");
        fs::create_dir_all(pw_dir.join("widget/js"))?;
        fs::write(pw_dir.join("widget/js/hello.tsx"), "export default {}\n")?;
        fs::write(
            pw_dir.join("lakefile.lean"),
            "import Lake\nopen Lake DSL System\npackage ProofWidgets where\n  preferReleaseBuild := true\ndef widgetDir : FilePath := \"widget\"\ninput_dir widgetJsAllTs where\n  path := widgetDir / \"js\"\n  filter := .extension <| .mem #[\"ts\", \"tsx\"]\ntarget widgetJsAll pkg : Unit := do\n  return .nil\ntarget widgetJsAllDev pkg : Unit := do\n  return .nil\n@[default_target]\nlean_lib ProofWidgets where\n  needs := #[widgetJsAll]\n",
        )?;
        fs::write(
            pw_dir.join("ProofWidgets.lean"),
            "prelude\nunsafe def pwFast : Nat := 1\n@[implemented_by pwFast]\ndef pwHelper : Nat := 1\n",
        )?;

        let dep_dir = root.join(".lake/packages/pwdep");
        fs::create_dir_all(&dep_dir)?;
        fs::write(dep_dir.join(".gitignore"), "/.lake/\n")?;
        fs::write(
            dep_dir.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage PwDep where\n@[default_target]\nlean_lib PwDep where\n",
        )?;
        let dep_src = "prelude\ndef pwVal : Nat := 42\n";
        fs::write(dep_dir.join("PwDep.lean"), dep_src)?;

        let mut git_init_dep = crate::trusted_tools::git(root)?;
        assert!(git_init_dep
            .args(["init", "-q"])
            .arg(&dep_dir)
            .status()?
            .success());
        let mut git_add_dep = crate::trusted_tools::git(&dep_dir)?;
        assert!(git_add_dep
            .args(["-C"])
            .arg(&dep_dir)
            .args(["add", "."])
            .status()?
            .success());
        let mut git_commit_dep = crate::trusted_tools::git(&dep_dir)?;
        assert!(git_commit_dep
            .args([
                "-C",
                &dep_dir.to_string_lossy(),
                "-c",
                "user.name=t",
                "-c",
                "user.email=t@e",
                "-c",
                "commit.gpgsign=false",
                "commit",
                "-qm",
                "init",
            ])
            .status()?
            .success());
        let mut git_rev_dep = crate::trusted_tools::git(&dep_dir)?;
        let pwdep_rev = String::from_utf8(
            git_rev_dep
                .args(["-C"])
                .arg(&dep_dir)
                .args(["rev-parse", "HEAD"])
                .output()?
                .stdout,
        )?
        .trim()
        .to_string();

        let mut git_init = crate::trusted_tools::git(root)?;
        assert!(git_init
            .args(["init", "-q"])
            .arg(&pw_dir)
            .status()?
            .success());
        let mut git_add = crate::trusted_tools::git(&pw_dir)?;
        assert!(git_add
            .args(["-C"])
            .arg(&pw_dir)
            .args(["add", "."])
            .status()?
            .success());
        let mut git_commit = crate::trusted_tools::git(&pw_dir)?;
        assert!(git_commit
            .args([
                "-C",
                &pw_dir.to_string_lossy(),
                "-c",
                "user.name=t",
                "-c",
                "user.email=t@e",
                "-c",
                "commit.gpgsign=false",
                "commit",
                "-qm",
                "init",
            ])
            .status()?
            .success());
        let mut git_rev = crate::trusted_tools::git(&pw_dir)?;
        let pw_rev = String::from_utf8(
            git_rev
                .args(["-C"])
                .arg(&pw_dir)
                .args(["rev-parse", "HEAD"])
                .output()?
                .stdout,
        )?
        .trim()
        .to_string();

        fs::write(
            root.join("lake-manifest.json"),
            serde_json::to_string_pretty(&serde_json::json!({
                "version": "1.1.0",
                "packagesDir": ".lake/packages",
                "packages": [
                    {
                        "type": "git",
                        "name": "proofwidgets",
                        "rev": pw_rev,
                        "url": "https://example.invalid/ProofWidgets4",
                        "inherited": false,
                        "configFile": "lakefile.lean"
                    },
                    {
                        "type": "git",
                        "name": "pwdep",
                        "rev": pwdep_rev,
                        "url": "https://example.invalid/pwdep",
                        "inherited": false,
                        "configFile": "lakefile.lean"
                    }
                ]
            }))?,
        )?;

        let mut cfg = resolve_project_config_with_trust(root, false)?;
        let fake_githash = "0123456789abcdef0123456789abcdef01234567";
        cfg.lean_githash = fake_githash.to_string();
        cfg.lean_bin = PathBuf::from("/bin/true");
        cfg.toolchain_lib_lean = PathBuf::new();

        let pw_pkg = cfg
            .dep_pkgs
            .iter()
            .find(|p| p.name == "ProofWidgets")
            .expect("ProofWidgets parsed")
            .clone();
        assert_eq!(pw_pkg.base_name, "proofwidgets");
        assert_eq!(pw_pkg.inputs.len(), 1);
        assert_eq!(
            pw_pkg.custom_targets,
            vec!["widgetJsAll".to_string(), "widgetJsAllDev".to_string()]
        );
        assert_eq!(
            pw_pkg.libs[0].custom_target_needs,
            vec!["widgetJsAll".to_string()]
        );
        assert!(!workspace_lake_inputs_digest(&cfg)?.is_empty());

        let write_fake_leantar_artifacts = |olean_path: &Path, dep_h: u64| -> Result<()> {
            fs::create_dir_all(olean_path.parent().unwrap())?;
            let mut olean_bytes = vec![0u8; 88];
            olean_bytes[0..5].copy_from_slice(b"olean");
            olean_bytes[5] = 2;
            olean_bytes[6] = 1;
            olean_bytes[7..13].copy_from_slice(b"4.31.0");
            olean_bytes[40..80].copy_from_slice(fake_githash.as_bytes());
            fs::write(olean_path, &olean_bytes)?;
            let ilean_path = olean_path.with_extension("ilean");
            fs::write(&ilean_path, b"{}")?;
            let o_h = lake_hash_bytes(&olean_bytes);
            let i_h = lake_hash_bytes(b"{}");
            fs::write(
                PathBuf::from(format!("{}.hash", olean_path.display())),
                format!("{o_h:016x}"),
            )?;
            fs::write(
                PathBuf::from(format!("{}.hash", ilean_path.display())),
                format!("{i_h:016x}"),
            )?;
            let trace_json = serde_json::json!({
                "schemaVersion": "2025-09-10",
                "depHash": format!("{dep_h:016x}"),
                "outputs": {
                    "m": false,
                    "o": [format!("{o_h:016x}.olean")],
                    "i": format!("{i_h:016x}.ilean")
                }
            });
            fs::write(
                olean_path.with_extension("trace"),
                serde_json::to_vec(&trace_json)?,
            )?;
            Ok(())
        };

        let dep_spec = resolve_module_in_package(
            cfg.dep_pkgs.iter().find(|p| p.name == "PwDep").unwrap(),
            false,
            "PwDep",
        )
        .expect("PwDep spec");
        // Construct expected Lake trace inputs independently from Lake's documented schema
        // (`PwDep:deps` nested entry on v4.31.0, toolchain cap, source path hash, options, isModule, Module.name, Package.id?, Module.leanArgs)
        // rather than calling `compute_expected_lake_module_dep_hash` so parity is non-circular.
        let indep_inputs = serde_json::json!([
            [
                "PwDep:deps",
                [
                    [
                        "deps",
                        [
                            [
                                "pwdep/PwDep:extraDep",
                                [["@pwdep:extraDep", "00000000000006bb"]]
                            ],
                            ["imports", "00000000000006bb"]
                        ]
                    ],
                    [
                        "libs",
                        [
                            ["import dynlibs", "00000000000006bb"],
                            ["package external libraries", "00000000000006bb"],
                            ["module dynlibs", "00000000000006bb"],
                            ["module plugins", "00000000000006bb"]
                        ]
                    ]
                ]
            ],
            [
                format!("Lean 4.31.0, commit {fake_githash}"),
                format!("{:016x}", lake_hash_bytes(fake_githash.as_bytes()))
            ],
            [
                dep_spec.src_path.to_string_lossy(),
                format!("{:016x}", lake_hash_text(dep_src))
            ],
            ["options", "00000000000006bb"],
            [
                "isModule: false",
                format!("{:016x}", lake_mix_hash(LAKE_NIL_HASH, 13))
            ],
            [
                "Module.name: PwDep",
                format!("{:016x}", lake_hash_name("PwDep"))
            ],
            [
                "Package.id?: (some PwDep)",
                format!("{:016x}", lake_hash_pkg_id("PwDep"))
            ],
            ["Module.leanArgs: #[]", "00000000000006bb"]
        ]);
        let expected_dep_h = lake_input_hash(&indep_inputs)?;
        write_fake_leantar_artifacts(&spec_olean_path(&dep_spec), expected_dep_h)?;

        let mut cache = LakeClosureCache {
            ignore_mtime_skew: true,
            ..Default::default()
        };
        let mut visiting = HashSet::new();
        assert!(
            lake_closure_export_info(&cfg, &dep_spec, true, &mut cache, &mut visiting).is_some(),
            "inputless leantar .trace with exact depHash must verify"
        );

        // Tampering with source invalidates inputless depHash verification.
        fs::write(
            dep_dir.join("PwDep.lean"),
            "prelude\ndef pwVal : Nat := 99\n",
        )?;
        reset_lake_inputs_tag_memo();
        let mut cache2 = LakeClosureCache {
            ignore_mtime_skew: true,
            ..Default::default()
        };
        let mut visiting2 = HashSet::new();
        assert!(
            lake_closure_export_info(&cfg, &dep_spec, true, &mut cache2, &mut visiting2).is_none(),
            "tampered source must fail inputless leantar depHash check"
        );

        // ProofWidgets custom target `needs := #[widgetJsAll]` verifies at clean git rev and rejects both dirty non-.lean inputs and dirty .lean files.
        // Write artifacts into `.lake/build/` BEFORE committing would be wrong, so ensure `.lake/` is gitignored as in real ProofWidgets4.
        fs::write(pw_dir.join(".gitignore"), "/.lake/\n")?;
        let mut git_add_ig = crate::trusted_tools::git(&pw_dir)?;
        assert!(git_add_ig
            .args(["-C"])
            .arg(&pw_dir)
            .args(["add", ".gitignore"])
            .status()?
            .success());
        let mut git_commit_ig = crate::trusted_tools::git(&pw_dir)?;
        assert!(git_commit_ig
            .args([
                "-C",
                &pw_dir.to_string_lossy(),
                "-c",
                "user.name=t",
                "-c",
                "user.email=t@e",
                "-c",
                "commit.gpgsign=false",
                "commit",
                "-qm",
                "ignore .lake",
            ])
            .status()?
            .success());
        let mut git_rev2 = crate::trusted_tools::git(&pw_dir)?;
        let pw_rev2 = String::from_utf8(
            git_rev2
                .args(["-C"])
                .arg(&pw_dir)
                .args(["rev-parse", "HEAD"])
                .output()?
                .stdout,
        )?
        .trim()
        .to_string();
        cfg.manifest_packages
            .iter_mut()
            .find(|mp| mp.name == "proofwidgets")
            .unwrap()
            .rev = Some(pw_rev2.clone());
        fs::write(
            root.join("lake-manifest.json"),
            serde_json::to_string_pretty(&serde_json::json!({
                "version": "1.1.0",
                "packagesDir": ".lake/packages",
                "packages": [
                    {
                        "type": "git",
                        "name": "proofwidgets",
                        "rev": pw_rev2,
                        "url": "https://example.invalid/ProofWidgets4",
                        "inherited": false,
                        "configFile": "lakefile.lean"
                    },
                    {
                        "type": "git",
                        "name": "pwdep",
                        "rev": pwdep_rev,
                        "url": "https://example.invalid/pwdep",
                        "inherited": false,
                        "configFile": "lakefile.lean"
                    }
                ]
            }))?,
        )?;
        reset_lake_inputs_tag_memo();
        let pw_spec = resolve_module_in_package(&pw_pkg, false, "ProofWidgets").expect("PW spec");
        let pw_src = "prelude\nunsafe def pwFast : Nat := 1\n@[implemented_by pwFast]\ndef pwHelper : Nat := 1\n";
        let pw_olean = spec_olean_path(&pw_spec);
        write_fake_leantar_artifacts(&pw_olean, 0x123456789abcdef0)?;
        let mut cache3 = LakeClosureCache {
            ignore_mtime_skew: true,
            ..Default::default()
        };
        let mut visiting3 = HashSet::new();
        assert!(
            lake_closure_export_info(&cfg, &pw_spec, true, &mut cache3, &mut visiting3).is_some(),
            "clean git-pinned custom-target-needs package must verify"
        );
        // Lake-built `.trace` WITH `inputs` (where `ProofWidgets:extraDep` embeds custom target `widgetJsAll` hash)
        // must also verify cleanly on clean git-pinned packages and reuse prebuilt `.olean` in `build_module_dag`.
        let pw_o_h = fs::read_to_string(format!("{}.hash", pw_olean.display()))?;
        let pw_i_h = fs::read_to_string(format!(
            "{}.hash",
            pw_olean.with_extension("ilean").display()
        ))?;
        let pw_inputs = serde_json::json!([
            [
                "ProofWidgets:deps",
                [
                    [
                        "deps",
                        [
                            [
                                "proofwidgets/ProofWidgets:extraDep",
                                [
                                    ["@ProofWidgets:extraDep", "00000000000006bb"],
                                    ["proofwidgets/widgetJsAll", "fedcba9876543210"]
                                ]
                            ],
                            ["imports", "00000000000006bb"]
                        ]
                    ],
                    [
                        "libs",
                        [
                            ["import dynlibs", "00000000000006bb"],
                            ["package external libraries", "00000000000006bb"],
                            ["module dynlibs", "00000000000006bb"],
                            ["module plugins", "00000000000006bb"]
                        ]
                    ]
                ]
            ],
            [
                format!("Lean 4.31.0, commit {fake_githash}"),
                format!("{:016x}", lake_hash_bytes(fake_githash.as_bytes()))
            ],
            [
                pw_spec.src_path.to_string_lossy(),
                format!("{:016x}", lake_hash_text(pw_src))
            ],
            ["options", "00000000000006bb"],
            [
                "isModule: false",
                format!("{:016x}", lake_mix_hash(LAKE_NIL_HASH, 13))
            ],
            [
                "Module.name: ProofWidgets",
                format!("{:016x}", lake_hash_name("ProofWidgets"))
            ],
            [
                "Package.id?: (some ProofWidgets)",
                format!("{:016x}", lake_hash_pkg_id("ProofWidgets"))
            ],
            ["Module.leanArgs: #[]", "00000000000006bb"]
        ]);
        let pw_dep_h = lake_input_hash(&pw_inputs)?;
        fs::write(
            pw_olean.with_extension("trace"),
            serde_json::to_vec(&serde_json::json!({
                "schemaVersion": "2025-09-10",
                "depHash": format!("{pw_dep_h:016x}"),
                "inputs": pw_inputs,
                "outputs": {
                    "m": false,
                    "o": [format!("{}.olean", pw_o_h.trim())],
                    "i": format!("{}.ilean", pw_i_h.trim())
                }
            }))?,
        )?;
        let mut cache3_inputs = LakeClosureCache {
            ignore_mtime_skew: true,
            ..Default::default()
        };
        let mut visiting3_inputs = HashSet::new();
        assert!(
            lake_closure_export_info(
                &cfg,
                &pw_spec,
                true,
                &mut cache3_inputs,
                &mut visiting3_inputs,
            )
            .is_some(),
            "Lake-built inputs-bearing .trace for clean git-pinned custom-target-needs + @[implemented_by] package must verify"
        );
        fs::write(dep_dir.join("PwDep.lean"), dep_src)?;
        reset_lake_inputs_tag_memo();
        let dag = build_module_dag(&cfg, &[])?;
        assert!(dag.nodes.contains_key("App"));
        assert!(!dag.nodes.contains_key("ProofWidgets"));
        let app_node = &dag.nodes["App"];
        let mut app_deps: Vec<(String, String)> = app_node
            .external_olean_deps
            .iter()
            .map(|(m, p)| Ok((m.clone(), compute_olean_artifact_set_digest(p)?)))
            .collect::<Result<Vec<_>>>()?;
        app_deps.sort_by(|a, b| a.0.cmp(&b.0));
        assert_eq!(app_deps.len(), 2);
        assert!(!compute_module_cas_key(&cfg, app_node, &app_deps, false)?.is_empty());
        // Dirty tracked custom-target input (`widget/js/hello.tsx`) must fail closed even when `.lean` is untouched.
        fs::write(
            pw_dir.join("widget/js/hello.tsx"),
            "export default { pwned: true }\n",
        )?;
        reset_lake_inputs_tag_memo();
        let mut cache_tsx = LakeClosureCache {
            ignore_mtime_skew: true,
            ..Default::default()
        };
        let mut visiting_tsx = HashSet::new();
        assert!(
            lake_closure_export_info(&cfg, &pw_spec, true, &mut cache_tsx, &mut visiting_tsx)
                .is_none(),
            "dirty non-.lean tracked input in git-pinned custom-target-needs package must fail closed"
        );
        fs::write(pw_dir.join("widget/js/hello.tsx"), "export default {}\n")?;
        fs::write(
            pw_dir.join("ProofWidgets.lean"),
            "prelude\ndef pwHelper : Nat := 2\n",
        )?;
        reset_lake_inputs_tag_memo();
        let mut cache4 = LakeClosureCache {
            ignore_mtime_skew: true,
            ..Default::default()
        };
        let mut visiting4 = HashSet::new();
        assert!(
            lake_closure_export_info(&cfg, &pw_spec, true, &mut cache4, &mut visiting4).is_none(),
            "dirty source in git-pinned custom-target-needs package must fail closed"
        );

        crate::zygote::purge_snapshot_dir(&dir);
        Ok(())
    }

    #[test]
    fn test_non_root_dep_pkg_sorry_reference_emits_sidecars_while_root_pkg_rejects() -> Result<()> {
        let dir = std::env::temp_dir().join(format!(
            "turbo_dep_sorry_sidecars_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        let root = dir.as_path();
        fs::write(root.join("lean-toolchain"), "leanprover/lean4:v4.31.0\n")?;
        fs::write(
            root.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage app where\n@[default_target]\nlean_lib App where\n",
        )?;
        let root_sorry_src = "prelude\nimport SearchDep.Syntax\ntheorem badRoot : False := sorry\n";
        fs::write(root.join("App.lean"), root_sorry_src)?;

        let dep_dir = root.join(".lake/packages/searchdep");
        fs::create_dir_all(dep_dir.join("SearchDep"))?;
        fs::write(dep_dir.join(".gitignore"), "/.lake/\n")?;
        fs::write(
            dep_dir.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage SearchDep where\n@[default_target]\nlean_lib SearchDep where\n  globs := #[.submodules `SearchDep]\n",
        )?;
        // Mimics `LeanSearchClient.Syntax`: non-root git-pinned dependency mentioning `IO.getEnv`
        // (forcing native DAG compilation) and referencing `sorryAx` in helper/meta code.
        let dep_src = "prelude\ndef queryUrl : IO (Option String) := IO.getEnv \"LEANSEARCHCLIENT_URL\"\ndef mkFallbackRef : String := s!\"{``sorryAx}\"\n";
        fs::write(dep_dir.join("SearchDep/Syntax.lean"), dep_src)?;

        let mut git_init = crate::trusted_tools::git(root)?;
        assert!(git_init
            .args(["init", "-q"])
            .arg(&dep_dir)
            .status()?
            .success());
        let mut git_add = crate::trusted_tools::git(&dep_dir)?;
        assert!(git_add
            .args(["-C"])
            .arg(&dep_dir)
            .args(["add", "."])
            .status()?
            .success());
        let mut git_commit = crate::trusted_tools::git(&dep_dir)?;
        assert!(git_commit
            .args([
                "-C",
                &dep_dir.to_string_lossy(),
                "-c",
                "user.name=t",
                "-c",
                "user.email=t@e",
                "-c",
                "commit.gpgsign=false",
                "commit",
                "-qm",
                "init",
            ])
            .status()?
            .success());
        let mut git_rev = crate::trusted_tools::git(&dep_dir)?;
        let searchdep_rev = String::from_utf8(
            git_rev
                .args(["-C"])
                .arg(&dep_dir)
                .args(["rev-parse", "HEAD"])
                .output()?
                .stdout,
        )?
        .trim()
        .to_string();

        fs::write(
            root.join("lake-manifest.json"),
            serde_json::to_string_pretty(&serde_json::json!({
                "version": "1.1.0",
                "packagesDir": ".lake/packages",
                "packages": [{
                    "type": "git",
                    "name": "searchdep",
                    "rev": searchdep_rev,
                    "url": "https://example.invalid/searchdep",
                    "inherited": false,
                    "configFile": "lakefile.lean"
                }]
            }))?,
        )?;

        let mut cfg = resolve_project_config_with_trust(root, false)?;
        let fake_githash = "0123456789abcdef0123456789abcdef01234567";
        cfg.lean_githash = fake_githash.to_string();
        cfg.lean_bin = PathBuf::from("/bin/true");
        cfg.toolchain_lib_lean = PathBuf::new();

        let dag = build_module_dag_with_trust(&cfg, &[], false)?;
        let dep_node = dag
            .nodes
            .get("SearchDep.Syntax")
            .expect("SearchDep.Syntax must enter DAG when IO.getEnv is referenced");
        assert!(!dep_node.is_root_pkg);
        let root_node = dag.nodes.get("App").expect("App in DAG");
        assert!(root_node.is_root_pkg);

        for node in [dep_node, root_node] {
            fs::create_dir_all(node.olean_path.parent().unwrap())?;
            let mut olean_bytes = vec![0u8; 88];
            olean_bytes[0..5].copy_from_slice(b"olean");
            olean_bytes[5] = 2;
            olean_bytes[6] = 1;
            olean_bytes[7..13].copy_from_slice(b"4.31.0");
            olean_bytes[40..80].copy_from_slice(fake_githash.as_bytes());
            fs::write(&node.olean_path, &olean_bytes)?;
            fs::write(&node.ilean_path, b"{}")?;
        }

        let dep_dig = compute_olean_artifact_set_digest(&dep_node.olean_path)?;
        write_lake_module_hashes_and_trace(&cfg, &dag, dep_node, &dep_dig, Some(&dep_dig), true)?;
        assert!(
            dep_node.olean_path.with_extension("trace").is_file(),
            "non-root dependency mentioning sorryAx in meta helper must emit Lake .trace sidecar"
        );

        let root_dig = compute_olean_artifact_set_digest(&root_node.olean_path)?;
        let root_err = write_lake_module_hashes_and_trace(
            &cfg,
            &dag,
            root_node,
            &root_dig,
            Some(&root_dig),
            true,
        )
        .expect_err("root-package module containing sorry must fail sidecar materialization gate");
        assert!(root_err
            .to_string()
            .contains("turbo_spec_verify_audit_materialize_gate"));
        assert!(!root_node.olean_path.with_extension("trace").exists());

        crate::zygote::purge_snapshot_dir(&dir);
        Ok(())
    }

    #[test]
    fn test_lake_inputs_tag_memo_never_poisons_transient_failure() -> Result<()> {
        reset_lake_inputs_tag_memo();
        let dir = make_temp_test_dir("lake_inputs_positive_only_memo");
        let proj = dir.join("proj");
        fs::create_dir_all(&proj)?;
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            proj.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage «p»\ninput_file specTxt where\n  path := \"spec.txt\"\n  text := true\n",
        )?;
        // Missing `spec.txt` causes `try_project_lake_inputs_tag` to error without poisoning `LAKE_INPUTS_TAG_MEMO`.
        assert!(try_project_lake_inputs_tag(&proj).is_err());

        fs::write(proj.join("spec.txt"), "hello\n")?;
        let populated = try_project_lake_inputs_tag(&proj)?;
        assert!(
            populated.is_some(),
            "try_project_lake_inputs_tag must recompute once transient missing input is restored"
        );
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_are_all_project_oleans_replayed_requires_policy_bound_audit() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("olean_up_to_date_csimp_policy");
        let proj = dir.join("proj");
        let store_dir = dir.join("store");
        fs::create_dir_all(&proj)?;
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"csimp-up-to-date\"\ndefaultTargets = [\"Fixture\"]\n[[lean_lib]]\nname = \"Fixture\"\n",
        )?;
        let src = "\
namespace Fixture
def slow (n : Nat) : Nat := n + 1
def fast (n : Nat) : Nat := n.succ
@[csimp] theorem fast_eq : @slow = @fast := by
  funext n
  rfl
end Fixture
";
        fs::write(proj.join("Fixture.lean"), src)?;
        let mut store = TurboStore::open(Some(&store_dir))?;
        let canon = fs::canonicalize(&proj)?;
        let mut file_hashes = std::collections::BTreeMap::new();
        file_hashes.insert(
            "Fixture.lean".to_string(),
            blake3::hash(src.as_bytes()).to_hex().to_string(),
        );

        // Build and audit under explicit csimp permission `Fixture.fast_eq`.
        {
            let _csimp = ScopedEnvVar::set("TURBO_LEAN_ALLOWED_CSIMP", "Fixture.fast_eq");
            build_project_modules_native(
                &mut store,
                &canon,
                &[],
                "trusted",
                1,
                false,
                true,
                Some(&file_hashes),
            )?;
            assert!(
                crate::lake_build::are_all_project_oleans_replayed_in_store(
                    &store,
                    &canon,
                    &file_hashes,
                ),
                "audited root `.olean` must satisfy `are_all_project_oleans_replayed_in_store` under matching csimp policy"
            );
        }

        // Without csimp permission, `are_all_project_oleans_replayed_in_store` must return false
        // and `ensure_project_and_imported_oleans_replayed_in_store` must reject the `.olean` via
        // the compiled kernel auditor.
        assert!(
            !crate::lake_build::are_all_project_oleans_replayed_in_store(
                &store,
                &canon,
                &file_hashes,
            ),
            "replay-only or different-policy `.olean` must not satisfy `are_all_project_oleans_replayed_in_store`"
        );
        let audit_err = crate::lake_build::ensure_project_and_imported_oleans_replayed_in_store(
            &store,
            &canon,
            &file_hashes,
        )
        .expect_err("unpermitted csimp `.olean` must fail compiled kernel audit");
        assert!(
            format!("{audit_err:#}").contains("audit")
                || format!("{audit_err:#}").contains("csimp"),
            "unexpected error: {audit_err:#}"
        );

        crate::zygote::purge_snapshot_dir(&dir);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_git_pinned_dep_unused_native_decide_allowed_but_used_rejected() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("git_pinned_dep_native_decide_hygiene");
        let dep_origin = dir.join("dep_origin");
        let proj = dir.join("proj");
        let dep = proj.join(".lake/packages/dep_bv");
        let store_dir = dir.join("store");
        fs::create_dir_all(dep_origin.join("DepBv"))?;
        fs::create_dir_all(proj.join("App"))?;
        let tc = "leanprover/lean4:v4.36.0\n";
        fs::write(dep_origin.join("lean-toolchain"), tc)?;
        fs::write(proj.join("lean-toolchain"), tc)?;
        fs::write(
            dep_origin.join("lakefile.toml"),
            "name = \"dep_bv\"\ndefaultTargets = [\"DepBv\"]\n[[lean_lib]]\nname = \"DepBv\"\n",
        )?;
        fs::write(
            dep_origin.join("DepBv/Bridge.lean"),
            "def safeVal : Nat := 7\ntheorem unused_native : 1 + 1 = 2 := by native_decide\n",
        )?;
        fs::write(dep_origin.join("DepBv.lean"), "import DepBv.Bridge\n")?;
        let git_bin = std::env::var_os("TURBO_LEAN_GIT")
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from("git"));
        for args in [
            vec!["init"],
            vec!["config", "user.email", "t@e.com"],
            vec!["config", "user.name", "T"],
            vec!["add", "."],
            vec!["commit", "-m", "init"],
        ] {
            let st = Command::new(&git_bin)
                .args(&args)
                .current_dir(&dep_origin)
                .status()?;
            anyhow::ensure!(st.success(), "git init dep_origin failed on {args:?}");
        }
        let rev_out = Command::new(&git_bin)
            .args(["rev-parse", "HEAD"])
            .current_dir(&dep_origin)
            .output()?;
        anyhow::ensure!(rev_out.status.success());
        let rev = String::from_utf8(rev_out.stdout)?.trim().to_string();
        fs::create_dir_all(dep.parent().unwrap())?;
        let clone_st = Command::new(&git_bin)
            .args(["clone", "--quiet"])
            .arg(&dep_origin)
            .arg(&dep)
            .status()?;
        anyhow::ensure!(clone_st.success(), "git clone dep_origin failed");
        fs::write(
            proj.join("lakefile.toml"),
            format!(
                "name = \"app\"\ndefaultTargets = [\"App\"]\n[[require]]\nname = \"dep_bv\"\ngit = {:?}\nrev = {:?}\n[[lean_lib]]\nname = \"App\"\n",
                dep_origin.to_string_lossy(),
                rev
            ),
        )?;
        fs::write(
            proj.join("lake-manifest.json"),
            serde_json::json!({
                "version": "1.1.0",
                "packagesDir": ".lake/packages",
                "packages": [{
                    "type": "git",
                    "scope": "",
                    "name": "dep_bv",
                    "manifestFile": "lake-manifest.json",
                    "rev": rev,
                    "inherited": false,
                    "configFile": "lakefile.toml",
                    "inputRev": rev,
                    "url": dep_origin.to_string_lossy()
                }]
            })
            .to_string(),
        )?;
        let mut ctor_lines =
            String::from("inductive BigExpr where\n  | leaf (n : Nat)\n  | rec1 (a b : BigExpr)\n");
        for idx in 0..72 {
            ctor_lines.push_str(&format!("  | op{idx} (a b : BigExpr)\n"));
        }
        let mut match_lines = String::from(
            "private def walkBig (e : BigExpr) : List Nat :=\n  match e with\n  | .leaf n => [n]\n  | .rec1 a b => walkBig a ++ walkBig b\n",
        );
        for idx in 0..72 {
            match_lines.push_str(&format!(
                "  | .op{idx} a b => {idx} :: (walkBig a ++ walkBig b)\n"
            ));
        }
        match_lines.push_str("termination_by sizeOf e\n");
        let safe_src = format!(
            "import DepBv.Bridge\n{ctor_lines}{match_lines}theorem root_safe : safeVal = 7 ∧ walkBig (.leaf 3) = walkBig (.leaf 3) := ⟨rfl, rfl⟩\n"
        );
        fs::write(proj.join("App/Safe.lean"), &safe_src)?;
        fs::write(proj.join("App.lean"), "import App.Safe\n")?;

        let mut store = TurboStore::open(Some(&store_dir))?;
        let canon = fs::canonicalize(&proj)?;
        let mut file_hashes = std::collections::BTreeMap::new();
        for (rel, body) in [
            ("App/Safe.lean", safe_src.as_str()),
            ("App.lean", "import App.Safe\n"),
        ] {
            file_hashes.insert(
                rel.to_string(),
                blake3::hash(body.as_bytes()).to_hex().to_string(),
            );
        }
        build_project_modules_native(
            &mut store,
            &canon,
            &[],
            "trusted",
            1,
            false,
            true,
            Some(&file_hashes),
        )?;
        crate::lake_build::ensure_project_and_imported_oleans_replayed_in_store(
            &store,
            &canon,
            &file_hashes,
        )?;
        ensure_imported_oleans_replayed_with_roots(
            &store,
            &canon,
            &[canon.join("App/Safe.lean")],
            &[String::from("App.Safe")],
        )?;

        let bad_src =
            "import DepBv.Bridge\ntheorem root_uses_native : 1 + 1 = 2 := unused_native\n";
        fs::write(proj.join("App/Safe.lean"), bad_src)?;
        file_hashes.insert(
            "App/Safe.lean".to_string(),
            blake3::hash(bad_src.as_bytes()).to_hex().to_string(),
        );
        let bad_err = build_project_modules_native(
            &mut store,
            &canon,
            &[],
            "trusted",
            1,
            false,
            true,
            Some(&file_hashes),
        )
        .expect_err(
            "root theorem referencing native_decide theorem in git-pinned dep must fail KernelGate",
        );
        assert!(
            format!("{bad_err:#}").contains("Lean.ofReduceBool")
                || format!("{bad_err:#}").contains("Lean.trustCompiler")
                || format!("{bad_err:#}").contains("KernelGate")
                || format!("{bad_err:#}").contains("disallowed axiom"),
            "unexpected error when referencing git-pinned native_decide theorem: {bad_err:#}"
        );

        crate::zygote::purge_snapshot_dir(&dir);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_git_pinned_dep_non_lean_gitlink_and_c_helper_target_hygiene() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("git_pinned_dep_non_lean_gitlink");
        let sub_origin = dir.join("eth_tests_sub");
        let dep_origin = dir.join("evmyul_origin");
        let proj = dir.join("proj");
        let dep = proj.join(".lake/packages/evmyul");
        let store_dir = dir.join("store");
        fs::create_dir_all(&sub_origin)?;
        fs::create_dir_all(dep_origin.join("EvmYul/Specs"))?;
        fs::create_dir_all(proj.join("Verity"))?;
        let tc = include_str!("../../../lean/lean-toolchain");
        fs::write(dep_origin.join("lean-toolchain"), tc)?;
        fs::write(proj.join("lean-toolchain"), tc)?;
        fs::write(sub_origin.join("fixture.json"), "{}\n")?;
        let git_bin = std::env::var_os("TURBO_LEAN_GIT")
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from("git"));
        for (repo_dir, msg) in [(&sub_origin, "sub_init")] {
            for args in [
                vec!["init"],
                vec!["config", "user.email", "t@e.com"],
                vec!["config", "user.name", "T"],
                vec!["add", "."],
                vec!["commit", "-m", msg],
            ] {
                let st = Command::new(&git_bin)
                    .args(&args)
                    .current_dir(repo_dir)
                    .status()?;
                anyhow::ensure!(st.success(), "git init {msg} failed on {args:?}");
            }
        }
        let sub_sha = String::from_utf8(
            Command::new(&git_bin)
                .args(["rev-parse", "HEAD"])
                .current_dir(&sub_origin)
                .output()?
                .stdout,
        )?
        .trim()
        .to_string();
        fs::write(dep_origin.join(".gitignore"), "/*.olean\n/.lake/\n/sha2/\n")?;
        fs::write(
            dep_origin.join(".gitmodules"),
            format!(
                "[submodule \"EthereumTests\"]\n\tpath = EthereumTests\n\turl = {}\n",
                sub_origin.display()
            ),
        )?;
        fs::write(
            dep_origin.join("lakefile.lean"),
            "import Lake\nopen Lake DSL System\n\npackage «evmyul» {\n  moreLeanArgs := #[\"-DautoImplicit=false\"]\n  moreServerOptions := #[⟨`autoImplicit, false⟩]\n}\n\ntarget cloneSha2 pkg : FilePath := do\n  inputTextFile (pkg.dir / \"lakefile.lean\")\n\n@[default_target]\nlean_lib «EvmYul»\n",
        )?;
        fs::write(
            dep_origin.join("EvmYul/Specs/Bridge.lean"),
            "def evmSafe : Nat := 42\ntheorem unused_bv : (1 : BitVec 8) + 1 = 2 := by decide\ntheorem unused_native : 1 + 1 = 2 := by native_decide\n",
        )?;
        fs::write(
            dep_origin.join("EvmYul.lean"),
            "import EvmYul.Specs.Bridge\n",
        )?;
        for args in [
            vec!["init"],
            vec!["config", "user.email", "t@e.com"],
            vec!["config", "user.name", "T"],
            vec!["add", "."],
        ] {
            let st = Command::new(&git_bin)
                .args(&args)
                .current_dir(&dep_origin)
                .status()?;
            anyhow::ensure!(st.success(), "git prep dep_origin failed on {args:?}");
        }
        let st_gl = Command::new(&git_bin)
            .current_dir(&dep_origin)
            .args([
                "update-index",
                "--add",
                "--cacheinfo",
                &format!("160000,{sub_sha},EthereumTests"),
            ])
            .status()?;
        anyhow::ensure!(st_gl.success(), "git update-index EthereumTests failed");
        let st_cm = Command::new(&git_bin)
            .current_dir(&dep_origin)
            .args(["commit", "-m", "init_evmyul"])
            .status()?;
        anyhow::ensure!(st_cm.success(), "git commit dep_origin failed");
        let rev = String::from_utf8(
            Command::new(&git_bin)
                .args(["rev-parse", "HEAD"])
                .current_dir(&dep_origin)
                .output()?
                .stdout,
        )?
        .trim()
        .to_string();
        fs::create_dir_all(dep.parent().unwrap())?;
        let clone_st = Command::new(&git_bin)
            .env("GIT_ALLOW_PROTOCOL", "file")
            .args(["clone", "--quiet"])
            .arg(&dep_origin)
            .arg(&dep)
            .status()?;
        anyhow::ensure!(clone_st.success(), "git clone dep_origin failed");
        let sub_init = Command::new(&git_bin)
            .env("GIT_ALLOW_PROTOCOL", "file")
            .current_dir(&dep)
            .args(["submodule", "update", "--init", "--quiet"])
            .status()?;
        anyhow::ensure!(sub_init.success(), "git submodule update --init failed");
        // Dirty the non-Lean submodule and populate gitignored `sha2/` just like sticky CI disks.
        fs::write(dep.join("EthereumTests/untracked.json"), "{}\n")?;
        fs::create_dir_all(dep.join("sha2"))?;
        fs::write(dep.join("sha2/sha-256.c"), "int x = 0;\n")?;

        fs::write(
            proj.join("lakefile.toml"),
            format!(
                "name = \"verity\"\ndefaultTargets = [\"Verity\"]\n[[require]]\nname = \"evmyul\"\ngit = {:?}\nrev = {:?}\n[[lean_lib]]\nname = \"Verity\"\n",
                dep_origin.to_string_lossy(),
                rev
            ),
        )?;
        fs::write(
            proj.join("lake-manifest.json"),
            serde_json::json!({
                "version": "1.1.0",
                "packagesDir": ".lake/packages",
                "packages": [{
                    "type": "git",
                    "scope": "",
                    "name": "evmyul",
                    "manifestFile": "lake-manifest.json",
                    "rev": rev,
                    "inherited": false,
                    "configFile": "lakefile.lean",
                    "inputRev": rev,
                    "url": dep_origin.to_string_lossy()
                }]
            })
            .to_string(),
        )?;
        let root_src = "import EvmYul.Specs.Bridge\ntheorem verity_ok : evmSafe = 42 := rfl\n";
        fs::write(proj.join("Verity/Core.lean"), root_src)?;
        fs::write(proj.join("Verity.lean"), "import Verity.Core\n")?;

        reset_lake_inputs_tag_memo();
        let cfg = resolve_project_config(&proj)?;
        if let Some(evmyul_lf) = std::env::var_os("TURBO_TEST_EVMYUL_LAKEFILE") {
            let real_evmyul = PathBuf::from(evmyul_lf);
            let real_pkg = parse_lakefile_lean(real_evmyul.parent().unwrap(), &real_evmyul, false)?;
            assert!(!package_gitlink_touches_lean(
                Path::new("EthereumTests"),
                &real_pkg
            ));
            assert!(package_gitlink_touches_lean(
                Path::new("EvmYul/Sub"),
                &real_pkg
            ));
            assert!(package_gitlink_touches_lean(
                Path::new("Conform/Sub"),
                &real_pkg
            ));
        }
        let dep_pkg = cfg
            .dep_pkgs
            .iter()
            .find(|p| p.name == "evmyul")
            .expect("evmyul resolved");
        assert!(!package_gitlink_touches_lean(
            Path::new("EthereumTests"),
            dep_pkg
        ));
        assert!(package_gitlink_touches_lean(
            Path::new("EvmYul/Sub"),
            dep_pkg
        ));
        assert!(is_clean_pinned_git_checkout(&dep, &rev, Some(dep_pkg)));
        assert!(
            !is_clean_pinned_git_checkout(&dep, &rev, None),
            "without resolved PackageConfig, any 160000 gitlink must fail closed"
        );

        let mut store = TurboStore::open(Some(&store_dir))?;
        let canon = fs::canonicalize(&proj)?;
        let mut file_hashes = std::collections::BTreeMap::new();
        for (rel, body) in [
            ("Verity/Core.lean", root_src),
            ("Verity.lean", "import Verity.Core\n"),
        ] {
            file_hashes.insert(
                rel.to_string(),
                blake3::hash(body.as_bytes()).to_hex().to_string(),
            );
        }
        build_project_modules_native(
            &mut store,
            &canon,
            &[],
            "trusted",
            1,
            false,
            true,
            Some(&file_hashes),
        )?;
        crate::lake_build::ensure_project_and_imported_oleans_replayed_in_store(
            &store,
            &canon,
            &file_hashes,
        )?;

        // Fail closed if a tracked file in the Lean package is modified or untracked outside gitignored/non-Lean-gitlink paths.
        fs::write(dep.join("EvmYul/Untracked.lean"), "def bad := 1\n")?;
        reset_lake_inputs_tag_memo();
        assert!(!is_clean_pinned_git_checkout(&dep, &rev, Some(dep_pkg)));

        crate::zygote::purge_snapshot_dir(&dir);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_per_worker_lean_num_threads_avoids_pool_oversubscription() {
        assert_eq!(per_worker_lean_num_threads(Some("8"), 8, 8), 1);
        assert_eq!(per_worker_lean_num_threads(None, 8, 8), 1);
        assert_eq!(per_worker_lean_num_threads(Some("8"), 8, 2), 4);
        assert_eq!(per_worker_lean_num_threads(Some("2"), 8, 2), 2);
        assert_eq!(per_worker_lean_num_threads(Some("8"), 8, 1), 8);
        assert_eq!(per_worker_lean_num_threads(None, 8, 1), 8);
        // `available_parallelism` 7, jobs 4: leftover cores are not given back, and a
        // configured `LEAN_NUM_THREADS` does not raise the share when one worker is in flight.
        assert_eq!(per_worker_lean_num_threads_with_slack(Some("4"), 7, 4, true, false), 2);
        assert_eq!(per_worker_lean_num_threads_with_slack(Some("4"), 7, 1, true, false), 4);
        assert_eq!(per_worker_lean_num_threads_with_slack(None, 7, 4, false, false), 2);
        assert_eq!(per_worker_lean_num_threads_with_slack(Some("8"), 8, 4, true, true), 2);
    }

    #[test]
    fn test_source_uses_include_str_detects_bin_and_qualified_variants() {
        assert!(source_uses_include_str("def a := include_str \"x.txt\"\n"));
        assert!(source_uses_include_str(
            "def b := Lean.include_str \"x.txt\"\n"
        ));
        assert!(source_uses_include_str("def c := include_bin \"x.bin\"\n"));
        assert!(source_uses_include_str(
            "def d := Lean.include_bin? \"x.bin\"\n"
        ));
        assert!(!source_uses_include_str(
            "def e := \"include_str not real\"\n"
        ));
        assert!(!source_uses_include_str(
            "-- include_bin \"commented.bin\"\ndef f := 1\n"
        ));
    }

    #[test]
    fn test_root_pure_elaborator_module_caches_in_cas_and_manifest() -> Result<()> {
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = std::env::temp_dir().join(format!(
            "tl_root_pure_elab_cas_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let proj = dir.join("proj");
        let store_dir = dir.join("store");
        fs::create_dir_all(proj.join("Verity"))?;
        let tc = std::fs::read_to_string(
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean/lean-toolchain"),
        )?;
        fs::write(proj.join("lean-toolchain"), &tc)?;
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"verity\"\ndefaultTargets = [\"Verity\"]\n[[lean_lib]]\nname = \"Verity\"\n",
        )?;
        let macro_src = "import Lean\nsyntax (name := checkContractCmd) \"#check_contract_nop\" : command\n@[command_elab checkContractCmd]\ndef elabCheckContract : Lean.Elab.Command.CommandElab := fun _ => pure ()\n";
        let leaf_src =
            "import Verity.Macro\n#check_contract_nop\ntheorem leaf_ok : 1 + 1 = 2 := rfl\n";
        let root_src = "import Verity.Leaf\n";
        fs::write(proj.join("Verity/Macro.lean"), macro_src)?;
        fs::write(proj.join("Verity/Leaf.lean"), leaf_src)?;
        fs::write(proj.join("Verity.lean"), root_src)?;
        let canon = fs::canonicalize(&proj)?;
        let mut store = TurboStore::open(Some(&store_dir))?;
        let r1 =
            build_project_modules_native(&mut store, &canon, &[], "trusted", 2, false, true, None)?;
        assert_eq!(r1.modules_compiled, 3);
        let manifest_path = canon.join(".lake/build/.turbo_verified_sources.json");
        let manifest_raw = fs::read_to_string(&manifest_path)?;
        assert!(
            manifest_raw.contains("Verity/Macro.lean") && manifest_raw.contains("Verity/Leaf.lean"),
            "pure root elaborator and its dependents must record verified source manifest entries: {manifest_raw}"
        );
        let mut file_hashes = BTreeMap::new();
        for rel in ["Verity/Macro.lean", "Verity/Leaf.lean", "Verity.lean"] {
            let b3 = blake3::hash(&fs::read(canon.join(rel))?)
                .to_hex()
                .to_string();
            file_hashes.insert(rel.to_string(), b3);
        }
        assert!(
            crate::lake_build::are_all_project_oleans_up_to_date(&canon, &file_hashes),
            "check fast-path must treat verified pure root elaborator closure as up-to-date"
        );
        assert_eq!(
            crate::lake_build::ensure_project_imports_fresh(
                &canon,
                &[canon.join("Verity/Leaf.lean")],
                None,
                true,
            )?,
            0,
            "ensure_project_imports_fresh must not mark verified pure root elaborator stale"
        );
        let snap = dir.join("snap");
        fs::create_dir_all(snap.join("Verity"))?;
        fs::write(snap.join("lean-toolchain"), &tc)?;
        fs::write(
            snap.join("lakefile.toml"),
            "name = \"verity\"\ndefaultTargets = [\"Verity\"]\n[[lean_lib]]\nname = \"Verity\"\n",
        )?;
        fs::write(snap.join("Verity/Macro.lean"), macro_src)?;
        fs::write(
            snap.join("Verity/Leaf.lean"),
            "import Verity.Macro\n#check_contract_nop\ntheorem leaf_ok : 1 + 1 = 2 := by decide\n",
        )?;
        fs::write(snap.join("Verity.lean"), root_src)?;
        let src_cfg = resolve_project_config(&canon)?;
        seed_verified_fresh_modules_into_disposable_snapshot(&src_cfg, &snap, &[])?;
        assert!(
            snap.join(".lake/build/lib/lean/Verity/Macro.olean").is_file(),
            "pure root elaborator Verity.Macro must seed into disposable snapshot when Leaf changes"
        );
        let snap_cfg = resolve_project_config_with_trust(&snap, false)?;
        let snap_dag = build_module_dag_for_trusted_statement(&snap_cfg, &["Verity".to_string()])?;
        let dirty =
            find_dirty_modules_in_otherwise_fresh_dag(&snap_cfg, &snap_dag, 16, &HashSet::new())
                .expect("disposable snapshot with seeded Verity.Macro must resolve dirty cone");
        assert_eq!(dirty, vec!["Verity.Leaf", "Verity"]);
        let _ = fs::remove_dir_all(canon.join(".lake/build"));
        reset_lake_inputs_tag_memo();
        let r2 =
            build_project_modules_native(&mut store, &canon, &[], "trusted", 2, false, true, None)?;
        assert_eq!(r2.modules_compiled, 0);
        assert_eq!(r2.modules_cached, 3);

        // Untracked `include_str` in a root module (no Lake `inputs`/`needs`) must NOT enter
        // Module CAS or `.turbo_verified_sources.json`, so editing the referenced file invalidates cleanly.
        fs::write(canon.join("Verity/secret.txt"), "v1")?;
        fs::write(
            canon.join("Verity/Untracked.lean"),
            "def embedded : String := include_str \"secret.txt\"\n",
        )?;
        let cfg_u = resolve_project_config(&canon)?;
        let spec_u = resolve_module_in_package(&cfg_u.root_pkg, true, "Verity.Untracked")
            .expect("Untracked module resolves");
        let src_u = fs::read_to_string(&spec_u.src_path)?;
        assert!(
            spec_source_has_disallowed_elab_host_effects(&cfg_u, &spec_u, &src_u),
            "root module with untracked include_str must be flagged as host-effecting"
        );
        let impl_by_src =
            "unsafe def fast : Nat := 0\n@[implemented_by fast]\ndef slow : Nat := 1\n";
        std::env::remove_var("TURBO_LEAN_ALLOWED_IMPLEMENTED_BY");
        assert!(
            spec_source_has_disallowed_elab_host_effects(&cfg_u, &spec_u, impl_by_src),
            "root module with @[implemented_by] must be flagged when allowlist is empty"
        );
        std::env::set_var("TURBO_LEAN_ALLOWED_IMPLEMENTED_BY", "slow");
        let allowed_ok =
            !spec_source_has_disallowed_elab_host_effects(&cfg_u, &spec_u, impl_by_src);
        let extern_still_blocked = spec_source_has_disallowed_elab_host_effects(
            &cfg_u,
            &spec_u,
            "@[extern \"c_fn\"]\nopaque extFn : Nat\n",
        );
        let unsafe_io_still_blocked = spec_source_has_disallowed_elab_host_effects(
            &cfg_u,
            &spec_u,
            "unsafe def bad (io : IO Nat) : Nat := match unsafeIO io with | .ok x => x | .error _ => 0\n",
        );
        std::env::remove_var("TURBO_LEAN_ALLOWED_IMPLEMENTED_BY");
        assert!(
            allowed_ok,
            "policy-bound @[implemented_by] must allow root module CAS caching"
        );
        assert!(
            extern_still_blocked,
            "@[extern] on root module must remain blocked"
        );
        assert!(
            unsafe_io_still_blocked,
            "unsafeIO on root module must remain blocked"
        );

        let _ = fs::remove_file(canon.join("Verity/Untracked.lean"));
        let _ = fs::remove_dir_all(canon.join(".lake/build"));
        fs::write(
            canon.join("Verity/Macro.lean"),
            "import Lean\nprivate unsafe def fastHelper : Nat := 1\n@[implemented_by fastHelper]\ndef evalSpec : Nat := 1\nsyntax (name := checkContractCmd) \"#check_contract_nop\" : command\n@[command_elab checkContractCmd]\ndef elabCheckContract : Lean.Elab.Command.CommandElab := fun _ => pure ()\n",
        )?;
        reset_lake_inputs_tag_memo();
        let _u_allow = ScopedEnvVar::set("TURBO_LEAN_ALLOWED_UNSAFE", "fastHelper");
        let r_impl1 = {
            let _i_allow = ScopedEnvVar::set("TURBO_LEAN_ALLOWED_IMPLEMENTED_BY", "evalSpec");
            build_project_modules_native(&mut store, &canon, &[], "trusted", 2, false, true, None)?
        };
        assert_eq!(r_impl1.modules_compiled, 3);
        let _ = fs::remove_dir_all(canon.join(".lake/build"));
        reset_lake_inputs_tag_memo();
        let r_impl2 = {
            let _i_allow = ScopedEnvVar::set("TURBO_LEAN_ALLOWED_IMPLEMENTED_BY", "evalSpec");
            build_project_modules_native(&mut store, &canon, &[], "trusted", 2, false, true, None)?
        };
        assert_eq!(r_impl2.modules_compiled, 0);
        assert_eq!(r_impl2.modules_cached, 3);
        let _ = fs::remove_dir_all(canon.join(".lake/build"));
        reset_lake_inputs_tag_memo();
        let wrong_policy = {
            let _i_wrong = ScopedEnvVar::set("TURBO_LEAN_ALLOWED_IMPLEMENTED_BY", "otherFn");
            build_project_modules_native(&mut store, &canon, &[], "trusted", 2, false, true, None)
        };
        assert!(
            wrong_policy.is_err(),
            "CAS hit for @[implemented_by] module must fail closed when allowlist omits declaration"
        );

        crate::zygote::purge_snapshot_dir(&dir);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_trace_options_order_independent_and_warm_on_disk_lake_trace_fallback() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let mut expected = LeanOptionsMap::new();
        expected.insert(
            LeanName::from_str_to_name("autoImplicit")?,
            LeanOptionValue::Bool(false),
        );
        expected.insert(
            LeanName::from_str_to_name("weak.linter.mathlibStandardSet")?,
            LeanOptionValue::Bool(true),
        );
        let cap_auto = "-DautoImplicit=false";
        let cap_lint = "-Dweak.linter.mathlibStandardSet=true";
        let hex_auto = format!("{:016x}", lake_hash_text(cap_auto));
        let hex_lint = format!("{:016x}", lake_hash_text(cap_lint));
        let reversed_json = serde_json::json!([[cap_lint, hex_lint], [cap_auto, hex_auto]]);
        assert!(
            verify_trace_options_value(&expected, &reversed_json),
            "verify_trace_options_value must be order-independent across Lake option serialization orders"
        );
        let mismatched_json = serde_json::json!([
            ["-Dweak.linter.mathlibStandardSet=false", hex_lint],
            [cap_auto, hex_auto]
        ]);
        assert!(!verify_trace_options_value(&expected, &mismatched_json));

        let dir = std::env::temp_dir().join(format!(
            "turbo_warm_trace_fallback_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("Pkg"))?;
        let tc = include_str!("../../../lean/lean-toolchain");
        fs::write(dir.join("lean-toolchain"), tc)?;
        fs::write(
            dir.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage pkg\n@[default_target]\nlean_lib Pkg\n",
        )?;
        fs::write(dir.join("Pkg/A.lean"), "theorem a_ok : 1 + 1 = 2 := rfl\n")?;
        fs::write(
            dir.join("Pkg.lean"),
            "import Pkg.A\ntheorem root_ok : 2 + 2 = 4 := rfl\n",
        )?;
        let canon = dir.canonicalize()?;
        let cfg = resolve_project_config(&canon)?;
        let lake_bin = cfg.lean_bin.parent().expect("lean bin parent").join("lake");
        let stock_st = Command::new(&lake_bin)
            .current_dir(&canon)
            .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
            .arg("build")
            .status()?;
        anyhow::ensure!(stock_st.success(), "stock lake build failed");
        // Simulate a sticky CI cache with fresh Lake `.trace`/`.hash` artifacts, skewed mtimes,
        // and no `.turbo_verified_sources.json` / empty CAS store.
        let _ = fs::remove_file(canon.join(".lake/build/.turbo_verified_sources.json"));
        let mut store = TurboStore::open(Some(&canon.join(".turbo-store")))?;
        reset_lake_inputs_tag_memo();
        let rep =
            build_project_modules_native(&mut store, &canon, &[], "trusted", 2, false, true, None)?;
        assert_eq!(
            rep.modules_compiled, 0,
            "fresh stock Lake artifacts with valid .trace/.hash must warm-adopt without recompiling"
        );
        assert!(
            canon
                .join(".lake/build/.turbo_verified_sources.json")
                .is_file(),
            "warm-adopted build must persist root .turbo_verified_sources.json"
        );
        crate::zygote::purge_snapshot_dir(&dir);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_s1_module_builder_public_api_surface_pinned() {
        use crate::module_builder as mb;
        let _: fn(&mb::ProjectConfig, &[String]) -> Result<mb::ModuleDag> = mb::build_module_dag;
        let _: fn(&mb::ProjectConfig, &[String], bool) -> Result<mb::ModuleDag> =
            mb::build_module_dag_with_trust;
        let _: fn(
            &mut TurboStore,
            &Path,
            &[String],
            &str,
            i64,
            bool,
            bool,
            Option<&BTreeMap<String, String>>,
        ) -> Result<mb::NativeBuildReport> = mb::build_project_modules_native;
        let _: fn(&TurboStore, &Path, &str) -> Result<crate::pack::ExportInclusionFilter> =
            mb::build_cone_export_filter;
        let _: fn(&str) -> String = mb::clean_lake_ident;
        let _: fn(&[String], &[String]) -> Vec<String> = mb::compose_flat_filtered_args;
        let _: fn(&Path) -> Result<String> = mb::compute_dep_export_olean_digest;
        let _: fn(&Path) -> Result<String> = mb::compute_dep_meta_olean_digest;
        let _: fn(&[String]) -> Result<Option<String>> = mb::compute_lean_args_digest;
        let _: fn(
            &mb::ProjectConfig,
            &mb::ModuleNode,
            &[(String, String)],
            bool,
        ) -> Result<String> = mb::compute_module_cas_key;
        let _: fn(
            &mb::ProjectConfig,
            &mb::ModuleNode,
            &[(String, String)],
            bool,
            &[(String, String)],
        ) -> Result<String> = mb::compute_module_cas_key_with_dynlibs;
        let _: fn(&Path) -> Result<String> = mb::compute_olean_artifact_set_digest;
        let _: fn(&Path) -> Result<mb::HydrateTracesReport> = mb::hydrate_project_traces;
        let _: fn(&str) -> bool = mb::is_allowed_lean_arg;
        let _: fn(&[u8]) -> u64 = mb::lake_hash_bytes;
        let _: fn(&str) -> u64 = mb::lake_hash_name;
        let _: fn(&str) -> u64 = mb::lake_hash_pkg_id;
        let _: fn(&str) -> u64 = mb::lake_hash_text;
        let _: fn(u64, u64) -> u64 = mb::lake_mix_hash;
        let _: fn(&[u8], u64) -> u64 = mb::lake_murmur64a;
        let _: fn(&str, Option<&str>) -> String = mb::lean_mk_module_initialization_stem;
        let _: fn(&mb::LeanName, &str) -> String = mb::lean_name_mangle;
        let _: fn(&str) -> String = mb::lean_string_mangle;
        let _: fn(&str) -> String = mb::module_name_to_rel_slash;
        let _: fn(&mb::PackageConfig) -> Vec<String> = mb::package_default_lean_args;
        let _: fn(&str) -> Vec<String> = mb::parse_header_imports;
        let _: fn(&str) -> mb::HeaderInfo = mb::parse_header_info;
        let _: fn(&Path, bool) -> Result<(PathBuf, Vec<mb::ManifestPackageEntry>, Option<String>)> =
            mb::parse_lake_manifest;
        let _: fn(&Path, &Path, bool) -> Result<mb::PackageConfig> = mb::parse_lakefile_lean;
        let _: fn(&Path, &Path, bool) -> Result<mb::PackageConfig> = mb::parse_lakefile_toml;
        let _: fn(&[u8]) -> Option<(Vec<mb::ParsedImport>, bool)> = mb::parse_olean_binary_imports;
        let _: fn() = mb::reset_lake_inputs_tag_memo;
        let _: fn(&mb::PackageConfig, &Path) -> Vec<String> = mb::resolve_file_lean_args_in_package;
        let _: fn(&Path, bool) -> Result<mb::PackageConfig> = mb::resolve_package_config;
        let _: fn(&Path) -> Result<mb::ProjectConfig> = mb::resolve_project_config;
        let _: fn(&Path, bool) -> Result<mb::ProjectConfig> = mb::resolve_project_config_with_trust;
        let _: fn(&Path, &str) -> Result<(PathBuf, String, PathBuf, PathBuf)> =
            mb::resolve_toolchain_compiler;
        let _: fn(&Path, &str, bool) -> Result<(PathBuf, String, PathBuf, PathBuf)> =
            mb::resolve_toolchain_compiler_with_trust;
        let _: fn(&mut TurboStore, bool, PathBuf, Vec<String>, usize) -> Result<()> =
            mb::run_seed_oleans_command;
        let _: fn(&Path, Option<&Path>) -> Result<Vec<String>> = mb::try_resolve_lean_args_for_path;
        let _: fn(&[String]) -> Result<Vec<String>> = mb::validate_effective_lean_args;
        let _: fn(
            &mb::ProjectConfig,
            &mb::ModuleDag,
            &mb::ModuleNode,
            &str,
            Option<&str>,
            bool,
        ) -> Result<()> = mb::write_lake_module_hashes_and_trace;
        assert_eq!(mb::LAKE_NIL_HASH, 1723);
        assert!(!mb::FLEET_SYSTEM_ELAN_ROOTS.is_empty());
        let _ = (
            std::mem::size_of::<mb::GlobSpec>(),
            std::mem::size_of::<mb::LeanNamePart>(),
            std::mem::size_of::<mb::LeanOptionValue>(),
            std::mem::size_of::<mb::LeanOptionsMap>(),
            std::mem::size_of::<mb::ExternLibConfig>(),
            std::mem::size_of::<mb::HeaderInfo>(),
            std::mem::size_of::<mb::HydrateTracesReport>(),
            std::mem::size_of::<mb::InputTargetConfig>(),
            std::mem::size_of::<mb::LeanExeConfig>(),
            std::mem::size_of::<mb::LeanLibConfig>(),
            std::mem::size_of::<mb::LeanName>(),
            std::mem::size_of::<mb::ManifestPackageEntry>(),
            std::mem::size_of::<mb::ModuleDag>(),
            std::mem::size_of::<mb::ModuleNode>(),
            std::mem::size_of::<mb::NativeBuildReport>(),
            std::mem::size_of::<mb::PackageConfig>(),
            std::mem::size_of::<mb::ParsedImport>(),
            std::mem::size_of::<mb::ProjectConfig>(),
            std::mem::size_of::<mb::SharedLibSpec>(),
            std::mem::size_of::<mb::DepImportVisibility>(),
            std::mem::size_of::<mb::ImportSite>(),
            std::mem::size_of::<mb::CachedPkgManifest>(),
            std::mem::size_of::<mb::CutoffPinBaseline>(),
            std::mem::size_of::<mb::DepImportMemo>(),
            std::mem::size_of::<mb::DiscoveredModuleSpec>(),
            std::mem::size_of::<mb::LakeClosureCache>(),
            std::mem::size_of::<mb::LakeModuleExportInfo>(),
            std::mem::size_of::<mb::ModuleArtifactTierDigests>(),
            std::mem::size_of::<mb::OwnedImportPinSpec>(),
            std::mem::size_of::<mb::ReplayLookupBatchCache>(),
            std::mem::size_of::<mb::ResolvedExeLinkTarget>(),
            std::mem::size_of::<mb::ToolchainExecutables>(),
            std::mem::size_of::<mb::TrustedAssuranceSurface>(),
            std::mem::size_of::<mb::VerifiedDepManifest>(),
            std::mem::size_of::<mb::VerifiedDepModuleEntry>(),
            std::mem::size_of::<mb::VerifiedFastStoreAuthority>(),
        );
    }

    #[test]
    fn test_v3_part3_heartbeat_guard_emits_progress_and_joins_immediately_on_drop() {
        let compiled = Arc::new(std::sync::atomic::AtomicUsize::new(3));
        let cached = Arc::new(std::sync::atomic::AtomicUsize::new(7));
        let emitted: Arc<Mutex<Vec<String>>> = Arc::new(Mutex::new(Vec::new()));
        let emitted_sink = Arc::clone(&emitted);

        let guard = NativeBuildHeartbeatGuard::spawn_with_sink(
            std::time::Duration::from_millis(20),
            NativeBuildHeartbeatCounters {
                compiled: Arc::clone(&compiled),
                cached: Arc::clone(&cached),
                total: 12,
                tainted: 2,
            },
            move |line| {
                emitted_sink
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .push(line);
            },
        );

        let deadline = Instant::now() + std::time::Duration::from_secs(2);
        while emitted.lock().unwrap().is_empty() && Instant::now() < deadline {
            std::thread::sleep(std::time::Duration::from_millis(5));
        }
        let first_count = emitted.lock().unwrap().len();
        assert!(
            first_count >= 1,
            "heartbeat guard must emit periodic progress lines"
        );
        assert!(
            emitted.lock().unwrap()[0].starts_with(
                "[turbo-lean] native_build_progress: compiled=3/12, cached=7, tainted=2, elapsed_s="
            ),
            "unexpected heartbeat line: {:?}",
            emitted.lock().unwrap()[0]
        );

        compiled.store(5, Ordering::Relaxed);
        cached.store(8, Ordering::Relaxed);
        while emitted.lock().unwrap().len() <= first_count && Instant::now() < deadline {
            std::thread::sleep(std::time::Duration::from_millis(5));
        }
        assert!(
            emitted.lock().unwrap().iter().any(|l| l.starts_with(
                "[turbo-lean] native_build_progress: compiled=5/12, cached=8, tainted=2, elapsed_s="
            )),
            "heartbeat must reflect updated counters: {:?}",
            emitted.lock().unwrap()
        );

        drop(guard);
        let after_drop_count = emitted.lock().unwrap().len();
        std::thread::sleep(std::time::Duration::from_millis(60));
        assert_eq!(
            emitted.lock().unwrap().len(),
            after_drop_count,
            "dropped heartbeat guard must stop and join cleanly with zero trailing ticks"
        );

        // Long interval (60s) must still wake and join immediately on drop.
        let long_guard = NativeBuildHeartbeatGuard::spawn_with_sink(
            std::time::Duration::from_secs(60),
            NativeBuildHeartbeatCounters {
                compiled: Arc::new(std::sync::atomic::AtomicUsize::new(0)),
                cached: Arc::new(std::sync::atomic::AtomicUsize::new(0)),
                total: 1,
                tainted: 0,
            },
            |_| {},
        );
        let t_drop = Instant::now();
        drop(long_guard);
        assert!(
            t_drop.elapsed() < std::time::Duration::from_secs(1),
            "condvar-backed heartbeat guard must wake and join immediately on drop, took {:?}",
            t_drop.elapsed()
        );
    }

    #[test]
    fn test_p4_h4b_speculative_compile_ancestor_audit_failure_rolls_back_downstream() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("p4_h4b_spec_rollback");
        let proj = dir.join("proj");
        fs::create_dir_all(proj.join("Chain"))?;
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            proj.join("lakefile.toml"),
            concat!(
                "name = \"chain\"\n",
                "defaultTargets = [\"Chain\"]\n",
                "[[lean_lib]]\n",
                "name = \"Chain\"\n",
                "globs = [\"Chain.+\"]\n",
            ),
        )?;
        // Ancestor `Chain.A` compiles cleanly with `lean`, publishing `A.olean` and speculatively
        // unlocking `B1..B4`, but fails `KernelGate` audit due to disallowed custom `evilSpecAx`.
        fs::write(
            proj.join("Chain/A.lean"),
            "axiom evilSpecAx : Prop\ndef badA : Prop := evilSpecAx\n",
        )?;
        for i in 1..=4 {
            fs::write(
                proj.join(format!("Chain/B{i}.lean")),
                format!("import Chain.A\ndef useB{i} : Prop := badA\n"),
            )?;
        }
        fs::write(
            proj.join("Chain/C.lean"),
            "import Chain.B1\nimport Chain.B2\ndef useC : Prop := useB1 ∧ useB2\n",
        )?;

        let events_lock = TEST_NATIVE_SCHEDULER_EVENTS.get_or_init(|| Mutex::new(None));
        *events_lock.lock().unwrap() = Some(Vec::new());

        let mut store = TurboStore::open(Some(&dir.join("store")))?;
        let targets: Vec<String> = vec!["Chain.C".into(), "Chain.B3".into(), "Chain.B4".into()];
        let build_res = build_project_modules_native(
            &mut store,
            &proj,
            &targets,
            "trusted",
            0,
            false,
            true,
            None,
        );

        let recorded_events = events_lock.lock().unwrap().take().unwrap_or_default();

        let err = build_res
            .expect_err("build must fail when ancestor Chain.A uses forbidden axiom evilSpecAx");
        let err_msg = format!("{err:#}");
        assert!(
            err_msg.contains("evilSpecAx"),
            "audit error must mention evilSpecAx, got: {err_msg}"
        );

        // Prove speculative compile actually dispatched at least one downstream `Chain.B*`
        // before ancestor `Chain.A` was ever accepted (and that `Chain.A` was never accepted).
        assert!(
            recorded_events
                .iter()
                .any(|e| e.kind == "compile_dispatch" && e.modules.iter().any(|m| m.starts_with("Chain.B"))),
            "expected speculative compile_dispatch for Chain.B* before ancestor audit; events: {:?}",
            recorded_events
                .iter()
                .map(|e| (&e.kind, &e.modules))
                .collect::<Vec<_>>()
        );
        assert!(
            !recorded_events
                .iter()
                .any(|e| e.kind == "module_accepted"),
            "no module in failed DAG may be accepted; events: {:?}",
            recorded_events
                .iter()
                .map(|e| (&e.kind, &e.modules))
                .collect::<Vec<_>>()
        );

        // File-level rollback invariant: NO `.olean`, `.ilean`, `.setup.json`, `.trace`, or
        // `.hash` may survive on disk for `Chain.A`, `Chain.B1..B4`, or `Chain.C`.
        let cfg = resolve_project_config(&proj)?;
        let dag = build_module_dag_with_trust(&cfg, &targets, false)?;
        for (mod_name, node) in &dag.nodes {
            assert!(
                !node.olean_path.exists(),
                "unverified `.olean` survived rollback for {mod_name}: {}",
                node.olean_path.display()
            );
            assert!(
                !node.ilean_path.exists(),
                "unverified `.ilean` survived rollback for {mod_name}: {}",
                node.ilean_path.display()
            );
            assert!(
                !module_setup_json_path(node).exists(),
                "unverified `.setup.json` survived rollback for {mod_name}: {}",
                module_setup_json_path(node).display()
            );
            assert!(
                !node.olean_path.with_extension("trace").exists(),
                "unverified `.trace` survived rollback for {mod_name}"
            );
            assert!(
                !PathBuf::from(format!("{}.hash", node.olean_path.display())).exists(),
                "unverified `.olean.hash` survived rollback for {mod_name}"
            );
        }

        // Manifest invariant: `.turbo_verified_sources.json` must not record any unverified module.
        let manifest_path = proj.join(".lake/build/.turbo_verified_sources.json");
        if manifest_path.is_file() {
            let content = fs::read_to_string(&manifest_path)?;
            for m in ["Chain/A.lean", "Chain/B1.lean", "Chain/B2.lean", "Chain/B3.lean", "Chain/B4.lean", "Chain/C.lean"] {
                assert!(
                    !content.contains(m),
                    "verified manifest must not contain rejected/speculative module {m}"
                );
            }
        }

        // CAS & audit-authority invariants: zero rows committed for rejected/speculative modules.
        let cas_rows: i64 = store
            .conn
            .query_row("SELECT COUNT(*) FROM actions", [], |r| r.get(0))?;
        assert_eq!(
            cas_rows, 0,
            "CAS must not commit any entry when ancestor audit rejects the build"
        );
        let audited_rows: i64 = store
            .conn
            .query_row("SELECT COUNT(*) FROM kernel_audited_oleans_auth", [], |r| r.get(0))?;
        assert_eq!(
            audited_rows, 0,
            "kernel_audited_oleans_auth must remain empty when ancestor audit rejects the build"
        );

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_p4_h4c_torn_and_zero_length_ephemeral_sidecars_fail_closed() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("p4_h4c_torn_sidecars");
        let proj = dir.join("proj");
        fs::create_dir_all(proj.join("Side"))?;
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            proj.join("lakefile.toml"),
            concat!(
                "name = \"side\"\n",
                "defaultTargets = [\"Side\"]\n",
                "[[lean_lib]]\n",
                "name = \"Side\"\n",
                "globs = [\"Side.+\"]\n",
            ),
        )?;
        fs::write(proj.join("Side/A.lean"), "def sideA : Nat := 11\n")?;
        fs::write(
            proj.join("Side/B.lean"),
            "import Side.A\ndef sideB : Nat := sideA + 1\n",
        )?;

        let mut store = TurboStore::open(Some(&dir.join("store")))?;
        let targets = vec!["Side.B".to_string()];
        build_project_modules_native(&mut store, &proj, &targets, "trusted", 0, false, true, None)?;

        let cfg = resolve_project_config(&proj)?;
        let dag = build_module_dag_with_trust(&cfg, &targets, false)?;
        let node_a = dag.nodes.get("Side.A").expect("Side.A in dag");
        let node_b = dag.nodes.get("Side.B").expect("Side.B in dag");
        let a_hash = PathBuf::from(format!("{}.hash", node_a.olean_path.display()));
        let a_trace = node_a.olean_path.with_extension("trace");
        let b_setup = module_setup_json_path(node_b);

        assert!(a_hash.is_file() && a_trace.is_file() && b_setup.is_file());
        let mut closure_cache = LakeClosureCache::default();
        assert!(
            root_module_lake_sidecars_current(&cfg, "Side.A"),
            "clean build sidecars must validate as current"
        );
        assert!(
            prebuilt_olean_export_info(&cfg, false, &node_a.olean_path, &mut closure_cache)
                .is_some(),
            "clean build export info must parse"
        );

        // 1. Zero-length `.olean.hash` must fail closed (rejected, never trusted).
        fs::write(&a_hash, b"")?;
        closure_cache = LakeClosureCache::default();
        assert!(
            !root_module_lake_sidecars_current(&cfg, "Side.A"),
            "zero-length .olean.hash must be rejected"
        );
        assert!(
            prebuilt_olean_export_info(&cfg, false, &node_a.olean_path, &mut closure_cache)
                .is_none(),
            "zero-length .olean.hash must fail closed in prebuilt_olean_export_info"
        );

        // Rebuilding must heal the torn `.olean.hash`.
        build_project_modules_native(&mut store, &proj, &targets, "trusted", 0, false, true, None)?;
        assert!(
            root_module_lake_sidecars_current(&cfg, "Side.A"),
            "rebuild must repair zero-length .olean.hash"
        );

        // 2. Zero-length and truncated/torn JSON `.trace` must fail closed.
        for bad_trace in [b"".as_slice(), b"{\"schemaVersion\":\"2025-".as_slice()] {
            fs::write(&a_trace, bad_trace)?;
            closure_cache = LakeClosureCache::default();
            assert!(
                !root_module_lake_sidecars_current(&cfg, "Side.A"),
                "torn/zero-length .trace ({} bytes) must be rejected",
                bad_trace.len()
            );
            assert!(
                prebuilt_olean_export_info(&cfg, false, &node_a.olean_path, &mut closure_cache)
                    .is_none(),
                "torn/zero-length .trace must fail closed in prebuilt_olean_export_info"
            );
        }

        // 3. Torn/zero-length `.setup.json` must be safely overwritten on rebuild.
        fs::write(&b_setup, b"")?;
        build_project_modules_native(&mut store, &proj, &targets, "trusted", 0, false, true, None)?;
        let repaired_setup: serde_json::Value = serde_json::from_slice(&fs::read(&b_setup)?)?;
        assert!(
            repaired_setup.is_object(),
            "rebuild must repair zero-length .setup.json into valid JSON"
        );
        assert!(
            root_module_lake_sidecars_current(&cfg, "Side.A"),
            "rebuild must repair torn .trace"
        );

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_per_file_artifact_hash_memo_cross_window_guards() -> Result<()> {
        let dir = make_temp_test_dir("per_file_hash_memo_guards");
        let file = dir.join("sample.olean");
        fs::write(&file, b"sample-olean-bytes")?;
        let cur_sig = path_regular_stat_sig_nofollow(&file)
            .ok_or_else(|| anyhow::anyhow!("stat sig missing"))?;
        if !crate::zygote::dev_records_subsecond_timestamps(&cur_sig) {
            let _ = fs::remove_dir_all(&dir);
            return Ok(());
        }
        let canon = canon_artifact_path_bytes(&file)
            .ok_or_else(|| anyhow::anyhow!("canon path missing"))?;

        // Construct a stat sig older than STAT_TRUST_WINDOW_NS without sleeping.
        let mut trusted_sig = cur_sig;
        trusted_sig.ctime_sec -= 10;
        assert!(olean_stat_sig_trusted_at(
            &trusted_sig,
            crate::zygote::wall_clock_ns()
        ));

        let entry = CachedArtifactFileHash {
            epoch: crate::TURBO_LEAN_BUILD_EPOCH.to_string(),
            canon_path_bytes: canon.clone(),
            stat: trusted_sig,
            blake3: [0u8; 32],
            lake_hash: 42,
            olean_magic_ok: true,
            olean_imports: None,
            sample_key: None,
        };
        // Insert under a stale window so every lookup exercises the cross-window branch.
        let stale_window = current_memo_window().wrapping_sub(1);
        let memo =
            freshness::PER_FILE_ARTIFACT_HASH_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
        memo.lock()
            .unwrap()
            .insert(canon.clone(), (stale_window, entry.clone()));

        // 1. Cross-window hit on local FS with trusted ctime succeeds.
        assert!(
            lookup_cached_artifact_file_hash(&file, trusted_sig, false, false).is_some(),
            "local FS with trusted ctime must hit across memo windows"
        );

        // 2. Cross-window hit on non-local FS fails closed.
        {
            let _non_local = crate::shm_cache::force_non_local_fs_for_test();
            assert!(
                lookup_cached_artifact_file_hash(&file, trusted_sig, false, false).is_none(),
                "non-local FS must not hit PER_FILE_ARTIFACT_HASH_MEMO across windows"
            );
        }

        // 3. Cross-window hit with an untrusted same-tick ctime fails closed.
        let mut fresh_sig = cur_sig;
        fresh_sig.ctime_sec = (crate::zygote::wall_clock_ns() / 1_000_000_000) as i64 + 60;
        let mut fresh_entry = entry;
        fresh_entry.stat = fresh_sig;
        memo.lock()
            .unwrap()
            .insert(canon.clone(), (stale_window, fresh_entry));
        assert!(
            lookup_cached_artifact_file_hash(&file, fresh_sig, false, false).is_none(),
            "untrusted same-tick ctime must not hit PER_FILE_ARTIFACT_HASH_MEMO across windows"
        );

        memo.lock().unwrap().remove(&canon);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// `app` (root module `App.Base`, check target `App/Top.lean`) on the path dependency `dep`
    /// (`Dep.Leaf`): a check runs the root import walk, the dependency Lake-trace walk and the
    /// replay walk over it. The target imports both modules, so the first level has two. `App/Extra`
    /// (unbuilt) imports `Dep`, which no module of `App/Top`'s closure imports.
    const IMPORT_PREFETCH_FIXTURE: &[(&str, &str)] = &[
        ("dep/lean-toolchain", "leanprover/lean4:v4.36.0\n"),
        ("dep/lakefile.toml", "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n"),
        ("dep/Dep.lean", "import Dep.Leaf\n"),
        ("dep/Dep/Leaf.lean", "def Dep.leafVal : Nat := 1\n"),
        ("app/lean-toolchain", "leanprover/lean4:v4.36.0\n"),
        (
            "app/lakefile.toml",
            "name = \"app\"\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n[[lean_lib]]\nname = \"App\"\nroots = [\"App.Base\"]\n",
        ),
        ("app/App/Base.lean", "import Dep.Leaf\ndef App.base : Nat := Dep.leafVal + 1\n"),
        ("app/App/Top.lean", "import App.Base\nimport Dep.Leaf\ntheorem App.top : App.base = 2 := rfl\n"),
        ("app/App/Extra.lean", "import Dep\n"),
    ];

    struct PrefetchFixture {
        app: PathBuf,
        dep: PathBuf,
        targets: [PathBuf; 1],
        /// The two `.olean`s and their companions present after the build.
        artifacts: Vec<PathBuf>,
        sources: [PathBuf; 2],
        /// A file beside the packages that no walk and no prefetch reads (see [`plant_memo_marker`]).
        marker: PathBuf,
    }

    /// Wait out the stat trust window, so the memos may store what was written before (a prefetch
    /// that stores nothing proves nothing).
    fn age_past_stat_trust_window() {
        let ns = crate::zygote::STAT_TRUST_WINDOW_NS as u64 + 100_000_000;
        std::thread::sleep(std::time::Duration::from_nanos(ns));
    }

    /// [`IMPORT_PREFETCH_FIXTURE`] built with Lake once per test process, for each test to copy.
    enum PrefetchTemplate {
        Built(PathBuf),
        /// No `lake` runs in the fixture's `app/`, for this reason.
        NoLake(String),
        Failed(String),
    }

    /// Left in place for the life of the test process.
    static IMPORT_PREFETCH_TEMPLATE: std::sync::OnceLock<PrefetchTemplate> = std::sync::OnceLock::new();

    fn build_import_prefetch_template() -> PrefetchTemplate {
        let dir = make_temp_test_dir("import_prefetch_template");
        let built = (|| -> Result<Option<String>> {
            for (rel, body) in IMPORT_PREFETCH_FIXTURE {
                let path = dir.join(rel);
                fs::create_dir_all(path.parent().unwrap())?;
                fs::write(path, body)?;
            }
            // From `app/`, so that elan resolves the fixture's own `lean-toolchain`, not whatever
            // the test process's directory or the default toolchain would select.
            match Command::new("lake").arg("--version").current_dir(dir.join("app")).output() {
                Ok(out) if out.status.success() => {}
                Ok(out) => {
                    let stderr = String::from_utf8_lossy(&out.stderr);
                    return Ok(Some(format!("`lake --version` failed ({}): {}", out.status, stderr.trim())));
                }
                Err(e) => return Ok(Some(format!("no `lake` on PATH ({e})"))),
            }
            let out = Command::new("lake")
                .args(["build", "App"])
                .env("LEAN_NUM_THREADS", "2")
                .current_dir(dir.join("app"))
                .output()?;
            anyhow::ensure!(out.status.success(), "lake build App: {}", String::from_utf8_lossy(&out.stderr));
            Ok(None)
        })();
        if !matches!(built, Ok(None)) {
            let _ = fs::remove_dir_all(&dir);
        }
        match built {
            Ok(None) => PrefetchTemplate::Built(dir),
            Ok(Some(why)) => PrefetchTemplate::NoLake(why),
            Err(e) => PrefetchTemplate::Failed(format!("{e:#}")),
        }
    }

    /// Whether an import prefetch test that cannot run fails instead of skipping: on GitHub runners
    /// (`GITHUB_ACTIONS=true`; every job here that runs the Rust tests installs the Lean toolchain
    /// first), and anywhere with `TURBO_LEAN_REQUIRE_LAKE_TESTS=1`. A bare `CI` is set by many
    /// systems, and other tests change it while they run.
    fn lake_tests_required() -> bool {
        let is = |key: &str, value: &str| std::env::var_os(key).is_some_and(|v| v.to_str() == Some(value));
        is("TURBO_LEAN_REQUIRE_LAKE_TESTS", "1") || is("GITHUB_ACTIONS", "true")
    }

    /// A copy of the built [`IMPORT_PREFETCH_FIXTURE`] in `dir`, aged. Without a `lake` that runs in
    /// the fixture's `app/` it is `None` (said on stderr), or an error where
    /// [`lake_tests_required`], so that no prefetch test passes there without having run.
    fn import_prefetch_fixture(dir: &Path) -> Result<Option<PrefetchFixture>> {
        let template = match IMPORT_PREFETCH_TEMPLATE.get_or_init(build_import_prefetch_template) {
            PrefetchTemplate::Built(template) => template,
            PrefetchTemplate::NoLake(why) => {
                anyhow::ensure!(!lake_tests_required(), "the import prefetch tests need `lake` here: {why}");
                eprintln!("skipping {}: {why}", dir.display());
                return Ok(None);
            }
            PrefetchTemplate::Failed(e) => anyhow::bail!("{e}"),
        };
        // `cp -a` keeps each file's mtime as Lake left it, which the walks compare. The `.trace`
        // files name the template's sources, but only their hashes are read.
        for part in ["app", "dep"] {
            let out = Command::new("cp").arg("-a").arg(template.join(part)).arg(dir.join(part)).output()?;
            anyhow::ensure!(out.status.success(), "cp -a {part}: {}", String::from_utf8_lossy(&out.stderr));
        }
        fs::write(dir.join("memo-marker"), "marker\n")?;
        age_past_stat_trust_window();
        prefetch_fixture_at(dir).map(Some)
    }

    /// The [`PrefetchFixture`] already built in `dir`.
    fn prefetch_fixture_at(dir: &Path) -> Result<PrefetchFixture> {
        let (app, dep) = (fs::canonicalize(dir.join("app"))?, fs::canonicalize(dir.join("dep"))?);
        let artifacts = [app.join(".lake/build/lib/lean/App/Base.olean"), dep.join(".lake/build/lib/lean/Dep/Leaf.olean")]
            .iter()
            .flat_map(|o| olean_artifact_paths(o).map(|(_, p)| p))
            .filter(|p| p.is_file())
            .collect();
        Ok(PrefetchFixture {
            targets: [app.join("App/Top.lean")],
            sources: [app.join("App/Base.lean"), dep.join("Dep/Leaf.lean")],
            marker: fs::canonicalize(dir)?.join("memo-marker"),
            artifacts,
            app,
            dep,
        })
    }

    /// Put an entry for the fixture's marker file in the process memo. A reset (another test
    /// thread's included) clears the memos and the entry with them, while the walks only advance the
    /// memo window, which a lookup of an aged file outlives: so [`memos_kept`] tells afterwards
    /// whether the prefetch's entries were still there for the walks.
    fn plant_memo_marker(fx: &PrefetchFixture) -> Result<()> {
        let window = current_memo_window();
        hash_single_artifact_file_cached(&fx.marker, false, false)?;
        // A reset meanwhile also moves the window, which the caller's `in_one_window` retries.
        anyhow::ensure!(memos_kept(fx) || current_memo_window() != window, "the memo marker was not stored");
        Ok(())
    }

    fn memos_kept(fx: &PrefetchFixture) -> bool {
        let hit = |sig| lookup_cached_artifact_file_hash(&fx.marker, sig, false, false);
        path_regular_stat_sig_nofollow(&fx.marker).and_then(hit).is_some()
    }

    /// Reach the fixture's dependency through `app/.lake/packages/dep`, a link to `dep`, the way a
    /// shared packages cache is linked in. Untrusted verification rejects the `../dep` manifest
    /// entry whatever the environment; this one it accepts only while
    /// `TURBO_LEAN_TRUSTED_PACKAGES_DIR` covers `dep`.
    fn link_dep_through_packages_dir(fx: &PrefetchFixture) -> Result<()> {
        let packages = fx.app.join(".lake/packages");
        fs::create_dir_all(&packages)?;
        std::os::unix::fs::symlink(&fx.dep, packages.join("dep"))?;
        let path = fx.app.join("lake-manifest.json");
        let mut manifest: serde_json::Value = serde_json::from_slice(&fs::read(&path)?)?;
        let one = manifest["packages"].as_array().is_some_and(|p| p.len() == 1 && p[0].is_object());
        anyhow::ensure!(one, "one manifest package expected: {manifest}");
        manifest["packages"][0]["dir"] = serde_json::json!(".lake/packages/dep");
        fs::write(&path, serde_json::to_vec_pretty(&manifest)?)?;
        Ok(())
    }

    /// Every memo entry the walks would be served for the fixture's files describes the bytes on
    /// disk. Returns how many artifacts had a per-file entry.
    fn assert_memos_match_disk(fx: &PrefetchFixture) -> Result<usize> {
        let mut entries = 0;
        for p in &fx.artifacts {
            let Some(hit) = path_regular_stat_sig_nofollow(p)
                .and_then(|sig| lookup_cached_artifact_file_hash(p, sig, false, false))
            else {
                continue;
            };
            let bytes = fs::read(p)?;
            assert_eq!(hit.blake3, *blake3::hash(&bytes).as_bytes(), "memo entry for `{}`", p.display());
            if p.extension().is_some_and(|e| e == "olean") {
                let header = parse_olean_binary_imports(&bytes);
                assert_eq!(hit.olean_imports, header, "memo imports for `{}`", p.display());
            }
            entries += 1;
        }
        for src in &fx.sources {
            let (analysis, text) = (load_source_analysis_cached(src)?, fs::read_to_string(src)?);
            assert_eq!(analysis.blake3, *blake3::hash(text.as_bytes()).as_bytes(), "{}", src.display());
            assert_eq!(analysis.header, parse_header_info(&text), "{}", src.display());
        }
        Ok(entries)
    }

    /// Fixture artifacts with a process memo entry (no shm read).
    fn memo_entries(fx: &PrefetchFixture) -> usize {
        let hit = |p: &PathBuf| path_regular_stat_sig_nofollow(p).and_then(|s| lookup_cached_artifact_file_hash(p, s, false, false));
        fx.artifacts.iter().filter(|p| hit(p).is_some()).count()
    }

    /// `f` in a fresh memo window, again (at most 8 times) while another test thread's reset moves
    /// the window inside it: a reset clears the process memos and ends the prefetch's window.
    fn in_one_window<T>(mut f: impl FnMut() -> Result<T>) -> Result<T> {
        for _ in 0..8 {
            reset_lake_inputs_tag_memo();
            let window = current_memo_window();
            let out = f()?;
            if current_memo_window() == window {
                return Ok(out);
            }
        }
        anyhow::bail!("the memo window moved during every attempt")
    }

    /// Workers follow `--jobs`, then `TURBO_LEAN_JOBS`, then the memory governor, at most 8 and the
    /// host's CPUs, and concurrent calls share one budget.
    #[test]
    fn import_prefetch_workers_follow_jobs_then_turbo_lean_jobs_and_share_one_budget() {
        let _env_guard = native_build_env_guard();
        let cpus = std::thread::available_parallelism().map_or(1, |n| n.get());
        let _jobs = ScopedEnvVar::set("TURBO_LEAN_JOBS", "1");
        let _memory = ScopedEnvVar::set("TURBO_LEAN_MAX_MEMORY_MB", "65536");
        let cap = cpus.min(8);
        for (jobs, want) in [("1", 1), ("3", 3.min(cpus)), ("100000", cap), ("", cap), ("0", cap), ("x", cap)] {
            std::env::set_var("TURBO_LEAN_JOBS", jobs);
            assert_eq!(import_prefetch_workers(None), want, "TURBO_LEAN_JOBS={jobs:?}");
            assert_eq!(import_prefetch_workers(Some(1)), 1, "--jobs 1 wins over TURBO_LEAN_JOBS={jobs:?}");
            assert_eq!(import_prefetch_workers(Some(2)), 2.min(cpus), "TURBO_LEAN_JOBS={jobs:?}");
            assert_eq!(import_prefetch_workers(Some(100_000)), cap, "--jobs is capped too");
            assert_eq!(import_prefetch_workers(Some(0)), want, "--jobs 0 is unset");
        }
        std::env::remove_var("TURBO_LEAN_JOBS");
        // Unset, the memory governor sizes it: 512 MiB per worker, so 512 MiB in all is no prefetch.
        for (mb, want) in [("65536", cap), ("1024", 2.min(cap)), ("512", 1)] {
            std::env::set_var("TURBO_LEAN_MAX_MEMORY_MB", mb);
            assert_eq!(import_prefetch_workers(None), want, "TURBO_LEAN_MAX_MEMORY_MB={mb}");
        }
        // Concurrent calls share one budget; fewer than two free means no prefetch.
        let leased = std::sync::atomic::AtomicUsize::new(0);
        let lease = |want| prefetch::lease_from(&leased, 8, want);
        let (a, b, c) = (lease(6), lease(6), lease(6));
        assert_eq!((a.workers, b.workers, c.workers), (6, 2, 0));
        drop(a);
        assert_eq!(lease(6).workers, 6, "a dropped lease returns its workers");
        assert_eq!(lease(1).workers, 0, "one worker is no prefetch");
        drop((b, c));
        assert_eq!(leased.load(Ordering::SeqCst), 0);
    }

    /// The prefetch decides nothing. On a passing fixture and on fixtures that fail closed (a
    /// corrupt dependency `.trace`, a corrupt `.olean` header, a corrupt or missing dependency
    /// `.ilean`, an edited dependency source), both walks of `prepare_check_imports` return the same counts and
    /// errors with it (on worker threads) and without it (the refresh's `--jobs 1`) and leave the
    /// same cone rows, and every memo entry it stored describes the bytes on disk. Each side has its
    /// own store and shm staging directory, and the two take turns running first on the shared
    /// tree. `TURBO_LEAN_JOBS` sizes other pools too (the replay and audit workers), so it is `1` on
    /// both sides, and the prefetch is the only difference.
    #[test]
    fn import_prefetch_leaves_import_refresh_and_replay_outcomes_unchanged() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let _bwrap_guard = BWRAP_TEST_ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        // Opted out of worktree linking, stale imports fail closed by name instead of being
        // rebuilt, so both sides check the same bytes.
        let _opt_out = ScopedEnvVar::set("TURBO_LEAN_NO_WORKTREE_LINK", "1");
        let dir = make_temp_test_dir("import_prefetch_equiv");
        let Some(fx) = import_prefetch_fixture(&dir)? else {
            return Ok(());
        };
        // Only on a local filesystem does an entry outlive its memo window; elsewhere the walks,
        // which advance the window, never run on the prefetch's entries.
        if !crate::shm_cache::path_is_on_local_fs(&fx.app) {
            anyhow::ensure!(!lake_tests_required(), "`{}` is not on a local filesystem", fx.app.display());
            eprintln!("skipping {}: not on a local filesystem", dir.display());
            return Ok(());
        }
        // Each side's store and shm staging directory, of generation `n`: a pair on fresh stores
        // that runs again (see `compare`) runs on new ones.
        let sides = std::cell::RefCell::new(Vec::new());
        let open = |n: usize| -> Result<()> {
            let mut sides = sides.borrow_mut();
            sides.clear();
            for side in ["off", "on"] {
                let store = TurboStore::open(Some(&dir.join(format!("store_{side}_{n}"))))?;
                sides.push((store, dir.join(format!("shm_{side}_{n}"))));
            }
            Ok(())
        };
        open(0)?;
        // Both walks, run independently so that a refresh failure does not hide the replay
        // outcome. Returns the outcome, how many artifact entries the prefetch stored, what a
        // second prefetch in its window visited, and whether the process memos were kept from the
        // prefetch to the end of the walks (a reset in between turns the on side into an off side).
        let run = |side: usize| -> Result<(String, usize, ImportPrefetchReport, bool)> {
            let sides = sides.borrow();
            let (store, staging) = &sides[side];
            let _staging = ScopedEnvVar::set("TURBO_LEAN_STAGING_DIR", &staging.to_string_lossy());
            let _jobs = ScopedEnvVar::set("TURBO_LEAN_JOBS", "1");
            // The reset clears the process memos, so the off side never reads what the previous
            // on side's prefetch stored.
            let (report, repeat, stored) = in_one_window(|| {
                assert_eq!(memo_entries(&fx), 0, "side {side} starts on empty process memos");
                plant_memo_marker(&fx)?;
                if side == 0 {
                    return Ok(Default::default());
                }
                let report = prefetch_import_closure(&fx.app, &fx.targets, 4);
                let repeat = prefetch_import_closure(&fx.app, &fx.targets, 4);
                Ok((report, repeat, assert_memos_match_disk(&fx)?))
            })?;
            if side == 1 {
                assert!(report.workers == 4 && report.widest >= 2, "{report:?}");
            }
            let jobs = Some(if side == 0 { 1 } else { 4 });
            let refresh = lake_build::ensure_project_imports_fresh_for_check_with_options(&fx.app, &fx.targets, false, jobs)
                .map_err(|e| format!("{e:#}"));
            let replay = ensure_imported_oleans_replayed(store, &fx.app, &fx.targets)
                .map_err(|e| format!("{e:#}"));
            let rows: i64 =
                store.conn.query_row("SELECT COUNT(*) FROM verified_import_cones", [], |r| r.get(0))?;
            let kept = memos_kept(&fx);
            Ok((format!("refresh={refresh:?} replay={replay:?} cone_rows={rows}"), stored, repeat, kept))
        };
        // The sides share the project tree, so each pair runs in the other order than the one
        // before. A pair whose on side lost the prefetch's entries before its walks ended runs
        // again, so that both sides keep the same history; one on fresh stores runs again on new
        // ones.
        let mut on_first = false;
        let mut compare = |label: &str, fresh: bool| -> Result<(String, usize, ImportPrefetchReport)> {
            on_first = !on_first;
            for generation in 1..=8 {
                let ((off, ..), (on, stored, repeat, kept)) = if on_first {
                    let on = run(1)?;
                    (run(0)?, on)
                } else {
                    (run(0)?, run(1)?)
                };
                if kept {
                    assert_eq!(off, on, "{label}: the prefetch changed an outcome");
                    return Ok((on, stored, repeat));
                }
                if fresh {
                    open(generation)?;
                }
            }
            anyhow::bail!("{label}: in every attempt the prefetch's entries were gone before the walks ended")
        };
        let (fresh, _, fresh_repeat) = compare("fresh stores", true)?;
        let (warm, stored, warm_repeat) = compare("warm stores", false)?;
        assert!(warm.starts_with("refresh=Ok(0) replay=Ok(0)") && fresh != warm, "{fresh}\n{warm}");
        assert!(stored >= 4, "the prefetch stored the closure's artifacts: {stored}");
        // On the passing fixture every `.olean` is read, so a second call visits nothing. (A
        // fail-closed case leaves an unreadable `.olean` unrecorded, and a second call tries it again.)
        let none = ImportPrefetchReport::default();
        assert_eq!((fresh_repeat, warm_repeat), (none, none), "each module once per root and window");

        let leaf = fx.dep.join(".lake/build/lib/lean/Dep/Leaf.olean");
        // `None` removes the file. The source edit goes last: it leaves the source newer.
        type ByteEdit = fn(&mut Vec<u8>);
        let cases: [(&str, PathBuf, Option<ByteEdit>); 5] = [
            ("corrupt dependency trace", leaf.with_extension("trace"), Some(|b| *b = b"{ x".to_vec())),
            ("corrupt olean header", fx.artifacts[0].clone(), Some(|b| b[0] ^= 0xff)),
            ("corrupt dependency ilean", leaf.with_extension("ilean"), Some(|b| b.truncate(b.len() / 2))),
            ("missing dependency ilean", leaf.with_extension("ilean"), None),
            ("edited dependency source", fx.sources[1].clone(), Some(|b| b.extend(b"--\n"))),
        ];
        for (label, path, edit) in cases {
            let original = fs::read(&path)?;
            match edit {
                Some(edit) => {
                    let mut bytes = original.clone();
                    edit(&mut bytes);
                    fs::write(&path, &bytes)?;
                }
                None => fs::remove_file(&path)?,
            }
            age_past_stat_trust_window();
            let (outcome, _, _) = compare(label, false)?;
            assert_ne!(outcome, warm, "{label}: the fixture must change an outcome");
            fs::write(&path, &original)?;
        }
        crate::zygote::purge_snapshot_dir(&dir);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// A file rewritten after the prefetch stored its entry, inside the prefetch's memo window and
    /// with that entry in the process memo only, is read again: the source analysis and the replay
    /// digest follow the new bytes. With `TURBO_LEAN_JOBS=1` the prefetch stores nothing. Under the
    /// untrusted shm bypass it rejects the dependency linked in from outside the checkout unless
    /// `TURBO_LEAN_TRUSTED_PACKAGES_DIR` covers it, and its workers store nothing in the shm cache.
    #[test]
    fn import_prefetch_entries_are_reread_after_a_rewrite() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("import_prefetch_rewrite");
        let Some(fx) = import_prefetch_fixture(&dir)? else {
            return Ok(());
        };
        link_dep_through_packages_dir(&fx)?;
        let _staging = ScopedEnvVar::set("TURBO_LEAN_STAGING_DIR", &dir.join("shm").to_string_lossy());
        let jobs = ScopedEnvVar::set("TURBO_LEAN_JOBS", "1");
        reset_lake_inputs_tag_memo();
        let report = prefetch_import_closure(&fx.app, &fx.targets, import_prefetch_workers(None));
        assert_eq!(report, ImportPrefetchReport::default());
        assert_eq!(assert_memos_match_disk(&fx)?, 0, "TURBO_LEAN_JOBS=1 must not prefetch");
        drop(jobs);

        // Under untrusted verification the configuration follows the untrusted rules: the
        // dependency outside the checkout is rejected until a trusted packages dir covers it. Then
        // each worker re-enters the bypass: the entries reach the process memos only. Without the
        // bypass they reach the shm cache too.
        let in_shm = |fx: &PrefetchFixture| {
            reset_lake_inputs_tag_memo();
            let sigs = fx.artifacts.iter().filter_map(|p| Some((p, path_regular_stat_sig_nofollow(p)?)));
            sigs.filter(|(p, sig)| lookup_cached_artifact_file_hash(p, *sig, false, true).is_some()).count()
        };
        // The last pass is under the bypass with `dep` trusted, so the prefetch's entries are in the
        // process memo only: there files are rewritten and read again in the prefetch's memo window.
        // Each pass has its own shm staging directory.
        let leaf = fx.dep.join(".lake/build/lib/lean/Dep/Leaf.olean");
        for (bypass, trusted) in [(true, None), (false, None), (true, Some(&dir))] {
            let staging = dir.join(format!("shm_{bypass}_{}", trusted.is_some()));
            let _staging = ScopedEnvVar::set("TURBO_LEAN_STAGING_DIR", &staging.to_string_lossy());
            // `None` is no trusted packages dir, whatever the caller's environment says.
            let _trusted = match trusted {
                Some(d) => ScopedEnvVar::set("TURBO_LEAN_TRUSTED_PACKAGES_DIR", &d.to_string_lossy()),
                None => ScopedEnvVar::unset("TURBO_LEAN_TRUSTED_PACKAGES_DIR"),
            };
            let (rewrite, mut attempt) = (trusted.is_some(), 0);
            let (report, stored, digest) = in_one_window(|| {
                attempt += 1;
                if rewrite && attempt > 1 {
                    // The previous attempt's rewrites are inside the stat trust window, where no
                    // entry is stored.
                    age_past_stat_trust_window();
                }
                let _guard = bypass.then(crate::shm_cache::enter_untrusted_shm_bypass);
                let report = prefetch_import_closure(&fx.app, &fx.targets, 4);
                let stored = memo_entries(&fx);
                let reread = rewrite && stored == fx.artifacts.len();
                Ok((report, stored, if reread { Some(reread_after_a_rewrite(&fx)?) } else { None }))
            })?;
            if bypass && trusted.is_none() {
                assert_eq!((report, stored), (ImportPrefetchReport::default(), 0), "`dep` is outside the checkout");
                continue;
            }
            assert!(report.workers == 4 && report.widest >= 2, "{report:?}");
            assert_eq!(stored, fx.artifacts.len(), "all artifacts prefetched");
            assert_memos_match_disk(&fx)?;
            let want = if bypass { 0 } else { fx.artifacts.len() };
            assert_eq!(in_shm(&fx), want, "shm entries with bypass={bypass}");
            if let Some(digest) = digest {
                // `in_shm` reset the memos, and under the bypass nothing is read from shm.
                let _bypass = crate::shm_cache::enter_untrusted_shm_bypass();
                assert_eq!(digest, compute_replayed_olean_ilean_digest(&leaf)?, "no memo, no shm");
            }
        }
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// Rewrite, once the prefetch stored their entries, a source and a companion so that each
    /// grows, and the other source and companion at the same size (one digit changes, so only the
    /// stat's times tell the new bytes from the old), and read each again. A rewrite repeated by a
    /// later attempt changes the bytes again. Returns the replay digest of the rewritten `Dep.Leaf`.
    fn reread_after_a_rewrite(fx: &PrefetchFixture) -> Result<String> {
        let leaf = fx.dep.join(".lake/build/lib/lean/Dep/Leaf.olean");
        let before = load_source_analysis_cached(&fx.sources[0])?;
        let before_digest = compute_replayed_olean_ilean_digest(&leaf)?;
        let text = fs::read_to_string(&fx.sources[0])?;
        fs::write(&fx.sources[0], format!("import Dep\n{text}"))?;
        let ilean = leaf.with_extension("ilean");
        let mut bytes = fs::read(&ilean)?;
        bytes.push(b'\n');
        fs::write(&ilean, &bytes)?;
        assert_memos_match_disk(fx)?;
        let after = load_source_analysis_cached(&fx.sources[0])?;
        assert!(after.blake3 != before.blake3 && after.header.imports.iter().any(|m| m == "Dep"));
        let digest = compute_replayed_olean_ilean_digest(&leaf)?;
        assert_ne!(digest, before_digest, "the rewritten `.ilean` is read again");
        let base = fx.app.join(".lake/build/lib/lean/App/Base.olean");
        let (src_before, base_before) = (load_source_analysis_cached(&fx.sources[1])?, compute_replayed_olean_ilean_digest(&base)?);
        for path in [&fx.sources[1], &base.with_extension("ilean")] {
            let mut bytes = fs::read(path)?;
            let digit = bytes.iter().position(u8::is_ascii_digit).ok_or_else(|| anyhow::anyhow!("no digit in `{}`", path.display()))?;
            bytes[digit] = b'0' + (bytes[digit] - b'0' + 1) % 10;
            fs::write(path, &bytes)?;
        }
        assert_ne!(load_source_analysis_cached(&fx.sources[1])?.blake3, src_before.blake3, "a same-size source rewrite is read again");
        assert_ne!(compute_replayed_olean_ilean_digest(&base)?, base_before, "a same-size `.ilean` rewrite is read again");
        Ok(digest)
    }

    /// A module whose `.olean` a call read is visited once per root and memo window, whatever the
    /// targets: a directory check after a single-file check visits only the part of the closure the
    /// first did not (here `Dep`, which has no `.olean`, so every call visits it). A rebuilt
    /// `.olean` is read again. `--jobs 1` turns the refresh's prefetch off whatever
    /// `TURBO_LEAN_JOBS` says, and a refresh's prefetch that runs is the `import_prefetch` phase.
    #[test]
    fn import_prefetch_visits_each_module_once_per_window_and_follows_jobs() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("import_prefetch_visits");
        let Some(fx) = import_prefetch_fixture(&dir)? else {
            return Ok(());
        };
        let _staging = ScopedEnvVar::set("TURBO_LEAN_STAGING_DIR", &dir.join("shm").to_string_lossy());
        let _jobs = ScopedEnvVar::set("TURBO_LEAN_JOBS", "8");
        let (top, both) = (&fx.targets[..], [fx.targets[0].clone(), fx.app.join("App/Extra.lean")]);
        let base = fx.app.join(".lake/build/lib/lean/App/Base.olean");
        let visits = in_one_window(|| {
            let calls: [&[PathBuf]; 4] = [top, &both, &both, top];
            let visits = calls.map(|targets| prefetch_import_closure(&fx.app, targets, 4).modules);
            // The same bytes, a new stat: as after a rebuild.
            fs::write(&base, fs::read(&base)?)?;
            Ok((visits, prefetch_import_closure(&fx.app, top, 4).modules))
        })?;
        assert_eq!(visits, ([2, 1, 1, 0], 1), "modules visited by each call, then after the rebuild");
        let (off, then) = in_one_window(|| {
            let off = prefetch_import_closure_for_refresh(&fx.app, top, Some(1));
            Ok((off, prefetch_import_closure(&fx.app, top, 4)))
        })?;
        assert_eq!((off, then.modules), (ImportPrefetchReport::default(), 2), "--jobs 1 visits nothing");
        if std::thread::available_parallelism().map_or(1, |n| n.get()) < 2 {
            eprintln!("skipping the --jobs 4 half: one CPU caps the prefetch at one worker");
        } else {
            // Another test's prefetch may hold the process budget for a moment, and then this one
            // does not run, so it may need a few tries.
            let timer = crate::phase_timing::PhaseTimer::new();
            let mut ran = None;
            for _ in 0..20 {
                let (on, then) = in_one_window(|| {
                    let _timer = crate::phase_timing::activate_phase_timer(&timer);
                    let on = prefetch_import_closure_for_refresh(&fx.app, top, Some(4));
                    Ok((on, prefetch_import_closure(&fx.app, top, 4)))
                })?;
                if on.workers > 0 {
                    ran = Some((on, then));
                    break;
                }
                std::thread::sleep(std::time::Duration::from_millis(100));
            }
            let (on, then) = ran.ok_or_else(|| anyhow::anyhow!("--jobs 4 never ran: the prefetch worker budget stayed busy"))?;
            assert_eq!((on.modules, then), (2, ImportPrefetchReport::default()), "{on:?}");
            assert!(timer.finish().phases_ms.contains_key("import_prefetch"));
        }
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// A panic while prefetching one module, raised while its worker holds the package's flock (no
    /// companion bytes are known to panic there: a corrupt `.ilean` is hashed like any other), is
    /// caught on its worker: the call returns with the other module's entries stored, no memo lock
    /// and not the process-wide publication mutex is poisoned, the flock is free again, the walks'
    /// own miss path still reads the companions (the corrupt one too), the module is visited again
    /// by the next call in the same memo window, also when it is reached only through a module
    /// that call does not read again, the walks answer, and a later request (a new memo window)
    /// prefetches the whole closure again.
    #[test]
    fn import_prefetch_survives_a_panic_in_one_module() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let _opt_out = ScopedEnvVar::set("TURBO_LEAN_NO_WORKTREE_LINK", "1");
        let dir = make_temp_test_dir("import_prefetch_panic");
        let Some(fx) = import_prefetch_fixture(&dir)? else {
            return Ok(());
        };
        let _staging = ScopedEnvVar::set("TURBO_LEAN_STAGING_DIR", &dir.join("shm").to_string_lossy());
        let panic_at = |at: Option<&str>| {
            *PREFETCH_PANIC_AT.lock().unwrap_or_else(|e| e.into_inner()) = at.map(|m| (fx.app.clone(), m.into()));
        };
        let leaf_ilean = fx.dep.join(".lake/build/lib/lean/Dep/Leaf.ilean");
        let ilean = fs::read(&leaf_ilean)?;
        fs::write(&leaf_ilean, &ilean[..ilean.len() / 2])?;
        age_past_stat_trust_window();
        let first = in_one_window(|| {
            panic_at(Some("App.Base"));
            let (report, stored) = (prefetch_import_closure(&fx.app, &fx.targets, 4), memo_entries(&fx));
            panic_at(None);
            let retry = prefetch_import_closure(&fx.app, &fx.targets, 4).modules;
            Ok((report, stored, retry, memo_entries(&fx)))
        });
        panic_at(None);
        let (report, stored, retry, after) = first?;
        assert!(report.modules == 2 && stored > 0 && stored < fx.artifacts.len(), "{report:?} {stored}");
        assert_eq!((retry, after), (1, fx.artifacts.len()), "the panicked module is visited again");
        assert!(!freshness::PER_FILE_ARTIFACT_HASH_MEMO.get().is_some_and(|m| m.is_poisoned()));
        assert!(!publish::PUBLISH_LOCK.get().is_some_and(|m| m.is_poisoned()), "the publication mutex");
        // The package flock is free: an exclusive take of the same locks the prefetch takes (the
        // package directory and its legacy lock file, when there is one) returns.
        let (app, (tx, rx)) = (fx.app.clone(), std::sync::mpsc::channel());
        std::thread::spawn(move || {
            let _ = tx.send(crate::shm_cache::acquire_publish_flock(&app, true, true).map(drop).map_err(|e| e.to_string()));
        });
        let freed = rx.recv_timeout(std::time::Duration::from_secs(20));
        assert!(matches!(freed, Ok(Ok(()))), "the package flock is still held: {freed:?}");
        for olean in [fx.app.join(".lake/build/lib/lean/App/Base.olean"), leaf_ilean.with_extension("olean")] {
            let specs: Vec<_> = olean_artifact_paths(&olean).into_iter().map(|(t, p)| (t, p, t == "olean")).collect();
            // A fresh window has no memo entry, and `allow_shm = false` reads no shm one: a miss.
            let miss = in_one_window(|| {
                let got = resolve_artifact_bundle_hashes(&olean, &specs, false, false, true, None, true, false);
                Ok(got.map(|_| ()).map_err(|e| format!("{e:#}")))
            })?;
            assert_eq!(miss, Ok(()), "the walks' miss path for `{}`", olean.display());
        }
        // `App/OnlyBase.lean` reaches `Dep.Leaf` only through `App.Base`: with the panic at
        // `Dep.Leaf`, `App.Base` is recorded, and the next call passes through it to `Dep.Leaf`.
        let only_base = [fx.app.join("App/OnlyBase.lean")];
        fs::write(&only_base[0], "import App.Base\n")?;
        let transitive = in_one_window(|| {
            // A new shm staging directory each window: were every companion's entry found there,
            // `Dep.Leaf`'s worker would take no flock and never reach the panic raised under it.
            let cold = dir.join(format!("shm_transitive_{}", current_memo_window()));
            let _cold = ScopedEnvVar::set("TURBO_LEAN_STAGING_DIR", &cold.to_string_lossy());
            panic_at(Some("Dep.Leaf"));
            let first = prefetch_import_closure(&fx.app, &only_base, 4).modules;
            panic_at(None);
            Ok((first, prefetch_import_closure(&fx.app, &only_base, 4).modules, memo_entries(&fx)))
        });
        panic_at(None);
        assert_eq!(transitive?, (2, 1, fx.artifacts.len()), "`Dep.Leaf` is visited again through `App.Base`");
        fs::write(&leaf_ilean, &ilean)?;
        age_past_stat_trust_window();
        let store = TurboStore::open(Some(&dir.join("store")))?;
        lake_build::ensure_project_imports_fresh_for_check(&fx.app, &fx.targets)?;
        ensure_imported_oleans_replayed(&store, &fx.app, &fx.targets)?;
        let again = in_one_window(|| Ok((prefetch_import_closure(&fx.app, &fx.targets, 4).modules, memo_entries(&fx))))?;
        assert_eq!(again, (2, fx.artifacts.len()), "the next request prefetches everything");
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// The per-file hash and source analysis shm entries under `staging` for the files of the
    /// fixture's packages. `TURBO_LEAN_STAGING_DIR` is set for the whole process, so another test
    /// thread's entries can land under `staging` too; those are left out.
    fn shm_entries(staging: &Path) -> BTreeSet<String> {
        let names = |ns: &'static str| {
            let entries = fs::read_dir(staging.join(ns)).into_iter().flatten().flatten();
            entries.map(move |e| format!("{ns}/{}", e.file_name().to_string_lossy()))
        };
        names(SHM_FILE_HASH_NAMESPACE).chain(names(SHM_SRC_ANALYSIS_NAMESPACE)).collect()
    }

    /// Set in a child process that runs one prefetch test alone on a fixture its parent prepared
    /// (see [`run_prefetch_test_in_child`]): that fixture's directory.
    const PREFETCH_CHILD: &str = "TURBO_LEAN_TEST_PREFETCH_CHILD";
    const PREFETCH_CHILD_PASSED: &str = "PREFETCH-CHILD-PASSED";

    /// The fixture directory, when this process is such a child.
    fn prefetch_child_dir() -> Option<PathBuf> {
        std::env::var_os(PREFETCH_CHILD).map(PathBuf::from)
    }

    /// How long a child of [`run_prefetch_test_in_child`] may run. Its fixture is built before it
    /// starts, and it finishes in well under a minute.
    const PREFETCH_CHILD_DEADLINE: std::time::Duration = std::time::Duration::from_secs(300);

    /// Run `test` of this module alone in a child process on the fixture in `dir`, with `envs` set.
    /// The memos, the worker budget and `TURBO_LEAN_STAGING_DIR` are process-wide, and in the child
    /// no other test shares them. The child must print [`PREFETCH_CHILD_PASSED`]. One still running
    /// after [`PREFETCH_CHILD_DEADLINE`] is killed and the test fails. Its output goes to files in
    /// `dir`, so a process it started that outlives it cannot hold a pipe open.
    fn run_prefetch_test_in_child(test: &str, dir: &Path, envs: &[(&str, std::ffi::OsString)]) -> Result<()> {
        let (out_path, err_path) = (dir.join("prefetch-child.stdout"), dir.join("prefetch-child.stderr"));
        let mut child = Command::new(std::env::current_exe()?)
            .args(["--exact", &format!("module_builder::tests::{test}"), "--nocapture"])
            .env(PREFETCH_CHILD, dir)
            .envs(envs.iter().cloned())
            .stdin(std::process::Stdio::null())
            .stdout(fs::File::create(&out_path)?)
            .stderr(fs::File::create(&err_path)?)
            .spawn()?;
        let started = Instant::now();
        let status = loop {
            if let Some(status) = child.try_wait()? {
                break Some(status);
            }
            if started.elapsed() >= PREFETCH_CHILD_DEADLINE {
                let _ = child.kill();
                let _ = child.wait();
                break None;
            }
            std::thread::sleep(std::time::Duration::from_millis(100));
        };
        let stdout = String::from_utf8_lossy(&fs::read(&out_path)?).into_owned();
        let stderr = String::from_utf8_lossy(&fs::read(&err_path)?).into_owned();
        let Some(status) = status else {
            anyhow::bail!("the child running {test} was killed after {:?}:\n{stdout}\n{stderr}", started.elapsed());
        };
        anyhow::ensure!(status.success() && stdout.contains(PREFETCH_CHILD_PASSED), "{stdout}\n{stderr}");
        Ok(())
    }

    /// The prefetch stores in the shm cache only entries the walks store, and every one the walks
    /// store for the closure's artifacts; under the untrusted bypass neither stores any. A drift
    /// between the two in the search directories, the companions, the shm policy or the carried
    /// thread-locals shows up here as a difference. It runs alone in a child process, so every entry
    /// under a side's staging directory is that side's.
    #[test]
    fn import_prefetch_stores_what_the_walks_store() -> Result<()> {
        let Some(dir) = prefetch_child_dir() else {
            let _env_guard = native_build_env_guard();
            let dir = make_temp_test_dir("import_prefetch_diff");
            let Some(fx) = import_prefetch_fixture(&dir)? else {
                return Ok(());
            };
            // Trusted, so that under the bypass the prefetch runs (and must store nothing in shm).
            link_dep_through_packages_dir(&fx)?;
            let envs = [("TURBO_LEAN_NO_WORKTREE_LINK", "1".into()), ("TURBO_LEAN_TRUSTED_PACKAGES_DIR", dir.clone().into_os_string())];
            run_prefetch_test_in_child("import_prefetch_stores_what_the_walks_store", &dir, &envs)?;
            let _ = fs::remove_dir_all(&dir);
            return Ok(());
        };
        let fx = prefetch_fixture_at(&dir)?;
        let name = |p: &PathBuf| Some(shm_file_hash_cache_file_name(&canon_artifact_path_bytes(p)?));
        let artifacts: BTreeSet<String> =
            fx.artifacts.iter().filter_map(name).map(|n| format!("{SHM_FILE_HASH_NAMESPACE}/{n}")).collect();
        for bypass in [false, true] {
            let side = |label: &str, run: &dyn Fn(&Path)| {
                let staging = dir.join(format!("shm_{label}_{bypass}"));
                let _staging = ScopedEnvVar::set("TURBO_LEAN_STAGING_DIR", &staging.to_string_lossy());
                let _bypass = bypass.then(crate::shm_cache::enter_untrusted_shm_bypass);
                run(&dir.join(format!("store_{label}_{bypass}")));
                shm_entries(&staging)
            };
            // The walks move the memo window themselves (an exclusive publication flock and a
            // publication each advance it), so their side runs once, after one reset.
            reset_lake_inputs_tag_memo();
            let walks = side("walks", &|store| {
                let store = TurboStore::open(Some(store)).expect("store");
                let _ = lake_build::ensure_project_imports_fresh_for_check_with_options(&fx.app, &fx.targets, false, Some(1));
                let _ = ensure_imported_oleans_replayed(&store, &fx.app, &fx.targets);
            });
            // The prefetch's side in one memo window, each attempt on a new staging directory: a
            // store that sees the window move under it stores nothing.
            let mut attempt = 0;
            let prefetch = in_one_window(|| {
                attempt += 1;
                Ok(side(&format!("prefetch{attempt}"), &|_| {
                    prefetch_import_closure(&fx.app, &fx.targets, 4);
                }))
            })?;
            let only_prefetch: Vec<_> = prefetch.difference(&walks).collect();
            let missed: Vec<_> = walks.intersection(&artifacts).filter(|e| !prefetch.contains(*e)).collect();
            assert!(only_prefetch.is_empty() && missed.is_empty(), "bypass={bypass}: {only_prefetch:?} {missed:?}");
            assert_eq!(prefetch.is_empty(), bypass, "bypass={bypass}: {prefetch:?}");
        }
        println!("{PREFETCH_CHILD_PASSED}");
        Ok(())
    }

    /// Only a regular target is read: a just-written one through a stat-bound read, while a
    /// symbolic link is not followed and a FIFO or a missing file is not opened (a FIFO open would
    /// block).
    #[test]
    fn import_prefetch_reads_only_regular_targets() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("import_prefetch_targets");
        let Some(fx) = import_prefetch_fixture(&dir)? else {
            return Ok(());
        };
        let _staging = ScopedEnvVar::set("TURBO_LEAN_STAGING_DIR", &dir.join("shm").to_string_lossy());
        let visits = |target: &PathBuf| in_one_window(|| Ok(prefetch_import_closure(&fx.app, std::slice::from_ref(target), 4).modules));
        let fresh = fx.app.join("App/Fresh.lean");
        fs::write(&fresh, "import App.Base\n")?;
        assert_eq!(visits(&fresh)?, 2, "a just-written regular target is read");
        let link = fx.app.join("App/Link.lean");
        std::os::unix::fs::symlink(&fx.targets[0], &link)?;
        let fifo = fx.app.join("App/Fifo.lean");
        let c_fifo = std::ffi::CString::new(fifo.as_os_str().as_encoded_bytes())?;
        anyhow::ensure!(unsafe { libc::mkfifo(c_fifo.as_ptr(), 0o600) } == 0, "mkfifo");
        for target in [link, fx.app.join("App/Missing.lean")] {
            assert_eq!(visits(&target)?, 0, "`{}` was read", target.display());
        }
        // A FIFO opened for reading blocks until a writer comes, so it is visited on its own thread:
        // a prefetch that opens it fails this test, named, instead of hanging the test binary.
        let (app, target, (tx, rx)) = (fx.app.clone(), fifo.clone(), std::sync::mpsc::channel());
        let reader = std::thread::spawn(move || {
            let visits = in_one_window(|| Ok(prefetch_import_closure(&app, std::slice::from_ref(&target), 4).modules));
            let _ = tx.send(visits.map_err(|e| format!("{e:#}")));
        });
        let visits = match rx.recv_timeout(std::time::Duration::from_secs(20)) {
            Ok(visits) => {
                let _ = reader.join();
                visits
            }
            Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
                // A writer that comes and goes lets a blocked open return, and its read end at EOF.
                let mut writer = fs::OpenOptions::new();
                std::os::unix::fs::OpenOptionsExt::custom_flags(writer.write(true), libc::O_NONBLOCK);
                let _ = writer.open(&fifo);
                anyhow::bail!("the prefetch blocked on the FIFO `{}`: it opened it", fifo.display());
            }
            // The reader ended without sending: it panicked, and that panic is the failure.
            Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => match reader.join() {
                Err(panic) => std::panic::resume_unwind(panic),
                Ok(()) => anyhow::bail!("the FIFO's reader ended without a result"),
            },
        };
        assert_eq!(visits.map_err(anyhow::Error::msg)?, 0, "`{}` was read", fifo.display());
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// Under untrusted verification the search path leaves out the caller's `LEAN_PATH`: an
    /// `.olean` found only there is prefetched in a trusted run and not in an untrusted one, and an
    /// untrusted run does not keep a trusted run later in the same memo window from visiting it.
    #[test]
    fn import_prefetch_leaves_out_the_ambient_lean_path_when_untrusted() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("import_prefetch_lean_path");
        let Some(fx) = import_prefetch_fixture(&dir)? else {
            return Ok(());
        };
        // `Ambient` is no module of either package: only the caller's `LEAN_PATH` has its `.olean`.
        let ambient = dir.join("ambient");
        fs::create_dir_all(&ambient)?;
        fs::copy(fx.dep.join(".lake/build/lib/lean/Dep/Leaf.olean"), ambient.join("Ambient.olean"))?;
        let target = [fx.app.join("App/UsesAmbient.lean")];
        fs::write(&target[0], "import Ambient\n")?;
        age_past_stat_trust_window();
        let olean = fs::canonicalize(ambient.join("Ambient.olean"))?;
        link_dep_through_packages_dir(&fx)?;
        let _staging = ScopedEnvVar::set("TURBO_LEAN_STAGING_DIR", &dir.join("shm").to_string_lossy());
        let _trusted = ScopedEnvVar::set("TURBO_LEAN_TRUSTED_PACKAGES_DIR", &dir.to_string_lossy());
        let _lean_path = ScopedEnvVar::set("LEAN_PATH", &ambient.to_string_lossy());
        let runs = in_one_window(|| {
            let mut runs = Vec::new();
            for untrusted in [true, false] {
                let _bypass = untrusted.then(crate::shm_cache::enter_untrusted_shm_bypass);
                let report = prefetch_import_closure(&fx.app, &target, 4);
                let sig = path_regular_stat_sig_nofollow(&olean);
                let hit = sig.and_then(|s| lookup_cached_artifact_file_hash(&olean, s, false, false)).is_some();
                runs.push((untrusted, report, hit));
            }
            Ok(runs)
        })?;
        for (untrusted, report, hit) in runs {
            assert!(report.modules > 0 && hit != untrusted, "untrusted={untrusted}: {report:?}, prefetched={hit}");
        }
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// A Lake input declaration the static parser cannot hash (here a dependency `input_dir` with
    /// an unsupported field, which still lets the configuration resolve) fails the check-time
    /// refresh before the prefetch reads anything. On the same fixture with the same worker count,
    /// the refresh's prefetch entry does read the closure: the refresh could have prefetched. Both
    /// run in a child process that runs only this test, so no other test's prefetch holds the
    /// process's worker budget there, and an empty memo means the prefetch did not run, not that it
    /// found no workers. A one-CPU host caps the prefetch at one worker, so the test is skipped
    /// there.
    #[test]
    fn import_prefetch_runs_after_the_lake_inputs_preflight() -> Result<()> {
        if let Some(dir) = prefetch_child_dir() {
            let fx = prefetch_fixture_at(&dir)?;
            let (refresh, stored) = in_one_window(|| {
                anyhow::ensure!(resolve_project_config(&fx.app).is_ok(), "the configuration still resolves");
                let refresh = lake_build::ensure_project_imports_fresh_for_check(&fx.app, &fx.targets);
                Ok((refresh.map_err(|e| format!("{e:#}")), memo_entries(&fx)))
            })?;
            assert!(refresh.as_ref().is_err_and(|e| e.contains("depSources")), "{refresh:?}");
            assert_eq!(stored, 0, "the prefetch ran before the preflight");
            let (control, stored) = in_one_window(|| {
                let control = prefetch_import_closure_for_refresh(&fx.app, &fx.targets, None);
                Ok((control, memo_entries(&fx)))
            })?;
            assert!(control.workers >= 2 && stored > 0, "the refresh's prefetch reads this fixture with TURBO_LEAN_JOBS=4: {control:?}");
            println!("{PREFETCH_CHILD_PASSED}");
            return Ok(());
        }
        if std::thread::available_parallelism().map_or(1, |n| n.get()) < 2 {
            eprintln!("skipping: one CPU caps the prefetch at one worker");
            return Ok(());
        }
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("import_prefetch_inputs");
        let Some(fx) = import_prefetch_fixture(&dir)? else {
            return Ok(());
        };
        fs::create_dir_all(fx.dep.join("Data"))?;
        fs::write(fx.dep.join("Data/d.txt"), "data\n")?;
        fs::remove_file(fx.dep.join("lakefile.toml"))?;
        fs::write(
            fx.dep.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage dep\ninput_dir depSources where\n  path := \"Data\"\n  followSymlinks := true\nlean_lib Dep where\n  needs := #[depSources]\n",
        )?;
        let path = fx.app.join("lake-manifest.json");
        let mut manifest: serde_json::Value = serde_json::from_slice(&fs::read(&path)?)?;
        anyhow::ensure!(manifest["packages"].as_array().is_some_and(|p| p.len() == 1), "{manifest}");
        manifest["packages"][0]["configFile"] = serde_json::json!("lakefile.lean");
        fs::write(&path, serde_json::to_vec_pretty(&manifest)?)?;
        let envs = [
            ("TURBO_LEAN_JOBS", "4".into()),
            ("TURBO_LEAN_NO_WORKTREE_LINK", "1".into()),
            ("TURBO_LEAN_STAGING_DIR", dir.join("shm").into_os_string()),
        ];
        run_prefetch_test_in_child("import_prefetch_runs_after_the_lake_inputs_preflight", &dir, &envs)?;
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// A package module under a toolchain name prefix is visited: only a module that resolves as a
    /// toolchain module is skipped.
    #[test]
    fn import_prefetch_visits_package_modules_under_toolchain_prefixes() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("import_prefetch_prefix");
        let Some(fx) = import_prefetch_fixture(&dir)? else {
            return Ok(());
        };
        let _staging = ScopedEnvVar::set("TURBO_LEAN_STAGING_DIR", &dir.join("shm").to_string_lossy());
        let lakefile = fx.app.join("lakefile.toml");
        let mut config = fs::read_to_string(&lakefile)?;
        config.push_str("[[lean_lib]]\nname = \"Std\"\nroots = [\"Std.Mine\"]\n");
        fs::write(&lakefile, config)?;
        fs::create_dir_all(fx.app.join("Std"))?;
        fs::write(fx.app.join("Std/Mine.lean"), "def Std.mine : Nat := 1\n")?;
        let target = [fx.app.join("App/UsesStd.lean")];
        fs::write(&target[0], "import Std.Mine\nimport Init.Prelude\n")?;
        let modules = in_one_window(|| Ok(prefetch_import_closure(&fx.app, &target, 4).modules))?;
        assert_eq!(modules, 1, "`Std.Mine` is the app's own module and `Init.Prelude` the toolchain's");
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// Workers re-enter the caller's `force_non_local_fs_for_test`, under which no per-file hash
    /// reaches the shm cache; without it they do. It runs alone in a child process, so every entry
    /// under its staging directory is the prefetch's.
    #[test]
    fn import_prefetch_workers_carry_the_non_local_fs_flag() -> Result<()> {
        let Some(dir) = prefetch_child_dir() else {
            let _env_guard = native_build_env_guard();
            let dir = make_temp_test_dir("import_prefetch_non_local");
            if import_prefetch_fixture(&dir)?.is_some() {
                run_prefetch_test_in_child("import_prefetch_workers_carry_the_non_local_fs_flag", &dir, &[])?;
            }
            let _ = fs::remove_dir_all(&dir);
            return Ok(());
        };
        let fx = prefetch_fixture_at(&dir)?;
        for non_local in [true, false] {
            let staging = dir.join(format!("shm_{non_local}"));
            let _staging = ScopedEnvVar::set("TURBO_LEAN_STAGING_DIR", &staging.to_string_lossy());
            let (modules, in_shm) = in_one_window(|| {
                let _flag = non_local.then(crate::shm_cache::force_non_local_fs_for_test);
                let modules = prefetch_import_closure(&fx.app, &fx.targets, 4).modules;
                Ok((modules, fs::read_dir(staging.join(SHM_FILE_HASH_NAMESPACE)).into_iter().flatten().count()))
            })?;
            assert!(modules == 2 && (in_shm == 0) == non_local, "non_local={non_local}: {modules} {in_shm}");
        }
        println!("{PREFETCH_CHILD_PASSED}");
        Ok(())
    }

    /// Companions are read as the walks' miss path reads them, under the package's shared
    /// publication flock: while a publisher holds the exclusive flock with the `.ilean` replaced
    /// (and the `.olean` not yet), the prefetch stores no entry for the new `.ilean`; once it is
    /// released, the prefetch reads the set.
    #[test]
    fn import_prefetch_reads_companions_under_the_publication_flock() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("import_prefetch_flock");
        let Some(fx) = import_prefetch_fixture(&dir)? else {
            return Ok(());
        };
        let _staging = ScopedEnvVar::set("TURBO_LEAN_STAGING_DIR", &dir.join("shm").to_string_lossy());
        let leaf = fx.dep.join(".lake/build/lib/lean/Dep/Leaf.olean");
        let ilean = leaf.with_extension("ilean");
        let entry = |p: &Path| path_regular_stat_sig_nofollow(p).and_then(|s| lookup_cached_artifact_file_hash(p, s, false, false));
        let publisher = crate::shm_cache::acquire_publish_flock(&fx.dep, true, true)?;
        let mut bytes = fs::read(&ilean)?;
        bytes.push(b'\n');
        fs::write(&ilean, &bytes)?;
        age_past_stat_trust_window();
        reset_lake_inputs_tag_memo();
        let window = current_memo_window();
        let (app, targets) = (fx.app.clone(), fx.targets.clone());
        let prefetch = std::thread::spawn(move || prefetch_import_closure(&app, &targets, 4));
        // The `.olean` is read lock-free: once its entry is there, the worker is at the companions.
        let deadline = Instant::now() + std::time::Duration::from_secs(20);
        while entry(&leaf).is_none() && Instant::now() < deadline && current_memo_window() == window {
            std::thread::sleep(std::time::Duration::from_millis(20));
        }
        std::thread::sleep(std::time::Duration::from_millis(500));
        let during = entry(&ilean).is_some();
        drop(publisher);
        let report = prefetch.join().map_err(|_| anyhow::anyhow!("the prefetch thread panicked"))?;
        assert!(!during, "the `.ilean` was read while the publication was under way");
        if current_memo_window() == window {
            assert_eq!(report.modules, 2, "{report:?}");
            let after = entry(&ilean).map(|e| e.blake3);
            assert_eq!(after, Some(*blake3::hash(&bytes).as_bytes()), "the set read after the publish");
        } else {
            eprintln!("skipping the after-publish half: another test moved the memo window");
        }
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// Companions are read under each package's own flock, never under the process-wide
    /// publication mutex the walks' miss path takes: while another thread holds that mutex, the
    /// prefetch still reads every companion of a cold closure. So no panic on the prefetch's path
    /// can poison the mutex, and a worker waiting on one package's flock stalls no other miss path.
    #[test]
    fn import_prefetch_reads_companions_without_the_process_publication_mutex() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("import_prefetch_mutex");
        let Some(fx) = import_prefetch_fixture(&dir)? else {
            return Ok(());
        };
        let mut attempt = 0;
        let (waited, report, stored) = in_one_window(|| {
            // A new shm staging directory each attempt, so every companion is read cold.
            attempt += 1;
            let staging = dir.join(format!("shm_{attempt}"));
            let _staging = ScopedEnvVar::set("TURBO_LEAN_STAGING_DIR", &staging.to_string_lossy());
            let (app, targets, (tx, rx)) = (fx.app.clone(), fx.targets.clone(), std::sync::mpsc::channel());
            // Nothing between the lock and its release can panic, so this test never poisons it.
            let held = publish::PUBLISH_LOCK.get_or_init(|| Mutex::new(())).lock().unwrap_or_else(|e| e.into_inner());
            let spawned = std::thread::Builder::new().spawn(move || tx.send(prefetch_import_closure(&app, &targets, 4)));
            let within = if spawned.is_ok() { rx.recv_timeout(std::time::Duration::from_secs(20)).ok() } else { None };
            drop(held);
            let _worker = spawned?;
            let waited = within.is_none();
            let report = match within {
                Some(report) => report,
                None => rx.recv()?,
            };
            Ok((waited, report, memo_entries(&fx)))
        })?;
        assert!(!waited, "the prefetch waited for the process-wide publication mutex");
        assert!(report.modules == 2 && stored == fx.artifacts.len(), "{report:?} {stored}");
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// A worker whose companions all have entries for their current stats takes no flock: while a
    /// publisher holds both packages' exclusive flocks, the prefetch of a closure the walks' miss
    /// path has already hashed returns without waiting. The control: under the same flocks, the
    /// prefetch of the same closure on empty memos waits for them, then reads every companion.
    #[test]
    fn import_prefetch_takes_no_flock_when_every_companion_is_cached() -> Result<()> {
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("import_prefetch_cached");
        let Some(fx) = import_prefetch_fixture(&dir)? else {
            return Ok(());
        };
        let oleans = [fx.app.join(".lake/build/lib/lean/App/Base.olean"), fx.dep.join(".lake/build/lib/lean/Dep/Leaf.olean")];
        // Whether the prefetch returned while the flocks were held, its report, and how many
        // artifacts had a memo entry before and after it.
        let under_publishers = |cached: bool| {
            in_one_window(|| {
                // A new shm staging directory each window, so only what this window hashed is found.
                let staging = dir.join(format!("shm_{cached}_{}", current_memo_window()));
                let _staging = ScopedEnvVar::set("TURBO_LEAN_STAGING_DIR", &staging.to_string_lossy());
                if cached {
                    // The walks' own miss path, not a prefetch, so no call has a visited record.
                    for olean in &oleans {
                        let specs: Vec<_> = olean_artifact_paths(olean).into_iter().map(|(t, p)| (t, p, t == "olean")).collect();
                        resolve_artifact_bundle_hashes(olean, &specs, false, false, true, None, true, false)?;
                    }
                }
                let before = memo_entries(&fx);
                let publishers = [
                    crate::shm_cache::acquire_publish_flock(&fx.app, true, true)?,
                    crate::shm_cache::acquire_publish_flock(&fx.dep, true, true)?,
                ];
                let (app, targets, (tx, rx)) = (fx.app.clone(), fx.targets.clone(), std::sync::mpsc::channel());
                let spawned = std::thread::Builder::new().spawn(move || tx.send(prefetch_import_closure(&app, &targets, 4)));
                let wait = std::time::Duration::from_secs(if cached { 20 } else { 2 });
                let within = if spawned.is_ok() { rx.recv_timeout(wait).ok() } else { None };
                drop(publishers);
                let _worker = spawned?;
                let returned = within.is_some();
                let report = match within {
                    Some(report) => report,
                    None => rx.recv()?,
                };
                Ok((returned, report, before, memo_entries(&fx)))
            })
        };
        let (returned, report, before, after) = under_publishers(true)?;
        assert_eq!(before, fx.artifacts.len(), "the walks' miss path hashed every artifact first");
        assert!(returned, "the prefetch of a cached closure waited for a package's flock: {report:?}");
        assert_eq!((report.modules, after), (2, fx.artifacts.len()), "{report:?}");
        let (returned, report, before, after) = under_publishers(false)?;
        assert_eq!(before, 0, "the control starts on empty memos");
        assert!(!returned, "the prefetch of an uncached closure did not wait for the flocks: {report:?}");
        assert_eq!((report.modules, after), (2, fx.artifacts.len()), "{report:?}");
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// A refresh's prefetch whose threads the OS refuses (here `RLIMIT_NPROC`, set in a child
    /// process so no other test shares the limit) returns instead of failing the refresh, though
    /// the failed spawn panics outside the per-module catch. Skipped where the limit does not bind
    /// (a privileged user).
    #[test]
    #[cfg(target_os = "linux")]
    fn import_prefetch_survives_a_failed_thread_spawn() -> Result<()> {
        const CHILD: &str = "TURBO_LEAN_TEST_PREFETCH_SPAWN_CHILD";
        if let Some(app) = std::env::var_os(CHILD).map(PathBuf::from) {
            let targets = [app.join("App/Top.lean")];
            // Resolved before the limit, so the prefetch finds it in the memo window.
            resolve_project_config(&app)?;
            let mut limit = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
            anyhow::ensure!(unsafe { libc::getrlimit(libc::RLIMIT_NPROC, &mut limit) } == 0, "getrlimit");
            let one = libc::rlimit { rlim_cur: 1, rlim_max: limit.rlim_max };
            anyhow::ensure!(unsafe { libc::setrlimit(libc::RLIMIT_NPROC, &one) } == 0, "setrlimit");
            let refused = std::thread::Builder::new().spawn(|| ()).is_err();
            let run = |f: &dyn Fn() -> ImportPrefetchReport| std::panic::catch_unwind(std::panic::AssertUnwindSafe(f));
            let inner = run(&|| prefetch_import_closure(&app, &targets, 4));
            let outer = run(&|| prefetch_import_closure_for_refresh(&app, &targets, Some(4)));
            anyhow::ensure!(unsafe { libc::setrlimit(libc::RLIMIT_NPROC, &limit) } == 0, "setrlimit back");
            if !refused {
                println!("SPAWN-NOT-REFUSED");
                return Ok(());
            }
            assert!(inner.is_err(), "the spawn failure panics the prefetch itself: {inner:?}");
            assert_eq!(outer.ok(), Some(ImportPrefetchReport::default()), "the refresh's prefetch returns");
            println!("SPAWN-REFUSED-AND-SURVIVED");
            return Ok(());
        }
        let _env_guard = native_build_env_guard();
        let dir = make_temp_test_dir("import_prefetch_spawn");
        let Some(fx) = import_prefetch_fixture(&dir)? else {
            return Ok(());
        };
        let out = Command::new(std::env::current_exe()?)
            .args(["--exact", "module_builder::tests::import_prefetch_survives_a_failed_thread_spawn", "--nocapture"])
            .env(CHILD, &fx.app)
            .env("TURBO_LEAN_STAGING_DIR", dir.join("shm"))
            .output()?;
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(out.status.success(), "{stdout}\n{}", String::from_utf8_lossy(&out.stderr));
        if stdout.contains("SPAWN-NOT-REFUSED") {
            eprintln!("skipping: RLIMIT_NPROC does not bind for this user");
        } else {
            assert!(stdout.contains("SPAWN-REFUSED-AND-SURVIVED"), "{stdout}");
        }
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// Every import refresh runs the prefetch once its Lake input check passes, here through the
    /// entry the agent-step evaluators, fastcheck pair extraction and the standalone audit call,
    /// sized by the memory governor when no `--jobs` reaches it: 512 MiB runs none. A one-CPU host
    /// caps the prefetch at one worker, so the test is skipped there.
    #[test]
    fn import_prefetch_in_every_refresh_follows_the_memory_governor() -> Result<()> {
        if std::thread::available_parallelism().map_or(1, |n| n.get()) < 2 {
            eprintln!("skipping: one CPU caps the prefetch at one worker");
            return Ok(());
        }
        let _env_guard = native_build_env_guard();
        let _opt_out = ScopedEnvVar::set("TURBO_LEAN_NO_WORKTREE_LINK", "1");
        let _jobs = ScopedEnvVar::set("TURBO_LEAN_JOBS", "");
        let dir = make_temp_test_dir("import_prefetch_governor");
        let Some(fx) = import_prefetch_fixture(&dir)? else {
            return Ok(());
        };
        let _staging = ScopedEnvVar::set("TURBO_LEAN_STAGING_DIR", &dir.join("shm").to_string_lossy());
        let ran = |mb: &str| -> Result<bool> {
            let _memory = ScopedEnvVar::set("TURBO_LEAN_MAX_MEMORY_MB", mb);
            let timer = crate::phase_timing::PhaseTimer::new();
            in_one_window(|| {
                let _timer = crate::phase_timing::activate_phase_timer(&timer);
                // A refresh that failed before its prefetch would leave no phase either.
                lake_build::ensure_project_imports_fresh_for_check(&fx.app, &fx.targets)
                    .map_err(|e| anyhow::anyhow!("the import refresh failed with TURBO_LEAN_MAX_MEMORY_MB={mb}: {e:#}"))?;
                Ok(())
            })?;
            Ok(timer.finish().phases_ms.contains_key("import_prefetch"))
        };
        assert!(!ran("512")?, "512 MiB is one worker: no prefetch");
        // Another test's prefetch may hold the process budget for a moment, so this one may need
        // a few tries.
        let mut runs = false;
        for _ in 0..20 {
            runs = ran("65536")?;
            if runs {
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(100));
        }
        assert!(runs, "64 GiB: the refresh runs the prefetch");
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }
}
