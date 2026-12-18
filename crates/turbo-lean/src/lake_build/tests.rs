use anyhow::{Context, Result};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use walkdir::WalkDir;

use crate::db::{BlobEntry, TurboStore};
use crate::pack;
use crate::splitter::split_lean_source;

use super::*;

/// Restores an env var on drop, panic included: tests that flip process-wide env under
/// `env_test_lock` hold one so an assert panic cannot leak the value into the next test.
struct EnvGuard {
    key: &'static str,
    prev: Option<std::ffi::OsString>,
}
impl EnvGuard {
    fn set(key: &'static str, value: impl AsRef<std::ffi::OsStr>) -> Self {
        let prev = std::env::var_os(key);
        std::env::set_var(key, value);
        EnvGuard { key, prev }
    }
}
impl Drop for EnvGuard {
    fn drop(&mut self) {
        match self.prev.take() {
            Some(v) => std::env::set_var(self.key, v),
            None => std::env::remove_var(self.key),
        }
    }
}

/// Restores the process working directory on drop, panic included: a test that `set_current_dir`s
/// into its fixture would otherwise leave every later test running from a removed directory when
/// an assert between enter and restore panics.
struct CwdGuard {
    prev: PathBuf,
}
impl CwdGuard {
    fn enter(dir: &Path) -> Result<Self> {
        let prev = std::env::current_dir()?;
        std::env::set_current_dir(dir)?;
        Ok(CwdGuard { prev })
    }
}
impl Drop for CwdGuard {
    fn drop(&mut self) {
        let _ = std::env::set_current_dir(&self.prev);
    }
}

mod output_ownership {
    use super::*;
    use crate::module_builder::{build_module_dag, snapshot_import_config as snapshot};
    #[cfg(unix)]
    use std::os::unix::fs::{symlink, PermissionsExt};

    pub(crate) fn put(path: &Path, text: &str) -> Result<()> {
        fs::create_dir_all(path.parent().unwrap())?;
        Ok(fs::write(path, text)?)
    }
    /// A canonical project with a `lakefile.toml` (or `lakefile.lean` when `config` starts with `import`).
    pub(crate) fn project(tmp: &Path, case: &str, config: &str, files: &[(&str, &str)]) -> Result<PathBuf> {
        let root = tmp.join(case);
        let (name, text) = match config.strip_prefix("import") {
            Some(_) => ("lakefile.lean", config.to_string()),
            None => ("lakefile.toml", format!("name = \"app\"\n{config}")),
        };
        put(&root.join(name), &text)?;
        put(&root.join("lean-toolchain"), "leanprover/lean4:v4.36.0")?;
        for (rel, text) in files { put(&root.join(rel), text)?; }
        Ok(root.canonicalize()?)
    }
    pub(crate) fn fixture(run: impl FnOnce(&Path, &TurboStore) -> Result<()>) -> Result<()> {
        let _guard = pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        // A neutral prefix: a tmp path containing "ownership" would let `refused` match ANY error
        // that echoes a path (every fs error does), making the negative checks pass vacuously.
        let tmp = std::env::temp_dir().join(format!("tl-layout-{}-{}", std::process::id(), pack::next_tmp_id()));
        fs::create_dir_all(&tmp)?;
        let tmp = tmp.canonicalize()?;
        run(&tmp, &TurboStore::open(Some(&tmp.join("store")))?)?;
        Ok(fs::remove_dir_all(tmp)?)
    }
    /// The outermost message must be the gate's own (`Lake output ownership ...`, build.rs), like
    /// `check_ownership::refused`; `{:#}` plus a loose word would also match any wrapped cause or
    /// context line that merely mentions ownership.
    pub(crate) fn refused<T>(result: Result<T>) -> bool {
        result.is_err_and(|e| e.to_string().contains("Lake output ownership"))
    }
    #[cfg(unix)]
    pub(crate) fn read_only(path: &Path) -> Result<()> {
        Ok(fs::set_permissions(path, fs::Permissions::from_mode(0o444))?)
    }

    #[cfg(unix)]
    #[test]
    fn preflight_checks_late_sibling_and_alternate_leaf() -> Result<()> { fixture(|tmp, _| {
        let root = project(tmp, "siblings", "[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]", &[
            ("App/A.lean", "def a := 1"), ("App/B.lean", "def b := 2"),
        ])?;
        let cfg = snapshot(&root)?;
        let mut dag = build_module_dag(&cfg, &["App".into()])?;
        validate_module_outputs(&cfg, &dag)?;
        let path = dag.nodes["App.B"].olean_path.with_extension("ir.sig.hash");
        fs::create_dir_all(path.parent().unwrap())?;
        symlink("missing", &path)?;
        assert!(refused(validate_module_outputs(&cfg, &dag)));
        fs::remove_file(&path)?;
        dag.nodes.get_mut("App.B").unwrap().olean_path = root.join("App/B.olean");
        assert!(refused(validate_module_outputs(&cfg, &dag)));
        Ok(())
    }) }

    /// `c-rootguard-829` F1–F3, `director-rootguard829` F1–F4, `e760cb35` B3 at the layout level.
    #[cfg(unix)]
    #[test]
    fn layout_refuses_overlaps_aliases_markers_and_unknown_packages() -> Result<()> { fixture(|tmp, store| {
        let lib = "srcDir = \"src\"\n[[lean_lib]]\nname = \"App\"\n";
        let dep = "[[require]]\nname = \"dep\"\npath = \"vendor/dep\"\n";
        let manifest = r#"{"version":7,"packagesDir":".lake/packages","packages":[{"type":"path","name":"dep","dir":"vendor/dep","inherited":false,"scope":""}]}"#;
        let input = |path: &str| format!("import Lake\nopen Lake DSL\npackage app where\n  buildDir := \"out\"\n\
            input_file hand where\n  path := \"{path}\"\nlean_lib App where\n  needs := #[hand]\n");
        for (case, config, files, ok) in [
            ("safe", format!("buildDir = \"out\"\n{lib}"), vec![], true),
            ("source", format!("buildDir = \"src/out\"\n{lib}"), vec![], false),
            ("module", "buildDir = \".\"\nirDir = \"App\"\n[[lean_lib]]\nname = \"App\"".into(), vec![], false),
            ("marker", format!("buildDir = \"out\"\n{lib}"), vec![("out/lakefile.toml", "name = \"old\"")], false),
            ("ancestor", format!("buildDir = \"gen/out\"\n{lib}"), vec![("gen/lake-manifest.json", "{}")], false),
            ("dep-root", format!("buildDir = \"vendor/dep/out\"\n{lib}{dep}"), vec![("vendor/dep/lakefile.toml", "name = \"dep\""), ("lake-manifest.json", manifest)], false),
            ("dep-unknown", format!("{lib}{dep}"), vec![("vendor/dep/lakefile.toml", "name = \"dep\"\nfutureField = 1"), ("lake-manifest.json", manifest)], false),
            ("input", input("data/x.c"), vec![("data/x.c", "keep")], true),
            ("fallback", input(".lake/build/ir/App/Dep.c"), vec![(".lake/build/ir/App/Dep.c", "keep")], false),
        ] {
            let root = project(tmp, case, &config, &files)?;
            put(&root.join("src/App.lean"), "def x := 1")?;
            put(&root.join("App.lean"), "def x := 1")?;
            let cfg = snapshot(&root);
            let outcome = cfg.and_then(|cfg| {
                validate_output_layout(&cfg, &["App".into()])?;
                validate_module_outputs(&cfg, &build_module_dag(&cfg, &["App".into()])?)?;
                stage_lake_build_outputs(store, &root, Some(&cfg), None, Some(&[]), true, None)
            });
            assert_eq!(outcome.is_ok(), ok, "{case}: {outcome:?}");
            if !ok { assert!(refused(outcome), "{case}"); }
        }
        // `c-rootguard-829` F3 / `director-rootguard829` F3–F4: manifestless `require`, nested
        // `lakefile.lean` markers, a `binDir` inside a dependency, and an ancestor build root walk.
        let exe = "[[lean_exe]]\nname = \"run\"\nroot = \"App\"\n";
        for (case, config, files, targets) in [
            ("manifestless", format!("buildDir = \"vendor\"\nirDir = \".\"\n{lib}roots = [\"dep.Sub\"]\n{dep}"),
                vec![("vendor/dep/lakefile.lean", "import Lake\npackage dep\n"), ("src/dep/Sub.lean", "def s := 1")], vec!["App"]),
            ("bin-dep", format!("buildDir = \".\"\nbinDir = \"vendor/dep/.lake/build/bin\"\n{lib}{exe}{dep}"),
                vec![("vendor/dep/lakefile.toml", "name = \"dep\""), ("lake-manifest.json", manifest)], vec!["run"]),
            ("ancestor-walk", format!("buildDir = \"vendor\"\n{lib}{dep}"), vec![("vendor/dep/lakefile.toml", "name = \"dep\""), ("lake-manifest.json", manifest)], vec![]),
        ] {
            let root = project(tmp, case, &config, &files)?;
            put(&root.join("src/App.lean"), "def main : IO Unit := pure ()")?;
            let targets: Vec<String> = targets.into_iter().map(Into::into).collect();
            let outcome = snapshot(&root).and_then(|cfg| {
                validate_output_layout(&cfg, &targets)?;
                validate_module_outputs(&cfg, &build_module_dag(&cfg, &targets)?)
            });
            assert!(refused(outcome), "{case}");
        }
        // An internal symlink cannot redirect a build root, even onto another owned directory.
        let root = project(tmp, "alias", &format!("buildDir = \"alias/out\"\n{lib}"), &[])?;
        fs::create_dir_all(root.join("real"))?;
        symlink("real", root.join("alias"))?;
        assert!(refused(validate_output_layout(&snapshot(&root)?, &[])));
        Ok(())
    }) }

    /// H-B8 (verity #813): a partly `[project] exclude`d library seeds only its in-scope modules, and
    /// the DAG-failure fallback re-checks only modules a library or executable owns, never a stray
    /// `test/*.lean`.
    #[test]
    fn lake_input_seeds_skip_excluded_roots_and_fallback_skips_unowned_files_813() -> Result<()> { fixture(|tmp, _store| {
        let config = "[[lean_lib]]\nname = \"App\"\n[[lean_lib]]\nname = \"Assurance\"\nsrcDir = \"scripts\"\nroots = [\"Audit\", \"Controls\"]\n[[lean_exe]]\nname = \"tool\"\nroot = \"Tool\"\n";
        let root = project(tmp, "hb8", config, &[("App.lean", "import App.Core\n"), ("App/Core.lean", "def c := 1\n"), ("scripts/Audit.lean", "def a := 1\n"),
            ("scripts/Controls.lean", "def k := 1\n"), ("Tool.lean", "def main : IO Unit := pure ()\n"), ("test/Byte/Boundary.lean", "def t := 1\n")])?;
        let cfg = snapshot(&root)?;
        let lib = |n: &str| cfg.root_pkg.libs.iter().find(|l| l.name == n).cloned().unwrap();
        // `fixture` already holds the env test lock.
        std::env::set_var(crate::splitter::EXCLUDE_ENV, "scripts/Controls.lean");
        let partly = crate::module_builder::lib_kept_module_seeds(&cfg.root_pkg, &lib("Assurance"), "app");
        let untouched = crate::module_builder::lib_kept_module_seeds(&cfg.root_pkg, &lib("App"), "app");
        std::env::set_var(crate::splitter::EXCLUDE_ENV, "scripts/**");
        let all_excluded = crate::module_builder::lib_kept_module_seeds(&cfg.root_pkg, &lib("Assurance"), "app");
        std::env::remove_var(crate::splitter::EXCLUDE_ENV);
        assert_eq!(partly, Some(vec!["@app/+Audit".to_string()]));
        assert_eq!(untouched, None, "a library with nothing excluded keeps its library seed");
        assert_eq!(all_excluded, Some(Vec::new()), "a fully excluded library seeds empty (the exclude's intent, logged), never the whole library");
        assert_eq!(crate::module_builder::lib_kept_module_seeds(&cfg.root_pkg, &lib("Assurance"), "app"), None, "no excludes, no change");
        let owned: Vec<String> = crate::lake_build::cache::collect_project_lean_files(&root, false, None).into_iter()
            .filter_map(|f| super::freshness::owned_root_module(&cfg, f)).map(|(_, m)| m).collect();
        for m in ["App", "App.Core", "Audit", "Controls", "Tool"] { assert!(owned.contains(&m.to_string()), "{m}: {owned:?}"); }
        assert!(!owned.iter().any(|m| m.starts_with("test")), "a stray test/ file is no module: {owned:?}");
        Ok(())
    }) }

    /// B02-03: with a target whose `srcDir` the gate refused, a file that may be its module is
    /// `Unknown` (kept for the conservative refresh), never silently unowned; a stray file stays out.
    #[test]
    fn fallback_ownership_is_three_valued_for_refused_src_dir_b0203() -> Result<()> { fixture(|tmp, _store| {
        let config = "srcDir = \"src\"\ndefaultTargets = [\"Main\"]\n[[lean_lib]]\nname = \"Main\"\n[[lean_lib]]\nname = \"Challenge\"\nsrcDir = \"..\"\n";
        let root = project(tmp, "b0203", config, &[("src/Main.lean", "import Main.A\n"), ("src/Main/A.lean", "def a := 1\n"),
            ("Challenge.lean", "import Main.A\n"), ("Challenge/Part.lean", "def p := 1\n"), ("test/Stray.lean", "def t := 1\n")])?;
        let cfg = snapshot(&root)?;
        assert!(cfg.root_pkg.libs.iter().any(|l| l.name == "Challenge" && l.src_dir_refused), "{:?}", cfg.root_pkg.libs);
        use super::freshness::{root_module_ownership as own, RootOwnership as O};
        assert!(matches!(own(&cfg, &root.join("src/Main/A.lean")), O::Owned(m) if m == "Main.A"));
        assert!(matches!(own(&cfg, &root.join("Challenge.lean")), O::Unknown(m) if m == "Challenge"));
        assert!(matches!(own(&cfg, &root.join("Challenge/Part.lean")), O::Unknown(m) if m == "Challenge.Part"));
        assert!(matches!(own(&cfg, &root.join("test/Stray.lean")), O::ProvenUnowned));
        Ok(())
    }) }

    /// B02-04: only a refused `srcDir` defers a library; a missing root beside a present one keeps
    /// the strict closure failing instead of silently dropping the present root's reverse edges.
    #[test]
    fn dependent_closure_keeps_mixed_present_missing_roots_strict_b0204() -> Result<()> { fixture(|tmp, _store| {
        let config = "[[lean_lib]]\nname = \"Base\"\n[[lean_lib]]\nname = \"Consumers\"\nroots = [\"Present\", \"Missing\"]\n";
        let root = project(tmp, "b0204", config, &[("Base.lean", "def b := 1\n"), ("Present.lean", "import Base\n")])?;
        let Err(err) = super::freshness::compute_project_dependent_closure_inner(
            &root,
            &["Base.lean".to_string()],
            false,
            true,
        ) else {
            anyhow::bail!("the strict closure must keep failing while a configured root is missing");
        };
        let chain = format!("{err:#}");
        // The missing-root refusal fires before the consumers gate, so the chain names the
        // module and the not-found phrase; the library name belongs to the ownership-gate
        // path, which this shape never reaches.
        assert!(
            chain.contains("Root module `Missing` not found"),
            "the failure names the missing root with the not-found phrase: {chain}"
        );
        Ok(())
    }) }

    /// H-B8 / #792 (riemann-hypothesis `[[lean_lib]] Challenge` with `srcDir = ".."`): the strict
    /// dependent closure `impact` uses no longer fails on the unresolvable library; its root file is
    /// tracked as a standalone module, so an edit below it still reaches it and nothing else breaks.
    #[test]
    fn dependent_closure_tracks_unresolvable_src_dir_lib_as_standalone_792() -> Result<()> { fixture(|tmp, _store| {
        let config = "srcDir = \"src\"\ndefaultTargets = [\"Main\"]\n[[lean_lib]]\nname = \"Main\"\n[[lean_lib]]\nname = \"Challenge\"\nsrcDir = \"..\"\n";
        let root = project(tmp, "riemann-shaped", config, &[("src/Main.lean", "import Main.A\n"), ("src/Main/A.lean", "def a := 1\n"),
            ("src/Main/B.lean", "def b := 2\n"), ("Challenge.lean", "import Main.A\ntheorem c : True := trivial\n")])?;
        let closure = super::freshness::compute_project_dependent_closure_inner(&root, &["src/Main/A.lean".to_string()], false, true)?;
        let dag = closure.dag_modules.clone().unwrap_or_default();
        let standalone: Vec<String> = closure.standalone_modules.iter().map(|s| s.module_name.clone()).collect();
        assert!(dag.contains(&"Main.A".to_string()) && dag.contains(&"Main".to_string()), "{dag:?}");
        assert!(standalone.contains(&"Challenge".to_string()), "Challenge imports the edit: {standalone:?}");
        assert!(!dag.contains(&"Main.B".to_string()) && !standalone.contains(&"Main.B".to_string()), "Main.B is pruned");
        assert!(!closure.dag_seeds.iter().any(|s| s.ends_with("/Challenge")), "{:?}", closure.dag_seeds);
        Ok(())
    }) }

    /// H-B4 diagnostic (`TL_DIAG_TAINT=<dir>`, `--ignored --nocapture`): which default-target modules
    /// are never cache-reused (host-effect taint roots vs. importers).
    #[test]
    #[ignore]
    fn diag_cache_exclusion_roots() -> Result<()> {
        let Ok(dir) = std::env::var("TL_DIAG_TAINT") else {
            eprintln!("SKIP diag_cache_exclusion_roots: TL_DIAG_TAINT is not set");
            return Ok(());
        };
        let cfg = crate::module_builder::resolve_project_config(Path::new(&dir))?;
        let targets: Vec<String> = cfg.root_pkg.default_targets.clone();
        let dag = crate::module_builder::build_module_dag_with_trust(&cfg, &targets, false)?;
        let all = crate::module_builder::compute_cache_exclusions(&cfg, &dag, false);
        let roots: Vec<&String> = dag.topological_order.iter().filter(|m| all.contains(*m)
            && dag.nodes[*m].direct_dag_deps.iter().all(|d| !all.contains(d))).collect();
        eprintln!("TAINT total={} excluded={} roots={roots:?}", dag.nodes.len(), all.len());
        for r in roots.iter().take(8) {
            let src = fs::read_to_string(&dag.nodes[*r].src_path).unwrap_or_default();
            let hits: Vec<&str> = src.lines().filter(|l| ["run_cmd", "#eval", "initialize", "IO.", "elab ", "macro ", "unsafe", "run_elab", "run_meta"].iter().any(|k| l.contains(k))).take(4).collect();
            eprintln!("TAINT root {r}: {hits:?}");
        }
        Ok(())
    }

    /// H-B11: the refresh preflight decides presence and type from one directory listing; a
    /// directory or a symlink planted at a refreshed artifact path is still refused, a regular file
    /// or an absent one is accepted, and the result matches a fresh run after the plant is removed.
    #[test]
    fn refresh_preflight_listing_memo_keeps_non_file_refusals() -> Result<()> { fixture(|tmp, _store| {
        use std::os::unix::fs::symlink;
        let root = project(tmp, "hb11-layout", "[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n",
            &[("App/A.lean", "def a := 1\n"), ("App/B.lean", "def b := 2\n")])?;
        let lib = root.join(".lake/build/lib/lean/App");
        fs::create_dir_all(&lib)?;
        fs::write(lib.join("A.olean"), b"x")?;
        assert!(super::freshness::validate_check_layout(&root).is_ok(), "absent or regular artifacts pass");
        fs::create_dir_all(lib.join("B.ilean"))?;
        assert!(refused(super::freshness::validate_check_layout(&root)), "a directory at an artifact path is refused");
        fs::remove_dir(lib.join("B.ilean"))?;
        symlink(lib.join("A.olean"), lib.join("B.olean"))?;
        assert!(refused(super::freshness::validate_check_layout(&root)), "a symlink at an artifact path is refused");
        fs::remove_file(lib.join("B.olean"))?;
        assert!(super::freshness::validate_check_layout(&root).is_ok());
        Ok(())
    }) }

    /// H-B11: the per-preflight resolver memo returns exactly what the uncached resolver does for
    /// paths sharing prefixes (missing tails, a symlinked directory, a file mid-path, a dangling
    /// symlink that fails closed), and a build directory swapped for a symlink is still refused.
    #[test]
    fn preflight_resolver_memo_matches_uncached_resolution_hb11() -> Result<()> { fixture(|tmp, _store| {
        use crate::module_builder::{canonicalize_path_with_missing_tail as plain, canonicalize_path_with_missing_tail_memo as memo};
        use std::os::unix::fs::symlink;
        let base = tmp.canonicalize()?.join("hb11-resolve");
        fs::create_dir_all(base.join("real/sub"))?;
        fs::write(base.join("real/file.txt"), b"x")?;
        symlink(base.join("real"), base.join("link"))?;
        symlink(base.join("gone"), base.join("dangling"))?;
        let mut cache = std::collections::HashMap::new();
        for rel in ["real/sub", "real/sub/missing/deeper", "link", "link/sub", "link/sub/missing", "link/file.txt", "real/file.txt/x", "missing/a/b", "link/missing.olean", "real/sub/Mod.olean"] {
            let p = base.join(rel);
            assert_eq!(memo(&p, &mut cache)?, plain(&p)?, "{rel}");
            assert_eq!(memo(&p, &mut cache)?, plain(&p)?, "{rel} (memoized)");
        }
        assert!(memo(&base.join("link/sub"), &mut cache)?.starts_with(base.join("real")), "a symlinked prefix resolves to its target");
        assert!(plain(&base.join("dangling")).is_err() && memo(&base.join("dangling"), &mut cache).is_err());
        assert!(plain(&base.join("dangling/x")).is_err() && memo(&base.join("dangling/x"), &mut cache).is_err());

        let root = project(tmp, "hb11-resolve-layout", "[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n",
            &[("App/A.lean", "def a := 1\n")])?;
        let (lib, elsewhere) = (root.join(".lake/build/lib/lean/App"), root.join(".lake/elsewhere"));
        fs::create_dir_all(&lib)?;
        assert!(super::freshness::validate_check_layout(&root).is_ok());
        fs::remove_dir(&lib)?;
        fs::create_dir_all(&elsewhere)?;
        symlink(&elsewhere, &lib)?;
        assert!(refused(super::freshness::validate_check_layout(&root)), "a symlinked artifact directory is refused");
        Ok(())
    }) }

    /// H-B11 diagnostic (`TL_DIAG_LAYOUT=<dir>`): wall time of `validate_check_layout` on a real tree.
    #[test]
    #[ignore]
    fn diag_validate_check_layout_time() -> Result<()> {
        let Ok(dir) = std::env::var("TL_DIAG_LAYOUT") else { return Ok(()) };
        let dir = Path::new(&dir).canonicalize()?;
        let t = std::time::Instant::now();
        let cfg = crate::module_builder::resolve_project_config(&dir)?;
        eprintln!("LAYOUT config {:.2}s deps={}", t.elapsed().as_secs_f64(), cfg.dep_pkgs.len());
        for i in 0..3 {
            let t = std::time::Instant::now();
            let r = super::freshness::validate_check_layout(&dir);
            eprintln!("LAYOUT run{i} {:.2}s ok={}", t.elapsed().as_secs_f64(), r.is_ok());
        }
        // Split: snapshot, spec construction, refresh-output visit (mirrors `validate_check_layout`).
        let t = std::time::Instant::now();
        let cfg = crate::module_builder::snapshot_import_config(&dir)?;
        let t_snap = t.elapsed().as_secs_f64();
        let t = std::time::Instant::now();
        let mut specs = Vec::new();
        let mut per_pkg = Vec::new();
        for (i, pkg) in std::iter::once(&cfg.root_pkg).chain(&cfg.dep_pkgs).enumerate().filter(|(_, p)| p.pkg_root.starts_with(&cfg.root_pkg.pkg_root)) {
            let before = specs.len();
            let mut names: Vec<String> = pkg.exes.iter().map(|e| e.root.clone()).collect();
            for lib in &pkg.libs {
                let below = lib.roots.iter().map(|r| crate::module_builder::GlobSpec::AndSubmodules(r.clone()));
                for glob in lib.globs.iter().cloned().chain(below) {
                    names.extend(crate::module_builder::expand_glob_in_dir(&pkg.lib_src_dir(lib), &glob, false)?.into_iter().map(|(m, _)| m));
                }
            }
            specs.extend(names.iter().filter_map(|m| crate::module_builder::resolve_module_in_package(pkg, i == 0, m)));
            per_pkg.push((pkg.name.clone(), specs.len() - before));
        }
        let t_specs = t.elapsed().as_secs_f64();
        let t = std::time::Instant::now();
        super::build::validate_refresh_outputs(&cfg, &specs)?;
        eprintln!("LAYOUT split snapshot={t_snap:.2}s specs={t_specs:.2}s ({} specs: {per_pkg:?}) visit={:.2}s", specs.len(), t.elapsed().as_secs_f64());
        Ok(())
    }

    /// H-B8 diagnostic (`TL_DIAG_PROJECT=<dir>`, `--ignored --nocapture`): which root seed makes the
    /// Lake-file-input DAG build fail, and how long it takes.
    #[test]
    #[ignore]
    fn diag_lake_input_dag_seeds() -> Result<()> {
        let Ok(dir) = std::env::var("TL_DIAG_PROJECT") else {
            eprintln!("SKIP diag_lake_input_dag_seeds: TL_DIAG_PROJECT is not set");
            return Ok(());
        };
        let t = std::time::Instant::now();
        let cfg = crate::module_builder::resolve_project_config(Path::new(&dir))?;
        eprintln!("DIAG config {:.2}s libs={} exes={} deps={}", t.elapsed().as_secs_f64(), cfg.root_pkg.libs.len(), cfg.root_pkg.exes.len(), cfg.dep_pkgs.len());
        // The production seed plan (assurance filter, dependency input seeds and all), so this
        // diagnostic prints exactly what `recheck_dependents_if_nonlocal_for_check` would seed.
        let plan = super::freshness::lake_input_seed_plan(Path::new(&dir), &cfg, None);
        if !plan.seeds_live {
            eprintln!("DIAG no package inputs or no Lake config: production would seed nothing here");
        }
        eprintln!("DIAG plan input_libs={:?} input_exes={:?} unsupported_input_exes={:?}", plan.input_libs, plan.input_exes, plan.unsupported_input_exes);
        let seeds: Vec<String> = plan.dag_seeds;
        let all = crate::lake_build::cache::collect_project_lean_files(Path::new(&dir), false, None);
        let owned: Vec<String> = all.iter().cloned().filter_map(|f| super::freshness::owned_root_module(&cfg, f)).map(|(_, m)| m).collect();
        eprintln!("DIAG files all={} owned={} owned_test={} sample_unowned={:?}", all.len(), owned.len(), owned.iter().filter(|m| m.starts_with("test")).count(),
            all.iter().filter(|f| super::freshness::owned_root_module(&cfg, (*f).clone()).is_none()).take(4).collect::<Vec<_>>());
        if std::env::var("TL_DIAG_SKIP_DAG").is_ok() { return Ok(()); }
        let t = std::time::Instant::now();
        match crate::module_builder::build_module_dag_with_trust(&cfg, &seeds, false) {
            Ok(dag) => eprintln!("DIAG all-seeds OK {:.2}s nodes={}", t.elapsed().as_secs_f64(), dag.nodes.len()),
            Err(e) => {
                eprintln!("DIAG all-seeds ERR {:.2}s: {e:#}", t.elapsed().as_secs_f64());
                for s in &seeds {
                    let t = std::time::Instant::now();
                    let r = crate::module_builder::build_module_dag_with_trust(&cfg, std::slice::from_ref(s), false);
                    eprintln!("DIAG seed {s} {:.2}s {}", t.elapsed().as_secs_f64(), r.map(|d| format!("ok nodes={}", d.nodes.len())).unwrap_or_else(|e| format!("ERR {e:#}")).chars().take(400).collect::<String>());
                }
            }
        }
        Ok(())
    }

    /// The shared seed plan, pinned config-only (the diagnostic above is `#[ignore]`+env-gated
    /// and the production path needs a whole check run): dependency inputs seed their
    /// input-bearing lib and exe, root seeds stay, and an unsupported input-bearing dependency
    /// exe lands in `unsupported_input_exes` (deferring the inputs digest) instead of being
    /// silently dropped.
    #[test]
    fn lake_input_seed_plan_counts_dependency_inputs_and_unsupported_exes() -> Result<()> { fixture(|tmp, _| {
        let manifest = r#"{"version":7,"packagesDir":".lake/packages","packages":[{"type":"path","name":"dep","dir":"vendor/dep","inherited":false,"scope":""}]}"#;
        let dep_cfg = "import Lake\nopen Lake DSL\npackage dep\n\ninput_file hand where\n  path := \"data.txt\"\n\nlean_lib DepLib where\n  needs := #[hand]\n\nlean_exe dtool where\n  root := `DMain\n  needs := #[hand]\n\nlean_exe dupa where\n  root := `DupRoot\n  needs := #[hand]\n\nlean_exe dupb where\n  root := `DupRoot\n  needs := #[hand]\n";
        let root = project(tmp, "seedplan", "[[lean_lib]]\nname = \"App\"\n[[require]]\nname = \"dep\"\npath = \"vendor/dep\"\n", &[
            ("App.lean", "def a := 1\n"),
            ("vendor/dep/lakefile.lean", dep_cfg),
            ("vendor/dep/data.txt", "x\n"),
            ("vendor/dep/DepLib.lean", "def d := 1\n"),
            ("vendor/dep/DMain.lean", "def main : IO Unit := pure ()\n"),
            ("vendor/dep/DupRoot.lean", "def main : IO Unit := pure ()\n"),
            ("lake-manifest.json", manifest),
        ])?;
        let cfg = crate::module_builder::resolve_project_config(&root)?;
        let plan = super::freshness::lake_input_seed_plan(&root, &cfg, None);
        assert!(plan.seeds_live, "a Lake config with dependency inputs must go live");
        assert_eq!(plan.input_libs, vec!["dep/DepLib".to_string()], "{:?}", plan.input_libs);
        assert_eq!(plan.input_exes, vec!["@dep/dtool:exe".to_string()], "{:?}", plan.input_exes);
        assert_eq!(
            plan.unsupported_input_exes,
            vec!["dep/dupa".to_string(), "dep/dupb".to_string()],
            "the dropped duplicate-root exes must be named, not silent: {:?}",
            plan.unsupported_input_exes
        );
        assert!(
            plan.lib_seeds.contains(&"App".to_string()) && plan.lib_seeds.contains(&"dep/DepLib".to_string()),
            "{:?}", plan.lib_seeds
        );
        assert!(
            plan.dag_seeds.contains(&"@app/App".to_string()) && plan.dag_seeds.contains(&"@dep/dtool:default".to_string()),
            "{:?}", plan.dag_seeds
        );
        Ok(())
    }) }

    /// #819 / R-04: a dependency whose recipe bodies (`def`, `target`) the static reader cannot
    /// follow (verity's `evmyul`, Mathlib's `proofwidgets`) keeps its confined build root owned. An
    /// unread statement in its `package` block, an unknown field, a column-0 `;` or an escaping
    /// `buildDir` still refuse it, and so does an unknown TOML field (`dep-unknown` above).
    #[test]
    fn dependency_recipe_bodies_keep_confined_build_root_owned_819() -> Result<()> { fixture(|tmp, store| {
        let lib = "srcDir = \"src\"\n[[lean_lib]]\nname = \"App\"\n";
        let dep = "[[require]]\nname = \"dep\"\npath = \"vendor/dep\"\n";
        let manifest = r#"{"version":7,"packagesDir":".lake/packages","packages":[{"type":"path","name":"dep","dir":"vendor/dep","inherited":false,"scope":""}]}"#;
        let recipe = "import Lake\nopen Lake DSL\npackage dep where\n  moreLeanArgs := #[\"-DautoImplicit=false\"]\n\
            def clone (pkg : Package) : IO Unit := do\n  if true then dbg_trace \"x\"; pure ()\n  pure ()\n\
            target ffi.o pkg : FilePath := do\n  pure (Job.pure (pkg.buildDir / \"ffi.o\"))\nlean_lib Dep\n";
        for (case, dep_cfg, ok) in [
            ("recipe", recipe.to_string(), true),
            ("pkg-block", recipe.replace("  moreLeanArgs", "  if true then ()\n  moreLeanArgs"), false),
            ("future-field", recipe.replace("  moreLeanArgs", "  futureDir := \"x\"\n  moreLeanArgs"), false),
            ("semi-top", format!("{recipe}def a : Nat := Id.run do let x := 1; pure x\n"), false),
            ("escape", recipe.replace("  moreLeanArgs", "  buildDir := \"../..\"\n  moreLeanArgs"), false),
        ] {
            let root = project(tmp, &format!("dep-{case}"), &format!("{lib}{dep}"), &[("vendor/dep/lakefile.lean", &dep_cfg), ("vendor/dep/Dep.lean", "def d := 1"), ("lake-manifest.json", manifest)])?;
            put(&root.join("src/App.lean"), "def x := 1")?;
            let cfg = snapshot(&root);
            if case == "recipe" {
                let dep = cfg.as_ref().map_err(|e| anyhow::anyhow!("{e:#}"))?.dep_pkgs.first().context("dep")?;
                assert!(!dep.output_ownership_known && dep.output_dirs_known && dep.unsupported.is_some(), "{dep:?}");
            }
            let outcome = cfg.and_then(|cfg| {
                validate_output_layout(&cfg, &["App".into()])?;
                validate_module_outputs(&cfg, &build_module_dag(&cfg, &["App".into()])?)?;
                stage_lake_build_outputs(store, &root, Some(&cfg), None, Some(&[]), true, None)
            });
            assert_eq!(outcome.is_ok(), ok, "{case}: {outcome:?}");
            if !ok { assert!(refused(outcome), "{case}"); }
        }
        // Lake accepts manifest entries it has not cloned: inside a package container they own nothing.
        let two = |dir: &str| format!(r#"{{"version":7,"packagesDir":".lake/packages","packages":[{{"type":"path","name":"dep","dir":"vendor/dep","inherited":false,"scope":""}},{{"type":"path","name":"ghost","dir":"{dir}","inherited":false,"scope":""}}]}}"#);
        for (case, dir, ok) in [("ghost-container", ".lake/packages/ghost", true), ("ghost-tree", "vendor/ghost", false)] {
            let root = project(tmp, case, &format!("{lib}{dep}"), &[("vendor/dep/lakefile.toml", "name = \"dep\""), ("lake-manifest.json", &two(dir))])?;
            put(&root.join("src/App.lean"), "def x := 1")?;
            let outcome = snapshot(&root).and_then(|cfg| validate_output_layout(&cfg, &["App".into()]));
            assert_eq!(outcome.is_ok(), ok, "{case}: {outcome:?}");
            if !ok { assert!(refused(outcome), "{case}"); }
        }
        Ok(())
    }) }

    /// `cf34e260` F1.1 (custom buildDir walk), F1.3 (Lakeless lexical binaries), F1.2 (clean
    /// checkout with `.`-facets restores planned module outputs), and normalized `./` spellings.
    #[test]
    fn cached_outputs_restore_into_clean_checkouts() -> Result<()> { fixture(|tmp, store| {
        for (case, config, rel, kind) in [
            ("custom", Some("buildDir = \"out\""), "out/ffi/libnative.a", "staticlib"),
            ("dotted", Some("buildDir = \"out/./sub\""), "out/sub/ffi/libnative.a", "staticlib"),
            ("bare", None, ".lake/build/bin/tool", "exe"),
        ] {
            let root = match config {
                Some(config) => project(tmp, case, config, &[(rel, "payload")])?,
                None => { put(&tmp.join(case).join(rel), "payload")?; tmp.join(case) }
            };
            let cfg = config.map(|_| snapshot(&root)).transpose()?;
            let rows = stage_lake_build_outputs(store, &root, cfg.as_ref(), None, None, true, None)?.0;
            assert_eq!(rows.iter().map(|r| (r.rel_path.as_str(), r.kind.as_str())).collect::<Vec<_>>(), [(rel, kind)]);
            fs::remove_dir_all(root.join(rel).parent().unwrap())?;
            validate_cached_outputs(&root, cfg.as_ref(), None, true, &rows)?;
            if cfg.is_some() { assert!(validate_cached_outputs(&root, cfg.as_ref(), None, false, &rows).is_err()); }
            // A new package marker above the missing file ends ownership.
            put(&root.join(rel).parent().unwrap().join("lakefile.toml"), "name = \"inactive\"")?;
            assert!(validate_cached_outputs(&root, cfg.as_ref(), None, true, &rows).is_err());
        }
        for (case, ir) in [("dot", "."), ("vendor", "./.")] {
            let build = if case == "dot" { "." } else { "vendor" };
            let root = project(tmp, case, &format!("srcDir = \"src\"\nbuildDir = \"{build}\"\nirDir = \"{ir}\"\n\
                nativeLibDir = \".\"\n[[lean_lib]]\nname = \"App\""), &[("src/App.lean", "def val := 2")])?;
            let cfg = snapshot(&root)?;
            let dag = build_module_dag(&cfg, &["App:shared".into()])?;
            let node = &dag.nodes["App"];
            let files = [crate::module_builder::module_setup_json_path(node), crate::module_builder::module_co_export_path(node), dag.shared_libs[0].path.clone()];
            for file in &files { put(file, "generated")?; }
            let rows = stage_lake_build_outputs(store, &root, Some(&cfg), Some(&dag), Some(&files), true, None)?.0;
            assert_eq!(rows.len(), 3);
            assert!(rows.iter().all(|r| crate::materialize_plan::is_safe_rel_path(&r.rel_path)), "{rows:?}");
            for file in &files { fs::remove_file(file)?; }
            validate_cached_outputs(&root, Some(&cfg), Some(&dag), false, &rows)?;
            // A package root by itself owns no arbitrary files.
            assert_eq!(validate_cached_outputs(&root, Some(&cfg), None, false, &rows).is_err(), case == "dot");
            assert_eq!(validate_cached_outputs(&root, Some(&cfg), Some(&dag), true, &rows).is_err(), case == "dot");
        }
        Ok(())
    }) }

    /// `cf34e260` F3 and `e760cb35` B1 Repro 2: a quoted name is one path segment.
    #[cfg(unix)]
    #[test]
    fn quoted_and_dotted_module_stems_own_their_paths() -> Result<()> { fixture(|tmp, store| {
        let root = project(tmp, "stem", "srcDir = \".\"\nbuildDir = \".\"\nirDir = \".\"\n[[lean_lib]]\nname = \"«Helper.Sub»\"",
            &[("Helper.Sub.lean", "def x := 1"), ("Helper.Sub.c", "hand")])?;
        read_only(&root.join("Helper.Sub.c"))?;
        let cfg = snapshot(&root)?;
        assert_eq!(cfg.root_pkg.libs[0].roots, ["«Helper.Sub»"]);
        let err = validate_module_outputs(&cfg, &build_module_dag(&cfg, &["«Helper.Sub»".into()])?).unwrap_err();
        assert!(err.to_string().contains("Helper.Sub.c"), "{err}");
        assert_eq!(fs::read(root.join("Helper.Sub.c"))?, b"hand");
        let lib = "[[lean_lib]]\nname = \"«A.B.C»\"";
        for (case, layout, ok) in [("broad", "buildDir = \"A/out\"", true), ("ir", "buildDir = \".\"\nirDir = \"A/gen\"", true),
                                   ("unsafe", "buildDir = \"A.B.C\"", false)] {
            let root = project(tmp, case, &format!("srcDir = \".\"\n{layout}\n{lib}"), &[("A.B.C.lean", "def x := 1"), ("A.B.C/hand.c", "hand")])?;
            let cfg = snapshot(&root)?;
            let target = ["«A.B.C»".to_string()];
            let checked = validate_output_layout(&cfg, &target).and_then(|_| validate_module_outputs(&cfg, &build_module_dag(&cfg, &target)?));
            assert_eq!(checked.is_ok(), ok, "{case}: {checked:?}");
            // A full walk of a build root that is the package itself is refused by design.
            if case != "ir" { assert_eq!(stage_lake_build_outputs(store, &root, Some(&cfg), None, None, true, None).is_ok(), ok, "{case}"); }
        }
        // The refresh namespace is `A.B.C`, not `A/B/C`: its IR beside the source is refused by name.
        let root = project(tmp, "refresh", &format!("srcDir = \".\"\nbuildDir = \".\"\nirDir = \".\"\n{lib}"), &[("A.B.C.lean", "def x := 1")])?;
        let err = validate_refresh_outputs(&snapshot(&root)?, &[]).unwrap_err();
        assert!(err.to_string().contains(&format!("{}", root.join("A.B.C.").display())), "{err}");
        Ok(())
    }) }
}

#[cfg(unix)]
mod check_ownership {
    use super::*;
    use super::output_ownership::{fixture, project, put, read_only};
    use std::os::unix::fs::{symlink, MetadataExt};

    /// Runs the vetted `git_bin` from `discover_or_skip_trusted_git_for_test` (never a bare
    /// `git` from `PATH`), with the user's global and system config shut out: a configured
    /// `commit.gpgsign` would hang the fixture on a pinentry and a `core.hooksPath` would run
    /// foreign hooks.
    fn git(git_bin: &Path, root: &Path, args: &[&str]) -> Result<()> {
        let status = Command::new(git_bin).current_dir(root).args(["-c", "maintenance.auto=false", "-c", "gc.auto=0"]).args(args)
            .envs([("GIT_AUTHOR_NAME", "T"), ("GIT_AUTHOR_EMAIL", "t@t"), ("GIT_COMMITTER_NAME", "T"), ("GIT_COMMITTER_EMAIL", "t@t"),
                ("GIT_CONFIG_GLOBAL", "/dev/null"), ("GIT_CONFIG_NOSYSTEM", "1")])
            .status()?;
        anyhow::ensure!(status.success(), "git {args:?}");
        Ok(())
    }
    fn commit(git_bin: &Path, root: &Path) -> Result<()> {
        ["init -q", "add -A", "commit -qm init"].iter().try_for_each(|a| git(git_bin, root, &a.split(' ').collect::<Vec<_>>()))
    }
    fn check(store: &mut TurboStore, root: &Path, file: &str, emit: bool, decl: Option<&str>, sorry: bool) -> Result<serde_json::Value> {
        crate::check::run_check_command_inner(store, true, true, false, emit, root.join(file), decl.map(Into::into),
            root.to_path_buf(), Some(1), false, None, sorry)
    }
    /// The outermost error is the preflight refusal, not a later failure that mentions it.
    fn refused<T>(result: Result<T>) -> bool {
        result.is_err_and(|e| e.to_string().contains("Lake output ownership"))
    }
    fn rows(store: &TurboStore) -> Result<i64> {
        ["actions", "action_outputs", "blobs", "worktree_file_blobs"].iter().try_fold(0, |n, t| {
            Ok(n + store.conn.query_row(&format!("SELECT count(*) FROM {t}"), [], |r| r.get::<_, i64>(0))?)
        })
    }

    /// `cf34e260` F2.1/F2.2 and `e760cb35` B2: every check mode refuses before import refresh,
    /// purge, elaboration, `.olean` write or CAS commit, with and without non-local edits at `HEAD`.
    /// The edit does not elaborate, so a refusal after elaboration would report that error instead.
    #[test]
    fn check_preflights_forward_and_reverse_outputs() -> Result<()> { fixture(|tmp, _| {
        let Some(git_bin) = crate::trusted_tools::discover_or_skip_trusted_git_for_test(tmp)? else {
            eprintln!("SKIP check_preflights_forward_and_reverse_outputs: no trusted git on this host");
            return Ok(());
        };
        let seed = "lean_lib Seed\nlean_lib App where\n  globs := #[.submodules `App]\n";
        let lean = |pkg: &str, extra: &str| format!("import Lake\nopen Lake DSL\npackage app where\n  srcDir := \"src\"\n  \
            buildDir := \".\"\n  irDir := \".\"\n  leanLibDir := \"objs\"\n{pkg}{extra}{seed}");
        let dep = "require dep from \"vendor/dep\"\n";
        let manifest = r#"{"version":7,"packagesDir":".lake/packages","packages":[{"type":"path","name":"dep","dir":"vendor/dep","inherited":false,"scope":""}]}"#;
        let sources = [("src/Seed.lean", "def seed := 1\n"), ("src/App/Sub.lean", "import Seed\n#eval seed\n")];
        let toml = |ir: &str| format!("srcDir = \"src\"\nbuildDir = \".\"\nirDir = \"{ir}\"\n[[lean_lib]]\nname = \"Helper\"\n[[lean_lib]]\nname = \"App\"\n");
        for (case, config, extra, hand) in [
            ("forward", toml("src"), vec![("src/App.lean", "import Helper\n"), ("src/Helper.lean", "#eval 1\n")], "src/Helper.c"),
            ("reverse", toml(".") + "[[lean_lib]]\nname = \"src\"",
                vec![("src/Helper.lean", "def h := 1\n"), ("src/App.lean", "def a := 1\n"), ("src/src/Dep.lean", "import Helper\n#eval h\n")],
                "src/Dep.c"),
            ("input", lean("", "input_file hand where\n  path := \"App/Sub.c\"\n"), vec![], "App/Sub.c"),
            ("marker", lean("", ""), vec![("App/lakefile.toml", "name = \"old\"")], "App/Sub.c"),
            ("alias", lean("", ""), vec![("gen/Sub.c", "hand")], "gen/Sub.c"),
            ("dep", lean(dep, ""), vec![("vendor/dep/lakefile.toml", "name = \"dep\"\nbuildDir = \".\"\nirDir = \".\"\n[[lean_lib]]\nname = \"Dep\""),
                ("vendor/dep/Dep.lean", "def d := 1\n"), ("lake-manifest.json", manifest)], "vendor/dep/Dep.c"),
        ] {
            let mut files = extra.clone();
            if case != "forward" && case != "reverse" { files.extend(sources); }
            let root = project(tmp, case, &config, &files)?;
            if case == "alias" { symlink("gen", root.join("App"))?; } else { put(&root.join(hand), "hand")?; }
            read_only(&root.join(hand))?;
            let mut store = TurboStore::open(Some(&root.join(".store")))?;
            commit(&git_bin, &root)?;
            let target = if case == "forward" { "src/App.lean" } else if case == "reverse" { "src/Helper.lean" } else { "src/Seed.lean" };
            for edited in [false, true] {
                if edited { fs::write(root.join(target), format!("{}theorem extra : True := missingIdent\n", fs::read_to_string(root.join(target))?))?; }
                for (emit, decl, file) in [(false, None, target), (true, None, target), (false, Some("extra"), target), (false, None, "src")] {
                    let result = check(&mut store, &root, file, emit, decl, false);
                    // Before the edit `extra` does not exist, so #853's `--decl` preflight refuses first (also before any write).
                    let decl_miss = !edited && decl.is_some() && result.as_ref().is_err_and(|e| e.to_string().starts_with("Declaration `extra` not found"));
                    assert!(decl_miss || refused(result), "{case} edited={edited} emit={emit} decl={decl:?} {file}");
                }
                let meta = fs::metadata(root.join(hand))?;
                assert_eq!((fs::read(root.join(hand))?, meta.mode() & 0o777), (b"hand".to_vec(), 0o444), "{case}");
                assert!(!root.join("objs").exists() && !root.join("src/Seed.c").exists() && rows(&store)? == 0, "{case}");
            }
        }
        // Positive control: a disjoint layout checks the edit and its reverse dependents.
        let root = project(tmp, "safe", &lean("", "").replace("irDir := \".\"", "irDir := \"ir\""), &sources)?;
        let mut store = TurboStore::open(Some(&root.join(".store")))?;
        commit(&git_bin, &root)?;
        fs::write(root.join("src/Seed.lean"), "def seed := 1\ndef extra := 2\n")?;
        let out = check(&mut store, &root, "src/Seed.lean", false, None, false)?;
        assert!(out["status"] == "file_verified" && out["phase_timings"]["phases_ms"]["dependent_recheck"].is_number(), "{out:#}");
        let out = check(&mut store, &root, "src/Seed.lean", true, None, false)?;
        assert!(out["olean_emitted"] == true && root.join("objs/Seed.olean").is_file(), "{out:#}");
        Ok(())
    }) }

    /// `e760cb35` B3: sorry, refresh and stale purges validate `.lake/build` fallbacks and never
    /// unlink a protected `0o444` input there, nor follow a symlinked fallback directory.
    #[test]
    fn fallback_purges_keep_protected_inputs() -> Result<()> { fixture(|tmp, _| {
        let Some(git_bin) = crate::trusted_tools::discover_or_skip_trusted_git_for_test(tmp)? else {
            eprintln!("SKIP fallback_purges_keep_protected_inputs: no trusted git on this host");
            return Ok(());
        };
        let input = ".lake/build/ir/App/Dep.c";
        let root = project(tmp, "b3", &format!("import Lake\nopen Lake DSL\npackage app where\n  buildDir := \"out\"\n\
            input_file hand where\n  path := \"{input}\"\nlean_lib App where\n  needs := #[hand]\n"),
            &[("App.lean", "import App.Dep\n"), ("App/Dep.lean", "theorem t : 1 = 1 := sorry\n"), (input, "hand")])?;
        read_only(&root.join(input))?;
        let mut store = TurboStore::open(Some(&root.join(".store")))?;
        commit(&git_bin, &root)?;
        assert!(refused(validate_check_layout(&root)));
        assert!(refused(purge_workspace_sorry_artifacts_and_manifest(&root, &[root.join("App/Dep.lean")], &[])));
        purge_sorry_artifacts_after_allow_sorry_failure(&root, &[root.join("App/Dep.lean")]);
        for (file, sorry) in [("App/Dep.lean", true), ("App.lean", true), ("App.lean", false)] {
            assert!(refused(check(&mut store, &root, file, false, None, sorry)), "{file}");
        }
        assert_eq!((fs::read(root.join(input))?, fs::metadata(root.join(input))?.mode() & 0o777), (b"hand".to_vec(), 0o444));
        // The removal primitive itself refuses a redirected fallback directory.
        let root = project(tmp, "link", "", &[("keep/Dep.c", "keep")])?;
        fs::create_dir_all(root.join(".lake/build/ir"))?;
        symlink("../../../keep", root.join(".lake/build/ir/App"))?;
        assert!(remove_module_build_artifacts_checked(&root, "App/Dep").is_err());
        assert_eq!(fs::read(root.join("keep/Dep.c"))?, b"keep");
        Ok(())
    }) }
}

    #[test]
    fn configured_lean_path_preserves_base_and_search_order() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let dir = std::env::temp_dir().join(format!(
            "turbo-lean-path-{}-{}", std::process::id(), pack::next_tmp_id()
        ));
        let dep = dir.join("vendor/dep");
        fs::create_dir_all(&dep)?;
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(dir.join("lake-manifest.json"), r#"{"packages":[
            {"name":"dep","type":"path","dir":"vendor/dep","configFile":"lakefile.lean"}
        ]}"#)?;
        let root = dir.canonicalize()?;
        let fallback = root.join(".lake/build/lib/lean");
        let extra = root.join(".lake/packages/extra/.lake/build/lib/lean");
        fs::create_dir_all(&fallback)?;
        fs::create_dir_all(&extra)?;
        fs::create_dir_all(root.join(".lake/packages/missing"))?;
        assert!(collect_project_lean_lib_dirs(Path::new("")).is_empty());
        for (raw, prefix) in [("", ""), (".", ""), ("././", ""), ("./out/.", "out")] {
            fs::write(root.join("lakefile.toml"), format!("name = \"app\"\nbuildDir = \"{raw}\"\n"))?;
            fs::write(dep.join("lakefile.lean"), format!("import Lake\nopen Lake DSL\npackage dep where\n  buildDir := \"{raw}\"\n"))?;
            let rel = Path::new(prefix).join("lib/lean");
            let local = root.join(&rel);
            let dependency = dep.canonicalize()?.join(&rel);
            fs::create_dir_all(&local)?;
            fs::create_dir_all(&dependency)?;
            // Preserve a dot supplied by the caller, but never add one from buildDir.
            let base = root.join(".");
            let dirs = collect_project_lean_lib_dirs(&base);
            let expected = [base.join(&rel), base.join(".lake/build/lib/lean"), dependency.clone(), base.join(".lake/packages/extra/.lake/build/lib/lean")];
            assert_eq!(dirs.iter().map(|p| p.as_os_str()).collect::<Vec<_>>(), expected.each_ref().map(|p| p.as_os_str()));
            let paths = [&local, &fallback, &dependency, &extra].map(|p| p.to_str().unwrap());
            let env = spawn_lake_env(&root)?;
            let remote = resolve_remote_lean_path(&root, None);
            for rendered in [&env["LEAN_PATH"], &remote] {
                assert_eq!(rendered.split(':').take(paths.len()).collect::<Vec<_>>(), paths);
            }
        }
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn cached_lake_environments_cannot_supply_verifier_executables() -> Result<()> {
        let dir = std::env::temp_dir().join(format!(
            "turbo-cached-tools-{}-{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(&dir)?;
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        let store = TurboStore::open(Some(&dir.join("store")))?;
        let key = TurboStore::compute_lake_env_key(&dir);
        let poisoned = HashMap::from([
            (
                "PATH".into(),
                dir.join(".lake/build/bin").to_string_lossy().into_owned(),
            ),
            (
                "LAKE".into(),
                dir.join("lake").to_string_lossy().into_owned(),
            ),
            ("LEAN".into(), "lean".into()),
            ("LEANC".into(), "leanc".into()),
        ]);
        store.put_lake_env(&key, &poisoned)?;
        let tools =
            crate::module_builder::ToolchainExecutables::resolve(&dir, &detect_toolchain(&dir))?;
        let (cached, hit) = resolve_lake_env(&store, &dir)?;
        assert!(hit);
        let shared = resolve_or_share_lake_env(&store, &dir, &key)?.unwrap().0;
        for env in [cached, shared] {
            assert_eq!(env["PATH"], tools.path());
            for (name, path) in [
                ("LEAN", &tools.lean),
                ("LAKE", &tools.lake),
                ("LEANC", &tools.leanc),
            ] {
                assert_eq!(env[name], path.to_string_lossy());
            }
        }
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn test_optout_installed_toolchain_env_child() -> Result<()> {
        use crate::worktree_test_support::snapshot;
        let Some(root) = std::env::var_os("TURBO_TEST_ENV_ROOT").map(PathBuf::from) else {
            return Ok(());
        };
        let project = root.join("project");
        let before = snapshot(&project)?;
        let store = TurboStore::open(Some(&root.join("env-cache")))?;
        if std::env::var_os("TURBO_TEST_MISSING_LEAN").is_some() {
            for err in [
                resolve_lake_env(&store, &project).unwrap_err(),
                resolve_or_share_lake_env(&store, &project, "uncached-share").unwrap_err(),
            ] {
                assert!(
                    err.to_string().contains("fail-closed toolchain gate"),
                    "{err:#}"
                );
            }
        } else {
            let (env, cached) = resolve_lake_env(&store, &project)?;
            assert!(!cached, "fixture must miss both environment caches");
            let shared = resolve_or_share_lake_env(&store, &project, "uncached-share")?
                .unwrap()
                .0;
            let prefix = fs::read_to_string(root.join("prefix"))?;
            for env in [&env, &shared] {
                assert_eq!(env["LAKE"], format!("{}/bin/lake", prefix.trim()));
                let lean_paths: Vec<_> = std::env::split_paths(&env["LEAN_PATH"]).collect();
                assert!(lean_paths.contains(&project.join(".lake/build/lib/lean")));
                assert!(lean_paths.contains(&PathBuf::from(prefix.trim()).join("lib/lean")));
            }
            assert!(resolve_lake_env(&store, &project)?.1);
        }
        assert!(
            !root.join("lake-invoked").exists(),
            "environment resolution invoked Lake"
        );
        assert_eq!(
            before,
            snapshot(&project)?,
            "environment resolution changed .lake"
        );
        fs::write(root.join("done"), b"")?;
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn test_optout_installed_toolchain_preserves_missing_and_stale_lean_config() -> Result<()> {
        use crate::worktree_test_support::{snapshot, LakeTree, TestChild};
        use std::os::unix::fs::PermissionsExt;
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        for state in ["missing", "stale", "missing-compiler"] {
            let tree = LakeTree::new("path_toolchain", &[("P/A.lean", "def value : Nat := 1\n")])?;
            fs::remove_file(tree.project.join("lakefile.toml"))?;
            let config = tree.project.join("lakefile.lean");
            fs::write(&config, "import Lake\nopen Lake DSL\npackage fixture where\nlean_lib P where\n  globs := #[.submodules `P]\n")?;
            tree.lake(&["build", "P"])?;
            let env = spawn_lake_env(&tree.project)?;
            let lean = PathBuf::from(resolve_lean_bin(&tree.project)?);
            let prefix = Command::new(&lean).arg("--print-prefix").output()?;
            anyhow::ensure!(prefix.status.success(), "fixture Lean prefix query failed");
            fs::write(tree.root.join("prefix"), prefix.stdout)?;
            let bin = tree.root.join("path/bin");
            fs::create_dir_all(&bin)?;
            if state != "missing-compiler" {
                std::os::unix::fs::symlink(&lean, bin.join("lean"))?;
            }
            // Instrument the real Lake executable: a regression must also fail if loading
            // a config happens to preserve identical artifact bytes.
            let lake = bin.join("lake");
            let quote =
                |p: &Path| format!("'{}'", p.display().to_string().replace('\'', "'\"'\"'"));
            fs::write(
                &lake,
                format!(
                    "#!/bin/sh\nprintf invoked > {}\nexec {} \"$@\"\n",
                    quote(&tree.root.join("lake-invoked")),
                    quote(Path::new(&env["LAKE"]))
                ),
            )?;
            fs::set_permissions(&lake, fs::Permissions::from_mode(0o755))?;
            if state == "stale" {
                fs::write(
                    &config,
                    format!(
                        "{}\n-- stale compiled Lake config\n",
                        fs::read_to_string(&config)?
                    ),
                )?;
                fs::File::options()
                    .write(true)
                    .open(&config)?
                    .set_modified(
                        std::time::SystemTime::now() + std::time::Duration::from_secs(2),
                    )?;
            } else {
                let compiled = WalkDir::new(tree.project.join(".lake"))
                    .into_iter()
                    .collect::<std::result::Result<Vec<_>, _>>()?
                    .into_iter()
                    .find(|e| e.file_name() == "lakefile.olean")
                    .expect("real compiled Lean Lake config");
                fs::remove_file(compiled.path())?;
            }
            tree.opt_out()?;
            if state == "missing-compiler" {
                fs::write(
                    tree.project.join("lean-toolchain"),
                    "leanprover/lean4:v99.99.99\n",
                )?;
            }
            tree.prepare_snapshot(".lake/build/lib/lean/P/A.olean")?;
            let before = snapshot(&tree.project)?;
            let mut command =
                TestChild::command("lake_build::tests::test_optout_installed_toolchain_env_child")?;
            command
                .env("TURBO_TEST_ENV_ROOT", &tree.root)
                .env("PATH", &bin)
                .env("HOME", tree.root.join("isolated/a/b/home"))
                // Register the installed toolchain explicitly; verification never trusts PATH discovery.
                .env(
                    "ELAN_HOME",
                    lean.ancestors().nth(4).expect("installed Elan toolchain"),
                )
                .env("TURBO_LEAN_HOME", tree.root.join("cache"))
                .env("TURBO_LEAN_STAGING_DIR", tree.root.join("staging"))
                .env("TURBO_LEAN_ALLOW_TOOLCHAIN_FALLBACK", "0")
                .env_remove("LEAN_PATH");
            if state == "missing-compiler" {
                command.env("TURBO_TEST_MISSING_LEAN", "1");
            }
            let mut child = TestChild::spawn(&mut command)?;
            child.finish(&tree.root.join("done"))?;
            assert_eq!(
                before,
                snapshot(&tree.project)?,
                "{state} config changed .lake"
            );
        }
        Ok(())
    }

    #[test]
    fn seeding_rejects_invalid_config_before_publishing() -> Result<()> {
        let dir =
            std::env::temp_dir().join(format!("turbo_seed_options_{}", crate::pack::next_tmp_id()));
        let project = dir.join("project");
        fs::create_dir_all(&project)?;
        let file = project.join("Demo.lean");
        let source = "theorem seed_options : True := by trivial\n";
        fs::write(&file, source)?;
        let split = split_lean_source(source, &[]);
        assert_eq!(split.shards.len(), 1);
        let key = compute_shard_key("test", &split.shards[0]);
        let splits = vec![(file, source.to_string(), split)];
        let mut store = TurboStore::open(Some(&dir.join("store")))?;
        for config in [
            "name = [",
            "name = \"bad\"\nmoreLeanArgs = [\"--plugin=bad.so\"]\n",
        ] {
            fs::write(project.join("lakefile.toml"), config)?;
            let err = seed_project_theorem_shards_from_splits(
                &mut store, &project, "test", "trusted", false, &splits,
            )
            .unwrap_err();
            assert!(format!("{err:#}").contains("Failed to resolve Lean options"));
            assert!(store
                .batch_get_theorem_shards_readonly(std::slice::from_ref(&key), "trusted")?
                .is_empty());
            let count: i64 = store
                .conn
                .query_row("SELECT COUNT(*) FROM actions", [], |r| r.get(0))?;
            assert_eq!(count, 0, "invalid configuration must publish no entries");
        }
        // Standalone projects with no Lake config still have known empty options.
        fs::remove_file(project.join("lakefile.toml"))?;
        assert_eq!(
            seed_project_theorem_shards_from_splits(
                &mut store, &project, "test", "trusted", false, &splits,
            )?,
            (1, 1)
        );
        assert!(store.has_cached_action_readonly(&key, "trusted")?);
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn test_imported_olean_modification_invalidates_shard_key() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let prev_lp = std::env::var_os("LEAN_PATH");
        std::env::remove_var("LEAN_PATH");
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_test_olean_inv_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let lib_dir = tmp_dir.join("lib");
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(lib_dir.join("Foo")).expect("create dummy LEAN_PATH dir");

        let olean_path = lib_dir.join("Foo/Bar.olean");
        let mut olean_bytes = vec![0x42u8; 256];
        fs::write(&olean_path, &olean_bytes).expect("write initial dummy .olean");

        let src = "import Foo.Bar\n\ntheorem my_thm : 1 + 1 = 2 := by rfl\n";
        let lp_str = lib_dir.to_string_lossy().to_string();

        let dep_hashes_v1 = compute_imported_olean_interface_hashes(src, &tmp_dir, Some(&lp_str));
        assert!(dep_hashes_v1.len() == 1 && dep_hashes_v1[0].starts_with("Foo.Bar:"));

        let split_v1 = split_lean_source(src, &dep_hashes_v1);
        assert_eq!(split_v1.shards.len(), 1);
        let shard_v1 = &split_v1.shards[0];
        let key_v1 = compute_shard_key("leanprover/lean4:v4.36.0", shard_v1);

        // Modify 1 byte inside the .olean file in place (preserving length)
        olean_bytes[128] ^= 0xFF;
        fs::write(&olean_path, &olean_bytes).expect("modify dummy .olean in place");

        let dep_hashes_v2 = compute_imported_olean_interface_hashes(src, &tmp_dir, Some(&lp_str));
        assert!(dep_hashes_v2.len() == 1 && dep_hashes_v1 != dep_hashes_v2);

        let split_v2 = split_lean_source(src, &dep_hashes_v2);
        let shard_v2 = &split_v2.shards[0];
        let key_v2 = compute_shard_key("leanprover/lean4:v4.36.0", shard_v2);

        assert!(
            shard_v1.cone_env_hash != shard_v2.cone_env_hash
                && shard_v1.prefix_env_hash != shard_v2.prefix_env_hash
                && key_v1 != key_v2
        );

        let user_tc_dir = tmp_dir.join("toolchains/ext/lib/lean");
        let sysroot_root = tmp_dir.join("fake_lean_prefix");
        let sysroot_lib = sysroot_root.join("lib/lean");
        fs::create_dir_all(user_tc_dir.join("UserPkg")).unwrap();
        fs::create_dir_all(sysroot_root.join("bin")).unwrap();
        fs::create_dir_all(sysroot_lib.join("Init")).unwrap();
        fs::write(sysroot_root.join("bin/lean"), b"stub").unwrap();
        let user_olean = user_tc_dir.join("UserPkg/Mod.olean");
        fs::write(&user_olean, [0x11u8; 128]).unwrap();
        fs::write(sysroot_lib.join("Init/Core.olean"), [0x22u8; 128]).unwrap();
        let mixed_lp = format!("{}:{}", user_tc_dir.display(), sysroot_lib.display());
        let mixed_src = "import UserPkg.Mod\nimport Init.Core\ntheorem t : True := trivial\n";
        let mixed_h1 =
            compute_imported_olean_interface_hashes(mixed_src, Path::new(""), Some(&mixed_lp));
        assert!(mixed_h1.iter().any(|e| e.starts_with("UserPkg.Mod:")));
        assert!(!mixed_h1.iter().any(|e| e.starts_with("Init.Core:")));
        fs::write(&user_olean, [0x33u8; 128]).unwrap();
        let mixed_h2 =
            compute_imported_olean_interface_hashes(mixed_src, Path::new(""), Some(&mixed_lp));
        assert_ne!(mixed_h1, mixed_h2);

        let local_lean_lib = tmp_dir.join(".lake/build/lib/lean");
        fs::create_dir_all(local_lean_lib.join("UserPkg")).unwrap();
        fs::write(local_lean_lib.join("UserPkg/Mod.olean"), [0x77u8; 128]).unwrap();
        let project_first = compute_imported_olean_interface_hashes(mixed_src, &tmp_dir, None);
        assert_ne!(project_first, mixed_h2);
        let project_user_mod = project_first
            .iter()
            .find(|x| x.starts_with("UserPkg.Mod:"))
            .unwrap()
            .clone();
        assert!(!mixed_h2.contains(&project_user_mod));
        let explicit_lp_with_project =
            compute_imported_olean_interface_hashes(mixed_src, &tmp_dir, Some(&mixed_lp));
        assert!(explicit_lp_with_project.contains(&project_user_mod));

        std::env::set_var("LEAN_PATH", &mixed_lp);
        let caller_env_with_project =
            compute_imported_olean_interface_hashes(mixed_src, &tmp_dir, None);
        assert_eq!(caller_env_with_project, explicit_lp_with_project);
        let remote_lp = resolve_remote_lean_path(&tmp_dir, None);
        assert!(remote_lp.starts_with(local_lean_lib.to_string_lossy().as_ref()));
        assert!(remote_lp.contains(user_tc_dir.to_string_lossy().as_ref()));
        assert_eq!(
            compute_imported_olean_interface_hashes(mixed_src, &tmp_dir, Some(&remote_lp)),
            explicit_lp_with_project
        );
        let mut lake_ev = HashMap::new();
        lake_ev.insert(
            "LEAN".to_string(),
            sysroot_root.join("bin/lean").to_string_lossy().to_string(),
        );
        lake_ev.insert(
            "LEAN_PATH".to_string(),
            format!("{}:{}", local_lean_lib.display(), sysroot_lib.display()),
        );
        merge_caller_lean_path(&mut lake_ev);
        assert_eq!(
            lake_ev["LEAN_PATH"],
            format!(
                "{}:{}:{}",
                local_lean_lib.display(),
                user_tc_dir.display(),
                sysroot_lib.display()
            )
        );

        let second_tc_root = tmp_dir.join("second_toolchain");
        let second_tc_lib = second_tc_root.join("lib/lean");
        fs::create_dir_all(second_tc_root.join("bin")).unwrap();
        fs::create_dir_all(second_tc_lib.join("ExtraTc")).unwrap();
        fs::write(second_tc_root.join("bin/lean"), b"stub").unwrap();
        let extra_tc_olean = second_tc_lib.join("ExtraTc/Mod.olean");
        fs::write(&extra_tc_olean, [0x91u8; 128]).unwrap();
        let extra_src = "import ExtraTc.Mod\ntheorem t : True := trivial\n";
        let extra_lp = second_tc_lib.to_string_lossy().to_string();
        let extra_h1 =
            compute_imported_olean_interface_hashes(extra_src, &tmp_dir, Some(&extra_lp));
        assert!(extra_h1.iter().any(|e| e.starts_with("ExtraTc.Mod:")));
        fs::write(&extra_tc_olean, [0x92u8; 128]).unwrap();
        let extra_h2 =
            compute_imported_olean_interface_hashes(extra_src, &tmp_dir, Some(&extra_lp));
        assert_ne!(extra_h1, extra_h2);

        let pkg_root_first = tmp_dir.join("pkg_root_first");
        let pkg_root_second = tmp_dir.join("pkg_root_second");
        fs::create_dir_all(pkg_root_first.join("ShadowPkg")).unwrap();
        fs::create_dir_all(pkg_root_second.join("ShadowPkg")).unwrap();
        let shadowed_olean = pkg_root_second.join("ShadowPkg/Sub.olean");
        fs::write(&shadowed_olean, [0xA1u8; 128]).unwrap();
        let shadow_lp = format!("{}:{}", pkg_root_first.display(), pkg_root_second.display());
        let shadow_src = "import ShadowPkg.Sub\ntheorem t : True := trivial\n";
        let shadow_h1 =
            compute_imported_olean_interface_hashes(shadow_src, &tmp_dir, Some(&shadow_lp));
        assert_eq!(shadow_h1, vec!["ShadowPkg.Sub:missing".to_string()]);
        fs::write(&shadowed_olean, [0xA2u8; 128]).unwrap();
        let shadow_h2 =
            compute_imported_olean_interface_hashes(shadow_src, &tmp_dir, Some(&shadow_lp));
        assert_eq!(shadow_h1, shadow_h2);
        let first_olean = pkg_root_first.join("ShadowPkg/Sub.olean");
        fs::write(&first_olean, [0xB1u8; 128]).unwrap();
        let shadow_h3 =
            compute_imported_olean_interface_hashes(shadow_src, &tmp_dir, Some(&shadow_lp));
        assert_ne!(shadow_h3, shadow_h1);
        assert!(shadow_h3[0].starts_with("ShadowPkg.Sub:"));
        assert!(!shadow_h3[0].ends_with(":missing"));

        match prev_lp {
            Some(v) => std::env::set_var("LEAN_PATH", v),
            None => std::env::remove_var("LEAN_PATH"),
        }
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_check_freshens_stale_lake_imports_with_lake_without_deleting() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir =
            std::env::temp_dir().join(format!("turbo_lean_lake_fresh_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("P"))?;
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            dir.join("lakefile.toml"),
            "name = \"p\"\n[[lean_lib]]\nname = \"P\"\n",
        )?;
        fs::write(dir.join("P/A.lean"), "def a : Nat := 1\n")?;
        fs::write(
            dir.join("P/B.lean"),
            "import P.A\ntheorem b : a = 1 := rfl\n",
        )?;
        let lake = |args: &[&str]| Command::new("lake").args(args).current_dir(&dir).output();
        assert!(
            lake(&["build", "P.B"])?.status.success(),
            "Lake fixture must build"
        );
        assert!(!worktree_auto_link_disabled(&dir));
        let old_olean = fs::read(dir.join(".lake/build/lib/lean/P/A.olean"))?;
        std::thread::sleep(std::time::Duration::from_millis(1100));
        fs::write(
            dir.join("P/A.lean"),
            "def a : Nat := 1\ndef a2 : Nat := 2\n",
        )?;
        let olean = |m: &str| dir.join(format!(".lake/build/lib/lean/P/{}.olean", m));
        assert_eq!(
            ensure_project_imports_fresh_for_check(&dir, &[dir.join("P/B.lean")])?,
            1
        );
        assert_ne!(
            fs::read(olean("A"))?,
            old_olean,
            "default must actually rebuild the import"
        );
        // Lake rebuilt the stale import in place of deleting it; nothing else was removed.
        assert!(olean("A").is_file() && olean("B").is_file());
        assert!(lake(&["build", "--no-build", "P.A"])?.status.success());
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_verified_import_stamps_refreshed_target_sidecars() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tree = crate::worktree_test_support::LakeTree::new(
            "refreshed_sidecars",
            &[
                ("P/A.lean", "def a : Nat := 1\n"),
                ("P/B.lean", "import P.A\ntheorem b : a = 1 := rfl\n"),
            ],
        )?;
        let targets = [tree.project.join("P/B.lean")];
        ensure_project_imports_fresh_inner(&tree.project, &targets, None, true, true, None)?;
        for suffix in ["olean.hash", "ilean.hash", "trace"] {
            let sidecar = tree
                .project
                .join(format!(".lake/build/lib/lean/P/A.{suffix}"));
            let original = fs::read(&sidecar)?;
            fs::write(&sidecar, "0")?;
            assert!(
                ensure_project_imports_fresh_inner(&tree.project, &targets, None, true, true, None)
                    .is_err(),
                "accepted {suffix}"
            );
            fs::write(&sidecar, original)?;
        }
        Ok(())
    }

    /// Lake's artifact cache (`LAKE_ARTIFACT_CACHE` + `LAKE_RESTORE_ARTIFACTS`) restores modules
    /// with synthetic traces (`"synthetic": true`, `"inputs": []`, the real `depHash`) and
    /// hardlinked artifacts older than their sources. The post-`lake build` gate accepts them
    /// exactly when `depHash` matches the one recomputed from source, options and imports.
    #[test]
    fn test_lake_artifact_cache_synthetic_traces_verify_by_dep_hash() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let sources = [
            ("P/A.lean", "def a : Nat := 1\n"),
            ("P/M.lean", "import P.A\ntheorem m : a = 1 := rfl\n"),
            ("P/B.lean", "import P.M\ntheorem b : a = 1 := rfl\n"),
        ];
        let tree = crate::worktree_test_support::LakeTree::new("synthetic_traces", &sources)?;
        let lake_cache = tree.root.join("lake-cache");
        // The first build fills Lake's cache, the second restores every module from it.
        for _ in 0..2 {
            fs::remove_dir_all(tree.project.join(".lake/build"))?;
            let out = Command::new("lake")
                .args(["build", "P"])
                .current_dir(&tree.project)
                .env("LAKE_ARTIFACT_CACHE", "true")
                .env("LAKE_RESTORE_ARTIFACTS", "true")
                .env("LAKE_CACHE_DIR", &lake_cache)
                .output()?;
            anyhow::ensure!(
                out.status.success(),
                "{}",
                String::from_utf8_lossy(&out.stderr)
            );
        }
        let trace = |m: &str| tree.project.join(format!(".lake/build/lib/lean/P/{m}.trace"));
        for m in ["A", "M"] {
            let tv: serde_json::Value = serde_json::from_slice(&fs::read(trace(m))?)?;
            assert_eq!(tv["synthetic"], true, "{m}: fixture must be cache-restored");
            assert_eq!(tv["inputs"], serde_json::json!([]), "{m}");
        }
        // Rewritten sources are newer than the cache's hardlinked artifacts.
        for (rel, src) in sources {
            fs::write(tree.project.join(rel), src)?;
        }
        let a_olean = tree.project.join(".lake/build/lib/lean/P/A.olean");
        let ir_dir = tree.project.join(".lake/build/ir");
        let sidecars = |src: &str, recomputed: bool| {
            let f = if recomputed {
                crate::module_builder::verify_module_lake_sidecars_dep_hash_recomputed_ext
            } else {
                crate::module_builder::verify_module_lake_sidecars_inner_opts_ext
            };
            f(&a_olean, Some(&ir_dir), "P/A", src, false, false, false, true, true)
        };
        for src in [sources[0].1, "def a : Nat := 2\n"] {
            assert!(
                sidecars(src, false).is_err(),
                "a synthetic trace never passes the sidecar check alone"
            );
            assert!(
                sidecars(src, true).is_ok(),
                "a caller that recomputes depHash judges the source itself"
            );
            fs::write(tree.project.join("P/A.lean"), src)?;
            assert_eq!(
                crate::fast_check::kernel_audit_olean_state_label_for_test(
                    &tree.project.join("P/A.lean")
                ),
                "stale",
                "`audit-spec --kernel` never reads a synthetic trace as fresh"
            );
        }
        fs::write(tree.project.join("P/A.lean"), sources[0].1)?;

        let cfg = crate::module_builder::resolve_project_config(&tree.project)?;
        let mut dag = crate::module_builder::build_module_dag_with_trust(&cfg, &[], false)?;
        let requester = dag.nodes.get("P.M").expect("P.M in DAG").clone();
        dag.nodes.remove("P.A");
        assert!(
            crate::module_builder::compute_lake_export_info(
                &cfg,
                &dag,
                &requester,
                "P.A",
                &mut HashMap::new(),
                &mut HashSet::new(),
            )
            .is_err(),
            "outside the DAG nothing recomputes a synthetic trace's depHash"
        );

        let targets = [tree.project.join("P/B.lean")];
        let gate = || ensure_project_imports_fresh_inner(&tree.project, &targets, None, true, true, None);
        assert_eq!(gate()?, 0, "matching synthetic traces are fresh");

        let original = fs::read(trace("A"))?;
        let mut forged: serde_json::Value = serde_json::from_slice(&original)?;
        forged["depHash"] = serde_json::json!("0123456789abcdef");
        fs::write(trace("A"), serde_json::to_vec(&forged)?)?;
        assert!(gate().is_err(), "a synthetic trace with a foreign depHash");
        fs::write(trace("A"), &original)?;
        assert_eq!(gate()?, 0);

        fs::write(tree.project.join("P/A.lean"), "def a : Nat := 1\ndef a2 := 2\n")?;
        assert!(gate().is_err(), "a source edit after the restore");
        Ok(())
    }

    #[test]
    fn test_local_host_reads_remain_ineligible_for_stamp_reuse() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = std::env::temp_dir().join(format!(
            "turbo_host_stamp_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(dir.join("P"))?;
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            dir.join("lakefile.toml"),
            "name = \"p\"\n[[lean_lib]]\nname = \"P\"\n",
        )?;
        fs::write(dir.join("P/A.lean"), "initialize stampEnv : Option String ← IO.getEnv \"TURBO_STAMP_TEST\"\ndef a : Nat := 1\n")?;
        fs::write(
            dir.join("P/B.lean"),
            "import P.A\ntheorem b : a = 1 := rfl\n",
        )?;
        assert!(Command::new("lake")
            .args(["build", "P.B"])
            .current_dir(&dir)
            .output()?
            .status
            .success());
        let target = [dir.join("P/B.lean")];
        assert_eq!(ensure_project_imports_fresh_for_check(&dir, &target)?, 1);
        let artifact = dir.join(".lake/build/lib/lean/P/A.olean");
        let before = fs::metadata(&artifact)?.modified()?;
        assert!(!load_verified_project_manifest(&dir)
            .is_some_and(|m| m.modules.contains_key("P/A.lean")));
        for _ in 0..2 {
            crate::module_builder::reset_lake_inputs_tag_memo();
            assert_eq!(ensure_project_imports_fresh_for_check(&dir, &target)?, 1);
            assert!(fs::metadata(&artifact)?.modified()? >= before);
        }
        fs::write(dir.join("P/A.lean"), "initialize stampEnv : Option String ← IO.getEnv \"TURBO_STAMP_TEST_CHANGED\"\ndef a : Nat := 1\n")?;
        assert_eq!(ensure_project_imports_fresh_for_check(&dir, &target)?, 1);
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn test_untracked_include_str_remains_ineligible_for_stamp_reuse() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = std::env::temp_dir().join(format!(
            "turbo_include_stamp_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(dir.join("P"))?;
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            dir.join("lakefile.toml"),
            "name = \"p\"\n[[lean_lib]]\nname = \"P\"\n",
        )?;
        fs::write(dir.join("P/data.txt"), "before")?;
        fs::write(
            dir.join("P/A.lean"),
            "def data : String := include_str \"data.txt\"\n",
        )?;
        fs::write(dir.join("P/B.lean"), "import P.A\n")?;
        let output = Command::new("lake")
            .args(["build", "P.B"])
            .current_dir(&dir)
            .output()?;
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let target = [dir.join("P/B.lean")];
        assert_eq!(ensure_project_imports_fresh_for_check(&dir, &target)?, 1);
        let artifact = dir.join(".lake/build/lib/lean/P/A.olean");
        let before = fs::read(&artifact)?;
        fs::write(dir.join("P/data.txt"), "after")?;
        crate::module_builder::reset_lake_inputs_tag_memo();
        assert_eq!(ensure_project_imports_fresh_for_check(&dir, &target)?, 1);
        assert_ne!(
            before,
            fs::read(&artifact)?,
            "data-only edit must rebuild the artifact"
        );
        assert!(!load_verified_project_manifest(&dir)
            .is_some_and(|m| m.modules.contains_key("P/A.lean")));
        let mut cfg = crate::module_builder::resolve_project_config(&dir)?;
        let pkg = cfg.root_pkg.clone();
        let spec = crate::module_builder::resolve_module_in_package(&pkg, false, "P.A")
            .expect("dependency module");
        cfg.root_pkg.pkg_root = dir.join("consumer");
        cfg.dep_pkgs.push(pkg);
        let src = fs::read_to_string(dir.join("P/A.lean"))?;
        assert!(
            crate::module_builder::spec_source_has_disallowed_elab_host_effects(&cfg, &spec, &src)
        );
        let mut cache = crate::module_builder::LakeClosureCache::for_project(&cfg);
        assert!(crate::module_builder::lake_closure_export_info(
            &cfg,
            &spec,
            false,
            &mut cache,
            &mut HashSet::new(),
        )
        .is_none());
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn test_optout_stale_import_check_preserves_lake_tree_with_and_without_config() -> Result<()> {
        use crate::worktree_test_support::{assert_stale_error, snapshot, LakeTree};
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        for lake_config in [true, false] {
            let tree = LakeTree::imports("stale_check")?;
            tree.opt_out()?;
            tree.stale_import()?;
            // A valid manifest exercises the rewrite branch, as well as stale artifact removal.
            let cfg = crate::module_builder::resolve_project_config(&tree.project)?;
            let manifest = crate::module_builder::VerifiedDepManifest {
                pkg_name: cfg.root_pkg.name.clone(),
                toolchain: cfg.toolchain.clone(),
                lean_githash: cfg.lean_githash.clone(),
                pkg_config_digest: cfg.root_pkg.config_digest.clone(),
                lake_inputs_digest: crate::module_builder::workspace_lake_inputs_digest(&cfg)?,
                workspace_config_digest: cfg.canonical_config_digest.clone(),
                allowed_axioms: crate::splitter::allowed_axioms(),
                kernel_policy_digest: crate::splitter::current_policy_identity(),
                modules: std::collections::BTreeMap::from([(
                    "P/A.lean".into(),
                    crate::module_builder::VerifiedDepModuleEntry {
                        src_blake3: "previous source".into(),
                        olean_artifact_digest: "previous artifact".into(),
                        lake_inputs_digest: crate::module_builder::workspace_lake_inputs_digest(
                            &cfg,
                        )?,
                        kernel_audited: true,
                        import_olean_digests: Default::default(),
                        artifact_stat_fingerprint: String::new(),
                        ..Default::default()
                    },
                )]),
                ..Default::default()
            };
            fs::write(
                verified_sources_manifest_path(&tree.project),
                serde_json::to_vec(&manifest)?,
            )?;
            assert!(load_verified_project_manifest(&tree.project).is_some());
            if !lake_config {
                fs::remove_file(tree.project.join("lakefile.toml"))?;
            }
            tree.prepare_snapshot(".lake/build/lib/lean/P/A.olean")?;
            let before = snapshot(&tree.project)?;
            let mut store = TurboStore::open(Some(&tree.root.join("cache")))?;
            // Cover both the single-file and directory check callers.
            for target in [tree.project.join("P/Target.lean"), tree.project.join("P")] {
                let err = crate::check::run_check_command(
                    &mut store,
                    false,
                    true,
                    target,
                    None,
                    tree.project.clone(),
                    None,
                    false,
                    None,
                )
                .unwrap_err();
                assert_stale_error(&err);
                assert_eq!(
                    snapshot(&tree.project)?,
                    before,
                    "check mutated Lake tree (config={lake_config})"
                );
            }
        }
        for manifest_backed in [false, true] {
            let tree = LakeTree::imports("missing_trace")?;
            let mut store = TurboStore::open(Some(&tree.root.join("cache")))?;
            if manifest_backed {
                crate::module_builder::build_project_modules_native(
                    &mut store,
                    &tree.project,
                    &["P.Middle".into()],
                    "trusted-internal",
                    1,
                    false,
                    true,
                    None,
                )?;
                assert!(verified_sources_manifest_path(&tree.project).is_file());
            } else {
                assert!(!verified_sources_manifest_path(&tree.project).exists());
            }
            fs::remove_file(tree.project.join(".lake/build/lib/lean/P/A.trace"))?;
            tree.opt_out()?;
            tree.prepare_snapshot(".lake/build/lib/lean/P/A.olean")?;
            let before = snapshot(&tree.project)?;
            let err = crate::check::run_check_command(
                &mut store,
                false,
                true,
                tree.project.join("P/Target.lean"),
                None,
                tree.project.clone(),
                None,
                false,
                None,
            )
            .unwrap_err();
            assert_stale_error(&err);
            assert_eq!(
                snapshot(&tree.project)?,
                before,
                "missing-trace check mutated Lake tree (manifest={manifest_backed})"
            );
        }
        Ok(())
    }

    /// A project with Lake file inputs, laid out by hand because `LakeTree` uses a `lakefile.toml`
    /// (which cannot declare inputs). `Smoke.Shared` is deliberately buildable by two libraries.
    fn input_bearing_tree(tag: &str) -> Result<PathBuf> {
        let proj = std::env::temp_dir().join(format!(
            "turbo_lake_inputs_{tag}_{}_{}",
            std::process::id(),
            pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&proj);
        fs::create_dir_all(proj.join("Smoke"))?;
        fs::create_dir_all(proj.join("Data"))?;
        fs::create_dir_all(proj.join(".lake/build/lib/lean/Smoke"))?;
        fs::write(
            proj.join("lean-toolchain"),
            include_str!("../../../../lean/lean-toolchain"),
        )?;
        fs::write(
            proj.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage demo\ninput_dir smokeSources where\n  path := \"Data\"\n  filter := .extension \"sol\"\n@[default_target]\nlean_lib «Smoke» where\n  globs := #[.one `Smoke.A, .one `Smoke.Shared]\n  needs := #[smokeSources]\nlean_lib Other where\n  roots := #[`Other]\nlean_lib Later where\n  globs := #[.one `Smoke.Shared]\n",
        )?;
        fs::write(proj.join("Smoke/A.lean"), "def a : Nat := 1\n")?;
        fs::write(proj.join("Smoke/Shared.lean"), "def s : Nat := 1\n")?;
        fs::write(proj.join("Other.lean"), "def o : Nat := 1\n")?;
        fs::write(proj.join("Data/a.sol"), "contract A {}")?;
        Ok(proj)
    }

    /// `lake build <Mod>` builds the module under Lake's own attribution -- the **last** library
    /// that can build it -- and that library's `extraDep` may carry none of the `needs` naming the
    /// input the module reads. Lake then finds the dep trace unchanged by an input edit and reports
    /// the module up to date, so the "refresh" leaves the stale `.olean` in place and the caller
    /// goes on to check against it. Deleting the artifacts first is not enough either: Lake can
    /// restore one from its artifact cache keyed on that same input-blind trace. The refresh must
    /// ask for the library instead.
    #[test]
    fn test_lake_refresh_targets_substitutes_the_input_bearing_library() -> Result<()> {
        let proj = input_bearing_tree("refresh_targets")?;
        if crate::module_builder::resolve_project_config(&proj).is_err() {
            let _ = fs::remove_dir_all(&proj);
            return Ok(());
        }
        let cfg = crate::module_builder::resolve_project_config(&proj)?;
        // The hazard is real: Lake attributes `Smoke.Shared` to `Later`, which has no `needs`.
        assert_eq!(
            crate::module_builder::resolve_module_in_package(&cfg.root_pkg, true, "Smoke.Shared")
                .expect("Smoke.Shared resolves")
                .target_name,
            "Later"
        );
        assert_eq!(
            lake_refresh_targets(&proj, &["Smoke.Shared".to_string()]),
            vec!["Smoke".to_string()],
            "a module an input-bearing library can build must be refreshed by library name"
        );
        assert_eq!(
            lake_refresh_targets(&proj, &["Smoke.A".to_string()]),
            vec!["Smoke".to_string()]
        );
        // A module no input-bearing library can build is passed through untouched, so the refresh
        // stays as narrow as it was for everything the inputs cannot reach.
        assert_eq!(
            lake_refresh_targets(&proj, &["Other".to_string()]),
            vec!["Other".to_string()]
        );
        assert_eq!(
            lake_refresh_targets(
                &proj,
                &[
                    "Smoke.A".to_string(),
                    "Smoke.Shared".to_string(),
                    "Other".to_string()
                ]
            ),
            vec!["Smoke".to_string(), "Other".to_string()]
        );
        // A project without inputs keeps the exact module list it had before.
        let plain = std::env::temp_dir().join(format!(
            "turbo_lake_plain_targets_{}_{}",
            std::process::id(),
            pack::next_tmp_id()
        ));
        fs::create_dir_all(&plain)?;
        fs::write(
            plain.join("lean-toolchain"),
            include_str!("../../../../lean/lean-toolchain"),
        )?;
        fs::write(
            plain.join("lakefile.toml"),
            "name = \"plain\"\n[[lean_lib]]\nname = \"P\"\nglobs = [\"P.+\"]\n[[lean_exe]]\nname = \"runner\"\nroot = \"Main\"\n",
        )?;
        let mods = vec!["P.A".to_string(), "P.B".to_string()];
        assert_eq!(lake_refresh_targets(&plain, &mods), mods);
        assert_eq!(
            lake_refresh_targets(&plain, &["P.A".to_string(), "Main".to_string()]),
            vec!["@plain/runner:exe".to_string(), "P.A".to_string()],
            "a lean_exe root module must translate to @<pkg>/<exe>:exe so Lake relinks the binary"
        );
        let dep_dir = plain.join(".lake/packages/dep");
        fs::create_dir_all(dep_dir.join("Dep"))?;
        fs::write(
            dep_dir.join("lakefile.toml"),
            "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\nglobs = [\"Dep.+\"]\n",
        )?;
        fs::write(dep_dir.join("Dep/D.lean"), "def dVal : Nat := 1\n")?;
        fs::write(
            plain.join("lake-manifest.json"),
            "{\"version\":\"1.1.0\",\"packagesDir\":\".lake/packages\",\"packages\":[{\"type\":\"path\",\"name\":\"dep\",\"dir\":\".lake/packages/dep\"}]}\n",
        )?;
        assert_eq!(
            lake_refresh_targets(&plain, &["Dep.D".to_string()]),
            vec!["+Dep.D".to_string()],
            "a dependency module without input-bearing libs must be qualified with `+` so Lake builds it"
        );
        let _ = fs::remove_dir_all(&plain);
        let _ = fs::remove_dir_all(&proj);
        Ok(())
    }

    /// #813: after a single-file `check`, changed Lake inputs refresh only input-bearing targets
    /// in the checked file's import cone (its imports, its reverse dependents and their imports).
    /// `Other` is unrelated to `Smoke`, so `Smoke` is deferred,
    /// stays stale on disk, and the inputs digest is not recorded over it. A file that is itself
    /// input-bearing still refreshes `Smoke`.
    #[test]
    fn single_file_check_refreshes_only_input_bearing_targets_in_its_import_cone() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let proj = input_bearing_tree("cone")?;
        let built = crate::module_builder::resolve_project_config(&proj).is_ok()
            && Command::new("lake").arg("build").arg("Smoke").arg("Other").current_dir(&proj).output().is_ok_and(|o| o.status.success());
        let res = (|| -> Result<()> {
            if !built {
                return Ok(());
            }
            let store = TurboStore::open(Some(&proj.join(".store")))?;
            let olean = proj.join(".lake/build/lib/lean/Smoke/A.olean");
            let before = fs::metadata(&olean)?.modified()?;
            fs::write(proj.join("Data/a.sol"), "contract A { uint x; }")?;
            recheck_dependents_if_nonlocal_for_check(&store, &proj, Path::new("Other.lean"), false, true, false, true)?;
            assert_eq!(fs::metadata(&olean)?.modified()?, before, "unrelated input-bearing `Smoke` must not be rebuilt");
            assert!(lake_inputs_changed_since_manifest(&proj), "deferred targets must stay recorded as stale");
            assert_eq!(crate::phase_timing::check_activity(), "hydrating traces");
            recheck_dependents_if_nonlocal_for_check(&store, &proj, Path::new("Smoke/A.lean"), false, true, false, true)?;
            assert_ne!(fs::metadata(&olean)?.modified()?, before, "an input-bearing target in the cone is refreshed");
            Ok(())
        })();
        crate::phase_timing::set_check_activity("");
        let _ = fs::remove_dir_all(&proj);
        res
    }

    /// A dependency's input-bearing executable the reader refused (a duplicate root) cannot be
    /// refreshed, so the recheck path must not record the inputs digest over it: the digest
    /// stays deferred (`lake_inputs_changed_since_manifest` keeps reading true) until the named
    /// dependency config is fixed. Deleting the `unsupported_input_exes` deferral arm records
    /// the digest here and fails this test.
    #[test]
    fn unsupported_input_exes_keep_the_inputs_digest_deferred() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let proj = std::env::temp_dir().join(format!(
            "turbo_lake_inputs_dupdefer_{}_{}",
            std::process::id(),
            pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&proj);
        fs::create_dir_all(proj.join("vendor/dep"))?;
        fs::write(
            proj.join("lean-toolchain"),
            include_str!("../../../../lean/lean-toolchain"),
        )?;
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"app\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\n[[require]]\nname = \"dep\"\npath = \"vendor/dep\"\n",
        )?;
        fs::write(proj.join("App.lean"), "def a : Nat := 1\n")?;
        fs::write(
            proj.join("vendor/dep/lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage dep\ninput_file hand where\n  path := \"data.txt\"\nlean_exe dupa where\n  root := `DupRoot\n  needs := #[hand]\nlean_exe dupb where\n  root := `DupRoot\n  needs := #[hand]\n",
        )?;
        fs::write(proj.join("vendor/dep/lean-toolchain"), include_str!("../../../../lean/lean-toolchain"))?;
        fs::write(proj.join("vendor/dep/data.txt"), "x\n")?;
        fs::write(proj.join("vendor/dep/DupRoot.lean"), "def main : IO Unit := pure ()\n")?;
        fs::write(
            proj.join("lake-manifest.json"),
            r#"{"version":7,"packagesDir":".lake/packages","packages":[{"type":"path","name":"dep","dir":"vendor/dep","inherited":false,"scope":""}]}"#,
        )?;
        let built = crate::module_builder::resolve_project_config(&proj).is_ok()
            && Command::new("lake").arg("build").arg("App").current_dir(&proj).output().is_ok_and(|o| o.status.success());
        let res = (|| -> Result<()> {
            if !built {
                return Ok(());
            }
            let store = TurboStore::open(Some(&proj.join(".store")))?;
            assert!(lake_inputs_changed_since_manifest(&proj), "no inputs digest is recorded yet");
            recheck_dependents_if_nonlocal_for_check(&store, &proj, Path::new("App.lean"), false, true, false, false)?;
            // The seed plan ran to the hydrate step (as the sibling cone test pins), so the
            // deferred digest below is the deferral arm's doing, not an early return's.
            assert_eq!(crate::phase_timing::check_activity(), "hydrating traces");
            assert!(
                lake_inputs_changed_since_manifest(&proj),
                "an unrefreshable input-bearing dependency executable must keep the inputs digest deferred"
            );
            Ok(())
        })();
        crate::phase_timing::set_check_activity("");
        let _ = fs::remove_dir_all(&proj);
        res
    }

    /// The control for the deferral above: the same dependency with DISTINCT executable roots
    /// has nothing the reader refuses, so the recheck records the inputs digest and
    /// `lake_inputs_changed_since_manifest` flips to false. This is what shows the
    /// `unsupported_input_exes` arm, not some unrelated failure, is what keeps the ambiguous
    /// fixture deferred.
    #[test]
    fn supported_input_exes_record_the_inputs_digest() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let proj = std::env::temp_dir().join(format!(
            "turbo_lake_inputs_cleanrecord_{}_{}",
            std::process::id(),
            pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&proj);
        fs::create_dir_all(proj.join("vendor/dep"))?;
        fs::write(
            proj.join("lean-toolchain"),
            include_str!("../../../../lean/lean-toolchain"),
        )?;
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"app\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\n[[require]]\nname = \"dep\"\npath = \"vendor/dep\"\n",
        )?;
        fs::write(proj.join("App.lean"), "def a : Nat := 1\n")?;
        // The executables' root modules are owned by a library of the dependency: the replay
        // walk identifies a dependency module only through a registered library's names, so a
        // lib-less executable root reads as an unidentified prebuilt once Lake has built its
        // `.olean` (that lib-less shape is an upstream-packet row, not this test's subject).
        fs::write(
            proj.join("vendor/dep/lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage dep\ninput_file hand where\n  path := \"data.txt\"\nlean_lib Dup where\n  roots := #[`DupRoot, `OtherRoot]\nlean_exe dupa where\n  root := `DupRoot\n  needs := #[hand]\nlean_exe dupb where\n  root := `OtherRoot\n  needs := #[hand]\n",
        )?;
        fs::write(proj.join("vendor/dep/lean-toolchain"), include_str!("../../../../lean/lean-toolchain"))?;
        fs::write(proj.join("vendor/dep/data.txt"), "x\n")?;
        fs::write(proj.join("vendor/dep/DupRoot.lean"), "def main : IO Unit := pure ()\n")?;
        fs::write(proj.join("vendor/dep/OtherRoot.lean"), "def main : IO Unit := pure ()\n")?;
        fs::write(
            proj.join("lake-manifest.json"),
            r#"{"version":7,"packagesDir":".lake/packages","packages":[{"type":"path","name":"dep","dir":"vendor/dep","inherited":false,"scope":""}]}"#,
        )?;
        let built = crate::module_builder::resolve_project_config(&proj).is_ok()
            && Command::new("lake").arg("build").arg("App").current_dir(&proj).output().is_ok_and(|o| o.status.success());
        let res = (|| -> Result<()> {
            if !built {
                return Ok(());
            }
            let store = TurboStore::open(Some(&proj.join(".store")))?;
            assert!(lake_inputs_changed_since_manifest(&proj), "no inputs digest is recorded yet");
            recheck_dependents_if_nonlocal_for_check(&store, &proj, Path::new("App.lean"), false, true, false, false)?;
            assert_eq!(crate::phase_timing::check_activity(), "hydrating traces");
            assert!(
                !lake_inputs_changed_since_manifest(&proj),
                "with nothing refused, the recheck records the inputs digest"
            );
            Ok(())
        })();
        crate::phase_timing::set_check_activity("");
        let _ = fs::remove_dir_all(&proj);
        res
    }

    /// A ROOT-package input-bearing executable the reader refused enters the deferral
    /// complement: it fails config resolution only when it is SELECTED (a default target, or
    /// any target when none is declared), so a non-default one reaches the seed plan, where
    /// recording the inputs digest over it would drop its refresh silently. A supported root
    /// executable beside it keeps its seed specs. Config-only, so it needs no `lake`.
    #[test]
    fn root_refused_input_exes_enter_the_deferral_complement() -> Result<()> {
        let proj = std::env::temp_dir().join(format!(
            "turbo_lake_inputs_rootdefer_{}_{}",
            std::process::id(),
            pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&proj);
        fs::create_dir_all(&proj)?;
        fs::write(
            proj.join("lean-toolchain"),
            include_str!("../../../../lean/lean-toolchain"),
        )?;
        fs::write(
            proj.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage app\n@[default_target] lean_lib App\ninput_file hand where\n  path := \"data.txt\"\nlean_exe escTool where\n  srcDir := \"..\"\n  needs := #[hand]\nlean_exe cleanTool where\n  root := `CleanTool\n  needs := #[hand]\n",
        )?;
        fs::write(proj.join("App.lean"), "def a : Nat := 1\n")?;
        fs::write(proj.join("EscTool.lean"), "def main : IO Unit := pure ()\n")?;
        fs::write(proj.join("CleanTool.lean"), "def main : IO Unit := pure ()\n")?;
        fs::write(proj.join("data.txt"), "x\n")?;
        let cfg = crate::module_builder::resolve_project_config(&proj)?;
        let esc = cfg.root_pkg.exes.iter().find(|e| e.name == "escTool").unwrap();
        assert!(esc.src_dir_refused && esc.unsupported.is_some(), "{:?}", esc.unsupported);
        let plan = lake_input_seed_plan(&proj, &cfg, None);
        assert_eq!(
            plan.unsupported_input_exes,
            vec!["app/escTool".to_string()],
            "the refused root executable is named for the deferral"
        );
        assert!(
            plan.input_exes.iter().any(|s| s == "@app/cleanTool:exe")
                && !plan.input_exes.iter().any(|s| s.contains("escTool")),
            "the supported sibling keeps its seed spec, the refused one yields none: {:?}",
            plan.input_exes
        );
        let _ = fs::remove_dir_all(&proj);
        Ok(())
    }

    /// Where this environment REQUIRES the lake-driven tests to run instead of skipping
    /// (CI, or an explicit ask), mirroring the prefetch tests' gate in `module_builder`'s
    /// own tests module (which is private to it, hence this local copy of the two keys).
    fn lake_tests_required() -> bool {
        let is = |key: &str, value: &str| std::env::var_os(key).is_some_and(|v| v.to_str() == Some(value));
        is("TURBO_LEAN_REQUIRE_LAKE_TESTS", "1") || is("GITHUB_ACTIONS", "true")
    }

    /// The root-side deferral end to end: a non-default root executable with a refused
    /// `srcDir` and `needs` cannot be refreshed, so the recheck must not record the inputs
    /// digest over it. This deferral is permanent by design - the config is one Lake accepts,
    /// and editing it never moves the inputs digest (input names and bytes), so recording once
    /// would skip a refresh no later edit re-runs. The plan-level read is
    /// `root_refused_input_exes_enter_the_deferral_complement`; this covers the recheck arm,
    /// and `root_supported_input_exes_record_the_inputs_digest` is its positive control.
    #[test]
    fn root_unsupported_input_exes_keep_the_inputs_digest_deferred() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let proj = std::env::temp_dir().join(format!(
            "turbo_lake_inputs_rootdefer_e2e_{}_{}",
            std::process::id(),
            pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&proj);
        fs::create_dir_all(&proj)?;
        fs::write(
            proj.join("lean-toolchain"),
            include_str!("../../../../lean/lean-toolchain"),
        )?;
        fs::write(
            proj.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage app\n@[default_target] lean_lib App\ninput_file hand where\n  path := \"data.txt\"\nlean_exe escTool where\n  srcDir := \"..\"\n  needs := #[hand]\n",
        )?;
        fs::write(proj.join("App.lean"), "def a : Nat := 1\n")?;
        fs::write(proj.join("EscTool.lean"), "def main : IO Unit := pure ()\n")?;
        fs::write(proj.join("data.txt"), "x\n")?;
        let built = crate::module_builder::resolve_project_config(&proj).is_ok()
            && Command::new("lake").arg("build").arg("App").current_dir(&proj).output().is_ok_and(|o| o.status.success());
        let res = (|| -> Result<()> {
            if !built {
                anyhow::ensure!(!lake_tests_required(), "`lake build App` must run where lake tests are required");
                return Ok(());
            }
            let store = TurboStore::open(Some(&proj.join(".store")))?;
            assert!(lake_inputs_changed_since_manifest(&proj), "no inputs digest is recorded yet");
            recheck_dependents_if_nonlocal_for_check(&store, &proj, Path::new("App.lean"), false, true, false, false)?;
            assert_eq!(crate::phase_timing::check_activity(), "hydrating traces");
            assert!(
                lake_inputs_changed_since_manifest(&proj),
                "an unrefreshable input-bearing ROOT executable must keep the inputs digest deferred"
            );
            Ok(())
        })();
        crate::phase_timing::set_check_activity("");
        let _ = fs::remove_dir_all(&proj);
        res
    }

    /// The root-side control: the same fixture with a CONTAINED `srcDir := "tools"` has
    /// nothing the reader refuses, so the recheck refreshes `@app/escTool:exe` and records
    /// the inputs digest. This is what shows the deferral above comes from the
    /// `unsupported_input_exes` arm rather than a hydrate failure or any other deferral
    /// cause, which keep the digest deferred too.
    #[test]
    fn root_supported_input_exes_record_the_inputs_digest() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let proj = std::env::temp_dir().join(format!(
            "turbo_lake_inputs_rootrecord_{}_{}",
            std::process::id(),
            pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&proj);
        fs::create_dir_all(proj.join("tools"))?;
        fs::write(
            proj.join("lean-toolchain"),
            include_str!("../../../../lean/lean-toolchain"),
        )?;
        fs::write(
            proj.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage app\n@[default_target] lean_lib App\ninput_file hand where\n  path := \"data.txt\"\nlean_exe escTool where\n  root := `EscTool\n  srcDir := \"tools\"\n  needs := #[hand]\n",
        )?;
        fs::write(proj.join("App.lean"), "def a : Nat := 1\n")?;
        fs::write(proj.join("tools/EscTool.lean"), "def main : IO Unit := pure ()\n")?;
        fs::write(proj.join("data.txt"), "x\n")?;
        let built = crate::module_builder::resolve_project_config(&proj).is_ok()
            && Command::new("lake").arg("build").arg("App").current_dir(&proj).output().is_ok_and(|o| o.status.success());
        let res = (|| -> Result<()> {
            if !built {
                anyhow::ensure!(!lake_tests_required(), "`lake build App` must run where lake tests are required");
                return Ok(());
            }
            let store = TurboStore::open(Some(&proj.join(".store")))?;
            assert!(lake_inputs_changed_since_manifest(&proj), "no inputs digest is recorded yet");
            recheck_dependents_if_nonlocal_for_check(&store, &proj, Path::new("App.lean"), false, true, false, false)?;
            assert_eq!(crate::phase_timing::check_activity(), "hydrating traces");
            assert!(
                !lake_inputs_changed_since_manifest(&proj),
                "with a contained srcDir nothing is refused, so the recheck records the inputs digest"
            );
            Ok(())
        })();
        crate::phase_timing::set_check_activity("");
        let _ = fs::remove_dir_all(&proj);
        res
    }

    /// #797: `--disallow-statement-changes` refuses a statement change against `HEAD` before any
    /// Lean or Lake run, and lets a proof-only edit through.
    #[test]
    fn disallow_statement_changes_refuses_statement_edits_only() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let dir = std::env::temp_dir().join(format!("turbo_stmt_gate_{}_{}", std::process::id(), pack::next_tmp_id()));
        fs::create_dir_all(&dir)?;
        let Some(git) = crate::trusted_tools::discover_or_skip_trusted_git_for_test(&dir)? else {
            let _ = fs::remove_dir_all(&dir);
            return Ok(());
        };
        let res = (|| -> Result<()> {
            fs::write(dir.join("T.lean"), "theorem t : 1 = 1 := rfl\n")?;
            for args in [&["init", "-q"][..], &["add", "T.lean"], &["-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "base"]] {
                anyhow::ensure!(Command::new(&git).args(args).current_dir(&dir).env("GIT_CONFIG_GLOBAL", "/dev/null").status()?.success());
            }
            fs::write(dir.join("T.lean"), "theorem t : 2 = 2 := rfl\n")?;
            ensure_no_statement_changes_for_check(&dir, Path::new("T.lean"))?;
            let _disallow = EnvGuard::set(DISALLOW_STATEMENT_CHANGES_ENV, "1");
            let err = ensure_no_statement_changes_for_check(&dir, Path::new("T.lean")).expect_err("statement edit must be refused");
            assert!(format!("{err:#}").contains("STATEMENT CHANGED"), "{err:#}");
            fs::write(dir.join("T.lean"), "theorem t : 1 = 1 := by rfl\n")?;
            ensure_no_statement_changes_for_check(&dir, Path::new("T.lean"))
        })();
        let _ = fs::remove_dir_all(&dir);
        res
    }

    /// A manifest entry has to name the input bytes it was recorded against, and a *missing* entry
    /// has to read as stale once the package declares inputs.
    ///
    /// `build <OneLib>` re-stamps the manifest header for the whole package, and the lake-delegated
    /// refresh *deletes* the entries it hands to Lake, so "header current, entry absent" is exactly
    /// the state a partial rebuild leaves behind for the library it did not touch. Every other
    /// signal `ensure_project_imports_fresh_for_check` has -- the `.lean` source hash, the `.olean`
    /// mtime -- is unmoved by a `.sol` edit, so treating an absent entry as fresh accepted an
    /// `.olean` elaborated against bytes that are gone.
    ///
    /// The worktree opt-out turns the verdict into an error naming the stale modules, which is what
    /// lets this assert "stale" without running Lake.
    #[test]
    fn test_check_treats_absent_and_input_stale_manifest_entries_as_stale() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let proj = input_bearing_tree("manifest_entries")?;
        if crate::module_builder::resolve_project_config(&proj).is_err() {
            let _ = fs::remove_dir_all(&proj);
            return Ok(());
        }
        fs::write(
            proj.join("Smoke/B.lean"),
            "import Smoke.A\ntheorem b : a = 1 := rfl\n",
        )?;
        fs::write(
            proj.join("turbo-lean.toml"),
            "[worktree]\nauto_link = false\n",
        )?;
        // A plausible warm `.lake/build`: the `.olean` exists and is newer than its source, so
        // every mtime check below reports fresh and only the manifest can object.
        let olean = proj.join(".lake/build/lib/lean/Smoke/A.olean");
        let mut store = TurboStore::open(Some(&proj.join(".turbo-test-store")))?;
        fs::remove_file(proj.join("turbo-lean.toml"))?;
        crate::module_builder::build_project_modules_native(
            &mut store,
            &proj,
            &["Smoke.A".to_string()],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )?;
        fs::write(
            proj.join("turbo-lean.toml"),
            "[worktree]\nauto_link = false\n",
        )?;
        fs::File::options()
            .write(true)
            .open(&olean)?
            .set_modified(std::time::SystemTime::now() + std::time::Duration::from_secs(2))?;
        let olean_digest = crate::module_builder::compute_olean_artifact_set_digest(&olean)?;

        let a_src = fs::read_to_string(proj.join("Smoke/A.lean"))?;
        type Entry = crate::module_builder::VerifiedDepModuleEntry;
        let write_manifest = |entry: Option<Entry>| -> Result<()> {
            let cfg = crate::module_builder::resolve_project_config(&proj)?;
            let manifest = crate::module_builder::VerifiedDepManifest {
                pkg_name: cfg.root_pkg.name.clone(),
                toolchain: cfg.toolchain.clone(),
                lean_githash: cfg.lean_githash.clone(),
                pkg_config_digest: cfg.root_pkg.config_digest.clone(),
                // Always the *current* digest: the point is that a current header must not vouch
                // for an entry that is absent or was recorded against older bytes.
                lake_inputs_digest: crate::module_builder::workspace_lake_inputs_digest(&cfg)?,
                workspace_config_digest: cfg.canonical_config_digest.clone(),
                allowed_axioms: crate::splitter::allowed_axioms(),
                kernel_policy_digest: crate::splitter::current_policy_identity(),
                modules: entry
                    .into_iter()
                    .map(|e| ("Smoke/A.lean".to_string(), e))
                    .collect(),
                ..Default::default()
            };
            fs::write(
                verified_sources_manifest_path(&proj),
                serde_json::to_vec(&manifest)?,
            )?;
            assert!(
                load_verified_project_manifest(&proj).is_some(),
                "the fixture manifest must be accepted, or the assertions below prove nothing"
            );
            assert!(
                !lake_inputs_changed_since_manifest(&proj),
                "the header must read as current, so only the entry is under test"
            );
            Ok(())
        };
        let fresh_entry = |inputs_digest: String| Entry {
            src_blake3: blake3::hash(a_src.as_bytes()).to_hex().to_string(),
            olean_artifact_digest: olean_digest.clone(),
            lake_inputs_digest: inputs_digest,
            kernel_audited: true,
            import_olean_digests: BTreeMap::new(),
            artifact_stat_fingerprint: String::new(),
            ..Default::default()
        };
        let verdict = || {
            crate::module_builder::reset_lake_inputs_tag_memo();
            ensure_project_imports_fresh_for_check(&proj, &[proj.join("Smoke/B.lean")])
                .map_err(|e| e.to_string())
        };
        let current = crate::module_builder::workspace_lake_inputs_digest(
            &crate::module_builder::resolve_project_config(&proj)?,
        )?;
        assert!(!current.is_empty(), "the fixture must declare inputs");

        // 1. A complete, current entry is fresh: this is not a blanket refusal.
        write_manifest(Some(fresh_entry(current.clone())))?;
        assert_eq!(verdict(), Ok(0), "a current entry must stay fresh");

        // 2. Entry recorded against older input bytes while the header is current.
        write_manifest(Some(fresh_entry("stale-digest".to_string())))?;
        let err = verdict().expect_err("an entry from older input bytes must be stale");
        assert!(err.contains("Smoke.A"), "{err}");

        // 3. Entry absent entirely, which is what a partial rebuild leaves behind.
        write_manifest(None)?;
        let err =
            verdict().expect_err("an absent entry must be stale for an input-bearing package");
        assert!(err.contains("Smoke.A"), "{err}");

        // 4. The same absent entry stays *fresh* once the package declares no inputs: there the
        // source hashes, sidecars, and mtimes are a complete signal and nothing changes for existing projects.
        fs::write(
            proj.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage demo\n@[default_target]\nlean_lib «Smoke» where\n  globs := #[.submodules `Smoke]\n",
        )?;
        fs::remove_file(proj.join("turbo-lean.toml"))?;
        crate::module_builder::build_project_modules_native(
            &mut store,
            &proj,
            &["Smoke.A".to_string()],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )?;
        fs::write(
            proj.join("turbo-lean.toml"),
            "[worktree]\nauto_link = false\n",
        )?;
        fs::File::options()
            .write(true)
            .open(&olean)?
            .set_modified(std::time::SystemTime::now() + std::time::Duration::from_secs(2))?;
        write_manifest(None)?;
        assert_eq!(
            verdict(),
            Ok(0),
            "a project without Lake inputs must keep its previous behaviour"
        );
        let _ = fs::remove_dir_all(&proj);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn test_optout_preserves_preexisting_lake_inodes_modes_and_links() -> Result<()> {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let root = std::env::temp_dir().join(format!(
            "turbo_lake_preserve_{}_{}",
            std::process::id(),
            pack::next_tmp_id()
        ));
        let project = root.join("project");
        let mut store = TurboStore::open(Some(&root.join("cache")))?;
        for (rel, mode) in [
            ("build/lib/lean/Readonly.olean", 0o444),
            ("build/lib/lean/Linked.ilean", 0o640),
            ("packages/pkg/A.olean", 0o644),
            ("packages/pkg/B.olean", 0o600),
            ("packages/pkg/.git/objects/pack/keep.pack", 0o640),
            ("cache/keep.barrel", 0o640),
        ] {
            let path = project.join(".lake").join(rel);
            fs::create_dir_all(path.parent().unwrap())?;
            fs::write(&path, b"preexisting artifact")?;
            fs::set_permissions(&path, fs::Permissions::from_mode(mode))?;
        }
        fs::hard_link(
            project.join(".lake/build/lib/lean/Linked.ilean"),
            root.join("external-link"),
        )?;
        let snapshot = || -> Result<Vec<_>> {
            let mut rows = Vec::new();
            for e in WalkDir::new(project.join(".lake")) {
                let e = e?;
                let m = e.metadata()?;
                rows.push((
                    e.path().to_path_buf(),
                    m.ino(),
                    m.mode(),
                    m.nlink(),
                    if m.is_file() {
                        fs::read(e.path())?
                    } else {
                        Vec::new()
                    },
                ));
            }
            rows.sort_by(|a, b| a.0.cmp(&b.0));
            Ok(rows)
        };
        let before = snapshot()?;
        let saved = std::env::var_os("TURBO_LEAN_NO_WORKTREE_LINK");
        for source in ["toml", "env", "cli"] {
            std::env::remove_var("TURBO_LEAN_NO_WORKTREE_LINK");
            fs::write(
                project.join("turbo-lean.toml"),
                if source == "toml" {
                    "[worktree]\nauto_link = false\n"
                } else {
                    "[worktree]\nauto_link = true\n"
                },
            )?;
            if source == "env" {
                std::env::set_var("TURBO_LEAN_NO_WORKTREE_LINK", "1");
            }
            if source == "cli" {
                use clap::Parser;
                let cli =
                    crate::Cli::try_parse_from(["turbo-lean", "--no-auto-worktree-link", "build"])?;
                crate::apply_global_cli_env(&cli);
            }
            assert_eq!(auto_hardlink_worktree_oleans_from_main_repo(&project), 0);
            // Same staging function used by build and pr-verify. It still ingests CAS bytes.
            let (outputs, blobs) = stage_lake_build_outputs(&store, &project, None, None, None, true, None)?;
            assert_eq!(outputs.len(), 2);
            assert_eq!(blobs.len(), 1);
            // Shared CAS restore used by build, ci-verify and module builds.
            let mut restore_outputs = outputs.clone();
            restore_outputs.push(BlobEntry {
                rel_path: ".lake/packages/pkg/A.olean".to_string(),
                ..outputs[0].clone()
            });
            assert_eq!(
                store.materialize_into_worktree(&project, "project", &restore_outputs)?,
                0
            );
            for rel_path in [
                ".lake/build/lib/lean/Missing.olean",
                ".lake/build/lib/lean/Readonly.olean",
            ] {
                let mut invalid = outputs.clone();
                invalid[0].rel_path = rel_path.to_string();
                invalid[0].blob_hash = blake3::hash(b"different artifact").to_hex().to_string();
                assert!(store
                    .materialize_into_worktree(&project, "project", &invalid)
                    .is_err());
            }
            assert_eq!(
                dedup_worktree_packages(&store, &project)?["status"],
                "worktree_link_disabled"
            );
            assert_eq!(
                snapshot()?,
                before,
                "{source} opt-out changed the existing .lake tree"
            );
        }
        match &saved {
            Some(v) => std::env::set_var("TURBO_LEAN_NO_WORKTREE_LINK", v),
            None => std::env::remove_var("TURBO_LEAN_NO_WORKTREE_LINK"),
        }
        // CAS ingest must still detach read-only/shared build artifacts when enabled.
        fs::write(
            project.join("turbo-lean.toml"),
            "[worktree]\nauto_link = true\n",
        )?;
        std::env::remove_var("TURBO_LEAN_NO_WORKTREE_LINK");
        stage_lake_build_outputs(&store, &project, None, None, None, true, None)?;
        for rel in ["Readonly.olean", "Linked.ilean"] {
            let m = fs::metadata(project.join(".lake/build/lib/lean").join(rel))?;
            assert_eq!(m.nlink(), 1);
            assert_eq!(m.mode() & 0o777, 0o644);
        }
        match &saved {
            Some(v) => std::env::set_var("TURBO_LEAN_NO_WORKTREE_LINK", v),
            None => std::env::remove_var("TURBO_LEAN_NO_WORKTREE_LINK"),
        }
        drop(store);
        fs::remove_dir_all(root)?;
        Ok(())
    }

    #[test]
    fn test_dedup_worktree_packages_hardlinks_and_purges_barrels() -> Result<()> {
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let saved_wt_env = std::env::var("TURBO_LEAN_NO_WORKTREE_LINK").ok();
        std::env::remove_var("TURBO_LEAN_NO_WORKTREE_LINK");
        #[cfg(unix)]
        use std::os::unix::fs::MetadataExt;
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_dedup_pkgs_test_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        let (cache_dir, wt1, wt2) = (
            tmp_dir.join("cache"),
            tmp_dir.join("wt1"),
            tmp_dir.join("wt2"),
        );

        let pkg1_dir = wt1.join(".lake/packages/mathlib/.lake/build/lib/lean/Mathlib");
        let pkg2_dir = wt2.join(".lake/packages/mathlib/.lake/build/lib/lean/Mathlib");
        fs::create_dir_all(&pkg1_dir)?;
        fs::create_dir_all(&pkg2_dir)?;

        let (olean1, olean2) = (pkg1_dir.join("Basic.olean"), pkg2_dir.join("Basic.olean"));
        let barrel1 = wt1.join(".lake/packages/mathlib/mathlib.barrel");

        let payload = vec![0xABu8; 2048];
        fs::write(&olean1, &payload)?;
        fs::write(&olean2, &payload)?;
        fs::write(&barrel1, vec![0xCDu8; 1024])?;

        assert_ne!(fs::metadata(&olean1)?.ino(), fs::metadata(&olean2)?.ino());
        let store = TurboStore::open(Some(&cache_dir))?;

        let rep1 = dedup_worktree_packages(&store, &wt1)?;
        assert!(
            rep1["status"] == "worktree_packages_deduped"
                && rep1["barrels_removed"] == 1
                && !barrel1.exists()
        );

        let rep2 = dedup_worktree_packages(&store, &wt2)?;
        assert!(
            rep2["status"] == "worktree_packages_deduped"
                && rep2["files_hardlinked"] == 1
                && rep2["bytes_saved"].as_u64().unwrap_or(0) >= 2048
        );
        assert_eq!(fs::metadata(&olean1)?.ino(), fs::metadata(&olean2)?.ino());

        let main_repo = tmp_dir.join("main_repo");
        let main_git = main_repo.join(".git/worktrees/wt_auto");
        let main_olean = main_repo.join(".lake/build/lib/lean/MainMod.olean");
        fs::create_dir_all(&main_git)?;
        fs::create_dir_all(main_olean.parent().unwrap())?;
        fs::write(main_git.join("commondir"), "../..\n")?;
        fs::write(&main_olean, vec![0xEFu8; 512])?;

        let wt_auto = tmp_dir.join("wt_auto");
        fs::create_dir_all(&wt_auto)?;
        fs::write(
            wt_auto.join(".git"),
            format!("gitdir: {}\n", main_git.display()),
        )?;
        assert_eq!(auto_hardlink_worktree_oleans_from_main_repo(&wt_auto), 1);
        let wt_main_olean = wt_auto.join(".lake/build/lib/lean/MainMod.olean");
        assert_ne!(
            fs::metadata(&main_olean)?.ino(),
            fs::metadata(&wt_main_olean)?.ino(),
            "worktree `.lake/build` artifacts must be copied with distinct inode (`nlink == 1`), never hardlinked"
        );
        assert_eq!(fs::metadata(&wt_main_olean)?.nlink(), 1);
        assert_eq!(fs::read(&wt_main_olean)?, fs::read(&main_olean)?);

        // Now verify that when a module or its transitive import differs in the worktree,
        // `auto_hardlink_worktree_oleans_from_main_repo` skips copying that module's `.olean`
        // and never copies `.turbo_verified_sources.json` or `.turbo_lean_verified_sources.json`.
        let main_git2 = main_repo.join(".git/worktrees/wt_diff");
        fs::create_dir_all(&main_git2)?;
        fs::write(main_git2.join("commondir"), "../..\n")?;
        fs::create_dir_all(main_repo.join("Guest"))?;
        fs::create_dir_all(main_repo.join("submission/InitECandidate/Solver"))?;
        fs::write(
            main_repo.join("Guest/Ast.lean"),
            "namespace Guest\ndef totalCols : Nat := 928\nend Guest\n",
        )?;
        fs::write(
            main_repo.join("submission/InitECandidate/Solver/GuestStepBound.lean"),
            "import Guest.Ast\ntheorem t : Guest.totalCols = 928 := rfl\n",
        )?;
        let main_ast_olean = main_repo.join(".lake/build/lib/lean/Guest/Ast.olean");
        let main_bound_olean =
            main_repo.join(".lake/build/lib/lean/InitECandidate/Solver/GuestStepBound.olean");
        fs::create_dir_all(main_ast_olean.parent().unwrap())?;
        fs::create_dir_all(main_bound_olean.parent().unwrap())?;
        fs::write(&main_ast_olean, b"ast-928-olean")?;
        fs::write(&main_bound_olean, b"bound-928-olean")?;
        fs::write(
            main_repo.join(".lake/build/.turbo_lean_verified_sources.json"),
            b"{\"Guest/Ast.lean\":\"dummy\"}",
        )?;
        fs::write(
            main_repo.join(".lake/build/.turbo_verified_sources.json"),
            b"{\"modules\":{}}",
        )?;

        let wt_diff = tmp_dir.join("wt_diff");
        fs::create_dir_all(wt_diff.join("Guest"))?;
        fs::create_dir_all(wt_diff.join("submission/InitECandidate/Solver"))?;
        fs::write(
            wt_diff.join(".git"),
            format!("gitdir: {}\n", main_git2.display()),
        )?;
        // In wt_diff, `Guest/Ast.lean` is modified (`934`), while `GuestStepBound.lean` is identical!
        fs::write(
            wt_diff.join("Guest/Ast.lean"),
            "namespace Guest\ndef totalCols : Nat := 934\nend Guest\n",
        )?;
        fs::write(
            wt_diff.join("submission/InitECandidate/Solver/GuestStepBound.lean"),
            "import Guest.Ast\ntheorem t : Guest.totalCols = 928 := rfl\n",
        )?;
        let _ = auto_hardlink_worktree_oleans_from_main_repo(&wt_diff);
        let main_pkg = main_repo.join(".lake/packages/mathlib/Basic.olean");
        fs::create_dir_all(main_pkg.parent().unwrap())?;
        fs::write(&main_pkg, b"pkg-olean")?;
        #[cfg(unix)]
        let (main_pkg_mode, main_olean_mode) = {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&main_pkg, fs::Permissions::from_mode(0o640))?;
            fs::set_permissions(&main_olean, fs::Permissions::from_mode(0o640))?;
            (0o640u32, 0o640u32)
        };
        let mut main_lake_bytes: Vec<(PathBuf, Vec<u8>)> = Vec::new();
        for entry in WalkDir::new(main_repo.join(".lake")) {
            let entry = entry?;
            if entry.file_type().is_file() {
                main_lake_bytes.push((entry.path().to_path_buf(), fs::read(entry.path())?));
            }
        }
        let wt_opt = tmp_dir.join("wt_optout");
        fs::create_dir_all(&wt_opt)?;
        fs::write(
            wt_opt.join(".git"),
            format!("gitdir: {}\n", main_git.display()),
        )?;
        fs::write(
            wt_opt.join("turbo-lean.toml"),
            "[worktree]\nauto_link = false\n",
        )?;
        std::env::remove_var("TURBO_LEAN_NO_WORKTREE_LINK");
        assert_eq!(auto_hardlink_worktree_oleans_from_main_repo(&wt_opt), 0);
        assert!(
            !wt_opt.join(".lake").exists(),
            "toml opt-out must not create or copy `.lake`"
        );
        let wt_env = tmp_dir.join("wt_env");
        fs::create_dir_all(&wt_env)?;
        fs::write(
            wt_env.join(".git"),
            format!("gitdir: {}\n", main_git.display()),
        )?;
        std::env::set_var("TURBO_LEAN_NO_WORKTREE_LINK", "1");
        let _ = resolve_lake_env(&store, &wt_env)?;
        std::env::remove_var("TURBO_LEAN_NO_WORKTREE_LINK");
        assert!(
            !wt_env.join(".lake").exists(),
            "env opt-out must not create or copy `.lake` during resolve_lake_env"
        );
        let wt_cli = tmp_dir.join("wt_cli");
        fs::create_dir_all(&wt_cli)?;
        fs::write(
            wt_cli.join(".git"),
            format!("gitdir: {}\n", main_git.display()),
        )?;
        let wt_local = wt_cli.join(".lake/local_state");
        fs::create_dir_all(wt_local.parent().unwrap())?;
        fs::write(&wt_local, b"preexisting")?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&wt_local, fs::Permissions::from_mode(0o600))?;
        }
        use clap::Parser;
        let cli = crate::Cli::try_parse_from([
            "turbo-lean",
            "check",
            "--no-auto-worktree-link",
            "MainMod.lean",
        ])
        .expect("global --no-auto-worktree-link parses after the subcommand");
        crate::apply_global_cli_env(&cli);
        let _ = resolve_lake_env(&store, &wt_cli)?;
        std::env::remove_var("TURBO_LEAN_NO_WORKTREE_LINK");
        assert!(
            !wt_cli.join(".lake/build").exists() && !wt_cli.join(".lake/packages").exists(),
            "CLI opt-out must not link or copy `.lake` from the main clone"
        );
        assert_eq!(fs::read(&wt_local)?, b"preexisting");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            assert_eq!(fs::metadata(&wt_local)?.permissions().mode() & 0o777, 0o600);
        }
        for (path, bytes) in &main_lake_bytes {
            assert_eq!(
                &fs::read(path)?,
                bytes,
                "opt-out must not copy or rewrite main `.lake`"
            );
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            assert_eq!(
                fs::metadata(&main_pkg)?.permissions().mode() & 0o777,
                main_pkg_mode
            );
            assert_eq!(
                fs::metadata(&main_olean)?.permissions().mode() & 0o777,
                main_olean_mode
            );
        }
        assert!(
            !wt_diff
                .join(".lake/build/lib/lean/Guest/Ast.olean")
                .exists(),
            "modified Guest/Ast.olean must not be copied into worktree"
        );
        assert!(
            !wt_diff
                .join(".lake/build/lib/lean/InitECandidate/Solver/GuestStepBound.olean")
                .exists(),
            "downstream GuestStepBound.olean with modified transitive import must not be copied into worktree"
        );
        assert!(
            !wt_diff
                .join(".lake/build/.turbo_lean_verified_sources.json")
                .exists(),
            ".turbo_lean_verified_sources.json must not be copied into worktree"
        );
        assert!(
            !wt_diff
                .join(".lake/build/.turbo_verified_sources.json")
                .exists(),
            ".turbo_verified_sources.json must not be copied into worktree"
        );

        match saved_wt_env {
            Some(v) => std::env::set_var("TURBO_LEAN_NO_WORKTREE_LINK", v),
            None => std::env::remove_var("TURBO_LEAN_NO_WORKTREE_LINK"),
        }
        let _ = fs::remove_dir_all(&tmp_dir);
        Ok(())
    }

    #[test]
    fn test_workspace_olean_precedes_caller_lean_path_preventing_shadow_cas_poisoning() -> Result<()>
    {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let prev_lp = std::env::var_os("LEAN_PATH");
        let root = std::env::temp_dir().join(format!(
            "turbo_ws_precedes_caller_lp_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&root);
        let ws = root.join("ws");
        let shadow = root.join("shadow");
        for (dir, val) in [(&ws, 1u32), (&shadow, 2u32)] {
            fs::create_dir_all(dir.join("P"))?;
            fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
            fs::write(
                dir.join("lakefile.toml"),
                "name = \"p\"\ndefaultTargets = [\"P\"]\n[[lean_lib]]\nname = \"P\"\nglobs = [\"P.+\"]\n",
            )?;
            fs::write(dir.join("P/A.lean"), format!("def k : Nat := {val}\n"))?;
        }
        fs::write(
            ws.join("P/B.lean"),
            "import P.A\ntheorem b_ok : k = 1 := rfl\n",
        )?;
        assert!(Command::new("lake")
            .args(["build", "P.B"])
            .current_dir(&ws)
            .status()?
            .success());
        assert!(Command::new("lake")
            .args(["build", "P.A"])
            .current_dir(&shadow)
            .status()?
            .success());

        let canon_ws = ws.canonicalize()?;
        let shadow_lib = shadow.canonicalize()?.join(".lake/build/lib/lean");
        let shadow_lp = shadow_lib.to_string_lossy().to_string();
        let b_src = fs::read_to_string(canon_ws.join("P/B.lean"))?;

        std::env::remove_var("LEAN_PATH");
        let clean_hashes = compute_imported_olean_interface_hashes(&b_src, &canon_ws, None);
        let shadow_only_hashes =
            compute_imported_olean_interface_hashes(&b_src, Path::new(""), Some(&shadow_lp));
        assert_ne!(clean_hashes, shadow_only_hashes);

        // Caller `LEAN_PATH` carries incompatible `P/A.olean` (`k := 2`), while workspace `ws`
        // has fresh `P/A.olean` (`k := 1`) and `P/B.olean`. Workspace `P/A.olean` must win
        // everywhere (`compute_imported_olean_interface_hashes`, `resolve_remote_lean_path`,
        // `resolve_lake_env`), and fast `.olean` certification in `ws` must NOT populate CAS
        // under `shadow_only_hashes`.
        std::env::set_var("LEAN_PATH", &shadow_lp);
        assert_eq!(
            compute_imported_olean_interface_hashes(&b_src, &canon_ws, None),
            clean_hashes
        );
        assert_eq!(
            compute_imported_olean_interface_hashes(&b_src, &canon_ws, Some(&shadow_lp)),
            clean_hashes
        );
        let resolved_lp = resolve_remote_lean_path(&canon_ws, None);
        assert!(resolved_lp.starts_with(
            canon_ws
                .join(".lake/build/lib/lean")
                .to_string_lossy()
                .as_ref()
        ));

        let mut store = TurboStore::open(Some(&root.join("cache")))?;
        let (lake_ev, _) = resolve_lake_env(&store, &canon_ws)?;
        assert!(lake_ev["LEAN_PATH"].starts_with(
            canon_ws
                .join(".lake/build/lib/lean")
                .to_string_lossy()
                .as_ref()
        ));
        crate::check::run_check_command(
            &mut store,
            false,
            true,
            canon_ws.join("P/B.lean"),
            None,
            canon_ws.clone(),
            None,
            false,
            None,
        )?;
        let shadow_split = split_lean_source(&b_src, &shadow_only_hashes);
        let shadow_key = compute_shard_key("leanprover/lean4:v4.36.0", &shadow_split.shards[0]);
        assert!(
            store.get_cached_action(&shadow_key, "trusted")?.is_none(),
            "fast workspace `.olean` check poisoned CAS under shadowed caller `LEAN_PATH` digest"
        );
        let clean_split = split_lean_source(&b_src, &clean_hashes);
        let clean_key = compute_shard_key("leanprover/lean4:v4.36.0", &clean_split.shards[0]);
        assert!(store.get_cached_action(&clean_key, "trusted")?.is_some());

        // When `P.A` is only on caller `LEAN_PATH = shadow_lp` (`k = 2`) in a project without
        // workspace `P/A`, `theorem b_ok : k = 1 := rfl` must fail rather than hitting a poisoned CAS entry!
        let consumer = root.join("consumer");
        fs::create_dir_all(&consumer)?;
        fs::write(
            consumer.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        fs::write(
            consumer.join("lakefile.toml"),
            "name = \"consumer\"\n[[lean_lib]]\nname = \"Use\"\n",
        )?;
        let consumer_b = consumer.join("Use.lean");
        fs::write(&consumer_b, &b_src)?;
        assert!(
            crate::check::run_check_command(
                &mut store, false, true, consumer_b, None, consumer, None, false, None,
            )
            .is_err(),
            "consumer check with `LEAN_PATH` = shadow (`k = 2`) falsely succeeded"
        );
        // Also test uncached elaboration inside `ws` when `b_ok` is edited (`k + 0 = 1`):
        // elaboration must resolve workspace `P/A.olean` (`k = 1`), not `shadow_lp` (`k = 2`).
        fs::write(
            canon_ws.join("P/B.lean"),
            "import P.A\ntheorem b_edited : k + 0 = 1 := rfl\n",
        )?;
        crate::check::run_check_command(
            &mut store,
            false,
            true,
            canon_ws.join("P/B.lean"),
            None,
            canon_ws,
            None,
            false,
            None,
        )?;

        match prev_lp {
            Some(v) => std::env::set_var("LEAN_PATH", v),
            None => std::env::remove_var("LEAN_PATH"),
        }
        drop(store);
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn test_dedup_worktree_packages_verifies_cas_digest_and_stages_exact_bytes() -> Result<()> {
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let saved_wt_env = std::env::var("TURBO_LEAN_NO_WORKTREE_LINK").ok();
        std::env::remove_var("TURBO_LEAN_NO_WORKTREE_LINK");
        #[cfg(unix)]
        use std::os::unix::fs::{MetadataExt, PermissionsExt};

        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_dedup_digest_test_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        let cache_dir = tmp_dir.join("cache");
        let wt = tmp_dir.join("wt");
        let pkg_dir = wt.join(".lake/packages/dep/.lake/build/lib/lean/Dep");
        fs::create_dir_all(&pkg_dir)?;

        let store = TurboStore::open(Some(&cache_dir))?;
        let good_bytes = vec![0x5Au8; 1024];
        let good_hash = blake3::hash(&good_bytes).to_hex().to_string();
        let cas_file = store
            .root
            .join("pkg_cas")
            .join(&good_hash[..2])
            .join(&good_hash);
        fs::create_dir_all(cas_file.parent().unwrap())?;
        // Pre-seed a corrupt `pkg_cas` entry with the EXACT same byte length (1024 bytes).
        fs::write(&cas_file, vec![0xFFu8; 1024])?;

        let olean_a = pkg_dir.join("A.olean");
        let olean_b = pkg_dir.join("B.olean");
        fs::write(&olean_a, &good_bytes)?;
        fs::write(&olean_b, &good_bytes)?;

        // Also place two hardlinked files sharing an inode (`C.olean` and `D.olean`), keep an
        // already-open writable descriptor on `C.olean` BEFORE setting mode `0o444`, and mutate
        // `C.olean` in-place (same byte length!) via that pre-opened writable fd. Permissions do
        // not revoke an open writable fd: `dedup_worktree_packages` must never reuse a stale hash
        // from `(dev, ino, len, 0o444)` alone, and must stage the true mutated bytes.
        let orig_shared_bytes = vec![0x3Cu8; 768];
        let olean_c = pkg_dir.join("C.olean");
        let olean_d = pkg_dir.join("D.olean");
        let mut pre_open_rw = fs::OpenOptions::new()
            .create(true)
            .read(true)
            .write(true)
            .truncate(true)
            .open(&olean_c)?;
        std::io::Write::write_all(&mut pre_open_rw, &orig_shared_bytes)?;
        fs::hard_link(&olean_c, &olean_d)?;
        #[cfg(unix)]
        {
            let mut ro = fs::metadata(&olean_c)?.permissions();
            ro.set_mode(0o444);
            fs::set_permissions(&olean_c, ro)?;
        }
        // First dedup pass records `orig_shared_bytes` into `pkg_cas`.
        let rep0 = dedup_worktree_packages(&store, &wt)?;
        assert_eq!(rep0["status"], "worktree_packages_deduped");
        // Now mutate `pre_open_rw` (or re-create a hardlinked `0o444` pair with open writable fd)
        // to prove a `0o444` hardlinked pair mutated via an open writable descriptor between or
        // during dedup is hashed from live bytes rather than cached inode metadata.
        let olean_e = pkg_dir.join("E.olean");
        let olean_f = pkg_dir.join("F.olean");
        let mut rw_ef = fs::OpenOptions::new()
            .create(true)
            .read(true)
            .write(true)
            .truncate(true)
            .open(&olean_e)?;
        std::io::Write::write_all(&mut rw_ef, &orig_shared_bytes)?;
        fs::hard_link(&olean_e, &olean_f)?;
        #[cfg(unix)]
        {
            let mut ro = fs::metadata(&olean_e)?.permissions();
            ro.set_mode(0o444);
            fs::set_permissions(&olean_e, ro)?;
        }
        // Mutate same-length `0o444` inode through the already-open writable descriptor!
        let mutated_shared_bytes = vec![0x99u8; 768];
        use std::io::Seek;
        rw_ef.seek(std::io::SeekFrom::Start(0))?;
        std::io::Write::write_all(&mut rw_ef, &mutated_shared_bytes)?;
        drop(rw_ef);
        drop(pre_open_rw);

        let rep = dedup_worktree_packages(&store, &wt)?;
        assert_eq!(rep["status"], "worktree_packages_deduped");
        assert_eq!(
            fs::read(&cas_file)?,
            good_bytes,
            "same-size corrupt pkg_cas entry must be replaced with digest-verified bytes, never linked over worktree files"
        );
        assert_eq!(fs::read(&olean_a)?, good_bytes);
        assert_eq!(fs::read(&olean_b)?, good_bytes);
        assert_eq!(fs::read(&olean_c)?, orig_shared_bytes);
        assert_eq!(fs::read(&olean_d)?, orig_shared_bytes);
        assert_eq!(
            fs::read(&olean_e)?,
            mutated_shared_bytes,
            "0o444 inode mutated via open writable fd must hash actual bytes, never reuse orig_shared_bytes CAS blob"
        );
        assert_eq!(fs::read(&olean_f)?, mutated_shared_bytes);
        let mutated_hash = blake3::hash(&mutated_shared_bytes).to_hex().to_string();
        let mutated_cas = store
            .root
            .join("pkg_cas")
            .join(&mutated_hash[..2])
            .join(&mutated_hash);
        assert_eq!(fs::read(&mutated_cas)?, mutated_shared_bytes);
        #[cfg(unix)]
        {
            assert_eq!(
                fs::metadata(&olean_a)?.ino(),
                fs::metadata(&cas_file)?.ino()
            );
            assert_eq!(
                fs::metadata(&olean_b)?.ino(),
                fs::metadata(&cas_file)?.ino()
            );
            assert_eq!(fs::metadata(&cas_file)?.permissions().mode() & 0o222, 0);
            assert_eq!(fs::metadata(&olean_c)?.ino(), fs::metadata(&olean_d)?.ino());
            assert_eq!(fs::metadata(&olean_c)?.permissions().mode() & 0o222, 0);
            assert_eq!(
                fs::metadata(&olean_e)?.ino(),
                fs::metadata(&mutated_cas)?.ino()
            );
            assert_eq!(
                fs::metadata(&olean_f)?.ino(),
                fs::metadata(&mutated_cas)?.ino()
            );

            // Also verify `dedup_worktree_packages` isolates against a pre-existing unstamped
            // `pkg_cas` inode that has a retained open writable descriptor: dedup must replace
            // `pkg_cas` with a fresh store-owned inode so post-dedup writes to the retained fd
            // cannot corrupt either `pkg_cas` or deduplicated package artifacts!
            let leaked_bytes = vec![0x77u8; 640];
            let leaked_hash = blake3::hash(&leaked_bytes).to_hex().to_string();
            let leaked_cas = store
                .root
                .join("pkg_cas")
                .join(&leaked_hash[..2])
                .join(&leaked_hash);
            fs::create_dir_all(leaked_cas.parent().unwrap())?;
            let mut retained_cas_rw = fs::OpenOptions::new()
                .create(true)
                .truncate(true)
                .read(true)
                .write(true)
                .open(&leaked_cas)?;
            std::io::Write::write_all(&mut retained_cas_rw, &leaked_bytes)?;
            let old_cas_ino = retained_cas_rw.metadata()?.ino();
            let olean_g = pkg_dir.join("G.olean");
            let olean_h = pkg_dir.join("H.olean");
            fs::write(&olean_g, &leaked_bytes)?;
            fs::write(&olean_h, &leaked_bytes)?;
            dedup_worktree_packages(&store, &wt)?;
            assert_ne!(fs::metadata(&leaked_cas)?.ino(), old_cas_ino);
            retained_cas_rw.seek(std::io::SeekFrom::Start(0))?;
            std::io::Write::write_all(&mut retained_cas_rw, &vec![0xEEu8; 640])?;
            drop(retained_cas_rw);
            assert_eq!(fs::read(&leaked_cas)?, leaked_bytes);
            assert_eq!(fs::read(&olean_g)?, leaked_bytes);
            assert_eq!(fs::read(&olean_h)?, leaked_bytes);
        }

        match saved_wt_env {
            Some(v) => std::env::set_var("TURBO_LEAN_NO_WORKTREE_LINK", v),
            None => std::env::remove_var("TURBO_LEAN_NO_WORKTREE_LINK"),
        }
        let _ = fs::remove_dir_all(&tmp_dir);
        Ok(())
    }

    #[test]
    fn test_optout_lakeless_nonroot_import_child() -> Result<()> {
        let Some(root) = std::env::var_os("TURBO_TEST_LAKELESS_OPTOUT_ROOT").map(PathBuf::from)
        else {
            return Ok(());
        };
        let dir = root.join("lakeless").canonicalize()?;
        let target = dir.join("Main.lean").canonicalize()?;
        let err = ensure_project_imports_fresh_for_check(&dir, &[target]).unwrap_err();
        let msg = format!("{err:#}");
        assert!(
            msg.contains("Cannot verify standalone import `Ext.NonRoot`")
                && msg.contains("fail-closed toolchain gate"),
            "unexpected error: {msg}"
        );
        assert!(
            !root.join("ambient-lean-invoked").exists(),
            "ensure_project_imports_fresh executed ambient PATH `lean`"
        );
        fs::write(root.join("done"), b"")?;
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn test_optout_lakeless_nonroot_import_never_executes_ambient_path_lean() -> Result<()> {
        use crate::worktree_test_support::TestChild;
        use std::os::unix::fs::PermissionsExt;
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let root = std::env::temp_dir().join(format!(
            "turbo_lakeless_optout_nopath_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&root);
        let dir = root.join("lakeless");
        let bin = root.join("path/bin");
        let fake_prefix = root.join("fake_prefix");
        fs::create_dir_all(&dir)?;
        fs::create_dir_all(&bin)?;
        fs::create_dir_all(fake_prefix.join("lib/lean/Ext"))?;
        // Fake `.olean` that would have satisfied the old `Command::new("lean") --print-prefix` fallback!
        fs::write(fake_prefix.join("lib/lean/Ext/NonRoot.olean"), [0x55u8; 64])?;
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v99.99.99\n")?;
        fs::write(
            dir.join("turbo-lean.toml"),
            "[worktree]\nauto_link = false\n",
        )?;
        fs::write(
            dir.join("Main.lean"),
            "import Ext.NonRoot\ntheorem t : True := trivial\n",
        )?;
        let shim_lean = bin.join("lean");
        fs::write(
            &shim_lean,
            format!(
                "#!/bin/sh\nprintf invoked > '{}'\nprintf '%s\\n' '{}'\n",
                root.join("ambient-lean-invoked").display(),
                fake_prefix.display()
            ),
        )?;
        fs::set_permissions(&shim_lean, fs::Permissions::from_mode(0o755))?;

        let mut command =
            TestChild::command("lake_build::tests::test_optout_lakeless_nonroot_import_child")?;
        command
            .env("TURBO_TEST_LAKELESS_OPTOUT_ROOT", &root)
            .env("PATH", format!("{}:/usr/bin:/bin", bin.display()))
            .env("HOME", root.join("isolated/a/b/home"))
            .env("ELAN_HOME", root.join("empty_elan"))
            .env("TURBO_LEAN_HOME", root.join("cache"))
            .env("TURBO_LEAN_STAGING_DIR", root.join("staging"))
            .env_remove("LEAN_PATH");
        let mut child = TestChild::spawn(&mut command)?;
        child.finish(&root.join("done"))?;
        assert!(
            !root.join("ambient-lean-invoked").exists(),
            "ambient PATH `lean` shim was executed"
        );
        crate::zygote::purge_snapshot_dir(&root);
        Ok(())
    }

    #[test]
    fn test_auto_hardlink_worktree_oleans_rejects_divergent_lake_inputs_manifest_and_config(
    ) -> Result<()> {
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let saved_wt_env = std::env::var("TURBO_LEAN_NO_WORKTREE_LINK").ok();
        std::env::remove_var("TURBO_LEAN_NO_WORKTREE_LINK");

        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_wt_lake_inputs_parity_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);

        let main_repo = tmp_dir.join("main_repo");
        fs::create_dir_all(main_repo.join("Smoke"))?;
        fs::create_dir_all(main_repo.join("Data"))?;
        fs::create_dir_all(main_repo.join(".lake/build/lib/lean/Smoke"))?;
        fs::write(
            main_repo.join("lean-toolchain"),
            include_str!("../../../../lean/lean-toolchain"),
        )?;
        let lakefile_lean = "import Lake\nopen Lake DSL\npackage demo\ninput_dir smokeSources where\n  path := \"Data\"\n  filter := .extension \"sol\"\n@[default_target]\nlean_lib Smoke where\n  globs := #[.one `Smoke.A]\n  needs := #[smokeSources]\n";
        fs::write(main_repo.join("lakefile.lean"), lakefile_lean)?;
        fs::write(main_repo.join("Smoke/A.lean"), "def a : Nat := 1\n")?;
        fs::write(main_repo.join("Data/a.sol"), "contract A {}\n")?;
        let manifest_v1 =
            "{\"version\": 7, \"packagesDir\": \".lake/packages\", \"packages\": []}\n";
        fs::write(main_repo.join("lake-manifest.json"), manifest_v1)?;
        fs::write(
            main_repo.join(".lake/build/lib/lean/Smoke/A.olean"),
            b"smoke-a-olean-v1",
        )?;

        if crate::module_builder::resolve_project_config(&main_repo).is_err() {
            match saved_wt_env {
                Some(v) => std::env::set_var("TURBO_LEAN_NO_WORKTREE_LINK", v),
                None => std::env::remove_var("TURBO_LEAN_NO_WORKTREE_LINK"),
            }
            let _ = fs::remove_dir_all(&tmp_dir);
            return Ok(());
        }

        let cfg = crate::module_builder::resolve_project_config(&main_repo)?;
        let cur_inputs_digest = crate::module_builder::workspace_lake_inputs_digest(&cfg)?;
        let write_main_verified_manifest = |inputs_digest: &str| -> Result<()> {
            let m = crate::module_builder::VerifiedDepManifest {
                pkg_name: cfg.root_pkg.name.clone(),
                toolchain: cfg.toolchain.clone(),
                lean_githash: cfg.lean_githash.clone(),
                pkg_config_digest: cfg.root_pkg.config_digest.clone(),
                lake_inputs_digest: inputs_digest.to_string(),
                workspace_config_digest: cfg.canonical_config_digest.clone(),
                allowed_axioms: crate::splitter::allowed_axioms(),
                kernel_policy_digest: crate::splitter::current_policy_identity(),
                modules: std::collections::BTreeMap::from([(
                    "Smoke/A.lean".to_string(),
                    crate::module_builder::VerifiedDepModuleEntry {
                        src_blake3: blake3::hash(b"def a : Nat := 1\n").to_hex().to_string(),
                        olean_artifact_digest: "art".to_string(),
                        lake_inputs_digest: inputs_digest.to_string(),
                        kernel_audited: true,
                        import_olean_digests: Default::default(),
                        artifact_stat_fingerprint: String::new(),
                        ..Default::default()
                    },
                )]),
                ..Default::default()
            };
            fs::write(
                verified_sources_manifest_path(&main_repo),
                serde_json::to_vec(&m)?,
            )?;
            Ok(())
        };
        write_main_verified_manifest(&cur_inputs_digest)?;

        let make_wt = |name: &str| -> Result<PathBuf> {
            let main_git = main_repo.join(".git/worktrees").join(name);
            fs::create_dir_all(&main_git)?;
            fs::write(main_git.join("commondir"), "../..\n")?;
            let wt = tmp_dir.join(name);
            let _ = fs::remove_dir_all(&wt);
            fs::create_dir_all(wt.join("Smoke"))?;
            fs::create_dir_all(wt.join("Data"))?;
            fs::write(wt.join(".git"), format!("gitdir: {}\n", main_git.display()))?;
            fs::write(
                wt.join("lean-toolchain"),
                include_str!("../../../../lean/lean-toolchain"),
            )?;
            fs::write(wt.join("lakefile.lean"), lakefile_lean)?;
            fs::write(wt.join("Smoke/A.lean"), "def a : Nat := 1\n")?;
            fs::write(wt.join("Data/a.sol"), "contract A {}\n")?;
            fs::write(wt.join("lake-manifest.json"), manifest_v1)?;
            Ok(wt)
        };

        // 1. Identical inputs + manifest + config + verified manifest => copies Smoke/A.olean.
        let wt_same = make_wt("wt_same")?;
        crate::module_builder::reset_lake_inputs_tag_memo();
        assert_eq!(auto_hardlink_worktree_oleans_from_main_repo(&wt_same), 1);
        assert!(wt_same.join(".lake/build/lib/lean/Smoke/A.olean").exists());

        // 2. Divergent matched `input_dir` file => must refuse copying `.olean`s.
        let wt_input_diff = make_wt("wt_input_diff")?;
        fs::write(wt_input_diff.join("Data/a.sol"), "contract AChanged {}\n")?;
        crate::module_builder::reset_lake_inputs_tag_memo();
        assert_eq!(
            auto_hardlink_worktree_oleans_from_main_repo(&wt_input_diff),
            0,
            "divergent matched input_dir file must block worktree .olean copy"
        );
        assert!(!wt_input_diff
            .join(".lake/build/lib/lean/Smoke/A.olean")
            .exists());

        // 3. Divergent `lake-manifest.json` => must refuse copying `.olean`s.
        let wt_manifest_diff = make_wt("wt_manifest_diff")?;
        fs::write(
            wt_manifest_diff.join("lake-manifest.json"),
            "{\"version\": 7, \"packagesDir\": \".lake/packages_alt\", \"packages\": []}\n",
        )?;
        crate::module_builder::reset_lake_inputs_tag_memo();
        assert_eq!(
            auto_hardlink_worktree_oleans_from_main_repo(&wt_manifest_diff),
            0,
            "divergent lake-manifest.json must block worktree .olean copy"
        );

        // 4. Stale main verified manifest (`lake_inputs_digest` mismatch) => must refuse copying.
        write_main_verified_manifest("stale_digest_from_earlier_input")?;
        let wt_stale_main = make_wt("wt_stale_main")?;
        crate::module_builder::reset_lake_inputs_tag_memo();
        assert_eq!(
            auto_hardlink_worktree_oleans_from_main_repo(&wt_stale_main),
            0,
            "main repo with stale verified manifest must not seed worktree .olean files"
        );

        match saved_wt_env {
            Some(v) => std::env::set_var("TURBO_LEAN_NO_WORKTREE_LINK", v),
            None => std::env::remove_var("TURBO_LEAN_NO_WORKTREE_LINK"),
        }
        let _ = fs::remove_dir_all(&tmp_dir);
        Ok(())
    }

    #[test]
    fn test_speed4_public_signature_early_cutoff_and_readonly_impact() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_speed4_pubsig_impact_{}_{}",
            std::process::id(),
            pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        let proj = tmp_dir.join("proj");
        let cache = tmp_dir.join("cache");
        fs::create_dir_all(proj.join("Smoke"))?;
        fs::write(
            proj.join("lean-toolchain"),
            include_str!("../../../../lean/lean-toolchain"),
        )?;
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"smoke\"\n[[lean_lib]]\nname = \"Smoke\"\nglobs = [\"Smoke.+\"]\n",
        )?;

        let a_v1 = "\
module
private def privHelper (n : Nat) : Nat := n + 1
@[noinline] public def pubApi (n : Nat) : Nat := privHelper n
public theorem pub_thm (n : Nat) : n + 0 = n := by
  exact Nat.add_zero n
";
        let b_src = "\
module
public import Smoke.A
public theorem downstream_b (n : Nat) : n + 0 = n := pub_thm n
";
        let c_src = "\
module
import Smoke.B
public theorem downstream_c (n : Nat) : n + 0 = n := downstream_b n
";
        fs::write(proj.join("Smoke/A.lean"), a_v1)?;
        fs::write(proj.join("Smoke/B.lean"), b_src)?;
        fs::write(proj.join("Smoke/C.lean"), c_src)?;

        let Some(git_bin) = crate::trusted_tools::discover_or_skip_trusted_git_for_test(&proj)?
        else {
            let _ = fs::remove_dir_all(&tmp_dir);
            return Ok(());
        };
        let _git_env = std::env::var_os("TURBO_LEAN_GIT")
            .is_none()
            .then(|| EnvGuard::set("TURBO_LEAN_GIT", &git_bin));
        let run_git = |args: &[&str]| -> Result<()> {
            let st = Command::new(&git_bin)
                .current_dir(&proj)
                .args(args)
                .env("GIT_AUTHOR_NAME", "Test")
                .env("GIT_AUTHOR_EMAIL", "test@example.com")
                .env("GIT_COMMITTER_NAME", "Test")
                .env("GIT_COMMITTER_EMAIL", "test@example.com")
                .status()?;
            anyhow::ensure!(st.success(), "git {:?} failed", args);
            Ok(())
        };
        run_git(&["init"])?;
        run_git(&["add", "."])?;
        run_git(&["commit", "-m", "init"])?;

        // 1. `compute_impact_report` BEFORE any build or store open: strictly read-only, no `.lake` or `.turbo-lean` created.
        let rep_unchanged = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_unchanged.edit_class, "unchanged");
        assert!(!rep_unchanged.public_signature_changed);
        assert_eq!(rep_unchanged.direct_dependents, vec!["Smoke.B".to_string()]);
        assert!(rep_unchanged.transitive_dependents.is_empty());
        assert_eq!(
            rep_unchanged.pruned_dependents,
            vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
        );
        assert!(!proj.join(".lake").exists());
        assert!(!proj.join(".turbo-lean").exists());

        // Initial native build of the DAG so `Smoke.A`, `Smoke.B`, and `Smoke.C` have verified `.olean` baselines.
        let mut store = TurboStore::open(Some(&cache))?;
        crate::module_builder::build_project_modules_native(
            &mut store,
            &proj,
            &["Smoke.C".to_string()],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        let canon_proj = proj.canonicalize().unwrap_or_else(|_| proj.clone());

        // 2. Private theorem + proof-only edit on `pub_thm` (preserving exported axiom footprint `[]`):
        //    - `.ir` and `.ir.sig` remain byte-identical and `dumpPublicSignatureJson` matches -> cuts off at `Smoke.A` (1 module, NOT 3!).
        let a_proof_only_edit = "\
module
private def privHelper (n : Nat) : Nat := n + 1
@[noinline] public def pubApi (n : Nat) : Nat := privHelper n
public theorem pub_thm (n : Nat) : n + 0 = n := by
  have _unused : 1 + 1 = 2 := rfl
  exact Nat.add_zero n
private theorem priv_extra_lemma : 1 + 1 = 2 := rfl
";
        fs::write(proj.join("Smoke/A.lean"), a_proof_only_edit)?;
        let rep_priv = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_priv.edit_class, "private_module_edit");
        assert!(!rep_priv.public_signature_changed);
        assert!(!rep_priv.meta_signature_changed);
        assert!(rep_priv.transitive_dependents.is_empty());
        assert_eq!(
            rep_priv.pruned_dependents,
            vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
        );

        let (rechecked_n, _files, rechecked_mods, _) = lake_recheck_dependents_with_store(
            Some(&store),
            &canon_proj,
            &["Smoke/A.lean".to_string()],
            Some("HEAD"),
            false,
        )?;
        assert_eq!(
            rechecked_n, 1,
            "public-signature early cutoff must stop at Smoke.A on theorem proof / private theorem edit, got {:?}",
            rechecked_mods
        );
        assert_eq!(rechecked_mods, vec!["Smoke.A".to_string()]);

        // 2a. Blocking 2 regression: proof-only edit that introduces `propext`/`Quot.sound` via `omega`
        //     mutates `exportedAxiomsExt` in `Smoke/A.olean`, so Stage-2 cutoff MUST recheck `Smoke.B`/`Smoke.C`!
        let a_axiom_footprint_edit = "\
module
private def privHelper (n : Nat) : Nat := n + 1
@[noinline] public def pubApi (n : Nat) : Nat := privHelper n
public theorem pub_thm (n : Nat) : n + 0 = n := by
  omega
";
        fs::write(proj.join("Smoke/A.lean"), a_axiom_footprint_edit)?;
        let (rechecked_ax_n, _ax_files, mut rechecked_ax_mods, _) =
            lake_recheck_dependents_with_store(
                Some(&store),
                &canon_proj,
                &["Smoke/A.lean".to_string()],
                Some("HEAD"),
                false,
            )?;
        rechecked_ax_mods.sort();
        assert_eq!(
            rechecked_ax_n, 3,
            "proof edit changing exportedAxiomsExt footprint (`[]` -> `[propext, Quot.sound]`) must not cut off downstream modules"
        );

        // 2b. Blocking 1 regression: mutating a `private def` body alters `Smoke/A.ir` (which Lean 4.36
        //     `PublicExport` passes via `importArts`), so Stage-2 cutoff MUST NOT skip `Smoke.B`/`Smoke.C`
        //     and must recheck all 3 modules so downstream `.trace` input hashes stay synchronized!
        let a_ir_mutating_edit = "\
module
private def privHelper (n : Nat) : Nat := n + 42
@[noinline] public def pubApi (n : Nat) : Nat := privHelper n
public theorem pub_thm (n : Nat) : n + 0 = n := by
  exact Nat.add_zero n
";
        fs::write(proj.join("Smoke/A.lean"), a_ir_mutating_edit)?;
        let (rechecked_ir_n, _ir_files, mut rechecked_ir_mods, _) =
            lake_recheck_dependents_with_store(
                Some(&store),
                &canon_proj,
                &["Smoke/A.lean".to_string()],
                Some("HEAD"),
                false,
            )?;
        rechecked_ir_mods.sort();
        assert_eq!(
            rechecked_ir_n, 3,
            "`.ir`-mutating private def edit must not unsoundly cut off downstream modules in Lean 4.36 PublicExport"
        );
        assert_eq!(
            rechecked_ir_mods,
            vec![
                "Smoke.A".to_string(),
                "Smoke.B".to_string(),
                "Smoke.C".to_string()
            ]
        );

        // 3. Public theorem type / attribute edit (`@[simp]` added on `pub_thm`):
        //    - `impact` classifies `public_signature_edit`, `public_signature_changed == true`, lists full downstream cone `Smoke.B` & `Smoke.C`.
        //    - `lake_recheck_dependents_with_store` does NOT cut off and rechecks all 3 modules (`Smoke.A`, `Smoke.B`, `Smoke.C`).
        let a_pub_edit = a_v1.replace("public theorem pub_thm", "@[simp] public theorem pub_thm");
        fs::write(proj.join("Smoke/A.lean"), &a_pub_edit)?;
        let rep_pub = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_pub.edit_class, "public_signature_edit");
        assert!(rep_pub.public_signature_changed);
        assert_eq!(
            rep_pub.transitive_dependents,
            vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
        );
        assert!(rep_pub.pruned_dependents.is_empty());

        let (rechecked_pub_n, _pub_files, mut rechecked_pub_mods, _) =
            lake_recheck_dependents_with_store(
                Some(&store),
                &canon_proj,
                &["Smoke/A.lean".to_string()],
                Some("HEAD"),
                false,
            )?;
        rechecked_pub_mods.sort();
        assert_eq!(rechecked_pub_n, 3);
        assert_eq!(
            rechecked_pub_mods,
            vec![
                "Smoke.A".to_string(),
                "Smoke.B".to_string(),
                "Smoke.C".to_string()
            ]
        );

        // 4. Blocking 2 regressions on `dumpPublicSignatureJson` (`olean-pubsig:v2`):
        //    (a) Instance priority change (`@[instance 100]` vs `@[instance 200]`) MUST alter `public_sig_digest`.
        //    (b) Non-whitelisted persistent extension (`register_simp_attr` custom ext) MUST set `has_opaque_ext = true`
        //        so Stage-2 cutoff fails closed instead of trusting partial metadata projection!
        let inst_v1 = "\
module
namespace SmokeA
public class MyTag (α : Type) where
  tag : Nat
public def mkTag100 : MyTag Nat := { tag := 1 }
attribute [instance 100] mkTag100
end SmokeA
";
        let inst_v2 = "\
module
namespace SmokeA
public class MyTag (α : Type) where
  tag : Nat
public def mkTag100 : MyTag Nat := { tag := 1 }
attribute [instance 200] mkTag100
end SmokeA
";
        fs::write(proj.join("Smoke/A.lean"), inst_v1)?;
        lake_build_modules(&canon_proj, &["Smoke.A".to_string()], None)?;
        let cfg = crate::module_builder::resolve_project_config(&canon_proj)?;
        let replay_lp = format!(
            "{}:{}",
            resolve_remote_lean_path(&canon_proj, None),
            cfg.toolchain_lib_lean.display()
        );
        let sig_inst_100 = crate::zygote::read_module_public_signature_with_zygote(
            &store.root,
            &cfg,
            "Smoke.A",
            &replay_lp,
            &[],
            false,
        )?;
        assert!(!sig_inst_100.has_opaque_ext);
        assert!(!sig_inst_100.instance_entries.is_empty());

        fs::write(proj.join("Smoke/A.lean"), inst_v2)?;
        lake_build_modules(&canon_proj, &["Smoke.A".to_string()], None)?;
        let sig_inst_200 = crate::zygote::read_module_public_signature_with_zygote(
            &store.root,
            &cfg,
            "Smoke.A",
            &replay_lp,
            &[],
            false,
        )?;
        assert_ne!(
            sig_inst_100.public_sig_digest, sig_inst_200.public_sig_digest,
            "instance priority change in Meta.instanceExtension must alter olean public_sig_digest"
        );

        //    (b) Exporting an alias for an imported declaration (`export SmokeA (mkTag100)`)
        //        where `origName` is NOT in `Smoke.B`'s `md.constants` MUST alter `Smoke.B`'s
        //        `public_sig_digest` when added or removed.
        let b_no_export = "\
module
public import Smoke.A
public def bVal : Nat := 1
";
        let b_with_imported_export = "\
module
public import Smoke.A
export SmokeA (mkTag100)
public def bVal : Nat := 1
";
        fs::write(proj.join("Smoke/B.lean"), b_no_export)?;
        lake_build_modules(&canon_proj, &["Smoke.B".to_string()], None)?;
        let sig_b_no_export = crate::zygote::read_module_public_signature_with_zygote(
            &store.root,
            &cfg,
            "Smoke.B",
            &replay_lp,
            &[],
            false,
        )?;
        assert!(!sig_b_no_export.has_opaque_ext);

        fs::write(proj.join("Smoke/B.lean"), b_with_imported_export)?;
        lake_build_modules(&canon_proj, &["Smoke.B".to_string()], None)?;
        let sig_b_with_export = crate::zygote::read_module_public_signature_with_zygote(
            &store.root,
            &cfg,
            "Smoke.B",
            &replay_lp,
            &[],
            false,
        )?;
        assert!(!sig_b_with_export.has_opaque_ext);
        assert_ne!(
            sig_b_no_export.public_sig_digest, sig_b_with_export.public_sig_digest,
            "re-exporting an imported declaration via `export N (foo)` must alter olean public_sig_digest"
        );

        //    (c) Adding an entry to a whitelisted attribute/tag extension (`Lean.matchPatternAttr` /
        //        `Lean.Compiler.specializeAttr`) targeting an IMPORTED declaration from `Smoke.A`
        //        (so `Smoke.B`'s `md.constants` does NOT contain `SmokeA.mkTag100`) MUST alter
        //        `Smoke.B`'s `public_sig_digest` without setting `has_opaque_ext = true`.
        let b_imported_match_pat = "\
module
public import Smoke.A
meta import Lean
run_cmd Lean.Elab.Command.liftCoreM <| Lean.modifyEnv (fun env => Lean.matchPatternAttr.ext.addEntry env `SmokeA.mkTag100)
public def bVal : Nat := 1
";
        fs::write(proj.join("Smoke/B.lean"), b_imported_match_pat)?;
        lake_build_modules(&canon_proj, &["Smoke.B".to_string()], None)?;
        let sig_b_imported_match_pat = crate::zygote::read_module_public_signature_with_zygote(
            &store.root,
            &cfg,
            "Smoke.B",
            &replay_lp,
            &[],
            false,
        )?;
        assert!(
            !sig_b_imported_match_pat.has_opaque_ext,
            "whitelisted matchPatternAttr entry must not set has_opaque_ext"
        );
        assert_ne!(
            sig_b_no_export.public_sig_digest, sig_b_imported_match_pat.public_sig_digest,
            "whitelisted tag/attribute extension entry targeting an imported declaration outside md.constants must alter public_sig_digest"
        );

        let b_spec_arg1 = "\
module
public def polyFn (f : Nat → Nat) (g : Nat → Nat) (x : Nat) : Nat := f (g x)
attribute [specialize 1] polyFn
";
        let b_spec_arg2 = "\
module
public def polyFn (f : Nat → Nat) (g : Nat → Nat) (x : Nat) : Nat := f (g x)
attribute [specialize 2] polyFn
";
        fs::write(proj.join("Smoke/B.lean"), b_spec_arg1)?;
        lake_build_modules(&canon_proj, &["Smoke.B".to_string()], None)?;
        let sig_b_spec_arg1 = crate::zygote::read_module_public_signature_with_zygote(
            &store.root,
            &cfg,
            "Smoke.B",
            &replay_lp,
            &[],
            false,
        )?;
        assert!(
            !sig_b_spec_arg1.has_opaque_ext,
            "`@[specialize 1]` (`Lean.Compiler.specializeAttr`) must be whitelisted and decoded"
        );
        fs::write(proj.join("Smoke/B.lean"), b_spec_arg2)?;
        lake_build_modules(&canon_proj, &["Smoke.B".to_string()], None)?;
        let sig_b_spec_arg2 = crate::zygote::read_module_public_signature_with_zygote(
            &store.root,
            &cfg,
            "Smoke.B",
            &replay_lp,
            &[],
            false,
        )?;
        assert!(!sig_b_spec_arg2.has_opaque_ext);
        assert_ne!(
            sig_b_spec_arg1.public_sig_digest, sig_b_spec_arg2.public_sig_digest,
            "changing `@[specialize 1]` to `@[specialize 2]` must alter public_sig_digest"
        );

        let opaque_ext_src = "\
module
public meta import Lean
public meta initialize myOpaqueExt : Lean.SimplePersistentEnvExtension Lean.Name (Array Lean.Name) ←
  Lean.registerSimplePersistentEnvExtension {
    addImportedFn := fun _ => #[]
    addEntryFn := Array.push
  }
";
        let opaque_user_src = "\
module
public meta import Smoke.A
run_cmd Lean.Elab.Command.liftCoreM <| Lean.modifyEnv (fun env => myOpaqueExt.addEntry env `hello)
public theorem trivial_ok : 1 + 1 = 2 := rfl
";
        fs::write(proj.join("Smoke/A.lean"), opaque_ext_src)?;
        fs::write(proj.join("Smoke/B.lean"), opaque_user_src)?;
        lake_build_modules(
            &canon_proj,
            &["Smoke.A".to_string(), "Smoke.B".to_string()],
            None,
        )?;
        let sig_opaque = crate::zygote::read_module_public_signature_with_zygote(
            &store.root,
            &cfg,
            "Smoke.B",
            &replay_lp,
            &[],
            false,
        )?;
        assert!(
            sig_opaque.has_opaque_ext,
            "unrecognized persistent environment extension entry must trip `has_opaque_ext = true` fail-closed guard"
        );

        //    (d) End-to-end `compute_impact_report` check for `local notation`: editing a `local notation`
        //        before a public declaration whose type uses that notation MUST mark
        //        `public_signature_changed = true` and classify as `public_signature_edit`.
        let a_local_not_v1 = "\
module
local notation \"MYTYPE\" => Nat
public def localNotVal : MYTYPE := 0
";
        let a_local_not_v2 = "\
module
local notation \"MYTYPE\" => Bool
public def localNotVal : MYTYPE := true
";
        fs::write(proj.join("Smoke/A.lean"), a_local_not_v1)?;
        fs::write(
            proj.join("Smoke/B.lean"),
            "module\npublic import Smoke.A\npublic def useIt := localNotVal\n",
        )?;
        fs::write(
            proj.join("Smoke/C.lean"),
            "module\nimport Smoke.B\npublic def useItC := useIt\n",
        )?;
        run_git(&["add", "."])?;
        run_git(&["commit", "-m", "local notation baseline"])?;
        fs::write(proj.join("Smoke/A.lean"), a_local_not_v2)?;
        let rep_local_not = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_local_not.edit_class, "public_signature_edit");
        assert!(
            rep_local_not.public_signature_changed,
            "`local notation` edit before a public declaration must mark `public_signature_changed = true`"
        );
        assert_eq!(
            rep_local_not.transitive_dependents,
            vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
        );

        fs::write(
            proj.join("Smoke/Provider1.lean"),
            "module\npublic def foo : Nat := 0\n",
        )?;
        fs::write(
            proj.join("Smoke/Provider2.lean"),
            "module\npublic def foo : Bool := true\n",
        )?;
        fs::write(
            proj.join("Smoke/A.lean"),
            "module\nimport Smoke.Provider1\npublic def api := foo\n",
        )?;
        fs::write(
            proj.join("Smoke/B.lean"),
            "module\npublic import Smoke.A\npublic def useApi := api\n",
        )?;
        fs::write(
            proj.join("Smoke/C.lean"),
            "module\nimport Smoke.B\npublic def useApiC := useApi\n",
        )?;
        run_git(&["add", "."])?;
        run_git(&["commit", "-m", "non-exported import baseline"])?;
        fs::write(
            proj.join("Smoke/A.lean"),
            "module\nimport Smoke.Provider2\npublic def api := foo\n",
        )?;
        let rep_nonexp_imp = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_nonexp_imp.edit_class, "public_signature_edit");
        assert!(
            rep_nonexp_imp.public_signature_changed,
            "non-exported import change before a public declaration must mark `public_signature_changed = true`"
        );
        assert_eq!(
            rep_nonexp_imp.transitive_dependents,
            vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
        );
        assert!(rep_nonexp_imp.pruned_dependents.is_empty());

        fs::write(
            proj.join("Smoke/A.lean"),
            "module\nprivate def helper := (0 : Nat)\npublic def api := helper\n",
        )?;
        fs::write(
            proj.join("Smoke/B.lean"),
            "module\npublic import Smoke.A\npublic def useApi := api\n",
        )?;
        fs::write(
            proj.join("Smoke/C.lean"),
            "module\nimport Smoke.B\npublic def useApiC := useApi\n",
        )?;
        run_git(&["add", "."])?;
        run_git(&[
            "commit",
            "-m",
            "private helper inferred public def baseline",
        ])?;
        fs::write(
            proj.join("Smoke/A.lean"),
            "module\nprivate def helper := true\npublic def api := helper\n",
        )?;
        let rep_priv_helper = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_priv_helper.edit_class, "public_signature_edit");
        assert!(
            rep_priv_helper.public_signature_changed,
            "private helper edit before `public def api := helper` must mark `public_signature_changed = true`"
        );
        assert_eq!(
            rep_priv_helper.transitive_dependents,
            vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
        );
        assert!(rep_priv_helper.pruned_dependents.is_empty());

        for (commit_msg, base_a, edited_a) in [
            (
                "private abbrev in public theorem baseline",
                "module\nprivate abbrev MyProp := (1 = 1)\npublic theorem apiThm : MyProp := rfl\n",
                "module\nprivate abbrev MyProp := (2 = 2)\npublic theorem apiThm : MyProp := rfl\n",
            ),
            (
                "private def in public theorem baseline",
                "module\nprivate def targetVal : Nat := 1\npublic theorem apiThm : targetVal = targetVal := rfl\n",
                "module\nprivate def targetVal : Nat := 2\npublic theorem apiThm : targetVal = targetVal := rfl\n",
            ),
        ] {
            fs::write(proj.join("Smoke/A.lean"), base_a)?;
            fs::write(
                proj.join("Smoke/B.lean"),
                "module\npublic import Smoke.A\npublic theorem useThm : True := trivial\n",
            )?;
            fs::write(
                proj.join("Smoke/C.lean"),
                "module\nimport Smoke.B\npublic theorem useThmC : True := useThm\n",
            )?;
            run_git(&["add", "."])?;
            run_git(&["commit", "-m", commit_msg])?;
            fs::write(proj.join("Smoke/A.lean"), edited_a)?;
            let rep_thm_priv = compute_impact_report(
                proj.join("Smoke/A.lean"),
                Some(proj.clone()),
                Some("HEAD".to_string()),
            )?;
            assert_eq!(rep_thm_priv.edit_class, "public_signature_edit");
            assert!(rep_thm_priv.public_signature_changed);
            assert_eq!(
                rep_thm_priv.transitive_dependents,
                vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
            );
            assert!(rep_thm_priv.pruned_dependents.is_empty());
        }

        fs::write(
            proj.join("Smoke/A.lean"),
            "module\npublic def api : Nat := 1\nprivate def trailingHelper := (0 : Nat)\n",
        )?;
        fs::write(
            proj.join("Smoke/B.lean"),
            "module\npublic import Smoke.A\npublic def useApi := api\n",
        )?;
        fs::write(
            proj.join("Smoke/C.lean"),
            "module\nimport Smoke.B\npublic def useApiC := useApi\n",
        )?;
        run_git(&["add", "."])?;
        run_git(&["commit", "-m", "trailing private helper baseline"])?;
        fs::write(
            proj.join("Smoke/A.lean"),
            "module\npublic def api : Nat := 1\nprivate def trailingHelper := true\n",
        )?;
        let rep_trailing_priv = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_trailing_priv.edit_class, "private_module_edit");
        assert!(!rep_trailing_priv.public_signature_changed);
        assert!(rep_trailing_priv.transitive_dependents.is_empty());
        assert_eq!(
            rep_trailing_priv.pruned_dependents,
            vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
        );

        fs::write(
            proj.join("Smoke/Provider1.lean"),
            "module\npublic def p1 : Nat := 1\n",
        )?;
        fs::write(
            proj.join("Smoke/Provider2.lean"),
            "module\npublic def p2 : Nat := 2\n",
        )?;
        fs::write(
            proj.join("Smoke/A.lean"),
            "module\npublic import Smoke.Provider1\npublic import Smoke.Provider2\n",
        )?;
        fs::write(
            proj.join("Smoke/B.lean"),
            "module\npublic import Smoke.A\npublic def useReexport : Nat := p1 + p2\n",
        )?;
        fs::write(
            proj.join("Smoke/C.lean"),
            "module\nimport Smoke.B\npublic def useReexportC : Nat := useReexport\n",
        )?;
        run_git(&["add", "."])?;
        run_git(&["commit", "-m", "public import order baseline"])?;

        fs::write(
            proj.join("Smoke/A.lean"),
            "module\npublic import Smoke.Provider2\npublic import Smoke.Provider1\n",
        )?;
        let rep_pub_imp_swap = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_pub_imp_swap.edit_class, "public_signature_edit");
        assert!(
            rep_pub_imp_swap.public_signature_changed,
            "swapping `public import` order must mark `public_signature_changed = true`"
        );
        assert!(rep_pub_imp_swap.meta_signature_changed);
        assert_ne!(
            Some(rep_pub_imp_swap.public_signature_digest.as_str()),
            rep_pub_imp_swap.baseline_public_signature_digest.as_deref()
        );
        assert_eq!(
            rep_pub_imp_swap.transitive_dependents,
            vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
        );
        assert!(
            rep_pub_imp_swap.pruned_dependents.is_empty(),
            "downstream importers must not be pruned when `public import` order changes"
        );

        fs::write(
            proj.join("Smoke/A.lean"),
            "-- header note\nmodule /- cmt -/\n\n  public   import   Smoke.Provider1 -- first\n  /- between -/\n  public   import   Smoke.Provider2\n",
        )?;
        let rep_pub_imp_ws_pure = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert!(!rep_pub_imp_ws_pure.public_signature_changed);
        assert!(!rep_pub_imp_ws_pure.meta_signature_changed);
        assert_eq!(
            Some(rep_pub_imp_ws_pure.public_signature_digest.as_str()),
            rep_pub_imp_ws_pure
                .baseline_public_signature_digest
                .as_deref()
        );
        assert!(rep_pub_imp_ws_pure.transitive_dependents.is_empty());
        assert_eq!(
            rep_pub_imp_ws_pure.pruned_dependents,
            vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
        );

        fs::write(
            proj.join("Smoke/A.lean"),
            "-- header note\nmodule /- cmt -/\n\n  public   import   Smoke.Provider1 -- first\n  /- between -/\n  public   import   Smoke.Provider2\nprivate def trailingOnly : Nat := 9\n",
        )?;
        let rep_pub_imp_ws = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_pub_imp_ws.edit_class, "private_module_edit");
        assert!(!rep_pub_imp_ws.public_signature_changed);
        assert!(!rep_pub_imp_ws.meta_signature_changed);
        assert_eq!(
            Some(rep_pub_imp_ws.public_signature_digest.as_str()),
            rep_pub_imp_ws.baseline_public_signature_digest.as_deref()
        );
        assert_eq!(
            Some(rep_pub_imp_ws.meta_signature_digest.as_str()),
            rep_pub_imp_ws.baseline_meta_signature_digest.as_deref()
        );
        assert!(rep_pub_imp_ws.transitive_dependents.is_empty());
        assert_eq!(
            rep_pub_imp_ws.pruned_dependents,
            vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
        );

        fs::write(
            proj.join("Smoke/A.lean"),
            "module\npublic meta import Smoke.Provider1\npublic meta import Smoke.Provider2\npublic meta def metaConst : Nat := 1\n",
        )?;
        fs::write(
            proj.join("Smoke/B.lean"),
            "module\npublic import Smoke.A\npublic def usePubOnly : Nat := 1\n",
        )?;
        fs::write(
            proj.join("Smoke/C.lean"),
            "module\nimport Smoke.B\npublic def usePubOnlyC : Nat := usePubOnly\n",
        )?;
        fs::write(
            proj.join("Smoke/M.lean"),
            "module\nmeta import Smoke.A\nmeta def useMeta : Nat := p1 + p2 + metaConst\n",
        )?;
        run_git(&["add", "."])?;
        run_git(&["commit", "-m", "public meta import order baseline"])?;

        fs::write(
            proj.join("Smoke/A.lean"),
            "module\npublic meta import Smoke.Provider2\npublic meta import Smoke.Provider1\npublic meta def metaConst : Nat := 1\n",
        )?;
        let rep_meta_imp_swap = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_meta_imp_swap.edit_class, "meta_only_module_edit");
        assert!(!rep_meta_imp_swap.public_signature_changed);
        assert!(
            rep_meta_imp_swap.meta_signature_changed,
            "swapping `public meta import` order must mark `meta_signature_changed = true`"
        );
        assert_eq!(
            Some(rep_meta_imp_swap.public_signature_digest.as_str()),
            rep_meta_imp_swap
                .baseline_public_signature_digest
                .as_deref()
        );
        assert_ne!(
            Some(rep_meta_imp_swap.meta_signature_digest.as_str()),
            rep_meta_imp_swap.baseline_meta_signature_digest.as_deref()
        );
        assert_eq!(
            rep_meta_imp_swap.transitive_dependents,
            vec!["Smoke.M".to_string()]
        );
        assert_eq!(
            rep_meta_imp_swap.pruned_dependents,
            vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
        );

        fs::write(
            proj.join("Smoke/A.lean"),
            "module\n  /- meta cmt -/ public  meta  import  Smoke.Provider1 -- m1\n  public  meta  import  Smoke.Provider2\npublic meta def metaConst : Nat := 1\n",
        )?;
        let rep_meta_imp_ws = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert!(!rep_meta_imp_ws.public_signature_changed);
        assert!(!rep_meta_imp_ws.meta_signature_changed);
        assert_eq!(
            Some(rep_meta_imp_ws.meta_signature_digest.as_str()),
            rep_meta_imp_ws.baseline_meta_signature_digest.as_deref()
        );
        assert!(rep_meta_imp_ws.transitive_dependents.is_empty());
        assert_eq!(
            rep_meta_imp_ws.pruned_dependents,
            vec![
                "Smoke.B".to_string(),
                "Smoke.C".to_string(),
                "Smoke.M".to_string()
            ]
        );

        fs::write(
            proj.join("Smoke/Provider1.lean"),
            "module\nsyntax \"makeVal\" : term\nmacro_rules | `(makeVal) => `((0 : Nat))\n",
        )?;
        fs::write(
            proj.join("Smoke/Provider2.lean"),
            "module\nsyntax \"makeVal\" : term\nmacro_rules | `(makeVal) => `(true)\n",
        )?;
        fs::write(
            proj.join("Smoke/A.lean"),
            "module\npublic meta import Smoke.Provider1\npublic def api := makeVal\npublic meta def helperMeta : Nat := 1\n",
        )?;
        fs::write(
            proj.join("Smoke/B.lean"),
            "module\npublic import Smoke.A\npublic def useApi : Nat := api + 1\n",
        )?;
        fs::write(
            proj.join("Smoke/C.lean"),
            "module\nimport Smoke.B\npublic def useApiC : Nat := useApi\n",
        )?;
        fs::write(
            proj.join("Smoke/M.lean"),
            "module\nmeta import Smoke.A\nmeta def useMeta : Nat := helperMeta\n",
        )?;
        run_git(&["add", "-A"])?;
        run_git(&["commit", "-m", "public meta import macro provider baseline"])?;
        crate::module_builder::build_project_modules_native(
            &mut store,
            &proj,
            &["Smoke.C".to_string(), "Smoke.M".to_string()],
            "trusted",
            1,
            false,
            true,
            None,
        )?;

        fs::write(
            proj.join("Smoke/A.lean"),
            "module\npublic meta import Smoke.Provider1\npublic def api := makeVal\npublic meta def helperMeta : Nat := 2\n",
        )?;
        let rep_meta_def_only = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_meta_def_only.edit_class, "meta_only_module_edit");
        assert!(!rep_meta_def_only.public_signature_changed);
        assert!(rep_meta_def_only.meta_signature_changed);
        assert_eq!(
            rep_meta_def_only.transitive_dependents,
            vec!["Smoke.M".to_string()]
        );
        assert_eq!(
            rep_meta_def_only.pruned_dependents,
            vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
        );

        fs::write(
            proj.join("Smoke/A.lean"),
            "module\npublic meta import Smoke.Provider2\npublic def api := makeVal\npublic meta def helperMeta : Nat := 1\n",
        )?;
        let rep_pub_meta_macro = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_pub_meta_macro.edit_class, "public_signature_edit");
        assert!(rep_pub_meta_macro.public_signature_changed);
        assert!(rep_pub_meta_macro.meta_signature_changed);
        assert_eq!(
            rep_pub_meta_macro.transitive_dependents,
            vec![
                "Smoke.B".to_string(),
                "Smoke.C".to_string(),
                "Smoke.M".to_string()
            ]
        );
        assert!(rep_pub_meta_macro.pruned_dependents.is_empty());
        let err_pub_meta_macro = lake_recheck_dependents_with_store(
            Some(&store),
            &canon_proj,
            &["Smoke/A.lean".to_string()],
            Some("HEAD"),
            false,
        );
        assert!(err_pub_meta_macro.is_err());

        fs::write(
            proj.join("Smoke/A.lean"),
            "module\npublic meta import all Smoke.Provider2\npublic def api := makeVal\npublic meta def helperMeta : Nat := 1\n",
        )?;
        let err_pub_meta_all = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )
        .expect_err("invalid `public meta import all` header must fail closed in impact");
        assert!(
            format!("{err_pub_meta_all:#}").contains("cannot use `all` with `public import`"),
            "unexpected header error: {err_pub_meta_all:#}"
        );

        let a_pub_meta_ctx_v1 = "\
module
public meta def useNat : Bool := true
macro \"makeVal\" : term => if useNat then `((0 : Nat)) else `(true)
public def api := makeVal
";
        let a_pub_meta_ctx_v2 = "\
module
public meta def useNat : Bool := false
macro \"makeVal\" : term => if useNat then `((0 : Nat)) else `(true)
public def api := makeVal
";
        fs::write(proj.join("Smoke/A.lean"), a_pub_meta_ctx_v1)?;
        fs::write(
            proj.join("Smoke/B.lean"),
            "module\npublic import Smoke.A\npublic def useApi : Nat := api + 1\n",
        )?;
        fs::write(
            proj.join("Smoke/C.lean"),
            "module\nimport Smoke.B\npublic def useApiC : Nat := useApi\n",
        )?;
        fs::write(
            proj.join("Smoke/M.lean"),
            "module\nmeta import Smoke.A\nmeta def useMeta : Bool := useNat\n",
        )?;
        run_git(&["add", "-A"])?;
        run_git(&["commit", "-m", "public meta def macro context baseline"])?;
        crate::module_builder::build_project_modules_native(
            &mut store,
            &proj,
            &["Smoke.C".to_string(), "Smoke.M".to_string()],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        fs::write(proj.join("Smoke/A.lean"), a_pub_meta_ctx_v2)?;
        let rep_pub_meta_ctx = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_pub_meta_ctx.edit_class, "public_signature_edit");
        assert!(
            rep_pub_meta_ctx.public_signature_changed,
            "preceding `public meta def` controlling macro before `public def` must mark `public_signature_changed = true`"
        );
        assert!(rep_pub_meta_ctx.meta_signature_changed);
        assert_eq!(
            rep_pub_meta_ctx.transitive_dependents,
            vec![
                "Smoke.B".to_string(),
                "Smoke.C".to_string(),
                "Smoke.M".to_string()
            ]
        );
        assert!(
            rep_pub_meta_ctx.pruned_dependents.is_empty(),
            "ordinary public importers must NOT be pruned when preceding `public meta def` changes `api` from `Nat` to `Bool`"
        );
        let err_pub_meta_ctx = lake_recheck_dependents_with_store(
            Some(&store),
            &canon_proj,
            &["Smoke/A.lean".to_string()],
            Some("HEAD"),
            false,
        );
        assert!(
            err_pub_meta_ctx.is_err(),
            "downstream ordinary consumer Smoke.B must be rechecked and fail when `useNat` flips `api` from `Nat` to `Bool`"
        );

        let a_trail_attr_v1 = "\
module
namespace SmokeA
public class MyTag (α : Type) where
  tag : Nat
@[expose, instance_reducible] public def mkTag100 : MyTag Nat := { tag := 1 }
@[expose, instance_reducible] public def mkTag150 : MyTag Nat := { tag := 2 }
attribute [instance 150] mkTag150
attribute [instance 100] mkTag100
end SmokeA
";
        let a_trail_attr_v2 = "\
module
namespace SmokeA
public class MyTag (α : Type) where
  tag : Nat
@[expose, instance_reducible] public def mkTag100 : MyTag Nat := { tag := 1 }
@[expose, instance_reducible] public def mkTag150 : MyTag Nat := { tag := 2 }
attribute [instance 150] mkTag150
attribute [instance 200] mkTag100
end SmokeA
";
        fs::write(proj.join("Smoke/A.lean"), a_trail_attr_v1)?;
        fs::write(
            proj.join("Smoke/B.lean"),
            "module\npublic import Smoke.A\npublic theorem useTag : (inferInstance : SmokeA.MyTag Nat).tag = 2 := rfl\n",
        )?;
        fs::write(
            proj.join("Smoke/C.lean"),
            "module\npublic import Smoke.B\npublic theorem useTagC : (inferInstance : SmokeA.MyTag Nat).tag = 2 := useTag\n",
        )?;
        let _ = fs::remove_file(proj.join("Smoke/M.lean"));
        run_git(&["add", "-A"])?;
        run_git(&["commit", "-m", "trailing non-local attribute baseline"])?;
        crate::module_builder::build_project_modules_native(
            &mut store,
            &proj,
            &["Smoke.C".to_string()],
            "trusted",
            1,
            false,
            true,
            None,
        )?;

        fs::write(proj.join("Smoke/A.lean"), a_trail_attr_v2)?;
        let rep_trail_attr = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_trail_attr.edit_class, "public_signature_edit");
        assert!(
            rep_trail_attr.public_signature_changed,
            "trailing `attribute [instance 100]` -> `200` outside `public section` must mark `public_signature_changed = true`"
        );
        assert!(rep_trail_attr.meta_signature_changed);
        assert_eq!(
            rep_trail_attr.transitive_dependents,
            vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
        );
        assert!(
            rep_trail_attr.pruned_dependents.is_empty(),
            "downstream consumers must not be pruned on trailing non-local attribute edit"
        );
        // Consumer `Smoke.B` actually fails to elaborate when `mkTag100` priority rises from 100 to 200 (`tag = 1` != `2`),
        // proving `lake_recheck_dependents_with_store` does NOT cut off at `Smoke.A` and rechecks `Smoke.B`.
        let err_recheck = lake_recheck_dependents_with_store(
            Some(&store),
            &canon_proj,
            &["Smoke/A.lean".to_string()],
            Some("HEAD"),
            false,
        );
        assert!(
            err_recheck.is_err(),
            "downstream consumer Smoke.B must be rechecked (and fail typechecking) when trailing `attribute [instance 100]` changes to `200`"
        );

        let a_trail_local_attr_v1 =
            format!("{a_trail_attr_v1}attribute [local instance 300] SmokeA.mkTag100\n");
        let a_trail_local_attr_v2 =
            format!("{a_trail_attr_v1}attribute [local instance 400] SmokeA.mkTag100\n");
        fs::write(proj.join("Smoke/A.lean"), &a_trail_local_attr_v1)?;
        run_git(&["add", "-A"])?;
        run_git(&["commit", "-m", "trailing local attribute baseline"])?;
        fs::write(proj.join("Smoke/A.lean"), &a_trail_local_attr_v2)?;
        let rep_trail_local_attr = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_trail_local_attr.edit_class, "private_module_edit");
        assert!(
            !rep_trail_local_attr.public_signature_changed,
            "trailing `attribute [local ...]` edit after all public declarations must stay `private_module_edit`"
        );
        assert!(!rep_trail_local_attr.meta_signature_changed);
        assert!(rep_trail_local_attr.transitive_dependents.is_empty());
        assert_eq!(
            rep_trail_local_attr.pruned_dependents,
            vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
        );

        // Command-bearing diagnostic wrappers (`#time`, `#guard_msgs`, `#info_trees`, `#with_exporting`,
        // `open ... in #time`, `#eval`, `assert_not_exists`, `#exit`) must NEVER be discarded as pure
        // diagnostics in `compute_impact_report`: exported signature/body/directive edits under them
        // must mark `public_signature_changed = true` and retain downstream dependents (`Smoke.B`, `Smoke.C`).
        let a_time_v1 = "module\n#time\n@[expose] public def timedApi : Nat := 1\n";
        let a_time_v2 = "module\n#time\n@[expose] public def timedApi : Nat := 2\n";
        fs::write(proj.join("Smoke/A.lean"), a_time_v1)?;
        fs::write(
            proj.join("Smoke/B.lean"),
            "module\npublic import Smoke.A\npublic theorem useTimed : timedApi = 1 := rfl\n",
        )?;
        fs::write(
            proj.join("Smoke/C.lean"),
            "module\npublic import Smoke.B\npublic theorem useTimedC : timedApi = 1 := useTimed\n",
        )?;
        run_git(&["add", "-A"])?;
        run_git(&["commit", "-m", "time wrapper baseline"])?;
        crate::module_builder::build_project_modules_native(
            &mut store,
            &proj,
            &["Smoke.C".to_string()],
            "trusted",
            1,
            false,
            true,
            None,
        )?;

        fs::write(proj.join("Smoke/A.lean"), a_time_v2)?;
        let rep_time = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_time.edit_class, "public_signature_edit");
        assert!(
            rep_time.public_signature_changed,
            "`#time` wrapping `@[expose] public def` edit must mark `public_signature_changed = true`"
        );
        assert!(rep_time.meta_signature_changed);
        assert_eq!(
            rep_time.transitive_dependents,
            vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
        );
        assert!(
            rep_time.pruned_dependents.is_empty(),
            "downstream consumers must NOT be pruned when `#time`-wrapped public declaration changes"
        );
        let err_time_recheck = lake_recheck_dependents_with_store(
            Some(&store),
            &canon_proj,
            &["Smoke/A.lean".to_string()],
            Some("HEAD"),
            false,
        );
        assert!(
            err_time_recheck.is_err(),
            "downstream consumer Smoke.B (`timedApi = 1`) must be rechecked and fail when `timedApi` changes to `2` under `#time`"
        );

        let a_guard_msgs_v1 = "module\n#guard_msgs (drop info) in\npublic def gmApi : Nat := 1\n";
        let a_guard_msgs_v2 =
            "module\n#guard_msgs (drop info) in\npublic def gmApi : Bool := true\n";
        fs::write(proj.join("Smoke/A.lean"), a_guard_msgs_v1)?;
        fs::write(
            proj.join("Smoke/B.lean"),
            "module\npublic import Smoke.A\npublic def useGm : Nat := gmApi\n",
        )?;
        fs::write(
            proj.join("Smoke/C.lean"),
            "module\npublic import Smoke.B\npublic def useGmC : Nat := useGm\n",
        )?;
        run_git(&["add", "-A"])?;
        run_git(&["commit", "-m", "guard_msgs wrapper baseline"])?;
        fs::write(proj.join("Smoke/A.lean"), a_guard_msgs_v2)?;
        let rep_gm = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_gm.edit_class, "public_signature_edit");
        assert!(rep_gm.public_signature_changed);
        assert_eq!(
            rep_gm.transitive_dependents,
            vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
        );
        assert!(rep_gm.pruned_dependents.is_empty());

        // Moving a scope boundary (`end`) before vs after a `public def` (changing whether
        // section-local `variable (x : Nat)` / `open` applies to `public def`) must mark
        // `public_signature_changed = true`, retain downstream consumers in `compute_impact_report`,
        // and refuse early cutoff in `lake_recheck_dependents_with_store` (catching real downstream breakage).
        let a_sec_v1 = "module\nsection\nvariable (x : Nat)\npublic def secApi : Nat := x\nend\n";
        let a_sec_v2 = "module\nsection\nvariable (x : Nat)\nend\npublic def secApi : Nat := 0\n";
        fs::write(proj.join("Smoke/A.lean"), a_sec_v1)?;
        fs::write(
            proj.join("Smoke/B.lean"),
            "module\npublic import Smoke.A\npublic def useSec : Nat := secApi 42\n",
        )?;
        fs::write(
            proj.join("Smoke/C.lean"),
            "module\npublic import Smoke.B\npublic def useSecC : Nat := useSec\n",
        )?;
        run_git(&["add", "-A"])?;
        run_git(&["commit", "-m", "section boundary baseline"])?;
        crate::module_builder::build_project_modules_native(
            &mut store,
            &proj,
            &["Smoke.C".to_string()],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        fs::write(proj.join("Smoke/A.lean"), a_sec_v2)?;
        let rep_sec = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_sec.edit_class, "public_signature_edit");
        assert!(
            rep_sec.public_signature_changed,
            "moving `end` before `public def` must mark `public_signature_changed = true`"
        );
        assert!(rep_sec.meta_signature_changed);
        assert_eq!(
            rep_sec.transitive_dependents,
            vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
        );
        assert!(
            rep_sec.pruned_dependents.is_empty(),
            "downstream consumers must NOT be pruned when `section ... end` boundary shifts across `public def`"
        );
        let err_sec_recheck = lake_recheck_dependents_with_store(
            Some(&store),
            &canon_proj,
            &["Smoke/A.lean".to_string()],
            Some("HEAD"),
            false,
        );
        assert!(
            err_sec_recheck.is_err(),
            "downstream consumer Smoke.B (`secApi 42`) must be rechecked and fail when `end` moves before `secApi` (0-ary `Nat`)"
        );

        // Moving `end` before vs after an exported `attribute [instance ...]` directive where a
        // section-scoped `open` selects which candidate receives `[instance 200]` must mark
        // `public_signature_changed = true` and fail downstream recheck instead of falsely cutting off.
        let a_dir_sec_v1 = "\
module
public class Tag (α : Type) where val : Nat
@[expose, instance_reducible] public def instTag : Tag Nat := { val := 22 }
namespace Foo
@[expose, instance_reducible] public def instTag : Tag Nat := { val := 11 }
attribute [instance 200] instTag
end Foo
";
        let a_dir_sec_v2 = "\
module
public class Tag (α : Type) where val : Nat
@[expose, instance_reducible] public def instTag : Tag Nat := { val := 22 }
namespace Foo
@[expose, instance_reducible] public def instTag : Tag Nat := { val := 11 }
end Foo
attribute [instance 200] instTag
";
        fs::write(proj.join("Smoke/A.lean"), a_dir_sec_v1)?;
        fs::write(
            proj.join("Smoke/B.lean"),
            "module\npublic import Smoke.A\nattribute [instance 150] _root_.instTag\npublic theorem useDirSec : (inferInstance : Tag Nat).val = 11 := rfl\n",
        )?;
        fs::write(
            proj.join("Smoke/C.lean"),
            "module\npublic import Smoke.B\npublic theorem useDirSecC : (inferInstance : Tag Nat).val = 11 := useDirSec\n",
        )?;
        run_git(&["add", "-A"])?;
        run_git(&["commit", "-m", "directive section boundary baseline"])?;
        crate::module_builder::build_project_modules_native(
            &mut store,
            &proj,
            &["Smoke.C".to_string()],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        fs::write(proj.join("Smoke/A.lean"), a_dir_sec_v2)?;
        let rep_dir_sec = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_dir_sec.edit_class, "public_signature_edit");
        assert!(
            rep_dir_sec.public_signature_changed,
            "moving `end` before exported `notation` must mark `public_signature_changed = true`"
        );
        assert_eq!(
            rep_dir_sec.transitive_dependents,
            vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
        );
        assert!(rep_dir_sec.pruned_dependents.is_empty());
        let err_dir_sec_recheck = lake_recheck_dependents_with_store(
            Some(&store),
            &canon_proj,
            &["Smoke/A.lean".to_string()],
            Some("HEAD"),
            false,
        );
        assert!(
            err_dir_sec_recheck.is_err(),
            "downstream consumer Smoke.B must be rechecked and fail when `end` moves before `attribute [instance 200] instTag`"
        );

        // Moving `end` before vs after an exported `macro` directive where a section-scoped
        // `set_option hygiene false` governs macro hygiene must mark `public_signature_changed = true`
        // and fail downstream recheck instead of falsely cutting off.
        let a_sec_macro_v1 = "\
module
section
set_option hygiene false
macro \"SEC_VAL\" : term => `(macVal)
end
";
        let a_sec_macro_v2 = "\
module
section
set_option hygiene false
end
macro \"SEC_VAL\" : term => `(macVal)
";
        fs::write(proj.join("Smoke/A.lean"), a_sec_macro_v1)?;
        fs::write(
            proj.join("Smoke/B.lean"),
            "module\npublic import Smoke.A\n@[expose] public def macVal : Nat := 11\npublic theorem useSecMacro : SEC_VAL = 11 := rfl\n",
        )?;
        fs::write(
            proj.join("Smoke/C.lean"),
            "module\npublic import Smoke.B\npublic theorem useSecMacroC : SEC_VAL = 11 := useSecMacro\n",
        )?;
        run_git(&["add", "-A"])?;
        run_git(&["commit", "-m", "section macro boundary baseline"])?;
        crate::module_builder::build_project_modules_native(
            &mut store,
            &proj,
            &["Smoke.C".to_string()],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        fs::write(proj.join("Smoke/A.lean"), a_sec_macro_v2)?;
        let rep_sec_macro = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_sec_macro.edit_class, "public_signature_edit");
        assert!(
            rep_sec_macro.public_signature_changed,
            "moving unnamed `section ... end` before exported `macro` must mark `public_signature_changed = true`"
        );
        assert_eq!(
            rep_sec_macro.transitive_dependents,
            vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
        );
        assert!(rep_sec_macro.pruned_dependents.is_empty());
        let err_sec_macro_recheck = lake_recheck_dependents_with_store(
            Some(&store),
            &canon_proj,
            &["Smoke/A.lean".to_string()],
            Some("HEAD"),
            false,
        );
        assert!(
            err_sec_macro_recheck.is_err(),
            "downstream consumer Smoke.B (`SEC_VAL = 11`) must be rechecked and fail when unnamed `end` moves before `macro \"SEC_VAL\"`"
        );

        // Editing or renaming a trailing private `section ... end` containing private theorems
        // after all public declarations must classify as `private_module_edit`
        // (`public_signature_changed = false`), prune downstream dependents `Smoke.B` and `Smoke.C`
        // in `compute_impact_report`, and cut off Stage-2 native recheck after `Smoke.A` (since
        // `.ir`/`.ir.sig` and `dumpPublicSignatureJson` stay unchanged).
        let a_trail_sec_v1 =
            "module\npublic def apiStable : Nat := 7\nsection Priv1\nvariable (k : Nat)\nprivate theorem p : k = k := rfl\nend Priv1\n";
        let a_trail_sec_v2 =
            "module\npublic def apiStable : Nat := 7\nsection Priv2\nvariable (b : Bool)\nprivate theorem p2 : b = b := rfl\nend Priv2\n";
        fs::write(proj.join("Smoke/A.lean"), a_trail_sec_v1)?;
        fs::write(
            proj.join("Smoke/B.lean"),
            "module\npublic import Smoke.A\npublic def useStable : Nat := apiStable\n",
        )?;
        fs::write(
            proj.join("Smoke/C.lean"),
            "module\npublic import Smoke.B\npublic def useStableC : Nat := useStable\n",
        )?;
        let _ = fs::remove_file(proj.join("Smoke/Provider1.lean"));
        let _ = fs::remove_file(proj.join("Smoke/Provider2.lean"));
        crate::module_builder::build_project_modules_native(
            &mut store,
            &proj,
            &["Smoke.C".to_string()],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        run_git(&["add", "-A"])?;
        run_git(&["commit", "-m", "trailing private section baseline"])?;
        fs::write(proj.join("Smoke/A.lean"), a_trail_sec_v2)?;
        let rep_trail_sec = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_trail_sec.edit_class, "private_module_edit");
        assert!(
            !rep_trail_sec.public_signature_changed,
            "trailing private `section ... end` edit must NOT mark `public_signature_changed = true`"
        );
        assert!(!rep_trail_sec.meta_signature_changed);
        assert!(rep_trail_sec.transitive_dependents.is_empty());
        assert_eq!(
            rep_trail_sec.pruned_dependents,
            vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
        );
        let (n_trail_sec, _, mods_trail_sec, _) = lake_recheck_dependents_with_store(
            Some(&store),
            &canon_proj,
            &["Smoke/A.lean".to_string()],
            Some("HEAD"),
            false,
        )?;
        assert_eq!(n_trail_sec, 1);
        assert_eq!(mods_trail_sec, vec!["Smoke.A".to_string()]);

        // Also verify compute_impact_report prunes downstream dependents even when the trailing
        // private section contains `private def` items.
        let a_trail_priv_def =
            "module\npublic def apiStable : Nat := 7\nsection Priv3\nvariable (m : Nat)\nprivate def pDef : Nat := m + 1\nend Priv3\n";
        fs::write(proj.join("Smoke/A.lean"), a_trail_priv_def)?;
        let rep_trail_priv_def = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_trail_priv_def.edit_class, "private_module_edit");
        assert!(!rep_trail_priv_def.public_signature_changed);
        assert!(!rep_trail_priv_def.meta_signature_changed);
        assert!(rep_trail_priv_def.transitive_dependents.is_empty());
        assert_eq!(
            rep_trail_priv_def.pruned_dependents,
            vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
        );

        // Placeholder return-type / binder-type / unannotated-binder declarations MUST classify
        // body edits as `public_signature_edit` (NOT `private_module_edit` or `proof_body_only`)
        // and retain downstream dependents (`Smoke.B`, `Smoke.C`), while fully annotated public
        // definitions and theorems preserve `private_module_edit` / `proof_body_only` cutoff.
        for (commit_msg, base_a, edited_a) in [
            (
                "placeholder return type `_` baseline",
                "module\npublic def api : _ := (0 : Nat)\n",
                "module\npublic def api : _ := true\n",
            ),
            (
                "partial placeholder return type `List _` baseline",
                "module\npublic def api : List _ := [0]\n",
                "module\npublic def api : List _ := [true]\n",
            ),
            (
                "named hole return type `?_` baseline",
                "module\npublic def api : ?_ := 0\n",
                "module\npublic def api : ?_ := true\n",
            ),
            (
                "placeholder theorem statement `: _` baseline",
                "module\npublic theorem thm : _ := True.intro\n",
                "module\npublic theorem thm : _ := (rfl : 0 = 0)\n",
            ),
            (
                "placeholder binder `(x : _)` baseline",
                "module\npublic def api (x : _) : Nat := x + 1\n",
                "module\npublic def api (x : _) : Nat := if x then 1 else 0\n",
            ),
            (
                "unannotated binder `(x)` baseline",
                "module\npublic def api (x) : Nat := x + 1\n",
                "module\npublic def api (x) : Nat := if x then 1 else 0\n",
            ),
            (
                "bare binder `x` baseline",
                "module\npublic def api x : Nat := x + 1\n",
                "module\npublic def api x : Nat := if x then 1 else 0\n",
            ),
            (
                "unannotated implicit binder `{x}` baseline",
                "module\npublic def api {x} : Nat := x + 1\n",
                "module\npublic def api {x} : Nat := if x then 1 else 0\n",
            ),
            (
                "placeholder strict-implicit binder `⦃x : _⦄` baseline",
                "module\npublic def api ⦃x : _⦄ : Nat := x + 1\n",
                "module\npublic def api ⦃x : _⦄ : Nat := if x then 1 else 0\n",
            ),
            (
                "strict-implicit binder `⦃x : Nat⦄` without top-level return type baseline",
                "module\npublic def api ⦃x : Nat⦄ := x + 1\n",
                "module\npublic def api ⦃x : Nat⦄ := true\n",
            ),
        ] {
            fs::write(proj.join("Smoke/A.lean"), base_a)?;
            fs::write(
                proj.join("Smoke/B.lean"),
                "module\npublic import Smoke.A\npublic def useB : Nat := 1\n",
            )?;
            fs::write(
                proj.join("Smoke/C.lean"),
                "module\npublic import Smoke.B\npublic def useC : Nat := useB\n",
            )?;
            run_git(&["add", "-A"])?;
            run_git(&["commit", "-m", commit_msg])?;
            fs::write(proj.join("Smoke/A.lean"), edited_a)?;
            let rep_hole = compute_impact_report(
                proj.join("Smoke/A.lean"),
                Some(proj.clone()),
                Some("HEAD".to_string()),
            )?;
            assert_eq!(
                rep_hole.edit_class, "public_signature_edit",
                "{commit_msg}: body edit on placeholder/unannotated-binder decl must be public_signature_edit"
            );
            assert!(
                rep_hole.public_signature_changed,
                "{commit_msg}: public_signature_changed must be true"
            );
            assert_eq!(
                rep_hole.transitive_dependents,
                vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
            );
            assert!(rep_hole.pruned_dependents.is_empty());
        }

        // Fully annotated `public theorem thm (x_1 : Nat) : x_1 = x_1` BEFORE `public def api.{u} (x_1 : _root_.Nat) : Nat`
        // keeps `proof_body_only` (theorem proof edit before public def) and `private_module_edit`
        // (trailing unexposed public def body edit) cutoff intact.
        fs::write(
            proj.join("Smoke/A.lean"),
            "module\npublic theorem thm (x_1 : Nat) : x_1 = x_1 := rfl\npublic def api.{u} (x_1 : _root_.Nat) : Nat := x_1 + 1\n",
        )?;
        run_git(&["add", "-A"])?;
        run_git(&["commit", "-m", "fully annotated thm before def baseline"])?;
        fs::write(
            proj.join("Smoke/A.lean"),
            "module\npublic theorem thm (x_1 : Nat) : x_1 = x_1 := rfl\npublic def api.{u} (x_1 : _root_.Nat) : Nat := 1 + x_1\n",
        )?;
        let rep_annot_def = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_annot_def.edit_class, "private_module_edit");
        assert!(!rep_annot_def.public_signature_changed);
        assert!(rep_annot_def.transitive_dependents.is_empty());
        assert_eq!(
            rep_annot_def.pruned_dependents,
            vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
        );

        fs::write(
            proj.join("Smoke/A.lean"),
            "module\npublic theorem thm (x_1 : Nat) : x_1 = x_1 := Eq.refl x_1\npublic def api.{u} (x_1 : _root_.Nat) : Nat := x_1 + 1\n",
        )?;
        let rep_annot_thm = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_annot_thm.edit_class, "proof_body_only");
        assert!(!rep_annot_thm.public_signature_changed);
        assert!(rep_annot_thm.transitive_dependents.is_empty());
        assert_eq!(
            rep_annot_thm.pruned_dependents,
            vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
        );

        // P2 4481733184 regression: within a `module`, an unexposed `public def flag : Bool := true`
        // is reducible to subsequent declarations inside the same module! Flipping `flag` from `true`
        // to `false` changes `api`'s elaborated type from `Nat` to `Bool`, so `compute_impact_report`
        // MUST classify as `public_signature_edit` (`public_signature_changed == true`) and retain
        // `Smoke.B` and `Smoke.C` (and Stage-2 native recheck must fail on broken `Smoke.B`).
        let a_p2_intra_v1 = "\
module
public def flag : Bool := true
public def api := by
  first
  | have h : flag = true := rfl
    exact (0 : Nat)
  | exact false
";
        let a_p2_intra_v2 = "\
module
public def flag : Bool := false
public def api := by
  first
  | have h : flag = true := rfl
    exact (0 : Nat)
  | exact false
";
        fs::write(proj.join("Smoke/A.lean"), a_p2_intra_v1)?;
        fs::write(
            proj.join("Smoke/B.lean"),
            "module\npublic import Smoke.A\npublic def useB : Nat := api + 1\n",
        )?;
        fs::write(
            proj.join("Smoke/C.lean"),
            "module\npublic import Smoke.B\npublic def useC : Nat := useB\n",
        )?;
        run_git(&["add", "-A"])?;
        run_git(&[
            "commit",
            "-m",
            "intra-module public def reducibility baseline",
        ])?;
        crate::module_builder::build_project_modules_native(
            &mut store,
            &proj,
            &["Smoke.C".to_string()],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        fs::write(proj.join("Smoke/A.lean"), a_p2_intra_v2)?;
        let rep_p2_intra = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_p2_intra.edit_class, "public_signature_edit");
        assert!(
            rep_p2_intra.public_signature_changed,
            "preceding unexposed `public def flag : Bool` edit before `public def api := ...` must mark `public_signature_changed = true`"
        );
        assert!(rep_p2_intra.meta_signature_changed);
        assert_eq!(
            rep_p2_intra.transitive_dependents,
            vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
        );
        assert!(rep_p2_intra.pruned_dependents.is_empty());
        let err_p2_intra_recheck = lake_recheck_dependents_with_store(
            Some(&store),
            &canon_proj,
            &["Smoke/A.lean".to_string()],
            Some("HEAD"),
            false,
        );
        assert!(
            err_p2_intra_recheck.is_err(),
            "downstream consumer Smoke.B (`api + 1`) must be rechecked and fail when `flag` flips `api` from `Nat` to `Bool`"
        );

        for (commit_msg, base_a, edited_a) in [
            (
                "preceding public def type alias baseline",
                "module\npublic def ty : Type := Nat\npublic def useTy (x : ty) : ty := x\n",
                "module\npublic def ty : Type := Bool\npublic def useTy (x : ty) : ty := x\n",
            ),
            (
                "preceding public section def baseline",
                "module\npublic section\ndef flag : Bool := true\ndef api := flag\nend\n",
                "module\npublic section\ndef flag : Bool := false\ndef api := flag\nend\n",
            ),
            (
                "mutual public def sibling baseline",
                "module\nmutual\n  public def a := b\n  public def b : Bool := true\nend\n",
                "module\nmutual\n  public def a := b\n  public def b : Bool := false\nend\n",
            ),
            (
                "preceding public def before exported notation baseline",
                "module\npublic def flag : Bool := true\nnotation \"PUB_FLAG\" => flag\n",
                "module\npublic def flag : Bool := false\nnotation \"PUB_FLAG\" => flag\n",
            ),
        ] {
            fs::write(proj.join("Smoke/A.lean"), base_a)?;
            fs::write(
                proj.join("Smoke/B.lean"),
                "module\npublic import Smoke.A\npublic def useB : Nat := 1\n",
            )?;
            fs::write(
                proj.join("Smoke/C.lean"),
                "module\npublic import Smoke.B\npublic def useC : Nat := useB\n",
            )?;
            run_git(&["add", "-A"])?;
            run_git(&["commit", "-m", commit_msg])?;
            fs::write(proj.join("Smoke/A.lean"), edited_a)?;
            let rep_sub = compute_impact_report(
                proj.join("Smoke/A.lean"),
                Some(proj.clone()),
                Some("HEAD".to_string()),
            )?;
            assert_eq!(
                rep_sub.edit_class, "public_signature_edit",
                "{commit_msg}: preceding public def body edit must be public_signature_edit"
            );
            assert!(rep_sub.public_signature_changed);
            assert_eq!(
                rep_sub.transitive_dependents,
                vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
            );
            assert!(rep_sub.pruned_dependents.is_empty());
        }

        // Preceding unexposed `public def` edit followed ONLY by `public meta def` classifies as
        // `meta_only_module_edit`, retaining `Smoke.M` (`meta import Smoke.A`) while pruning
        // ordinary importers `Smoke.B` and `Smoke.C`!
        fs::write(
            proj.join("Smoke/A.lean"),
            "module\npublic def flag : Bool := true\npublic meta def metaApi : Bool := flag\n",
        )?;
        fs::write(
            proj.join("Smoke/B.lean"),
            "module\npublic import Smoke.A\npublic def useB : Bool := flag\n",
        )?;
        fs::write(
            proj.join("Smoke/C.lean"),
            "module\npublic import Smoke.B\npublic def useC : Bool := useB\n",
        )?;
        fs::write(
            proj.join("Smoke/M.lean"),
            "module\nmeta import Smoke.A\nmeta def useMeta : Bool := metaApi\n",
        )?;
        run_git(&["add", "-A"])?;
        run_git(&[
            "commit",
            "-m",
            "preceding public def before public meta def baseline",
        ])?;
        fs::write(
            proj.join("Smoke/A.lean"),
            "module\npublic def flag : Bool := false\npublic meta def metaApi : Bool := flag\n",
        )?;
        let rep_pub_before_meta = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(rep_pub_before_meta.edit_class, "meta_only_module_edit");
        assert!(!rep_pub_before_meta.public_signature_changed);
        assert!(rep_pub_before_meta.meta_signature_changed);
        assert_eq!(
            rep_pub_before_meta.transitive_dependents,
            vec!["Smoke.M".to_string()]
        );
        assert_eq!(
            rep_pub_before_meta.pruned_dependents,
            vec!["Smoke.B".to_string(), "Smoke.C".to_string()]
        );

        let _ = fs::remove_dir_all(&tmp_dir);
        Ok(())
    }

    #[test]
    fn test_speed4_cutoff_shielded_fails_closed_on_stale_non_cutoff_dependencies() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_speed4_cutoff_non_cutoff_deps_{}_{}",
            std::process::id(),
            pack::next_tmp_id()
        ));
        let proj = tmp_dir.join("proj");
        let dep_dir = proj.join(".lake/packages/dep_pkg");
        let pb_pkg = tmp_dir.join("pb_pkg");
        let cache = tmp_dir.join("cache");
        fs::create_dir_all(proj.join("Smoke"))?;
        fs::create_dir_all(dep_dir.join("DepPkg"))?;
        fs::create_dir_all(pb_pkg.join("Prebuilt"))?;
        fs::create_dir_all(&cache)?;

        let tc = "leanprover/lean4:v4.36.0\n";
        fs::write(proj.join("lean-toolchain"), tc)?;
        fs::write(dep_dir.join("lean-toolchain"), tc)?;
        fs::write(pb_pkg.join("lean-toolchain"), tc)?;

        fs::write(
            pb_pkg.join("lakefile.toml"),
            "name = \"pb_pkg\"\ndefaultTargets = [\"Prebuilt\"]\n[[lean_lib]]\nname = \"Prebuilt\"\nglobs = [\"Prebuilt.+\"]\n",
        )?;
        let pb_v1 = "module\n@[expose] public def pbVal : Nat := 100\n";
        let pb_v2 = "module\n@[expose] public def pbVal : Nat := 200\n";
        fs::write(pb_pkg.join("Prebuilt/Ext.lean"), pb_v1)?;

        let mut store = TurboStore::open(Some(&cache))?;
        crate::module_builder::build_project_modules_native(
            &mut store,
            &pb_pkg,
            &["Prebuilt.Ext".to_string()],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        let pb_lib_dir = pb_pkg
            .join(".lake/build/lib/lean")
            .canonicalize()
            .unwrap_or_else(|_| pb_pkg.join(".lake/build/lib/lean"));

        struct LeanPathEnvGuard(Option<std::ffi::OsString>);
        impl Drop for LeanPathEnvGuard {
            fn drop(&mut self) {
                match &self.0 {
                    Some(v) => std::env::set_var("LEAN_PATH", v),
                    None => std::env::remove_var("LEAN_PATH"),
                }
            }
        }
        let _lp_guard = LeanPathEnvGuard(std::env::var_os("LEAN_PATH"));
        std::env::set_var("LEAN_PATH", &pb_lib_dir);

        fs::write(
            dep_dir.join("lakefile.toml"),
            "name = \"dep_pkg\"\n[[lean_lib]]\nname = \"DepPkg\"\nroots = [\"DepPkg.Base\"]\n",
        )?;
        let dep_v1 = "module\n@[expose] public def depVal : Nat := 10\n";
        let dep_v2 = "module\n@[expose] public def depVal : Nat := 20\n";
        fs::write(dep_dir.join("DepPkg/Base.lean"), dep_v1)?;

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
  "name": "cutoff_pin_smoke",
  "lakeDir": ".lake",
  "fixedToolchain": false
}"#;
        fs::write(proj.join("lake-manifest.json"), manifest_json)?;
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"cutoff_pin_smoke\"\ndefaultTargets = [\"Smoke\"]\n[[lean_lib]]\nname = \"Smoke\"\nroots = [\"Smoke.A\", \"Smoke.U\", \"Smoke.B\", \"Smoke.C\"]\n",
        )?;

        let a_base = "module\n@[expose] public def pubA : Nat := 1\npublic theorem a_thm (n : Nat) : n + 0 = n := by\n  exact Nat.add_zero n\n";
        let a_priv_v1 = "module\n@[expose] public def pubA : Nat := 1\npublic theorem a_thm (n : Nat) : n + 0 = n := by\n  have _h1 : 1 + 1 = 2 := rfl\n  exact Nat.add_zero n\nprivate theorem extra_priv_1 : 2 + 2 = 4 := rfl\n";
        let a_priv_v2 = "module\n@[expose] public def pubA : Nat := 1\npublic theorem a_thm (n : Nat) : n + 0 = n := by\n  have _h2 : 3 + 3 = 6 := rfl\n  exact Nat.add_zero n\nprivate theorem extra_priv_2 : 4 + 4 = 8 := rfl\n";
        let a_priv_v3 = "module\n@[expose] public def pubA : Nat := 1\npublic theorem a_thm (n : Nat) : n + 0 = n := by\n  have _h3 : 5 + 5 = 10 := rfl\n  exact Nat.add_zero n\nprivate theorem extra_priv_3 : 6 + 6 = 12 := rfl\n";
        let a_priv_v4 = "module\n@[expose] public def pubA : Nat := 1\npublic theorem a_thm (n : Nat) : n + 0 = n := by\n  have _h4 : 7 + 7 = 14 := rfl\n  exact Nat.add_zero n\nprivate theorem extra_priv_4 : 8 + 8 = 16 := rfl\n";
        let a_priv_v5 = "module\n@[expose] public def pubA : Nat := 1\npublic theorem a_thm (n : Nat) : n + 0 = n := by\n  have _h5 : 9 + 9 = 18 := rfl\n  exact Nat.add_zero n\nprivate theorem extra_priv_5 : 10 + 10 = 20 := rfl\n";

        let u_v1 = "module\n@[expose] public def uVal : Nat := 5\n";
        let u_v2 = "module\n@[expose] public def uVal : Nat := 6\n";
        let b_src = "module\npublic import Smoke.A\npublic import Smoke.U\npublic import DepPkg.Base\npublic import Prebuilt.Ext\n@[expose] public def bVal : Nat := pubA + uVal + depVal + pbVal\n";
        let c_src = "module\npublic import Smoke.B\n@[expose] public def cVal : Nat := bVal + 1\n";
        let s_ok = "module\nimport Smoke.B\nimport Smoke.U\ntheorem s_thm : bVal = 116 := rfl\n";

        fs::write(proj.join("Smoke/A.lean"), a_base)?;
        fs::write(proj.join("Smoke/U.lean"), u_v1)?;
        fs::write(proj.join("Smoke/B.lean"), b_src)?;
        fs::write(proj.join("Smoke/C.lean"), c_src)?;
        fs::write(proj.join("Smoke/StandaloneCheck.lean"), s_ok)?;

        crate::module_builder::build_project_modules_native(
            &mut store,
            &proj,
            &["Smoke.C".to_string()],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        let canon_proj = proj.canonicalize().unwrap_or_else(|_| proj.clone());

        fs::write(proj.join("Smoke/A.lean"), a_priv_v1)?;
        let (n_clean, _, mods_clean, _) = lake_recheck_dependents_with_store(
            Some(&store),
            &canon_proj,
            &["Smoke/A.lean".to_string()],
            None,
            false,
        )?;
        assert_eq!(n_clean, 1);
        assert_eq!(mods_clean, vec!["Smoke.A".to_string()]);

        fs::write(proj.join("Smoke/U.lean"), u_v2)?;
        crate::module_builder::build_project_modules_native(
            &mut store,
            &proj,
            &["Smoke.U".to_string()],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        fs::write(
            proj.join("Smoke/StandaloneCheck.lean"),
            "module\nimport Smoke.B\nimport Smoke.U\ntheorem s_thm : bVal = 117 := rfl\n",
        )?;
        fs::write(proj.join("Smoke/A.lean"), a_priv_v2)?;
        let (n_stale_local, _, mut mods_stale_local, _) = lake_recheck_dependents_with_store(
            Some(&store),
            &canon_proj,
            &["Smoke/A.lean".to_string()],
            None,
            false,
        )?;
        mods_stale_local.sort();
        assert_eq!(
            mods_stale_local,
            vec![
                "Smoke.A".to_string(),
                "Smoke.B".to_string(),
                "Smoke.C".to_string()
            ]
        );
        assert_eq!(n_stale_local, 4);
        assert!(load_verified_project_manifest(&canon_proj)
            .is_some_and(|m| m.modules.contains_key("Smoke/B.lean")
                && m.modules.contains_key("Smoke/C.lean")));

        fs::write(dep_dir.join("DepPkg/Base.lean"), dep_v2)?;
        crate::module_builder::build_project_modules_native(
            &mut store,
            &dep_dir,
            &["DepPkg.Base".to_string()],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        fs::write(
            proj.join("Smoke/StandaloneCheck.lean"),
            "module\nimport Smoke.B\nimport Smoke.U\ntheorem s_thm : bVal = 127 := rfl\n",
        )?;
        fs::write(proj.join("Smoke/A.lean"), a_priv_v3)?;
        let (n_stale_dep_pkg, _, mut mods_stale_dep_pkg, _) = lake_recheck_dependents_with_store(
            Some(&store),
            &canon_proj,
            &["Smoke/A.lean".to_string()],
            None,
            false,
        )?;
        mods_stale_dep_pkg.sort();
        assert_eq!(
            mods_stale_dep_pkg,
            vec![
                "Smoke.A".to_string(),
                "Smoke.B".to_string(),
                "Smoke.C".to_string()
            ]
        );
        assert_eq!(n_stale_dep_pkg, 4);

        fs::write(pb_pkg.join("Prebuilt/Ext.lean"), pb_v2)?;
        crate::module_builder::build_project_modules_native(
            &mut store,
            &pb_pkg,
            &["Prebuilt.Ext".to_string()],
            "trusted",
            1,
            false,
            true,
            None,
        )?;
        fs::write(
            proj.join("Smoke/StandaloneCheck.lean"),
            "module\nimport Smoke.B\nimport Smoke.U\ntheorem s_thm : bVal = 227 := rfl\n",
        )?;
        fs::write(proj.join("Smoke/A.lean"), a_priv_v4)?;
        let (n_stale_prebuilt, _, mut mods_stale_prebuilt, _) = lake_recheck_dependents_with_store(
            Some(&store),
            &canon_proj,
            &["Smoke/A.lean".to_string()],
            None,
            false,
        )?;
        mods_stale_prebuilt.sort();
        assert_eq!(
            mods_stale_prebuilt,
            vec![
                "Smoke.A".to_string(),
                "Smoke.B".to_string(),
                "Smoke.C".to_string()
            ]
        );
        assert_eq!(n_stale_prebuilt, 4);

        let manifest_path = verified_sources_manifest_path(&canon_proj);
        fs::remove_file(&manifest_path)?;
        fs::remove_file(canon_proj.join(".lake/build/lib/lean/Smoke/U.olean"))?;
        fs::write(
            proj.join("Smoke/StandaloneCheck.lean"),
            "module\nimport Smoke.A\nimport Smoke.U\ntheorem s_thm : pubA + uVal = 7 := rfl\n",
        )?;
        fs::write(proj.join("Smoke/A.lean"), a_priv_v5)?;
        let (n_lake_only_stale, _, mut mods_lake_only_stale, _) =
            lake_recheck_dependents_with_store(
                Some(&store),
                &canon_proj,
                &["Smoke/A.lean".to_string()],
                None,
                false,
            )?;
        mods_lake_only_stale.sort();
        assert_eq!(
            mods_lake_only_stale,
            vec![
                "Smoke.A".to_string(),
                "Smoke.B".to_string(),
                "Smoke.C".to_string()
            ]
        );
        assert_eq!(n_lake_only_stale, 4);
        assert!(canon_proj
            .join(".lake/build/lib/lean/Smoke/U.olean")
            .is_file());

        fs::write(
            proj.join("Smoke/B.lean"),
            "module\npublic import Smoke.A\npublic import Smoke.U\npublic import DepPkg.Base\n@[expose] public def bVal : Nat := pubA + uVal + depVal\n",
        )?;
        fs::write(
            proj.join("Smoke/StandaloneCheck.lean"),
            "module\nimport Smoke.B\nimport Smoke.U\ntheorem s_thm : bVal = 27 := rfl\n",
        )?;
        crate::module_builder::build_project_modules_native(
            &mut store,
            &proj,
            &["Smoke.C".to_string()],
            "untrusted",
            1,
            false,
            true,
            None,
        )?;
        let closure_strict =
            compute_project_dependent_closure(&canon_proj, &["Smoke/A.lean".to_string()], true)?;
        let dag_strict = closure_strict.dag.as_ref().unwrap();
        let baselines_strict = capture_pre_rebuild_module_baselines(
            &store.root,
            &closure_strict.cfg,
            dag_strict,
            &closure_strict.edited_dag_modules,
            None,
            false,
        )
        .unwrap();
        let (pre_raw_strict, pre_man_strict) = load_pre_rebuild_root_manifest(&canon_proj);
        let mut verdicts_strict = HashMap::new();
        verdicts_strict.insert(
            "Smoke.A".to_string(),
            ModuleCutoffVerdict {
                cuts_off_public: true,
                cuts_off_meta: true,
            },
        );
        let edited_standalone_empty = std::collections::BTreeSet::new();
        let (rechecked_strict_clean, _, standalone_strict_clean, memo_strict_clean) =
            compute_stage2_dependent_closure_after_cutoff(
                &canon_proj,
                &closure_strict,
                dag_strict,
                &edited_standalone_empty,
                &baselines_strict,
                &verdicts_strict,
                &pre_raw_strict,
                pre_man_strict.as_ref(),
                Some(&store),
            )?;
        assert_eq!(rechecked_strict_clean, vec!["Smoke.A".to_string()]);
        assert!(standalone_strict_clean.is_empty());
        assert_eq!(memo_strict_clean.get("Smoke.B"), Some(&true));

        let mut tampered_man = pre_man_strict.clone().unwrap();
        if let Some(ent_b) = tampered_man.modules.get_mut("Smoke/B.lean") {
            ent_b.import_olean_digests.insert(
                "Smoke.U".to_string(),
                "0000000000000000000000000000000000000000000000000000000000000000".to_string(),
            );
            ent_b.import_export_digests.insert(
                "Smoke.U".to_string(),
                "0000000000000000000000000000000000000000000000000000000000000000".to_string(),
            );
            ent_b.import_meta_digests.insert(
                "Smoke.U".to_string(),
                "0000000000000000000000000000000000000000000000000000000000000000".to_string(),
            );
        }
        let (mut rechecked_strict_tampered, _, standalone_strict_tampered, memo_strict_tampered) =
            compute_stage2_dependent_closure_after_cutoff(
                &canon_proj,
                &closure_strict,
                dag_strict,
                &edited_standalone_empty,
                &baselines_strict,
                &verdicts_strict,
                &pre_raw_strict,
                Some(&tampered_man),
                Some(&store),
            )?;
        rechecked_strict_tampered.sort();
        assert_eq!(
            rechecked_strict_tampered,
            vec![
                "Smoke.A".to_string(),
                "Smoke.B".to_string(),
                "Smoke.C".to_string()
            ]
        );
        assert_eq!(memo_strict_tampered.get("Smoke.B"), Some(&false));
        assert_eq!(standalone_strict_tampered.len(), 1);

        let mut tampered_man_standalone = pre_man_strict.clone().unwrap();
        fs::write(
            proj.join("Smoke/StandaloneCheck.lean"),
            "module\nimport Smoke.A\nimport Smoke.U\ntheorem s_thm : pubA + uVal = 7 := rfl\n",
        )?;
        let closure_strict_sa =
            compute_project_dependent_closure(&canon_proj, &["Smoke/A.lean".to_string()], true)?;
        let dag_strict_sa = closure_strict_sa.dag.as_ref().unwrap();
        let (rechecked_sa_clean, _, standalone_sa_clean, _) =
            compute_stage2_dependent_closure_after_cutoff(
                &canon_proj,
                &closure_strict_sa,
                dag_strict_sa,
                &edited_standalone_empty,
                &baselines_strict,
                &verdicts_strict,
                &pre_raw_strict,
                Some(&tampered_man_standalone),
                Some(&store),
            )?;
        assert_eq!(rechecked_sa_clean, vec!["Smoke.A".to_string()]);
        assert!(standalone_sa_clean.is_empty());

        tampered_man_standalone.modules.remove("Smoke/U.lean");
        let (_, _, standalone_sa_u_unverified, _) = compute_stage2_dependent_closure_after_cutoff(
            &canon_proj,
            &closure_strict_sa,
            dag_strict_sa,
            &edited_standalone_empty,
            &baselines_strict,
            &verdicts_strict,
            &pre_raw_strict,
            Some(&tampered_man_standalone),
            Some(&store),
        )?;
        assert_eq!(standalone_sa_u_unverified.len(), 1);

        let (mut rechecked_strict_no_man, _, _, memo_strict_no_man) =
            compute_stage2_dependent_closure_after_cutoff(
                &canon_proj,
                &closure_strict,
                dag_strict,
                &edited_standalone_empty,
                &baselines_strict,
                &verdicts_strict,
                &None,
                None,
                Some(&store),
            )?;
        rechecked_strict_no_man.sort();
        assert_eq!(
            rechecked_strict_no_man,
            vec![
                "Smoke.A".to_string(),
                "Smoke.B".to_string(),
                "Smoke.C".to_string()
            ]
        );
        assert_eq!(memo_strict_no_man.get("Smoke.B"), Some(&false));

        let canon_dep = dep_dir.canonicalize().unwrap_or_else(|_| dep_dir.clone());
        fs::remove_file(verified_sources_manifest_path(&canon_dep))?;
        let (mut rechecked_strict_dep_unverified, _, _, memo_strict_dep_unverified) =
            compute_stage2_dependent_closure_after_cutoff(
                &canon_proj,
                &closure_strict,
                dag_strict,
                &edited_standalone_empty,
                &baselines_strict,
                &verdicts_strict,
                &pre_raw_strict,
                pre_man_strict.as_ref(),
                Some(&store),
            )?;
        rechecked_strict_dep_unverified.sort();
        assert_eq!(
            rechecked_strict_dep_unverified,
            vec![
                "Smoke.A".to_string(),
                "Smoke.B".to_string(),
                "Smoke.C".to_string()
            ]
        );
        assert_eq!(memo_strict_dep_unverified.get("Smoke.B"), Some(&false));

        let _ = fs::remove_dir_all(&tmp_dir);
        Ok(())
    }

    #[test]
    fn test_speed4_impact_report_fails_closed_on_invalid_config_dag_and_rev() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_speed4_impact_fail_closed_{}_{}",
            std::process::id(),
            pack::next_tmp_id()
        ));
        let proj = tmp_dir.join("proj");
        let solo_dir = tmp_dir.join("solo");
        fs::create_dir_all(proj.join("Smoke"))?;
        fs::create_dir_all(&solo_dir)?;

        let tc = include_str!("../../../../lean/lean-toolchain");
        fs::write(proj.join("lean-toolchain"), tc)?;
        let valid_lakefile =
            "name = \"smoke\"\n[[lean_lib]]\nname = \"Smoke\"\nglobs = [\"Smoke.+\"]\n";
        fs::write(proj.join("lakefile.toml"), valid_lakefile)?;
        fs::write(
            proj.join("Smoke/A.lean"),
            "module\npublic theorem a_thm : 1 + 1 = 2 := rfl\n",
        )?;
        fs::write(
            proj.join("Smoke/B.lean"),
            "module\npublic import Smoke.A\npublic theorem b_thm : 1 + 1 = 2 := a_thm\n",
        )?;

        let Some(git_bin) = crate::trusted_tools::discover_or_skip_trusted_git_for_test(&proj)?
        else {
            let _ = fs::remove_dir_all(&tmp_dir);
            return Ok(());
        };
        let _git_env = std::env::var_os("TURBO_LEAN_GIT")
            .is_none()
            .then(|| EnvGuard::set("TURBO_LEAN_GIT", &git_bin));
        let run_git = |args: &[&str]| -> Result<()> {
            let st = Command::new(&git_bin)
                .current_dir(&proj)
                .args(args)
                .env("GIT_AUTHOR_NAME", "Test")
                .env("GIT_AUTHOR_EMAIL", "test@example.com")
                .env("GIT_COMMITTER_NAME", "Test")
                .env("GIT_COMMITTER_EMAIL", "test@example.com")
                .status()?;
            anyhow::ensure!(st.success(), "git {:?} failed", args);
            Ok(())
        };
        run_git(&["init", "-q"])?;
        run_git(&["add", "."])?;
        run_git(&["commit", "-qm", "init"])?;

        // 0. Sanity: valid project succeeds and reports `Smoke.B` as dependent;
        //    newly added untracked file at valid `HEAD` and valid explicit `--rev HEAD` succeeds as unbaselined;
        //    non-Lake standalone file succeeds.
        let ok_rep = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(ok_rep.direct_dependents, vec!["Smoke.B".to_string()]);

        let new_file = proj.join("Smoke/NewMod.lean");
        fs::write(&new_file, "module\npublic def newVal : Nat := 42\n")?;
        let new_rep_default = compute_impact_report(new_file.clone(), Some(proj.clone()), None)?;
        assert_eq!(new_rep_default.edit_class, "unbaselined_module");
        assert_eq!(new_rep_default.module_name.as_deref(), Some("Smoke.NewMod"));
        let new_rep_explicit = compute_impact_report(
            new_file.clone(),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )?;
        assert_eq!(new_rep_explicit.edit_class, "unbaselined_module");
        fs::remove_file(&new_file)?;

        let solo_file = solo_dir.join("Solo.lean");
        fs::write(&solo_file, "module\npublic def soloVal : Nat := 7\n")?;
        let solo_rep = compute_impact_report(solo_file.clone(), None, None)?;
        assert_eq!(solo_rep.edit_class, "unbaselined_module");
        assert!(solo_rep.module_name.is_none());

        // 1. Corrupt `lake-manifest.json` must fail closed (`Err`), never silently return empty dependents.
        fs::write(proj.join("lake-manifest.json"), "{ invalid json ")?;
        let err_manifest = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )
        .expect_err("corrupt lake-manifest.json must fail closed");
        assert!(
            format!("{err_manifest:#}").contains("lake-manifest.json"),
            "unexpected manifest error: {err_manifest:#}"
        );
        fs::remove_file(proj.join("lake-manifest.json"))?;

        // 2. Corrupt `lakefile.toml` must fail closed (`Err`).
        fs::write(proj.join("lakefile.toml"), "name = [unterminated\n")?;
        let err_lakefile = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )
        .expect_err("corrupt lakefile.toml must fail closed");
        assert!(
            format!("{err_lakefile:#}").contains("lakefile.toml"),
            "unexpected lakefile error: {err_lakefile:#}"
        );
        fs::write(proj.join("lakefile.toml"), valid_lakefile)?;

        // 3. Missing toolchain with `TURBO_LEAN_STRICT_TOOLCHAIN=1` must fail closed (`Err`).
        struct StrictToolchainGuard(Option<std::ffi::OsString>);
        impl Drop for StrictToolchainGuard {
            fn drop(&mut self) {
                match &self.0 {
                    Some(v) => std::env::set_var("TURBO_LEAN_STRICT_TOOLCHAIN", v),
                    None => std::env::remove_var("TURBO_LEAN_STRICT_TOOLCHAIN"),
                }
            }
        }
        let _strict_tc_guard =
            StrictToolchainGuard(std::env::var_os("TURBO_LEAN_STRICT_TOOLCHAIN"));
        std::env::set_var("TURBO_LEAN_STRICT_TOOLCHAIN", "1");
        fs::write(
            proj.join("lean-toolchain"),
            "leanprover/lean4:v4.99.0-nonexistent-impact-test\n",
        )?;
        let err_tc = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )
        .expect_err("strict missing toolchain must fail closed");
        assert!(
            format!("{err_tc:#}").contains("fail-closed toolchain gate"),
            "unexpected strict toolchain error: {err_tc:#}"
        );
        drop(_strict_tc_guard);
        fs::write(proj.join("lean-toolchain"), tc)?;

        // 4. DAG construction errors (missing imported module & import cycle) must fail closed (`Err`).
        fs::write(
            proj.join("Smoke/B.lean"),
            "module\npublic import Smoke.A\nimport Smoke.DoesNotExistAnywhere\npublic theorem b_thm : 1 + 1 = 2 := a_thm\n",
        )?;
        let err_missing_imp = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )
        .expect_err("missing DAG import must fail closed");
        assert!(
            format!("{err_missing_imp:#}").contains("DoesNotExistAnywhere"),
            "unexpected missing import error: {err_missing_imp:#}"
        );

        fs::write(
            proj.join("Smoke/A.lean"),
            "module\nimport Smoke.B\npublic theorem a_thm : 1 + 1 = 2 := rfl\n",
        )?;
        fs::write(
            proj.join("Smoke/B.lean"),
            "module\nimport Smoke.A\npublic theorem b_thm : 1 + 1 = 2 := rfl\n",
        )?;
        let err_cycle = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )
        .expect_err("DAG import cycle must fail closed");
        assert!(
            format!("{err_cycle:#}").contains("cycle"),
            "unexpected cycle error: {err_cycle:#}"
        );
        fs::write(
            proj.join("Smoke/A.lean"),
            "module\npublic theorem a_thm : 1 + 1 = 2 := rfl\n",
        )?;
        fs::write(
            proj.join("Smoke/B.lean"),
            "module\npublic import Smoke.A\npublic theorem b_thm : 1 + 1 = 2 := a_thm\n",
        )?;

        // 5. Invalid standalone module header in project must fail closed (`Err`).
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"smoke\"\n[[lean_lib]]\nname = \"Smoke\"\nroots = [\"Smoke.A\", \"Smoke.B\"]\n",
        )?;
        let bad_standalone = proj.join("StandaloneBad.lean");
        fs::write(&bad_standalone, "public import Smoke.A\n")?;
        let err_standalone = compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("HEAD".to_string()),
        )
        .expect_err("invalid standalone header must fail closed");
        assert!(
            format!("{err_standalone:#}").contains("StandaloneBad.lean"),
            "unexpected standalone error: {err_standalone:#}"
        );
        fs::remove_file(&bad_standalone)?;
        fs::write(proj.join("lakefile.toml"), valid_lakefile)?;

        // 6. Invalid explicit `--rev` (nonexistent ref, flag-like ref, or outside a git repo) must fail closed (`Err`).
        compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("refs/heads/definitely-does-not-exist-impact".to_string()),
        )
        .expect_err("nonexistent explicit --rev must fail closed");
        compute_impact_report(
            proj.join("Smoke/A.lean"),
            Some(proj.clone()),
            Some("--invalid-flag-rev".to_string()),
        )
        .expect_err("flag-like explicit --rev must fail closed");
        compute_impact_report(solo_file, None, Some("HEAD".to_string()))
            .expect_err("explicit --rev outside git repo must fail closed");
        let _ = fs::remove_dir_all(&tmp_dir);
        Ok(())
    }

    #[test]
    fn test_worktree_auto_link_disabled_invalidates_negative_memo_when_toml_created() -> Result<()>
    {
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_wt_neg_memo_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap_or_default()
                .as_nanos()
        ));
        let proj = tmp_dir.join("sub/proj");
        fs::create_dir_all(&proj)?;
        assert!(
            !worktree_auto_link_disabled(&proj),
            "default without turbo-lean.toml must allow worktree auto-link"
        );
        fs::write(
            tmp_dir.join("turbo-lean.toml"),
            "[worktree]\nauto_link = false\n",
        )?;
        assert!(
            worktree_auto_link_disabled(&proj),
            "creating ancestor turbo-lean.toml within same memo window must invalidate negative lookup"
        );
        fs::write(
            tmp_dir.join("turbo-lean.toml"),
            "[worktree]\nauto_link = true\n",
        )?;
        assert!(
            !worktree_auto_link_disabled(&proj),
            "updating ancestor turbo-lean.toml to auto_link = true must re-enable auto-link"
        );
        fs::write(
            tmp_dir.join("sub/turbo-lean.toml"),
            "[worktree]\nauto_link = false\n",
        )?;
        assert!(
            worktree_auto_link_disabled(&proj),
            "creating closer intermediate sub/turbo-lean.toml must override outer turbo-lean.toml within same memo window"
        );
        let _ = fs::remove_file(tmp_dir.join("sub/turbo-lean.toml"));
        assert!(
            !worktree_auto_link_disabled(&proj),
            "removing closer sub/turbo-lean.toml must fall back to outer turbo-lean.toml immediately"
        );
        let _ = fs::remove_dir_all(&tmp_dir);
        Ok(())
    }

    #[test]
    fn test_ensure_project_imports_fresh_accepts_git_pinned_implemented_by_and_custom_target_dep(
    ) -> Result<()> {
        let dir = std::env::temp_dir().join(format!(
            "tl_fresh_git_pinned_dep_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&dir);
        let proj = dir.join("proj");
        let ext_pkgs = dir.join("shared_pkgs");
        let bat_dir = ext_pkgs.join("batteries");
        let pw_dir = ext_pkgs.join("proofwidgets");
        fs::create_dir_all(proj.join("Verity"))?;
        fs::create_dir_all(proj.join(".lake"))?;
        fs::create_dir_all(bat_dir.join("Batteries"))?;
        fs::create_dir_all(pw_dir.join("ProofWidgets"))?;
        fs::create_dir_all(pw_dir.join("widget/js"))?;

        let tc = std::fs::read_to_string(
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean/lean-toolchain"),
        )?;
        fs::write(proj.join("lean-toolchain"), &tc)?;
        fs::write(bat_dir.join("lean-toolchain"), &tc)?;
        fs::write(pw_dir.join("lean-toolchain"), &tc)?;

        fs::write(bat_dir.join(".gitignore"), "/.lake/\n")?;
        fs::write(
            bat_dir.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage batteries where\n@[default_target]\nlean_lib Batteries where\n",
        )?;
        fs::write(
            bat_dir.join("Batteries/Fast.lean"),
            "unsafe def scanFast (n : Nat) : Nat := n\n@[implemented_by scanFast]\ndef scanSpec (n : Nat) : Nat := n\n@[csimp]\ntheorem scan_eq : @scanSpec = @scanSpec := rfl\n",
        )?;
        fs::write(bat_dir.join("Batteries.lean"), "import Batteries.Fast\n")?;

        fs::write(pw_dir.join(".gitignore"), "/.lake/\n")?;
        fs::write(
            pw_dir.join("widget/js/ofRpcMethod.js"),
            "export default {}\n",
        )?;
        fs::write(
            pw_dir.join("lakefile.lean"),
            "import Lake\nopen Lake DSL System\npackage proofwidgets where\ndef widgetDir : FilePath := \"widget\"\ninput_dir widgetJsAllTs where\n  path := widgetDir / \"js\"\n  filter := .extension <| .mem #[\"ts\", \"tsx\", \"js\"]\ntarget widgetJsAll pkg : Unit := do\n  return .nil\n@[default_target]\nlean_lib ProofWidgets where\n  needs := #[widgetJsAll, widgetJsAllTs]\n",
        )?;
        fs::write(
            pw_dir.join("ProofWidgets/OfRpc.lean"),
            "def rpcJs : String := include_str \"..\" / \"widget\" / \"js\" / \"ofRpcMethod.js\"\n",
        )?;
        fs::write(
            pw_dir.join("ProofWidgets.lean"),
            "import ProofWidgets.OfRpc\n",
        )?;

        let init_commit = |repo: &Path| -> Result<String> {
            assert!(crate::trusted_tools::git(repo)?
                .args(["init", "-q"])
                .arg(repo)
                .status()?
                .success());
            assert!(crate::trusted_tools::git(repo)?
                .arg("-C")
                .arg(repo)
                .args(["add", "."])
                .status()?
                .success());
            assert!(crate::trusted_tools::git(repo)?
                .arg("-C")
                .arg(repo)
                .args([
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
            Ok(String::from_utf8(
                crate::trusted_tools::git(repo)?
                    .arg("-C")
                    .arg(repo)
                    .args(["rev-parse", "HEAD"])
                    .output()?
                    .stdout,
            )?
            .trim()
            .to_string())
        };
        let bat_rev = init_commit(&bat_dir)?;
        let pw_rev = init_commit(&pw_dir)?;

        #[cfg(unix)]
        std::os::unix::fs::symlink(&ext_pkgs, proj.join(".lake/packages"))?;

        fs::write(
            proj.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage verity where\nrequire batteries from \".lake/packages/batteries\"\nrequire proofwidgets from \".lake/packages/proofwidgets\"\n@[default_target]\nlean_lib Verity where\n",
        )?;
        fs::write(
            proj.join("lake-manifest.json"),
            serde_json::to_string_pretty(&serde_json::json!({
                "version": "1.1.0",
                "packagesDir": ".lake/packages",
                "packages": [
                    {
                        "type": "git",
                        "name": "batteries",
                        "rev": bat_rev,
                        "url": "https://example.invalid/batteries",
                        "inherited": false,
                        "configFile": "lakefile.lean"
                    },
                    {
                        "type": "git",
                        "name": "proofwidgets",
                        "rev": pw_rev,
                        "url": "https://example.invalid/proofwidgets",
                        "inherited": false,
                        "configFile": "lakefile.lean"
                    }
                ]
            }))?,
        )?;
        let target_file = proj.join("Verity/Target.lean");
        fs::write(
            &target_file,
            "import Batteries\nimport ProofWidgets\ntheorem ok : scanSpec 3 = 3 := rfl\n",
        )?;
        fs::write(proj.join("Verity.lean"), "import Verity.Target\n")?;

        let canon = fs::canonicalize(&proj)?;
        crate::module_builder::reset_lake_inputs_tag_memo();
        let rebuilt = ensure_project_imports_fresh(
            &canon,
            std::slice::from_ref(&target_file),
            Some(tc.trim()),
            true,
        )?;
        assert!(
            rebuilt >= 1,
            "first call must Lake-build missing dep imports"
        );
        // Second call must hit 0 stale imports without re-invoking Lake!
        let rebuilt2 = ensure_project_imports_fresh(
            &canon,
            std::slice::from_ref(&target_file),
            Some(tc.trim()),
            true,
        )?;
        assert_eq!(
            rebuilt2, 0,
            "Lake-built git-pinned @[implemented_by]/@[csimp] + custom-target-needs deps must verify fresh"
        );
        let mut store = crate::TurboStore::open(Some(&dir.join("store")))?;
        let build_rep = crate::module_builder::build_project_modules_native(
            &mut store,
            &canon,
            &[],
            "trusted",
            2,
            false,
            true,
            None,
        )?;
        assert_eq!(
            build_rep.modules_compiled, 2,
            "turbo-lean build must reuse prebuilt ProofWidgets & Batteries oleans and compile only Verity.Target + Verity"
        );

        crate::zygote::purge_snapshot_dir(&dir);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_s2_lake_build_public_api_surface_pinned() {
        let _ = std::mem::size_of::<crate::lake_build::StandaloneOleanOverlay>();
        let _ = std::mem::size_of::<crate::lake_build::ImpactReport>();
        let _ = std::mem::size_of::<crate::lake_build::OleanInterfaceBatchSession>();
        let _ = std::mem::size_of::<crate::lake_build::ShmCachedFileSplit>();
        let _ = std::mem::size_of::<crate::lake_build::ShmProjectStatSummary>();
        let _ = std::mem::size_of::<crate::StandaloneOleanOverlay>();
        let _ = std::mem::size_of::<crate::ImpactReport>();

        let _ = crate::lake_build::compute_imported_olean_interface_hashes
            as fn(&str, &Path, Option<&str>) -> Vec<String>;
        let _ = crate::lake_build::compute_impact_report
            as fn(PathBuf, Option<PathBuf>, Option<String>) -> Result<ImpactReport>;
        let _ = crate::lake_build::run_impact_command
            as fn(bool, PathBuf, Option<PathBuf>, Option<String>) -> Result<()>;
        let _ = crate::lake_build::dedup_worktree_packages
            as fn(&TurboStore, &Path) -> Result<serde_json::Value>;
        let _ = crate::lake_build::run_build_command
            as fn(&mut TurboStore, bool, Vec<String>, PathBuf, String, i64, bool) -> Result<()>;
        let _ = crate::lake_build::run_hydrate_traces_command as fn(bool, PathBuf) -> Result<()>;
    }

    #[test]
    fn test_p9_freshness_preflight_fails_closed_on_uncovered_project_owned_csimp(
    ) -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        struct RestoreEnv(&'static str, Option<std::ffi::OsString>);
        impl Drop for RestoreEnv {
            fn drop(&mut self) {
                match self.1 {
                    Some(ref v) => std::env::set_var(self.0, v),
                    None => std::env::remove_var(self.0),
                }
            }
        }
        let key = "TURBO_LEAN_ALLOWED_CSIMP";
        let restore = RestoreEnv(key, std::env::var_os(key));

        let dir = std::env::temp_dir().join(format!(
            "tl_p9_fail_closed_{}_{}",
            std::process::id(),
            pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&dir);
        let proj = dir.join("proj");
        fs::create_dir_all(&proj)?;
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"p9-fixture\"\ndefaultTargets = [\"Main\"]\n[[lean_lib]]\nname = \"Main\"\n",
        )?;
        fs::write(
            proj.join("Main.lean"),
            "def slow (n : Nat) : Nat := n + 1\ndef fast (n : Nat) : Nat := n.succ\n@[csimp] theorem slow_eq_fast : @slow = @fast := rfl\n",
        )?;
        let canon = fs::canonicalize(&proj)?;
        let target = canon.join("Main.lean");
        crate::module_builder::reset_lake_inputs_tag_memo();

        // Empty policy: the project-owned `@[csimp]` theorem fails closed before expensive work
        // (before any Lake invocation or olean manifest read), with the actionable fix named.
        std::env::remove_var(key);
        let err = ensure_project_imports_fresh(
            &canon,
            std::slice::from_ref(&target),
            Some("leanprover/lean4:v4.36.0"),
            true,
        )
        .expect_err("uncovered project-owned csimp entry must fail closed before expensive work");
        let msg = format!("{err:#}");
        assert!(
            msg.contains("slow_eq_fast") && msg.contains("[csimp] allow"),
            "actionable error must name the theorem and the fix: {msg}"
        );
        assert!(
            !proj.join(".lake/build").exists(),
            "preflight must decide before any Lake build work"
        );

        // Covered policy: the same gate passes and the no-import gate short-circuits cleanly.
        std::env::set_var(key, "slow_eq_fast");
        crate::module_builder::reset_lake_inputs_tag_memo();
        ensure_project_imports_fresh(
            &canon,
            std::slice::from_ref(&target),
            Some("leanprover/lean4:v4.36.0"),
            true,
        )?;

        // Wildcard policy also covers the owned entry.
        std::env::set_var(key, "*");
        crate::module_builder::reset_lake_inputs_tag_memo();
        ensure_project_imports_fresh(
            &canon,
            std::slice::from_ref(&target),
            Some("leanprover/lean4:v4.36.0"),
            true,
        )?;

        drop(restore);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_p9_preflight_zero_config_autoallows_dependency_package_csimp() -> Result<()> {
        // The CLI-side preflight (`AllDependencyPackages`, `apply_env = true`) must extend the
        // effective allowlist with `@[csimp]` theorems scraped from dependency sources, while a
        // project without dependency csimp leaves the env untouched.
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        struct RestoreEnv(&'static str, Option<std::ffi::OsString>);
        impl Drop for RestoreEnv {
            fn drop(&mut self) {
                match self.1 {
                    Some(ref v) => std::env::set_var(self.0, v),
                    None => std::env::remove_var(self.0),
                }
            }
        }
        let key = "TURBO_LEAN_ALLOWED_CSIMP";
        let restore = RestoreEnv(key, std::env::var_os(key));

        let dir = std::env::temp_dir().join(format!(
            "tl_p9_autoallow_{}_{}",
            std::process::id(),
            pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&dir);
        let proj = dir.join("proj");
        let bat_dir = proj.join(".lake/packages/batteries");
        fs::create_dir_all(bat_dir.join("Batteries"))?;
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(bat_dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"p9-auto\"\ndefaultTargets = [\"Main\"]\n[[lean_lib]]\nname = \"Main\"\n",
        )?;
        fs::write(
            bat_dir.join("lakefile.toml"),
            "name = \"batteries\"\ndefaultTargets = [\"Batteries\"]\n[[lean_lib]]\nname = \"Batteries\"\n",
        )?;
        fs::write(
            bat_dir.join("Batteries/Fast.lean"),
            "@[csimp] theorem scan_eq : @slowSpec = @fastSpec := rfl\n",
        )?;
        fs::write(bat_dir.join("Batteries.lean"), "import Batteries.Fast\n")?;
        // Manual lake-manifest-style dep wiring via symlinked packages dir is what
        // `resolve_project_config` reads; a plain manifest entry suffices here.
        fs::write(
            proj.join("lake-manifest.json"),
            serde_json::to_string(&serde_json::json!({
                "version": "1.1.0",
                "packagesDir": ".lake/packages",
                "packages": [
                    {
                        "type": "path",
                        "name": "batteries",
                        "inherited": false,
                        "configFile": "lakefile.toml"
                    }
                ]
            }))?,
        )?;
        let canon = fs::canonicalize(&proj)?;
        crate::module_builder::reset_lake_inputs_tag_memo();

        std::env::set_var(key, "from_config");
        crate::lake_build::preflight_zero_config_csimp_import_policy(
            &canon,
            crate::lake_build::CsimpPreflightScope::AllDependencyPackages,
            true,
        )?;
        let extended = std::env::var(key).unwrap_or_default();
        assert!(
            extended.contains("scan_eq") && extended.contains("from_config"),
            "preflight must merge configured policy with scraped dependency csimp entries: {extended}"
        );
        let parts: Vec<&str> = extended.split(',').collect();
        assert_eq!(
            parts,
            ["from_config", "scan_eq"],
            "effective allowlist must be sorted and de-duplicated: {extended}"
        );

        // Read-only mode never mutates the env.
        std::env::set_var(key, "from_config");
        crate::lake_build::preflight_zero_config_csimp_import_policy(
            &canon,
            crate::lake_build::CsimpPreflightScope::AllDependencyPackages,
            false,
        )?;
        assert_eq!(
            std::env::var(key).unwrap_or_default(),
            "from_config",
            "apply_env = false must leave the environment untouched"
        );

        drop(restore);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_p9_dep_autoallow_does_not_bypass_nested_or_colliding_project_csimp() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        struct RestoreEnv(&'static str, Option<std::ffi::OsString>);
        impl Drop for RestoreEnv {
            fn drop(&mut self) {
                match self.1 {
                    Some(ref v) => std::env::set_var(self.0, v),
                    None => std::env::remove_var(self.0),
                }
            }
        }
        let key = "TURBO_LEAN_ALLOWED_CSIMP";
        let restore = RestoreEnv(key, std::env::var_os(key));

        let dir = std::env::temp_dir().join(format!(
            "tl_p9_adversarial_{}_{}",
            std::process::id(),
            pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&dir);
        let proj = dir.join("proj");
        let bat_dir = proj.join(".lake/packages/batteries");
        fs::create_dir_all(proj.join("MyProj"))?;
        fs::create_dir_all(bat_dir.join("Batteries"))?;
        fs::create_dir_all(bat_dir.join(".lake/build/ir"))?;
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(bat_dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"p9-adv\"\ndefaultTargets = [\"MyProj\"]\n[[lean_lib]]\nname = \"MyProj\"\n",
        )?;
        fs::write(
            bat_dir.join("lakefile.toml"),
            "name = \"batteries\"\ndefaultTargets = [\"Batteries\"]\n[[lean_lib]]\nname = \"Batteries\"\n",
        )?;
        // Noise inside dependency `.lake/` and root `lakefile.lean` must not be scraped.
        fs::write(
            bat_dir.join(".lake/build/ir/Noise.lean"),
            "@[csimp] theorem should_not_scrape : True = True := rfl\n",
        )?;
        fs::write(
            bat_dir.join("lakefile.lean"),
            "@[csimp] theorem lakefile_noise : True = True := rfl\n",
        )?;
        fs::write(
            bat_dir.join("Batteries/Fast.lean"),
            "namespace List\n@[csimp] theorem scan_eq : @slowSpec = @fastSpec := rfl\n@[csimp] private theorem helper_eq : @a = @b := rfl\nend List\n",
        )?;
        fs::write(bat_dir.join("Batteries.lean"), "import Batteries.Fast\n")?;
        fs::write(
            proj.join("lake-manifest.json"),
            serde_json::to_string(&serde_json::json!({
                "version": "1.1.0",
                "packagesDir": ".lake/packages",
                "packages": [
                    {
                        "type": "path",
                        "name": "batteries",
                        "inherited": false,
                        "configFile": "lakefile.toml"
                    }
                ]
            }))?,
        )?;
        // Nested project-owned files attempting name collision (public & private) and Lean 4.36 modifiers.
        let collide_pub = proj.join("MyProj/CollidePub.lean");
        fs::write(
            &collide_pub,
            "namespace List\n@[csimp] theorem scan_eq : @a = @b := rfl\nend List\n",
        )?;
        let collide_priv = proj.join("MyProj/CollidePriv.lean");
        fs::write(
            &collide_priv,
            "namespace List\n@[csimp] private theorem helper_eq : @a = @b := rfl\nend List\n",
        )?;
        let pub_mod = proj.join("MyProj/PubMod.lean");
        fs::write(
            &pub_mod,
            "@[csimp] public theorem pub_own_eq : @a = @b := rfl\n",
        )?;
        let clean = proj.join("MyProj/Clean.lean");
        fs::write(&clean, "import Batteries.Fast\ntheorem ok : True := trivial\n")?;

        let canon = fs::canonicalize(&proj)?;
        crate::module_builder::reset_lake_inputs_tag_memo();

        // Simulate CLI startup: empty configured policy + AllDependencyPackages auto-allow.
        std::env::remove_var(key);
        crate::lake_build::preflight_zero_config_csimp_import_policy(
            &canon,
            crate::lake_build::CsimpPreflightScope::AllDependencyPackages,
            true,
        )?;
        let exported = std::env::var(key).unwrap_or_default();
        assert_eq!(
            exported, "List.scan_eq,_private.Batteries.Fast.0.List.helper_eq",
            "dep auto-allow must scope private theorems to their declaring module and skip .lake/lakefile.lean: {exported}"
        );

        // 1) Project-owned public theorem colliding with dep's `List.scan_eq` MUST STILL FAIL CLOSED.
        let err_pub = crate::lake_build::preflight_zero_config_csimp_import_policy(
            &canon,
            crate::lake_build::CsimpPreflightScope::Targets(vec![fs::canonicalize(&collide_pub)?]),
            false,
        )
        .expect_err("project-owned csimp colliding with dep theorem name must still fail closed");
        assert!(format!("{err_pub:#}").contains("List.scan_eq"));

        // 2) Project-owned private theorem colliding with dep's `List.helper_eq` MUST STILL FAIL CLOSED.
        let err_priv = crate::lake_build::preflight_zero_config_csimp_import_policy(
            &canon,
            crate::lake_build::CsimpPreflightScope::Targets(vec![fs::canonicalize(&collide_priv)?]),
            false,
        )
        .expect_err("project-owned private csimp colliding with dep private theorem must fail closed");
        assert!(format!("{err_priv:#}").contains("_private.MyProj.CollidePriv.0.List.helper_eq"));

        // 3) Nested project-owned Lean 4.36 `public theorem` MUST FAIL CLOSED.
        let err_mod = crate::lake_build::preflight_zero_config_csimp_import_policy(
            &canon,
            crate::lake_build::CsimpPreflightScope::Targets(vec![fs::canonicalize(&pub_mod)?]),
            false,
        )
        .expect_err("nested project-owned `public theorem` csimp must fail closed");
        assert!(format!("{err_mod:#}").contains("pub_own_eq"));

        // 4) Clean project file importing Batteries.Fast passes zero-config preflight.
        crate::lake_build::preflight_zero_config_csimp_import_policy(
            &canon,
            crate::lake_build::CsimpPreflightScope::Targets(vec![fs::canonicalize(&clean)?]),
            false,
        )?;

        drop(restore);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_ensure_project_imports_fresh_for_check_build_missing_option() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = std::env::temp_dir().join(format!(
            "turbo_check_build_missing_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        fs::create_dir_all(dir.join("P"))?;
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            dir.join("lakefile.toml"),
            "name = \"p\"\n[[lean_lib]]\nname = \"P\"\n",
        )?;
        fs::write(dir.join("P/A.lean"), "def a : Nat := 1\n")?;
        fs::write(
            dir.join("P/B.lean"),
            "import P.A\ntheorem b : a = 1 := rfl\n",
        )?;
        let canon = fs::canonicalize(&dir)?;
        let target = [canon.join("P/B.lean")];
        let a_olean = canon.join(".lake/build/lib/lean/P/A.olean");
        assert!(!a_olean.exists(), "cold fixture starts without P.A.olean");

        // `build_missing = false` skips missing dependency `.olean`s.
        assert_eq!(
            ensure_project_imports_fresh_for_check_with_options(&canon, &target, false, None)?,
            0
        );
        assert!(
            !a_olean.exists(),
            "build_missing=false must not build missing dependency .olean"
        );

        // With Lake config and no worktree opt-out, check computes `build_missing = true`
        // and builds the missing sibling `.olean` via Lake.
        let build_missing = !worktree_auto_link_disabled(&canon) && has_lake_config(&canon);
        assert!(build_missing);
        assert_eq!(
            ensure_project_imports_fresh_for_check_with_options(&canon, &target, build_missing, None)?,
            1
        );
        assert!(
            a_olean.is_file(),
            "build_missing=true must build missing dependency .olean"
        );
        let lake_ok = Command::new("lake")
            .args(["build", "--no-build", "P.A"])
            .current_dir(&canon)
            .output()?;
        assert!(
            lake_ok.status.success(),
            "rebuilt P.A.olean must satisfy lake --no-build: {}",
            String::from_utf8_lossy(&lake_ok.stderr)
        );
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_untrusted_dependent_closure_honors_cli_excludes_only() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let prev_cli = std::env::var_os(crate::splitter::CLI_EXCLUDE_ENV);
        let prev_exc = std::env::var_os(crate::splitter::EXCLUDE_ENV);
        let prev_cfg = std::env::var_os(crate::splitter::EXCLUDE_FROM_CONFIG_ENV);
        let prev_root = std::env::var_os(crate::splitter::EXCLUDE_ROOT_ENV);

        let dir = std::env::temp_dir().join(format!(
            "turbo_lean_untrusted_cli_exclude_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("Verity"))?;
        fs::create_dir_all(dir.join("scripts/.assurance_fixtures/UnionAxiomsFixture"))?;

        let lakefile = r#"import Lake
open Lake DSL

package demo

@[default_target]
lean_lib «Verity» where
  globs := #[.one `Verity.Core]

lean_lib «AssuranceFixtures» where
  srcDir := "scripts/.assurance_fixtures"
  roots := #[`UnionAxiomsFixture.NativeAndAttrs]

@[default_target]
lean_lib «Assurance» where
  srcDir := "scripts"
  roots := #[`UnionAxiomsControls]

lean_exe «audit-controls» where
  srcDir := "scripts"
  root := `AxiomAuditControls

lean_lib «VerityUnionAxioms» where
  srcDir := "scripts"
  roots := #[`VerityUnionAxioms]

lean_lib «PrintAxioms» where
  globs := #[.one `PrintAxioms]
"#;
        fs::write(dir.join("lakefile.lean"), lakefile)?;
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            dir.join("turbo-lean.toml"),
            "[project]\nexclude = [\"scripts\", \"PrintAxioms.lean\"]\n",
        )?;
        fs::write(
            dir.join("Verity/Core.lean"),
            "theorem core_ok : 1 + 1 = 2 := rfl\n",
        )?;
        let native_fixture = "@[extern \"evil_unallowlisted\"] opaque bad : IO Unit\n";
        fs::write(
            dir.join("scripts/.assurance_fixtures/UnionAxiomsFixture/NativeAndAttrs.lean"),
            native_fixture,
        )?;
        fs::write(
            dir.join("scripts/UnionAxiomsControls.lean"),
            "import UnionAxiomsFixture.NativeAndAttrs\ndef ctrl : Nat := 1\n",
        )?;
        fs::write(
            dir.join("scripts/AxiomAuditControls.lean"),
            "def main : IO Unit := pure ()\n",
        )?;
        let union_src = "import Verity.Core\ndef unionOk : Nat := 1\n";
        let print_src =
            "import Verity.Core\nimport UnionAxiomsControls\nimport VerityUnionAxioms\ndef pa : Nat := 1\n";
        fs::write(dir.join("scripts/VerityUnionAxioms.lean"), union_src)?;
        fs::write(dir.join("PrintAxioms.lean"), print_src)?;

        let canon_dir = fs::canonicalize(&dir)?;
        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> Result<()> {
            std::env::set_var(crate::splitter::EXCLUDE_ROOT_ENV, &canon_dir);

            // (a) Operator CLI `--exclude scripts --exclude PrintAxioms.lean` excludes
            //     AssuranceFixtures, Assurance, audit-controls, VerityUnionAxioms, PrintAxioms
            //     from `compute_project_dependent_closure` in untrusted mode.
            std::env::set_var(
                crate::splitter::CLI_EXCLUDE_ENV,
                "scripts,PrintAxioms.lean",
            );
            std::env::remove_var(crate::splitter::EXCLUDE_ENV);
            std::env::remove_var(crate::splitter::EXCLUDE_FROM_CONFIG_ENV);

            let closure_cli = compute_project_dependent_closure(
                &canon_dir,
                &["Verity/Core.lean".to_string()],
                true,
            )?;
            assert_eq!(closure_cli.dag_seeds, vec!["@demo/Verity".to_string()]);
            let dag_cli = closure_cli.dag.as_ref().expect("untrusted DAG built");
            assert!(dag_cli.nodes.contains_key("Verity.Core"));
            for excluded_mod in [
                "UnionAxiomsFixture.NativeAndAttrs",
                "UnionAxiomsControls",
                "AxiomAuditControls",
                "VerityUnionAxioms",
                "PrintAxioms",
            ] {
                assert!(
                    !dag_cli.nodes.contains_key(excluded_mod),
                    "CLI-excluded module `{excluded_mod}` must not enter untrusted closure DAG"
                );
            }

            // Also succeeds when generated CLI-excluded roots (`PrintAxioms.lean`,
            // `scripts/VerityUnionAxioms.lean`) have not been generated yet.
            fs::remove_file(canon_dir.join("PrintAxioms.lean"))?;
            fs::remove_file(canon_dir.join("scripts/VerityUnionAxioms.lean"))?;
            let closure_missing = compute_project_dependent_closure(
                &canon_dir,
                &["Verity/Core.lean".to_string()],
                true,
            )?;
            assert_eq!(closure_missing.dag_seeds, vec!["@demo/Verity".to_string()]);
            fs::write(canon_dir.join("scripts/VerityUnionAxioms.lean"), union_src)?;
            fs::write(canon_dir.join("PrintAxioms.lean"), print_src)?;

            // (b) `turbo-lean.toml` config excludes (`EXCLUDE_ENV` + `EXCLUDE_FROM_CONFIG_ENV=1`)
            //     WITHOUT `CLI_EXCLUDE_ENV` must be IGNORED in untrusted closure seeding so a
            //     malicious PR cannot exclude its own tampered libraries via `turbo-lean.toml`.
            std::env::remove_var(crate::splitter::CLI_EXCLUDE_ENV);
            std::env::set_var(crate::splitter::EXCLUDE_ENV, "scripts,PrintAxioms.lean");
            std::env::set_var(crate::splitter::EXCLUDE_FROM_CONFIG_ENV, "1");

            let closure_cfg_only = compute_project_dependent_closure(
                &canon_dir,
                &["Verity/Core.lean".to_string()],
                true,
            )?;
            for must_seed in [
                "@demo/Verity",
                "@demo/AssuranceFixtures",
                "@demo/Assurance",
                "@demo/VerityUnionAxioms",
                "@demo/PrintAxioms",
                "@demo/«audit-controls»:default",
            ] {
                assert!(
                    closure_cfg_only.dag_seeds.iter().any(|s| s == must_seed),
                    "config-only exclude must NOT drop `{must_seed}` from untrusted dag_seeds: {:?}",
                    closure_cfg_only.dag_seeds
                );
            }
            let dag_cfg_only = closure_cfg_only.dag.as_ref().expect("untrusted DAG built");
            assert!(
                dag_cfg_only
                    .nodes
                    .contains_key("UnionAxiomsFixture.NativeAndAttrs"),
                "config-only exclude must NOT drop UnionAxiomsFixture.NativeAndAttrs from untrusted DAG"
            );

            // (c) Path-traversal (`scripts/../Verity`) and symlink smuggling
            //     (`scripts/link_verity -> ../Verity`) under CLI `--exclude scripts` must fail closed.
            std::env::set_var(crate::splitter::CLI_EXCLUDE_ENV, "scripts");
            let mut traversal_lib = closure_cfg_only.cfg.root_pkg.libs[0].clone();
            traversal_lib.name = "SneakyTraversal".to_string();
            traversal_lib.src_dir = Some(PathBuf::from("scripts/../Verity"));
            traversal_lib.globs = vec![crate::module_builder::GlobSpec::One("Core".to_string())];
            assert!(
                !crate::module_builder::lib_sources_all_excluded_by_cli(
                    &closure_cfg_only.cfg.root_pkg,
                    &traversal_lib
                ),
                "path traversal `scripts/../Verity` must never be excluded by CLI --exclude scripts"
            );
            #[cfg(unix)]
            {
                std::os::unix::fs::symlink(
                    "../Verity",
                    canon_dir.join("scripts/link_verity"),
                )?;
                let mut sym_lib = traversal_lib.clone();
                sym_lib.name = "SneakySymlink".to_string();
                sym_lib.src_dir = Some(PathBuf::from("scripts/link_verity"));
                assert!(
                    !crate::module_builder::lib_sources_all_excluded_by_cli(
                        &closure_cfg_only.cfg.root_pkg,
                        &sym_lib
                    ),
                    "symlinked srcDir `scripts/link_verity -> ../Verity` must fail closed and not be excluded"
                );
                let mut sym_exe = closure_cfg_only.cfg.root_pkg.exes[0].clone();
                sym_exe.src_dir = Some(PathBuf::from("scripts/link_verity"));
                sym_exe.root = "Core".to_string();
                assert!(
                    !crate::module_builder::exe_source_excluded_by_cli(
                        &closure_cfg_only.cfg.root_pkg,
                        &sym_exe
                    ),
                    "symlinked exe srcDir `scripts/link_verity -> ../Verity` must fail closed and not be excluded"
                );
                // Nested symlink inside a `GlobSpec::Submodules` directory must also fail closed.
                fs::create_dir_all(canon_dir.join("scripts/NestedSub"))?;
                std::os::unix::fs::symlink(
                    "../../Verity/Core.lean",
                    canon_dir.join("scripts/NestedSub/Core.lean"),
                )?;
                let mut nested_sym_lib = traversal_lib.clone();
                nested_sym_lib.name = "SneakyNestedSymlink".to_string();
                nested_sym_lib.src_dir = Some(PathBuf::from("scripts"));
                nested_sym_lib.globs = vec![crate::module_builder::GlobSpec::Submodules(
                    "NestedSub".to_string(),
                )];
                assert!(
                    !crate::module_builder::lib_sources_all_excluded_by_cli(
                        &closure_cfg_only.cfg.root_pkg,
                        &nested_sym_lib
                    ),
                    "nested symlink inside GlobSpec::Submodules directory must fail closed"
                );
            }
            Ok(())
        }));

        match prev_cli {
            Some(v) => std::env::set_var(crate::splitter::CLI_EXCLUDE_ENV, v),
            None => std::env::remove_var(crate::splitter::CLI_EXCLUDE_ENV),
        }
        match prev_exc {
            Some(v) => std::env::set_var(crate::splitter::EXCLUDE_ENV, v),
            None => std::env::remove_var(crate::splitter::EXCLUDE_ENV),
        }
        match prev_cfg {
            Some(v) => std::env::set_var(crate::splitter::EXCLUDE_FROM_CONFIG_ENV, v),
            None => std::env::remove_var(crate::splitter::EXCLUDE_FROM_CONFIG_ENV),
        }
        match prev_root {
            Some(v) => std::env::set_var(crate::splitter::EXCLUDE_ROOT_ENV, v),
            None => std::env::remove_var(crate::splitter::EXCLUDE_ROOT_ENV),
        }
        let _ = fs::remove_dir_all(&dir);
        match res {
            Ok(inner) => inner,
            Err(payload) => std::panic::resume_unwind(payload),
        }
    }

    #[test]
    fn test_untrusted_cli_exclude_standalone_bridge_wildcards_root_and_dot_slash() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let prev_cli = std::env::var_os(crate::splitter::CLI_EXCLUDE_ENV);
        let prev_exc = std::env::var_os(crate::splitter::EXCLUDE_ENV);
        let prev_cfg = std::env::var_os(crate::splitter::EXCLUDE_FROM_CONFIG_ENV);
        let prev_root = std::env::var_os(crate::splitter::EXCLUDE_ROOT_ENV);

        let dir = std::env::temp_dir().join(format!(
            "turbo_lean_untrusted_cli_v2_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&dir);
        let sub = dir.join("subpkg");
        fs::create_dir_all(sub.join("Verity"))?;
        fs::create_dir_all(sub.join("Tests"))?;
        fs::create_dir_all(sub.join("scripts/Sub"))?;
        fs::create_dir_all(sub.join("scripts/.assurance_fixtures/UnionAxiomsFixture"))?;

        let lakefile = r#"import Lake
open Lake DSL

package demo

@[default_target]
lean_lib «Verity» where
  globs := #[.one `Verity.Core]

lean_lib «Assurance» where
  srcDir := "scripts"
  roots := #[`Bridge]

lean_lib «AssuranceFixtures» where
  srcDir := "scripts/.assurance_fixtures"
  roots := #[`UnionAxiomsFixture.NativeAndAttrs]

lean_lib «SubFixtures» where
  srcDir := "scripts"
  globs := #[.submodules `Sub]

lean_lib «TestsLib» where
  globs := #[.submodules `TestsDir]

lean_lib «PrintAxioms» where
  globs := #[.one `PrintAxioms]
"#;
        fs::write(sub.join("lakefile.lean"), lakefile)?;
        fs::write(sub.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(sub.join("Verity/Core.lean"), "def x : Nat := 2\n")?;
        fs::write(sub.join("scripts/Bridge.lean"), "import Verity.Core\ndef bx : Nat := x\n")?;
        fs::write(
            sub.join("scripts/.assurance_fixtures/UnionAxiomsFixture/NativeAndAttrs.lean"),
            "@[extern \"evil\"] opaque bad : IO Unit\n",
        )?;
        fs::write(sub.join("scripts/Sub/Fixture.lean"), "def f : Nat := 1\n")?;
        // Standalone file (not in any lean_lib) importing through CLI-excluded `Bridge`:
        fs::write(
            sub.join("Tests/S.lean"),
            "import Bridge\ntheorem t : bx = 1 := rfl\n",
        )?;
        fs::create_dir_all(sub.join("TestsDir"))?;
        fs::write(sub.join("TestsDir/Soundness.lean"), "theorem s : 1 = 1 := rfl\n")?;
        fs::write(sub.join("PrintAxioms.lean"), "def pa : Nat := 1\n")?;

        let canon_parent = fs::canonicalize(&dir)?;
        let canon_sub = fs::canonicalize(&sub)?;
        let unrelated = std::env::temp_dir().join(format!(
            "turbo_lean_untrusted_cli_unrelated_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(&unrelated)?;

        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> Result<()> {
            std::env::remove_var(crate::splitter::EXCLUDE_ENV);
            std::env::remove_var(crate::splitter::EXCLUDE_FROM_CONFIG_ENV);

            // 1. Standalone module importing through a CLI-excluded library (`Verity.Core -> Bridge -> Tests.S`)
            //    must keep `Bridge` and `Tests.S` in the dependent closure while leaving unimported
            //    `AssuranceFixtures` (`UnionAxiomsFixture.NativeAndAttrs`) out of `dag.nodes`.
            std::env::set_var(crate::splitter::EXCLUDE_ROOT_ENV, &canon_sub);
            std::env::set_var(
                crate::splitter::CLI_EXCLUDE_ENV,
                "./scripts,././PrintAxioms.lean",
            );
            assert_eq!(
                crate::splitter::cli_exclude_patterns(),
                vec!["PrintAxioms.lean".to_string(), "scripts".to_string()],
                "leading `./` must be stripped when normalizing CLI exclude patterns"
            );
            let closure = compute_project_dependent_closure(
                &canon_sub,
                &["Verity/Core.lean".to_string()],
                true,
            )?;
            let dag = closure.dag.as_ref().expect("untrusted DAG built");
            assert!(
                dag.nodes.contains_key("Bridge"),
                "standalone import bridge `Bridge` must be pulled into DAG"
            );
            assert!(
                !dag.nodes.contains_key("UnionAxiomsFixture.NativeAndAttrs"),
                "unimported CLI-excluded `AssuranceFixtures` must stay out of DAG"
            );
            let dag_mods = closure.dag_modules.as_ref().expect("dag_modules");
            assert!(dag_mods.contains(&"Verity.Core".to_string()));
            assert!(dag_mods.contains(&"Bridge".to_string()));
            assert!(
                closure
                    .standalone_modules
                    .iter()
                    .any(|s| s.module_name == "Tests.S"),
                "standalone dependent `Tests.S` importing through CLI-excluded `Bridge` must be rechecked: {:?}",
                closure
                    .standalone_modules
                    .iter()
                    .map(|s| &s.module_name)
                    .collect::<Vec<_>>()
            );

            // 2. GlobSpec::Submodules wildcard parity:
            //    `*TestsDir` must NOT exclude `TestsDir/Soundness.lean` (or absent dir),
            //    whereas `scripts/*.lean` MUST exclude `scripts/Sub/Fixture.lean`.
            let tests_lib = closure
                .cfg
                .root_pkg
                .libs
                .iter()
                .find(|l| l.name == "TestsLib")
                .unwrap();
            let sub_fixtures = closure
                .cfg
                .root_pkg
                .libs
                .iter()
                .find(|l| l.name == "SubFixtures")
                .unwrap();
            std::env::set_var(crate::splitter::CLI_EXCLUDE_ENV, "*TestsDir");
            assert!(
                !crate::module_builder::lib_sources_all_excluded_by_cli(
                    &closure.cfg.root_pkg,
                    tests_lib
                ),
                "`*TestsDir` must NOT falsely exclude `TestsDir/Soundness.lean`"
            );
            std::env::set_var(crate::splitter::CLI_EXCLUDE_ENV, "scripts/*.lean");
            assert!(
                crate::module_builder::lib_sources_all_excluded_by_cli(
                    &closure.cfg.root_pkg,
                    sub_fixtures
                ),
                "`scripts/*.lean` must exclude `SubFixtures` whose `.lean` files all match"
            );
            fs::write(canon_sub.join("scripts/Sub/Keep.lean"), "def k : Nat := 1\n")?;
            std::env::set_var(crate::splitter::CLI_EXCLUDE_ENV, "scripts/Sub/Fixture.lean");
            assert!(
                !crate::module_builder::lib_sources_all_excluded_by_cli(
                    &closure.cfg.root_pkg,
                    sub_fixtures
                ),
                "partial file exclude must NOT exclude `SubFixtures` when `Keep.lean` is not excluded"
            );

            // 3. EXCLUDE_ROOT_ENV alignment: subproject under parent EXCLUDE_ROOT_ENV matches
            //    `subpkg/scripts`, NOT bare `scripts`; unrelated EXCLUDE_ROOT_ENV disables excludes.
            let assurance_lib = closure
                .cfg
                .root_pkg
                .libs
                .iter()
                .find(|l| l.name == "Assurance")
                .unwrap();
            std::env::set_var(crate::splitter::EXCLUDE_ROOT_ENV, &canon_parent);
            std::env::set_var(crate::splitter::CLI_EXCLUDE_ENV, "scripts");
            assert!(
                !crate::module_builder::lib_sources_all_excluded_by_cli(
                    &closure.cfg.root_pkg,
                    assurance_lib
                ),
                "bare `scripts` must not match `subpkg/scripts` when EXCLUDE_ROOT_ENV is parent"
            );
            std::env::set_var(crate::splitter::CLI_EXCLUDE_ENV, "subpkg/scripts");
            assert!(
                crate::module_builder::lib_sources_all_excluded_by_cli(
                    &closure.cfg.root_pkg,
                    assurance_lib
                ),
                "`subpkg/scripts` must match `Assurance` when EXCLUDE_ROOT_ENV is parent"
            );
            std::env::set_var(crate::splitter::EXCLUDE_ROOT_ENV, &unrelated);
            std::env::set_var(crate::splitter::CLI_EXCLUDE_ENV, "scripts");
            assert!(
                !crate::module_builder::lib_sources_all_excluded_by_cli(
                    &closure.cfg.root_pkg,
                    assurance_lib
                ),
                "unrelated EXCLUDE_ROOT_ENV must disable CLI excludes for pkg_root"
            );

            // 4. Empty `default_targets` in `build_module_dag_with_trust(&cfg, &[], true)` honors
            //    CLI excludes only (ignoring untrusted config excludes), and explicit `+Mod` targets
            //    still build even when all default_targets are CLI-excluded.
            std::env::set_var(crate::splitter::EXCLUDE_ROOT_ENV, &canon_sub);
            let mut no_defaults_cfg = closure.cfg.clone();
            no_defaults_cfg.root_pkg.default_targets.clear();
            std::env::set_var(crate::splitter::CLI_EXCLUDE_ENV, "scripts,PrintAxioms.lean");
            let dag_no_defaults_cli =
                crate::module_builder::build_module_dag_with_trust(&no_defaults_cfg, &[], true)?;
            assert!(dag_no_defaults_cli.nodes.contains_key("Verity.Core"));
            assert!(
                !dag_no_defaults_cli
                    .nodes
                    .contains_key("UnionAxiomsFixture.NativeAndAttrs"),
                "empty default_targets with CLI --exclude scripts must not seed AssuranceFixtures"
            );
            std::env::remove_var(crate::splitter::CLI_EXCLUDE_ENV);
            std::env::set_var(crate::splitter::EXCLUDE_ENV, "scripts,PrintAxioms.lean");
            std::env::set_var(crate::splitter::EXCLUDE_FROM_CONFIG_ENV, "1");
            let dag_no_defaults_cfg_only =
                crate::module_builder::build_module_dag_with_trust(&no_defaults_cfg, &[], true)?;
            assert!(
                dag_no_defaults_cfg_only
                    .nodes
                    .contains_key("UnionAxiomsFixture.NativeAndAttrs"),
                "config-only exclude must not drop AssuranceFixtures when default_targets is empty"
            );

            // When ALL default_targets are CLI-excluded, `default_targets_excluding_cli` is empty
            // and an explicit `+Verity.Core` import target still resolves cleanly.
            let mut all_excluded_defaults_cfg = closure.cfg.clone();
            all_excluded_defaults_cfg.root_pkg.default_targets = vec!["Assurance".to_string()];
            std::env::set_var(crate::splitter::CLI_EXCLUDE_ENV, "scripts");
            std::env::remove_var(crate::splitter::EXCLUDE_ENV);
            std::env::remove_var(crate::splitter::EXCLUDE_FROM_CONFIG_ENV);
            assert!(
                crate::module_builder::default_targets_excluding_cli(
                    &all_excluded_defaults_cfg.root_pkg
                )
                .is_empty()
            );
            let dag_explicit_imp = crate::module_builder::build_module_dag_with_trust(
                &all_excluded_defaults_cfg,
                &["+Verity.Core".to_string()],
                true,
            )?;
            assert!(dag_explicit_imp.nodes.contains_key("Verity.Core"));
            assert!(!dag_explicit_imp.nodes.contains_key("Bridge"));

            Ok(())
        }));

        match prev_cli {
            Some(v) => std::env::set_var(crate::splitter::CLI_EXCLUDE_ENV, v),
            None => std::env::remove_var(crate::splitter::CLI_EXCLUDE_ENV),
        }
        match prev_exc {
            Some(v) => std::env::set_var(crate::splitter::EXCLUDE_ENV, v),
            None => std::env::remove_var(crate::splitter::EXCLUDE_ENV),
        }
        match prev_cfg {
            Some(v) => std::env::set_var(crate::splitter::EXCLUDE_FROM_CONFIG_ENV, v),
            None => std::env::remove_var(crate::splitter::EXCLUDE_FROM_CONFIG_ENV),
        }
        match prev_root {
            Some(v) => std::env::set_var(crate::splitter::EXCLUDE_ROOT_ENV, v),
            None => std::env::remove_var(crate::splitter::EXCLUDE_ROOT_ENV),
        }
        let _ = fs::remove_dir_all(&dir);
        let _ = fs::remove_dir_all(&unrelated);
        match res {
            Ok(inner) => inner,
            Err(payload) => std::panic::resume_unwind(payload),
        }
    }

    /// CI regression: `lean-sys` pins an uninstalled toolchain with an `extern_lib`; key and build under the root's.
    #[cfg(unix)]
    #[test]
    fn slice2a_dep_with_uninstalled_toolchain_keys_and_builds_under_root() -> Result<()> {
        let _g = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let base = std::env::temp_dir().join(format!("s2a-tc-{}-{}", std::process::id(), crate::pack::next_tmp_id()));
        let (root, dep, tc) = (base.join("app"), base.join("app/.lake/packages/Dep"), include_str!("../../../../lean/lean-toolchain").trim());
        fs::create_dir_all(dep.join("c"))?;
        for (p, s) in [
            (root.join("lean-toolchain"), format!("{tc}\n")), (dep.join("lean-toolchain"), "leanprover/lean4:v99.99.99\n".into()),
            (root.join("lakefile.toml"), "name = \"app\"\ndefaultTargets = [\"App\"]\n[[require]]\nname = \"dep\"\npath = \".lake/packages/Dep\"\n[[lean_lib]]\nname = \"App\"\n".into()),
            (root.join("lake-manifest.json"), "{\"name\":\"app\",\"version\":\"1.2.0\",\"packagesDir\":\".lake/packages\",\"packages\":[{\"type\":\"path\",\"dir\":\".lake/packages/Dep\",\"name\":\"dep\",\"configFile\":\"lakefile.lean\",\"inherited\":false}]}\n".into()),
            (dep.join("lakefile.lean"), "import Lake\nopen Lake DSL\nopen System (FilePath)\npackage dep\ntarget shim_o pkg : FilePath := do\n  let srcJob ← inputTextFile <| pkg.dir / \"c\" / \"shim.c\"\n  buildO (pkg.buildDir / \"c\" / \"shim.o\") srcJob #[] #[\"-fPIC\"] \"cc\"\nextern_lib libshim pkg := do\n  let o ← shim_o.fetch\n  buildStaticLib (pkg.staticLibDir / nameToStaticLib \"shim\") #[o]\n@[default_target]\nlean_lib Dep\n".into()),
            (dep.join("c/shim.c"), "int shim_v(void) { return 4; }\n".into()), (dep.join("Dep.lean"), "def depV : Nat := 4\n".into()),
            (root.join("App.lean"), "import Dep\ntheorem app_thm : depV = 4 := rfl\n".into()),
        ] { fs::write(p, s)?; }
        let res = (|| -> Result<()> {
            let mut store = TurboStore::open(Some(&base.join("store")))?; let k0 = compute_project_interface_key_fast_summary(&store, &root, tc, &[], "local_unaudited")?;
            fs::write(dep.join("Dep.lean"), "def depV : Nat := 4\ndef depW : Nat := 1\n")?; let k1 = compute_project_interface_key_fast_summary(&store, &root, tc, &[], "local_unaudited")?;
            assert!(k0.0 != k1.0 && k0.1 != k1.1, "dependency edit must move both keys"); run_build_command_with_diagnostics_and_audit(&mut store, true, vec!["App".into()], root.clone(), "trusted".into(), 1, false, None, false)?;
            assert!(root.join(".lake/build/lib/lean/App.olean").is_file()); Ok(())
        })();
        let _ = fs::remove_dir_all(&base); res
    }

    const SLICE2A_TC: &str = "leanprover/lean4:v4.36.0";

    #[cfg(unix)]
    fn slice2a_dep_toml(extra: &str) -> String {
        format!("name = \"dep\"\ndefaultTargets = [\"Dep\"]\nleanLibDir = \"objs\"\nirDir = \"gen\"\n{extra}[[lean_lib]]\nname = \"Dep\"\n[[lean_lib]]\nname = \"SubLib\"\nsrcDir = \"lsrc\"\n[[lean_exe]]\nname = \"dep_cli\"\nsrcDir = \"esrc\"\nroot = \"DMain\"\n")
    }

    fn slice2a_flat_toml(b_root: &str) -> String {
        format!("name = \"flat_app\"\ndefaultTargets = [\"tool_a\"]\nbuildDir = \"./out\"\nleanLibDir = \".\"\nirDir = \".\"\n[[require]]\nname = \"dep\"\npath = \".lake/packages/Dep\"\n[[lean_lib]]\nname = \"FApp\"\n[[lean_exe]]\nname = \"tool_a\"\nsrcDir = \"cmd_a\"\nroot = \"Main\"\n[[lean_exe]]\nname = \"tool_b\"\nsrcDir = \"cmd_b\"\nroot = \"{b_root}\"\n")
    }

    /// The slice-2a app workspace: a root app `require`ing an in-tree dep whose surface includes
    /// a dot-directory module and an `esrc` executable root; `ext_a/Sym.lean` and
    /// `ext_b/Sym.lean` exist for the key test's own symlink phases (the fixture itself plants
    /// no symlink). Returns `(base, root, dep)`.
    #[cfg(unix)]
    fn slice2a_app_fixture(dir: &Path) -> Result<(PathBuf, PathBuf, PathBuf)> {
        for sub in ["app/.lake/packages/Dep/Dep", "app/.lake/packages/Dep/lsrc/.hidden", "app/.lake/packages/Dep/esrc", "app/Unbuilt", "ext_a", "ext_b"] { fs::create_dir_all(dir.join(sub))?; }
        let base = dir.canonicalize()?;
        let (root, dep) = (base.join("app"), base.join("app/.lake/packages/Dep"));
        for s in ["ext_a/Sym.lean", "ext_b/Sym.lean"] { fs::write(base.join(s), "def symVal : Nat := 5\n")?; }
        for (p, s) in [
            (root.join("lean-toolchain"), format!("{SLICE2A_TC}\n")),
            (root.join("lakefile.toml"), "name = \"app\"\ndefaultTargets = [\"App\"]\nleanLibDir = \"objs\"\nirDir = \"gen\"\n[[require]]\nname = \"dep\"\npath = \".lake/packages/Dep\"\n[[lean_lib]]\nname = \"App\"\n[[lean_lib]]\nname = \"ExtraLib\"\n[[lean_exe]]\nname = \"tool\"\nroot = \"Main\"\n".into()),
            (root.join("lake-manifest.json"), "{\"name\":\"app\",\"version\":\"1.2.0\",\"packagesDir\":\".lake/packages\",\"packages\":[{\"type\":\"path\",\"dir\":\".lake/packages/Dep\",\"name\":\"dep\",\"configFile\":\"lakefile.toml\",\"inherited\":false}]}\n".into()),
            (dep.join("lakefile.toml"), slice2a_dep_toml("")),
            (dep.join("Dep/Leaf.lean"), "def seed : Nat := 11\ntheorem dep_thm : 11 = 11 := rfl\n".into()),
            (dep.join("Dep/Stable.lean"), "def stableV : Nat := 7\n".into()),
            (dep.join("Dep.lean"), "import Dep.Leaf\nimport Dep.Stable\ndef totalV : Nat := seed + stableV\n".into()),
            (dep.join("lsrc/.hidden/DotMod.lean"), "def dotV : Nat := 3\n".into()),
            (dep.join("esrc/DMain.lean"), "def main : IO Unit := pure ()\n".into()),
            (root.join("App.lean"), "import Dep\ntheorem app_thm : totalV = 18 := rfl\n".into()),
            (root.join("ExtraLib.lean"), "theorem extra_thm : 2 = 2 := rfl\n".into()),
            (root.join("Unbuilt/Rogue.lean"), "theorem rogue_thm : 3 = 3 := rfl\n".into()),
            (root.join("Main.lean"), "import Dep\ndef main : IO Unit := IO.println s!\"{seed}|{totalV}\"\n".into()),
        ] { fs::write(p, s)?; }
        Ok((base, root, dep))
    }

    /// The slice-2a flat-layout workspace (`buildDir = "./out"`, flat lib/ir dirs, prebuilt dep
    /// `.o`/`.a` artifacts); `b_root` is `tool_b`'s root module. Returns `(froot, fdep)`.
    fn slice2a_flat_fixture(base: &Path, b_root: &str) -> Result<(PathBuf, PathBuf)> {
        let (froot, fdep) = (base.join("flat_app"), base.join("flat_app/.lake/packages/Dep"));
        for sub in ["cmd_a", "cmd_b", ".lake/packages/Dep/.lake/build/c", ".lake/packages/Dep/.lake/build/lib"] { fs::create_dir_all(froot.join(sub))?; }
        for (p, s) in [
            (froot.join("lean-toolchain"), format!("{SLICE2A_TC}\n")),
            (froot.join("lakefile.toml"), slice2a_flat_toml(b_root)),
            (froot.join("lake-manifest.json"), "{\"name\":\"flat_app\",\"version\":\"1.2.0\",\"packagesDir\":\".lake/packages\",\"packages\":[{\"type\":\"path\",\"dir\":\".lake/packages/Dep\",\"name\":\"dep\",\"configFile\":\"lakefile.toml\",\"inherited\":false}]}\n".into()),
            (fdep.join("lakefile.toml"), "name = \"dep\"\ndefaultTargets = [\"FDep\"]\nleanLibDir = \".\"\nirDir = \".\"\n[[lean_lib]]\nname = \"FDep\"\n".into()),
            (fdep.join("FDep.lean"), "def fdepV : Nat := 40\n".into()),
            (froot.join("FApp.lean"), "import FDep\ndef fappV : Nat := fdepV + 2\n".into()),
            (froot.join("cmd_a/Main.lean"), "import FApp\ndef main : IO Unit := IO.println s!\"A:{fappV}\"\n".into()),
            (froot.join("cmd_b/Main.lean"), "import FDep\ndef main : IO Unit := IO.println s!\"B:{fdepV}\"\n".into()),
            (froot.join("cmd_b/MainB.lean"), "import FDep\ndef main : IO Unit := IO.println s!\"B:{fdepV}\"\n".into()),
            (fdep.join(".lake/build/c/shim.o"), "fake_obj_bytes".into()),
            (fdep.join(".lake/build/lib/libshim.a"), "fake_archive_bytes".into()),
        ] { fs::write(p, s)?; }
        Ok((froot, fdep))
    }

    /// Slice 2a, key sensitivity (no toolchain run): the project interface key and input hash
    /// move on every hidden dep-source edit (a symlinked source, a dot-directory module, an
    /// `esrc` exe root), on a symlink retarget and on a dep lakefile change; a config symlink
    /// cycle fails closed.
    #[cfg(unix)]
    #[test]
    fn slice2a_interface_keys_track_hidden_dep_sources() -> Result<()> {
        use std::os::unix::fs::symlink;
        let _g = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let dir = std::env::temp_dir().join(format!("s2a-keys-{}-{}", std::process::id(), crate::pack::next_tmp_id()));
        let res = (|| -> Result<()> {
            let (base, root, dep) = slice2a_app_fixture(&dir)?;
            symlink(base.join("ext_a/Sym.lean"), dep.join("Dep/Sym.lean"))?;
            let store = TurboStore::open(Some(&base.join("store")))?;
            let keys_all = |s: &TurboStore| -> Result<Vec<(String, String)>> {
                [[].as_slice(), &["App".to_string()], &["tool".to_string()]].into_iter()
                    .map(|t| compute_project_interface_key_fast_summary(s, &root, SLICE2A_TC, t, "local_unaudited").map(|(k, ih, _)| (k, ih)))
                    .collect()
            };
            let k_base = keys_all(&store)?;
            for (path, edited, orig) in [
                (dep.join("Dep/Leaf.lean"), "def seed : Nat := 29\ntheorem dep_thm : 29 = 29 := rfl\n", "def seed : Nat := 11\ntheorem dep_thm : 11 = 11 := rfl\n"),
                (dep.join("lsrc/.hidden/DotMod.lean"), "def dotV : Nat := 9\n", "def dotV : Nat := 3\n"),
                (dep.join("esrc/DMain.lean"), "def dExtra : Nat := 1\ndef main : IO Unit := pure ()\n", "def main : IO Unit := pure ()\n"),
            ] {
                fs::write(&path, edited)?;
                for ((k0, i0), (k1, i1)) in k_base.iter().zip(&keys_all(&store)?) { assert!(k0 != k1 && i0 != i1, "an edit of {} must move every interface key and input hash", path.display()); }
                fs::write(&path, orig)?;
            }
            fs::remove_file(dep.join("Dep/Sym.lean"))?; symlink(base.join("ext_b/Sym.lean"), dep.join("Dep/Sym.lean"))?;
            for ((k0, i0), (k1, i1)) in k_base.iter().zip(&keys_all(&store)?) { assert!(k0 != k1 && i0 != i1, "a symlink retarget must move every interface key and input hash"); }
            fs::write(dep.join("lakefile.toml"), slice2a_dep_toml("weakLeanArgs = [\"-DwarningAsError=false\"]\n"))?;
            for ((k0, i0), (k1, i1)) in k_base.iter().zip(&keys_all(&store)?) { assert!(k0 != k1 && i0 != i1, "a dep lakefile change must move every interface key and input hash"); }
            fs::write(dep.join("lakefile.toml"), slice2a_dep_toml(""))?;
            symlink(dep.join("Dep"), dep.join("Dep/cycle"))?;
            assert!(compute_project_interface_key_fast_summary(&store, &root, SLICE2A_TC, &[], "local_unaudited").is_err(), "a config symlink cycle must fail the key closed");
            assert!(compute_project_interface_key_fast_summary(&store, &root, SLICE2A_TC, &["tool".into()], "local_unaudited").is_err(), "a config symlink cycle must fail the exe key closed");
            Ok(())
        })();
        let _ = fs::remove_dir_all(&dir);
        res
    }

    #[cfg(unix)]
    #[test]
    fn slice2a_hidden_dep_native_staging_and_cone_seeding() -> Result<()> {
        use std::os::unix::fs::{symlink, MetadataExt};
        let _g = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let dir = std::env::temp_dir().join(format!("s2a-{}-{}", std::process::id(), crate::pack::next_tmp_id()));
        let res = (|| -> Result<()> {
            // Built inside the closure so a fixture failure still reaches the cleanup below.
            // The key-sensitivity test owns the `Dep/Sym.lean` symlink phases; this fixture
            // plants none.
            let (base, root, dep) = slice2a_app_fixture(&dir)?;
            let mut store = TurboStore::open(Some(&base.join("store")))?;
            let keys_all = |s: &TurboStore| -> Result<Vec<(String, String)>> {
                [[].as_slice(), &["App".to_string()], &["tool".to_string()]].into_iter()
                    .map(|t| compute_project_interface_key_fast_summary(s, &root, SLICE2A_TC, t, "local_unaudited").map(|(k, ih, _)| (k, ih)))
                    .collect()
            };

            let run_tool = |s: &mut TurboStore| -> Result<String> {
                run_build_command_with_diagnostics_and_audit(s, true, vec!["tool".into()], root.clone(), "trusted".into(), 1, false, None, false)?;
                let o = Command::new(root.join(".lake/build/bin/tool")).output()?; assert!(o.status.success());
                Ok(String::from_utf8(o.stdout)?.trim().to_string())
            };
            assert_eq!(run_tool(&mut store)?, "11|18");
            let (leaf_obj, stable_obj) = (dep.join(".lake/build/gen/Dep/Leaf.c.o.export"), dep.join(".lake/build/gen/Dep/Stable.c.o.export"));
            let cold_leaf_bytes = fs::read(&leaf_obj)?;
            assert_eq!(run_tool(&mut store)?, "11|18"); assert_eq!(fs::metadata(&leaf_obj)?.nlink(), 1);
            fs::write(dep.join("Dep/Leaf.lean"), "def seed : Nat := 29\ntheorem dep_thm : 29 = 29 := rfl\n")?;
            assert_eq!(run_tool(&mut store)?, "29|36"); assert!(fs::read(&leaf_obj)? != cold_leaf_bytes && stable_obj.is_file());
            let stale_bc = dep.join(".lake/build/gen/Dep/Leaf.bc");
            for sfx in ["", ".hash", ".trace"] { fs::write(format!("{}{sfx}", stale_bc.display()), b"stale")?; }
            fs::write(dep.join("Dep/Leaf.lean"), "def seed : Nat := 11\ntheorem dep_thm : 11 = 11 := rfl\n")?;
            assert_eq!(run_tool(&mut store)?, "11|18"); assert!(fs::read(&leaf_obj)? == cold_leaf_bytes && !stale_bc.exists());
            fs::write(format!("{}.hash", root.join(".lake/build/bin/tool").display()), "0000000000000000\n")?;
            assert_eq!(run_tool(&mut store)?, "11|18");

            run_build_command_with_diagnostics_and_audit(&mut store, true, vec!["App".into()], root.clone(), "trusted".into(), 1, true, None, true)?;
            for req in [false, true] { let _ = seed_project_theorem_shards(&mut store, &root, SLICE2A_TC, "trusted", req)?; }
            let mut stmt = store.conn.prepare("SELECT o.rel_path FROM action_outputs o JOIN actions a ON a.action_key = o.action_key WHERE a.kind = 'theorem_shard' AND a.trust_domain = 'trusted' ORDER BY o.rel_path")?;
            let seeded_names: Vec<String> = stmt.query_map([], |r| r.get(0))?.collect::<std::result::Result<_, _>>()?;
            assert_eq!(seeded_names, vec!["thm:app_thm".to_string()]); drop(stmt);

            {
                // Guards, not a save/restore pair: an assert panic inside this block must not
                // leak the exclude env into later tests holding the same lock.
                let _excl = [
                    EnvGuard::set("TURBO_LEAN_CLI_EXCLUDE", "Dep,ExcludedReal/**"),
                    EnvGuard::set("TURBO_LEAN_EXCLUDE", "src/**,lsrc/**,esrc/**,Dep/**"),
                    EnvGuard::set("TURBO_LEAN_EXCLUDE_ROOT", &root),
                ];
                assert!(crate::splitter::rel_path_excluded("Dep/Leaf.lean") && crate::splitter::rel_path_excluded("lsrc/.hidden/DotMod.lean"));
                let kx0 = keys_all(&store)?;
                assert_eq!(run_tool(&mut store)?, "11|18");
                fs::write(dep.join("Dep/Leaf.lean"), "def seed : Nat := 29\ntheorem dep_thm : 29 = 29 := rfl\n")?;
                for ((k0, i0), (k1, i1)) in kx0.iter().zip(&keys_all(&store)?) { assert!(k0 != k1 && i0 != i1); }
                assert_eq!(run_tool(&mut store)?, "29|36");
                fs::write(dep.join("Dep/Leaf.lean"), "def seed : Nat := 11\ntheorem dep_thm : 11 = 11 := rfl\n")?;
                fs::create_dir_all(root.join("ExcludedReal"))?; fs::write(root.join("ExcludedReal/RealMod.lean"), "theorem leaked_sym_thm : 4 = 4 := rfl\n")?;
                fs::remove_file(root.join("ExtraLib.lean"))?; symlink(root.join("ExcludedReal/RealMod.lean"), root.join("ExtraLib.lean"))?;
                assert_eq!(seed_project_theorem_shards_for_targets(&mut store, &root, SLICE2A_TC, "trusted", &["ExtraLib".into()], false)?.1, 0, "a module whose real source hides behind an excluded symlink target must seed no shards");
            }

            let (froot, fdep) = slice2a_flat_fixture(&base, "MainB")?;
            let mut fstore = TurboStore::open(Some(&base.join("fstore")))?;
            let run_flat = |s: &mut TurboStore, tgts: Vec<String>, bin: &str| -> Result<String> {
                run_build_command_with_diagnostics_and_audit(s, true, tgts, froot.clone(), "trusted".into(), 1, false, None, false)?;
                let o = Command::new(froot.join("out/bin").join(bin)).output()?; assert!(o.status.success());
                Ok(String::from_utf8(o.stdout)?.trim().to_string())
            };
            assert_eq!(run_flat(&mut fstore, vec![], "tool_a")?, "A:42");
            assert_eq!(run_flat(&mut fstore, vec!["tool_b".into()], "tool_b")?, "B:40");
            for tbl in ["action_outputs", "worktree_installations"] {
                let mut q = fstore.conn.prepare(&format!("SELECT rel_path FROM {tbl}"))?;
                let rps: Vec<String> = q.query_map([], |r| r.get(0))?.collect::<std::result::Result<_, _>>()?;
                assert!(!rps.is_empty() && rps.iter().filter(|r| !r.starts_with("thm:")).all(|r| !r.contains("/./") && !r.starts_with("./") && crate::materialize_plan::is_safe_rel_path(r)));
            }
            for d in [froot.join("out"), fdep.join(".lake")] { fs::remove_dir_all(d)?; }
            assert_eq!(run_flat(&mut fstore, vec![], "tool_a")?, "A:42");
            assert_eq!(run_flat(&mut fstore, vec!["tool_b".into()], "tool_b")?, "B:40");
            fs::write(froot.join("out/Main.bc"), b"stale")?;
            fs::write(fdep.join("turbo-lean.toml"), "[worktree]\nauto_link = false\n")?;
            fs::write(fdep.join(".lake/build/FDep.bc"), b"keep")?;
            assert_eq!(run_flat(&mut fstore, vec![], "tool_a")?, "A:42");
            assert!(!froot.join("out/Main.bc").exists() && fdep.join(".lake/build/FDep.bc").exists());
            for f in ["turbo-lean.toml", ".lake/build/FDep.bc"] { fs::remove_file(fdep.join(f))?; }
            use std::os::unix::fs::PermissionsExt;
            let detached_rels = ["out/FApp.olean", "out/FApp.ilean", "out/bin/tool_a", ".lake/packages/Dep/.lake/build/c/shim.o", ".lake/packages/Dep/.lake/build/lib/libshim.a", ".lake/packages/Dep/.lake/build/FDep.c", ".lake/packages/Dep/.lake/build/FDep.c.hash"];
            for rp in detached_rels {
                let m = fs::metadata(froot.join(rp))?;
                let lm: String = fstore.conn.query_row("SELECT link_mode FROM worktree_installations WHERE rel_path = ?1", [rp], |r| r.get(0))?;
                assert!(m.nlink() == 1 && (m.permissions().mode() & 0o200) != 0 && matches!(lm.as_str(), "copy" | "reflink"), "expected detached copy for {rp}: {lm}");
            }
            let pm = fs::metadata(froot.join(".lake/packages/Dep/.lake/build/FDep.olean"))?;
            let plm: String = fstore.conn.query_row("SELECT link_mode FROM worktree_installations WHERE rel_path = '.lake/packages/Dep/.lake/build/FDep.olean'", [], |r| r.get(0))?;
            assert!(pm.nlink() >= 2 && (pm.permissions().mode() & 0o222) == 0 && plm == "hardlink");
            let inos0: Vec<u64> = detached_rels.iter().map(|rp| Ok(fs::metadata(froot.join(rp))?.ino())).collect::<Result<_>>()?;
            assert_eq!(run_flat(&mut fstore, vec![], "tool_a")?, "A:42");
            let inos1: Vec<u64> = detached_rels.iter().map(|rp| Ok(fs::metadata(froot.join(rp))?.ino())).collect::<Result<_>>()?;
            assert_eq!(inos0, inos1);
            let cas_snap: Vec<(PathBuf, Vec<u8>)> = WalkDir::new(base.join("fstore/blobs")).into_iter().flatten().filter(|e| e.file_type().is_file()).map(|e| Ok((e.path().to_path_buf(), fs::read(e.path())?))).collect::<Result<_>>()?;
            fs::write(froot.join("FApp.lean"), "import FDep\ndef fappV : Nat := fdepV + 3\n")?;
            assert!(Command::new("lake").args(["build", "tool_a"]).current_dir(&froot).output()?.status.success());
            assert_eq!(String::from_utf8(Command::new(froot.join("out/bin/tool_a")).output()?.stdout)?.trim(), "A:43");
            for (bp, orig_b) in cas_snap { assert_eq!(fs::read(&bp)?, orig_b); }
            {
                let (ws, rels) = (base.join("rel_ws"), [(".lake/packages/Dep/.lake/build/lib/lean/Dep.olean", 0xA5u8), (".lake/packages/Dep/.git/objects/pack/pack-1234.pack", 0x5Au8), (".lake/packages/Dep/.git/objects/pack/pack-1234.idx", 0x3Cu8)]);
                for wt in ["wt1", "wt2"] {
                    for (rel, byte) in rels {
                        let fp = ws.join(wt).join(rel); fs::create_dir_all(fp.parent().unwrap())?; fs::write(&fp, [byte; 512])?;
                        if rel.contains(".git/") { fs::set_permissions(&fp, fs::Permissions::from_mode(0o444))?; }
                    }
                }
                // Relative-path dedup is cwd-sensitive by design; the guard restores the test
                // runner's cwd even when an assert below panics mid-phase.
                let _cwd = CwdGuard::enter(&ws)?;
                assert_eq!(dedup_worktree_packages(&fstore, Path::new("wt1"))?["files_hardlinked"], 3);
                assert_eq!(dedup_worktree_packages(&fstore, Path::new("./wt1"))?["files_hardlinked"], 0, "a second pass over the same worktree links nothing new");
                std::env::set_current_dir(ws.join("wt1"))?;
                assert_eq!(dedup_worktree_packages(&fstore, Path::new("../wt2"))?["files_hardlinked"], 3);
                std::env::set_current_dir(&ws)?;
                for (rel, byte) in rels {
                    let h = blake3::hash(&[byte; 512]).to_hex().to_string();
                    let (m1, m2, mc) = (fs::metadata(ws.join("wt1").join(rel))?, fs::metadata(ws.join("wt2").join(rel))?, fs::metadata(fstore.root.join("pkg_cas").join(&h[..2]).join(&h))?);
                    assert!(m1.ino() == m2.ino() && m1.ino() == mc.ino() && m1.nlink() >= 3 && (m1.permissions().mode() & 0o777) == 0o444, "{rel}: both worktrees and the CAS must share one read-only inode");
                }
                let bh = fstore.store_immutable_blob(&[0x7Eu8; 256], "olean", "trusted", 1)?;
                assert_eq!(fstore.restore_blob_to_path(&bh, Path::new("rel_dir/rel_dst.olean"))?, "hardlink");
                let rm = fs::metadata(ws.join("rel_dir/rel_dst.olean"))?;
                assert!(rm.ino() == fs::metadata(fstore.blob_path(&bh))?.ino() && rm.nlink() >= 2 && (rm.permissions().mode() & 0o777) == 0o444, "a relative restore must hardlink to the blob store read-only");
            }

            let (droot, ddep) = (base.join("def_app"), base.join("def_app/.lake/packages/Dep"));
            fs::create_dir_all(&ddep)?;
            for (p, s) in [(droot.join("lean-toolchain"), format!("{SLICE2A_TC}\n")), (droot.join("lakefile.toml"), "name = \"def_app\"\ndefaultTargets = [\"tool\"]\n[[require]]\nname = \"dep\"\npath = \".lake/packages/Dep\"\n[[lean_exe]]\nname = \"tool\"\nroot = \"Main\"\n".into()), (droot.join("lake-manifest.json"), "{\"name\":\"def_app\",\"version\":\"1.2.0\",\"packagesDir\":\".lake/packages\",\"packages\":[{\"type\":\"path\",\"dir\":\".lake/packages/Dep\",\"name\":\"dep\",\"configFile\":\"lakefile.toml\",\"inherited\":false}]}\n".into()), (ddep.join("lakefile.toml"), "name = \"dep\"\ndefaultTargets = [\"DDep\"]\n[[lean_lib]]\nname = \"DDep\"\n".into()), (ddep.join("DDep.lean"), "def ddepV : Nat := 40\n".into()), (droot.join("Main.lean"), "import DDep\ndef main : IO Unit := IO.println s!\"{ddepV + 2}\"\n".into())] { fs::write(p, s)?; }
            let mut dstore = TurboStore::open(Some(&base.join("dstore")))?;
            let run_def = |s: &mut TurboStore| -> Result<String> {
                run_build_command_with_diagnostics_and_audit(s, true, vec!["tool".into()], droot.clone(), "trusted".into(), 1, false, None, false)?;
                Ok(String::from_utf8(Command::new(droot.join(".lake/build/bin/tool")).output()?.stdout)?.trim().to_string())
            };
            assert!(Command::new("lake").args(["build", "tool"]).current_dir(&droot).output()?.status.success());
            fs::remove_dir_all(droot.join(".lake/build"))?;
            let (d_olean, d_bc, r_bc) = (ddep.join(".lake/build/lib/lean/DDep.olean"), ddep.join(".lake/build/ir/DDep.bc"), droot.join(".lake/build/ir/Main.bc"));
            assert!(fs::metadata(&d_olean)?.nlink() == 1 && (fs::metadata(&d_olean)?.permissions().mode() & 0o200) != 0);
            fs::write(ddep.join("turbo-lean.toml"), "[worktree]\nauto_link = false\n")?;
            fs::write(&d_bc, b"keep-ir-bc")?;
            let set_ddep_ro = |ro: bool| -> Result<()> {
                let mut dirs: Vec<_> = WalkDir::new(&ddep).into_iter().flatten().filter(|e| e.file_type().is_dir()).map(|e| e.into_path()).collect();
                if ro { dirs.reverse(); }
                for d in dirs { fs::set_permissions(&d, fs::Permissions::from_mode(if ro { 0o555 } else { 0o755 }))?; }
                Ok(())
            };
            set_ddep_ro(true)?;
            assert_eq!(run_def(&mut dstore)?, "42");
            fs::write(&r_bc, b"prune-root-bc")?;
            assert_eq!(run_def(&mut dstore)?, "42");
            assert!(!r_bc.exists() && fs::read(&d_bc)? == b"keep-ir-bc" && fs::metadata(&d_olean)?.nlink() == 1 && (fs::metadata(&d_olean)?.permissions().mode() & 0o200) != 0);
            set_ddep_ro(false)?;
            fs::remove_file(ddep.join("turbo-lean.toml"))?;
            assert!(dedup_worktree_packages(&dstore, &droot)?["files_hardlinked"].as_u64().unwrap_or(0) >= 1 && fs::metadata(&d_olean)?.nlink() >= 2);
            fs::write(ddep.join("turbo-lean.toml"), "[worktree]\nauto_link = false\n")?;
            set_ddep_ro(true)?;
            assert_eq!(run_def(&mut dstore)?, "42");
            fs::write(droot.join("Main.lean"), "import DDep\ndef main : IO Unit := IO.println s!\"{ddepV + 5}\"\n")?;
            assert_eq!(run_def(&mut dstore)?, "45");
            assert!(fs::read(&d_bc)? == b"keep-ir-bc" && fs::metadata(&d_olean)?.nlink() >= 2 && (fs::metadata(&d_olean)?.permissions().mode() & 0o777) == 0o444);
            set_ddep_ro(false)?;

            Ok(())
        })();
        for e in WalkDir::new(&dir).into_iter().flatten().filter(|e| e.file_type().is_dir()) {
            let _ = fs::set_permissions(e.path(), std::os::unix::fs::PermissionsExt::from_mode(0o755));
        }
        let _ = fs::remove_dir_all(&dir);
        res
    }

    /// Slice 2a, flat-app config resolution (no toolchain run): two executables sharing root
    /// `Main` fail closed at config resolve; with distinct roots each workspace cone follows the
    /// SELECTED executable; worktree-relative path cleaning normalizes `./` spellings and refuses
    /// an escape.
    #[test]
    fn slice2a_flat_app_duplicate_exe_roots_fail_closed() -> Result<()> {
        let _g = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let dir = std::env::temp_dir().join(format!("s2a-dup-{}-{}", std::process::id(), crate::pack::next_tmp_id()));
        let res = (|| -> Result<()> {
            fs::create_dir_all(&dir)?;
            let base = dir.canonicalize()?;
            let (froot, _fdep) = slice2a_flat_fixture(&base, "Main")?;
            // Lake keys module jobs by name, so two executables sharing root `Main` fail closed.
            let dup = crate::module_builder::resolve_project_config(&froot).expect_err("duplicate executable root");
            assert!(format!("{dup:#}").contains("Duplicate Lake executable root `Main`"), "{dup:#}");
            fs::write(froot.join("lakefile.toml"), slice2a_flat_toml("MainB"))?;
            crate::module_builder::clear_project_config_memo();
            let dup_cfg = crate::module_builder::resolve_project_config(&froot)?;
            let (et_a, _) = crate::module_builder::resolve_requested_exe_link_targets(&dup_cfg, &["tool_a".into()])?;
            let (et_b, _) = crate::module_builder::resolve_requested_exe_link_targets(&dup_cfg, &["tool_b".into()])?;
            assert!(super::build::collect_workspace_target_cone(&dup_cfg, &[], &et_a)?.1.iter().any(|s| s.src_path == froot.join("cmd_a/Main.lean")), "tool_a's cone must carry its own root module");
            assert!(super::build::collect_workspace_target_cone(&dup_cfg, &["FDep".into()], &et_b)?.1.iter().any(|s| s.src_path == froot.join("cmd_b/MainB.lean")), "tool_b's cone must follow the selected executable, not module-name attribution");
            for p in [froot.join("./out/./FApp.olean"), PathBuf::from("./out/./FApp.olean")] {
                assert_eq!(super::build::clean_worktree_rel_path(&p, Path::new("."), &froot).as_deref(), Some("out/FApp.olean"), "{}", p.display());
            }
            assert!(super::build::clean_worktree_rel_path(Path::new("../escape.olean"), Path::new("."), &froot).is_none(), "an escaping rel path must clean to None");
            Ok(())
        })();
        let _ = fs::remove_dir_all(&dir);
        res
    }

    #[cfg(unix)]
    #[test]
    fn linked_objects_follow_selected_exes_not_module_attribution() -> Result<()> {
        use crate::module_builder::{resolve_project_config, resolve_requested_exe_link_targets};
        use std::collections::BTreeSet;
        use std::os::unix::fs::symlink;
        let _guard = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let tmp = std::env::temp_dir().join(format!("exe-membership-{}-{}", std::process::id(), pack::next_tmp_id()));
        fs::create_dir_all(tmp.join("App"))?;
        let root = tmp.canonicalize()?;
        for (p, s) in [("lean-toolchain", "leanprover/lean4:v4.36.0\n"), ("lakefile.toml", "name = \"app\"\ndefaultTargets = [\"App\", \"alpha\"]\nirDir = \"gen space\"\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n[[lean_exe]]\nname = \"alpha\"\nroot = \"App.Main\"\n[[lean_exe]]\nname = \"beta\"\nroot = \"MainB\"\nsupportInterpreter = true\n"), ("App/Helper.lean", "def answer : Nat := 7\n"), ("App/Main.lean", "import App.Helper\ndef main : IO Unit := IO.println answer\n"), ("MainB.lean", "def main : IO Unit := IO.println 9\n")] {
            fs::write(root.join(p), s)?;
        }
        assert!(Command::new("lake").current_dir(&root).args(["build", "alpha", "beta"]).output()?.status.success());
        let cfg = resolve_project_config(&root)?;
        let collect = |raw: &str| -> Result<BTreeSet<PathBuf>> {
            let targets: Vec<String> = raw.split_whitespace().map(str::to_owned).collect();
            let mut files = BTreeSet::new();
            for exe in resolve_requested_exe_link_targets(&cfg, &targets)?.0 { files.extend(linked_executable_paths(&cfg, &exe)?.context("local only")?); }
            Ok(files)
        };
        let (ir, alpha) = (root.join(".lake/build/gen space"), collect("alpha")?);
        assert_eq!(alpha.len(), 10, "alpha's linked-object set (its two modules' artifacts): {alpha:?}");
        for name in ["App/Main", "App/Helper"] { for sfx in ["", ".hash", ".trace"] { assert!(alpha.contains(&ir.join(format!("{name}.c.o.export{sfx}")))); } }
        for raw in ["App alpha", "alpha App", "@", "@app", "alpha +MainB", "alpha MainB.lean"] { assert_eq!(collect(raw)?, alpha, "{raw}"); }
        assert_eq!(collect("alpha beta")?.len(), 17, "the alpha+beta union adds beta's own artifacts to alpha's ten");
        let (beta_tr, bytes) = (root.join(".lake/build/bin/beta.trace"), fs::read(root.join(".lake/build/bin/beta.trace"))?);
        // `inputs[1][1]` is the second input's content hash inside the bin trace.
        let corrupt_bin_trace_input_hash = |raw: &[u8]| -> Result<Vec<u8>> {
            let mut beta: serde_json::Value = serde_json::from_slice(raw)?;
            beta["inputs"][1][1] = serde_json::json!("00000000000006bb");
            Ok(serde_json::to_vec(&beta)?)
        };
        fs::write(&beta_tr, corrupt_bin_trace_input_hash(&bytes)?)?;
        assert_eq!(collect("beta").unwrap_err().to_string(), "local only", "a bin trace whose input hash moved must read as non-local");
        fs::write(&beta_tr, bytes)?;
        let (obj, obj_saved, obj_tr) = (ir.join("App/Main.c.o.export"), ir.join("saved.o"), ir.join("App/Main.c.o.export.trace"));
        fs::rename(&obj, &obj_saved)?;
        let orig_obj = fs::read(&obj_tr)?;
        // A fetched artifact's trace shape: `synthetic: true` with its inputs stripped.
        let strip_trace_to_synthetic = |raw: &[u8]| -> Result<Vec<u8>> {
            let mut fetched: serde_json::Value = serde_json::from_slice(raw)?;
            fetched["synthetic"] = serde_json::json!(true);
            fetched["inputs"] = serde_json::json!([]);
            Ok(serde_json::to_vec(&fetched)?)
        };
        fs::write(&obj_tr, strip_trace_to_synthetic(&orig_obj)?)?;
        assert_eq!(collect("alpha").unwrap_err().to_string(), "local only", "a synthetic object trace must read as non-local");
        fs::write(&obj_tr, orig_obj)?; symlink(&obj_saved, &obj)?;
        assert!(collect("alpha").unwrap_err().to_string().contains("ambiguous"));
        fs::remove_file(&obj)?; fs::rename(obj_saved, &obj)?;
        let (hash, saved) = (ir.join("App/Main.c.o.export.hash"), ir.join("saved"));
        fs::rename(&hash, &saved)?; assert!(collect("alpha").is_err());
        symlink(&saved, &hash)?; assert!(collect("alpha").is_err());
        fs::remove_file(&hash)?; fs::rename(saved, &hash)?;
        let (rsp, trace) = (root.join(".lake/build/bin/alpha.rsp"), root.join(".lake/build/bin/alpha.trace"));
        let orig = fs::read(&trace)?;
        // `inputs[0][1][1][1]` is the link job's nested dynlib list inside the exe trace.
        let inject_extra_dynlib = |raw: &[u8]| -> Result<Vec<u8>> {
            let mut meta: serde_json::Value = serde_json::from_slice(raw)?;
            meta["inputs"][0][1][1][1] = serde_json::json!([["libextra.so", "abc"]]);
            Ok(serde_json::to_vec(&meta)?)
        };
        fs::write(&trace, inject_extra_dynlib(&orig)?)?;
        assert_eq!(collect("alpha").unwrap_err().to_string(), "local only", "an extra linked object the rsp does not name must read as non-local");
        fs::write(&trace, orig)?;
        // Exact order (review B03 §5.3): the response file's object order must equal Lake's traced order.
        let rsp_orig = fs::read_to_string(&rsp)?;
        let mut lines: Vec<&str> = rsp_orig.lines().collect();
        let objs: Vec<usize> = lines.iter().enumerate().filter(|(_, l)| l.contains(".c.o.export")).map(|(i, _)| i).collect();
        assert!(objs.len() == 2);
        lines.swap(objs[0], objs[1]);
        fs::write(&rsp, format!("{}\n", lines.join("\n")))?;
        assert!(collect("alpha").is_err(), "reordered link objects are refused");
        // An absolute library path outside the toolchain and project is refused (local only).
        fs::write(&rsp, rsp_orig.replace("\"-fuse-ld=lld\"", "\"-Wl,-rpath,/opt/elsewhere/lib\""))?;
        assert_eq!(collect("alpha").unwrap_err().to_string(), "local only");
        fs::write(&rsp, &rsp_orig)?;
        fs::write(&rsp, fs::read_to_string(&rsp)?.replace("App/Main.c.o.export", "MainB.c.o.export"))?;
        assert!(collect("alpha").is_err());
        fs::remove_dir_all(tmp)?;
        Ok(())
    }

    /// H-B4' (review B03 §5.3): the native tool identity is defined only for a toolchain whose bundled
    /// compiler and linker exist inside it and whose symlinks resolve inside it; an in-tree symlink
    /// target's replacement changes the stamps; link arguments may not reach outside it.
    #[cfg(unix)]
    #[test]
    fn exe_link_native_identity_is_confined_to_the_toolchain_hb4() -> Result<()> {
        use std::os::unix::fs::symlink;
        let tmp = std::env::temp_dir().join(format!("exe-tc-{}-{}", std::process::id(), pack::next_tmp_id()));
        let tc = tmp.join("tc");
        for d in ["bin", "include", "lib/lean/Init", "lib/glibc"] { fs::create_dir_all(tc.join(d))?; }
        for (f, b) in [("bin/clang", "c"), ("bin/ld.lld", "l"), ("lib/libc++.so.1.0", "x"), ("lib/lean/libLean.a", "a"), ("lib/lean/Init/Core.olean", "o")] { fs::write(tc.join(f), b)?; }
        symlink("libc++.so.1.0", tc.join("lib/libc++.so"))?;
        let res = (|| -> Result<()> {
            let stamps = toolchain_native_stamps(&tc)?.context("in-tree toolchain")?;
            assert!(stamps.iter().any(|s| s.starts_with("lib/lean/libLean.a")) && !stamps.iter().any(|s| s.contains("Core.olean")), "{stamps:?}");
            // Replacing the target behind an in-tree symlink changes its stamp.
            std::thread::sleep(std::time::Duration::from_millis(20));
            fs::remove_file(tc.join("lib/libc++.so.1.0"))?;
            fs::write(tc.join("lib/libc++.so.1.0"), "y2")?;
            assert_ne!(toolchain_native_stamps(&tc)?.context("still in-tree")?, stamps);
            // An escaping or broken symlink, or a missing bundled tool, leaves the identity undefined.
            fs::write(tmp.join("outside.so"), "z")?;
            symlink(tmp.join("outside.so"), tc.join("lib/libext.so"))?;
            assert_eq!(toolchain_native_stamps(&tc)?, None);
            fs::remove_file(tc.join("lib/libext.so"))?;
            symlink(tc.join("lib/gone.so"), tc.join("lib/libbroken.so"))?;
            assert_eq!(toolchain_native_stamps(&tc)?, None);
            fs::remove_file(tc.join("lib/libbroken.so"))?;
            fs::remove_file(tc.join("bin/ld.lld"))?;
            symlink("/usr/bin/ld", tc.join("bin/ld.lld"))?;
            assert_eq!(toolchain_native_stamps(&tc)?, None);
            fs::remove_file(tc.join("bin/ld.lld"))?;
            assert_eq!(toolchain_native_stamps(&tc)?, None);
            // Link arguments: toolchain/project paths only, bundled lld only.
            let proj = tmp.join("proj");
            fs::create_dir_all(&proj)?;
            let a = |v: &[&str]| v.iter().map(|s| s.to_string()).collect::<Vec<_>>();
            let t = tc.to_string_lossy().into_owned();
            let o = proj.join("x.c.o.export").to_string_lossy().into_owned();
            assert!(link_args_confined(&a(&[&o, "-L", &format!("{t}/lib"), "--sysroot", &t, "-fuse-ld=lld", "-lc"]), &tc, &proj));
            for bad in ["-fuse-ld=bfd", "-Wl,-rpath,/usr/lib", "-L/usr/lib", "/usr/lib/libfoo.a", "-B/usr/bin", "--ld-path=/usr/bin/ld"] {
                assert!(!link_args_confined(&a(&[&o, bad]), &tc, &proj), "{bad}");
            }
            Ok(())
        })();
        let _ = fs::remove_dir_all(&tmp);
        res
    }

    /// H-B4': a clean-worktree rebuild restores the whole Lake link of an executable from CAS (Lake then
    /// replays it as up to date), even when a cache-excluded module keeps `module_full` unpublished; any
    /// change to a linked `.c`, a Lake configuration or the compiler environment selects another key; a
    /// stale entry fails the Lake-trace freshness check and a foreign file set is refused.
    #[cfg(unix)]
    #[test]
    fn executable_link_is_restored_from_cas_by_exact_inputs_hb4() -> Result<()> {
        use crate::module_builder::{resolve_project_config, resolve_requested_exe_link_targets};
        let _guard = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let tmp = std::env::temp_dir().join(format!("exe-cas-{}-{}", std::process::id(), pack::next_tmp_id()));
        fs::create_dir_all(tmp.join("proj/App"))?;
        let root = tmp.join("proj").canonicalize()?;
        let tc = "leanprover/lean4:v4.36.0";
        for (p, s) in [("lean-toolchain", format!("{tc}\n")), ("lakefile.toml", "name = \"app\"\ndefaultTargets = [\"App\", \"tool\", \"other\"]\n[[lean_lib]]\nname = \"App\"\n[[lean_exe]]\nname = \"tool\"\nroot = \"Main\"\n[[lean_exe]]\nname = \"other\"\nroot = \"Other\"\n".into()), ("App.lean", "import App.A\nimport App.Eff\n".into()), ("App/A.lean", "def a : Nat := 7\n".into()), ("App/Eff.lean", "unsafe def effImpl : Nat := 3\n@[implemented_by effImpl] def eff : Nat := 3\n".into()), ("Main.lean", "import App\ndef main : IO Unit := IO.println s!\"{a + eff}\"\n".into()), ("Other.lean", "def main : IO Unit := IO.println 5\n".into())] {
            fs::write(root.join(p), s)?;
        }
        let res = (|| -> Result<()> {
            let mut store = TurboStore::open(Some(&tmp.join("store")))?;
            let run = |s: &mut TurboStore| -> Result<String> {
                run_build_command_with_diagnostics_and_audit(s, true, Vec::new(), root.clone(), "trusted".into(), 1, false, None, false)?;
                Ok(String::from_utf8(Command::new(root.join(".lake/build/bin/tool")).output()?.stdout)?.trim().to_string())
            };
            assert_eq!(run(&mut store)?, "10");
            let cfg = resolve_project_config(&root)?;
            let exes = resolve_requested_exe_link_targets(&cfg, &[])?.0;
            let tool = exes.iter().find(|t| t.lake_spec.ends_with("/tool:exe")).context("tool")?.clone();
            let other = exes.iter().find(|t| t.lake_spec.ends_with("/other:exe")).context("other")?.clone();
            let key = executable_link_cache_key(&cfg, tc, &tool)?.context("tool key")?;
            let entry = store.get_cached_action(&key, "local_unaudited")?.context("published exe link")?;
            assert_eq!(entry.len(), 4 + 3 * 4, "binary sidecars plus four objects with sidecars");
            let bin = root.join(".lake/build/bin/tool");
            let linked = fs::read(&bin)?;
            // Clean worktree: modules come back from CAS and the link is restored rather than relinked.
            fs::remove_dir_all(root.join(".lake/build"))?;
            assert_eq!(run(&mut store)?, "10");
            assert_eq!(fs::read(&bin)?, linked);
            let lake = Command::new("lake").current_dir(&root).args(["build", "tool", "-v"]).env("SANDBOXED_ALLOW_RAW_LAKE", "1").output()?;
            let log = String::from_utf8_lossy(&lake.stdout).into_owned();
            assert!(lake.status.success() && log.contains("Replayed tool:exe") && !log.contains("Linking") && !log.contains("Compiling"), "{log}");
            fs::remove_dir_all(root.join(".lake/build/bin"))?;
            assert!(restore_cached_executable(&mut store, &root, "app", &cfg, &key, "local_unaudited", &tool)?);
            assert_eq!(fs::read(&bin)?, linked);
            {
                use std::os::unix::fs::PermissionsExt;
                assert!(fs::metadata(&bin)?.permissions().mode() & 0o111 != 0, "restored binary is executable");
            }
            // A foreign file set under the key is refused.
            let err = restore_cached_executable(&mut store, &root, "app", &cfg, &key, "local_unaudited", &other).unwrap_err();
            assert!(err.to_string().contains("does not match its link closure"), "{err:#}");
            // A forged output kind (an object recorded as an `.olean`) is refused before anything is
            // materialized (validate_cached_outputs), leaving the worktree untouched.
            let obj_rel = ".lake/build/ir/App/A.c.o.export";
            let obj_blob = entry.iter().find(|o| o.rel_path == obj_rel).context("object blob")?.blob_hash.clone();
            let obj_kind = entry.iter().find(|o| o.rel_path == obj_rel).context("object blob")?.kind.clone();
            store.conn.execute("UPDATE blobs SET kind = 'olean' WHERE blob_hash = ?1", rusqlite::params![obj_blob])?;
            fs::remove_file(&bin)?;
            let forged = restore_cached_executable(&mut store, &root, "app", &cfg, &key, "local_unaudited", &tool);
            assert!(forged.is_err() && !bin.exists(), "forged output kind must be refused: {forged:?}");
            store.conn.execute("UPDATE blobs SET kind = ?2 WHERE blob_hash = ?1", rusqlite::params![obj_blob, obj_kind])?;
            // The restored response file must pass publication's link-contract checks: under a
            // configuration whose toolchain is elsewhere, the Lake-trace-fresh candidate links outside
            // it and is rolled back.
            let mut elsewhere = cfg.clone();
            elsewhere.toolchain_lib = tmp.join("other-toolchain/lib");
            assert!(!restore_cached_executable(&mut store, &root, "app", &elsewhere, &key, "local_unaudited", &tool)?);
            assert!(!bin.exists(), "rolled back to the pre-restore state (binary was absent)");
            assert!(restore_cached_executable(&mut store, &root, "app", &cfg, &key, "local_unaudited", &tool)?);
            // Inputs: a linked `.c`, a Lake configuration and the compiler environment all select new keys.
            let c = root.join(".lake/build/ir/App/A.c");
            let c_orig = fs::read(&c)?;
            fs::write(&c, [c_orig.as_slice(), b"\n/* changed */\n"].concat())?;
            assert_ne!(executable_link_cache_key(&cfg, tc, &tool)?.as_deref(), Some(key.as_str()));
            // The stale entry materializes, but its object traces name the old `.c`: not fresh. The
            // rejected restore is rolled back: every pre-existing output is back byte for byte (review
            // B03 §5.5), and no transaction backup is left behind.
            let snapshot = |paths: &[PathBuf]| -> Vec<Option<Vec<u8>>> { paths.iter().map(|p| fs::read(p).ok()).collect() };
            let watched: Vec<PathBuf> = ["bin/tool", "bin/tool.trace", "bin/tool.rsp", "ir/App/A.c.o.export", "ir/App/A.c.o.export.trace", "ir/Main.c.o.export"].iter().map(|r| root.join(".lake/build").join(r)).collect();
            fs::write(&watched[0], b"pre-existing binary")?;
            let before = snapshot(&watched);
            assert!(!restore_cached_executable(&mut store, &root, "app", &cfg, &key, "local_unaudited", &tool)?);
            assert_eq!(snapshot(&watched), before, "a rejected restore preserves the previous outputs");
            let leftovers = WalkDir::new(root.join(".lake/build")).into_iter().flatten().filter(|e| e.file_name().to_string_lossy().contains(".turbo_tmp_exe_txn")).count();
            assert_eq!(leftovers, 0, "no transaction residue");
            fs::write(&c, &c_orig)?;
            assert_eq!(executable_link_cache_key(&cfg, tc, &tool)?.as_deref(), Some(key.as_str()));
            let lakefile = fs::read_to_string(root.join("lakefile.toml"))?;
            fs::write(root.join("lakefile.toml"), format!("{lakefile}# moreLinkArgs edits change the key\n"))?;
            assert_ne!(executable_link_cache_key(&cfg, tc, &tool)?.as_deref(), Some(key.as_str()));
            fs::write(root.join("lakefile.toml"), &lakefile)?;
            // An external compiler, or a compile setting turbo-lean does not mirror, is not cached.
            std::env::set_var("LEAN_CC", "/nonexistent/cc");
            let with_cc = executable_link_cache_key(&cfg, tc, &tool);
            std::env::remove_var("LEAN_CC");
            assert_eq!(with_cc?, None);
            let mut native = cfg.clone();
            native.root_pkg.native_unsupported = Some("moreLeancArgs".into());
            assert_eq!(executable_link_cache_key(&native, tc, &tool)?, None);
            // An edited source relinks and the new binary is correct.
            fs::write(root.join("App/A.lean"), "def a : Nat := 8\n")?;
            assert_eq!(run(&mut store)?, "11");
            // An audited build neither publishes nor restores an executable link.
            let mut audited = TurboStore::open(Some(&tmp.join("store-audit")))?;
            fs::write(root.join("App/Eff.lean"), "def eff : Nat := 3\n")?; // KernelGate refuses `implemented_by` in an audit
            fs::remove_dir_all(root.join(".lake/build"))?;
            run_build_command_with_diagnostics_and_audit(&mut audited, true, Vec::new(), root.clone(), "trusted".into(), 1, false, None, true)?;
            let key8 = executable_link_cache_key(&cfg, tc, &tool)?.context("key")?;
            assert!(audited.get_cached_action(&key8, "trusted")?.is_none() && audited.get_cached_action(&key8, "local_unaudited")?.is_none());
            Ok(())
        })();
        let _ = fs::remove_dir_all(&tmp);
        res
    }

#[cfg(unix)]
#[test]
fn module_proof_only_edit_prunes_impact_and_rewrites_no_dependent_outputs() -> Result<()> {
    let _guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let tmp_dir = std::env::temp_dir().join(format!(
        "turbo_module_cutoff_{}_{}",
        std::process::id(),
        pack::next_tmp_id()
    ));
    let proj = tmp_dir.join("proj");
    fs::create_dir_all(proj.join("Cut"))?;
    fs::write(proj.join("lean-toolchain"), include_str!("../../../../lean/lean-toolchain"))?;
    fs::write(
        proj.join("lakefile.toml"),
        "name = \"cut\"\n[[lean_lib]]\nname = \"Cut\"\nglobs = [\"Cut.+\"]\n",
    )?;
    // An autoParam binder (`:= by rfl`) made the proof count as part of the public signature.
    let a_v1 = "module\npublic theorem a_ext (n : Nat) (h : n = n := by rfl) : n + 0 = n := by\n  exact Nat.add_zero n\n@[expose] public def pubVal : Nat := 1\n";
    fs::write(proj.join("Cut/A.lean"), a_v1)?;
    fs::write(proj.join("Cut/B.lean"), "module\npublic import Cut.A\npublic theorem b_thm (n : Nat) : n + 0 = n := a_ext n\n")?;
    fs::write(proj.join("Cut/C.lean"), "module\nimport Cut.B\npublic theorem c_thm (n : Nat) : n + 0 = n := b_thm n\n")?;
    let Some(git_bin) = crate::trusted_tools::discover_or_skip_trusted_git_for_test(&proj)? else {
        let _ = fs::remove_dir_all(&tmp_dir);
        return Ok(());
    };
    let _git_env = std::env::var_os("TURBO_LEAN_GIT")
        .is_none()
        .then(|| EnvGuard::set("TURBO_LEAN_GIT", &git_bin));
    for args in [&["init", "-q"][..], &["add", "."], &["-c", "user.name=T", "-c", "user.email=t@t", "commit", "-qm", "init"]] {
        anyhow::ensure!(Command::new(&git_bin).current_dir(&proj).args(args).status()?.success());
    }
    let mut store = TurboStore::open(Some(&tmp_dir.join("cache")))?;
    let mut build = || {
        crate::module_builder::build_project_modules_native_with_audit(
            &mut store, &proj, &[], "local_unaudited", 1, false, true, None, false,
        )
    };
    assert_eq!(build()?.modules_compiled, 3);
    // (inode, mtime) of every `.lake/build` file of the dependents `Cut.B` and `Cut.C`.
    let dependent_outputs = || -> BTreeMap<PathBuf, (u64, std::time::SystemTime)> {
        WalkDir::new(proj.join(".lake/build"))
            .into_iter()
            .filter_map(|e| e.ok())
            .filter(|e| e.file_type().is_file())
            .filter(|e| e.path().iter().any(|c| c == "Cut")
                && e.file_name().to_str().is_some_and(|n| n.starts_with("B.") || n.starts_with("C.")))
            .map(|e| {
                let m = e.metadata().expect("stat");
                (e.path().to_path_buf(), (std::os::unix::fs::MetadataExt::ino(&m), m.modified().expect("mtime")))
            })
            .collect()
    };
    let before = dependent_outputs();
    assert!(before.len() >= 4, "{before:?}");

    // The autoParam tactic itself is part of the statement.
    let pub_sig = |s: &str| crate::splitter::extract_public_signature(s).public_signature_digest;
    assert_ne!(pub_sig(a_v1), pub_sig(&a_v1.replace("by rfl)", "by simp)")));
    let proof_edit = a_v1.replace(":= by\n", ":= by\n  have _probe : True := trivial\n");
    fs::write(proj.join("Cut/A.lean"), &proof_edit)?;
    let rep = compute_changed_from_impact_report("HEAD".to_string(), Some(proj.clone()))?;
    assert!(!rep.full_project_invalidated);
    assert_eq!(rep.affected_modules, vec!["Cut.A".to_string()], "{rep:?}");
    assert!(rep.transitive_dependents.is_empty(), "{rep:?}");
    assert!(!rep.file_reports[0].public_signature_changed, "{:?}", rep.file_reports[0]);
    let rebuilt = build()?;
    // `Cut.B` / `Cut.C` keep their action keys and are CAS hits whose outputs already match.
    assert_eq!(rebuilt.compiled_modules, vec!["Cut.A".to_string()], "{rebuilt:?}");
    assert_eq!(dependent_outputs(), before, "dependents' outputs were rewritten");

    // A public edit (an `@[expose]` body) still invalidates the dependents.
    fs::write(proj.join("Cut/A.lean"), proof_edit.replace("pubVal : Nat := 1", "pubVal : Nat := 2"))?;
    let rep = compute_changed_from_impact_report("HEAD".to_string(), Some(proj.clone()))?;
    assert!(rep.file_reports[0].public_signature_changed, "{:?}", rep.file_reports[0]);
    assert!(rep.affected_modules.contains(&"Cut.B".to_string()), "{rep:?}");
    let _ = fs::remove_dir_all(&tmp_dir);
    Ok(())
}

#[cfg(unix)]
#[test]
fn clean_worktree_cache_hit_restores_identical_detached_outputs_with_lake_trace_parity() -> Result<()> {
    use std::os::unix::fs::MetadataExt;
    let _guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let tmp_dir = std::env::temp_dir().join(format!(
        "turbo_parallel_restore_{}_{}",
        std::process::id(),
        pack::next_tmp_id()
    ));
    let proj = tmp_dir.join("proj");
    fs::create_dir_all(proj.join("Par"))?;
    fs::write(proj.join("lean-toolchain"), include_str!("../../../../lean/lean-toolchain"))?;
    fs::write(
        proj.join("lakefile.toml"),
        "name = \"par\"\ndefaultTargets = [\"Par\"]\n[[lean_lib]]\nname = \"Par\"\nglobs = [\"Par.+\"]\n",
    )?;
    // Enough modules that the restore has more than 64 files to install (the parallel path).
    for i in 0..12 {
        let import = if i > 0 { format!("import Par.M{}\n", i - 1) } else { String::new() };
        fs::write(proj.join(format!("Par/M{i}.lean")), format!("{import}def v{i} : Nat := {i}\ntheorem t{i} : v{i} = {i} := rfl\n"))?;
    }
    let mut store = TurboStore::open(Some(&tmp_dir.join("cache")))?;
    let build = |s: &mut TurboStore| {
        run_build_command_with_diagnostics_and_audit(s, true, vec![], proj.clone(), "trusted".into(), 1, false, None, false)
    };
    let snapshot = || -> BTreeMap<PathBuf, Vec<u8>> {
        WalkDir::new(proj.join(".lake/build"))
            .into_iter()
            .filter_map(|e| e.ok())
            .filter(|e| e.file_type().is_file() && !e.file_name().to_string_lossy().starts_with(".turbo_"))
            .map(|e| (e.path().to_path_buf(), fs::read(e.path()).expect("read output")))
            .collect()
    };
    let hits = |s: &TurboStore| -> Result<i64> {
        Ok(s.conn.query_row("SELECT COALESCE(SUM(hit_count), 0) FROM actions", [], |r| r.get(0))?)
    };
    build(&mut store)?;
    let built = snapshot();
    assert!(built.len() > 64, "{} outputs", built.len());
    let hits_before = hits(&store)?;

    fs::remove_dir_all(proj.join(".lake/build"))?;
    build(&mut store)?;
    assert_eq!(hits(&store)?, hits_before + 1, "the second build must be a whole-target cache hit");
    let restored = snapshot();
    assert_eq!(restored.keys().collect::<Vec<_>>(), built.keys().collect::<Vec<_>>());
    for (p, bytes) in &restored {
        assert!(bytes == &built[p], "{} differs after restore", p.display());
        let m = fs::symlink_metadata(p)?;
        assert!(m.file_type().is_file() && m.nlink() == 1, "{} is not a detached copy", p.display());
    }
    // The CAS stays immutable: read-only blobs whose bytes still hash to their names.
    for e in WalkDir::new(tmp_dir.join("cache/blobs")).into_iter().filter_map(|e| e.ok()).filter(|e| e.file_type().is_file() && e.file_name().len() == 64) {
        let bytes = fs::read(e.path())?;
        assert_eq!(e.metadata()?.mode() & 0o222, 0, "{} is writable", e.path().display());
        if !bytes.starts_with(b"TLZ1") {
            assert_eq!(e.file_name().to_string_lossy(), blake3::hash(&bytes).to_hex().as_str());
        }
    }
    // `.trace` parity with Lake: a real `lake build` of a copy produces the same `depHash`,
    // `.olean`, `.ilean` and `.hash` bytes. Lake also emits `ir/*.c`, which fast-local builds skip
    // for modules that need no C; with Lake's `.c` files added, `lake build --no-build` accepts the
    // restored tree and its `.trace` sidecars as they are.
    let lake = crate::module_builder::resolve_project_config(&proj)?.lean_bin.with_file_name("lake");
    if lake.is_file() {
        let copy = tmp_dir.join("lake_copy");
        anyhow::ensure!(Command::new("cp").arg("-a").arg(&proj).arg(&copy).status()?.success());
        fs::remove_dir_all(copy.join(".lake/build"))?;
        anyhow::ensure!(Command::new(&lake).arg("build").current_dir(&copy).output()?.status.success());
        let dep_hash = |root: &Path, m: usize| -> Result<serde_json::Value> {
            let t: serde_json::Value = serde_json::from_slice(&fs::read(root.join(format!(".lake/build/lib/lean/Par/M{m}.trace")))?)?;
            Ok(t["depHash"].clone())
        };
        for m in 0..12 {
            assert_eq!(dep_hash(&proj, m)?, dep_hash(&copy, m)?, "M{m} depHash");
            for ext in ["olean", "ilean", "olean.hash", "ilean.hash"] {
                let rel = format!(".lake/build/lib/lean/Par/M{m}.{ext}");
                assert!(fs::read(proj.join(&rel))? == fs::read(copy.join(&rel))?, "{rel} differs from Lake's");
            }
            for ext in ["c", "c.hash"] {
                let rel = format!(".lake/build/ir/Par/M{m}.{ext}");
                fs::copy(copy.join(&rel), proj.join(&rel))?;
            }
        }
        let out = Command::new(&lake).args(["build", "--no-build"]).current_dir(&proj).output()?;
        assert!(out.status.success(), "lake build --no-build: {}", String::from_utf8_lossy(&out.stdout));
    }
    let _ = fs::remove_dir_all(&tmp_dir);
    Ok(())
}
