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

mod output_ownership {
    use super::*;
    use crate::module_builder::{build_module_dag, snapshot_import_config as snapshot};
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
        let tmp = std::env::temp_dir().join(format!("ownership-{}-{}", std::process::id(), pack::next_tmp_id()));
        fs::create_dir_all(&tmp)?;
        let tmp = tmp.canonicalize()?;
        run(&tmp, &TurboStore::open(Some(&tmp.join("store")))?)?;
        Ok(fs::remove_dir_all(tmp)?)
    }
    pub(crate) fn refused<T>(result: Result<T>) -> bool {
        result.is_err_and(|e| format!("{e:#}").contains("ownership"))
    }
    pub(crate) fn read_only(path: &Path) -> Result<()> {
        Ok(fs::set_permissions(path, fs::Permissions::from_mode(0o444))?)
    }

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
        std::env::remove_var(crate::splitter::EXCLUDE_ENV);
        assert_eq!(partly, Some(vec!["@app/+Audit".to_string()]));
        assert_eq!(untouched, None, "a library with nothing excluded keeps its library seed");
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
        match super::freshness::compute_project_dependent_closure_inner(&root, &["Base.lean".to_string()], false, true) {
            Err(_) => {}
            Ok(c) => {
                let mut all = c.dag_modules.clone().unwrap_or_default();
                all.extend(c.standalone_modules.iter().map(|s| s.module_name.clone()));
                assert!(all.contains(&"Present".to_string()), "Present imports the edit: {all:?}");
            }
        }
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
        eprintln!("HB8 dag={dag:?} standalone={standalone:?} seeds={:?}", closure.dag_seeds);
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
        let Ok(dir) = std::env::var("TL_DIAG_TAINT") else { return Ok(()) };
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
        let Ok(dir) = std::env::var("TL_DIAG_PROJECT") else { return Ok(()) };
        let t = std::time::Instant::now();
        let cfg = crate::module_builder::resolve_project_config(Path::new(&dir))?;
        eprintln!("DIAG config {:.2}s libs={} exes={} deps={}", t.elapsed().as_secs_f64(), cfg.root_pkg.libs.len(), cfg.root_pkg.exes.len(), cfg.dep_pkgs.len());
        let base = crate::module_builder::pkg_target_base_name(&cfg.root_pkg);
        let keep = |l: &&crate::module_builder::LeanLibConfig| !crate::module_builder::lib_all_roots_missing(&cfg.root_pkg, l) && !crate::module_builder::lib_sources_all_excluded(&cfg.root_pkg, l);
        for l in cfg.root_pkg.libs.iter().filter(keep) {
            if let Some(s) = crate::module_builder::lib_kept_module_seeds(&cfg.root_pkg, l, &base) { eprintln!("DIAG partly excluded {}: {s:?}", l.name); }
        }
        let mut seeds: Vec<String> = cfg.root_pkg.libs.iter().filter(keep)
            .flat_map(|l| crate::module_builder::lib_kept_module_seeds(&cfg.root_pkg, l, &base).unwrap_or_else(|| vec![format!("@{base}/{}", l.name)])).collect();
        seeds.extend(cfg.root_pkg.exes.iter().map(|e| format!("@{base}/{}:default", e.name)));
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

mod check_ownership {
    use super::*;
    use super::output_ownership::{fixture, project, put, read_only};
    use std::os::unix::fs::{symlink, MetadataExt};

    fn git(root: &Path, args: &[&str]) -> Result<()> {
        let git = std::env::var_os("TURBO_LEAN_GIT").unwrap_or_else(|| "git".into());
        let status = Command::new(git).current_dir(root).args(["-c", "maintenance.auto=false", "-c", "gc.auto=0"]).args(args)
            .envs([("GIT_AUTHOR_NAME", "T"), ("GIT_AUTHOR_EMAIL", "t@t"), ("GIT_COMMITTER_NAME", "T"), ("GIT_COMMITTER_EMAIL", "t@t")])
            .status()?;
        anyhow::ensure!(status.success(), "git {args:?}");
        Ok(())
    }
    fn commit(root: &Path) -> Result<()> {
        ["init -q", "add -A", "commit -qm init"].iter().try_for_each(|a| git(root, &a.split(' ').collect::<Vec<_>>()))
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
            commit(&root)?;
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
        commit(&root)?;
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
        let input = ".lake/build/ir/App/Dep.c";
        let root = project(tmp, "b3", &format!("import Lake\nopen Lake DSL\npackage app where\n  buildDir := \"out\"\n\
            input_file hand where\n  path := \"{input}\"\nlean_lib App where\n  needs := #[hand]\n"),
            &[("App.lean", "import App.Dep\n"), ("App/Dep.lean", "theorem t : 1 = 1 := sorry\n"), (input, "hand")])?;
        read_only(&root.join(input))?;
        let mut store = TurboStore::open(Some(&root.join(".store")))?;
        commit(&root)?;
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
        let _cleanup = crate::pack::tests::RemoveOnDrop(dir.clone());
        let root = dir.canonicalize()?;
        let fallback = root.join(".lake/build/lib/lean");
        let extra = root.join(".lake/packages/extra/.lake/build/lib/lean");
        fs::create_dir_all(&fallback)?;
        fs::create_dir_all(&extra)?;
        fs::create_dir_all(root.join(".lake/packages/missing"))?;
        assert!(collect_project_lean_lib_dirs(Path::new(""))?.is_empty());
        for (raw, prefix) in [("", ""), (".", ""), ("././", ""), ("./out/.", "out")] {
            fs::write(root.join("lakefile.toml"), format!("name = \"app\"\nbuildDir = \"{raw}\"\n"))?;
            fs::write(dep.join("lakefile.lean"), format!("import Lake\nopen Lake DSL\npackage dep where\n  buildDir := \"{raw}\"\n"))?;
            let rel = Path::new(prefix).join("lib/lean");
            let local = root.join(&rel);
            let dependency = dep.canonicalize()?.join(&rel);
            fs::create_dir_all(&local)?;
            fs::create_dir_all(&dependency)?;
            // The collector re-anchors the caller's base through the shared absolutizer,
            // so a dot-spelled base canonicalizes to the root and every served dir is the
            // CANONICAL spelling — a dot supplied by the caller does not survive into the
            // search set (one spelling for the cache key, the hashes and Lean alike), and
            // buildDir never adds one.
            let base = root.join(".");
            let dirs = collect_project_lean_lib_dirs(&base)?;
            let expected = [
                local.clone(),
                fallback.clone(),
                dependency.clone(),
                extra.clone(),
            ];
            assert_eq!(dirs.iter().map(|(p, _)| p.as_os_str()).collect::<Vec<_>>(), expected.each_ref().map(|p| p.as_os_str()));
            let paths = [&local, &fallback, &dependency, &extra].map(|p| p.to_str().unwrap());
            let env = spawn_lake_env(&root)?;
            let remote = resolve_remote_lean_path(&root, None);
            for rendered in [&env["LEAN_PATH"], &remote] {
                assert_eq!(rendered.split(':').take(paths.len()).collect::<Vec<_>>(), paths);
            }
        }
        Ok(())
    }

    /// A cached row that no longer DESERIALIZES heals like one that no longer validates: the
    /// read warns, DELETES the row, and answers a miss, so the resolve falls through to a
    /// fresh spawn instead of failing on the same row forever (eval fails closed on a failed
    /// resolve now, so a corrupt row must not be a permanent break). Real SQLite errors stay
    /// fatal; this covers only the row's own JSON.
    #[test]
    fn an_unreadable_cached_lake_env_row_heals_to_a_miss() -> Result<()> {
        let fixture_root = crate::pack::tests::session_fixture_root();
        let dir = fixture_root.join(format!("lakeenv-corrupt-{}", crate::pack::next_tmp_id()));
        fs::create_dir_all(&dir)?;
        let _cleanup = crate::pack::tests::RemoveOnDrop(dir.clone());
        let store = TurboStore::open(Some(&dir.join("store")))?;
        store.put_lake_env_raw_for_tests("k", "{not json")?;
        assert!(
            store.get_lake_env("k", &dir)?.is_none(),
            "an unreadable row must read as a miss, not an error"
        );
        assert!(
            store.lake_env_row_bytes_for_tests("k")?.is_none(),
            "the unreadable row must be DELETED by the read, not skipped"
        );
        // A row whose VALUE is not UTF-8 text (a BLOB writer, an encoding fault) heals the
        // same way: the byte-tolerant read warns, DELETES by byte compare, and answers a
        // miss — the plain String column read made exactly this row a PERMANENT error, and
        // a string-compare delete never matches a BLOB, so the row re-warned forever.
        store.put_lake_env_bytes_for_tests("kb", b"\xff\xfe-not-utf8")?;
        assert!(
            store.get_lake_env("kb", &dir)?.is_none(),
            "a non-UTF-8 BLOB row must read as a miss, not an error"
        );
        assert!(
            store.lake_env_row_bytes_for_tests("kb")?.is_none(),
            "the non-UTF-8 row must be DELETED by the read (the byte-compare delete must stick)"
        );
        // Control: a readable row still reads, and stays. All three spawn keys: the read
        // below goes through the gated accessor, whose form check requires them.
        store.put_lake_env_raw_for_tests(
            "ctl",
            "{\"LEAN_PATH\":\"/abs\",\"LEAN_SRC_PATH\":\"/src\",\"LD_LIBRARY_PATH\":\"/ld\"}",
        )?;
        assert_eq!(
            store
                .get_lake_env("ctl", &dir)?
                .and_then(|row| row.cache_form_lean_path().map(str::to_owned))
                .as_deref(),
            Some("/abs"),
            "control: a readable row must survive its read"
        );
        assert!(store.lake_env_row_bytes_for_tests("ctl")?.is_some());
        Ok(())
    }

    /// Create symlink `<base>/<link>` pointing at a fresh CHILD of `base` whose name is
    /// `prefix` plus one non-UTF-8 byte, returning that target path (dangling until the
    /// test creates it). The one fixture shape every non-representable-path test shares:
    /// the link's own name stays valid, so only the TARGET's spelling can trip a
    /// conversion.
    /// Linux-only, not cfg(unix): macOS filesystems refuse the non-UTF-8 fixture name at
    /// `create_dir_all`, so the plant itself cannot exist there (every caller is gated
    /// the same way).
    #[cfg(target_os = "linux")]
    fn symlink_to_non_utf8_dir(base: &Path, prefix: &[u8], link: &str) -> Result<PathBuf> {
        use std::os::unix::ffi::OsStrExt;
        let mut raw = base.as_os_str().as_bytes().to_vec();
        raw.push(b'/');
        raw.extend_from_slice(prefix);
        raw.push(0xff);
        let target = PathBuf::from(std::ffi::OsStr::from_bytes(&raw));
        std::os::unix::fs::symlink(&target, base.join(link))?;
        Ok(target)
    }

    /// One heal-family fixture: a real minimal project (toolchain required), its own store,
    /// the project key and staging-copy path, with the env lock HELD and `LEAN_PATH` /
    /// `TURBO_LEAN_DAEMON` cleared for the holding test's duration. Each heal family runs as
    /// its own test over a fresh fixture, so no family inherits a sibling's leftover row,
    /// staging copy or disk damage, and a red names its family in the test name. Field order
    /// is drop order: the env restores drop before the lock releases.
    #[cfg(unix)]
    struct HealFixture {
        dir: PathBuf,
        store: TurboStore,
        key: String,
        shm_env_path: PathBuf,
        seeded: HashMap<String, String>,
        lib: PathBuf,
        // Env guards drop in EXACT REVERSE CREATION order — `_extra_unsets` (created
        // last) is declared first and stored reversed, since a `Vec` drops its elements
        // front to back. Stack discipline makes a repeated variable harmless at any
        // position: each drop restores the value the previous guard captured, ending at
        // the original, so no duplicate assert is needed (and none would survive
        // `--release` anyway).
        _extra_unsets: Vec<crate::pack::tests::ScopedEnvVar>,
        _restore_dm: crate::pack::tests::ScopedEnvVar,
        _restore_lp: crate::pack::tests::ScopedEnvVar,
        _shm_cleanup: crate::pack::tests::RemoveFileOnDrop,
        _cleanup: crate::pack::tests::RemoveOnDrop,
        _env_guard: std::sync::MutexGuard<'static, ()>,
    }

    #[cfg(unix)]
    impl HealFixture {
        /// None = the toolchain is not installed (the SKIP already printed).
        fn new(slug: &str) -> Result<Option<Self>> {
            Self::with_extra_unsets(slug, &[])
        }

        /// `extra_unsets`: variables the test will set or read beyond the fixture's own two,
        /// unset here UNDER THE SAME ENV LOCK (so the seeding spawn below cannot read a
        /// leftover value either) and restored when the fixture drops.
        fn with_extra_unsets(slug: &str, extra_unsets: &[&'static str]) -> Result<Option<Self>> {
            Self::build(slug, extra_unsets, true)
        }

        /// The FRESH-CLONE shape: no `.lake` exists when the seeding spawn runs, so the
        /// project lib dir is collected UNBUILT — the collector must still push it, since
        /// the cached row's key does not change when the project later builds.
        fn fresh_clone(slug: &str) -> Result<Option<Self>> {
            Self::build(slug, &[], false)
        }

        fn build(
            slug: &str,
            extra_unsets: &[&'static str],
            create_built_lib: bool,
        ) -> Result<Option<Self>> {
            // Bound before the env lock: `session_fixture_root` takes that lock on first use.
            let fixture_root = crate::pack::tests::session_fixture_root();
            let dir = fixture_root.join(format!("lakeenv-{slug}-{}", crate::pack::next_tmp_id()));
            if create_built_lib {
                fs::create_dir_all(dir.join(".lake/build/lib/lean"))?;
                fs::create_dir_all(dir.join(".lake/packages"))?;
            }
            fs::create_dir_all(dir.join("caller/ext"))?;
            let cleanup = crate::pack::tests::RemoveOnDrop(dir.clone());
            fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
            fs::write(
                dir.join("lakefile.toml"),
                "name = \"app\"\n[[lean_lib]]\nname = \"App\"\n",
            )?;
            fs::write(dir.join("App.lean"), "def appValue : Nat := 1\n")?;
            let dir = dir.canonicalize()?;
            let env_guard = crate::pack::tests::env_test_lock()
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            let restore_lp = crate::pack::tests::ScopedEnvVar::unset("LEAN_PATH");
            let restore_dm = crate::pack::tests::ScopedEnvVar::unset("TURBO_LEAN_DAEMON");
            // Stored REVERSED so the struct's declaration order (see the field comment)
            // drops every env guard in exact reverse creation order — a repeated
            // variable, here or against the fixture's own two, then restores through
            // its intermediate captures to the original, no assert needed.
            let mut extra: Vec<crate::pack::tests::ScopedEnvVar> = extra_unsets
                .iter()
                .map(|v| crate::pack::tests::ScopedEnvVar::unset(v))
                .collect();
            extra.reverse();
            if !crate::pack::tests::skip_unless_toolchain(&dir) {
                return Ok(None);
            }
            let store = TurboStore::open(Some(&dir.join("store")))?;
            let lib = dir.join(".lake/build/lib/lean");
            let seeded = spawn_lake_env(&dir)?;
            // A PRODUCT assert, although it fires during fixture setup: this is the real
            // spawn's output. Only the `fresh_clone` fixture (no pre-created `.lake`)
            // can trip an absent-dir early return in the collector here; in the built
            // fixtures the dir exists, so a failure points at the collector's dir
            // derivation (buildDir/lean_lib_dir resolution), not the fresh-clone rule.
            assert!(
                std::env::split_paths(&seeded["LEAN_PATH"]).any(|p| p == lib),
                "the spawn did not put the project lib dir on LEAN_PATH (an absent-dir \
                 early return if this fixture is fresh-clone, a dir-derivation change \
                 otherwise): {}",
                seeded["LEAN_PATH"]
            );
            let key = TurboStore::compute_lake_env_key(&dir);
            let shm_env_path = lake_env_shm_path(&store, &key);
            let shm_cleanup = crate::pack::tests::RemoveFileOnDrop(shm_env_path.clone());
            Ok(Some(Self {
                dir,
                store,
                key,
                shm_env_path,
                seeded,
                lib,
                _restore_lp: restore_lp,
                _restore_dm: restore_dm,
                _extra_unsets: extra,
                _shm_cleanup: shm_cleanup,
                _cleanup: cleanup,
                _env_guard: env_guard,
            }))
        }

        /// Plant a raw SQLite row and remove any staging copy an earlier fresh spawn wrote
        /// (production deliberately ignores that write's outcome): a valid copy there would
        /// serve after the SQLite discard and re-seed the row from the shm promote, while
        /// the heal asserts mean to pin the FRESH-SPAWN floor. No exists assert on the
        /// copy, which would tie the tests to a best-effort write.
        fn plant(&self, map: HashMap<String, String>) -> Result<()> {
            let _ = fs::remove_file(&self.shm_env_path);
            self.store
                .put_lake_env(&self.key, &CacheFormLakeEnv::from_raw_for_tests(map))
        }

        /// Re-derive the cache key and staging path from the project AS IT NOW IS: the
        /// key hashes the config files (`lake-manifest.json` included), so a test that
        /// writes one after the fixture's build must assert against THESE — the fixture's
        /// snapshot (`self.key`, `self.shm_env_path`) names a row and a staging copy no
        /// post-write resolve touches, and a never-persisted assert over the snapshot can
        /// never fail. Linux-gated with its only callers (the non-UTF-8 manifest tests):
        /// the fixture itself is `cfg(unix)`, so on macOS an unix-gated method with no
        /// caller is a dead-code warning, a build failure under `-D warnings`.
        #[cfg(target_os = "linux")]
        fn current_key(&self) -> (String, PathBuf) {
            let key = TurboStore::compute_lake_env_key(&self.dir);
            let shm = lake_env_shm_path(&self.store, &key);
            (key, shm)
        }
    }

    /// A FRESH CLONE's resolve caches the project lib dir even though nothing is built
    /// yet: the cache key (build epoch + project dir + config bytes) does not change when
    /// the project builds, and `resolve_or_share_lake_env` serves the SQLite row first, so
    /// a toolchain-only row from a pre-build spawn — whose every entry keeps validating —
    /// would freeze until the lakefile changed. The fixture's own seeding assert covers
    /// the spawn half (the unbuilt lib dir is on the spawned `LEAN_PATH`); this pin covers
    /// the CACHED half. Red when the collector regrows an absent-dir early return, under
    /// which the spawn omits the dir and the row freezes without it — that regression
    /// surfaces FIRST as THIS fixture's seeding assert (a product failure, as its message
    /// says). Only here: the built fixtures (`HealFixture::new`) pre-create the lib dir,
    /// so their seeding spawns never meet an absent dir.
    #[cfg(unix)]
    #[test]
    fn fresh_clone_spawn_caches_the_unbuilt_project_lib_dir() -> Result<()> {
        let Some(fx) = HealFixture::fresh_clone("freshclone")? else {
            return Ok(());
        };
        assert!(
            !fx.lib.is_dir(),
            "fixture: the project lib dir must not exist yet (the fresh-clone shape)"
        );
        let _ = fs::remove_file(&fx.shm_env_path);
        let served = resolve_or_share_lake_env(&fx.store, &fx.dir, &fx.key)?;
        assert!(
            std::env::split_paths(&served["LEAN_PATH"]).any(|p| p == fx.lib),
            "the served env must carry the unbuilt project lib dir: {}",
            served["LEAN_PATH"]
        );
        let row = fx
            .store
            .get_lake_env(&fx.key, &fx.dir)?
            .expect("the resolve cached a row");
        assert!(
            row.cache_form_map()["LEAN_PATH"]
                .split(':')
                .any(|e| Path::new(e) == fx.lib),
            "the CACHED row must carry the unbuilt project lib dir: {:?}",
            row.cache_form_map().get("LEAN_PATH")
        );
        Ok(())
    }

    /// The SHARED-MEMORY heal arm, pinned at its own tier: `HealFixture::plant` removes
    /// the staging copy before poisoning the SQLite row, so every plant-family pin
    /// exercises the DURABLE arm and an invalid staging copy had no direct pin. The plant
    /// PARSES but fails the cache form (a relative `LEAN_PATH` entry): an UNPARSABLE copy
    /// never reaches the shm validation arm at all (the parse `if let` skips it silently
    /// and the fresh spawn's re-seed overwrites it), so this is the shape that drives the
    /// shm DISCARD. It must be discarded (never served, never a permanent error) with the
    /// resolve falling through to the fresh spawn, and the fresh arm re-seeds the staging
    /// copy from the CHECKED map — best-effort by design (the fixture's own plant doc), so
    /// the post-state accepts replaced OR removed, and only the planted invalid map
    /// surviving would fail. The discard warning's text is covered end to end by the
    /// lifecycle gate test, whose non-warning filter exists because that warning prints;
    /// in-process the state transitions and the SERVED CONTENT are the pin.
    #[cfg(unix)]
    #[test]
    fn an_invalid_shared_memory_copy_heals_to_a_miss() -> Result<()> {
        let Some(fx) = HealFixture::new("shmheal")? else {
            return Ok(());
        };
        let mut bad = fx.seeded.clone();
        bad.insert("LEAN_PATH".to_string(), "relative/dir".to_string());
        fs::write(&fx.shm_env_path, serde_json::to_vec(&bad)?)?;
        let (env, hit) = resolve_lake_env(&fx.store, &fx.dir)?;
        // `hit` is true only when the SQLITE tier answered (the shm and fresh arms both
        // report false), so this rules out a durable row materializing — it cannot catch
        // the shm copy being served. The SERVED-CONTENT asserts below carry that pin.
        assert!(!hit, "no SQLite row exists, so no tier may answer as a durable hit");
        // SERVED CONTENT, not only the flag: the fresh spawn's absolute lib dir is on
        // the served path, and the planted relative entry is not.
        assert!(
            std::env::split_paths(&env["LEAN_PATH"]).any(|p| p == fx.lib),
            "the resolve must fall through to a fresh spawn serving the project lib dir: {}",
            env["LEAN_PATH"]
        );
        assert!(
            !std::env::split_paths(&env["LEAN_PATH"]).any(|p| p == Path::new("relative/dir")),
            "the planted relative entry must not be served: {}",
            env["LEAN_PATH"]
        );
        match fs::read(&fx.shm_env_path) {
            Ok(bytes) => {
                let reseeded: HashMap<String, String> = serde_json::from_slice(&bytes)
                    .expect("the re-seeded staging copy parses as the checked map");
                assert_ne!(
                    reseeded.get("LEAN_PATH").map(String::as_str),
                    Some("relative/dir"),
                    "the invalid staging copy must not survive the heal"
                );
            }
            Err(_) => {
                // Discarded, and the best-effort re-seed did not land: healed either way.
            }
        }
        Ok(())
    }

    /// Control for the heal families: a clean seeded row is served as a hit, and the spawn
    /// it came from emitted absolute entries only.
    #[cfg(unix)]
    #[test]
    fn cached_lake_env_control_hit_serves_the_seeded_row() -> Result<()> {
        let Some(fx) = HealFixture::new("heal-ctl")? else { return Ok(()) };
        for p in std::env::split_paths(&fx.seeded["LEAN_PATH"]) {
            assert!(
                p.is_absolute(),
                "spawn_lake_env must emit absolute entries: {}",
                p.display()
            );
        }
        fx.plant(fx.seeded.clone())?;
        let (served, hit) = resolve_lake_env(&fx.store, &fx.dir)?;
        assert!(hit, "the seeded env must be served from the SQLite cache");
        assert!(
            std::env::split_paths(&served["LEAN_PATH"]).any(|p| p == fx.lib),
            "the clean cached entry must be served: {}",
            served["LEAN_PATH"]
        );
        Ok(())
    }

    /// A cached entry that has since become a symlink to a non-UTF-8 dir ends in a FAILING
    /// resolve — the hit re-validates, the bad row is discarded, and the fresh spawn rejects
    /// the project, which really is bad on disk — with the row read back absent, whether or
    /// not the caller has a `LEAN_PATH` set. The user-visible half lives in
    /// `tests/daemon_lifecycle.rs` (`eval_fails_closed_when_the_project_lake_env_does_not_resolve`).
    /// Linux-only, not cfg(unix): macOS filesystems refuse the non-UTF-8 fixture name at
    /// `create_dir_all`, so the plant itself cannot exist there.
    #[cfg(target_os = "linux")]
    #[test]
    fn cached_lake_env_heals_a_symlinked_non_utf8_lib_entry() -> Result<()> {
        let Some(fx) = HealFixture::new("heal-utf8")? else { return Ok(()) };
        fx.plant(fx.seeded.clone())?;
        fs::remove_dir(&fx.lib)?;
        let non_utf8 =
            symlink_to_non_utf8_dir(&fx.dir, b"lib_", ".lake/build/lib/lean")?;
        fs::create_dir_all(&non_utf8)?;
        // With no caller LEAN_PATH: fail-closed held, with the row healed away.
        let err = resolve_lake_env(&fx.store, &fx.dir)
            .expect_err("the project with a non-UTF-8 lib target must be rejected");
        let msg = format!("{err:#}");
        assert!(msg.contains("non-UTF8 LEAN_PATH is unsupported"), "{msg}");
        assert!(
            fx.store.get_lake_env(&fx.key, &fx.dir)?.is_none(),
            "the invalid cached row must be discarded by the failed resolve"
        );
        // With a caller LEAN_PATH: the same rejection on a bad HIT. The bad row is
        // re-planted first (the no-caller phase deleted it), so this exercises
        // hit-validate-heal with a caller set, not only the fresh-spawn floor.
        fx.plant(fx.seeded.clone())?;
        std::env::set_var("LEAN_PATH", fx.dir.join("caller/ext"));
        let err = resolve_lake_env(&fx.store, &fx.dir)
            .expect_err("with a caller LEAN_PATH the bad project must still be rejected");
        std::env::remove_var("LEAN_PATH");
        assert!(
            format!("{err:#}").contains("non-UTF8 LEAN_PATH is unsupported"),
            "{err:#}"
        );
        assert!(
            fx.store.get_lake_env(&fx.key, &fx.dir)?.is_none(),
            "the caller-set heal must also discard the invalid row"
        );
        Ok(())
    }

    /// A RELATIVE cached `LEAN_PATH` entry — bad row, healthy disk — self-heals: the row is
    /// discarded (a served env keeps its raw strings, so no cwd could make the check honest)
    /// and a fresh spawn re-seeds the cache, so the resolve SUCCEEDS and the stored row is
    /// absolute again. (Which check rejects the row first — the form check or the validator,
    /// whose relative-entry messages share their wording — is an internal order this test
    /// deliberately does not observe; the VALIDATOR's own message is pinned by
    /// `serving_a_lake_env_validates_without_a_toolchain`.)
    #[cfg(unix)]
    #[test]
    fn cached_lake_env_heals_a_relative_lean_path_entry() -> Result<()> {
        let Some(fx) = HealFixture::new("heal-rel")? else { return Ok(()) };
        let mut rel_env = fx.seeded.clone();
        rel_env.insert("LEAN_PATH".to_string(), "rel/lib".to_string());
        fx.plant(rel_env)?;
        let (healed, healed_hit) = resolve_lake_env(&fx.store, &fx.dir)?;
        assert!(
            !healed_hit,
            "the healed resolve must come from a fresh spawn, not the bad row"
        );
        assert!(
            std::env::split_paths(&healed["LEAN_PATH"]).any(|p| p == fx.lib),
            "the healed resolve must serve the project lib dir: {}",
            healed["LEAN_PATH"]
        );
        let row = fx
            .store
            .get_lake_env(&fx.key, &fx.dir)?
            .expect("the heal must re-seed the cache from the fresh spawn");
        assert!(
            std::env::split_paths(&row.cache_form_map()["LEAN_PATH"]).all(|p| p.is_absolute()),
            "the re-seeded row must be absolute: {}",
            row.cache_form_map()["LEAN_PATH"]
        );
        Ok(())
    }

    /// A hit under a DELETED process cwd survives it the way a miss does: the hit still
    /// serves, because the project half reads no cwd, and an all-absolute caller
    /// `LEAN_PATH` merges without one too.
    #[cfg(unix)]
    #[test]
    fn cached_lake_env_hit_survives_a_deleted_cwd() -> Result<()> {
        let Some(fx) = HealFixture::new("heal-cwd")? else { return Ok(()) };
        fx.plant(fx.seeded.clone())?;
        let cwd_guard = crate::pack::tests::ScopedCwd::new()?;
        let doomed = fx.dir.join("doomed-cwd");
        fs::create_dir_all(&doomed)?;
        std::env::set_current_dir(&doomed)?;
        fs::remove_dir(&doomed)?;
        let served_res = resolve_lake_env(&fx.store, &fx.dir);
        std::env::set_var("LEAN_PATH", fx.dir.join("caller/ext"));
        let served_caller_res = resolve_lake_env(&fx.store, &fx.dir);
        std::env::remove_var("LEAN_PATH");
        // The remote read under the same deleted cwd: its anchor base is read once and
        // tolerantly, so an all-absolute cached row still builds a real path — and its hit
        // flag derives from the resolve SUCCEEDING, so a flag of true with a sentinel path
        // cannot happen (the per-entry base read used to fail the whole build here while the
        // flag still reported the row).
        let remote_res = remote_lean_path_from_store(&fx.store, &fx.dir, true);
        drop(cwd_guard);
        let (remote_hit, remote_path) = remote_res?;
        assert!(
            remote_hit,
            "the checked row must count as a hit under a deleted cwd"
        );
        // Assert an entry ONLY the row carries: the remote builder's collector adds the
        // project lib on its own, so `fx.lib` would pass even with the cached row ignored;
        // the toolchain entry reaches the remote path only through the seeded row.
        let row_only_entry = std::env::split_paths(&fx.seeded["LEAN_PATH"])
            .find(|p| *p != fx.lib)
            .expect("the seeded row carries a toolchain entry beside the project lib");
        assert!(
            remote_path.contains(row_only_entry.to_str().expect("fixture path is UTF-8")),
            "the remote path must carry an entry only the cached ROW holds (the toolchain lib) under a deleted cwd: {remote_path}"
        );
        let (served, hit) = served_res?;
        assert!(hit, "the seeded env must be served from the cache under a deleted cwd");
        assert!(
            std::env::split_paths(&served["LEAN_PATH"]).any(|p| p == fx.lib),
            "the absolute cached entry must survive a deleted cwd: {}",
            served["LEAN_PATH"]
        );
        let (served_caller, hit_caller) = served_caller_res?;
        assert!(hit_caller, "the caller-merge hit must also survive a deleted cwd");
        assert!(
            std::env::split_paths(&served_caller["LEAN_PATH"])
                .any(|p| p == fx.dir.join("caller/ext")),
            "an absolute caller entry must merge under a deleted cwd: {}",
            served_caller["LEAN_PATH"]
        );
        Ok(())
    }

    /// The remote resolvers run the WHOLE project-dir rule (`absolute_project_dir`), not
    /// only its `:` check: a RELATIVE spelling derives to the same absolute dir — and so
    /// the same store KEY and the same path — the resolver side uses. A store read keyed
    /// from the raw spelling would miss its own row while the impl walks the raw dir:
    /// two spellings of one project inside one read.
    #[cfg(unix)]
    #[test]
    fn remote_path_derives_a_relative_project_dir() -> Result<()> {
        let Some(fx) = HealFixture::new("remote-rel")? else { return Ok(()) };
        fx.plant(fx.seeded.clone())?;
        let cwd_guard = crate::pack::tests::ScopedCwd::new()?;
        std::env::set_current_dir(fx.dir.parent().expect("the fixture dir has a parent"))?;
        let rel = PathBuf::from(fx.dir.file_name().expect("the fixture dir has a name"));
        let rel_res = remote_lean_path_from_store(&fx.store, &rel, true);
        let abs_res = remote_lean_path_from_store(&fx.store, &fx.dir, true);
        drop(cwd_guard);
        let (rel_hit, rel_path) = rel_res?;
        let (abs_hit, abs_path) = abs_res?;
        assert!(abs_hit, "control: the absolute spelling must hit the seeded row");
        assert!(
            rel_hit,
            "the RELATIVE spelling must hit the same row (one derivation rule for the key and the path)"
        );
        assert_eq!(
            rel_path, abs_path,
            "one project, one remote path, whatever the spelling"
        );
        Ok(())
    }

    /// A DECLARED dependency that is ABSENT on disk cannot poison the remote path,
    /// whatever its name: the collector VALIDATES every entry and consults existence only
    /// to pick a FAILING entry's disposition, so a `:`-carrying declared dir that does not
    /// exist is skipped with the once warning — and once that dir EXISTS, the SAME entry
    /// takes the hard arm, the declared rule being about dirs that would actually serve.
    #[cfg(unix)]
    #[test]
    fn absent_declared_dir_with_a_bad_name_never_degrades_the_remote_path() -> Result<()> {
        let Some(fx) = HealFixture::new("remote-absent")? else { return Ok(()) };
        fs::write(
            fx.dir.join("lake-manifest.json"),
            r#"{"version":7,"packagesDir":".lake/packages","packages":[{"type":"git","name":"bad:name","inherited":false,"scope":""}]}"#,
        )?;
        let lp = try_resolve_remote_lean_path(&fx.dir, None)?;
        assert!(
            lp.contains(fx.lib.to_str().expect("fixture path is UTF-8")),
            "the remote path must keep serving the project lib beside an absent bad-name declared dir: {lp}"
        );
        // The EXISTING half: the remote path re-collects per call (nothing is persisted
        // for it), so once the declared dir is really on disk the same entry runs the
        // HARD arm — and the refusal names the dir, proving the manifest was parsed and
        // the failure is the declared entry's, not a scan stray's.
        fs::create_dir_all(fx.dir.join(".lake/packages/bad:name/.lake/build/lib/lean"))?;
        let err = try_resolve_remote_lean_path(&fx.dir, None)
            .expect_err("an EXISTING bad-name declared dir must fail the remote path hard");
        assert!(
            format!("{err:#}").contains("bad:name"),
            "the hard refusal must name the declared dir: {err:#}"
        );
        Ok(())
    }

    /// A cached row whose `LD_LIBRARY_PATH` entry is RELATIVE heals the same way the
    /// LEAN_PATH one does: the cache-form check runs on every path-list variable at the hit,
    /// so SQLite cannot keep serving what the shared-memory promote would reject (the churn
    /// case).
    #[cfg(unix)]
    #[test]
    fn cached_lake_env_heals_a_relative_ld_entry() -> Result<()> {
        let Some(fx) = HealFixture::new("heal-ld")? else { return Ok(()) };
        let mut rel_ld = fx.seeded.clone();
        rel_ld.insert("LD_LIBRARY_PATH".to_string(), "rel/lib".to_string());
        fx.plant(rel_ld)?;
        let (_, ld_hit) = resolve_lake_env(&fx.store, &fx.dir)?;
        assert!(
            !ld_hit,
            "a relative cached LD_LIBRARY_PATH entry must heal to a fresh spawn, not serve as a hit"
        );
        let row = fx
            .store
            .get_lake_env(&fx.key, &fx.dir)?
            .expect("the LD heal must re-seed the cache from the fresh spawn");
        assert!(
            std::env::split_paths(&row.cache_form_map()["LD_LIBRARY_PATH"])
                .all(|p| p.is_absolute()),
            "the re-seeded row's LD_LIBRARY_PATH must be absolute: {}",
            row.cache_form_map()["LD_LIBRARY_PATH"]
        );
        Ok(())
    }

    /// An LD entry the LOADER would re-split on `;` heals too: ld.so treats `;` as a
    /// separator like `:`, so `/abs;rel` is two loader entries (one relative) and the
    /// cache-form check splits the way the consumer does (`path_list_separators`).
    #[cfg(unix)]
    #[test]
    fn cached_lake_env_heals_a_semicolon_ld_entry() -> Result<()> {
        let Some(fx) = HealFixture::new("heal-semi")? else { return Ok(()) };
        let mut semi_ld = fx.seeded.clone();
        semi_ld.insert(
            "LD_LIBRARY_PATH".to_string(),
            format!("{};rel", fx.dir.display()),
        );
        fx.plant(semi_ld)?;
        let (_, semi_hit) = resolve_lake_env(&fx.store, &fx.dir)?;
        assert!(
            !semi_hit,
            "a cached LD entry the loader would split on ';' must heal, not serve as a hit"
        );
        Ok(())
    }

    /// Rows no spawn produces must not serve as permanent hits: `{}` (a foreign or truncated
    /// row) deserializes fine, `validate_project_lean_path_entries` returns Ok on a missing
    /// LEAN_PATH, and the shm tier skips empty maps — so without the form check's presence
    /// rule the SQLite tier would serve such a row forever, the heal never firing. The same
    /// presence-and-shape rule catches a keyless row, the fully empty row, and a row whose
    /// value carries an EMPTY ELEMENT (`/a::/b`): Lean's own search-path parse keeps an
    /// empty element, turning a module lookup through it into a relative path against the
    /// cwd, and no spawn joins one.
    #[cfg(unix)]
    #[test]
    fn cached_lake_env_heals_keyless_empty_and_empty_element_rows() -> Result<()> {
        let Some(fx) = HealFixture::new("heal-keys")? else { return Ok(()) };
        let mut keyless = fx.seeded.clone();
        keyless.remove("LEAN_PATH");
        fx.plant(keyless)?;
        let (_, keyless_hit) = resolve_lake_env(&fx.store, &fx.dir)?;
        assert!(
            !keyless_hit,
            "a cached row missing LEAN_PATH must heal to a fresh spawn, not serve as a hit"
        );
        let row = fx
            .store
            .get_lake_env(&fx.key, &fx.dir)?
            .expect("the keyless heal must re-seed the cache from the fresh spawn");
        for var in ["LEAN_PATH", "LEAN_SRC_PATH", "LD_LIBRARY_PATH"] {
            assert!(
                row.cache_form_map().get(var).is_some_and(|v| !v.is_empty()),
                "the re-seeded row must carry a non-empty `{var}`"
            );
        }
        // The fully EMPTY row, the exact shape a foreign writer's `{}` takes.
        fx.plant(HashMap::new())?;
        let (_, empty_hit) = resolve_lake_env(&fx.store, &fx.dir)?;
        assert!(
            !empty_hit,
            "an empty cached row must heal to a fresh spawn, not serve as a hit"
        );
        // The EMPTY-ELEMENT row: present, non-empty value, every named entry absolute — only
        // the empty element between the separators is wrong, and it must not serve.
        let mut empty_element = fx.seeded.clone();
        let lib_entry = fx.lib.display().to_string();
        empty_element.insert("LEAN_PATH".to_string(), format!("{lib_entry}::{lib_entry}"));
        fx.plant(empty_element)?;
        let (_, element_hit) = resolve_lake_env(&fx.store, &fx.dir)?;
        assert!(
            !element_hit,
            "a cached row with an empty LEAN_PATH element must heal, not serve as a hit"
        );
        // The FOREIGN-KEY row: well-formed path variables plus a key no spawn produces
        // (`LD_PRELOAD` here — an injected loader, the hostile shape; a stale serve-time
        // `LEAN_STACK_SIZE_KB` from an older version heals the same way).
        // `check_cache_form` is the one gate between a planted row and the env that runs
        // Lean, and the serve-side sanitize/apply overwrite only their OWN keys, so a
        // tolerated foreign key would ride the served env untouched. The staging
        // namespace is verified-private (0700, euid-owned), so this is the belt behind
        // that wall.
        let mut foreign = fx.seeded.clone();
        foreign.insert("LD_PRELOAD".to_string(), "/x.so".to_string());
        fx.plant(foreign)?;
        let (_, foreign_hit) = resolve_lake_env(&fx.store, &fx.dir)?;
        assert!(
            !foreign_hit,
            "a cached row carrying a key no spawn produces must heal, not serve as a hit"
        );
        // The one legitimate EMPTY: a present-but-empty LD_LIBRARY_PATH VALUE is a real
        // spawn product (a checkout whose every candidate LD dir the gate drops joins an
        // empty part list), so such a row SERVES as a hit instead of healing — the heal is
        // for what no spawn produces, and this is not that.
        let mut empty_ld = fx.seeded.clone();
        empty_ld.insert("LD_LIBRARY_PATH".to_string(), String::new());
        fx.plant(empty_ld)?;
        let (_, empty_ld_hit) = resolve_lake_env(&fx.store, &fx.dir)?;
        assert!(
            empty_ld_hit,
            "a present-but-empty LD_LIBRARY_PATH is a spawn product and must serve as a hit"
        );
        Ok(())
    }

    /// A project dir carrying `;` spawns: Lean splits only on `:`, so its LEAN_PATH entries
    /// serve whole, while every `LD_LIBRARY_PATH` push derived from it is DROPPED one by one
    /// (ld.so splits on `;` too, so such an entry would fragment into a relative tail) —
    /// instead of the whole resolve failing, which is what `:` still does at the front door
    /// (`absolute_project_dir_never_returns_relative` pins that half).
    #[cfg(unix)]
    #[test]
    fn spawn_keeps_lean_path_and_drops_ld_entries_under_a_semicolon_project() -> Result<()> {
        let Some(fx) = HealFixture::new("semi;proj")? else { return Ok(()) };
        assert!(
            fx.dir.display().to_string().contains(';'),
            "fixture: the project path must carry a `;`"
        );
        assert!(
            std::env::split_paths(&fx.seeded["LEAN_PATH"]).any(|p| p == fx.lib),
            "the `;` project's own lib entry must stay on LEAN_PATH: {}",
            fx.seeded["LEAN_PATH"]
        );
        assert!(
            !fx.seeded["LD_LIBRARY_PATH"].contains(';'),
            "every `;`-carrying LD entry must be dropped, not served to the loader: {}",
            fx.seeded["LD_LIBRARY_PATH"]
        );
        // The toolchain's own LD entries survive the drop: only the unforwardable ones go.
        assert!(
            !fx.seeded["LD_LIBRARY_PATH"].is_empty(),
            "the drop must not empty the toolchain LD entries"
        );
        // The resolve-level pin: the `;` project's spawn product must RESOLVE end to end —
        // its cache form is valid even where the drop empties a variable — and the row that
        // resolve persisted must serve the next resolve as a SQLite hit. (No resolve has run
        // yet, so no staging copy exists — the seeding spawn writes none; only a resolve's
        // fresh arm does — and the remove is a belt that makes the fresh-spawn arm provable.)
        let _ = fs::remove_file(&fx.shm_env_path);
        let (served, first_hit) = resolve_lake_env(&fx.store, &fx.dir)?;
        assert!(
            !first_hit,
            "the `;` project's first resolve is a fresh spawn, not a hit"
        );
        assert!(
            std::env::split_paths(&served["LEAN_PATH"]).any(|p| p == fx.lib),
            "the `;` project's fresh resolve must serve its lib entry: {}",
            served["LEAN_PATH"]
        );
        let (_, second_hit) = resolve_lake_env(&fx.store, &fx.dir)?;
        assert!(
            second_hit,
            "the `;` project's persisted row must serve the second resolve as a hit"
        );
        Ok(())
    }

    /// The real serve half, for toolchain-free pinning: the project-entry validation, then
    /// the serve body (`finish_serve_untied`, the SHARED body `into_served` runs), not a
    /// hand-built copy that could drift from it. A real hit ALSO runs `check_cache_form`
    /// before and the toolchain sanitize between — the form check is pinned by the heal
    /// tests and the sanitize (which needs a toolchain) by the cached-tools test, so this
    /// helper deliberately carries neither.
    fn serve(env_map: &mut HashMap<String, String>) -> Result<()> {
        let caller = crate::module_builder::caller_lean_path_utf8()?;
        let pairs = validate_project_lean_path_entries(env_map)?;
        finish_serve_untied(env_map, &pairs, caller.as_deref())
    }

    /// The serve validation is pure filesystem logic, so it is pinned with no toolchain: the
    /// absolute rule, the symlink-to-non-UTF-8 rejection, the nearest-existing-ancestor walk
    /// for an unbuilt leaf, and the deleted-cwd tolerance of both halves.
    /// Linux-only, not cfg(unix): macOS filesystems refuse the non-UTF-8 fixture name at
    /// `create_dir_all`, so the plant itself cannot exist there.
    #[cfg(target_os = "linux")]
    #[test]
    fn serving_a_lake_env_validates_without_a_toolchain() -> Result<()> {
        use std::os::unix::ffi::OsStrExt;
        // Bound before the env lock: `session_fixture_root` takes that lock on first use,
        // and a fixture under the SHARED temp dir races the audit_spec tests, which point
        // TMPDIR at a directory they later delete (see pack/tests.rs).
        let fixture_root = crate::pack::tests::session_fixture_root();
        let dir = fixture_root.join(format!("serve-noolc-{}", crate::pack::next_tmp_id()));
        fs::create_dir_all(dir.join("good"))?;
        fs::create_dir_all(dir.join("caller"))?;
        let _cleanup = crate::pack::tests::RemoveOnDrop(dir.clone());
        let dir = dir.canonicalize()?;
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _restore_lp = crate::pack::tests::ScopedEnvVar::unset("LEAN_PATH");
        let _restore_dm = crate::pack::tests::ScopedEnvVar::unset("TURBO_LEAN_DAEMON");
        let good = dir.join("good");
        // Control: an absolute, existing entry is served as is with no caller LEAN_PATH.
        let mut env = HashMap::from([(
            "LEAN_PATH".to_string(),
            good.to_string_lossy().into_owned(),
        )]);
        serve(&mut env)?;
        assert_eq!(env["LEAN_PATH"], good.to_string_lossy());
        // A relative entry is rejected naming the rule, caller LEAN_PATH or not.
        let mut env = HashMap::from([("LEAN_PATH".to_string(), "rel/lib".to_string())]);
        let msg = format!("{:#}", serve(&mut env).expect_err("relative must fail"));
        assert!(msg.contains("Lake env LEAN_PATH entry must be absolute"), "{msg}");
        assert!(msg.contains("`rel/lib`"), "{msg}");
        // ... and WITH a caller LEAN_PATH set: the project half validates before the caller
        // merge, so an absolute caller entry cannot paper over a relative project entry.
        std::env::set_var("LEAN_PATH", dir.join("caller"));
        let mut env = HashMap::from([("LEAN_PATH".to_string(), "rel/lib".to_string())]);
        let res = serve(&mut env);
        std::env::remove_var("LEAN_PATH");
        let msg = format!("{:#}", res.expect_err("relative must fail with a caller set"));
        assert!(msg.contains("Lake env LEAN_PATH entry must be absolute"), "{msg}");
        // A symlink to a non-UTF-8 dir is rejected.
        let non_utf8 = symlink_to_non_utf8_dir(&dir, b"bad_", "link")?;
        fs::create_dir_all(&non_utf8)?;
        let link = dir.join("link");
        let mut env = HashMap::from([(
            "LEAN_PATH".to_string(),
            link.to_string_lossy().into_owned(),
        )]);
        let msg = format!("{:#}", serve(&mut env).expect_err("bad symlink must fail"));
        assert!(msg.contains("non-UTF8 LEAN_PATH is unsupported"), "{msg}");
        // An entry whose leaf is NOT built yet, behind the same symlink, is rejected through
        // its nearest existing ancestor instead of passing on the canonicalize failure.
        let unbuilt = link.join("lib/lean");
        let mut env = HashMap::from([(
            "LEAN_PATH".to_string(),
            unbuilt.to_string_lossy().into_owned(),
        )]);
        let msg = format!("{:#}", serve(&mut env).expect_err("unbuilt leaf must fail"));
        assert!(msg.contains("non-UTF8 LEAN_PATH is unsupported"), "{msg}");
        // A DANGLING symlink to a non-UTF-8 target is rejected too: nothing on the entry's
        // path exists to canonicalize, so each missing component's own symlink target is
        // read, and a later build must not be the first thing to realize the bad path.
        let mut rawmiss = dir.as_os_str().as_bytes().to_vec();
        rawmiss.extend_from_slice(b"/missing_\xff/build");
        let dangling = dir.join("dangling");
        std::os::unix::fs::symlink(
            PathBuf::from(std::ffi::OsStr::from_bytes(&rawmiss)),
            &dangling,
        )?;
        let mut env = HashMap::from([(
            "LEAN_PATH".to_string(),
            dangling.join("lib/lean").to_string_lossy().into_owned(),
        )]);
        let msg = format!(
            "{:#}",
            serve(&mut env).expect_err("a dangling non-UTF-8 symlink must fail")
        );
        assert!(msg.contains("non-UTF8 LEAN_PATH is unsupported"), "{msg}");
        // A MULTI-HOP dangling chain: the entry's first missing component is a symlink whose
        // TARGET STRING is valid UTF-8, but a hop on that target's own path resolves into a
        // non-UTF-8 dir. A string read of the first hop's target passes this one, so the
        // check must chase the hops the way the spawn's does.
        let mut rawbad = dir.as_os_str().as_bytes().to_vec();
        rawbad.extend_from_slice(b"/hops/bad_\xff");
        let bad_hop_dir = PathBuf::from(std::ffi::OsStr::from_bytes(&rawbad));
        fs::create_dir_all(&bad_hop_dir)?;
        std::os::unix::fs::symlink(&bad_hop_dir, dir.join("hops/hop"))?;
        let chain = dir.join("chain");
        std::os::unix::fs::symlink(dir.join("hops/hop/build"), &chain)?;
        let mut env = HashMap::from([(
            "LEAN_PATH".to_string(),
            chain.join("lib/lean").to_string_lossy().into_owned(),
        )]);
        let msg = format!(
            "{:#}",
            serve(&mut env).expect_err("a multi-hop dangling chain must fail")
        );
        assert!(msg.contains("non-UTF8 LEAN_PATH is unsupported"), "{msg}");
        // Both halves tolerate a deleted cwd when every entry is absolute: the project half
        // reads no cwd, and the caller half reads it once, tolerating the failure.
        let cwd_guard = crate::pack::tests::ScopedCwd::new()?;
        let doomed = dir.join("doomed");
        fs::create_dir_all(&doomed)?;
        std::env::set_current_dir(&doomed)?;
        fs::remove_dir(&doomed)?;
        std::env::set_var("LEAN_PATH", dir.join("caller"));
        let mut env = HashMap::from([(
            "LEAN_PATH".to_string(),
            good.to_string_lossy().into_owned(),
        )]);
        let res = serve(&mut env);
        std::env::remove_var("LEAN_PATH");
        drop(cwd_guard);
        res?;
        assert!(
            std::env::split_paths(&env["LEAN_PATH"]).any(|p| p == dir.join("caller")),
            "an absolute caller entry must merge under a deleted cwd: {}",
            env["LEAN_PATH"]
        );
        Ok(())
    }

    /// A failed serve leaves the map untouched. Phase 1 drives the `serve` helper's
    /// sequence (the resolver tiers' — caller read, validation, the serve body — minus the
    /// form check and the sanitize the helper's doc names) over
    /// a map with a bad entry: it errors in VALIDATION, naming the rejected entry, before
    /// the serve body is ever reached — the validator takes the map by shared reference,
    /// so "untouched" holds there by construction and the pin is the error and its naming,
    /// not an untouched assert that cannot fail. Phase 2 drives the serve body itself
    /// (`finish_serve_untied`; the consuming `into_served` leaves no map to inspect after
    /// a failure) into a failing merge and pins ITS whole-or-nothing contract, with a
    /// stack sentinel making the empty-map assert discriminating.
    #[test]
    fn a_failed_serve_leaves_the_map_untouched() -> Result<()> {
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _restore_lp = crate::pack::tests::ScopedEnvVar::unset("LEAN_PATH");
        let _restore_dm = crate::pack::tests::ScopedEnvVar::unset("TURBO_LEAN_DAEMON");
        let mut env = HashMap::from([("LEAN_PATH".to_string(), "rel/bogus".to_string())]);
        // With a caller LEAN_PATH set, this env fails validation, naming the rejected
        // entry (the VALIDATOR's message; its exact wording is pinned by
        // `serving_a_lake_env_validates_without_a_toolchain` — the lake-entry rule's
        // relative text shares the "must be absolute" phrase, so this assert deliberately
        // checks the entry and the phrase, not which of the two produced it).
        std::env::set_var("LEAN_PATH", std::env::temp_dir());
        let err = serve(&mut env).expect_err("a relative cached entry was served");
        std::env::remove_var("LEAN_PATH");
        let msg = format!("{err:#}");
        assert!(
            msg.contains("must be absolute") && msg.contains("`rel/bogus`"),
            "{msg}"
        );
        // The untouched contract covers the KEY itself: a map with NO `LEAN_PATH` must not
        // gain an empty one from a failing serve. The merge's old `entry().or_default()`
        // ran BEFORE its fallible caller loop, and exactly this phase minted the key. The
        // merge is driven DIRECTLY (the serve body with a hand-made caller value), because
        // in the full serve sequence the caller read itself
        // (`caller_lean_path_utf8`) fails first under the deleted cwd and the merge — the
        // code this phase pins — is never reached. The deleted cwd is what makes the
        // relative entry's ANCHOR fail, inside the caller loop, after where the early
        // insert used to sit.
        //
        // The empty-map assert covers the per-process halves by the KEY's absence:
        // `apply_lean_stack_size` inserts unconditionally, so a serve that applied those
        // halves despite the failing merge would mint `LEAN_STACK_SIZE_KB` whatever its
        // value. The scoped override only pins WHICH value this process would read.
        let _restore_stack = crate::pack::tests::ScopedEnvVar::set("LEAN_STACK_SIZE_KB", "777777");
        let cwd_guard = crate::pack::tests::ScopedCwd::new()?;
        let doomed = std::env::temp_dir().join(format!(
            "turbo_keyless_serve_{}_{}",
            std::process::id(),
            pack::next_tmp_id()
        ));
        fs::create_dir_all(&doomed)?;
        std::env::set_current_dir(&doomed)?;
        fs::remove_dir(&doomed)?;
        let mut keyless: HashMap<String, String> = HashMap::new();
        let keyless_res = finish_serve_untied(&mut keyless, &[], Some("rel/keyless-bogus"));
        drop(cwd_guard);
        keyless_res.expect_err("a relative caller entry under a deleted cwd was served");
        assert!(
            keyless.is_empty(),
            "a failing merge must leave the keyless map empty — no LEAN_PATH key, no per-process halves: {keyless:?}"
        );
        Ok(())
    }

    /// The cache stores the RAW resolved env, never the caller-merged one: a cold-cache run
    /// with a caller `LEAN_PATH` must not make a later no-caller run serve the caller's dir
    /// as if the project owned it. The fresh arm persists before the merge, so the SQLite row
    /// read back carries no caller entry, and the next (no-caller) resolve is a hit that
    /// serves without it.
    #[cfg(unix)]
    #[test]
    fn resolve_or_share_caches_the_raw_env_not_the_caller_merged_one() -> Result<()> {
        let Some(fx) = HealFixture::with_extra_unsets("rawput", &["LEAN_STACK_SIZE_KB"])? else {
            return Ok(());
        };
        let (store, key, dir) = (&fx.store, &fx.key, &fx.dir);
        let caller_dir = dir.join("caller/ext");
        // No resolve has run yet, so neither store holds anything: the seeding spawn writes
        // no SQLite row and no staging copy (only a resolve's fresh arm writes the copy).
        // The remove is a belt that makes the fresh-spawn arm this test pins provable.
        let _ = fs::remove_file(&fx.shm_env_path);
        assert!(
            store.get_lake_env(key, dir)?.is_none(),
            "fixture: the first resolve must start from an empty cache"
        );
        std::env::set_var("LEAN_PATH", &caller_dir);
        let served = resolve_or_share_lake_env(store, dir, key)?;
        std::env::remove_var("LEAN_PATH");
        assert!(
            std::env::split_paths(&served["LEAN_PATH"]).any(|p| p == caller_dir),
            "fixture: the caller entry must be merged into the served env: {}",
            served["LEAN_PATH"]
        );
        let row = store
            .get_lake_env(key, dir)?
            .expect("the fresh resolve must store the raw env");
        assert!(
            !std::env::split_paths(&row.cache_form_map()["LEAN_PATH"]).any(|p| p == caller_dir),
            "the stored env must not carry the caller entry: {}",
            row.cache_form_map()["LEAN_PATH"]
        );
        let served2 = resolve_or_share_lake_env(store, dir, key)?;
        assert!(
            !std::env::split_paths(&served2["LEAN_PATH"]).any(|p| p == caller_dir),
            "a no-caller hit must not serve the earlier caller's entry: {}",
            served2["LEAN_PATH"]
        );
        // LEAN_STACK_SIZE_KB is per process, the same contract: the stored row carries none,
        // and a hit serves THIS process's override (or the default), never a value frozen by
        // whichever process spawned first.
        assert!(
            !row.cache_form_map().contains_key("LEAN_STACK_SIZE_KB"),
            "the stored env must not carry the per-process stack size"
        );
        assert_eq!(
            served2.get("LEAN_STACK_SIZE_KB").map(String::as_str),
            Some(crate::module_builder::DEFAULT_LEAN_STACK_SIZE_KB),
            "with no override the serve must apply the default stack size"
        );
        let _restore_stack2 = crate::pack::tests::ScopedEnvVar::set("LEAN_STACK_SIZE_KB", "999999");
        let served3 = resolve_or_share_lake_env(store, dir, key)?;
        assert_eq!(
            served3.get("LEAN_STACK_SIZE_KB").map(String::as_str),
            Some("999999"),
            "a hit must serve this process's stack-size override, not a cached value"
        );
        // The two-tier resolver's hit flag agrees with the row the asserts above proved: the
        // same stored row served again reads as a hit.
        let (served4, hit4) = resolve_lake_env(store, dir)?;
        assert!(hit4, "a stored row must read as a SQLite hit");
        assert_eq!(
            served4.get("LEAN_STACK_SIZE_KB").map(String::as_str),
            Some("999999"),
            "the flagged hit serves this process's override too"
        );
        // A row that CARRIES a stack value is outside the cache form's key set, so it
        // HEALS to a fresh spawn like any foreign-key row (CACHE_FORM_KEYS: the
        // serve-time override would mask the stale VALUE, but a tolerated foreign key
        // is exactly what the allowlist exists to end, and healing once beats carrying
        // an unvalidated value forever). The served map still carries THIS process's
        // override — from the serve-time insert, never from the planted row — and the
        // re-seeded row carries no stack key at all. The staging COPY from the serves
        // above goes first: it is healthy (no stack key), the resolver would serve it
        // once the planted SQLite row heals, and its promotion re-seeds the row — every
        // assert below would pass with no fresh spawn, pinning nothing about the
        // spawn-heal this phase exists for.
        let _ = fs::remove_file(&fx.shm_env_path);
        let mut stale = row.cache_form_map().clone();
        stale.insert("LEAN_STACK_SIZE_KB".to_string(), "1".to_string());
        store.put_lake_env_raw_for_tests(key, &serde_json::to_string(&stale)?)?;
        let (served5, hit5) = resolve_lake_env(store, dir)?;
        assert!(
            !hit5,
            "a row carrying a key outside the cache form must heal, not serve as a hit"
        );
        assert_eq!(
            served5.get("LEAN_STACK_SIZE_KB").map(String::as_str),
            Some("999999"),
            "the healed serve carries this process's override, never the planted value"
        );
        let reseeded = store
            .get_lake_env(key, dir)?
            .expect("the heal must re-seed the cache from the fresh spawn");
        assert!(
            !reseeded.cache_form_map().contains_key("LEAN_STACK_SIZE_KB"),
            "the re-seeded row must not carry the per-process stack size"
        );
        Ok(())
    }

    /// A build with the daemon DISABLED still writes the project's env row: the post-build
    /// resolve (`resolve_and_warm_after_build`) is the cache's WRITE path, not merely the
    /// warm's input, so gating the whole step on the daemon — the shape the warm site first
    /// shipped with — silently starves every store-backed read that expects the row (the
    /// remote checkers, the next build's hit). Only the warm itself is daemon-gated.
    #[cfg(unix)]
    #[test]
    fn build_warm_resolve_writes_the_cache_with_the_daemon_disabled() -> Result<()> {
        let Some(mut fx) = HealFixture::new("warmres")? else {
            return Ok(());
        };
        let _no_daemon = crate::pack::tests::ScopedEnvVar::set("TURBO_LEAN_NO_DAEMON", "1");
        assert!(
            crate::zygote::daemon_disabled(),
            "fixture: the daemon must read disabled"
        );
        // No resolve has run yet, so neither store holds anything (the seeding spawn writes
        // neither; only a resolve's fresh arm writes the staging copy — the remove is a
        // belt): prove the empty start, run the post-build step, read the row back.
        let _ = fs::remove_file(&fx.shm_env_path);
        assert!(
            fx.store.get_lake_env(&fx.key, &fx.dir)?.is_none(),
            "fixture: the cache must start empty"
        );
        resolve_and_warm_after_build(&mut fx.store, &fx.dir);
        assert!(
            fx.store.get_lake_env(&fx.key, &fx.dir)?.is_some(),
            "a daemon-disabled build must still leave the env row for the store-backed readers"
        );
        Ok(())
    }

    /// The import-hash belt for a DEGRADED search key: a resolve that produced no usable
    /// search dirs mints a prefixed key, and the hash consumer adds a per-CALL entry to
    /// every list it returns under one, so two import-blind computations — even two sharing
    /// ONE memoized degraded key — never produce the same hash list and can never hit a
    /// stored one. A healthy key over the same inputs stays stable (the control).
    #[test]
    fn degraded_search_key_results_never_collide() {
        // The hash family can read the process env on some paths; the same preamble as the
        // other env-touching tests keeps a sibling's planted caller LEAN_PATH (one phase
        // plants a non-UTF-8 one) from reaching the control computations.
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _restore_lp = crate::pack::tests::ScopedEnvVar::unset("LEAN_PATH");
        let _restore_dm = crate::pack::tests::ScopedEnvVar::unset("TURBO_LEAN_DAEMON");
        let mut stat_memo = HashMap::new();
        let mut valid = HashSet::new();
        let degraded = format!("{INVALID_SEARCH_DIRS_PREFIX}:test_reason");
        let dir = Path::new("/nonexistent-degraded-project");
        let compute = |src: &str,
                       key: &str,
                       sm: &mut HashMap<PathBuf, Option<crate::zygote::OleanFileStatSig>>,
                       vc: &mut std::collections::HashSet<(PathBuf, String, String)>| {
            compute_imported_olean_interface_hashes_with_precomputed_env(
                src, dir, &[], key, &None, None, sm, vc,
            )
        };
        let one = compute("import App\n", &degraded, &mut stat_memo, &mut valid);
        let two = compute("import App\n", &degraded, &mut stat_memo, &mut valid);
        assert!(
            one.iter().any(|e| e.contains(INVALID_SEARCH_DIRS_PREFIX)),
            "a degraded key's list must carry the belt entry: {one:?}"
        );
        assert_ne!(
            one, two,
            "two import-blind computations under one degraded key must never collide"
        );
        // Control: a healthy (prefix-free) key over the same inputs is stable call to call.
        let ctl1 = compute("import App\n", "", &mut stat_memo, &mut valid);
        let ctl2 = compute("import App\n", "", &mut stat_memo, &mut valid);
        assert_eq!(ctl1, ctl2, "control: a healthy key must stay deterministic");
        // The import-free exception: a source with no imports AT ALL consults no search
        // dir, so under the SAME degraded key its list is STABLE and carries no belt
        // entry. Only a `prelude` source qualifies: an ordinary module-less source
        // carries Lean's implicit `Init` import (parse_header_info injects it), consults
        // the search dirs for it, and stays belted by design.
        let free1 = compute("prelude\ndef x : Nat := 1\n", &degraded, &mut stat_memo, &mut valid);
        let free2 = compute("prelude\ndef x : Nat := 1\n", &degraded, &mut stat_memo, &mut valid);
        assert_eq!(
            free1, free2,
            "an import-free source must stay reusable under a degraded key"
        );
        assert!(
            !free1.iter().any(|e| e.contains(INVALID_SEARCH_DIRS_PREFIX)),
            "an import-free list must carry no belt entry: {free1:?}"
        );
        // The MODULE arm belts too: a `module` source with imports folds through its own
        // arm, whose result rides the same `finish` wrap, so a degraded key belts it like
        // the non-module walk — and two such computations never collide.
        let mod1 = compute("module\nimport App\n", &degraded, &mut stat_memo, &mut valid);
        let mod2 = compute("module\nimport App\n", &degraded, &mut stat_memo, &mut valid);
        assert!(
            mod1.iter().any(|e| e.contains(INVALID_SEARCH_DIRS_PREFIX)),
            "a degraded key must belt the module arm's list too: {mod1:?}"
        );
        assert_ne!(
            mod1, mod2,
            "two module-arm computations under one degraded key must never collide"
        );
        // The import-free exception covers a MODULE as well — the reason the exception
        // sits ABOVE the module arm: an import-free (prelude) module consults no search
        // dir either, so its list stays stable and unbelted under the same degraded key.
        let pm1 = compute("module\nprelude\ndef x : Nat := 1\n", &degraded, &mut stat_memo, &mut valid);
        let pm2 = compute("module\nprelude\ndef x : Nat := 1\n", &degraded, &mut stat_memo, &mut valid);
        assert_eq!(
            pm1, pm2,
            "an import-free module must stay reusable under a degraded key"
        );
        assert!(
            !pm1.iter().any(|e| e.contains(INVALID_SEARCH_DIRS_PREFIX)),
            "an import-free module's list must carry no belt entry: {pm1:?}"
        );
    }

    /// A caller entry the FILTER drops (not a dir on disk) must not degrade the
    /// computation even when its conversion would fail: the entry is anchored by a PLAIN
    /// cwd join with no validation, the accept test runs on the joined path BEFORE any
    /// fallible conversion, and only an ACCEPTED entry pays the conversion. A stale
    /// caller `LEAN_PATH` entry (a symlink into a non-UTF-8 dir with a missing leaf,
    /// absolute or relative) therefore costs nothing instead of flipping the whole
    /// resolve to its fail-closed key, while the last phase pins the fail-closed side:
    /// an EXISTING dir whose conversion fails would have served, and degrades the key.
    /// Linux-only, not cfg(unix): macOS filesystems refuse the non-UTF-8 fixture name at
    /// `create_dir_all`, so the plant itself cannot exist there.
    #[cfg(target_os = "linux")]
    #[test]
    fn dropped_caller_entry_never_degrades_the_search_key() -> Result<()> {
        use std::os::unix::ffi::OsStrExt;
        // Bound before the env lock: `session_fixture_root` takes that lock on first use.
        let fixture_root = crate::pack::tests::session_fixture_root();
        let base = fixture_root.join(format!("dropped-entry-{}", crate::pack::next_tmp_id()));
        let bad_dir = base.join(std::ffi::OsStr::from_bytes(b"bad-\xff-dir"));
        fs::create_dir_all(&bad_dir)?;
        let _cleanup = crate::pack::tests::RemoveOnDrop(base.clone());
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _restore_lp = crate::pack::tests::ScopedEnvVar::unset("LEAN_PATH");
        let _restore_dm = crate::pack::tests::ScopedEnvVar::unset("TURBO_LEAN_DAEMON");
        let link = base.join("link");
        std::os::unix::fs::symlink(&bad_dir, &link)?;
        let entry = link.join("missing-leaf");
        // Control first: the planted entry's conversion really does fail (otherwise this
        // pin would pass under either order). The entry is ABSOLUTE and not a dir on disk,
        // so the accepts-first order is what admits it: the plain cwd join anchors it with
        // no validation, the accept filter drops it as not-a-dir, and the fallible
        // conversion never runs for a dropped entry at all.
        assert!(
            crate::module_builder::path_to_utf8_lean_path_entry(&entry).is_err(),
            "control: the planted entry's conversion must fail (its symlink chain ends in a non-UTF-8 dir)"
        );
        assert!(
            entry.is_absolute() && !entry.is_dir(),
            "control: the planted entry must be the dropped-anyway shape (absolute, not a dir)"
        );
        let entry_str = entry.to_str().expect("the entry SPELLING itself is UTF-8");
        let (dirs, key, _) = resolve_olean_search_dirs_and_tc(Path::new(""), Some(entry_str));
        assert!(
            degraded_search_reason(&key).is_none(),
            "an entry the filter drops must not degrade the key: {key}"
        );
        assert!(
            !dirs.iter().any(|d| d == &entry),
            "the dropped entry must not be served either: {dirs:?}"
        );
        // A RELATIVE dropped entry pins the order from its other flank: the plain cwd
        // join anchors it with no validation, the joined path is not a dir, and the
        // accept filter drops it before the conversion could reject its relative
        // spelling — the key stays healthy. (Under the old convert-first order the
        // `Relative` rejection fired before the drop filter and degraded the key.)
        let rel_entry = format!("turbo-dropped-rel-{}", crate::pack::next_tmp_id());
        let (rel_dirs, rel_key, _) = resolve_olean_search_dirs_and_tc(Path::new(""), Some(&rel_entry));
        assert!(
            degraded_search_reason(&rel_key).is_none(),
            "a relative entry the filter drops must not degrade the key: {rel_key}"
        );
        assert!(
            !rel_dirs.iter().any(|d| d.ends_with(&rel_entry)),
            "the dropped relative entry must not be served either: {rel_dirs:?}"
        );
        // The order's LIMIT, pinned from the fail-closed side: an EXISTING dir passes the
        // accept filter, so it DOES pay the conversion, and that failure must degrade the
        // key — a live dir would have served, and an order that dropped it silently would
        // lose a real caller dir from the search set while the key stayed healthy.
        let existing = link.join("existing");
        fs::create_dir_all(bad_dir.join("existing"))?;
        assert!(
            existing.is_dir()
                && crate::module_builder::path_to_utf8_lean_path_entry(&existing).is_err(),
            "control: the existing entry must be a dir whose conversion fails"
        );
        let existing_str = existing.to_str().expect("the entry SPELLING itself is UTF-8");
        let (_, degraded_key, _) =
            resolve_olean_search_dirs_and_tc(Path::new(""), Some(existing_str));
        assert!(
            degraded_search_reason(&degraded_key).is_some(),
            "an existing dir whose conversion fails must degrade the key, never silently drop: {degraded_key}"
        );
        Ok(())
    }

    /// The degrade reason parse's contract, pinned against the mint shapes: DETECTION is
    /// the marker alone (an invented reason still detects, named as the explicit
    /// unknown — the fail-closed direction, since a detector that only knew the
    /// allowlist would read an unknown-reason degrade as healthy and persist it under
    /// an unreadable key), the known tags round-trip as themselves off both the bare
    /// key and the belt-entry shape, and an unmarked string is the only None.
    #[test]
    fn degrade_reason_names_known_tags_and_detects_unknown_ones() {
        for tag in KNOWN_DEGRADE_REASONS {
            let key = format!("{INVALID_SEARCH_DIRS_PREFIX}:{tag}");
            assert_eq!(degraded_search_reason(&key), Some(tag), "bare key: {key}");
            let belt = format!("{key}:feed-1:call0");
            assert_eq!(degraded_search_reason(&belt), Some(tag), "belt entry: {belt}");
        }
        let foreign = format!("{INVALID_SEARCH_DIRS_PREFIX}:test_reason:feed-1:call0");
        assert_eq!(
            degraded_search_reason(&foreign),
            Some(UNKNOWN_DEGRADE_REASON),
            "an unknown reason must detect, never read healthy"
        );
        assert!(hashes_carry_degraded_entry(std::slice::from_ref(&foreign)));
        assert_eq!(
            hashes_degrade_reason(std::slice::from_ref(&foreign)),
            Some(UNKNOWN_DEGRADE_REASON)
        );
        let bare_marker = INVALID_SEARCH_DIRS_PREFIX.to_string();
        assert_eq!(
            degraded_search_reason(&bare_marker),
            Some(UNKNOWN_DEGRADE_REASON),
            "a reasonless marker is still a detection"
        );
        assert_eq!(degraded_search_reason("abc123"), None);
        assert!(!hashes_carry_degraded_entry(&["abc123".to_string()]));
        assert_eq!(hashes_degrade_reason(&["abc123".to_string()]), None);
    }

    /// The trusted stock-lake guard's fallback is TYPED, pinned on the error typing both
    /// ways: the static model's refusal of a config it READ fine carries
    /// `UnmodeledLakeConfig` (the only class the guard lets fall back to stock lake with
    /// a warning), while an I/O failure reading the same file carries its `io::Error`
    /// and NOT the marker — the fatal class, since classing a read failure as
    /// "unmodelable" would hand lake the workspace exactly when nothing could check it.
    #[cfg(unix)]
    #[test]
    fn unmodeled_config_marker_types_the_stock_lake_fallback() -> Result<()> {
        use std::os::unix::fs::PermissionsExt;
        // Serialized with the env-touching tests: the resolver reads
        // TURBO_LEAN_STRICT_TOOLCHAIN, which other tests set under this lock.
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let tmp = std::env::temp_dir().join(format!(
            "turbo-unmodeled-{}-{}",
            std::process::id(),
            pack::next_tmp_id()
        ));
        fs::create_dir_all(&tmp)?;
        let _cleanup = crate::pack::tests::RemoveOnDrop(tmp.clone());
        fs::write(tmp.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            tmp.join("lakefile.toml"),
            "name = \"app\"\nzzz_unknown_key = 1\n",
        )?;
        let root = tmp.canonicalize()?;
        // The marker IS the error and its Display is the refusal message, so `{}` and
        // `{:#}` both read the specific text with no generic trailer, while
        // `anyhow::Error::downcast_ref` — which walks context AND root — finds the
        // type. The read stays the downcast either way: a context-attached value is
        // NEVER a `chain()` item, so a `chain()`-based reader compiles, looks right,
        // and silently depends on which end the marker sits at. That is the
        // anyhow-context lesson this test pins alongside the guard's own match arm.
        let marker_in = |e: &anyhow::Error| {
            e.downcast_ref::<crate::module_builder::UnmodeledLakeConfig>()
                .is_some()
        };
        let err = crate::module_builder::resolve_project_config(&root)
            .expect_err("an unknown top-level lakefile key must refuse");
        assert!(
            marker_in(&err),
            "the model's refusal must carry the typed marker: {err:#}"
        );
        // The plain-display pin: the marker carries the message, so `{}` names the
        // SPECIFIC refusal — a context-attached marker would make the generic marker
        // line the whole plain display, and the guard's once-warning (and any consumer
        // doing .contains on the message) would lose the cause.
        assert!(
            err.to_string().contains("zzz_unknown_key")
                && err.to_string().contains("fail-closed static Lake config gate"),
            "plain display must keep the specific refusal text: {err}"
        );
        // The lakefile.lean flank: a `.lean` config the model cannot represent (a
        // dynamic construct on the root package — `macro` is on the forbidden-token
        // list, and the root fails closed on it) is the SAME fallback class as the
        // unknown TOML key. The marker must reach the `.lean` parse path too, or a
        // trusted project on a rich lakefile.lean loses its one build path.
        let lean_proj = tmp.join("leanproj");
        fs::create_dir_all(&lean_proj)?;
        fs::write(lean_proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            lean_proj.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage app\nmacro \"mk\" : command => cmd\n",
        )?;
        let lean_err = crate::module_builder::resolve_project_config(&lean_proj.canonicalize()?)
            .expect_err("a dynamic lakefile.lean construct must refuse on the root package");
        assert!(
            marker_in(&lean_err),
            "a lakefile.lean the model cannot represent must carry the typed marker: {lean_err:#}"
        );
        // The SOUNDNESS flank of the lexical guard's wrap: `buildType` is refused by
        // CLASS, not by readability (the TOML arm classes it Soundness), so a
        // lakefile.lean carrying it must NOT ride the can't-model fallback — under the
        // blanket wrap this exact shape fell through to the warn-and-run arm, which
        // would have run real lake honoring the refused build type.
        let bt_proj = tmp.join("btproj");
        fs::create_dir_all(&bt_proj)?;
        fs::write(bt_proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            bt_proj.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage app where\n  buildType := .debug\n",
        )?;
        let bt_err = crate::module_builder::resolve_project_config(&bt_proj.canonicalize()?)
            .expect_err("a lakefile.lean `buildType` must refuse");
        assert!(
            !marker_in(&bt_err),
            "a soundness refusal (`buildType`) must NOT carry the can't-model marker: {bt_err:#}"
        );
        assert!(
            bt_err.to_string().contains("buildType")
                && bt_err.to_string().contains("fail-closed static Lake config gate"),
            "the refusal must name the field: {bt_err}"
        );
        // The REFUSAL flank: a config the model read and REFUSED (a non-allowlisted
        // `moreLeanArgs` entry) must NOT carry the marker. The marker is OPT-IN at the
        // can't-model sites, so a refusal is fatal BY DEFAULT — under the earlier
        // default-marking wrap this exact shape fell through to the warn-and-run
        // fallback, which would have run real lake with the refused argument.
        let refused_proj = tmp.join("refusedproj");
        fs::create_dir_all(&refused_proj)?;
        fs::write(refused_proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            refused_proj.join("lakefile.toml"),
            "name = \"app\"\nmoreLeanArgs = [\"--plugin=evil.so\"]\n",
        )?;
        let refused_err =
            crate::module_builder::resolve_project_config(&refused_proj.canonicalize()?)
                .expect_err("a refused lean arg must fail the resolve");
        assert!(
            format!("{refused_err:#}").contains("fail-closed static Lake config gate"),
            "the refusal must name the gate: {refused_err:#}"
        );
        assert!(
            !marker_in(&refused_err),
            "a refusal must never class as unmodelable (the fallback would run the refused argument): {refused_err:#}"
        );
        // The SOUNDNESS-through-the-funnel flank: a TOML `needs` naming a target rides
        // the SAME funnel as the can't-model fields (`unsupported_lake_field`, forced
        // fail-closed for every package) and must come out UNMARKED — the model read
        // the config fine and refuses to vouch for it, since this parser hashes no
        // TOML `input_file`/`input_dir`, so a resolve-only caller would vouch for a
        // stale `.olean`. This is exactly where the marker leaked before the funnel
        // took a RefusalClass: its fail-closed arm marked everything that rode it.
        let needs_proj = tmp.join("needsproj");
        fs::create_dir_all(&needs_proj)?;
        fs::write(needs_proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            needs_proj.join("lakefile.toml"),
            "name = \"app\"\n[[lean_lib]]\nname = \"App\"\nneeds = [\"SomeTarget\"]\n",
        )?;
        let needs_err =
            crate::module_builder::resolve_project_config(&needs_proj.canonicalize()?)
                .expect_err("a TOML `needs` naming a target must fail the resolve");
        assert!(
            format!("{needs_err:#}").contains("fail-closed static Lake config gate")
                && format!("{needs_err:#}").contains("needs"),
            "the needs refusal must name the gate: {needs_err:#}"
        );
        assert!(
            !marker_in(&needs_err),
            "a soundness refusal through the shared funnel must never class as unmodelable: {needs_err:#}"
        );
        // The KNOWN-KEY REFUSED-VALUE flank: `precompileImports = true` is a field the
        // model KNOWS at a value it refuses (`LakeField::Unsupported`), so it must come
        // out UNMARKED — Soundness by `classify_lake_field`'s own verdict — or the trusted
        // stock-lake fallback would re-enact exactly the refused value (precompiled
        // modules load native code). This is where the class leaked under the
        // three-named-keys cut: every known-key refusal outside `extraDepTargets`/
        // `plugins`/`dynlibs` defaulted to CantModel and fell to the fallback.
        let value_proj = tmp.join("valueproj");
        fs::create_dir_all(&value_proj)?;
        fs::write(value_proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            value_proj.join("lakefile.toml"),
            "name = \"app\"\nprecompileImports = true\n",
        )?;
        let value_err =
            crate::module_builder::resolve_project_config(&value_proj.canonicalize()?)
                .expect_err("a refused known-key value must fail the resolve");
        assert!(
            format!("{value_err:#}").contains("fail-closed static Lake config gate")
                && format!("{value_err:#}").contains("precompileImports"),
            "the refused-value refusal must name the gate and the key: {value_err:#}"
        );
        assert!(
            !marker_in(&value_err),
            "a KNOWN key at a refused value must never class as unmodelable (the fallback would re-enact the value): {value_err:#}"
        );
        // The defaultFacets twin of the flank above (the same class at a lib-scoped
        // field): TOML cannot declare custom facets, so `defaultFacets = ["extraDep"]`
        // is a KNOWN field at a parsed value the model refuses — Soundness, unmarked —
        // where the lakefile.lean arm keeps CantModel on purpose, since a .lean config
        // can declare the facet its name references.
        let facet_proj = tmp.join("facetproj");
        fs::create_dir_all(&facet_proj)?;
        fs::write(facet_proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            facet_proj.join("lakefile.toml"),
            "name = \"app\"\n[[lean_lib]]\nname = \"App\"\ndefaultFacets = [\"extraDep\"]\n",
        )?;
        let facet_err =
            crate::module_builder::resolve_project_config(&facet_proj.canonicalize()?)
                .expect_err("a refused TOML defaultFacet must fail the resolve");
        assert!(
            format!("{facet_err:#}").contains("fail-closed static Lake config gate")
                && format!("{facet_err:#}").contains("defaultFacet"),
            "the facet refusal must name the gate and the facet: {facet_err:#}"
        );
        assert!(
            !marker_in(&facet_err),
            "a TOML defaultFacet refusal must never class as unmodelable (TOML cannot declare custom facets): {facet_err:#}"
        );
        // The I/O flank: the SAME project with an unreadable lakefile fails WITHOUT the
        // marker and WITH an io cause — the fatal class the guard must not fall back on.
        let lf = root.join("lakefile.toml");
        fs::set_permissions(&lf, fs::Permissions::from_mode(0o000))?;
        // Root reads straight through `0o000` (permission bits do not bind uid 0), so
        // under a root-run CI container the second resolve would fail exactly like the
        // first — marker attached, no io cause — and both flank asserts would fail on
        // a fixture limitation, not a defect. Probe and skip, the
        // `skip_unless_toolchain` shape.
        if fs::read(&lf).is_ok() {
            eprintln!(
                "SKIP unmodeled_config_marker_types_the_stock_lake_fallback: chmod 0o000 does not make the lakefile unreadable here (running as root?)"
            );
            return Ok(());
        }
        let io_err = crate::module_builder::resolve_project_config(&root)
            .expect_err("an unreadable lakefile must refuse");
        fs::set_permissions(&lf, fs::Permissions::from_mode(0o644))?;
        assert!(
            io_err
                .chain()
                .any(|c| c.downcast_ref::<std::io::Error>().is_some()),
            "a read failure must keep its io cause in the chain: {io_err:#}"
        );
        assert!(
            !marker_in(&io_err),
            "a read failure must never class as unmodelable: {io_err:#}"
        );
        Ok(())
    }

    /// The BATCH splitter persists NOTHING for a degraded computation, end to end: with a
    /// caller `LEAN_PATH` entry that is an existing dir whose conversion fails (the shape
    /// the test above pins as degrading), `split_and_audit_with_hashes_cached` still
    /// answers — the split rides the call, marked — but writes no `fk_` shm file, no
    /// split row, no stat row and no project slice, and its re-call recomputes. Every
    /// writer it skips would be dead weight a clean later run cannot read back (the key
    /// embeds a per-call belt entry), which is also why the DB asserts count ROWS: no
    /// recomputed key could address the row a broken gate would have left. The clean
    /// control first proves each absence assert could have fired: the same call shape
    /// with a healthy env writes the `fk_` file, both DB rows and the slices, and its
    /// re-call is served from them. Linux-only like the test above: the non-UTF-8
    /// fixture name cannot be created on macOS.
    #[cfg(target_os = "linux")]
    #[test]
    fn degraded_env_batch_split_persists_nothing() -> Result<()> {
        use std::os::unix::ffi::OsStrExt;
        // Bound before the env lock: `session_fixture_root` takes that lock on first use.
        let fixture_root = crate::pack::tests::session_fixture_root();
        let base = fixture_root.join(format!("degraded-batch-{}", crate::pack::next_tmp_id()));
        let bad_dir = base.join(std::ffi::OsStr::from_bytes(b"bad-\xff-dir"));
        fs::create_dir_all(bad_dir.join("existing"))?;
        let _cleanup = crate::pack::tests::RemoveOnDrop(base.clone());
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _restore_dm = crate::pack::tests::ScopedEnvVar::unset("TURBO_LEAN_DAEMON");
        // A private staging root: `fast_staging_dir` is per-user SHARED under `/dev/shm`,
        // and this test counts files there, so a parallel suite's own writes would race
        // the counts without the override.
        let staging_override = base.join("staging");
        let _restore_staging = crate::pack::tests::ScopedEnvVar::set(
            "TURBO_LEAN_STAGING_DIR",
            staging_override.to_str().expect("the fixture root is UTF-8"),
        );
        let link = base.join("link");
        std::os::unix::fs::symlink(&bad_dir, &link)?;
        let entry = link.join("existing");
        assert!(
            entry.is_dir() && crate::module_builder::path_to_utf8_lean_path_entry(&entry).is_err(),
            "control: the entry must be an existing dir whose conversion fails"
        );
        let store = TurboStore::open(Some(&base.join("store")))?;
        let splits_dir = shm_file_splits_dir(&store);
        let staging = store.fast_staging_dir();
        let count = |dir: &Path, prefix: &str| -> usize {
            fs::read_dir(dir)
                .map(|rd| {
                    rd.filter_map(|e| e.ok())
                        .filter(|e| e.file_name().to_string_lossy().starts_with(prefix))
                        .count()
                })
                .unwrap_or(0)
        };
        // CONTROL: a clean env persists through every writer, so each "unchanged" count
        // below is an assert that could have failed.
        let clean_src = "import App\ndef c : Nat := 1\n";
        let clean_file = base.join("Clean.lean");
        fs::write(&clean_file, clean_src)?;
        let clean = vec![(clean_file, clean_src.to_string())];
        let _restore_lp_clean = crate::pack::tests::ScopedEnvVar::unset("LEAN_PATH");
        let (_, first_hits) = split_and_audit_with_hashes_cached(&store, &clean)?;
        assert_eq!(first_hits, 0, "the control's first call must compute");
        let (_, second_hits) = split_and_audit_with_hashes_cached(&store, &clean)?;
        assert_eq!(
            second_hits, 1,
            "the control's re-call must be served from a persisted artifact"
        );
        let fk_before = count(&splits_dir, "fk_");
        let st_before = count(&splits_dir, "st_");
        let v11_before = count(&staging, "project_stat_splits_v11_");
        let v12_before = count(&staging, "project_splits_v12_");
        let rows_before = store.file_split_and_stat_row_counts()?;
        assert!(
            fk_before >= 1 && st_before >= 1 && v11_before >= 1 && v12_before >= 1,
            "the control must have written every artifact family this test counts: \
             fk={fk_before} st={st_before} v11={v11_before} v12={v12_before}"
        );
        assert!(
            rows_before.0 >= 1 && rows_before.1 >= 1,
            "the control must have written a split row and a stat row: {rows_before:?}"
        );
        // DEGRADED: the ambient `LEAN_PATH` carries the existing-but-unconvertible entry.
        // The batch path reads that env itself (`compute_hashes(.., None)`), so the set
        // var is the whole plant.
        let _restore_lp_deg = crate::pack::tests::ScopedEnvVar::set(
            "LEAN_PATH",
            entry.to_str().expect("the entry SPELLING itself is UTF-8"),
        );
        let deg_src = "import App\ndef d : Nat := 2\n";
        let deg_file = base.join("Deg.lean");
        fs::write(&deg_file, deg_src)?;
        let deg = vec![(deg_file, deg_src.to_string())];
        let (parsed, deg_hits) = split_and_audit_with_hashes_cached(&store, &deg)?;
        assert_eq!(deg_hits, 0);
        assert!(
            parsed[0].3.deps_degraded,
            "control on the mechanism: the planted env must degrade this computation, or \
             every absence assert below is vacuous"
        );
        assert_eq!(
            count(&splits_dir, "fk_"),
            fk_before,
            "no fk_ shm file for a degraded split"
        );
        assert_eq!(
            count(&splits_dir, "st_"),
            st_before,
            "no st_ shm file for a degraded split"
        );
        assert_eq!(
            count(&staging, "project_stat_splits_v11_"),
            v11_before,
            "no v11 stat slice for a degraded batch"
        );
        assert_eq!(
            count(&staging, "project_splits_v12_"),
            v12_before,
            "no v12 project slice for a degraded batch"
        );
        assert_eq!(
            store.file_split_and_stat_row_counts()?,
            rows_before,
            "no split row and no stat row for a degraded batch"
        );
        let (_, deg_rehits) = split_and_audit_with_hashes_cached(&store, &deg)?;
        assert_eq!(
            deg_rehits, 0,
            "a degraded batch recomputes on every call — nothing was persisted to hit"
        );
        Ok(())
    }

    /// Degraded hash lists never persist: the belt entry is unique to its one call, so a
    /// row keyed or stamped with it can never be matched again. The split records the
    /// degrade AT FOLD TIME (the hashes are one-way after that), and the one shm-split
    /// writer skips both shapes — a degraded dep list and a degraded split — while a clean
    /// pair still persists (the control).
    #[test]
    fn degraded_hashes_never_persist_a_shm_split() -> Result<()> {
        let fixture_root = crate::pack::tests::session_fixture_root();
        let dir = fixture_root.join(format!("degraded-persist-{}", crate::pack::next_tmp_id()));
        fs::create_dir_all(&dir)?;
        let _cleanup = crate::pack::tests::RemoveOnDrop(dir.clone());
        let degraded = format!("{INVALID_SEARCH_DIRS_PREFIX}:test_reason:feed-1:call0");
        assert!(hashes_carry_degraded_entry(std::slice::from_ref(&degraded)));
        assert!(!hashes_carry_degraded_entry(&["abc123".to_string()]));
        let src = "import App\ndef x : Nat := 1\n";
        let degraded_split =
            crate::splitter::split_lean_source(src, std::slice::from_ref(&degraded));
        assert!(
            degraded_split.deps_degraded,
            "the split must record the degrade at fold time"
        );
        let clean_split = crate::splitter::split_lean_source(src, &["abc123".to_string()]);
        assert!(!clean_split.deps_degraded);
        let st_list = dir.join("st_list.json");
        crate::check::write_shm_cached_split(
            &st_list,
            "k".into(),
            "b3".into(),
            &clean_split,
            String::new(),
            false,
            vec![degraded.clone()],
        );
        assert!(
            !st_list.exists(),
            "a degraded dep list must not persist a shm split"
        );
        let st_flag = dir.join("st_flag.json");
        crate::check::write_shm_cached_split(
            &st_flag,
            "k".into(),
            "b3".into(),
            &degraded_split,
            String::new(),
            false,
            vec!["abc123".to_string()],
        );
        assert!(
            !st_flag.exists(),
            "a degraded split must not persist a shm split"
        );
        let st_clean = dir.join("st_clean.json");
        crate::check::write_shm_cached_split(
            &st_clean,
            "k".into(),
            "b3".into(),
            &clean_split,
            String::new(),
            false,
            vec!["abc123".to_string()],
        );
        assert!(
            st_clean.exists(),
            "control: a clean list and split still persist"
        );
        Ok(())
    }

    /// Degraded shard identities never reach the store, whatever the writer: the split
    /// mints the marker into every shard's `prefix_env_hash`, the key derivations carry
    /// it outward (the theorem-shard key re-applies it on its hash output; the fission
    /// key concatenates the marked hash verbatim), and BOTH store surfaces refuse marked
    /// keys — the batch publish entrance (`begin_inflight_publish_theorem_shards`) and
    /// the singleflight lease (`acquire_singleflight`, ahead of every action-blob
    /// write). Every route (a direct put, a fission batch put, a mixed batch publish, an
    /// explicit begin+commit pair, a lease-then-publish, a worktree-action publish)
    /// leaves ZERO rows, blobs, lock files or `.done` for them, while a clean control
    /// per route stores and reads back through the same calls.
    #[test]
    fn degraded_keys_never_reach_the_shard_store() -> Result<()> {
        let fixture_root = crate::pack::tests::session_fixture_root();
        let dir = fixture_root.join(format!("degraded-choke-{}", crate::pack::next_tmp_id()));
        fs::create_dir_all(&dir)?;
        let _cleanup = crate::pack::tests::RemoveOnDrop(dir.clone());
        let degraded = format!("{INVALID_SEARCH_DIRS_PREFIX}:test_reason:feed-1:call0");
        let src = "theorem same : True := True.intro\n";
        let marked_split =
            crate::splitter::split_lean_source(src, std::slice::from_ref(&degraded));
        assert!(marked_split.deps_degraded);
        let marked_shard = marked_split
            .shards
            .first()
            .expect("one theorem must shard (the identity under test)");
        assert!(
            marked_shard
                .prefix_env_hash
                .starts_with(INVALID_SEARCH_DIRS_PREFIX),
            "the split must mint the marker into the shard identity: {}",
            marked_shard.prefix_env_hash
        );
        let clean_split = crate::splitter::split_lean_source(src, &["abc123".to_string()]);
        let clean_shard = clean_split.shards.first().expect("the control shards too");
        // Both key derivations carry the marker outward.
        let marked_key = compute_shard_key("tc", marked_shard);
        assert!(
            marked_key.starts_with(INVALID_SEARCH_DIRS_PREFIX),
            "the theorem-shard key must re-apply the marker on its hash output: {marked_key}"
        );
        let clean_key = compute_shard_key("tc", clean_shard);
        assert!(!clean_key.contains(INVALID_SEARCH_DIRS_PREFIX));
        let marked_fission = crate::check::compute_fission_store_key(
            "tc",
            &marked_shard.prefix_env_hash,
            &clean_key,
        );
        assert!(
            marked_fission.contains(INVALID_SEARCH_DIRS_PREFIX),
            "the fission key must carry the marked hash verbatim: {marked_fission}"
        );
        // The CLIENT-ATTESTED derivation too: the remote offload's local publish
        // builds `client-attested-v1:<shard_key>` and rides the gated batch
        // entrance, so a marked shard key must keep its marker through the
        // concatenation and be refused there — this is what makes the remote arm's
        // receipts_persisted flag (keyed on the split) true for the LOCAL half.
        let marked_attested = crate::pack::client_attested_receipt_key(&marked_key);
        assert!(
            marked_attested.contains(INVALID_SEARCH_DIRS_PREFIX),
            "the client-attested key must carry the marked shard key verbatim: {marked_attested}"
        );
        // The one entrance refuses every marked key on every route; the clean control
        // proves each route is live rather than dead.
        let mut store = TurboStore::open(Some(&dir.join("store")))?;
        store.put_theorem_shard("tc", &marked_key, "same", b"receipt", 1)?;
        assert!(
            !store.has_theorem_shard(&marked_key),
            "a direct put of a marked key must leave no row"
        );
        store.put_theorem_shard("tc", &marked_attested, "same", b"receipt", 1)?;
        assert!(
            !store.has_theorem_shard(&marked_attested),
            "a marked client-attested key must leave no row (the remote offload's local publish)"
        );
        let clean_attested = crate::pack::client_attested_receipt_key(&clean_key);
        store.put_theorem_shard("tc", &clean_attested, "same", b"receipt", 1)?;
        assert!(
            store.has_theorem_shard(&clean_attested),
            "control: a clean client-attested key must store"
        );
        store.batch_put_theorem_shards(
            "tc",
            &[(
                marked_fission.clone(),
                "same".to_string(),
                b"receipt".to_vec(),
                1,
            )],
        )?;
        assert!(
            !store.has_theorem_shard(&marked_fission),
            "a fission batch put of a marked key must leave no row"
        );
        // A mixed batch is FILTERED, never aborted: its clean member still lands.
        store.batch_publish_theorem_shards(
            "tc",
            "trusted",
            &[
                (
                    marked_key.clone(),
                    "same".to_string(),
                    b"receipt".to_vec(),
                    1,
                ),
                (clean_key.clone(), "same".to_string(), b"receipt".to_vec(), 1),
            ],
        )?;
        assert!(
            !store.has_theorem_shard(&marked_key),
            "the mixed batch must drop its marked member"
        );
        assert!(
            store.has_theorem_shard(&clean_key),
            "control: the mixed batch must keep its clean member"
        );
        // The explicit begin+commit pair (the zygote callback's shape) funnels through
        // the same entrance: an all-marked begin stages nothing — and SAYS so through
        // the `#[must_use]` answer a transaction-tracking caller reads — and the commit
        // is a clean no-op.
        let begin = store.begin_inflight_publish_theorem_shards(
            "tc",
            "trusted",
            &[(
                marked_key.clone(),
                "same".to_string(),
                b"receipt".to_vec(),
                1,
            )],
        )?;
        assert_eq!(
            begin,
            crate::db::InflightBegin::NothingStaged,
            "an all-marked begin must stage nothing"
        );
        store.commit_inflight_publish()?;
        assert!(
            !store.has_theorem_shard(&marked_key),
            "an explicit begin+commit of a marked key must leave no row"
        );
        // The LEASE surface, ahead of every action-blob write: a marked key gets a STUB
        // leader — no `locks/<key>.lock` (lock files are never unlinked, so creating one
        // would be a permanent trace), no row, and the publisher skips writes for its
        // lease — while the clean control takes a real lease, really publishes, and hits
        // its `.done` on the next acquire.
        let locks_dir = dir.join("store").join("locks");
        let lock_count =
            |d: &std::path::Path| fs::read_dir(d).map(|it| it.count()).unwrap_or(0);
        let locks_before = lock_count(&locks_dir);
        let crate::db::SingleflightOutcome::Leader(marked_lease) =
            store.acquire_singleflight(&marked_key, "tc", "zygote", "trusted")?
        else {
            panic!("a marked key must get a leader (verification proceeds), never a hit");
        };
        assert_eq!(
            lock_count(&locks_dir),
            locks_before,
            "a marked acquire must create no lock file"
        );
        let marked_manifest = store.publish_action_with_blob(
            &marked_lease,
            b"degraded-bytes",
            "zygote",
            "out.json",
            1,
            "trusted",
        )?;
        // Persisted-ness is in the TYPE: a marked lease persists nothing and answers
        // None (`publish_action` shares the convention), so no caller can read a
        // degraded publish as published — and the blob probe below must use the BYTES'
        // hash, the only name a stored blob can have. The clean control's Some carries
        // the OUTPUT-MANIFEST hash (`rel_path:blob_hash\n` digested), recomputed here so
        // the formula is pinned independently of the implementation's helper.
        assert_eq!(
            marked_manifest, None,
            "a marked publish answers None: nothing was persisted"
        );
        let manifest_of = |rel: &str, blob: &str| {
            let mut h = blake3::Hasher::new();
            h.update(rel.as_bytes());
            h.update(b":");
            h.update(blob.as_bytes());
            h.update(b"\n");
            h.finalize().to_hex().to_string()
        };
        let marked_bytes_hash = blake3::hash(b"degraded-bytes").to_hex().to_string();
        assert!(
            store.read_verified_blob(&marked_bytes_hash).is_none(),
            "a marked lease's publish must store no blob"
        );
        drop(marked_lease);
        assert!(
            matches!(
                store.acquire_singleflight(&marked_key, "tc", "zygote", "trusted")?,
                crate::db::SingleflightOutcome::Leader(_)
            ),
            "no `.done` may exist for a marked key: the re-acquire must lead again"
        );
        assert_eq!(
            lock_count(&locks_dir),
            locks_before,
            "the marked re-acquire must create no lock file either"
        );
        // Clean control through the SAME route: a real lease (a lock file appears), a
        // publish that stores its blob, and a `.done` the next acquire serves as a hit.
        let clean_action_key = format!("act-{clean_key}");
        let crate::db::SingleflightOutcome::Leader(clean_lease) =
            store.acquire_singleflight(&clean_action_key, "tc", "zygote", "trusted")?
        else {
            panic!("control: a fresh clean key must lead");
        };
        assert!(
            lock_count(&locks_dir) > locks_before,
            "control: a clean acquire must create its lock file"
        );
        let clean_manifest = store.publish_action_with_blob(
            &clean_lease,
            b"clean-bytes",
            "zygote",
            "out.json",
            1,
            "trusted",
        )?;
        let clean_bytes_hash = blake3::hash(b"clean-bytes").to_hex().to_string();
        assert_eq!(
            clean_manifest,
            Some(manifest_of("out.json", &clean_bytes_hash)),
            "control: the clean publish answers Some(the manifest hash)"
        );
        assert!(
            store.read_verified_blob(&clean_bytes_hash).is_some(),
            "control: a clean lease's publish must store its blob"
        );
        drop(clean_lease);
        assert!(
            matches!(
                store.acquire_singleflight(&clean_action_key, "tc", "zygote", "trusted")?,
                crate::db::SingleflightOutcome::CacheHit { .. }
            ),
            "control: the clean key's `.done` must serve the next acquire as a hit"
        );
        // The WORKTREE-ACTION publisher (`publish_ingested_worktree_action`) is its own
        // route into the store — build.rs reaches it after staging CAS blobs, so its
        // gate must return BEFORE any probe or row write. Handing the marked call a
        // blob that is PROVEN absent (the marked bytes above never stored) pins the
        // ordering: past the gate, that very blob makes the publisher bail "missing or
        // torn", which is exactly what the clean control shows. The empty-manifest
        // `("", 0)` answer is the publisher's "nothing persisted" shape.
        let unstaged = crate::db::BlobEntry {
            blob_hash: marked_bytes_hash.clone(),
            kind: "file".to_string(),
            size_bytes: b"degraded-bytes".len() as u64,
            rel_path: "out/wt.olean".to_string(),
        };
        let wt_marked_key = format!("wt-{marked_key}");
        let locks_before_wt = lock_count(&locks_dir);
        let (wt_manifest, wt_stored) = store.publish_ingested_worktree_action(
            None,
            &wt_marked_key,
            "tc",
            "worktree",
            &dir,
            "proj",
            &[],
            std::slice::from_ref(&unstaged),
            1,
            "trusted",
            0,
            None,
        )?;
        assert_eq!(
            (wt_manifest.as_str(), wt_stored),
            ("", 0),
            "a marked worktree publish answers the empty manifest and zero artifacts"
        );
        assert!(
            matches!(
                store.acquire_singleflight(&wt_marked_key, "tc", "zygote", "trusted")?,
                crate::db::SingleflightOutcome::Leader(_)
            ),
            "a marked worktree publish must write no `.done`"
        );
        assert_eq!(
            lock_count(&locks_dir),
            locks_before_wt,
            "a marked worktree publish must create no lock file"
        );
        // Clean control: the SAME call walks past the gate and dies on the absent
        // blob, proving the route live rather than refused at the entrance.
        let wt_clean_err = store
            .publish_ingested_worktree_action(
                None,
                &format!("wt-act-{clean_key}"),
                "tc",
                "worktree",
                &dir,
                "proj",
                &[],
                std::slice::from_ref(&unstaged),
                1,
                "trusted",
                0,
                None,
            )
            .expect_err("control: a clean worktree publish must reach the blob probe");
        assert!(
            format!("{wt_clean_err:#}").contains("missing or torn"),
            "control: the clean worktree publish must die at the blob probe, not the gate: {wt_clean_err:#}"
        );
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn cached_lake_environments_cannot_supply_verifier_executables() -> Result<()> {
        // Bound before the env lock: `session_fixture_root` takes that lock on first use.
        let fixture_root = crate::pack::tests::session_fixture_root();
        let dir = fixture_root.join(format!("cached-tools-{}", crate::pack::next_tmp_id()));
        fs::create_dir_all(&dir)?;
        let _cleanup = crate::pack::tests::RemoveOnDrop(dir.clone());
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        // Canonicalized BEFORE the key is computed: the resolves below canonicalize too, and
        // a key cut from the un-canonicalized spelling would never be the one they read.
        let dir = dir.canonicalize()?;
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _restore_lp = crate::pack::tests::ScopedEnvVar::unset("LEAN_PATH");
        let _restore_dm = crate::pack::tests::ScopedEnvVar::unset("TURBO_LEAN_DAEMON");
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
            // The three spawn keys, absolute: the form check requires them present and
            // non-empty, and this row must HIT (the point is that its TOOL entries cannot
            // survive the hit's sanitize), not heal away as a malformed row.
            (
                "LEAN_PATH".into(),
                dir.join(".lake/build/lib/lean").to_string_lossy().into_owned(),
            ),
            ("LEAN_SRC_PATH".into(), dir.to_string_lossy().into_owned()),
            (
                "LD_LIBRARY_PATH".into(),
                dir.join(".lake/build/lib").to_string_lossy().into_owned(),
            ),
        ]);
        store.put_lake_env(&key, &CacheFormLakeEnv::from_raw_for_tests(poisoned))?;
        let tools =
            crate::module_builder::ToolchainExecutables::resolve(&dir, &detect_toolchain(&dir))?;
        let (cached, hit) = resolve_lake_env(&store, &dir)?;
        assert!(hit);
        let shared = resolve_or_share_lake_env(&store, &dir, &key)?;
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
        Ok(())
    }

    /// `spawn_lake_env` builds `LD_LIBRARY_PATH` from tool-derived dirs only; the inherited
    /// value is appended at serve time, split and filtered: the spawn and serve halves below
    /// pin each side. This and the five tests after it were one ~250-line umbrella, one
    /// stretch per phase; each phase now runs on its OWN fixture, so a red names its phase
    /// and no phase inherits another's planted strays or leftover env.
    #[cfg(unix)]
    #[test]
    fn serve_appends_the_split_inherited_ld_value() -> Result<()> {
        use std::os::unix::ffi::OsStrExt;
        let Some(fx) = HealFixture::with_extra_unsets("ld-inherit", &["LD_LIBRARY_PATH"])? else {
            return Ok(());
        };
        let dir = fx.dir.clone();
        // Control: no package dir, no inherited value, no lossy entry. The fixture's own
        // seeding spawn ran under the same env lock with the same unsets, so it IS this
        // control — a second spawn here measured the same thing twice.
        let control = &fx.seeded;
        assert!(
            !control["LD_LIBRARY_PATH"].contains(char::REPLACEMENT_CHARACTER),
            "control: {}",
            control["LD_LIBRARY_PATH"]
        );
        // The inherited value is PER PROCESS and never cached: spawn's map must not carry it
        // (a cached map would freeze the first caller's library path), and serving appends
        // the current process's filtered value: the valid entry kept, the non-UTF-8 entry
        // dropped with a warning (the old env::var(..).unwrap_or_default() silently emptied
        // them all), and the empty entry dropped too (implicit cwd to the loader).
        let keep_dir = dir.join("keepme");
        fs::create_dir_all(&keep_dir)?;
        let mut inherited = keep_dir.as_os_str().as_bytes().to_vec();
        inherited.extend_from_slice(b"::");
        inherited.extend_from_slice(dir.as_os_str().as_bytes());
        inherited.extend_from_slice(b"/inh_\xff");
        std::env::set_var("LD_LIBRARY_PATH", std::ffi::OsStr::from_bytes(&inherited));
        let mut mixed = spawn_lake_env(&dir)?;
        assert!(
            !std::env::split_paths(&mixed["LD_LIBRARY_PATH"]).any(|p| p == keep_dir),
            "spawn must not cache the per-process inherited value: {}",
            mixed["LD_LIBRARY_PATH"]
        );
        assert!(
            !mixed["LD_LIBRARY_PATH"].contains(char::REPLACEMENT_CHARACTER),
            "spawn's tool-derived value must carry no lossy entry: {}",
            mixed["LD_LIBRARY_PATH"]
        );
        serve(&mut mixed)?;
        assert!(
            std::env::split_paths(&mixed["LD_LIBRARY_PATH"]).any(|p| p == keep_dir),
            "serving must append the valid inherited entry: {}",
            mixed["LD_LIBRARY_PATH"]
        );
        assert!(
            !mixed["LD_LIBRARY_PATH"].contains(char::REPLACEMENT_CHARACTER),
            "the non-UTF-8 inherited entry must be dropped, not converted: {}",
            mixed["LD_LIBRARY_PATH"]
        );
        assert!(
            !mixed["LD_LIBRARY_PATH"].contains("::") && !mixed["LD_LIBRARY_PATH"].ends_with(':'),
            "the empty inherited entry (implicit cwd to the loader) must be dropped: {}",
            mixed["LD_LIBRARY_PATH"]
        );
        std::env::remove_var("LD_LIBRARY_PATH");
        Ok(())
    }

    /// Inside the daemon OUTSIDE any request scope, the process's own inherited value
    /// belongs to whichever client started it, not the client being served, so the serve
    /// appends nothing rather than freeze a stranger's library path into every answer;
    /// UNDER a request scope the serve honors the SERVED client's carried values (library
    /// path and stack override); and a scope that carried NOTHING serves nothing. One
    /// decision (`inherited_ld_library_path`), three readings.
    #[cfg(unix)]
    #[test]
    fn daemon_and_scoped_serves_read_the_one_ld_decision() -> Result<()> {
        let Some(fx) =
            HealFixture::with_extra_unsets("ld-scoped", &["LD_LIBRARY_PATH", "LEAN_STACK_SIZE_KB"])?
        else {
            return Ok(());
        };
        let dir = fx.dir.clone();
        let keep_dir = dir.join("keepme");
        fs::create_dir_all(&keep_dir)?;
        let mut daemon_served = spawn_lake_env(&dir)?;
        std::env::set_var("LD_LIBRARY_PATH", &keep_dir);
        // A process-env SENTINEL stack value: without one, "the daemon/scope must not fall
        // through to the process env" is undetectable on this variable, because the
        // fall-through would read nothing and serve the default either way.
        let _stack_sentinel = crate::pack::tests::ScopedEnvVar::set("LEAN_STACK_SIZE_KB", "999111");
        std::env::set_var("TURBO_LEAN_DAEMON", "1");
        serve(&mut daemon_served)?;
        assert!(
            !std::env::split_paths(&daemon_served["LD_LIBRARY_PATH"]).any(|p| p == keep_dir),
            "the daemon must not append its own process's inherited value: {}",
            daemon_served["LD_LIBRARY_PATH"]
        );
        assert_eq!(
            daemon_served["LEAN_STACK_SIZE_KB"],
            crate::module_builder::DEFAULT_LEAN_STACK_SIZE_KB,
            "the daemon must not read its own process's stack override (the sentinel would show)"
        );
        // UNDER a request scope the serve honors the SERVED client's carried values — the
        // library path its request traveled with, and its stack override — and still never
        // the daemon's own process env (keep_dir stays set and no override is set here).
        let carried_dir = dir.join("carried-libs");
        fs::create_dir_all(&carried_dir)?;
        let mut scoped_served = spawn_lake_env(&dir)?;
        {
            let _scope = crate::module_builder::ScopedCallerEnvGuard::new(
                crate::module_builder::ScopedCallerEnv {
                    lean_path: None,
                    ld_library_path: Some(carried_dir.display().to_string()),
                    lean_stack_size_kb: Some("424242".to_string()),
                    caller_cwd: Some(dir.clone()),
                },
            );
            serve(&mut scoped_served)?;
        }
        assert!(
            std::env::split_paths(&scoped_served["LD_LIBRARY_PATH"]).any(|p| p == carried_dir),
            "a scoped serve must append the SERVED caller's carried library path: {}",
            scoped_served["LD_LIBRARY_PATH"]
        );
        assert!(
            !std::env::split_paths(&scoped_served["LD_LIBRARY_PATH"]).any(|p| p == keep_dir),
            "a scoped serve must not read the daemon's own process value: {}",
            scoped_served["LD_LIBRARY_PATH"]
        );
        assert_eq!(
            scoped_served["LEAN_STACK_SIZE_KB"], "424242",
            "a scoped serve must apply the SERVED caller's carried stack override"
        );
        // A scope that carried NOTHING serves nothing, however the daemon's own env reads:
        // None means "the client had no value", never "fall through to this process".
        let mut scoped_none = spawn_lake_env(&dir)?;
        {
            let _scope = crate::module_builder::ScopedCallerEnvGuard::new(
                crate::module_builder::ScopedCallerEnv {
                    lean_path: None,
                    ld_library_path: None,
                    lean_stack_size_kb: None,
                    caller_cwd: Some(dir.clone()),
                },
            );
            serve(&mut scoped_none)?;
        }
        assert!(
            !std::env::split_paths(&scoped_none["LD_LIBRARY_PATH"]).any(|p| p == keep_dir),
            "a scope with no carried library path must serve none: {}",
            scoped_none["LD_LIBRARY_PATH"]
        );
        assert_eq!(
            scoped_none["LEAN_STACK_SIZE_KB"],
            crate::module_builder::DEFAULT_LEAN_STACK_SIZE_KB,
            "a scope with no carried override must serve the default"
        );
        std::env::remove_var("TURBO_LEAN_DAEMON");
        std::env::remove_var("LD_LIBRARY_PATH");
        Ok(())
    }

    /// A non-UTF-8 folder under .lake/packages that no manifest lists is scan-only: BOTH
    /// sides skip it with a warning instead of failing every resolve — the LD scan when it
    /// holds a built .lake/build/lib, and the LEAN_PATH scan when it holds a built
    /// lib/lean. The claim is EQUALITY with a pre-stray control env: the old
    /// replacement-character assert could never fail, because the conversion REJECTS a
    /// non-UTF-8 path instead of lossy-converting it, so no code path mints U+FFFD.
    /// (A manifest-listed package keeps the hard failure on both sides:
    /// `manifest_listed_package_fails_the_spawn_hard`.)
    /// Linux-only, not cfg(unix): macOS filesystems refuse the non-UTF-8 fixture name at
    /// `create_dir_all`, so the plant itself cannot exist there.
    #[cfg(target_os = "linux")]
    #[test]
    fn scan_only_package_dirs_skip_both_variables() -> Result<()> {
        use std::os::unix::ffi::OsStrExt;
        let Some(fx) = HealFixture::with_extra_unsets("ld-scan", &["LD_LIBRARY_PATH"])? else {
            return Ok(());
        };
        let dir = fx.dir.clone();
        // The control: the same fixture's env BEFORE the stray exists — the fixture's own
        // seeding spawn, taken under the same env lock and unsets.
        let control = &fx.seeded;
        let mut raw = dir.as_os_str().as_bytes().to_vec();
        raw.extend_from_slice(b"/.lake/packages/d\xff");
        let pkg = PathBuf::from(std::ffi::OsStr::from_bytes(&raw));
        fs::create_dir_all(pkg.join(".lake/build/lib/lean"))?;
        assert!(
            !dir.join("lake-manifest.json").exists(),
            "fixture: no manifest may name the stray package"
        );
        let scanned = spawn_lake_env(&dir)?;
        for var in ["LD_LIBRARY_PATH", "LEAN_PATH"] {
            assert_eq!(
                scanned[var], control[var],
                "a scan-only non-UTF-8 package dir must be skipped, leaving {var} exactly as the pre-stray control"
            );
        }
        assert!(
            !std::env::split_paths(&scanned["LD_LIBRARY_PATH"]).any(|p| p == pkg.join(".lake/build/lib")),
            "the skipped package dir must not be on LD_LIBRARY_PATH: {}",
            scanned["LD_LIBRARY_PATH"]
        );
        Ok(())
    }

    /// A stray dir whose NAME is valid but which is symlinked INTO a non-UTF-8 dir SPLITS
    /// the two variables. On LEAN_PATH it must be skipped by the same rule as the hard check
    /// after it — the skip and that check share path_to_utf8_lean_path_entry; a string-only
    /// skip passes this one, the spawn's own check then fails, and with self-healing rows
    /// that would refuse the project permanently: the exact outcome the skip exists to
    /// prevent. The LD side KEEPS it: its rule is string-only (valid UTF-8 bytes), and the
    /// loader resolves symlinks itself. This pins the deliberate difference.
    /// Linux-only, not cfg(unix): macOS filesystems refuse the non-UTF-8 fixture name at
    /// `create_dir_all`, so the plant itself cannot exist there.
    #[cfg(target_os = "linux")]
    #[test]
    fn symlinked_stray_scan_dir_splits_the_two_variables() -> Result<()> {
        let Some(fx) = HealFixture::with_extra_unsets("ld-stray", &["LD_LIBRARY_PATH"])? else {
            return Ok(());
        };
        let dir = fx.dir.clone();
        // The control: the same fixture's env BEFORE the stray exists (the fixture's own
        // seeding spawn, under the same env lock and unsets), so the skip assert below is
        // EXACT equality — the old replacement-character read could never fire, because
        // the conversion REJECTS a non-UTF-8 path and no code path mints U+FFFD.
        let control = &fx.seeded;
        let stray_target = symlink_to_non_utf8_dir(&dir, b"stray_target_", ".lake/packages/straylink")?;
        fs::create_dir_all(stray_target.join(".lake/build/lib/lean"))?;
        let linked = spawn_lake_env(&dir)?;
        assert_eq!(
            linked["LEAN_PATH"], control["LEAN_PATH"],
            "a valid-name stray symlinked into a non-UTF-8 dir must be skipped on LEAN_PATH, leaving it exactly as the pre-stray control"
        );
        // The LD side KEEPS the stray: its rule is string-only (valid UTF-8 bytes), and the
        // loader resolves symlinks itself, so the validly named link is usable there while
        // LEAN_PATH's symlink-chasing rule drops it. This pins the deliberate difference.
        assert!(
            std::env::split_paths(&linked["LD_LIBRARY_PATH"])
                .any(|p| p == dir.join(".lake/packages/straylink/.lake/build/lib")),
            "the validly named stray must STAY on LD_LIBRARY_PATH (the string rule): {}",
            linked["LD_LIBRARY_PATH"]
        );
        Ok(())
    }

    /// A stray NAME with ':' — legal on Linux, but the path-list SEPARATOR — is skipped on
    /// BOTH variables: it is perfectly valid UTF-8, so the UTF-8 checks pass it, but joined
    /// into either variable it splits back out as fragments (one relative), and the spawn's
    /// absolute backstop would then fail the WHOLE resolve over a folder no manifest lists.
    /// A ';' NAME instead SPLITS the two variables on the separator rule: Lean splits
    /// LEAN_PATH on ':' only, so the entry is usable there and KEPT, while ld.so splits
    /// LD_LIBRARY_PATH on ';' too, so the LD scan skips it.
    #[cfg(unix)]
    #[test]
    fn separator_carrying_scan_dirs_split_by_variable() -> Result<()> {
        let Some(fx) = HealFixture::with_extra_unsets("ld-sep", &["LD_LIBRARY_PATH"])? else {
            return Ok(());
        };
        let dir = fx.dir.clone();
        fs::create_dir_all(dir.join(".lake/packages/we:ird/.lake/build/lib/lean"))?;
        let coloned = spawn_lake_env(&dir)?;
        assert!(
            !coloned["LEAN_PATH"].contains("we:ird"),
            "a ':'-named stray must be skipped on LEAN_PATH: {}",
            coloned["LEAN_PATH"]
        );
        assert!(
            !coloned["LD_LIBRARY_PATH"].contains("we:ird"),
            "a ':'-named stray must be skipped on LD_LIBRARY_PATH: {}",
            coloned["LD_LIBRARY_PATH"]
        );
        fs::remove_dir_all(dir.join(".lake/packages/we:ird"))?;
        // The ';' half, on the same fixture once the ':' stray is gone.
        fs::create_dir_all(dir.join(".lake/packages/we;ird/.lake/build/lib/lean"))?;
        let semi = spawn_lake_env(&dir)?;
        assert!(
            std::env::split_paths(&semi["LEAN_PATH"])
                .any(|p| p == dir.join(".lake/packages/we;ird/.lake/build/lib/lean")),
            "a ';'-named stray is a valid LEAN_PATH entry and must be KEPT there: {}",
            semi["LEAN_PATH"]
        );
        assert!(
            !semi["LD_LIBRARY_PATH"].contains("we;ird"),
            "a ';'-named stray must be skipped on LD_LIBRARY_PATH (ld.so splits on ';'): {}",
            semi["LD_LIBRARY_PATH"]
        );
        fs::remove_dir_all(dir.join(".lake/packages/we;ird"))?;
        Ok(())
    }

    /// A MANIFEST-LISTED package resolving into a non-UTF-8 dir fails the spawn hard: a
    /// declared dependency is not skippable. The collect VALIDATES first and consults
    /// `is_dir` only to pick the disposition of a FAILING entry: an EXISTING declared dir
    /// whose entry fails is the hard arm (this test — its `lib/lean` really exists, so the
    /// spawn refuses with the LEAN_PATH cause), while an ABSENT one is skipped with the
    /// once warning and makes the spawn uncacheable (the companion test below). The LD
    /// manifest arm never hard-fails — on its best-effort variable the same package DROPS
    /// with the once warning — but that drop is UNOBSERVABLE here, since this spawn
    /// refuses on the LEAN arm before any env exists to read; the drop is pinned by exact
    /// equality in `existing_non_utf8_manifest_package_drops_from_ld_not_the_spawn`, the
    /// shape where an env survives to read.
    /// Linux-only, not cfg(unix): macOS filesystems refuse the non-UTF-8 fixture name at
    /// `create_dir_all`, so the plant itself cannot exist there.
    #[cfg(target_os = "linux")]
    #[test]
    fn manifest_listed_package_fails_the_spawn_hard() -> Result<()> {
        let Some(fx) = HealFixture::with_extra_unsets("ld-mani", &["LD_LIBRARY_PATH"])? else {
            return Ok(());
        };
        let dir = fx.dir.clone();
        let mani_target = symlink_to_non_utf8_dir(&dir, b"mani_target_", ".lake/packages/manidep")?;
        // The lean lib dir EXISTS, so the entry's failing conversion takes the HARD arm.
        fs::create_dir_all(mani_target.join(".lake/build/lib/lean"))?;
        fs::write(
            dir.join("lake-manifest.json"),
            r#"{"version":7,"packagesDir":".lake/packages","packages":[{"type":"git","name":"manidep","inherited":false,"scope":""}]}"#,
        )?;
        let err = spawn_lake_env(&dir)
            .expect_err("a manifest-listed package in a non-UTF-8 dir must fail the spawn");
        assert!(
            format!("{err:#}").contains("non-UTF8 LEAN_PATH is unsupported"),
            "the declared-dependency failure fires on the LEAN_PATH arm first: {err:#}"
        );
        Ok(())
    }

    /// The ABSENT half of the declared-dependency rule, the bad-name-fetched-later shape:
    /// a manifest package whose dir is a DANGLING symlink into a non-UTF-8 target is
    /// SKIPPED on the LEAN side (the collect's walk reads the link's own target bytes and
    /// refuses them), while the LD side — which validates an entry's OWN bytes at its
    /// manifest spelling and leaves symlink resolution to ld.so — carries the unbuilt dir
    /// like any other declared dependency: the loader ignores a nonexistent entry, and
    /// nothing lossy is minted (the conversion REJECTS; nothing mints U+FFFD). The
    /// resolve is SERVED but NEVER PERSISTED (neither SQLite nor shm: the skip warning
    /// promises the hard arm "once it exists", and a cached row's key does not change
    /// when the package is fetched), and once the dir EXISTS the next resolve really
    /// reaches the hard arm with the LEAN_PATH cause. The LD side of an EXISTING
    /// non-UTF-8 package — the drop — is pinned where an env survives to read it, in
    /// `existing_non_utf8_manifest_package_drops_from_ld_not_the_spawn`.
    /// Linux-only, not cfg(unix): macOS filesystems refuse the non-UTF-8 fixture name at
    /// `create_dir_all`, so the plant itself cannot exist there.
    #[cfg(target_os = "linux")]
    #[test]
    fn skipped_declared_dir_is_served_but_never_cached_until_it_exists() -> Result<()> {
        let Some(fx) = HealFixture::with_extra_unsets("ld-manis", &["LD_LIBRARY_PATH"])? else {
            return Ok(());
        };
        let dir = fx.dir.clone();
        // The control: the fixture's env BEFORE the stray link and manifest exist — the
        // fixture's own seeding spawn, under the same env lock and unsets. The asserts
        // below are EXACT: LEAN_PATH must come back byte-equal (the stray is skipped),
        // and LD_LIBRARY_PATH must be the control plus exactly the declared dir's
        // manifest spelling, in the declared slot.
        let control = &fx.seeded;
        // NOTHING created at the target: the declared package is wholly absent (the
        // link dangles, so even the package dir's own canonicalize fails and the LD
        // push keeps the manifest spelling, whose bytes are clean).
        let mani_target = symlink_to_non_utf8_dir(&dir, b"manis_target_", ".lake/packages/manidep")?;
        fs::write(
            dir.join("lake-manifest.json"),
            r#"{"version":7,"packagesDir":".lake/packages","packages":[{"type":"git","name":"manidep","inherited":false,"scope":""}]}"#,
        )?;
        // The manifest write MOVES the cache key (`compute_lake_env_key` hashes the config
        // files), so the never-persisted asserts re-derive key and staging path: over the
        // fixture's pre-write snapshot they would name a row and a copy no resolve
        // touches, and could never fail.
        let (key, shm_env_path) = fx.current_key();
        assert_ne!(
            key, fx.key,
            "fixture: the manifest write must move the cache key"
        );
        let _post_write_shm_cleanup = crate::pack::tests::RemoveFileOnDrop(shm_env_path.clone());
        // Served twice (each resolve re-spawns), never persisted, nothing lossy on LD.
        for _ in 0..2 {
            let (env, hit) = resolve_lake_env(&fx.store, &dir)?;
            assert!(!hit, "an uncacheable spawn can never be a hit");
            assert_eq!(
                env["LEAN_PATH"], control["LEAN_PATH"],
                "the skipped declared dir must leave LEAN_PATH exactly as the control"
            );
            let mut expected_ld: Vec<PathBuf> =
                std::env::split_paths(&control["LD_LIBRARY_PATH"]).collect();
            expected_ld.insert(1, dir.join(".lake/packages/manidep/.lake/build/lib"));
            assert_eq!(
                std::env::split_paths(&env["LD_LIBRARY_PATH"]).collect::<Vec<_>>(),
                expected_ld,
                "the dangling declared dir rides LD_LIBRARY_PATH at its manifest spelling, right after the project's own lib: {}",
                env["LD_LIBRARY_PATH"]
            );
            assert!(
                !env["LD_LIBRARY_PATH"].contains('\u{FFFD}'),
                "nothing lossy may be minted onto LD_LIBRARY_PATH: {}",
                env["LD_LIBRARY_PATH"]
            );
            assert!(
                fx.store.get_lake_env(&key, &dir)?.is_none(),
                "a spawn that skipped a declared dir must not leave a SQLite row"
            );
            assert!(
                !shm_env_path.exists(),
                "a spawn that skipped a declared dir must not leave a shared-memory copy"
            );
        }
        // The dir is fetched later: the un-persisted skip means this resolve re-spawns
        // and the hard arm now runs, keeping the warning's promise.
        fs::create_dir_all(mani_target.join(".lake/build/lib/lean"))?;
        let err = resolve_lake_env(&fx.store, &dir)
            .expect_err("once the declared dir exists, its failing entry must refuse the resolve");
        assert!(
            format!("{err:#}").contains("non-UTF8 LEAN_PATH is unsupported"),
            "the fetched-later failure names the LEAN_PATH cause: {err:#}"
        );
        Ok(())
    }

    /// The EXISTING half of the manifest LD rule, the shape where the DROP is observable:
    /// a manifest package symlinked to an EXISTING non-UTF-8 dir that holds no
    /// `lib/lean`. The package root canonicalizes INTO the non-UTF-8 target, so the LEAN
    /// side takes the absent-skip (its `lib/lean` entry fails conversion while the dir is
    /// absent — the skip arm, and the spawn stays uncacheable), and the LD side's
    /// canonical `.lake/build/lib` dir cannot become a UTF-8 entry and is DROPPED with
    /// the once warning: `LD_LIBRARY_PATH` comes back byte-equal to the control, with
    /// nothing lossy minted. A hard failure on the manifest LD push turns this resolve
    /// into an error, and a carried or U+FFFD-spelled entry breaks the equality.
    /// Linux-only, not cfg(unix): macOS filesystems refuse the non-UTF-8 fixture name at
    /// `create_dir_all`, so the plant itself cannot exist there.
    #[cfg(target_os = "linux")]
    #[test]
    fn existing_non_utf8_manifest_package_drops_from_ld_not_the_spawn() -> Result<()> {
        let Some(fx) = HealFixture::with_extra_unsets("ld-manix", &["LD_LIBRARY_PATH"])? else {
            return Ok(());
        };
        let dir = fx.dir.clone();
        let control = &fx.seeded;
        let mani_target = symlink_to_non_utf8_dir(&dir, b"manix_target_", ".lake/packages/manidep")?;
        // The target EXISTS (the link resolves, so the package root canonicalizes into
        // the non-UTF-8 spelling) but holds nothing: no `lib/lean` for the LEAN side's
        // hard arm, so only the LD disposition is left to observe.
        fs::create_dir_all(&mani_target)?;
        fs::write(
            dir.join("lake-manifest.json"),
            r#"{"version":7,"packagesDir":".lake/packages","packages":[{"type":"git","name":"manidep","inherited":false,"scope":""}]}"#,
        )?;
        // The manifest write moves the cache key; assert the never-persisted pair under
        // the key this resolve really uses.
        let (key, shm_env_path) = fx.current_key();
        assert_ne!(
            key, fx.key,
            "fixture: the manifest write must move the cache key"
        );
        let _post_write_shm_cleanup = crate::pack::tests::RemoveFileOnDrop(shm_env_path.clone());
        let (env, hit) = resolve_lake_env(&fx.store, &dir)?;
        assert!(!hit, "an uncacheable skip spawn can never be a hit");
        assert_eq!(
            env["LEAN_PATH"], control["LEAN_PATH"],
            "the absent-skipped package must leave LEAN_PATH exactly as the control"
        );
        assert_eq!(
            env["LD_LIBRARY_PATH"], control["LD_LIBRARY_PATH"],
            "an existing non-UTF-8 manifest package is DROPPED from LD_LIBRARY_PATH — neither carried at some spelling nor lossy-converted"
        );
        assert!(
            !env["LD_LIBRARY_PATH"].contains('\u{FFFD}'),
            "nothing lossy may be minted onto LD_LIBRARY_PATH: {}",
            env["LD_LIBRARY_PATH"]
        );
        assert!(
            fx.store.get_lake_env(&key, &dir)?.is_none(),
            "a spawn that skipped a declared dir must not leave a SQLite row"
        );
        assert!(
            !shm_env_path.exists(),
            "a spawn that skipped a declared dir must not leave a shared-memory copy"
        );
        Ok(())
    }

    /// The loader takes the FIRST directory holding a name, so a DECLARED dependency's lib
    /// must precede any unlisted stray's on LD_LIBRARY_PATH: a stale `lake update`
    /// leftover with a same-named library would otherwise shadow the declared package's —
    /// the precompiled-module crash shape, one resolve taking its `.olean`s from the
    /// declared package and the native library from the stray. Red against the
    /// scan-before-declared push order; the stray sorts BEFORE the declared name here
    /// (`astray` < `zdep`), so a lexicographically ordered scan cannot pass it by accident
    /// and ONLY the loop order decides. The second declared package (`wdep`) is ABSENT and
    /// must land on the variable anyway — the fresh-clone LD shape: the loader ignores a
    /// nonexistent entry, the cached row's key does not change when the package builds,
    /// and an existence gate here would freeze a dependency-less LD_LIBRARY_PATH.
    #[cfg(unix)]
    #[test]
    fn declared_dependency_lib_precedes_scanned_stray_on_ld() -> Result<()> {
        let Some(fx) = HealFixture::with_extra_unsets("ld-order", &["LD_LIBRARY_PATH"])? else {
            return Ok(());
        };
        let dir = fx.dir.clone();
        let declared_lib = dir.join(".lake/packages/zdep/.lake/build/lib");
        let stray_lib = dir.join(".lake/packages/astray/.lake/build/lib");
        fs::create_dir_all(&declared_lib)?;
        fs::create_dir_all(&stray_lib)?;
        fs::write(
            dir.join("lake-manifest.json"),
            r#"{"version":7,"packagesDir":".lake/packages","packages":[{"type":"git","name":"zdep","inherited":false,"scope":""},{"type":"git","name":"wdep","inherited":false,"scope":""}]}"#,
        )?;
        let env = spawn_lake_env(&dir)?;
        let ld = env["LD_LIBRARY_PATH"].clone();
        let unbuilt_lib = dir.join(".lake/packages/wdep/.lake/build/lib");
        assert!(
            std::env::split_paths(&ld).any(|p| p == unbuilt_lib),
            "an ABSENT declared dependency's lib must be on LD_LIBRARY_PATH (no existence gate): {ld}"
        );
        let di = ld
            .find(declared_lib.to_str().expect("fixture path is UTF-8"))
            .expect("the declared dependency's lib must be on LD_LIBRARY_PATH");
        let si = ld
            .find(stray_lib.to_str().expect("fixture path is UTF-8"))
            .expect("the scanned stray's lib must be on LD_LIBRARY_PATH");
        assert!(
            di < si,
            "the DECLARED dependency's lib must precede the scanned stray's on LD_LIBRARY_PATH (the loader takes the first match): {ld}"
        );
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
            let shared = resolve_or_share_lake_env(&store, &project, "uncached-share")?;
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
        // Guards, not a hand save/restore: the serve expect below is a panic point between
        // the old set_var and its restore, which would leak the mixed LEAN_PATH into every
        // later test under the lock. TURBO_LEAN_DAEMON is unset like every serve-calling
        // sibling: in daemon mode `caller_lean_path_utf8` ignores the process LEAN_PATH,
        // so an ambient daemon flag would drop the entries the exact-equality assert
        // below expects.
        let _unset_lp = crate::pack::tests::ScopedEnvVar::unset("LEAN_PATH");
        let _restore_dm = crate::pack::tests::ScopedEnvVar::unset("TURBO_LEAN_DAEMON");
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_test_olean_inv_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let lib_dir = tmp_dir.join("lib");
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(lib_dir.join("Foo")).expect("create dummy LEAN_PATH dir");
        // The guards-over-hand-restore reasoning covers the fixture dir too: the many
        // asserts below are panic points ahead of any trailing cleanup.
        let _cleanup = crate::pack::tests::RemoveOnDrop(tmp_dir.clone());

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

        let _set_lp = crate::pack::tests::ScopedEnvVar::set("LEAN_PATH", &mixed_lp);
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
        serve(&mut lake_ev).expect("a fresh spawn result must serve");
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
        // Cleanup rides the RemoveOnDrop guard declared at the top, so a panic in any
        // assert above cleans up the same way the success path does.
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

    /// The lake-entry rule's named error must survive the MAIN build path, not only the
    /// `try_` callers the adversarial test exercises: `build_project_modules_native` goes
    /// through the scheduler, whose search-path read used to call the infallible wrapper
    /// and sentinel the whole LEAN_PATH, failing per module with the dir name dropped —
    /// or not at all when every module is a CAS hit. A project whose own path carries `:`
    /// makes every tool-derived entry a separator carrier, so the build must refuse up
    /// front, naming the dir.
    #[test]
    fn native_build_names_the_separator_dir_in_its_error() -> Result<()> {
        // The sibling fixture discipline: the session root (bound BEFORE the env lock,
        // which its first use takes), a drop-owned tree so a failing assert leaks nothing
        // into the shared temp root, and the toolchain SKIP guard so a host without the
        // toolchain skips instead of failing on the wrong error text.
        let fixture_root = crate::pack::tests::session_fixture_root();
        let base = fixture_root.join(format!("sep-native-{}", pack::next_tmp_id()));
        let proj = base.join("sep:proj");
        fs::create_dir_all(proj.join("Smoke"))?;
        let _cleanup = crate::pack::tests::RemoveOnDrop(base.clone());
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _unset_lp = crate::pack::tests::ScopedEnvVar::unset("LEAN_PATH");
        let _unset_daemon = crate::pack::tests::ScopedEnvVar::unset("TURBO_LEAN_DAEMON");
        fs::write(
            proj.join("lean-toolchain"),
            include_str!("../../../../lean/lean-toolchain"),
        )?;
        fs::write(
            proj.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage demo\n@[default_target]\nlean_lib «Smoke» where\n  globs := #[.one `Smoke.A]\n",
        )?;
        fs::write(proj.join("Smoke/A.lean"), "def a : Nat := 1\n")?;
        // The probe reads the dir's `lean-toolchain` and resolves executables by toolchain
        // NAME, so the `:` in the project path cannot trip it into a false skip.
        if !crate::pack::tests::skip_unless_toolchain(&proj) {
            return Ok(());
        }
        let mut store = TurboStore::open(Some(&proj.join(".turbo-test-store")))?;
        let err = crate::module_builder::build_project_modules_native(
            &mut store,
            &proj,
            &["Smoke.A".to_string()],
            "trusted-internal",
            1,
            false,
            true,
            None,
        )
        .expect_err("a `:`-carrying project dir must fail the native build up front");
        let msg = format!("{err:#}");
        // Either LAYER's refusal satisfies the pin, so long as the dir is NAMED: the
        // per-entry rule ("cannot be a LEAN_PATH entry") and the project-dir check
        // ("path-list separator") state the same fail-closed property, and this test must
        // not punish the refusal moving a layer earlier.
        assert!(
            msg.contains("sep:proj")
                && (msg.contains("cannot be a LEAN_PATH entry")
                    || msg.contains("path-list separator")),
            "the through-path error must name the dir through either layer's rule: {msg}"
        );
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
            std::env::set_var(DISALLOW_STATEMENT_CHANGES_ENV, "1");
            let err = ensure_no_statement_changes_for_check(&dir, Path::new("T.lean")).expect_err("statement edit must be refused");
            assert!(format!("{err:#}").contains("STATEMENT CHANGED"), "{err:#}");
            fs::write(dir.join("T.lean"), "theorem t : 1 = 1 := by rfl\n")?;
            ensure_no_statement_changes_for_check(&dir, Path::new("T.lean"))
        })();
        std::env::remove_var(DISALLOW_STATEMENT_CHANGES_ENV);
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
        if std::env::var_os("TURBO_LEAN_GIT").is_none() {
            std::env::set_var("TURBO_LEAN_GIT", &git_bin);
        }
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
        if std::env::var_os("TURBO_LEAN_GIT").is_none() {
            std::env::set_var("TURBO_LEAN_GIT", &git_bin);
        }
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

    #[cfg(unix)]
    #[test]
    fn slice2a_hidden_dep_native_staging_and_cone_seeding() -> Result<()> {
        use std::os::unix::fs::{symlink, MetadataExt};
        let _g = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let dir = std::env::temp_dir().join(format!("s2a-{}-{}", std::process::id(), crate::pack::next_tmp_id()));
        for sub in ["app/.lake/packages/Dep/Dep", "app/.lake/packages/Dep/lsrc/.hidden", "app/.lake/packages/Dep/esrc", "app/Unbuilt", "ext_a", "ext_b"] { fs::create_dir_all(dir.join(sub))?; }
        let base = dir.canonicalize()?;
        let (root, dep) = (base.join("app"), base.join("app/.lake/packages/Dep"));
        let tc = "leanprover/lean4:v4.36.0";
        let cfg_dirs = "leanLibDir = \"objs\"\nirDir = \"gen\"\n";
        for s in ["ext_a/Sym.lean", "ext_b/Sym.lean"] { fs::write(base.join(s), "def symVal : Nat := 5\n")?; }
        symlink(base.join("ext_a/Sym.lean"), dep.join("Dep/Sym.lean"))?;
        let dep_toml = |extra: &str| format!("name = \"dep\"\ndefaultTargets = [\"Dep\"]\n{cfg_dirs}{extra}[[lean_lib]]\nname = \"Dep\"\n[[lean_lib]]\nname = \"SubLib\"\nsrcDir = \"lsrc\"\n[[lean_exe]]\nname = \"dep_cli\"\nsrcDir = \"esrc\"\nroot = \"DMain\"\n");
        for (p, s) in [
            (root.join("lean-toolchain"), format!("{tc}\n")),
            (root.join("lakefile.toml"), format!("name = \"app\"\ndefaultTargets = [\"App\"]\n{cfg_dirs}[[require]]\nname = \"dep\"\npath = \".lake/packages/Dep\"\n[[lean_lib]]\nname = \"App\"\n[[lean_lib]]\nname = \"ExtraLib\"\n[[lean_exe]]\nname = \"tool\"\nroot = \"Main\"\n")),
            (root.join("lake-manifest.json"), "{\"name\":\"app\",\"version\":\"1.2.0\",\"packagesDir\":\".lake/packages\",\"packages\":[{\"type\":\"path\",\"dir\":\".lake/packages/Dep\",\"name\":\"dep\",\"configFile\":\"lakefile.toml\",\"inherited\":false}]}\n".into()),
            (dep.join("lakefile.toml"), dep_toml("")),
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
        let res = (|| -> Result<()> {
            let mut store = TurboStore::open(Some(&base.join("store")))?;
            let keys_all = |s: &TurboStore| -> Result<Vec<(String, String)>> {
                [[].as_slice(), &["App".to_string()], &["tool".to_string()]].into_iter()
                    .map(|t| compute_project_interface_key_fast_summary(s, &root, tc, t, "local_unaudited").map(|(k, ih, _)| (k, ih)))
                    .collect()
            };
            let k_base = keys_all(&store)?;
            for (path, edited, orig) in [
                (dep.join("Dep/Leaf.lean"), "def seed : Nat := 29\ntheorem dep_thm : 29 = 29 := rfl\n", "def seed : Nat := 11\ntheorem dep_thm : 11 = 11 := rfl\n"),
                (dep.join("lsrc/.hidden/DotMod.lean"), "def dotV : Nat := 9\n", "def dotV : Nat := 3\n"),
                (dep.join("esrc/DMain.lean"), "def dExtra : Nat := 1\ndef main : IO Unit := pure ()\n", "def main : IO Unit := pure ()\n"),
            ] {
                fs::write(&path, edited)?;
                for ((k0, i0), (k1, i1)) in k_base.iter().zip(&keys_all(&store)?) { assert!(k0 != k1 && i0 != i1); }
                fs::write(&path, orig)?;
            }
            fs::remove_file(dep.join("Dep/Sym.lean"))?; symlink(base.join("ext_b/Sym.lean"), dep.join("Dep/Sym.lean"))?;
            for ((k0, i0), (k1, i1)) in k_base.iter().zip(&keys_all(&store)?) { assert!(k0 != k1 && i0 != i1); }
            fs::write(dep.join("lakefile.toml"), dep_toml("weakLeanArgs = [\"-DwarningAsError=false\"]\n"))?;
            for ((k0, i0), (k1, i1)) in k_base.iter().zip(&keys_all(&store)?) { assert!(k0 != k1 && i0 != i1); }
            fs::write(dep.join("lakefile.toml"), dep_toml(""))?;
            symlink(dep.join("Dep"), dep.join("Dep/cycle"))?;
            assert!(compute_project_interface_key_fast_summary(&store, &root, tc, &[], "local_unaudited").is_err());
            assert!(compute_project_interface_key_fast_summary(&store, &root, tc, &["tool".into()], "local_unaudited").is_err());
            for f in ["Dep/cycle", "Dep/Sym.lean"] { fs::remove_file(dep.join(f))?; }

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
            for req in [false, true] { let _ = seed_project_theorem_shards(&mut store, &root, tc, "trusted", req)?; }
            let mut stmt = store.conn.prepare("SELECT o.rel_path FROM action_outputs o JOIN actions a ON a.action_key = o.action_key WHERE a.kind = 'theorem_shard' AND a.trust_domain = 'trusted' ORDER BY o.rel_path")?;
            let seeded_names: Vec<String> = stmt.query_map([], |r| r.get(0))?.collect::<std::result::Result<_, _>>()?;
            assert_eq!(seeded_names, vec!["thm:app_thm".to_string()]); drop(stmt);

            {
                // Drop guards: a panicking assert must not leak the exclude vars into the
                // tests that recover the poisoned env lock and run after this one.
                let _excl_guards = [
                    crate::pack::tests::ScopedEnvVar::set("TURBO_LEAN_CLI_EXCLUDE", "Dep,ExcludedReal/**"),
                    crate::pack::tests::ScopedEnvVar::set("TURBO_LEAN_EXCLUDE", "src/**,lsrc/**,esrc/**,Dep/**"),
                    crate::pack::tests::ScopedEnvVar::set("TURBO_LEAN_EXCLUDE_ROOT", &root.display().to_string()),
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
                assert_eq!(seed_project_theorem_shards_for_targets(&mut store, &root, tc, "trusted", &["ExtraLib".into()], false)?.1, 0);
            }

            let (froot, fdep) = (base.join("flat_app"), base.join("flat_app/.lake/packages/Dep"));
            for sub in ["cmd_a", "cmd_b", ".lake/packages/Dep/.lake/build/c", ".lake/packages/Dep/.lake/build/lib"] { fs::create_dir_all(froot.join(sub))?; }
            let flat_toml = |b_root: &str| format!("name = \"flat_app\"\ndefaultTargets = [\"tool_a\"]\nbuildDir = \"./out\"\nleanLibDir = \".\"\nirDir = \".\"\n[[require]]\nname = \"dep\"\npath = \".lake/packages/Dep\"\n[[lean_lib]]\nname = \"FApp\"\n[[lean_exe]]\nname = \"tool_a\"\nsrcDir = \"cmd_a\"\nroot = \"Main\"\n[[lean_exe]]\nname = \"tool_b\"\nsrcDir = \"cmd_b\"\nroot = \"{b_root}\"\n");
            for (p, s) in [
                (froot.join("lean-toolchain"), format!("{tc}\n")),
                (froot.join("lakefile.toml"), flat_toml("Main")),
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
            // Lake keys module jobs by name, so two executables sharing root `Main` fail closed.
            let dup = crate::module_builder::resolve_project_config(&froot).expect_err("duplicate executable root");
            assert!(format!("{dup:#}").contains("Duplicate Lake executable root `Main`"), "{dup:#}");
            fs::write(froot.join("lakefile.toml"), flat_toml("MainB"))?;
            crate::module_builder::clear_project_config_memo();
            let dup_cfg = crate::module_builder::resolve_project_config(&froot)?;
            let (et_a, _) = crate::module_builder::resolve_requested_exe_link_targets(&dup_cfg, &["tool_a".into()]);
            let (et_b, _) = crate::module_builder::resolve_requested_exe_link_targets(&dup_cfg, &["tool_b".into()]);
            assert!(super::build::collect_workspace_target_cone(&dup_cfg, &[], &et_a)?.1.iter().any(|s| s.src_path == froot.join("cmd_a/Main.lean")));
            assert!(super::build::collect_workspace_target_cone(&dup_cfg, &["FDep".into()], &et_b)?.1.iter().any(|s| s.src_path == froot.join("cmd_b/MainB.lean")));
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

            for p in [froot.join("./out/./FApp.olean"), PathBuf::from("./out/./FApp.olean")] {
                assert_eq!(super::build::clean_worktree_rel_path(&p, Path::new("."), &froot).as_deref(), Some("out/FApp.olean"));
            }
            assert!(super::build::clean_worktree_rel_path(Path::new("../escape.olean"), Path::new("."), &froot).is_none());
            {
                // Drop guard: a panicking assert must not leak the changed cwd.
                let _cwd_guard = crate::pack::tests::ScopedCwd::new()?;
                let (ws, rels) = (base.join("rel_ws"), [(".lake/packages/Dep/.lake/build/lib/lean/Dep.olean", 0xA5u8), (".lake/packages/Dep/.git/objects/pack/pack-1234.pack", 0x5Au8), (".lake/packages/Dep/.git/objects/pack/pack-1234.idx", 0x3Cu8)]);
                for wt in ["wt1", "wt2"] {
                    for (rel, byte) in rels {
                        let fp = ws.join(wt).join(rel); fs::create_dir_all(fp.parent().unwrap())?; fs::write(&fp, [byte; 512])?;
                        if rel.contains(".git/") { fs::set_permissions(&fp, fs::Permissions::from_mode(0o444))?; }
                    }
                }
                std::env::set_current_dir(&ws)?;
                assert_eq!(dedup_worktree_packages(&fstore, Path::new("wt1"))?["files_hardlinked"], 3);
                assert_eq!(dedup_worktree_packages(&fstore, Path::new("./wt1"))?["files_hardlinked"], 0);
                std::env::set_current_dir(ws.join("wt1"))?;
                assert_eq!(dedup_worktree_packages(&fstore, Path::new("../wt2"))?["files_hardlinked"], 3);
                std::env::set_current_dir(&ws)?;
                for (rel, byte) in rels {
                    let h = blake3::hash(&[byte; 512]).to_hex().to_string();
                    let (m1, m2, mc) = (fs::metadata(ws.join("wt1").join(rel))?, fs::metadata(ws.join("wt2").join(rel))?, fs::metadata(fstore.root.join("pkg_cas").join(&h[..2]).join(&h))?);
                    assert!(m1.ino() == m2.ino() && m1.ino() == mc.ino() && m1.nlink() >= 3 && (m1.permissions().mode() & 0o777) == 0o444);
                }
                let bh = fstore.store_immutable_blob(&[0x7Eu8; 256], "olean", "trusted", 1)?;
                assert_eq!(fstore.restore_blob_to_path(&bh, Path::new("rel_dir/rel_dst.olean"))?, "hardlink");
                let rm = fs::metadata(ws.join("rel_dir/rel_dst.olean"))?;
                assert!(rm.ino() == fs::metadata(fstore.blob_path(&bh))?.ino() && rm.nlink() >= 2 && (rm.permissions().mode() & 0o777) == 0o444);
            }

            let (droot, ddep) = (base.join("def_app"), base.join("def_app/.lake/packages/Dep"));
            fs::create_dir_all(&ddep)?;
            for (p, s) in [(droot.join("lean-toolchain"), format!("{tc}\n")), (droot.join("lakefile.toml"), "name = \"def_app\"\ndefaultTargets = [\"tool\"]\n[[require]]\nname = \"dep\"\npath = \".lake/packages/Dep\"\n[[lean_exe]]\nname = \"tool\"\nroot = \"Main\"\n".into()), (droot.join("lake-manifest.json"), "{\"name\":\"def_app\",\"version\":\"1.2.0\",\"packagesDir\":\".lake/packages\",\"packages\":[{\"type\":\"path\",\"dir\":\".lake/packages/Dep\",\"name\":\"dep\",\"configFile\":\"lakefile.toml\",\"inherited\":false}]}\n".into()), (ddep.join("lakefile.toml"), "name = \"dep\"\ndefaultTargets = [\"DDep\"]\n[[lean_lib]]\nname = \"DDep\"\n".into()), (ddep.join("DDep.lean"), "def ddepV : Nat := 40\n".into()), (droot.join("Main.lean"), "import DDep\ndef main : IO Unit := IO.println s!\"{ddepV + 2}\"\n".into())] { fs::write(p, s)?; }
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
        for e in WalkDir::new(&base).into_iter().flatten().filter(|e| e.file_type().is_dir()) {
            let _ = fs::set_permissions(e.path(), std::os::unix::fs::PermissionsExt::from_mode(0o755));
        }
        let _ = fs::remove_dir_all(&base);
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
            for exe in resolve_requested_exe_link_targets(&cfg, &targets).0 { files.extend(linked_executable_paths(&cfg, &exe)?.context("local only")?); }
            Ok(files)
        };
        let (ir, alpha) = (root.join(".lake/build/gen space"), collect("alpha")?);
        assert_eq!(alpha.len(), 10);
        for name in ["App/Main", "App/Helper"] { for sfx in ["", ".hash", ".trace"] { assert!(alpha.contains(&ir.join(format!("{name}.c.o.export{sfx}")))); } }
        for raw in ["App alpha", "alpha App", "@", "@app", "alpha +MainB", "alpha MainB.lean"] { assert_eq!(collect(raw)?, alpha, "{raw}"); }
        assert_eq!(collect("alpha beta")?.len(), 17);
        let (beta_tr, bytes) = (root.join(".lake/build/bin/beta.trace"), fs::read(root.join(".lake/build/bin/beta.trace"))?);
        let mut beta: serde_json::Value = serde_json::from_slice(&bytes)?;
        beta["inputs"][1][1] = serde_json::json!("00000000000006bb");
        fs::write(&beta_tr, serde_json::to_vec(&beta)?)?; assert_eq!(collect("beta").unwrap_err().to_string(), "local only");
        fs::write(&beta_tr, bytes)?;
        let (obj, obj_saved, obj_tr) = (ir.join("App/Main.c.o.export"), ir.join("saved.o"), ir.join("App/Main.c.o.export.trace"));
        fs::rename(&obj, &obj_saved)?;
        let orig_obj = fs::read(&obj_tr)?;
        let mut fetched: serde_json::Value = serde_json::from_slice(&orig_obj)?;
        fetched["synthetic"] = serde_json::json!(true); fetched["inputs"] = serde_json::json!([]);
        fs::write(&obj_tr, serde_json::to_vec(&fetched)?)?; assert_eq!(collect("alpha").unwrap_err().to_string(), "local only");
        fs::write(&obj_tr, orig_obj)?; symlink(&obj_saved, &obj)?;
        assert!(collect("alpha").unwrap_err().to_string().contains("ambiguous"));
        fs::remove_file(&obj)?; fs::rename(obj_saved, &obj)?;
        let (hash, saved) = (ir.join("App/Main.c.o.export.hash"), ir.join("saved"));
        fs::rename(&hash, &saved)?; assert!(collect("alpha").is_err());
        symlink(&saved, &hash)?; assert!(collect("alpha").is_err());
        fs::remove_file(&hash)?; fs::rename(saved, &hash)?;
        let (rsp, trace) = (root.join(".lake/build/bin/alpha.rsp"), root.join(".lake/build/bin/alpha.trace"));
        let orig = fs::read(&trace)?;
        let mut meta: serde_json::Value = serde_json::from_slice(&orig)?;
        meta["inputs"][0][1][1][1] = serde_json::json!([["libextra.so", "abc"]]);
        fs::write(&trace, serde_json::to_vec(&meta)?)?; assert_eq!(collect("alpha").unwrap_err().to_string(), "local only");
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
            let exes = resolve_requested_exe_link_targets(&cfg, &[]).0;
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
    if std::env::var_os("TURBO_LEAN_GIT").is_none() {
        std::env::set_var("TURBO_LEAN_GIT", &git_bin);
    }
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
