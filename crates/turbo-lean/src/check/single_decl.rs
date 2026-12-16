use anyhow::{Context, Result};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::Path;
use std::rc::Rc;
use std::time::Instant;

use crate::db::{self, SingleflightOutcome, TurboStore};
use crate::lake_build::{
    compute_shard_key_with_args, is_file_hash_verified_in_lake_build,
    is_file_verified_in_lake_build, resolve_lake_env, resolve_lean_bin, resolve_remote_lean_path,
    resolve_replayed_prebuilt_module_import,
};
use crate::pack;
use crate::splitter;

use super::diagnostics::{
    extract_mismatch_diagnostics, format_mismatch_diagnostics_summary, insert_allow_sorry_fields,
};
use super::identity::{confirm_decl_identity_with_budget, prewarm_local_check_zygote};
use super::make_attested_shard_receipt_bytes;
use super::remote::emit_remote_decl_result;

#[cfg(test)]
mod regression_tests {
    use super::*;
    use crate::check::{PrivateScratchDir, verified_private_temp_scratch_base};
    use crate::splitter::split_lean_source;
    use std::process::Command;

    #[test]
    fn test_cone_preserves_implicit_dependencies() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let scratch =
            PrivateScratchDir::create(&verified_private_temp_scratch_base()?, "cone_implicit")?;
        fs::write(
            scratch.path.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        for (prefix, target, retained) in [
            (
                "def «hidden helper» : Nat := 7\ndef message : String := s!\"{s!\"{«hidden helper»}\"}\"\n",
                "theorem good : message = \"7\" := rfl\n",
                "def «hidden helper»",
            ),
            (
                "def hiddenHelper : Nat := 7\ndef message : String := s!\"{hiddenHelper}\"\n",
                "theorem good : message = \"7\" := rfl\n",
                "def hiddenHelper",
            ),
            (
                "class AnonymousWitness (α : Type) where\n  value : α\ninstance : AnonymousWitness Nat := ⟨7⟩\n",
                "theorem good : AnonymousWitness.value (α := Nat) = 7 := rfl\n",
                "instance : AnonymousWitness Nat",
            ),
            (
                "class Witness (α : Type) where\n  value : α\ninstance namedWitness : Witness Nat := ⟨7⟩\n",
                "theorem good : Witness.value (α := Nat) = 7 := rfl\n",
                "instance namedWitness",
            ),
            (
                "def f (n : Nat) := 0 + n\n@[simp] theorem simplify_f (n : Nat) : f n = n := Nat.zero_add n\n",
                "theorem good (n : Nat) : f n = n := by simp\n",
                "theorem simplify_f",
            ),
            (
                "def f (n : Nat) := 0 + n\ntheorem simplify_f (n : Nat) : f n = n := Nat.zero_add n\nattribute [simp] simplify_f\n",
                "theorem good (n : Nat) : f n = n := by simp\n",
                "theorem simplify_f",
            ),
            (
                "structure Box where\n  val : Nat\n@[ext] theorem box_ext {a b : Box} (h : a.val = b.val) : a = b := by cases a; cases b; simp_all\n",
                "theorem good {a b : Box} (h : a.val = b.val) : a = b := by ext; exact h\n",
                "theorem box_ext",
            ),
            (
                "structure Box where\n  val : Nat\n@[coe] def Box.toNat (b : Box) : Nat := b.val\ninstance namedCoe : Coe Box Nat := ⟨Box.toNat⟩\n",
                "theorem good (b : Box) : (b : Nat) = b.val := rfl\n",
                "@[coe] def Box.toNat",
            ),
        ] {
            let src = format!("import Lean\n{prefix}theorem wip : False := sorry\n{target}");
            let split = split_lean_source(&src, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
            let cone = build_cone_scoped_decl_audit_source(&src, &split.shards[idx]);
            assert!(cone.contains(retained), "missing {retained}: {cone}");
            assert!(!cone.contains("theorem wip"), "{cone}");
            fs::write(scratch.path.join("Cone.lean"), &cone)?;
            let output = Command::new("lean")
                .arg("Cone.lean")
                .current_dir(&scratch.path)
                .output()?;
            assert!(
                output.status.success(),
                "{cone}\n{}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
        }
        scratch.remove()?;
        Ok(())
    }

    #[test]
    fn test_clean_decl_uses_interpolation_and_anonymous_instances() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let scratch =
            PrivateScratchDir::create(&verified_private_temp_scratch_base()?, "clean_cone")?;
        fs::write(
            scratch.path.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        fs::write(
            scratch.path.join("lakefile.toml"),
            "name = \"fixture\"\n[[lean_lib]]\nname = \"Cone\"\n",
        )?;
        for source in [
            "def hiddenHelper : Nat := 7\ndef message : String := s!\"{hiddenHelper}\"\ntheorem good : message = \"7\" := rfl\n",
            "class Witness (α : Type) where\n  value : α\ninstance (priority := 100) : Witness Nat where\n  value := 7\ntheorem good : Witness.value (α := Nat) = 7 := rfl\n",
        ] {
            let file = scratch.path.join("Cone.lean");
            fs::write(&file, source)?;
            let mut store = TurboStore::open(Some(
                &scratch
                    .path
                    .join(format!("store_{}", crate::pack::next_tmp_id())),
            ))?;
            let result = crate::check::evaluate_check_command_value(
                &mut store,
                file,
                Some("good".into()),
                scratch.path.clone(),
            )?;
            assert_eq!(result["status"], "theorem_verified", "{result}");
            let result = crate::check::run_check_command_inner(
                &mut store,
                false,
                false,
                false,
                false,
                scratch.path.join("Cone.lean"),
                Some("good".into()),
                scratch.path.clone(),
                None,
                false,
                None,
                true,
            )?;
            assert_eq!(result["status"], "theorem_verified", "{result}");
        }
        scratch.remove()?;
        Ok(())
    }

    #[test]
    fn test_cone_synthesis_attributes_and_anonymous_binders() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        for attribute in [
            "deriving",
            "elab_as_elim",
            "norm_cast",
            "aesop",
            "default_instance",
            "init",
            "builtin_init",
        ] {
            let source = format!(
                "@[{attribute}] def helper : Nat := 1\ntheorem good : True := True.intro\n"
            );
            let split = split_lean_source(&source, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
            assert!(
                build_cone_scoped_decl_audit_source(&source, &split.shards[idx])
                    .contains("def helper"),
                "{attribute}"
            );
            let source = format!(
                "structure Other where\n  value : Nat\naxiom bad : Other\n@[{attribute}] def helper : Other := bad\ntheorem good : True := True.intro\n"
            );
            let split = split_lean_source(&source, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
            assert!(
                !audited_cone_source(&source, &split.shards[idx])?.contains("def helper"),
                "{attribute}"
            );
        }
        for header in [
            "instance [Inhabited α] : Witness α where",
            "instance (priority := 100) : Witness Nat where",
            "instance #[priority] : Witness Nat where",
        ] {
            assert_eq!(
                cone_classify_decl(header),
                Some(("instance", String::new()))
            );
        }
        Ok(())
    }

    #[test]
    fn test_cone_interpolation_lexical_boundaries() {
        for source in [
            r##"s!"literalWip { hiddenHelper }""##,
            r##"s!"\α {hiddenHelper}""##,
            r##"s!"{s!"literalWip {hiddenHelper}"}""##,
            r##"s!"{ ({ value := hiddenHelper } : Box) } literalWip""##,
            r##"s!"{ (hiddenHelper, "} literalWip", r#"{ literalWip"#, '{') }""##,
            "s!\"{ /- } literalWip /- { -/ -/ hiddenHelper -- } literalWip\n }\"",
        ] {
            let tokens = cone_extract_ident_tokens(source);
            assert!(
                tokens.iter().any(|name| name == "hiddenHelper"),
                "{source}: {tokens:?}"
            );
            assert!(
                !tokens.iter().any(|name| name == "literalWip"),
                "{source}: {tokens:?}"
            );
        }
        assert!(
            cone_extract_ident_tokens("«hidden helper»").contains(&"hidden helper".to_string())
        );
        for source in [
            r##""hiddenHelper""##,
            r##"r#"hiddenHelper"#"##,
            r##"s!"hiddenHelper""##,
        ] {
            assert!(
                !cone_extract_ident_tokens(source)
                    .iter()
                    .any(|name| name == "hiddenHelper")
            );
        }
    }

    #[test]
    fn test_cone_dirty_implicit_dependencies_do_not_fall_back() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let scratch =
            PrivateScratchDir::create(&verified_private_temp_scratch_base()?, "dirty_implicit")?;
        fs::write(
            scratch.path.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        fs::write(
            scratch.path.join("lakefile.toml"),
            "name = \"fixture\"\n[[lean_lib]]\nname = \"Cone\"\n",
        )?;
        for source in [
            "class Witness where
  value : Nat
instance (priority := 100) : Witness := ⟨7⟩
instance (priority := 200) : Witness := sorry
theorem good : Witness.value = 7 := rfl
",
            "def value : Nat := 7
@[simp] theorem clean : value = 7 := rfl
@[simp] theorem dirty : value = 7 := sorry
theorem good : value = 7 := by simp
",
            "def value : Nat := 7\ntheorem clean : value = 7 := rfl\nattribute [simp] clean\ntheorem dirty : value = 7 := sorry\nattribute [simp] dirty\ntheorem good : value = 7 := by simp\n",
            "@[simp] theorem clean : True := True.intro\n@[simp] theorem dirty : True := sorry\ntheorem good : True := by simp\n",
            "@[simp] theorem dirty : 0 = 1 := sorry\ntheorem good : 0 = 0 := by simp\n",
            "class Witness where\n  value : Nat\ndef hidden : Nat := sorry\ninstance (priority := 100) : Witness := ⟨7⟩\ninstance (priority := 200) : Witness := ⟨hidden⟩\ntheorem good : Witness.value = 7 := rfl\n",
            "syntax \"chosen\" : term
macro_rules | `(chosen) => `(True.intro)
macro_rules | `(chosen) => `(sorry)
theorem good : True := chosen
",
            "macro \"chosen\" : term => `(sorry)
theorem good : True := chosen
",
            "notation \"chosen\" => (sorry : True)\ntheorem good : True := chosen\n",
            "macro \"unused\" : term => `(sorry)\ntheorem good : True := True.intro\n",
        ] {
            let split = split_lean_source(source, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
            let cone = build_cone_scoped_decl_audit_source(source, &split.shards[idx]);
            assert!(cone.contains("sorry"), "{cone}");
            let file = scratch.path.join("Cone.lean");
            fs::write(&file, source)?;
            let mut store = TurboStore::open(Some(
                &scratch
                    .path
                    .join(format!("store_{}", crate::pack::next_tmp_id())),
            ))?;
            assert!(
                crate::check::evaluate_check_command_value(
                    &mut store,
                    file,
                    Some("good".into()),
                    scratch.path.clone()
                )
                .is_err(),
                "{cone}"
            );
        }
        let source = "class Witness where
  value : Nat
class Other where
  value : Nat
instance : Witness := ⟨7⟩
instance : Other := sorry
theorem good : Witness.value = 7 := rfl
";
        let split = split_lean_source(source, &[]);
        let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
        let cone = audited_cone_source(source, &split.shards[idx])?;
        assert!(!cone.contains("sorry"), "{cone}");
        let file = scratch.path.join("Cone.lean");
        fs::write(&file, source)?;
        let mut store = TurboStore::open(Some(&scratch.path.join("store_clean")))?;
        assert_eq!(
            crate::check::evaluate_check_command_value(
                &mut store,
                file,
                Some("good".into()),
                scratch.path.clone()
            )?["status"],
            "theorem_verified"
        );
        scratch.remove()?;

        Ok(())
    }

    #[test]
    fn test_cone_imported_implicit_dependencies_fail_closed() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let scratch =
            PrivateScratchDir::create(&verified_private_temp_scratch_base()?, "imported_implicit")?;
        fs::write(
            scratch.path.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        let target = "theorem good : ∃ n : Nat, n = n := ⟨default, rfl⟩\n";
        let source = format!("instance : Inhabited Nat := ⟨sorry⟩\n{target}");
        let file = scratch.path.join("Cone.lean");
        fs::write(&file, &source)?;
        let mut store = TurboStore::open(Some(&scratch.path.join("store")))?;
        let error = crate::check::evaluate_check_command_value(
            &mut store,
            file.clone(),
            Some("good".into()),
            scratch.path.clone(),
        )
        .expect_err("imported instance must not fall back to the standard instance");
        assert!(
            format!("{error:#}").contains("declaration cone"),
            "{error:#}"
        );
        let source = format!(
            "structure UnrelatedLocalType where\n  value : Nat\ninstance : Inhabited UnrelatedLocalType := ⟨sorry⟩\n{target}"
        );
        fs::write(&file, &source)?;
        assert_eq!(
            crate::check::evaluate_check_command_value(
                &mut store,
                file,
                Some("good".into()),
                scratch.path.clone(),
            )?["status"],
            "theorem_verified"
        );
        scratch.remove()?;
        Ok(())
    }

    #[test]
    fn test_cone_round15_trigger_syntax() {
        for source in [
            "(value n = hidden n)",
            "((value n = hidden n))",
            "forall\n(n : Nat), (value n = hidden n)",
            "∀ (n : Nat), True → (value n = hidden n)",
        ] {
            assert_eq!(
                cone_match_trigger(source, true, false, false).trim(),
                "value n"
            );
        }
        for source in [
            "value = hidden ∧ other = hidden",
            "(value = hidden /\\ other = hidden)",
        ] {
            assert_eq!(cone_match_trigger(source, true, false, false), "");
        }
        for operator in [":=", "==", "!=", "<=", ">=", "=>"] {
            assert!(cone_split_top_level(&format!("a {operator} b"), &["="]).is_none());
        }
        for header in [
            "instance ( priority := 200 ) namedInst : Witness := ⟨7⟩",
            "instance (priority := (100 + 100)) namedInst : Witness := ⟨7⟩",
        ] {
            assert_eq!(
                cone_classify_decl(header),
                Some(("instance", "namedInst".into()))
            );
        }
        for source in [
            "@[reducible] def d (_ : Type) := Nat",
            "@[reducible] def d.{u} (_ : Type u) := Nat",
            "@[reducible] def d : Type → Type := fun _ => Nat",
            "@[reducible] def d := (fun (_ : Type) => Nat)",
            "@[reducible] def d := λ (_ : Type) => Nat",
        ] {
            let signature = cone_command_header(splitter::strip_decl_prefixes(source));
            let result = cone_split_top_level(signature, &[":"]);
            assert!(
                cone_parameterized_alias(
                    source,
                    "def",
                    "d",
                    result.map(|(_, r)| r).unwrap_or(signature),
                    result.is_some()
                ),
                "{source}"
            );
        }
        assert!(!cone_parameterized_alias(
            "def d := Nat",
            "def",
            "d",
            "def d",
            false
        ));
    }

    #[test]
    fn test_cone_round15_implicit_policies_fail_closed() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let scratch =
            PrivateScratchDir::create(&verified_private_temp_scratch_base()?, "round15_policies")?;
        fs::write(
            scratch.path.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        let file = scratch.path.join("Cone.lean");
        let mut store = TurboStore::open(Some(&scratch.path.join("store")))?;
        for source in [
            "structure Unrelated where v : Nat\n@[default_instance 2000] instance : HMul Unrelated Nat Unrelated := ⟨fun _ _ => sorry⟩\ntheorem good : True := True.intro\n",
            "structure Unrelated where v : Nat\ndef myInst : Inhabited Unrelated := ⟨sorry⟩\nattribute [default_instance 2000] myInst\ntheorem good : True := True.intro\n",
            "structure Unrelated where v : Nat\nclass Pick (α : outParam Type) (β : Type) where val : β\ninstance : Pick Unrelated Nat := ⟨sorry⟩\ntheorem good : ∃ n : Nat, n = n := ⟨Pick.val, rfl⟩\n",
            "structure Unrelated where v : Nat\nclass Pick (α : semiOutParam Type) (β : Type) where val : β\ninstance : Pick Unrelated Nat := ⟨sorry⟩\ntheorem good : ∃ n : Nat, n = n := ⟨Pick.val, rfl⟩\n",
            "structure Unrelated where v : Nat\ninstance : Membership Unrelated Nat := ⟨fun _ _ => sorry⟩\ntheorem good : True := True.intro\n",
            "def myInst := (⟨sorry⟩ : Inhabited Nat)\nattribute [instance] myInst\ntheorem good : ∃ n : Nat, n = n := ⟨default, rfl⟩\n",
            "def helper := (sorry : Nat)\nattribute [ext] helper\ntheorem good : True := True.intro\n",
            "structure Unrelated where v : Nat\ndef untypedInst := (⟨sorry⟩ : Inhabited Nat)\ndef typedInst : Inhabited Unrelated := ⟨⟨0⟩⟩\nattribute [instance] untypedInst typedInst\ntheorem good : True := True.intro\n",
            "structure Unrelated where v : Nat\ndef typedInst : Inhabited Unrelated := ⟨sorry⟩\nattribute [instance] typedInst missingInst\ntheorem good : True := True.intro\n",
            "structure Unrelated where v : Nat\n@[simp] def dirty (_ : Unrelated) := (sorry : 0 = 1)\ntheorem good : True := True.intro\n",
            "structure Unrelated where v : Nat\n@[class] structure Pick.{u} (α : outParam (Type u)) (β : Type) where val : β\ninstance : Pick.{0} Unrelated Nat := ⟨sorry⟩\ntheorem good : ∃ n : Nat, n = n := ⟨Pick.val, rfl⟩\n",
            "structure Unrelated where v : Nat\n@[class] inductive Pick (α : semiOutParam Type) (β : Type) where | mk : β → Pick α β\ninstance : Pick Unrelated Nat := .mk sorry\ntheorem good : ∃ p : Pick Nat Nat, p = p := ⟨.mk 0, rfl⟩\n",
            "def value (n : Nat) := n\ndef hidden (n : Nat) := n\n@[simp] theorem dirty (n : Nat) : (value n = hidden n) := sorry\ntheorem good : value 0 = 0 := rfl\n",
            "def value (n : Nat) := n\ndef hidden (n : Nat) := n\n@[simp] theorem dirty : forall\n(n : Nat), (value n = hidden n) := sorry\ntheorem good : value 0 = 0 := rfl\n",
            "def hidden := True\n@[simp] theorem dirty : hidden ∧ True := sorry\ntheorem good : True := by simp\n",
            "structure Unrelated where v : Nat\n@[reducible] def d (_ : Type) := Nat\nabbrev Alias := d Unrelated\ninstance : Inhabited Alias := ⟨sorry⟩\ntheorem good : ∃ n : Nat, n = n := ⟨default, rfl⟩\n",
            "structure Unrelated where v : Nat\n@[reducible] def d : Type → Type := fun _ => Nat\nabbrev Alias := d Unrelated\ninstance : Inhabited Alias := ⟨sorry⟩\ntheorem good : ∃ n : Nat, n = n := ⟨default, rfl⟩\n",
            "structure Unrelated where v : Nat\n@[reducible] def d := (fun (_ : Type) => Nat)\nabbrev Alias := d Unrelated\ninstance : Inhabited Alias := ⟨sorry⟩\ntheorem good : ∃ n : Nat, n = n := ⟨default, rfl⟩\n",
        ] {
            let split = split_lean_source(source, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
            let cone = build_cone_scoped_decl_audit_source(source, &split.shards[idx]);
            assert!(cone.contains("sorry"), "{source}\ncone: {cone}");
            fs::write(&file, source)?;
            let error = crate::check::evaluate_check_command_value(
                &mut store,
                file.clone(),
                Some("good".into()),
                scratch.path.clone(),
            )
            .expect_err("matching implicit dependency must fail closed");
            assert!(
                format!("{error:#}").contains("declaration cone"),
                "{source}\n{error:#}"
            );
        }
        for prefix in [
            "structure Unrelated where v : Nat\ninstance : Inhabited Unrelated := ⟨sorry⟩\n",
            "def unrelated := 0\ndef hidden := 0\n@[csimp] theorem dirty : unrelated = hidden := sorry\n",
        ] {
            let source = format!("{prefix}theorem good : True := True.intro\n");
            let split = split_lean_source(&source, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
            let cone = audited_cone_source(&source, &split.shards[idx])?;
            assert!(!cone.contains("sorry"), "{cone}");
        }
        scratch.remove()?;
        Ok(())
    }

    #[test]
    fn test_cone_scoped_audit_standalone_attribute_mixed_targets() -> Result<()> {
        for attribute in ["instance", "instance 2000"] {
            let source = format!(
                "class Witness where pf : True\nstructure Unrelated where v : Nat\ndef dirtyWitness : Witness := ⟨sorry⟩\ndef cleanUnrelated : Inhabited Unrelated := ⟨⟨0⟩⟩\nattribute [{attribute}] dirtyWitness cleanUnrelated\ntheorem good : True := Witness.pf\n"
            );
            let split = split_lean_source(&source, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
            let cone = build_cone_scoped_decl_audit_source(&source, &split.shards[idx]);
            for retained in [
                "def dirtyWitness",
                "def cleanUnrelated",
                "attribute [",
                "sorry",
            ] {
                assert!(cone.contains(retained), "{cone}");
            }
            assert!(audited_cone_source(&source, &split.shards[idx]).is_err());
        }
        Ok(())
    }

    #[test]
    fn test_cone_universe_levels_and_standalone_class_attributes() -> Result<()> {
        assert_eq!(
            cone_extract_ident_tokens("Inhabited.{u + 1} (ULift.{u} Nat)"),
            ["Inhabited", "ULift", "Nat"]
        );
        assert_eq!(
            cone_match_trigger("_root_.Membership.{u, v} α β", false, true, false),
            "_root_.Membership"
        );
        for parameter in ["outParam", "semiOutParam"] {
            let source = format!(
                "structure Unrelated where v : Nat\nstructure Pick (α : {parameter} Type) (β : Type) where val : β\nattribute [class] Pick\ninstance : Pick Unrelated Nat := ⟨sorry⟩\ntheorem good : ∃ p : Pick Nat Nat, p = p := ⟨⟨0⟩, rfl⟩\n"
            );
            let split = split_lean_source(&source, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
            let cone = build_cone_scoped_decl_audit_source(&source, &split.shards[idx]);
            assert!(cone.contains("sorry"), "{cone}");
            assert!(audited_cone_source(&source, &split.shards[idx]).is_err());
        }
        let source = "universe u\ndef u := 0\ninstance : Inhabited.{u + 1} (ULift.{u} Nat) := ⟨sorry⟩\ntheorem good : ∃ n : ULift.{u} Nat, n = n := ⟨default, rfl⟩\n";
        let split = split_lean_source(source, &[]);
        let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
        let cone = build_cone_scoped_decl_audit_source(source, &split.shards[idx]);
        assert!(cone.contains("sorry"), "{cone}");
        assert!(!cone.contains("def u"), "{cone}");
        assert!(audited_cone_source(source, &split.shards[idx]).is_err());
        Ok(())
    }

    #[test]
    fn test_dirty_mutual_peer_bypasses_attested_cache_hit() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let scratch =
            PrivateScratchDir::create(&verified_private_temp_scratch_base()?, "mutual_cache")?;
        let toolchain = "leanprover/lean4:v4.36.0";
        fs::write(
            scratch.path.join("lean-toolchain"),
            format!("{toolchain}\n"),
        )?;
        let file = scratch.path.join("Cone.lean");
        let source = "mutual\ntheorem good : True := dirty\ntheorem dirty : True := sorry\nend\n";
        fs::write(&file, source)?;
        let split = split_lean_source(source, &[]);
        let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
        let shard = &split.shards[idx];
        let cone = build_cone_scoped_decl_audit_source(source, shard);
        assert!(split.hygiene.is_clean_modulo_sorry());
        assert!(
            !splitter::audit_hygiene(&splitter::strip_lean_comments(&cone))
                .is_clean_for_certification()
        );
        let attested = crate::check::confirm_decl_identity(source, shard, &scratch.path, &file)?;
        let key = compute_shard_key_with_args(toolchain, shard, &[], None);
        let receipt = make_attested_shard_receipt_bytes(
            shard.decl_name(),
            &shard.prefix_env_hash,
            &shard.stmt_hash,
            &shard.proof_hash,
            db::now_unix(),
            Some(&attested.kernel_type_hash),
        )?;
        let mut store = TurboStore::open(Some(&scratch.path.join("store")))?;
        store.batch_publish_theorem_shards(
            toolchain,
            "trusted",
            &[(key.clone(), shard.decl_name().into(), receipt, 1)],
        )?;
        assert!(store.has_attested_decl_receipt(
            &key,
            "trusted",
            shard.decl_name(),
            &attested.kernel_type_hash
        ));
        let result = crate::check::run_check_command_inner(
            &mut store,
            true,
            true,
            false,
            false,
            file.clone(),
            Some("good".into()),
            scratch.path.clone(),
            None,
            false,
            None,
            false,
        );
        let error = result.expect_err("dirty mutual peer must not reuse the attested receipt");
        assert!(
            format!("{error:#}").contains("declaration cone"),
            "{error:#}"
        );
        let result = crate::check::run_check_command_inner(
            &mut store,
            true,
            true,
            false,
            false,
            file,
            Some("good".into()),
            scratch.path.clone(),
            None,
            false,
            None,
            true,
        )?;
        assert_ne!(result["status"], "theorem_cache_hit", "{result}");
        assert_eq!(result["zygote_used"], true, "{result}");
        scratch.remove()?;
        Ok(())
    }

    #[test]
    fn test_cone_rewrite_and_output_parameter_triggers() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let source = "structure UnrelatedLocalType where v : Nat\ndef MyAlias := UnrelatedLocalType\nattribute [abbrev] MyAlias\ninstance : Inhabited MyAlias := ⟨sorry⟩\ntheorem good : True := True.intro\n";
        let split = split_lean_source(source, &[]);
        let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
        let cone = build_cone_scoped_decl_audit_source(source, &split.shards[idx]);
        assert!(!cone.contains("MyAlias"), "{cone}");
        let scratch =
            PrivateScratchDir::create(&verified_private_temp_scratch_base()?, "rewrite_triggers")?;
        fs::write(
            scratch.path.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        let mut store = TurboStore::open(Some(&scratch.path.join("store")))?;
        let file = scratch.path.join("Cone.lean");
        for source in [
            "def value (n : Nat) := n\ndef hidden (n : Nat) := n\n@[simp 2000] theorem dirty (n : Nat) : value n = hidden n := sorry\ntheorem good : value 0 = 0 := by simp [value]\n",
            "def value (n : Nat) := n\ndef hidden (n : Nat) := n\ntheorem dirty (n : Nat) : value n = hidden n := sorry\nattribute [simp] dirty\ntheorem good : value 0 = 0 := by simp [value]\n",
            "def hidden := 1\n@[simp high] theorem nat_add_sorry : 1 + 0 = (let _ := hidden; 1) := sorry\ntheorem good : 1 + 0 = 1 := by simp\n",
            "structure UnrelatedLocalType where v : Nat\n@[default_instance 2000] instance : HMul Nat Nat UnrelatedLocalType := ⟨fun _ _ => sorry⟩\ntheorem good : True := by have _ := (1 : Nat) * (2 : Nat); trivial\n",
            "structure UnrelatedLocalType where v : Nat\nclass Pick (α : Type) (β : outParam Type) where val : α\ninstance : Pick Nat UnrelatedLocalType := ⟨sorry⟩\ntheorem good : ∃ n : Nat, n = n := ⟨Pick.val, rfl⟩\n",
        ] {
            let split = split_lean_source(source, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
            let cone = build_cone_scoped_decl_audit_source(source, &split.shards[idx]);
            assert!(cone.contains("sorry"), "{source}\ncone: {cone}");
            fs::write(&file, source)?;
            let error = crate::check::evaluate_check_command_value(
                &mut store,
                file.clone(),
                Some("good".into()),
                scratch.path.clone(),
            )
            .expect_err("active implicit dependency must fail closed");
            assert!(
                format!("{error:#}").contains("declaration cone"),
                "{error:#}"
            );
        }
        assert_eq!(
            cone_classify_decl("instance (priority := 200) namedInst : UnrelatedWitness := ⟨7⟩"),
            Some(("instance", "namedInst".into()))
        );
        let source = "class UnrelatedWitness where v : Nat\ninstance (priority := 200) namedInst : UnrelatedWitness := ⟨7⟩\ntheorem good : namedInst.v = 7 := rfl\n";
        let split = split_lean_source(source, &[]);
        let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
        assert!(
            build_cone_scoped_decl_audit_source(source, &split.shards[idx])
                .contains("instance (priority := 200) namedInst")
        );
        fs::write(&file, source)?;
        assert_eq!(
            crate::check::evaluate_check_command_value(
                &mut store,
                file,
                Some("good".into()),
                scratch.path.clone()
            )?["status"],
            "theorem_verified"
        );
        scratch.remove()?;
        Ok(())
    }

    #[test]
    fn test_cone_aliases_and_instance_binders_fail_closed() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let scratch =
            PrivateScratchDir::create(&verified_private_temp_scratch_base()?, "alias_implicit")?;
        fs::write(
            scratch.path.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        let target = "theorem good : ∃ n : Nat, n = n := ⟨default, rfl⟩\n";
        let file = scratch.path.join("Cone.lean");
        let mut store = TurboStore::open(Some(&scratch.path.join("store")))?;
        for prefix in [
            "@[reducible] def MyNat := Nat\ninstance : Inhabited MyNat := ⟨sorry⟩\n",
            "@[reducible] def F (α : Type) : Type := α\ninstance : Inhabited (F Nat) := ⟨sorry⟩\n",
            "class Flag where ok : Unit := ()\ninstance : Flag := {}\ninstance [Flag] : Inhabited Nat := ⟨sorry⟩\n",
            "structure U where v : Nat\ninstance : Inhabited U := ⟨⟨0⟩⟩\ninstance [Inhabited U] : Inhabited Nat := ⟨sorry⟩\n",
            "abbrev MyNat := Nat\ninstance : Inhabited MyNat := ⟨sorry⟩\n",
            "def MyNat := Nat\nattribute [reducible] MyNat\ninstance : Inhabited MyNat := ⟨sorry⟩\n",
            "@[reducible] def MyNat := Nat\nabbrev Alias := MyNat\ninstance : Inhabited Alias := ⟨sorry⟩\n",
            "structure UnrelatedLocalType where v : Nat\n@[reducible] def ConstNat (_ : Type) : Type := Nat\nabbrev MyAlias := ConstNat UnrelatedLocalType\ninstance : Inhabited MyAlias := ⟨sorry⟩\n",
            "structure UnrelatedLocalType where v : Nat\n@[reducible] def ConstNat (_ : Type) : Type := Nat\ninstance : Inhabited (ConstNat UnrelatedLocalType) := ⟨sorry⟩\n",
            "structure Unrelated where v : Nat\ndef myInst [Inhabited Unrelated] : Inhabited Nat := ⟨sorry⟩\nattribute [instance] myInst\n",
        ] {
            let source = format!("{prefix}{target}");
            let split = split_lean_source(&source, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
            let cone = build_cone_scoped_decl_audit_source(&source, &split.shards[idx]);
            assert!(cone.contains("sorry"), "{source}\ncone: {cone}");
            fs::write(&file, &source)?;
            let error = crate::check::evaluate_check_command_value(
                &mut store,
                file.clone(),
                Some("good".into()),
                scratch.path.clone(),
            )
            .expect_err("implicit dependencies must not fall back through aliases or binders");
            assert!(
                format!("{error:#}").contains("declaration cone"),
                "{error:#}"
            );
        }
        let source = "class Flag where ok : Unit := ()\ninstance : Flag := {}\ninstance [Flag] : Inhabited Nat := ⟨0⟩\n";
        fs::write(&file, format!("{source}{target}"))?;
        assert_eq!(
            crate::check::evaluate_check_command_value(
                &mut store,
                file.clone(),
                Some("good".into()),
                scratch.path.clone(),
            )?["status"],
            "theorem_verified"
        );
        for alias in [
            "@[reducible] def MyAlias := UnrelatedLocalType",
            "abbrev MyAlias := UnrelatedLocalType",
            "def MyAlias := UnrelatedLocalType\nattribute [reducible] MyAlias",
            "@[reducible] def First := UnrelatedLocalType\nabbrev MyAlias := First",
        ] {
            fs::write(
                &file,
                format!(
                    "structure UnrelatedLocalType where v : Nat\n{alias}\ninstance : Inhabited MyAlias := ⟨sorry⟩\n{target}"
                ),
            )?;
            assert_eq!(
                crate::check::evaluate_check_command_value(
                    &mut store,
                    file.clone(),
                    Some("good".into()),
                    scratch.path.clone(),
                )?["status"],
                "theorem_verified",
                "{alias}"
            );
        }
        scratch.remove()?;
        Ok(())
    }

    #[test]
    fn test_cone_result_types_skip_nested_binders() {
        for signature in [
            "instance [Flag] : Inhabited Nat",
            "instance (h : Unrelated) : Inhabited Nat",
            "instance {α : Type} [Inhabited α] : Inhabited Nat",
            "instance ⦃α : Type⦄ [Inhabited α] : Inhabited Nat",
            "instance (h : (Nat → Nat)) [Flag] : Inhabited Nat",
        ] {
            assert_eq!(
                cone_split_top_level(signature, &[":"]).unwrap().1.trim(),
                "Inhabited Nat"
            );
        }
        assert!(cone_split_top_level("abbrev Alias := Nat", &[":"]).is_none());
        assert_eq!(
            cone_command_header("macro_rules | `(chosen) => `(sorry)"),
            "macro_rules "
        );
    }

    #[test]
    fn test_cone_local_binders_do_not_reference_global_siblings() -> Result<()> {
        for target in [
            "theorem good : True → True := fun h => h\n",
            "theorem good (h : True) : True := h\n",
            "theorem good : True := by let h := True.intro; exact h\n",
            "theorem good : True := by have h : True := True.intro; exact h\n",
        ] {
            let source = format!("theorem h : False := sorry\n{target}");
            let split = split_lean_source(&source, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
            let cone = build_cone_scoped_decl_audit_source(&source, &split.shards[idx]);
            assert!(!cone.contains("theorem h"), "{cone}");
        }
        for target in [
            "theorem good : False := (fun h => h) h\n",
            "theorem good : False := by let h := h; exact h\n",
            "theorem good : False := by have h : False := h; exact h\n",
            "theorem good (h : h) : False := h\n",
            "theorem good : False := by\n  let f := fun h => h\n  exact h\n",
        ] {
            let source = format!("theorem h : False := sorry\n{target}");
            let split = split_lean_source(&source, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
            assert!(
                build_cone_scoped_decl_audit_source(&source, &split.shards[idx])
                    .contains("theorem h")
            );
        }
        Ok(())
    }

    #[test]
    fn test_cone_hygiene_boundary() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        for helper in [
            "axiom forbidden : True",
            "unsafe def forbidden : Nat := 0",
            "theorem forbidden : True := by native_decide",
        ] {
            let src = format!(
                "{helper}\ntheorem wip : False := sorry\ntheorem good : True := True.intro\n"
            );
            let split = split_lean_source(&src, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
            let cone = audited_cone_source(&src, &split.shards[idx])?;
            assert!(!cone.contains("forbidden"), "{cone}");
            let src = format!(
                "{helper}\ntheorem wip : False := sorry\ntheorem good : True := by have _ := forbidden; trivial\n"
            );
            let split = split_lean_source(&src, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
            assert!(
                audited_cone_source(&src, &split.shards[idx]).is_err(),
                "{src}"
            );
        }
        Ok(())
    }

    #[test]
    fn test_cone_selective_synthesis_and_resolution() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let scratch =
            PrivateScratchDir::create(&verified_private_temp_scratch_base()?, "cone_names")?;
        fs::write(
            scratch.path.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        for prefix in [
            "@[inline] unsafe def forbidden : Nat := 0\n",
            "def unrelated : Nat := 0\naxiom forbidden : unrelated = unrelated\n@[simp] theorem irrelevant : unrelated = unrelated := forbidden\n",
            "structure UnrelatedLocalType where\n  value : Nat\naxiom forbidden : UnrelatedLocalType\ninstance irrelevant : Inhabited UnrelatedLocalType := ⟨forbidden⟩\n",
            "namespace Bad\naxiom helper : True\nend Bad\nnamespace Good\ntheorem helper : True := True.intro\n",
            "namespace Bad\naxiom helper : True\nend Bad\nnamespace Good\ntheorem helper : True := True.intro\nend Good\nopen Good\n",
            "namespace Bad\naxiom helper : True\nend Bad\nnamespace Outer\nnamespace Good\ntheorem helper : True := True.intro\nend Good\nopen Good\n",
        ] {
            let target = if prefix.contains("helper") {
                "theorem good : True := helper\n"
            } else {
                "theorem good : True := True.intro\n"
            };
            let src = format!("{prefix}{target}");
            let split = split_lean_source(&src, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
            let cone = audited_cone_source(&src, &split.shards[idx])?;
            assert!(!cone.contains("forbidden"), "{cone}");
            assert!(!cone.contains("axiom helper"), "{cone}");
            if prefix.contains("helper") {
                assert!(cone.contains("theorem helper"), "{cone}");
            }
            fs::write(scratch.path.join("Cone.lean"), &cone)?;
            let output = Command::new("lean")
                .arg("Cone.lean")
                .current_dir(&scratch.path)
                .output()?;
            assert!(
                output.status.success(),
                "{cone}\n{}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
        }
        scratch.remove()?;
        Ok(())
    }

    #[test]
    fn test_cone_post_target_runtime_attachments() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        for suffix in [
            "unsafe def fast : Nat := 0\nattribute [implemented_by fast] good\n",
            "@[csimp] theorem replacement : good = 0 := sorry\n",
            "theorem replacement : good = 0 := sorry\nattribute [csimp] replacement\n",
        ] {
            let src = format!("theorem good : 0 = 0 := rfl\n{suffix}");
            let split = split_lean_source(&src, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
            assert!(
                audited_cone_source(&src, &split.shards[idx]).is_err(),
                "{src}"
            );
        }
        for attachment in [
            "@[csimp] theorem replacement : base = base := sorry\n",
            "theorem replacement : base = base := sorry\nattribute [csimp] replacement\n",
        ] {
            let source =
                format!("def base : Nat := 0\n{attachment}theorem good : base = 0 := rfl\n");
            let split = split_lean_source(&source, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
            assert!(
                audited_cone_source(&source, &split.shards[idx]).is_err(),
                "{source}"
            );
        }
        let source = "theorem good : True := True.intro\ndef other : Nat := 0\n@[csimp] theorem replacement : other = other := sorry\n";
        let split = split_lean_source(source, &[]);
        let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
        assert!(!audited_cone_source(source, &split.shards[idx])?.contains("replacement"));
        Ok(())
    }

    #[test]
    fn test_cone_headers_after_block_comments() -> Result<()> {
        for prefix in ["/- comment\n-/ ", "/- outer /- inner -/ -/ "] {
            let source = format!(
                "def x := 0\n{prefix}theorem lost : x = 0 := rfl\n/- infer\n-/ theorem infer_lost : x = 0\n  | => rfl\ntheorem visible : x = 0 := lost\n"
            );
            let split = split_lean_source(&source, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, "lost")?.unwrap();
            let cone = audited_cone_source(&source, &split.shards[idx])?;
            assert!(cone.contains("def x := 0"), "{cone}");
            assert!(cone.contains("theorem lost"), "{cone}");
            assert!(!cone.contains("infer_lost"), "{cone}");
        }
        Ok(())
    }

    #[test]
    fn test_cone_early_hygiene_before_import_refresh() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let scratch =
            PrivateScratchDir::create(&verified_private_temp_scratch_base()?, "cone_early")?;
        fs::write(
            scratch.path.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        fs::write(
            scratch.path.join("lakefile.toml"),
            "name = \"fixture\"\n[[lean_lib]]\nname = \"Cone\"\n",
        )?;
        for source in [
            "import Missing\naxiom bad : True\ntheorem good : True := bad\n",
            "import Missing\ntheorem good : True := True.intro\n@[csimp] theorem replacement : good = good := sorry\n",
        ] {
            fs::write(scratch.path.join("Cone.lean"), source)?;
            let mut store = TurboStore::open(Some(
                &scratch
                    .path
                    .join(format!("store_{}", crate::pack::next_tmp_id())),
            ))?;
            let error = crate::check::evaluate_check_command_value(
                &mut store,
                scratch.path.join("Cone.lean"),
                Some("good".into()),
                scratch.path.clone(),
            )
            .unwrap_err();
            let output = format!("{error:#}");
            assert!(output.contains("declaration cone"), "{output}");
            assert!(
                !scratch
                    .path
                    .join(".lake/build/lib/lean/Cone.olean")
                    .exists()
            );
        }
        scratch.remove()?;
        Ok(())
    }

    #[test]
    fn test_cone_recovers_truncated_source_with_complete_shard_text() -> Result<()> {
        let scratch =
            PrivateScratchDir::create(&verified_private_temp_scratch_base()?, "cone_recover")?;
        let prefix = "theorem good : True := True.intro\n";
        let full = format!("{prefix}@[csimp] theorem replacement : good = good := sorry\n");
        let file = scratch.path.join("Cone.lean");
        fs::write(&file, &full)?;
        let split = split_lean_source(&full, &[]);
        let shard = &split.shards[splitter::find_decl_shard_index(&split.shards, "good")?.unwrap()];
        assert!(!shard.signature_text.is_empty() && !shard.proof_text.is_empty());
        let recovered = recover_decl_source(prefix.to_string(), &file)?;
        assert_eq!(recovered, full);
        assert!(audited_cone_source(&recovered, shard).is_err());
        scratch.remove()?;
        Ok(())
    }

    #[test]
    fn ambiguous_scope_import_routing() -> Result<()> {
        let scratch = PrivateScratchDir::create(&verified_private_temp_scratch_base()?, "routing")?;
        let root = scratch.path.join("Root.lean");
        let body = "namespace A\ndefine_pair Pair where\n  1\n  end A\ntheorem outside : True := trivial\n";
        for module in ["L", "R"] {
            fs::write(scratch.path.join(format!("{module}.lean")), body)?;
        }
        for local in ["", body] {
            fs::write(&root, format!("import L\nimport R\n{local}"))?;
            let found = crate::check::resolve_workspace_imported_decl_submodule(
                &scratch.path, &root, "_root_.L.outside", |file, _, split| {
                    let module = file.file_stem().unwrap().to_string_lossy();
                    split.shards[0].qualified_name = format!("{module}.outside");
                    Ok(())
                },
            )?;
            assert_eq!(found, Some(scratch.path.join("L.lean")));
        }
        Ok(())
    }

    #[test]
    fn test_umbrella_decl_ambiguity() -> Result<()> {
        let scratch =
            PrivateScratchDir::create(&verified_private_temp_scratch_base()?, "umbrella")?;
        fs::write(
            scratch.path.join("Root.lean"),
            "import Left\nimport Right\n",
        )?;
        fs::write(
            scratch.path.join("Left.lean"),
            "namespace L\ntheorem good : True := True.intro\nend L\n",
        )?;
        fs::write(
            scratch.path.join("Right.lean"),
            "namespace R\ntheorem good : True := True.intro\nend R\n",
        )?;
        let resolve = |target| {
            crate::check::resolve_workspace_imported_decl_submodule(
                &scratch.path,
                &scratch.path.join("Root.lean"),
                target,
                |_, _, _| unreachable!(),
            )
        };
        assert!(resolve("good").is_err());
        assert_eq!(resolve("L.good")?, Some(scratch.path.join("Left.lean")));
        scratch.remove()?;
        Ok(())
    }

    #[test]
    fn test_scoped_build_target_excludes_wip() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let scratch =
            PrivateScratchDir::create(&verified_private_temp_scratch_base()?, "scoped_build")?;
        fs::create_dir_all(scratch.path.join("P"))?;
        fs::write(
            scratch.path.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        fs::write(
            scratch.path.join("lakefile.toml"),
            "name = \"fixture\"\n[[lean_lib]]\nname = \"P\"\n",
        )?;
        fs::write(
            scratch.path.join("P/Good.lean"),
            "theorem good : True := True.intro\n",
        )?;
        fs::write(
            scratch.path.join("P/Wip.lean"),
            "theorem wip : False := by exact unknown_proof\n",
        )?;
        let cfg = crate::module_builder::resolve_project_config(&scratch.path)?;
        let targets = ["+P.Good".to_string()];
        let dag = crate::module_builder::build_module_dag(&cfg, &targets)?;
        assert!(dag.nodes.contains_key("P.Good"));
        assert!(!dag.nodes.contains_key("P.Wip"));
        let mut store = TurboStore::open(Some(&scratch.path.join("store")))?;
        crate::module_builder::build_project_modules_native(
            &mut store,
            &scratch.path,
            &targets,
            "trusted",
            0,
            false,
            true,
            None,
        )?;
        assert!(
            scratch
                .path
                .join(".lake/build/lib/lean/P/Good.olean")
                .is_file()
        );
        assert!(
            !scratch
                .path
                .join(".lake/build/lib/lean/P/Wip.olean")
                .exists()
        );
        scratch.remove()?;
        Ok(())
    }

    #[test]
    fn test_check_runtime_policy_deferral_cli_and_config() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        use clap::Parser;
        struct PolicyEnv(Vec<(std::ffi::OsString, std::ffi::OsString)>);
        impl Drop for PolicyEnv {
            fn drop(&mut self) {
                for (key, _) in std::env::vars_os().filter(|(key, _)| {
                    let key = key.to_string_lossy();
                    key.starts_with("TURBO_LEAN_") || key.starts_with("LEAN_NATIVE_")
                }) {
                    std::env::remove_var(key);
                }
                for (key, value) in &self.0 {
                    std::env::set_var(key, value);
                }
            }
        }
        let _env = PolicyEnv(
            std::env::vars_os()
                .filter(|(key, _)| {
                    let key = key.to_string_lossy();
                    key.starts_with("TURBO_LEAN_") || key.starts_with("LEAN_NATIVE_")
                })
                .collect(),
        );
        let dir = std::env::temp_dir().join(format!("check_policy_{}", crate::pack::next_tmp_id()));
        fs::create_dir_all(&dir)?;
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            dir.join("lakefile.toml"),
            "name = \"fixture\"\n[[lean_lib]]\nname = \"Policy\"\n",
        )?;
        fs::write(
            dir.join("Policy.lean"),
            "unsafe def fast : Nat := 1\n@[implemented_by fast] def slow : Nat := 1\ndef csimpFast : Nat := 1\n@[csimp] theorem replacement : slow = csimpFast := rfl\nnamespace N\ntheorem good : True := by trivial\nend N\n",
        )?;
        let policies = [
            ("TURBO_LEAN_ALLOWED_UNSAFE", "fast"),
            ("TURBO_LEAN_ALLOWED_IMPLEMENTED_BY", "slow"),
            ("TURBO_LEAN_ALLOWED_CSIMP", "replacement"),
        ];
        for config in [false, true] {
            if config {
                fs::write(
                    dir.join("turbo-lean.toml"),
                    "[unsafe]\nallow = [\"fast\"]\n[implemented_by]\nallow = [\"slow\"]\n[csimp]\nallow = [\"replacement\"]\n",
                )?;
            }
            for target in [None, Some("good"), Some("_root_.N.good")] {
                let mut args = vec![
                    "turbo-lean".to_string(),
                    "--no-daemon".into(),
                    "--no-telemetry".into(),
                    "--json".into(),
                    "--cache-dir".into(),
                    dir.join("cache").display().to_string(),
                    "check".into(),
                    "Policy.lean".into(),
                    "--project-dir".into(),
                    dir.display().to_string(),
                ];
                for (key, value) in policies {
                    if config {
                        std::env::remove_var(key);
                    } else {
                        std::env::set_var(key, value);
                    }
                    std::env::remove_var(format!("{key}_FROM_CONFIG"));
                }
                if let Some(target) = target {
                    args.extend(["--decl".into(), target.into()]);
                }
                let cli = crate::Cli::try_parse_from(args)?;
                match &cli.command {
                    crate::Commands::Check {
                        file,
                        decl,
                        project_dir,
                        allow_sorry,
                        ..
                    } => {
                        assert_eq!(file, Path::new("Policy.lean"));
                        assert_eq!(decl.as_deref(), target);
                        assert_eq!(project_dir, &dir);
                        assert!(!allow_sorry);
                    }
                    _ => anyhow::bail!("expected check command"),
                }
                crate::run(cli).with_context(|| format!("config={config} target={target:?}"))?;
            }
        }
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn test_single_decl_original_sorry_dependencies_and_mutual() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir = std::env::temp_dir().join(format!("decl_sibling_{}", crate::pack::next_tmp_id()));
        fs::create_dir_all(&dir)?;
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            dir.join("lakefile.toml"),
            "name = \"fixture\"\n[[lean_lib]]\nname = \"Poison\"\n",
        )?;
        let file = dir.join("Poison.lean");
        fs::write(&file, "theorem baseline : True := by trivial\n")?;
        for args in [
            vec!["init"],
            vec!["add", "."],
            vec![
                "-c",
                "user.name=Fixture",
                "-c",
                "user.email=fixture@example.com",
                "-c",
                "commit.gpgsign=false",
                "commit",
                "-m",
                "fixture",
            ],
        ] {
            assert!(
                std::process::Command::new("git")
                    .args(args)
                    .current_dir(&dir)
                    .output()?
                    .status
                    .success()
            );
        }
        for sibling in [
            "theorem bad : False := sorry",
            "theorem bad : False := by sorry",
            "def bad : False := sorry",
        ] {
            for (body, accepted) in [("False := bad", false), ("True := by trivial", true)] {
                for mutual in [false, true] {
                    let mut store = TurboStore::open(Some(
                        &dir.join(format!("store_{}", crate::pack::next_tmp_id())),
                    ))?;
                    let (open, close) = if mutual {
                        (
                            "mutual\n",
                            if accepted {
                                "theorem other : True := good\nend\n"
                            } else {
                                "theorem other : False := good\nend\n"
                            },
                        )
                    } else {
                        ("", "")
                    };
                    fs::write(
                        &file,
                        format!(
                            "{sibling}\nnamespace N\n{open}theorem good : {body}\n{close}end N\n"
                        ),
                    )?;
                    let result = crate::check::evaluate_check_command_value(
                        &mut store,
                        file.clone(),
                        Some(if mutual { "_root_.N.good" } else { "good" }.into()),
                        dir.clone(),
                    );
                    assert_eq!(
                        result.is_ok(),
                        accepted,
                        "{sibling}/{body}/mutual={mutual}: {result:?}"
                    );
                    if accepted {
                        let result = result?;
                        assert_eq!(result["decl"], "N.good");
                        assert_eq!(result["status"], "theorem_verified");
                    } else {
                        let source = fs::read_to_string(&file)?;
                        let split = split_lean_source(&source, &[]);
                        let target = split
                            .shards
                            .iter()
                            .find(|s| s.decl_name() == "N.good")
                            .unwrap();
                        let key =
                            compute_shard_key_with_args("leanprover/lean4:v4.36.0", target, &[], None);
                        assert!(
                            store
                                .batch_get_theorem_shards(&[key], "trusted")?
                                .is_empty()
                        );
                    }
                }
            }
        }
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    fn git_commit_all(dir: &Path, msg: &str) -> Result<bool> {
        if std::env::var_os("TURBO_LEAN_GIT").is_none() {
            if let Some(path) = [
                "/var/lib/orb-node/.local/share/git-2.47.3/bin/git",
                "/tmp/git-2.47.1/git",
                "/var/lib/sandboxed-node/.local/share/git-2.47.3/bin/git",
            ]
            .into_iter()
            .map(Path::new)
            .find(|path| path.is_file())
            {
                std::env::set_var("TURBO_LEAN_GIT", path);
            }
        }
        let Some(git_prog) = crate::trusted_tools::discover_or_skip_trusted_git_for_test(dir)?
        else {
            return Ok(false);
        };
        std::env::set_var("TURBO_LEAN_GIT", &git_prog);
        for args in [
            vec!["init"],
            vec!["add", "-A"],
            vec![
                "-c",
                "user.name=Fixture",
                "-c",
                "user.email=fixture@example.com",
                "-c",
                "commit.gpgsign=false",
                "commit",
                "-m",
                msg,
            ],
        ] {
            let mut cmd = std::process::Command::new(&git_prog);
            cmd.env_remove("GIT_DIR")
                .env_remove("GIT_WORK_TREE")
                .env_remove("GIT_INDEX_FILE")
                .args(&args)
                .current_dir(dir);
            let out = cmd.output()?;
            if args[0] != "init" {
                anyhow::ensure!(
                    out.status.success(),
                    "git {:?} failed: {}{}",
                    args,
                    String::from_utf8_lossy(&out.stdout),
                    String::from_utf8_lossy(&out.stderr)
                );
            }
        }
        Ok(true)
    }

    #[test]
    fn test_blocker1_proof_and_internal_names_and_mutual_cas_poisoning() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir =
            std::env::temp_dir().join(format!("decl_blocker1_cas_{}", crate::pack::next_tmp_id()));
        fs::create_dir_all(&dir)?;
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            dir.join("lakefile.toml"),
            "name = \"fixture\"\n[[lean_lib]]\nname = \"Poison\"\n",
        )?;
        let file = dir.join("Poison.lean");
        fs::write(&file, "theorem baseline : True := by trivial\n")?;
        if !git_commit_all(&dir, "init")? {
            fs::remove_dir_all(&dir)?;
            return Ok(());
        }

        {
            let mut store = TurboStore::open(Some(
                &dir.join(format!("store_{}", crate::pack::next_tmp_id())),
            ))?;
            fs::write(
                &file,
                "theorem a_sib : False := sorry\ntheorem z_proof_final : False := a_sib\n",
            )?;
            let res = crate::check::evaluate_check_command_value(
                &mut store,
                file.clone(),
                Some("z_proof_final".into()),
                dir.clone(),
            );
            assert!(
                res.is_err(),
                "z_proof_final depending on sorry sibling must fail: {res:?}"
            );
        }

        {
            let mut store = TurboStore::open(Some(
                &dir.join(format!("store_{}", crate::pack::next_tmp_id())),
            ))?;
            fs::write(
                &file,
                "theorem a_sib : False := sorry\nnamespace N._Internal\ntheorem good : False := a_sib\nend N._Internal\n",
            )?;
            let res = crate::check::evaluate_check_command_value(
                &mut store,
                file.clone(),
                Some("good".into()),
                dir.clone(),
            );
            assert!(
                res.is_err(),
                "N._Internal.good depending on sorry sibling must fail: {res:?}"
            );
        }

        {
            let mut store = TurboStore::open(Some(
                &dir.join(format!("store_{}", crate::pack::next_tmp_id())),
            ))?;
            fs::write(
                &file,
                "mutual\ntheorem z_proof_final : False := later_sib\ntheorem later_sib : False := sorry\nend\n",
            )?;
            let res1 = crate::check::evaluate_check_command_value(
                &mut store,
                file.clone(),
                Some("z_proof_final".into()),
                dir.clone(),
            );
            assert!(
                res1.is_err(),
                "mutual z_proof_final depending on later sorry sibling must fail on first run: {res1:?}"
            );
            let res2 = crate::check::evaluate_check_command_value(
                &mut store,
                file.clone(),
                Some("z_proof_final".into()),
                dir.clone(),
            );
            assert!(
                res2.is_err(),
                "mutual z_proof_final must not hit poisoned CAS on second run: {res2:?}"
            );
            let source = fs::read_to_string(&file)?;
            let split = split_lean_source(&source, &[]);
            let target = split
                .shards
                .iter()
                .find(|s| s.decl_name() == "z_proof_final")
                .unwrap();
            let key = compute_shard_key_with_args("leanprover/lean4:v4.36.0", target, &[], None);
            assert!(
                store
                    .batch_get_theorem_shards(&[key], "trusted")?
                    .is_empty(),
                "trusted CAS must remain empty after rejected mutual sorry dependency"
            );
        }

        {
            let mut store = TurboStore::open(Some(
                &dir.join(format!("store_{}", crate::pack::next_tmp_id())),
            ))?;
            fs::write(
                &file,
                "theorem a_sib : False := sorry\nnamespace N._Internal\ntheorem z_proof_clean : True := by trivial\nend N._Internal\n",
            )?;
            let res = crate::check::evaluate_check_command_value(
                &mut store,
                file.clone(),
                Some("z_proof_clean".into()),
                dir.clone(),
            )?;
            assert_eq!(res["status"], "theorem_verified");
        }

        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn test_blocker2_nonlocal_dependents_with_sorry_sibling_and_large_suffix_hygiene() -> Result<()>
    {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir =
            std::env::temp_dir().join(format!("decl_blocker2_deps_{}", crate::pack::next_tmp_id()));
        fs::create_dir_all(dir.join("P"))?;
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            dir.join("lakefile.toml"),
            "name = \"fixture\"\n[[lean_lib]]\nname = \"P\"\n",
        )?;
        fs::write(dir.join("P.lean"), "import P.A\nimport P.B\n")?;
        fs::write(dir.join("P/A.lean"), "theorem good : 1 = 1 := rfl\n")?;
        fs::write(
            dir.join("P/B.lean"),
            "import P.A\ntheorem downstream : 1 = 1 := good\n",
        )?;
        if !git_commit_all(&dir, "initial clean workspace")? {
            fs::remove_dir_all(&dir)?;
            return Ok(());
        }

        fs::write(
            dir.join("P/A.lean"),
            "theorem wip : False := sorry\ntheorem good : 2 = 2 := rfl\n",
        )?;
        let mut store = TurboStore::open(Some(
            &dir.join(format!("store_{}", crate::pack::next_tmp_id())),
        ))?;
        let broken_res = crate::check::evaluate_check_command_value(
            &mut store,
            dir.join("P/A.lean"),
            Some("good".into()),
            dir.clone(),
        );
        assert!(
            broken_res.is_err(),
            "non-local signature edit breaking downstream P/B.lean must fail even when P/A.lean has sorry sibling: {broken_res:?}"
        );
        assert!(
            !dir.join(".lake/build/lib/lean/P/A.olean").exists(),
            "sorry-tainted P/A.olean must not remain in .lake/build after failed dependent recheck"
        );

        fs::write(
            dir.join("P/B.lean"),
            "import P.A\ntheorem downstream : 2 = 2 := good\n",
        )?;
        let fixed_res = crate::check::evaluate_check_command_value(
            &mut store,
            dir.join("P/A.lean"),
            Some("good".into()),
            dir.clone(),
        )?;
        assert_eq!(fixed_res["decl"], "good");
        assert!(
            !dir.join(".lake/build/lib/lean/P/A.olean").exists(),
            "sorry-tainted P/A.olean must be purged after dependent recheck"
        );

        fs::write(
            dir.join("P/B.lean"),
            "import P.A\ntheorem downstream : False := wip\n",
        )?;
        let tainted = crate::check::evaluate_check_command_value(
            &mut store,
            dir.join("P/A.lean"),
            Some("good".into()),
            dir.clone(),
        );
        let err = tainted.expect_err("dependent inherited sorryAx");
        assert!(
            err.to_string().contains("strict soundness audit"),
            "{err:#}"
        );
        fs::write(
            dir.join("P/B.lean"),
            "import P.A\ntheorem downstream : 2 = 2 := good\n",
        )?;

        fs::write(
            dir.join("Extra.lean"),
            "import P.A\ntheorem standalone : False := wip\n",
        )?;
        let tainted_standalone = crate::check::evaluate_check_command_value(
            &mut store,
            dir.join("P/A.lean"),
            Some("good".into()),
            dir.clone(),
        );
        let err = tainted_standalone.expect_err("standalone inherited sorryAx");
        assert!(
            err.to_string().contains("strict soundness audit"),
            "{err:#}"
        );
        fs::remove_file(dir.join("Extra.lean"))?;

        let mut big_src = String::with_capacity(72 * 1024);
        for i in 0..8 {
            big_src.push_str(&format!(
                "theorem pad_thm_{i:04} : ({i} : Nat) = {i} := rfl\n"
            ));
        }
        big_src.push_str("theorem target_after_pad : 1 = 1 := rfl\n");
        for i in 0..1050 {
            big_src.push_str(&format!(
                "-- trailing comment line {i:04} padding suffix over 64KiB total file size\n"
            ));
        }
        big_src.push_str("def tail_sorry : False := sorry\n");
        assert!(big_src.len() > 65 * 1024);
        let big_file = dir.join("P/Big.lean");
        fs::write(&big_file, &big_src)?;
        git_commit_all(&dir, "commit >64KiB file with trailing def sorry")?;

        let mut big_store = TurboStore::open(Some(
            &dir.join(format!("store_big_{}", crate::pack::next_tmp_id())),
        ))?;
        let canon_dir = dir.canonicalize()?;
        let canon_big = big_file.canonicalize()?;
        crate::pr_verify::warm_git_head_tree_cache(
            &big_store,
            &canon_dir,
            std::slice::from_ref(&canon_big),
            "leanprover/lean4:v4.36.0",
            None,
        );
        let modified_big = big_src.replacen(
            "theorem target_after_pad : 1 = 1 := rfl\n",
            "theorem target_after_pad : 3 = 3 := rfl\n",
            1,
        );
        fs::write(&big_file, &modified_big)?;
        let whole_big_res = crate::check::evaluate_check_command_value(
            &mut big_store,
            big_file.clone(),
            None,
            dir.clone(),
        );
        assert!(
            whole_big_res.is_err(),
            "whole-file check on >64KiB prefix-split file must detect sorry in trailing def suffix: {whole_big_res:?}"
        );
        let allow_res_1 = crate::check::run_check_command_inner(
            &mut big_store,
            true,
            true,
            false,
            false,
            big_file.clone(),
            None,
            dir.clone(),
            None,
            false,
            None,
            true,
        )?;
        assert_eq!(allow_res_1["status"], "verified_modulo_sorry");
        assert_eq!(allow_res_1["used_sorry"], true);
        let allow_res_2 = crate::check::run_check_command_inner(
            &mut big_store,
            true,
            true,
            false,
            false,
            big_file.clone(),
            None,
            dir.clone(),
            None,
            false,
            None,
            true,
        )?;
        assert_eq!(allow_res_2["status"], "verified_modulo_sorry");
        assert_eq!(allow_res_2["used_sorry"], true);

        let mut unsafe_big_src = String::with_capacity(72 * 1024);
        for i in 0..8 {
            unsafe_big_src.push_str(&format!(
                "theorem pad_thm_{i:04} : ({i} : Nat) = {i} := rfl\n"
            ));
        }
        unsafe_big_src.push_str("theorem target_after_pad : 3 = 3 := rfl\n");
        for i in 0..1050 {
            unsafe_big_src.push_str(&format!(
                "-- trailing comment line {i:04} padding suffix over 64KiB total file size\n"
            ));
        }
        unsafe_big_src.push_str("unsafe def tail_unsafe : Nat := 42\n");
        assert!(unsafe_big_src.len() > 65 * 1024);
        fs::write(&big_file, &unsafe_big_src)?;
        git_commit_all(&dir, "commit >64KiB file with trailing unsafe def")?;
        crate::pr_verify::warm_git_head_tree_cache(
            &big_store,
            &canon_dir,
            std::slice::from_ref(&canon_big),
            "leanprover/lean4:v4.36.0",
            None,
        );
        let modified_unsafe_big = unsafe_big_src.replacen(
            "theorem target_after_pad : 3 = 3 := rfl\n",
            "theorem target_after_pad : 4 = 4 := rfl\n",
            1,
        );
        fs::write(&big_file, &modified_unsafe_big)?;
        let strict_unsafe_whole = crate::check::evaluate_check_command_value(
            &mut big_store,
            big_file.clone(),
            None,
            dir.clone(),
        );
        assert!(
            strict_unsafe_whole.is_err(),
            "whole-file check on >64KiB prefix-split file must reject unallowed unsafe def in trailing suffix: {strict_unsafe_whole:?}"
        );

        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn test_blocker3_submodule_decl_resolution_and_broken_wip_siblings() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let dir =
            std::env::temp_dir().join(format!("decl_blocker3_sub_{}", crate::pack::next_tmp_id()));
        fs::create_dir_all(dir.join("P"))?;
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            dir.join("lakefile.toml"),
            "name = \"fixture\"\n[[lean_lib]]\nname = \"P\"\n",
        )?;
        fs::write(
            dir.join("P.lean"),
            "import P.Sub\ntheorem root_wip : False := sorry\n",
        )?;
        fs::write(
            dir.join("P/Sub.lean"),
            "theorem early_wip : False := sorry\ntheorem good : True := by trivial\ntheorem broken_later : False := by exact nonexistent_ident_xyz\n",
        )?;
        if !git_commit_all(&dir, "submodule fixture")? {
            fs::remove_dir_all(&dir)?;
            return Ok(());
        }

        let mut store = TurboStore::open(Some(
            &dir.join(format!("store_{}", crate::pack::next_tmp_id())),
        ))?;
        let res = crate::check::evaluate_check_command_value(
            &mut store,
            dir.join("P.lean"),
            Some("good".into()),
            dir.clone(),
        )?;
        assert_eq!(res["decl"], "good");
        assert_eq!(res["status"], "theorem_verified");

        fs::write(
            dir.join("P/Sub.lean"),
            "theorem early_broken_proof : False := by exact no_such_proof_1\ntheorem good : True := by trivial\ntheorem broken_later : False := by exact no_such_proof_2\n",
        )?;
        git_commit_all(&dir, "broken sibling proofs")?;
        let res_direct = crate::check::evaluate_check_command_value(
            &mut store,
            dir.join("P/Sub.lean"),
            Some("good".into()),
            dir.clone(),
        )?;
        assert_eq!(res_direct["decl"], "good");

        fs::write(
            dir.join("P/Leaf.lean"),
            "theorem leaf_good : True := by trivial\n",
        )?;
        git_commit_all(&dir, "add clean leaf")?;
        fs::write(
            dir.join("P/Leaf.lean"),
            "def leaf_helper : Nat := 7\ntheorem leaf_good : True := by trivial\ntheorem leaf_broken : False := by exact no_such_leaf_ident\n",
        )?;
        let res_leaf = crate::check::evaluate_check_command_value(
            &mut store,
            dir.join("P/Leaf.lean"),
            Some("leaf_good".into()),
            dir.clone(),
        )?;
        assert_eq!(res_leaf["decl"], "leaf_good");

        fs::remove_dir_all(dir)?;
        Ok(())
    }

    /// The reporter's file from #790: every declaration is dotted inside `namespace {ns}`.
    fn dotted_peano(ns: &str, instance: &str, succ_add: &str) -> String {
        format!(
            "namespace {ns}

inductive Nat where
  | zero : Nat
  | succ : Nat → Nat

postfix:100 \"++\" => Nat.succ

abbrev Nat.add : Nat → Nat → Nat
  | .zero, m => m
  | .succ n, m => (Nat.add n m)++

{instance}

theorem Nat.succ_add (n m : Nat) : n++ + m = (n + m)++ := by rfl

theorem Nat.add_zero (n : Nat) : n + .zero = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [{succ_add}, ih]

end {ns}
"
        )
    }

    const ROOT_DOTTED: &str = "theorem Foo.Bar.helper : True := trivial
theorem Foo.Bar.user : True := by
  have := helper
  trivial
theorem target : True := Foo.Bar.user
";

    const PROTECTED_SIBLING: &str = "theorem helper : 2 = 2 := rfl

namespace Good

protected theorem helper : True := True.intro

theorem good : 2 = 2 := helper

end Good
";

    #[test]
    fn test_cone_resolves_short_names_in_dotted_declaration_namespace() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let scratch =
            PrivateScratchDir::create(&verified_private_temp_scratch_base()?, "dotted_namespace")?;
        fs::write(
            scratch.path.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        let chc = dotted_peano("ChC", "instance : Add Nat := ⟨ChC.Nat.add⟩", "succ_add");
        let cha = dotted_peano(
            "ChA",
            "instance Nat.instAdd : Add Nat where add := add",
            "succ_add",
        );
        let chb = dotted_peano(
            "ChB",
            "instance Nat.instAdd : Add Nat where\n  add := add",
            "succ_add",
        );
        let chq = dotted_peano("ChQ", "instance : Add Nat := ⟨ChQ.Nat.add⟩", "Nat.succ_add");
        // Each wrong resolution has a different type, so only Lean's own choice typechecks; the
        // original source is checked with `lean` too, which confirms what Lean resolves.
        let cases: [(&str, &str, &[&str], &[&str]); 13] = [
            (&chc, "ChC.Nat.add_zero", &["theorem Nat.succ_add"], &[]),
            (
                &cha,
                "ChA.Nat.add_zero",
                &["abbrev Nat.add", "instance Nat.instAdd", "theorem Nat.succ_add"],
                &[],
            ),
            (
                &chb,
                "ChB.Nat.add_zero",
                &["abbrev Nat.add", "instance Nat.instAdd", "theorem Nat.succ_add"],
                &[],
            ),
            (&chq, "ChQ.Nat.add_zero", &["theorem Nat.succ_add"], &[]),
            (ROOT_DOTTED, "Foo.Bar.user", &["theorem Foo.Bar.helper"], &[]),
            (
                ROOT_DOTTED,
                "target",
                &["theorem Foo.Bar.helper", "theorem Foo.Bar.user"],
                &[],
            ),
            (
                "theorem helper : 1 = 1 := rfl\ntheorem Foo.Bar.helper : True := trivial\ntheorem Foo.Bar.user : True := helper\n",
                "Foo.Bar.user",
                &["theorem Foo.Bar.helper"],
                &["theorem helper"],
            ),
            // Every element of the `mutual` block is dotted, so Lean adds their common namespace.
            (
                "namespace Mu\ntheorem helper : 1 = 1 := rfl\ntheorem Foo.helper : True := trivial\nmutual\ntheorem Foo.a : True := helper\ntheorem Foo.b : True := trivial\nend\nend Mu\n",
                "Mu.Foo.a",
                &["theorem Foo.helper"],
                &["theorem helper"],
            ),
            // The namespaces have no common prefix: Lean adds none, not one per element.
            (
                "namespace Mu\ntheorem Foo.helper : 1 = 1 := rfl\ntheorem helper : True := trivial\nmutual\ntheorem Foo.a : True := helper\ntheorem Bar.b : True := Foo.a\nend\nend Mu\n",
                "Mu.Bar.b",
                &["theorem helper : True := trivial", "theorem Foo.a"],
                &["theorem Foo.helper"],
            ),
            // One element is not dotted: Lean adds no namespace to the block.
            (
                "namespace Mu\ntheorem Foo.helper : 1 = 1 := rfl\ntheorem helper : True := trivial\nmutual\ntheorem Foo.a : True := helper\ntheorem b : True := Foo.a\nend\nend Mu\n",
                "Mu.b",
                &["theorem helper : True := trivial", "theorem Foo.a"],
                &["theorem Foo.helper"],
            ),
            // A `_root_` name gets no namespace of its own (`expandDeclNamespace?` returns none).
            (
                "theorem Foo.x : 1 = 1 := rfl\ntheorem x : True := trivial\nnamespace Mu\ntheorem _root_.Foo.t : True := x\nend Mu\n",
                "Foo.t",
                &["theorem x : True := trivial"],
                &["theorem Foo.x"],
            ),
            // A «guillemet» component with a dot in it is one namespace component.
            (
                "theorem helper : 1 = 1 := rfl\nnamespace G\ntheorem «x.y».helper : True := trivial\ntheorem «x.y».user : True := helper\nend G\n",
                "G.«x.y».user",
                &["theorem «x.y».helper"],
                &["theorem helper"],
            ),
            // An atomic name skips the `protected` `Good.helper` and resolves at the root.
            (
                PROTECTED_SIBLING,
                "Good.good",
                &["theorem helper : 2 = 2"],
                &["protected theorem helper"],
            ),
        ];
        for (src, decl, kept, dropped) in cases {
            let split = split_lean_source(src, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, decl)?
                .with_context(|| format!("no shard for {decl}"))?;
            let cone = audited_cone_source(src, &split.shards[idx])?;
            for name in kept {
                assert!(cone.contains(name), "{decl}: missing {name}\n{cone}");
            }
            for name in dropped {
                assert!(!cone.contains(name), "{decl}: kept {name}\n{cone}");
            }
            for (file, text) in [("Original.lean", src), ("Cone.lean", cone.as_str())] {
                fs::write(scratch.path.join(file), text)?;
                let output = Command::new("lean")
                    .arg(file)
                    .current_dir(&scratch.path)
                    .output()?;
                assert!(
                    output.status.success(),
                    "{decl} {file}\n{text}\n{}{}",
                    String::from_utf8_lossy(&output.stdout),
                    String::from_utf8_lossy(&output.stderr)
                );
            }
        }
        let file = scratch.path.join("Dotted.lean");
        let mut store = TurboStore::open(Some(&scratch.path.join("store")))?;
        for (src, decl) in [
            (chc.as_str(), "ChC.Nat.add_zero"),
            (cha.as_str(), "ChA.Nat.add_zero"),
            (chb.as_str(), "ChB.Nat.add_zero"),
            (ROOT_DOTTED, "Foo.Bar.user"),
            (ROOT_DOTTED, "target"),
            (PROTECTED_SIBLING, "Good.good"),
        ] {
            fs::write(&file, src)?;
            let result = crate::check::evaluate_check_command_value(
                &mut store,
                file.clone(),
                Some(decl.into()),
                scratch.path.clone(),
            )
            .with_context(|| format!("check --decl {decl}"))?;
            assert_eq!(result["status"], "theorem_verified", "{decl}: {result}");
        }
        scratch.remove()?;
        Ok(())
    }

    #[test]
    fn test_cone_follows_export_aliases() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let scratch = PrivateScratchDir::create(&verified_private_temp_scratch_base()?, "export")?;
        fs::write(
            scratch.path.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        let file = scratch.path.join("Export.lean");
        let mut store = TurboStore::open(Some(&scratch.path.join("store")))?;
        let export = "namespace Op\n\ntheorem ux : True := trivial\n\nend Op\n\nexport Op (ux)\n\n";
        // `ux` names `Op.ux` through the alias; an `export` the target does not use is left out
        // with its declaration.
        for (src, decl, kept) in [
            (
                format!("{export}theorem target : True := ux\n"),
                "target",
                true,
            ),
            (
                format!("{export}theorem other : True := trivial\n"),
                "other",
                false,
            ),
        ] {
            let split = split_lean_source(&src, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, decl)?.unwrap();
            let cone = audited_cone_source(&src, &split.shards[idx])?;
            assert_eq!(cone.contains("theorem ux"), kept, "{cone}");
            assert_eq!(cone.contains("export Op (ux)"), kept, "{cone}");
            fs::write(&file, &src)?;
            let output = Command::new("lean")
                .arg(&file)
                .current_dir(&scratch.path)
                .output()?;
            assert!(output.status.success(), "{src}");
            let result = crate::check::evaluate_check_command_value(
                &mut store,
                file.clone(),
                Some(decl.into()),
                scratch.path.clone(),
            )?;
            assert_eq!(result["status"], "theorem_verified", "{decl}: {result}");
        }
        scratch.remove()?;
        Ok(())
    }

    #[test]
    fn test_cone_shadowed_dirty_namesake_fails_closed() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let scratch =
            PrivateScratchDir::create(&verified_private_temp_scratch_base()?, "dotted_shadow")?;
        fs::write(
            scratch.path.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        let file = scratch.path.join("Shadow.lean");
        let mut store = TurboStore::open(Some(&scratch.path.join("store")))?;
        for (src, decl) in [
            // `sx` in `N.Foo.target` is the sorry'd `N.Foo.sx`, not the clean root `sx`.
            (
                "theorem sx : True := trivial\n\nnamespace N\n\ntheorem Foo.sx : True := sorry\n\ntheorem Foo.target : True := sx\n\nend N\n",
                "N.Foo.target",
            ),
            (
                "theorem rx : True := trivial\n\ntheorem Bar.rx : True := sorry\n\ntheorem Bar.target : True := rx\n",
                "Bar.target",
            ),
            // Control: the qualified reference already resolved to the sorry'd sibling.
            (
                "theorem qx : True := trivial\n\nnamespace M\n\ntheorem Foo.qx : True := sorry\n\ntheorem Foo.target : True := Foo.qx\n\nend M\n",
                "M.Foo.target",
            ),
            // Lean unions a root match with the `open`s (here an ambiguity error), while the
            // resolver keeps only the root `ux`: the backstop audits the whole file instead.
            (
                "theorem ux : True := trivial\n\nnamespace Op\ntheorem ux : True := sorry\nend Op\n\nopen Op\n\ntheorem target : True := ux\n",
                "target",
            ),
            // The dropped namesake is clean itself but depends on a sorry'd declaration.
            (
                "theorem ux : True := trivial\n\nnamespace Op\ntheorem bad : True := sorry\ntheorem ux : True := bad\nend Op\n\nopen Op\n\ntheorem target : True := ux\n",
                "target",
            ),
            // `t.foo` is the sorry'd `T.foo`; without it, Lean takes the parent's `S.foo`.
            (
                "structure S\n\ntheorem S.foo (s : S) : True := trivial\n\nstructure T extends S\n\ntheorem T.foo (t : T) : True := sorry\n\ntheorem target (t : T) : True ∧ True := ⟨t.foo, S.foo t.toS⟩\n",
                "target",
            ),
            // `.intro` is the sorry'd `Wrap.intro`; without it, Lean unfolds `Wrap` to `True`.
            (
                "def Wrap : Prop := True\n\ntheorem Wrap.intro : Wrap := sorry\n\ntheorem target : Wrap := .intro\n",
                "target",
            ),
            // `n.succ_ne_zero` on the local `n : MyNat` is the sorry'd `MyNat.succ_ne_zero`, also
            // when the file declares an `n.succ_ne_zero` (Lean tries the local first); without
            // it, Lean unfolds `MyNat` to `Nat` and takes the core `Nat.succ_ne_zero`.
            (
                "def MyNat := Nat\ntheorem MyNat.succ_ne_zero (n : MyNat) : Nat.succ n ≠ 0 := sorry\ntheorem good (n : MyNat) : Nat.succ n ≠ 0 := n.succ_ne_zero\n",
                "good",
            ),
            (
                "def MyNat := Nat\ntheorem MyNat.succ_ne_zero (n : MyNat) : Nat.succ n ≠ 0 := sorry\ntheorem n.succ_ne_zero : True := trivial\ntheorem good (n : MyNat) : Nat.succ n ≠ 0 := n.succ_ne_zero\n",
                "good",
            ),
        ] {
            let split = split_lean_source(src, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, decl)?
                .with_context(|| format!("no shard for {decl}"))?;
            assert!(
                audited_cone_source(src, &split.shards[idx]).is_err(),
                "{decl}: {}",
                build_cone_scoped_decl_audit_source(src, &split.shards[idx])
            );
            fs::write(&file, src)?;
            let result = crate::check::evaluate_check_command_value(
                &mut store,
                file.clone(),
                Some(decl.into()),
                scratch.path.clone(),
            );
            assert!(result.is_err(), "{decl}: {result:?}");
        }
        // A sorry'd declaration that Lean cannot reach from the reference stays out of the
        // cone: a root match with no `open` in scope is exact, a dotted reference names only
        // declarations whose name ends with it (or, as a field, a field of a type the cone
        // keeps), and a name such as a tactic's that matches nothing names no declaration.
        for src in [
            "theorem helper : True := trivial\ntheorem Draft.helper : True := sorry\ntheorem good : True := helper\n",
            "theorem MyNat.add_comm (a b : Nat) : a + b = b + a := sorry\ntheorem good (a b : Nat) : a + b = b + a := Nat.add_comm a b\n",
            "structure Pt where\n  x : Nat\n\ntheorem Pt.ext (p q : Pt) (h : p.x = q.x) : p = q := sorry\n\ntheorem good (f g : Nat → Nat) (h : ∀ x, f x = g x) : f = g := by\n  ext x\n  exact h x\n",
            "structure Pt where\n  x : Nat\n\ntheorem Pt.zero_le (p : Pt) : 0 ≤ p.x := sorry\n\nnamespace Util\ntheorem zero_le (n : Nat) : 0 ≤ n := Nat.zero_le n\nend Util\n\ntheorem good (n : Nat) : 0 ≤ n := Util.zero_le n\n",
        ] {
            let split = split_lean_source(src, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
            let cone = audited_cone_source(src, &split.shards[idx])?;
            assert!(!cone.contains("sorry"), "{cone}");
            fs::write(&file, src)?;
            let output = Command::new("lean")
                .arg(&file)
                .current_dir(&scratch.path)
                .output()?;
            assert!(output.status.success(), "{src}");
            let result = crate::check::evaluate_check_command_value(
                &mut store,
                file.clone(),
                Some("good".into()),
                scratch.path.clone(),
            )?;
            assert_eq!(result["status"], "theorem_verified", "{src}: {result}");
        }
        // The backstop leaves a sorry'd namesake alone when the reference resolves in a
        // namespace of the declaration's scope, as Lean resolves it there too.
        let src = "namespace Bad\ntheorem helper : True := sorry\nend Bad\nnamespace Good\ntheorem helper : True := True.intro\ntheorem good : True := helper\nend Good\n";
        let split = split_lean_source(src, &[]);
        let idx = splitter::find_decl_shard_index(&split.shards, "Good.good")?.unwrap();
        let cone = audited_cone_source(src, &split.shards[idx])?;
        assert!(!cone.contains("sorry"), "{cone}");
        scratch.remove()?;
        Ok(())
    }

    /// `lean` on `src` with `#print axioms decl` after it: whether it succeeds, and whether the
    /// declaration depends on `sorryAx`.
    fn lean_axioms(dir: &Path, src: &str, decl: &str) -> Result<(bool, bool, String)> {
        let file = dir.join("Axioms.lean");
        fs::write(&file, format!("{src}\n#print axioms {decl}\n"))?;
        let output = Command::new("lean")
            .arg("Axioms.lean")
            .current_dir(dir)
            .output()?;
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        Ok((output.status.success(), text.contains("sorryAx"), text))
    }

    #[test]
    fn test_cone_resolves_like_lean_for_exports_members_opens_and_fields() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let scratch =
            PrivateScratchDir::create(&verified_private_temp_scratch_base()?, "cone_resolution")?;
        fs::write(
            scratch.path.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        let file = scratch.path.join("Resolution.lean");
        let mut store = TurboStore::open(Some(&scratch.path.join("store")))?;
        // In each file the target depends on a sorry'd declaration, which the cone has to keep.
        let must_keep_sorry: &[(&str, &str)] = &[
            // An atomic name skips the alias of the `protected` `Op.ux` and takes `Outer.ux`.
            (
                "namespace Op\nprotected theorem ux : True := trivial\nend Op\ntheorem ux : True := trivial\nnamespace Outer\ntheorem ux : True := sorry\nnamespace Inner\nexport Op (ux)\ntheorem target : True := ux\nend Inner\nend Outer\n",
                "Outer.Inner.target",
            ),
            // `«a b»` and `«a)b»` are one name each in an `export` list.
            (
                "namespace Op\ntheorem «a b» : True := sorry\nend Op\ntheorem «a b» : True := trivial\nnamespace N\nexport Op («a b»)\ntheorem target : True := «a b»\nend N\n",
                "N.target",
            ),
            (
                "namespace Op\ntheorem «a)b» : True := sorry\nend Op\ntheorem «a)b» : True := trivial\nnamespace N\nexport Op («a)b»)\ntheorem target : True := «a)b»\nend N\n",
                "N.target",
            ),
            // `val` is the class field `C.val`, whose instance is sorry'd.
            (
                "class C where\n  val : True\ninstance inst : C := ⟨sorry⟩\ntheorem val : True := trivial\nnamespace C\ntheorem target : True := val\nend C\n",
                "C.target",
            ),
            // `t.foo` on the local `t` is field notation, although the file declares a `t.foo`.
            (
                "structure S\ntheorem S.foo (s : S) : True := trivial\nstructure T extends S\ntheorem T.foo (t : T) : True := sorry\ntheorem t.foo : True := trivial\ntheorem target (t : T) : True := t.foo\n",
                "target",
            ),
            // Every component after a dot is a field: `.bar` in `(u).t.bar` is `T.bar`.
            (
                "structure S\ntheorem S.bar (s : S) : True := trivial\nstructure T extends S\ntheorem T.bar (t : T) : True := sorry\nstructure U where\n  t : T\ntheorem target (u : U) : True := (u).t.bar\n",
                "target",
            ),
            (
                "structure S\ntheorem S.bar (s : S) : True := trivial\nstructure T extends S\ntheorem T.bar (t : T) : True := sorry\nstructure U where\n  t : T\ntheorem u.t.bar : True := trivial\ntheorem target (u : U) : True := u.t.bar\n",
                "target",
            ),
            // The same when the owner is imported: `.bar` in `(u).n.bar` is `Nat.bar`.
            (
                "theorem Nat.bar (n : Nat) : True := sorry\nstructure U where\n  n : Nat\ntheorem target (u : U) : True := (u).n.bar\n",
                "target",
            ),
            // `open Op in export Op (ux)` adds the alias `Outer.ux` for good.
            (
                "namespace Op\ntheorem ux : True := sorry\nend Op\ntheorem ux : True := trivial\nnamespace Outer\nsection S\nopen Op in export Op (ux)\nend S\ntheorem target : True := ux\nend Outer\n",
                "Outer.target",
            ),
            // `vx` is `Op.ux` through `open ... renaming`.
            (
                "namespace Op\ntheorem ux : True := sorry\nend Op\nopen Op renaming ux → vx\ntheorem target : True := vx\n",
                "target",
            ),
            // A declaration kept for field notation brings the ones its own fields name.
            (
                "structure S\ntheorem S.foo (s : S) : True := trivial\nstructure T extends S\nstructure U\ntheorem U.bar (u : U) : True := sorry\ntheorem T.foo (t : T) : True := (U.mk).bar\ntheorem target (t : T) : True ∧ True := ⟨t.foo, S.foo t.toS⟩\n",
                "target",
            ),
            // The section variable `n` is a local: `n.succ_ne_zero` is field notation on it.
            (
                "def MyNat := Nat\ntheorem MyNat.succ_ne_zero (n : MyNat) : Nat.succ n ≠ 0 := sorry\ntheorem n.succ_ne_zero : True := trivial\nsection\nvariable (n : MyNat)\ntheorem target : Nat.succ n ≠ 0 := n.succ_ne_zero\nend\n",
                "target",
            ),
            // The statement's `n` has the sorry'd type `T` through its `variable`; without `T`,
            // Lean binds `T` as an implicit argument.
            (
                "def T : Type := sorry\nsection\nvariable (n : T)\ntheorem target : n = n := rfl\nend\n",
                "target",
            ),
            // `c.succ_ne_zero` on `c : Id Nat` is `Id.succ_ne_zero`; without it Lean unfolds `Id`.
            (
                "def c : Id Nat := (0 : Nat)\ntheorem Id.succ_ne_zero (n : Id Nat) : Nat.succ n ≠ 0 := sorry\ntheorem target : Nat.succ c ≠ 0 := c.succ_ne_zero\n",
                "target",
            ),
            // A local `t` bound on the line after `fun` or `obtain`, or by an unannotated binder,
            // shadows the global `t`: `t.foo` is `T.foo`, which without it falls back to `S.foo`.
            (
                "structure S where\n  n : Nat\ntheorem S.foo (_ : S) : True := trivial\ndef T := S\ntheorem T.foo (_ : T) : True := sorry\ndef t : T := (⟨0⟩ : S)\ntheorem t.foo : True := trivial\ntheorem target : T → True ∧ True := fun\n  t ↦ ⟨t.foo, S.foo t⟩\n",
                "target",
            ),
            (
                "structure S where\n  n : Nat\ntheorem S.foo (_ : S) : True := trivial\ndef T := S\ntheorem T.foo (_ : T) : True := sorry\ndef t : T := (⟨0⟩ : S)\ntheorem t.foo : True := trivial\ntheorem target (p : T × Nat) : True ∧ True := by\n  obtain\n    ⟨t, _⟩ := p\n  exact ⟨t.foo, S.foo t⟩\n",
                "target",
            ),
            (
                "structure S where\n  n : Nat\ntheorem S.foo (_ : S) : True := trivial\ndef T := S\ntheorem T.foo (_ : T) : True := sorry\ndef t : T := (⟨0⟩ : S)\ntheorem t.foo : True := trivial\ntheorem target {t} (_ : @Eq T t t) : True ∧ True := ⟨t.foo, S.foo t⟩\n",
                "target",
            ),
            // Inside `namespace C`, the atomic `casesOn` and the field `val` are `C`'s, also for
            // a field deeper than `deriving` or after the deprecated `:=`; each takes the
            // sorry'd instance, which the target never names.
            (
                "universe u\nclass D where\n  val : Nat\ninstance : D := ⟨0⟩\ndef casesOn {motive : D → Sort u} (t : D) (k : (val : Nat) → motive ⟨val⟩) : motive t :=\n  D.casesOn t k\nclass C where\n  val : Nat\ninstance : C := ⟨sorry⟩\nnamespace C\ntheorem target : True := by\n  have := casesOn (motive := fun _ => Nat) inferInstance fun v => v\n  trivial\nend C\n",
                "C.target",
            ),
            (
                "class C where\n    val : Nat\n  deriving Repr\ninstance : C := ⟨sorry⟩\ndef val : Nat := 0\nnamespace C\ntheorem target : True := by\n  have := val\n  trivial\nend C\n",
                "C.target",
            ),
            (
                "class C :=\n  val : Nat\ninstance : C := ⟨sorry⟩\ndef val : Nat := 0\nnamespace C\ntheorem target : True := by\n  have := val\n  trivial\nend C\n",
                "C.target",
            ),
            // `open List` opens the imported root `List` as well as `Outer.List`, and inside
            // `String`, `open Pos` is the imported `String.Pos`; without `List.y.bar` or
            // `String.Pos.y.bar`, `y.bar` is field notation on the root `y`.
            (
                "structure W where\n  n : Nat\ntheorem W.bar (_ : W) : True := trivial\ndef y : W := ⟨0⟩\nnamespace Outer.List\ntheorem other : True := trivial\nend Outer.List\nopen Outer\nopen List\ndef List.y : Nat := 0\ntheorem List.y.bar : True := sorry\ntheorem target : True := y.bar\n",
                "target",
            ),
            (
                "namespace Pos\ntheorem other : True := trivial\nend Pos\nstructure W where\n  n : Nat\ntheorem W.bar (_ : W) : True := trivial\ndef y : W := ⟨0⟩\nnamespace String\nopen Pos\ndef Pos.y : Nat := 0\ntheorem Pos.y.bar : True := sorry\ntheorem target : True := y.bar\nend String\n",
                "String.target",
            ),
            (
                "structure W where\n  n : Nat\ntheorem W.bar (_ : W) : True := trivial\ndef y : W := ⟨0⟩\nopen Std\nopen Format\ndef Std.Format.y : Nat := 0\ntheorem Std.Format.y.bar : True := sorry\ntheorem target : True := y.bar\n",
                "target",
            ),
            // `S.A.bar` through `open Op (S)` is `Op.S.A.bar`.
            (
                "structure W where\n  n : Nat\ntheorem W.bar (_ : W) : True := trivial\nnamespace Op\ndef S : Nat := 0\ntheorem S.A.bar : True := sorry\nend Op\ndef S.A : W := ⟨0⟩\nopen Op (S)\ntheorem target : True := S.A.bar\n",
                "target",
            ),
            // `open Op in` behind another `... in` prefix opens `Op` for the target.
            (
                "structure W where\n  n : Nat\ntheorem W.bar (_ : W) : True := trivial\ndef y : W := ⟨0⟩\nnamespace Op\ndef y : Nat := 0\ntheorem y.bar : True := sorry\nend Op\nset_option maxHeartbeats 400000 in open Op in\ntheorem target : True := y.bar\n",
                "target",
            ),
            (
                "structure W where\n  n : Nat\ntheorem W.bar (_ : W) : True := trivial\ndef y : W := ⟨0⟩\nnamespace A\ntheorem other : True := trivial\nend A\nnamespace Op\ndef y : Nat := 0\ntheorem y.bar : True := sorry\nend Op\nopen A in open Op in\ntheorem target : True := y.bar\n",
                "target",
            ),
            // A `mutual` block with a `set_option` still gets `namespace Foo`, and its `open`
            // and `variable` apply to its declarations.
            (
                "theorem helper : 1 = 1 := rfl\ntheorem Foo.helper : 1 = 1 := sorry\nmutual\nset_option maxHeartbeats 400000\ntheorem Foo.a : 1 = 1 := helper\ntheorem Foo.b : 1 = 1 := rfl\nend\n",
                "Foo.a",
            ),
            (
                "structure W where\n  n : Nat\ntheorem W.foo (_ : W) : True := trivial\ndef x : W := ⟨0⟩\nnamespace Op\ndef x : Nat := 0\ntheorem x.foo : True := sorry\nend Op\nmutual\nopen Op\ntheorem a : True := x.foo\ntheorem b : True := trivial\nend\n",
                "a",
            ),
            (
                "structure S where\n  n : Nat\ntheorem S.foo (_ : S) : True := trivial\ndef T := S\ntheorem T.foo (_ : T) : True := sorry\ndef t : T := (⟨0⟩ : S)\ntheorem t.foo : True := trivial\nmutual\nvariable (t : T)\ntheorem a (_ : t = t) : True ∧ True := ⟨t.foo, S.foo t⟩\ntheorem b : True := trivial\nend\n",
                "a",
            ),
            // An `open Foo in` before `mutual` opens `Foo` for the block's declarations.
            (
                "structure W where\n  n : Nat\ntheorem W.bar (_ : W) : True := trivial\ndef y : W := ⟨0⟩\nnamespace Foo\ndef y : Nat := 0\ntheorem y.bar : True := sorry\nend Foo\nopen Foo in\nmutual\ntheorem a : True := y.bar\ntheorem b : True := trivial\nend\ntheorem target : True := a\n",
                "target",
            ),
            // The same with the prefix on the `mutual` line, at the top and in a namespace
            // the block's `end` does not close.
            (
                "structure W where\n  n : Nat\ntheorem W.bar (_ : W) : True := trivial\ndef y : W := ⟨0⟩\nnamespace Foo\ndef y : Nat := 0\ntheorem y.bar : True := sorry\nend Foo\nopen Foo in mutual\ntheorem a : True := y.bar\ntheorem b : True := trivial\nend\ntheorem target : True := a\n",
                "target",
            ),
            (
                "structure W where\n  n : Nat\ntheorem W.bar (_ : W) : True := trivial\ndef y : W := ⟨0⟩\nnamespace Foo\ndef y : Nat := 0\ntheorem y.bar : True := sorry\nend Foo\nnamespace N\nopen Foo in mutual\ntheorem a : True := y.bar\ntheorem b : True := trivial\nend\ntheorem target : True := a\nend N\n",
                "N.target",
            ),
        ];
        // Every case runs, and the test reports each one that fails.
        let mut failures = Vec::new();
        for &(src, decl) in must_keep_sorry {
            let (ok, sorry, text) = lean_axioms(&scratch.path, src, decl)?;
            assert!(ok && sorry, "{decl}: Lean\n{src}\n{text}");
            let split = split_lean_source(src, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, decl)?
                .with_context(|| format!("no shard for {decl}"))?;
            if audited_cone_source(src, &split.shards[idx]).is_ok() {
                let cone = build_cone_scoped_decl_audit_source(src, &split.shards[idx]);
                failures.push(format!(
                    "{decl}: the cone drops the sorry\n{src}---\n{cone}"
                ));
            }
            fs::write(&file, src)?;
            let result = crate::check::evaluate_check_command_value(
                &mut store,
                file.clone(),
                Some(decl.into()),
                scratch.path.clone(),
            );
            if let Ok(result) = result {
                failures.push(format!("{decl}: the check accepts it: {result}\n{src}"));
            }
        }
        // Lean takes a clean declaration in each, which the cone has to keep, and drops any
        // sorry'd one the target does not use.
        let must_verify: &[(&str, &str)] = &[
            // `build`, `toP` and `red` in their type's namespace are its constructor,
            // parent projection and constructor, not the sorry'd root namesakes.
            (
                "structure S where\n  build ::\n  h : True\ntheorem build : True → S := sorry\nnamespace S\ntheorem target : True → S := build\nend S\n",
                "S.target",
            ),
            (
                "structure P where\n  q : True\nstructure T extends P\ntheorem toP : T → P := sorry\nnamespace T\ntheorem target (t : T) : P := toP t\nend T\n",
                "T.target",
            ),
            (
                "inductive Col | red | blue\ntheorem red : 1 = 1 := sorry\nnamespace Col\ntheorem target : red = red := rfl\nend Col\n",
                "Col.target",
            ),
            // The `protected` constructor `T.a` is skipped by the atomic `a`.
            (
                "inductive T\n  | protected a\n  | b\ntheorem a : True := trivial\nnamespace T\ntheorem target : True := a\nend T\n",
                "T.target",
            ),
            // `open _root_.Op` opens the root `Op`, not `Outer.Op`.
            (
                "namespace Op\ntheorem ux : True := trivial\nend Op\nnamespace Outer\nnamespace Op\ntheorem ux : True := sorry\nend Op\nopen _root_.Op\ntheorem target : True := ux\nend Outer\n",
                "Outer.target",
            ),
            // `namespace Op` makes `Outer.Op` a namespace before any declaration is in it.
            (
                "namespace Op\ntheorem ux : True := sorry\nend Op\nnamespace Outer\nnamespace Op\nend Op\nopen Op\nnamespace Op\ntheorem ux : True := trivial\nend Op\ntheorem target : True := ux\nend Outer\n",
                "Outer.target",
            ),
            // `export B (ux)` exports what the alias `B.ux` stands for.
            (
                "namespace A\ntheorem ux : True := trivial\nend A\nnamespace B\nexport A (ux)\nend B\nnamespace C\nexport B (ux)\ntheorem target : True := ux\nend C\n",
                "C.target",
            ),
            (
                "namespace Op\ntheorem ux : True := trivial\nend Op\nopen Op renaming ux → vx\ntheorem target : True := vx\n",
                "target",
            ),
            // The cone keeps `b`, without which Lean would add `namespace Foo` around the block.
            (
                "namespace Mu\ntheorem helper : 1 = 1 := rfl\ntheorem Foo.helper : True := trivial\nmutual\ntheorem Foo.a : 1 = 1 := by\n  have := Foo.helper\n  exact helper\ntheorem b : True := trivial\nend\nend Mu\n",
                "Mu.Foo.a",
            ),
            // `Nat.add_comm` is the library's, not a field of the file's `MyNat`.
            (
                "inductive MyNat\n  | zero\n  | succ (n : MyNat)\ntheorem MyNat.add_comm (a b : MyNat) : a = a := sorry\ntheorem good (a b : Nat) : a + b = b + a := Nat.add_comm a b\n",
                "good",
            ),
            // `open scoped` opens no names, and `ext` is a tactic.
            (
                "open scoped Classical\n\nstructure Pt where\n  x : Nat\n\ntheorem Pt.ext (p q : Pt) (h : p.x = q.x) : p = q := sorry\n\ntheorem good (f g : Nat → Nat) (h : ∀ x, f x = g x) : f = g := by\n  ext x\n  exact h x\n",
                "good",
            ),
            (
                "theorem ux : True := trivial\nnamespace Sc\ntheorem ux : True := sorry\nend Sc\nopen scoped Sc\ntheorem good : True := ux\n",
                "good",
            ),
            // `h` from `by_cases` is a local, so `h.my_trans` is field notation on `a ≤ b`.
            (
                "theorem LE.le.my_trans {a b c : Nat} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c :=\n  Nat.le_trans h₁ h₂\ntheorem good (a b : Nat) (hab : a ≤ b) : a ≤ b := by\n  by_cases h : a ≤ b\n  · exact h.my_trans (Nat.le_refl b)\n  · exact absurd hab h\n",
                "good",
            ),
            (
                "theorem LE.le.my_trans {a b c : Nat} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c :=\n  Nat.le_trans h₁ h₂\ntheorem good (a b : Nat) (hab : a ≤ b) : a ≤ b :=\n  if h : a ≤ b then h.my_trans (Nat.le_refl b) else absurd hab h\n",
                "good",
            ),
            // `open Nat` does not reach `Draft.helper`; `hiding ux` hides `Op.ux`, which the
            // `open` still needs; the root `A.b` is final for a dotted name.
            (
                "open Nat\ntheorem helper : True := trivial\ntheorem Draft.helper : True := sorry\ntheorem good : True := helper\n",
                "good",
            ),
            (
                "theorem ux : True := trivial\nnamespace Op\ntheorem ux : 1 = 1 := rfl\nend Op\nopen Op hiding ux\ntheorem good : True := ux\n",
                "good",
            ),
            (
                "theorem A.b : True := trivial\nnamespace Op\ntheorem A.b : True := sorry\nend Op\nopen Op\ntheorem good : True := A.b\n",
                "good",
            ),
            // A file with no sorry needs its field-notation targets too.
            (
                "structure T\ntheorem T.foo (t : T) : True := trivial\ntheorem target (t : T) : True := t.foo\n",
                "target",
            ),
            (
                "inductive Col | red | blue\ndef Col.flip : Col → Col\n  | .red => .blue\n  | .blue => .red\ntheorem target (c : Col) : c.flip.flip = c := by cases c <;> rfl\n",
                "target",
            ),
            // Field notation on a constant of an imported type reaches the file's `Nat.my_lem`
            // and `Nat.bar`, but not `X.my_lem` of the file's `X`, which the cone leaves out.
            (
                "def c : Nat := 0\ntheorem Nat.my_lem (n : Nat) : n = n := rfl\ntheorem target : c = c := c.my_lem\n",
                "target",
            ),
            (
                "structure U where\n  n : Nat\ndef u : U := ⟨0⟩\ntheorem Nat.bar (k : Nat) : k = k := rfl\ntheorem target : u.n = u.n := u.n.bar\n",
                "target",
            ),
            (
                "structure X where\n  y : Nat\ntheorem X.my_lem (x : X) : x = x := sorry\ndef c : Nat := 0\ntheorem Nat.my_lem (n : Nat) : n = n := rfl\ntheorem target : c = c := c.my_lem\n",
                "target",
            ),
            // A Pi binder `t` in the statement shadows the global `t`: `t.foo` is `T.foo`, and
            // without it the shard's statement would read `S.foo`.
            (
                "structure S where\n  n : Nat\ntheorem S.foo (_ : S) : True := trivial\ndef T := S\ntheorem T.foo (_ : T) : True := trivial\ndef t : T := (⟨0⟩ : S)\ntheorem t.foo : True := trivial\ntheorem target : (t : T) → t.foo = S.foo t := fun _ => rfl\n",
                "target",
            ),
            // A field `protected` on the line before it is skipped by the atomic `val`; the
            // parent projection of `extends (P)` is `toP`, and of `extends myProj : P`, `myProj`.
            (
                "class C where\n  protected\n  val : Nat\ninstance : C := ⟨0⟩\ndef val : Nat := 1\nnamespace C\ntheorem target : val = 1 := rfl\nend C\n",
                "C.target",
            ),
            (
                "structure P where\n  q : Nat\nstructure T extends (P)\ndef toP : T → P := fun _ => sorry\nnamespace T\ntheorem target (t : T) : toP t = toP t := rfl\nend T\n",
                "T.target",
            ),
            (
                "structure P where\n  q : Nat\nstructure T extends myProj : P\ndef myProj : T → P := fun _ => sorry\nnamespace T\ntheorem target (t : T) : myProj t = myProj t := rfl\nend T\n",
                "T.target",
            ),
            // `S.A.bar` and `R.A.bar` through `open Op (S)` and `open Op renaming S → R`.
            (
                "namespace Op\ndef S : Nat := 0\ntheorem S.A.bar : True := trivial\nend Op\nopen Op (S)\ntheorem target : True := S.A.bar\n",
                "target",
            ),
            (
                "namespace Op\ndef S : Nat := 0\ntheorem S.A.bar : True := trivial\nend Op\nopen Op renaming S → R\ntheorem target : True := R.A.bar\n",
                "target",
            ),
            // `open Outer in #check` opens `Outer` for the `#check` alone, and a dropped
            // declaration takes its `open B in` with it.
            (
                "namespace Outer\ntheorem ux : True := sorry\nend Outer\ntheorem ux : True := trivial\nopen Outer in #check (0 : Nat)\ntheorem target : True := ux\n",
                "target",
            ),
            (
                "namespace B\ntheorem helper : True := trivial\nend B\nnamespace N\nopen B in\ntheorem unused : True := helper\nend N\ntheorem target : True := trivial\n",
                "target",
            ),
            // Sixteen `open`s of namespaces the file declares nothing in, one per line.
            (
                "namespace Op\ntheorem helper : True := trivial\nend Op\nopen Nat\nopen Int\nopen List\nopen Array\nopen String\nopen Char\nopen Option\nopen Bool\nopen Fin\nopen Prod\nopen Sum\nopen Function\nopen Decidable\nopen Subtype\nopen Except\nopen Id\nopen Op\ntheorem target : True := helper\n",
                "target",
            ),
            // With `open Foo in` before it, the `mutual` block is still split, so the target's
            // `a` is a declaration and the sorry'd `b` is left out.
            (
                "namespace Foo\ntheorem helper : True := trivial\nend Foo\nopen Foo in\nmutual\ntheorem a : True := helper\ntheorem b : True := sorry\nend\ntheorem target : True := a\n",
                "target",
            ),
            // An anonymous instance binder binds no local, so `C.card` is the class's field and
            // not field notation that may name `Box.card`.
            (
                "structure Box where\n  n : Nat\ntheorem Box.card (_ : Box) : True := sorry\nclass C (α : Type) where\n  card : Nat\nvariable {α : Type} [C α]\ntheorem target : C.card α = C.card α := rfl\n",
                "target",
            ),
            // `open Op hiding ux in` needs `Op.ux`, which is an `export` alias of `A.ux`.
            (
                "namespace A\ntheorem ux : True := trivial\nend A\nnamespace Op\nexport A (ux)\nend Op\nopen Op hiding ux in\ntheorem target : True := trivial\n",
                "target",
            ),
            // `n.casesOn` on a `Nat` is `Nat.casesOn`; the file's `T.casesOn` exists with `T`,
            // so field notation keeps no declaration for it.
            (
                "def bad : Nat := sorry\ninductive T where\n  | mk (f : Fin (bad + 1))\ntheorem target (n : Nat) : n = n := n.casesOn rfl (fun _ => rfl)\n",
                "target",
            ),
            // The block is still split with its prefix on the `mutual` line.
            (
                "namespace Foo\ntheorem helper : True := trivial\nend Foo\nopen Foo in mutual\ntheorem a : True := helper\ntheorem b : True := sorry\nend\ntheorem target : True := a\n",
                "target",
            ),
            // `open Col` needs the namespace `Col`, which only `inductive Col` makes; `Foo` only
            // `def Foo.bar` makes. A sorry'd `Col.bad` is not the one kept, and the sorry'd
            // `Nat.bad` is not needed, since `Nat` is imported.
            (
                "inductive Col | red | blue\nopen Col in\ntheorem target : True := trivial\n",
                "target",
            ),
            (
                "inductive Col | red | blue\nopen Col\ntheorem target : True := trivial\n",
                "target",
            ),
            (
                "def Foo.bar : Nat := 0\nopen Foo in\ntheorem target : True := trivial\n",
                "target",
            ),
            (
                "theorem Col.bad : True := sorry\ninductive Col | red | blue\nopen Col in\ntheorem target : True := trivial\n",
                "target",
            ),
            (
                "theorem Nat.bad : True := sorry\nopen Nat in\ntheorem target : True := trivial\n",
                "target",
            ),
            // A maker is kept only if the cone grown from it is clean: `List.myLen` would bring
            // its sorry'd `simp` lemma (and `List` is imported), and `Foo.ax` is an axiom; a
            // `#check` behind `open Col in` is left out.
            (
                "def List.myLen {α : Type} (l : List α) : Nat := l.length\n@[simp] theorem List.myLen_nil {α : Type} : List.myLen ([] : List α) = 0 := sorry\nopen List in\ntheorem target : True := trivial\n",
                "target",
            ),
            (
                "axiom Foo.ax : True\ndef Foo.ok : Nat := 0\nopen Foo in\ntheorem target : True := trivial\n",
                "target",
            ),
            (
                "inductive Col | red | blue\ninstance : Inhabited Col := ⟨sorry⟩\nopen Col in #check (0 : Nat)\ntheorem target : True := trivial\n",
                "target",
            ),
            // A block the target does not use is left out, prefixes and all.
            (
                "namespace Op\ntheorem ux : True := trivial\nend Op\nopen Op hiding ux in\nmutual\nset_option maxHeartbeats 400000\ntheorem a : True := trivial\nend\ntheorem target : True := trivial\n",
                "target",
            ),
        ];
        for &(src, decl) in must_verify {
            let (ok, sorry, text) = lean_axioms(&scratch.path, src, decl)?;
            assert!(ok && !sorry, "{decl}: Lean\n{src}\n{text}");
            let split = split_lean_source(src, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, decl)?
                .with_context(|| format!("no shard for {decl}"))?;
            match audited_cone_source(src, &split.shards[idx]) {
                Ok(cone) if cone.contains("sorry") => {
                    failures.push(format!("{decl}: the cone keeps a sorry\n{src}---\n{cone}"));
                }
                Ok(_) => {}
                Err(error) => failures.push(format!("{decl}: {error:#}\n{src}")),
            }
            fs::write(&file, src)?;
            let result = crate::check::evaluate_check_command_value(
                &mut store,
                file.clone(),
                Some(decl.into()),
                scratch.path.clone(),
            );
            match result {
                Ok(result) if result["status"] == "theorem_verified" => {}
                result => failures.push(format!(
                    "{decl}: the check does not verify: {result:?}\n{src}"
                )),
            }
        }
        // Lean requires a declaration an `open` hides to exist, so the cone keeps it, and the
        // check fails on it when it is sorry'd although the target does not use it.
        let src = "theorem ux : True := trivial\nnamespace Op\ntheorem ux : True := sorry\nend Op\nopen Op hiding ux\ntheorem good : True := ux\n";
        let (ok, sorry, text) = lean_axioms(&scratch.path, src, "good")?;
        assert!(ok && !sorry, "Lean\n{text}");
        let split = split_lean_source(src, &[]);
        let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
        if audited_cone_source(src, &split.shards[idx]).is_ok() {
            failures.push(format!("good: the cone drops the hidden `Op.ux`\n{src}"));
        }
        // The type is imported: field notation still names the file's sorry'd `Wrap.intro` and
        // `T.foo` (the import itself is not elaborated here).
        for src in [
            "import Defs\ntheorem Wrap.intro : Wrap := sorry\ntheorem target : Wrap := .intro\n",
            "import Defs\ntheorem T.foo (t : T) : True := sorry\ntheorem target (t : T) : True := t.foo\n",
            "import Defs\ntheorem T.foo (t : T) : True := sorry\ntheorem target : T → True := fun (a : T) => a.foo\n",
            "import Defs\ntheorem T.foo (t : T) : True := sorry\ntheorem target : T × Nat → True := fun ⟨a, _⟩ => a.foo\n",
            "import Defs\ntheorem T.foo (t : T) : True := sorry\ntheorem target (p : T × Nat) : True :=\n  let ⟨a, _⟩ := p\n  a.foo\n",
            "import Defs\ntheorem T.foo (t : T) : True := sorry\ntheorem target (p : T × Nat) : True := by\n  have ⟨a, _⟩ := p\n  exact a.foo\n",
            "import Defs\ntheorem T.foo (t : T) : True := sorry\ntheorem target : T → True := fun a ↦ a.foo\n",
        ] {
            let split = split_lean_source(src, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, "target")?.unwrap();
            if audited_cone_source(src, &split.shards[idx]).is_ok() {
                let cone = build_cone_scoped_decl_audit_source(src, &split.shards[idx]);
                failures.push(format!("imported: the cone drops the sorry\n{src}---\n{cone}"));
            }
        }
        scratch.remove()?;
        assert!(
            failures.is_empty(),
            "{} failing case(s):\n{}",
            failures.len(),
            failures.join("\n=====\n")
        );
        Ok(())
    }

    #[test]
    fn test_cone_keeps_source_line_numbers() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let scratch =
            PrivateScratchDir::create(&verified_private_temp_scratch_base()?, "cone_lines")?;
        fs::write(
            scratch.path.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        // The cone drops `unrelated` (lines 1-3) and the `left` element of the mutual block
        // (line 7). It keeps its spans next to each other, and maps each of its lines back to
        // the source line it copies.
        let src = "theorem unrelated : True := by
  trivial

theorem helper : True := trivial

mutual
theorem left : True := trivial
theorem right : True := helper
end

theorem good : True := by
  have := right
  exact missing_name
";
        let cone_of = |src: &str| -> Result<DeclCone> {
            let split = split_lean_source(src, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, "good")?.unwrap();
            Ok(build_decl_cone(src, &split.shards[idx]))
        };
        let cone = cone_of(src)?;
        assert!(
            !cone.source.contains("unrelated") && !cone.source.contains("left"),
            "{}",
            cone.source
        );
        let source_lines: Vec<&str> = src.lines().collect();
        let cone_lines: Vec<&str> = cone.source.lines().collect();
        let mut mapped = Vec::new();
        for (at, cone_line) in cone_lines.iter().enumerate() {
            let line = cone.lines.source_line(at + 1);
            assert_eq!(source_lines.get(line - 1), Some(cone_line), "line {line}");
            mapped.push(line);
        }
        assert_eq!(mapped, [4, 5, 6, 8, 9, 10, 11, 12, 13], "{}", cone.source);
        // A dropped declaration that changes length leaves the cone's bytes alone (the
        // zygote caches are keyed on them) and moves only the mapping.
        let longer = src.replacen(
            "  trivial\n",
            "  have : True := trivial\n  have : True := trivial\n  trivial\n",
            1,
        );
        let longer_cone = cone_of(&longer)?;
        assert_eq!(longer_cone.source, cone.source);
        assert_eq!(longer_cone.lines.source_line(cone_lines.len()), 15);
        fs::write(scratch.path.join("Cone.lean"), &cone.source)?;
        let output = Command::new("lean")
            .arg("Cone.lean")
            .current_dir(&scratch.path)
            .output()?;
        let lean_output = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(
            cone_source_positions(&lean_output, &cone.lines, "Cone.lean").contains("Cone.lean:13:"),
            "{lean_output}"
        );
        let file = scratch.path.join("Lines.lean");
        let mut store = TurboStore::open(Some(&scratch.path.join("store")))?;
        for (src, line) in [(src, 13), (longer.as_str(), 15)] {
            fs::write(&file, src)?;
            let error = crate::check::evaluate_check_command_value(
                &mut store,
                file.clone(),
                Some("good".into()),
                scratch.path.clone(),
            )
            .expect_err("the target does not elaborate");
            assert!(
                format!("{error:#}").contains(&format!("Lines.lean:{line}:")),
                "{error:#}"
            );
        }
        scratch.remove()?;
        Ok(())
    }

    #[test]
    fn test_cone_source_positions() {
        let lines = ConeLines {
            segments: vec![(1, 4), (3, 9)],
            last_source_line: 12,
        };
        assert_eq!(
            [1, 2, 3, 6, 7].map(|line| lines.source_line(line)),
            [4, 5, 9, 12, 12]
        );
        let text = "A/B.lean:3:7: error: x\nOther.lean:3:7: error: y\n<zygote-decl>:2:1: warning\n/tmp/s/TurboAuditedShard_1_2.lean:1:4: error\n(A/B.lean:3:0) 12:30:45\n[hotspot] timeout/heartbeat hotspot attribution:\n  - line 2 [tactic]: simp (5 ms, 9 heartbeats)\n";
        assert_eq!(
            cone_source_positions(text, &lines, "A/B.lean"),
            "A/B.lean:9:7: error: x\nOther.lean:3:7: error: y\n<zygote-decl>:5:1: warning\n/tmp/s/TurboAuditedShard_1_2.lean:4:4: error\n(A/B.lean:9:0) 12:30:45\n[hotspot] timeout/heartbeat hotspot attribution:\n  - line 5 [tactic]: simp (5 ms, 9 heartbeats)\n"
        );
        // A whole-file cone has no segments: every line is its own.
        assert_eq!(
            cone_source_positions(text, &ConeLines::default(), "A/B.lean"),
            text
        );
        assert_eq!(
            cone_source_positions("A/B.lean:", &lines, "A/B.lean"),
            "A/B.lean:"
        );
        // Zygote messages are mapped before the placeholder becomes a name with a space in it.
        assert_eq!(
            cone_zygote_errors("<zygote-decl>:3:7: error: x", &lines, "/w/Jo Smith/A.lean"),
            "/w/Jo Smith/A.lean:9:7: error: x"
        );
        // A remote failure carries them in the `error` field of the server's JSON body; with no
        // field to decode nothing is mapped, so no cone line is shown under the file's name.
        let remote = "HTTP request POST http://h/check-shard failed (HTTP 500): {\"error\":\"Remote shard verification failed for `target`:\\n<zygote-decl>:3:7: error: x\",\"status\":\"error\"}";
        assert_eq!(
            cone_remote_error(remote, &lines, "A/B.lean").as_deref(),
            Some("Remote shard verification failed for `target`:\nA/B.lean:9:7: error: x")
        );
        for unread in [
            &remote[..remote.len() - 1],
            "HTTP request POST http://h/check-shard failed (HTTP 500): {\"error\":7}",
            "connection refused",
        ] {
            assert_eq!(
                cone_remote_error(unread, &lines, "A/B.lean"),
                None,
                "{unread}"
            );
        }
        // The cone's hygiene report names the source line too: `helper` is line 1 of the cone.
        let src = "theorem unrelated : True := trivial\n\ntheorem helper : True := sorry\n\ntheorem target : True := helper\n";
        let split = split_lean_source(src, &[]);
        let idx = splitter::find_decl_shard_index(&split.shards, "target")
            .unwrap()
            .unwrap();
        let error = format!(
            "{:#}",
            audited_cone_source(src, &split.shards[idx]).unwrap_err()
        );
        assert!(error.contains("L3: sorry"), "{error}");
    }

    #[test]
    fn test_cone_handles_commands_that_are_no_declaration() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let scratch =
            PrivateScratchDir::create(&verified_private_temp_scratch_base()?, "cone_commands")?;
        fs::write(
            scratch.path.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        let mut store = TurboStore::open(Some(&scratch.path.join("store")))?;
        // The cone leaves out a `#check` or `#print`, which nothing depends on, with the `Op.ux`
        // it names, also behind `open ... in` or `set_option ... in`. It keeps a `#eval`, which
        // can change the environment, and the `variable` of a closed section, each with what it
        // names (Lean needs `MyType` with `autoImplicit` off).
        for (name, src, decl, kept) in [
            (
                "Check.lean",
                "namespace Op\n\ntheorem ux : True := trivial\n\n#check ux\n\ntheorem target : True := trivial\n\nend Op\n",
                "Op.target",
                &[][..],
            ),
            (
                "CheckIn.lean",
                "namespace Op\ntheorem ux : True := trivial\nend Op\nopen Op in #check ux\nset_option pp.all true in #print Op.ux\ntheorem target : True := trivial\n",
                "target",
                &[],
            ),
            (
                "Eval.lean",
                "def size : Nat := 3\n#eval size\ntheorem target : True := trivial\n",
                "target",
                &["def size", "#eval size"],
            ),
            (
                "Variable.lean",
                "set_option autoImplicit false\n\ndef MyType : Type := Nat\n\nsection\nvariable (x : MyType)\nend\n\ntheorem target : True := trivial\n",
                "target",
                &["def MyType", "variable (x : MyType)"],
            ),
        ] {
            let file = scratch.path.join(name);
            fs::write(&file, src)?;
            let output = Command::new("lean")
                .arg(name)
                .current_dir(&scratch.path)
                .output()?;
            assert!(
                output.status.success(),
                "{}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
            let split = split_lean_source(src, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, decl)?
                .with_context(|| format!("no shard for {decl}"))?;
            let cone = build_decl_cone(src, &split.shards[idx]);
            assert!(
                !cone.source.contains("#check")
                    && !cone.source.contains("#print")
                    && kept.iter().all(|line| cone.source.contains(line)),
                "{name}:\n{}",
                cone.source
            );
            let result = crate::check::evaluate_check_command_value(
                &mut store,
                file,
                Some(decl.into()),
                scratch.path.clone(),
            )?;
            assert_eq!(result["status"], "theorem_verified", "{name}: {result}");
        }
        scratch.remove()?;
        Ok(())
    }

    #[test]
    fn test_cone_failure_names_a_declaration_it_dropped() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let scratch =
            PrivateScratchDir::create(&verified_private_temp_scratch_base()?, "cone_dropped")?;
        fs::write(
            scratch.path.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        // The cone does not read an `open ... in` inside a proof, so it drops `Op.ux`, which the
        // proof names through it, and the shard fails although Lean accepts the file. `helper`,
        // which the cone keeps, looks names up in `Op`, so the failure names `Op.ux`.
        let src = "namespace Op\ntheorem ux : True := trivial\ntheorem uy : True := trivial\nend Op\nsection\nopen Op\ntheorem helper : True := uy\nend\ntheorem target : True ∧ True := by\n  open Op in exact ⟨helper, ux⟩\n";
        let file = scratch.path.join("OpenIn.lean");
        fs::write(&file, src)?;
        let output = Command::new("lean")
            .arg("OpenIn.lean")
            .current_dir(&scratch.path)
            .output()?;
        assert!(
            output.status.success(),
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        let mut store = TurboStore::open(Some(&scratch.path.join("store")))?;
        let error = crate::check::evaluate_check_command_value(
            &mut store,
            file,
            Some("target".into()),
            scratch.path.clone(),
        )
        .expect_err("the cone drops `Op.ux`");
        let error = format!("{error:#}");
        assert!(
            error.contains("Shard reconstruction dropped `Op.ux`")
                && error.contains("OpenIn.lean:10:28"),
            "{error}"
        );
        // The cone keeps no maker for `open Col in` when only the sorry'd `Col.bad` makes `Col`,
        // or when each maker keeps the type and so its sorry'd instance; the shard then fails on
        // the namespace, and the failure names a declaration that makes it.
        for (src, named) in [
            (
                "theorem Col.bad : True := sorry\nopen Col in\ntheorem target : True := trivial\n",
                "Shard reconstruction dropped `Col.bad`",
            ),
            (
                "inductive Col | red | blue\ninstance : Inhabited Col := ⟨sorry⟩\ndef Col.zero : Nat := 0\nopen Col in\ntheorem target : True := trivial\n",
                "Shard reconstruction dropped `Col.red`",
            ),
        ] {
            let file = scratch.path.join("OpenNs.lean");
            fs::write(&file, src)?;
            let output = Command::new("lean")
                .arg("OpenNs.lean")
                .current_dir(&scratch.path)
                .output()?;
            assert!(output.status.success(), "{output:?}");
            let error = crate::check::evaluate_check_command_value(
                &mut store,
                file,
                Some("target".into()),
                scratch.path.clone(),
            )
            .expect_err("the cone keeps no declaration that makes `Col`");
            let error = format!("{error:#}");
            assert!(error.contains(named), "{error}");
        }
        scratch.remove()?;
        Ok(())
    }

    #[test]
    fn test_cone_keeps_and_names_field_notation_targets() {
        for (src, note) in [
            (
                "structure S\n\ntheorem S.foo (s : S) : True := trivial\n\nstructure T extends S\n\ntheorem T.foo (t : T) : True := sorry\n\ntheorem target (t : T) : True ∧ True := ⟨t.foo, S.foo t.toS⟩\n",
                "(the cone keeps `T.foo`, which `t.foo` may name)",
            ),
            (
                "def Wrap : Prop := True\n\ntheorem Wrap.intro : Wrap := sorry\n\ntheorem target : Wrap := .intro\n",
                "(the cone keeps `Wrap.intro`, which `.intro` may name)",
            ),
            (
                "def MyNat := Nat\ntheorem MyNat.succ_ne_zero (n : MyNat) : Nat.succ n ≠ 0 := sorry\ntheorem n.succ_ne_zero : True := trivial\ntheorem target (n : MyNat) : Nat.succ n ≠ 0 := n.succ_ne_zero\n",
                "(the cone keeps `MyNat.succ_ne_zero`, which `n.succ_ne_zero` may name)",
            ),
            // `T.foo`, kept for `t.foo`, keeps `U.bar` for its own `.bar`.
            (
                "structure S\ntheorem S.foo (s : S) : True := trivial\nstructure T extends S\nstructure U\ntheorem U.bar (u : U) : True := sorry\ntheorem T.foo (t : T) : True := (U.mk).bar\ntheorem target (t : T) : True ∧ True := ⟨t.foo, S.foo t.toS⟩\n",
                "(the cone keeps `T.foo`, which `t.foo` may name; `U.bar`, which `.bar` may name)",
            ),
        ] {
            let split = split_lean_source(src, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, "target")
                .unwrap()
                .unwrap();
            let error = audited_cone_source(src, &split.shards[idx]).unwrap_err();
            assert!(format!("{error:#}").contains(note), "{error:#}");
        }
        // A sorry'd namesake that only a name reaches is kept by name resolution, with no note;
        // a declaration after the target is never kept.
        let src = "theorem ux : True := trivial\n\nnamespace Op\ntheorem ux : True := sorry\nend Op\n\nopen Op\n\ntheorem target (t : Nat) : True := ux\n\ntheorem Nat.later (n : Nat) : True := sorry\n";
        let split = split_lean_source(src, &[]);
        let idx = splitter::find_decl_shard_index(&split.shards, "target")
            .unwrap()
            .unwrap();
        let cone = build_decl_cone(src, &split.shards[idx]);
        assert!(cone.field_note.is_none());
        assert!(
            cone.source.contains("theorem ux : True := sorry") && !cone.source.contains("later"),
            "{}",
            cone.source
        );
        // In a file with no sorry too: without `T.foo`, `t.foo` does not elaborate.
        let clean = "structure T\ntheorem T.foo (t : T) : True := trivial\ntheorem target (t : T) : True := t.foo\n";
        let split = split_lean_source(clean, &[]);
        let idx = splitter::find_decl_shard_index(&split.shards, "target")
            .unwrap()
            .unwrap();
        let cone = build_decl_cone(clean, &split.shards[idx]);
        assert!(cone.source.contains("theorem T.foo"), "{}", cone.source);
    }

    #[test]
    fn test_cone_field_notation_targets_reach_a_fixed_point() {
        let names = |list: &[&[&str]]| -> Vec<Vec<String>> {
            list.iter()
                .map(|names| names.iter().map(|n| n.to_string()).collect())
                .collect()
        };
        // 0 target (`t.foo`), 1 `T.foo` (`.bar`), 2 `U.bar`, 3 `V.bar` after the target,
        // 4 `T` the type, 5 `X.baz` (a `constant_owner` field whose owner `X`, 6, the file
        // declares and the cone leaves out), 7 `Id.baz` (one whose owner `Id` the file does not
        // declare: `c : Id Nat` may be imported).
        let owned = names(&[
            &["target"],
            &["T.foo"],
            &["U.bar"],
            &["V.bar"],
            &["T"],
            &["X.baz"],
            &["X"],
            &["Id.baz"],
        ]);
        let views: Vec<&[String]> = owned.iter().map(Vec::as_slice).collect();
        let tops = [3, 2, 1, 4, 0, 1, 0, 1];
        let entry = |field: &str, reference: &str| (field.to_string(), reference.to_string());
        let refs = vec![
            ConeFieldRefs {
                any_owner: vec![entry("foo", "t.foo")],
                constant_owner: vec![entry("baz", "c.baz")],
                kept_owner: Vec::new(),
            },
            ConeFieldRefs {
                any_owner: vec![entry("bar", ".bar")],
                ..ConeFieldRefs::default()
            },
            ConeFieldRefs::default(),
            ConeFieldRefs::default(),
            ConeFieldRefs::default(),
            ConeFieldRefs::default(),
            ConeFieldRefs::default(),
            ConeFieldRefs::default(),
        ];
        let dependencies = vec![
            vec![4],
            vec![4],
            vec![],
            vec![],
            vec![],
            vec![6],
            vec![],
            vec![],
        ];
        let mut by_name: HashMap<String, Vec<usize>> = HashMap::new();
        for (idx, names) in owned.iter().enumerate() {
            for name in names {
                by_name.entry(name.clone()).or_default().push(idx);
            }
        }
        let mut needed = vec![true, false, false, false, true, false, false, false];
        let kept = cone_field_notation_targets(
            &views,
            &tops,
            &refs,
            &dependencies,
            &by_name,
            3,
            &mut needed,
        );
        assert_eq!(
            kept,
            vec![
                (1, "t.foo".to_string()),
                (7, "c.baz".to_string()),
                (2, ".bar".to_string())
            ]
        );
        assert_eq!(needed, [true, true, true, false, true, false, false, true]);
        // Through `kept_owner`, the same field is reached when its owner is kept, and not when
        // the file does not declare its owner (`A.baz` on a namespace `A` is no field notation).
        let owned = names(&[&["target"], &["X.baz"], &["X"], &["Id.baz"]]);
        let views: Vec<&[String]> = owned.iter().map(Vec::as_slice).collect();
        let refs = vec![
            ConeFieldRefs {
                kept_owner: vec![entry("baz", "c.baz")],
                ..ConeFieldRefs::default()
            },
            ConeFieldRefs::default(),
            ConeFieldRefs::default(),
            ConeFieldRefs::default(),
        ];
        let mut by_name: HashMap<String, Vec<usize>> = HashMap::new();
        for (idx, names) in owned.iter().enumerate() {
            by_name.entry(names[0].clone()).or_default().push(idx);
        }
        let mut needed = vec![true, false, true, false];
        let kept = cone_field_notation_targets(
            &views,
            &[2, 1, 0, 1],
            &refs,
            &[vec![2], vec![2], vec![], vec![]],
            &by_name,
            2,
            &mut needed,
        );
        assert_eq!(kept, vec![(1, "c.baz".to_string())]);
        assert_eq!(needed, [true, true, true, false]);
    }

    #[test]
    fn test_cone_reads_binders_and_field_names() {
        // Every component after a dot that does not join a qualified name is a field name.
        assert_eq!(cone_dot_field_names("(u).n.bar"), ["n", "bar"]);
        let binders = |text: &str| cone_dependency_tokens(text).1;
        // A pattern after `let` or `have` binds its names, up to `:=`.
        for introducer in ["let", "have"] {
            let text = format!(
                "theorem target (p : T × Nat) : True := by\n  {introducer} ⟨a, b⟩ := p\n  exact a.foo"
            );
            let bound = binders(&text);
            assert!(
                bound.iter().any(|n| n == "a") && bound.iter().any(|n| n == "b"),
                "{introducer}: {bound:?}"
            );
        }
        // Tactics that introduce locals.
        for (line, names) in [
            ("by_cases h : a ≤ b", &["h"][..]),
            ("by_contra h", &["h"]),
            ("choose g hg using hex", &["g", "hg"]),
            ("set y := f a with hy", &["y", "hy"]),
            ("generalize hx : f a = x", &["hx", "x"]),
            ("wlog h : a ≤ b", &["h"]),
            ("suffices h : a ≤ b by exact h", &["h"]),
            ("rsuffices h : a ≤ b", &["h"]),
            ("cases h : f a", &["h"]),
            ("haveI h : Inhabited T := ⟨t⟩", &["h"]),
            ("letI h : Inhabited T := ⟨t⟩", &["h"]),
            ("replace h : a ≤ b := hab", &["h"]),
            ("exact if h : a ≤ b then h else hab", &["h"]),
            ("match h : f a with", &["h"]),
        ] {
            let bound = binders(&format!("theorem target : True := by\n  {line}\n  trivial"));
            assert!(
                names.iter().all(|name| bound.iter().any(|n| n == name)),
                "{line}: {bound:?}"
            );
        }
        // A type after `:` binds nothing, and the body after `↦` binds nothing.
        let bound = binders("theorem target : True := by\n  have h : g = g := rfl\n  exact h.foo");
        assert!(
            bound.iter().any(|n| n == "h") && !bound.iter().any(|n| n == "g"),
            "{bound:?}"
        );
        let bound = binders("theorem target : True := if g 0 = 0 then trivial else trivial");
        assert!(!bound.iter().any(|n| n == "g"), "{bound:?}");
        let bound = binders("theorem target : True := (fun a ↦ g a) 0");
        assert!(
            bound.iter().any(|n| n == "a") && !bound.iter().any(|n| n == "g"),
            "{bound:?}"
        );
        // Binders on the lines after their introducer, Pi binders after the signature's `:`,
        // unannotated binders, `{x // p}`, and `this`.
        for (text, names) in [
            (
                "theorem target : T → True := fun\n  t ↦ t.foo",
                &["t"][..],
            ),
            (
                "theorem target : T → True := fun\n  t => t.foo",
                &["t"],
            ),
            (
                "theorem target (p : T × Nat) : True := by\n  obtain\n    ⟨t, _⟩ := p\n  exact t.foo",
                &["t"],
            ),
            (
                "theorem target (p : T × T) : True := by\n  rintro ⟨a,\n    b⟩\n  exact b.foo",
                &["a", "b"],
            ),
            (
                "theorem target : ∀\n    t : T, t.foo = t.foo := fun _ => rfl",
                &["t"],
            ),
            (
                "theorem target : (t : T) → t.foo = t.foo := fun _ => rfl",
                &["t"],
            ),
            (
                "theorem target : {t : T} → t.foo = t.foo := rfl",
                &["t"],
            ),
            (
                "theorem target {t} (h : @Eq T t t) : True := t.foo",
                &["t"],
            ),
            (
                "theorem target (t u) (h : @Eq T t u) : True := t.foo",
                &["t", "u"],
            ),
            (
                "theorem target (s : {x // x.foo}) : True := trivial",
                &["x"],
            ),
            (
                "theorem target (h : True) : True := by\n  have : T := t\n  exact this.foo",
                &["this"],
            ),
        ] {
            let bound = binders(text);
            assert!(
                names.iter().all(|name| bound.iter().any(|n| n == name)),
                "{text}: {bound:?}"
            );
        }
        // An application in parentheses in the body binds nothing, and a tactic's names end
        // with its line.
        let bound = binders("theorem target : True := (f x).foo");
        assert!(!bound.iter().any(|n| n == "f" || n == "x"), "{bound:?}");
        let bound = binders("theorem target : True := by\n  intro x\n  exact g");
        assert!(
            bound.iter().any(|n| n == "x") && !bound.iter().any(|n| n == "g"),
            "{bound:?}"
        );
        // An anonymous instance binder, and a literal inside a binder's type, bind nothing.
        let bound =
            binders("theorem target [Fintype α] (h : s = {a}) (k : l = [b]) : True := trivial");
        assert!(
            bound.iter().any(|n| n == "h")
                && bound.iter().any(|n| n == "k")
                && !bound
                    .iter()
                    .any(|n| matches!(n.as_str(), "Fintype" | "α" | "a" | "b")),
            "{bound:?}"
        );
    }

    #[test]
    fn test_cone_reads_open_scopes_like_lean() {
        let cone_of = |src: &str, decl: &str| {
            let split = split_lean_source(src, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, decl)
                .unwrap()
                .unwrap_or_else(|| panic!("no shard for {decl}"));
            build_decl_cone(src, &split.shards[idx]).source
        };
        // In each, the target's `y.bar` (or `x.foo`, `helper`) is a sorry'd declaration Lean
        // reaches through an `open` or a namespace, which the cone has to keep; without it the
        // reference falls back to field notation on the root constant, or the root namesake.
        let fallback = "structure W where\n  n : Nat\ntheorem W.bar (w : W) : True := trivial\ndef y : W := ⟨0⟩\n";
        for (src, decl, kept) in [
            // `open List` opens the imported root `List` as well as `Outer.List`.
            (
                format!("{fallback}namespace Outer.List\ntheorem other : True := trivial\nend Outer.List\nopen Outer\nopen List\ndef List.y : Nat := 0\ntheorem List.y.bar : True := sorry\ntheorem target : True := y.bar\n"),
                "target",
                "theorem List.y.bar : True := sorry",
            ),
            // Inside `String`, `open Pos` is the imported `String.Pos`, not the root `Pos`.
            (
                format!("namespace Pos\ntheorem other : True := trivial\nend Pos\n{fallback}namespace String\nopen Pos\ndef Pos.y : Nat := 0\ntheorem Pos.y.bar : True := sorry\ntheorem target : True := y.bar\nend String\n"),
                "String.target",
                "theorem Pos.y.bar : True := sorry",
            ),
            // Inside `Outer`, which has no `Op`, `open Op` is the root `Op`; after the imported
            // `Std` is opened, `open Format` is the imported `Std.Format`.
            (
                format!("namespace Op\ndef y : Nat := 0\ntheorem y.bar : True := sorry\nend Op\n{fallback}namespace Outer\nopen Op\ntheorem target : True := y.bar\nend Outer\n"),
                "Outer.target",
                "theorem y.bar : True := sorry",
            ),
            (
                format!("{fallback}open Std\nopen Format\ndef Std.Format.y : Nat := 0\ntheorem Std.Format.y.bar : True := sorry\ntheorem target : True := y.bar\n"),
                "target",
                "theorem Std.Format.y.bar : True := sorry",
            ),
            // `open ... in` behind another `... in` prefix opens for the command it prefixes.
            (
                format!("{fallback}namespace Op\ndef y : Nat := 0\ntheorem y.bar : True := sorry\nend Op\nset_option maxHeartbeats 400000 in open Op in\ntheorem target : True := y.bar\n"),
                "target",
                "theorem y.bar : True := sorry",
            ),
            (
                format!("{fallback}namespace A\ntheorem other : True := trivial\nend A\nnamespace Op\ndef y : Nat := 0\ntheorem y.bar : True := sorry\nend Op\nopen A in open Op in\ntheorem target : True := y.bar\n"),
                "target",
                "theorem y.bar : True := sorry",
            ),
            // A `mutual` block's `set_option` does not keep Lean from adding `namespace Foo`,
            // and its `open` and `variable` apply to the block's declarations.
            (
                "theorem helper : 1 = 1 := rfl\ntheorem Foo.helper : 1 = 1 := sorry\nmutual\nset_option maxHeartbeats 400000\ntheorem Foo.a : 1 = 1 := helper\ntheorem Foo.b : 1 = 1 := rfl\nend\n".to_string(),
                "Foo.a",
                "theorem Foo.helper : 1 = 1 := sorry",
            ),
            (
                "structure W where\n  n : Nat\ntheorem W.foo (w : W) : True := trivial\ndef x : W := ⟨0⟩\nnamespace Op\ndef x : Nat := 0\ntheorem x.foo : True := sorry\nend Op\nmutual\nopen Op\ntheorem a : True := x.foo\ntheorem b : True := trivial\nend\n".to_string(),
                "a",
                "theorem x.foo : True := sorry",
            ),
            (
                "structure S where\n  n : Nat\ntheorem S.foo (s : S) : True := trivial\ndef T := S\ntheorem T.foo (t : T) : True := sorry\ndef t : T := (⟨0⟩ : S)\ntheorem t.foo : True := trivial\nmutual\nvariable (t : T)\ntheorem a (h : t = t) : True ∧ True := ⟨t.foo, S.foo t⟩\ntheorem b : True := trivial\nend\n".to_string(),
                "a",
                "theorem T.foo (t : T) : True := sorry",
            ),
            // A `variable` behind `in` binds `t` for its command; an `open ... hiding ux in`
            // needs the `Op.ux` it hides.
            (
                "structure S where\n  n : Nat\ntheorem S.foo (s : S) : True := trivial\ndef T := S\ntheorem T.foo (t : T) : True := sorry\ndef t : T := (⟨0⟩ : S)\ntheorem t.foo : True := trivial\nvariable (t : T) in\ntheorem a (h : t = t) : True ∧ True := ⟨t.foo, S.foo t⟩\n".to_string(),
                "a",
                "theorem T.foo (t : T) : True := sorry",
            ),
            (
                "namespace Op\ntheorem ux : True := trivial\nend Op\nopen Op hiding ux in\ntheorem target : True := trivial\n".to_string(),
                "target",
                "theorem ux : True := trivial",
            ),
            // The same through an `export` alias: `Op.ux` is `A.ux`.
            (
                "namespace A\ntheorem ux : True := trivial\nend A\nnamespace Op\nexport A (ux)\nend Op\nopen Op hiding ux in\ntheorem target : True := trivial\n".to_string(),
                "target",
                "theorem ux : True := trivial",
            ),
            // An `open ... in` before `mutual` opens for the block's declarations.
            (
                format!("{fallback}namespace Foo\ndef y : Nat := 0\ntheorem y.bar : True := sorry\nend Foo\nopen Foo in\nmutual\ntheorem a : True := y.bar\ntheorem b : True := trivial\nend\ntheorem target : True := a\n"),
                "target",
                "theorem y.bar : True := sorry",
            ),
            // The same with the prefix on the `mutual` line, at the top and in a namespace.
            (
                format!("{fallback}namespace Foo\ndef y : Nat := 0\ntheorem y.bar : True := sorry\nend Foo\nopen Foo in mutual\ntheorem a : True := y.bar\ntheorem b : True := trivial\nend\ntheorem target : True := a\n"),
                "target",
                "theorem y.bar : True := sorry",
            ),
            (
                format!("{fallback}namespace Foo\ndef y : Nat := 0\ntheorem y.bar : True := sorry\nend Foo\nnamespace N\nopen Foo in mutual\ntheorem a : True := y.bar\ntheorem b : True := trivial\nend\ntheorem target : True := a\nend N\n"),
                "N.target",
                "theorem y.bar : True := sorry",
            ),
            // An `open` of a namespace that only a declaration makes keeps that declaration,
            // behind `in` and for good.
            (
                "inductive Col | red | blue\nopen Col in\ntheorem target : True := trivial\n".to_string(),
                "target",
                "inductive Col",
            ),
            (
                "inductive Col | red | blue\nopen Col\ntheorem target : True := trivial\n".to_string(),
                "target",
                "inductive Col",
            ),
            (
                "def Foo.bar : Nat := 0\nopen Foo in\ntheorem target : True := trivial\n".to_string(),
                "target",
                "def Foo.bar",
            ),
            // The maker kept is one the cone grown from it keeps clean, not a declaration the
            // audit rejects for an axiom.
            (
                "axiom Foo.ax : True\ndef Foo.ok : Nat := 0\nopen Foo in\ntheorem target : True := trivial\n".to_string(),
                "target",
                "def Foo.ok",
            ),
            // A block's own `open ... hiding ux` needs `Op.ux` while the block is kept.
            (
                "namespace Op\ntheorem ux : True := trivial\nend Op\nmutual\nopen Op hiding ux\ntheorem a : True := trivial\ntheorem b : True := trivial\nend\ntheorem target : True := a\n".to_string(),
                "target",
                "theorem ux : True := trivial",
            ),
        ] {
            let cone = cone_of(&src, decl);
            assert!(cone.contains(kept), "{decl} keeps `{kept}`:\n{src}---\n{cone}");
        }
        // The block behind `open Foo in` is still split: `a` is kept with the prefix, the
        // sorry'd `b` is not; on one line too.
        for (src, header) in [
            (
                "namespace Foo\ntheorem helper : True := trivial\nend Foo\nopen Foo in\nmutual\ntheorem a : True := helper\ntheorem b : True := sorry\nend\ntheorem target : True := a\n",
                "open Foo in\nmutual\ntheorem a",
            ),
            (
                "namespace Foo\ntheorem helper : True := trivial\nend Foo\nopen Foo in mutual\ntheorem a : True := helper\ntheorem b : True := sorry\nend\ntheorem target : True := a\n",
                "open Foo in mutual\ntheorem a",
            ),
        ] {
            let cone = cone_of(src, "target");
            assert!(cone.contains(header) && !cone.contains("sorry"), "{cone}");
        }
        // A block that keeps no declaration is left out with what its prefixes require.
        let cone = cone_of(
            "namespace Op\ntheorem ux : True := trivial\nend Op\nopen Op hiding ux in\nmutual\nset_option maxHeartbeats 400000\ntheorem a : True := trivial\nend\ntheorem target : True := trivial\n",
            "target",
        );
        assert!(
            !cone.contains("mutual") && !cone.contains("theorem ux"),
            "{cone}"
        );
        // A namespace that a `namespace` command opens, or an import may make, needs no
        // declaration; nor does one whose makers all hold a `sorry`, and of the makers, the
        // type itself is kept before a sorry'd member.
        for (src, left_out) in [
            (
                "namespace Q\ntheorem c : True := trivial\nend Q\nopen Q in\ntheorem target : True := trivial\n",
                "theorem c",
            ),
            (
                "theorem Nat.bad : True := sorry\nopen Nat in\ntheorem target : True := trivial\n",
                "sorry",
            ),
            (
                "theorem Col.bad : True := sorry\ninductive Col | red | blue\nopen Col in\ntheorem target : True := trivial\n",
                "sorry",
            ),
            (
                "theorem Col.ok : True := trivial\ninductive Col | red | blue\nopen Col in\ntheorem target : True := trivial\n",
                "theorem Col.ok",
            ),
            // An `open ... in` of a declaration the cone drops needs nothing, nor one of a
            // `#check`, which the cone leaves out.
            (
                "inductive Col | red | blue\nopen Col in\ntheorem unused : True := trivial\ntheorem target : True := trivial\n",
                "inductive Col",
            ),
            (
                "inductive Col | red | blue\nopen Col in #check (0 : Nat)\ntheorem target : True := trivial\n",
                "inductive Col",
            ),
            (
                "inductive Col | red | blue\nnamespace Foo\ndef x : Nat := 0\nend Foo\nopen Col in export Foo (x)\ntheorem target : True := trivial\n",
                "inductive Col",
            ),
            // `List` is imported: its maker would bring a sorry'd `simp` lemma, so none is kept;
            // nor for `Col`, whose makers each keep the type and so its sorry'd instance.
            (
                "def List.myLen {α : Type} (l : List α) : Nat := l.length\n@[simp] theorem List.myLen_nil {α : Type} : List.myLen ([] : List α) = 0 := sorry\nopen List in\ntheorem target : True := trivial\n",
                "sorry",
            ),
            (
                "inductive Col | red | blue\ninstance : Inhabited Col := ⟨sorry⟩\ndef Col.zero : Nat := 0\nopen Col in\ntheorem target : True := trivial\n",
                "sorry",
            ),
            (
                "axiom Foo.ax : True\ndef Foo.ok : Nat := 0\nopen Foo in\ntheorem target : True := trivial\n",
                "axiom",
            ),
        ] {
            let cone = cone_of(src, "target");
            assert!(!cone.contains(left_out), "{cone}");
        }
        // `n.casesOn` on a `Nat` keeps no inductive of the file for its generated `casesOn`.
        let cone = cone_of(
            "def bad : Nat := sorry\ninductive T where\n  | mk (f : Fin (bad + 1))\ntheorem target (n : Nat) : n = n := n.casesOn rfl (fun _ => rfl)\n",
            "target",
        );
        assert!(
            !cone.contains("inductive T") && !cone.contains("sorry"),
            "{cone}"
        );
        // `open Outer in #check ...` opens `Outer` for the `#check` alone, so the target's `ux`
        // is the root one; and a dropped declaration takes its `open B in` with it.
        let cone = cone_of(
            "namespace Outer\ntheorem ux : True := sorry\nend Outer\ntheorem ux : True := trivial\nopen Outer in #check (0 : Nat)\ntheorem target : True := ux\n",
            "target",
        );
        assert!(!cone.contains("sorry"), "{cone}");
        let cone = cone_of(
            "namespace B\ntheorem helper : True := trivial\nend B\nnamespace N\nopen B in\ntheorem unused : True := helper\nend N\ntheorem target : True := trivial\n",
            "target",
        );
        assert!(!cone.contains("open B in"), "{cone}");
        // A `#check` in a `mutual` block's preamble is left out, as one at the top level is.
        let cone = cone_of(
            "theorem helper : True := sorry\nmutual\n#check helper\ntheorem a : True := trivial\ntheorem b : True := trivial\nend\n",
            "a",
        );
        assert!(
            !cone.contains("#check") && !cone.contains("sorry"),
            "{cone}"
        );
        let src = "open B in\ntheorem unused : True := helper\ntheorem other : True := trivial\n";
        let spans = cone_segment_commands(src, src, 1, true, None);
        assert_eq!(
            spans.len(),
            2,
            "{:?}",
            spans.iter().map(|s| s.orig_text).collect::<Vec<_>>()
        );
        assert!(spans[0].orig_text.starts_with("open B in\ntheorem unused"));
    }

    #[test]
    fn test_cone_shares_the_scope_of_explicit_opens() {
        // Each alias of `open Op (a b)` resolves where the `open` is, so its scope holds every
        // `open` before it. Copied, each such command would triple what every declaration
        // holds (3^10 = 59049 entries for 10 of them); shared, 10 build about as fast as 5.
        let build = |opens: usize| {
            let mut src = String::from(
                "namespace Op\ntheorem a : True := trivial\ntheorem b : True := trivial\nend Op\n",
            );
            for _ in 0..opens {
                src.push_str("open Op (a b)\n");
            }
            for i in 0..60 {
                src.push_str(&format!("theorem t{i} : True := a\n"));
            }
            src.push_str("theorem target : True := b\n");
            let split = split_lean_source(&src, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, "target")
                .unwrap()
                .unwrap();
            let started = Instant::now();
            let cone = build_decl_cone(&src, &split.shards[idx]);
            let elapsed = started.elapsed();
            assert!(
                cone.source.contains("theorem b : True := trivial") && !cone.source.contains("t0"),
                "{}",
                cone.source
            );
            elapsed
        };
        let few = build(5);
        let more = build(10);
        assert!(
            more < few * 20 + std::time::Duration::from_millis(200),
            "5 opens: {few:?}, 10 opens: {more:?}"
        );
    }

    #[test]
    fn test_cone_separate_opens_stay_bounded() {
        // Each `open N` may also open `M.N` for an earlier `open M`, so with namespaces from
        // imports unknown, k separate `open`s of names the file declares nothing in could
        // give 2^k - 1 namespaces. Only a namespace of the file's declarations can matter, so
        // the target has one per `open`. Ten tell the two apart and build fast either way.
        let mut src = String::from("namespace Op\ntheorem helper : True := trivial\nend Op\n");
        let mut expected: Vec<String> = vec!["Op.".to_string()];
        for i in 0..10 {
            src.push_str(&format!("open N{i}\n"));
            expected.push(format!("N{i}."));
        }
        src.push_str("open Op\ntheorem target : True := helper\n");
        let split = split_lean_source(&src, &[]);
        let idx = splitter::find_decl_shard_index(&split.shards, "target")
            .unwrap()
            .unwrap();
        let cone = build_decl_cone(&src, &split.shards[idx]);
        assert!(
            cone.source.contains("theorem helper : True := trivial"),
            "{}",
            cone.source
        );
        let mut opened: Vec<String> = cone
            .dropped
            .prefixes
            .into_iter()
            .filter(|prefix| !prefix.is_empty())
            .collect();
        opened.sort();
        expected.sort();
        assert_eq!(opened, expected);
    }

    #[test]
    fn test_cone_namespace_makers_tried_are_bounded() {
        // Twenty `open List`s, and twenty declarations in `List`, each of which brings a sorry'd
        // `simp` lemma: the namespace gets its few tries, not one per `open` or per maker. A
        // maker whose own dependencies hold a `sorry` is not tried at all.
        let target = "theorem target : True := trivial\n";
        let mut poisoned = String::new();
        let mut dirty = String::new();
        for i in 0..20 {
            poisoned.push_str(&format!(
                "def List.len{i} {{α : Type}} (l : List α) : Nat := l.length\n@[simp] theorem List.len{i}_nil {{α : Type}} : List.len{i} ([] : List α) = 0 := sorry\n"
            ));
            dirty.push_str(&format!(
                "def List.bad{i} : Nat := sorry\ndef List.uses{i} : Nat := List.bad{i}\n"
            ));
        }
        let opens = "open List\n".repeat(20);
        for (body, trials) in [(poisoned, CONE_NAMESPACE_MAKER_TRIALS), (dirty, 0)] {
            let src = format!("{body}{opens}{target}");
            let split = split_lean_source(&src, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, "target")
                .unwrap()
                .unwrap();
            let cone = build_decl_cone(&src, &split.shards[idx]);
            assert!(!cone.source.contains("sorry"), "{}", cone.source);
            assert_eq!(cone.namespace_trials, trials);
        }
    }

    #[test]
    fn test_cone_reads_open_export_and_members() {
        let as_written = |name: &str| vec![splitter::canonicalize_lean_name(name)];
        let scope = ConeScope::default();
        let namespace = |prefix: &str, hiding: &[&str]| ConeOpen::Namespace {
            prefix: prefix.to_string(),
            hiding: hiding.iter().map(|h| h.to_string()).collect(),
        };
        let alias = |name: &str, id: &str| ConeOpen::Alias {
            name: name.to_string(),
            namespaces: vec!["Op".to_string()],
            id: id.to_string(),
            scope: ConeScope::default(),
        };
        // An `open` already in force adds nothing; one that hides a name, or an alias, does.
        let mut opens = vec![(0, namespace("Op.", &[]))];
        cone_add_opens(
            &mut opens,
            vec![
                namespace("Op.", &[]),
                namespace("Op.", &["ux"]),
                alias("ux", "ux"),
                alias("ux", "ux"),
            ],
            1,
        );
        assert_eq!(
            opens,
            vec![
                (0, namespace("Op.", &[])),
                (1, namespace("Op.", &["ux"])),
                (1, alias("ux", "ux")),
                (1, alias("ux", "ux")),
            ]
        );
        assert_eq!(
            cone_parse_open("scoped Classical", &scope, as_written),
            Some(vec![])
        );
        assert_eq!(
            cone_parse_open("Op Nat in", &scope, as_written),
            Some(vec![namespace("Op.", &[]), namespace("Nat.", &[])])
        );
        // Names are read in their canonical form, as references are.
        assert_eq!(
            cone_parse_open("Op hiding ux «a b»", &scope, as_written),
            Some(vec![namespace("Op.", &["ux", "a b"])])
        );
        assert_eq!(
            cone_parse_open("Op renaming ux → vx, wx -> «y z»", &scope, as_written),
            Some(vec![alias("vx", "ux"), alias("y z", "wx")])
        );
        assert_eq!(
            cone_parse_open("Op («a)b» ux)", &scope, as_written),
            Some(vec![alias("a)b", "a)b"), alias("ux", "ux")])
        );
        // A `renaming` it cannot read makes the cone the whole file.
        for unreadable in [
            "Op renaming ux",
            "Op renaming ux → vx,",
            "Op renaming ux → 1",
        ] {
            assert_eq!(
                cone_parse_open(unreadable, &scope, as_written),
                None,
                "{unreadable}"
            );
        }
        let src = "namespace Op\ntheorem ux : True := trivial\nend Op\ntheorem other : True := trivial\nopen Op renaming ux → 1\ntheorem target : True := trivial\n";
        let split = split_lean_source(src, &[]);
        let idx = splitter::find_decl_shard_index(&split.shards, "target")
            .unwrap()
            .unwrap();
        assert_eq!(build_decl_cone(src, &split.shards[idx]).source, src);
        assert_eq!(
            cone_parse_open("_root_.Op", &scope, |name| vec![name.to_string()]),
            Some(vec![namespace("_root_.Op.", &[])])
        );

        let export = cone_parse_export("Op («a b» «a)b» ux)", scope.clone(), &[], as_written);
        assert!(export.read_all);
        assert_eq!(export.namespaces, ["Op"]);
        let ids: Vec<&str> = export.entries.iter().map(|(_, id)| id.as_str()).collect();
        assert_eq!(ids, ["a b", "a)b", "ux"]);
        for unread in [
            "Op ()",
            "Op (ux",
            "Op (ux) extra",
            "Op (ux 1)",
            "Op ux",
            "(ux)",
        ] {
            let export = cone_parse_export(unread, scope.clone(), &[], as_written);
            assert!(!export.read_all, "{unread}");
        }

        // The constructors, fields and parent projections; the generated names are checked
        // below.
        const GENERATED: &[&str] = &[
            "rec",
            "casesOn",
            "recOn",
            "noConfusion",
            "noConfusionType",
            "ctorIdx",
            "below",
            "brecOn",
        ];
        let members = |kw: &str, text: &str| -> Vec<(String, bool)> {
            cone_decl_members(kw, text)
                .into_iter()
                .filter(|(name, _)| !GENERATED.contains(&name.as_str()) && !name.contains('.'))
                .collect()
        };
        let owned = |list: &[(&str, bool)]| -> Vec<(String, bool)> {
            list.iter().map(|&(n, p)| (n.to_string(), p)).collect()
        };
        assert_eq!(
            members(
                "inductive",
                "inductive Col | red | blue (h : a ∣ b ∨ c) deriving Repr"
            ),
            owned(&[("red", false), ("blue", false)])
        );
        assert_eq!(
            members(
                "inductive",
                "inductive T (α : Type) : Type where\n  | protected a : T α\n  | @[simp] b (x : {n // n > 0}) : T α"
            ),
            owned(&[("a", true), ("b", false)])
        );
        assert_eq!(
            members("class", "class inductive D | x | y"),
            owned(&[("x", false), ("y", false)])
        );
        assert_eq!(
            members(
                "structure",
                "structure S (α : Type) extends P α, Foo.Q : Type where\n  build ::\n  x y : Nat\n  (z : α) {w : Bool}\n  protected v : Nat := by\n    exact 0\n  deriving Repr"
            ),
            owned(&[
                ("toP", false),
                ("toQ", false),
                ("build", false),
                ("x", false),
                ("y", false),
                ("z", false),
                ("w", false),
                ("v", true),
            ])
        );
        assert_eq!(
            members("class", "class C where val : True"),
            owned(&[("mk", false), ("val", false)])
        );
        assert_eq!(members("structure", "structure E"), owned(&[("mk", false)]));
        assert!(members("theorem", "theorem t : True := trivial").is_empty());
        // Fields deeper than a `deriving` clause, after the deprecated `:=`, and after a line of
        // modifiers alone; `name : P` names a parent projection, and `(P Nat)` is `toP`.
        for (kw, text, expected) in [
            (
                "structure",
                "structure E where\n    v : Nat\n    w : Nat\n  deriving Repr",
                &[("mk", false), ("v", false), ("w", false)][..],
            ),
            (
                "class",
                "class F :=\n  val : True",
                &[("mk", false), ("val", false)],
            ),
            (
                "structure",
                "structure G := (x : Nat)",
                &[("mk", false), ("x", false)],
            ),
            (
                "structure",
                "structure H where\n  protected\n  val : True\n  w : Nat",
                &[("mk", false), ("val", true), ("w", false)],
            ),
            (
                "structure",
                "structure H where\n  protected\n    val : True\n  w : Nat",
                &[("mk", false), ("val", true), ("w", false)],
            ),
            (
                "structure",
                "structure Q extends myProj : P Nat, (R Nat), Foo.S where\n  x : Nat",
                &[
                    ("myProj", false),
                    ("toR", false),
                    ("toS", false),
                    ("mk", false),
                    ("x", false),
                ],
            ),
            (
                "structure",
                "structure Q : Type extends P where",
                &[("toP", false), ("mk", false)],
            ),
        ] {
            assert_eq!(members(kw, text), owned(expected), "{text}");
        }
        // `rec` and `casesOn` are not `protected`; the other generated names are, or are read as
        // such; each constructor has its own, unless the type is declared in `Prop`.
        let all = cone_decl_members("inductive", "inductive T | a | b (n : Nat)");
        for (name, protected) in [
            ("rec", false),
            ("casesOn", false),
            ("recOn", true),
            ("noConfusion", true),
            ("noConfusionType", true),
            ("ctorIdx", true),
            ("a.sizeOf_spec", false),
            ("b.inj", false),
            ("b.injEq", false),
            ("b.noConfusion", false),
        ] {
            assert!(
                all.contains(&(name.to_string(), protected)),
                "{name}: {all:?}"
            );
        }
        let all = cone_decl_members("class", "class C where\n  val : Nat");
        assert!(all.contains(&("casesOn".to_string(), false)), "{all:?}");
        assert!(all.contains(&("mk.injEq".to_string(), false)), "{all:?}");
        for (kw, text) in [
            ("class", "class C : Prop where\n  val : True"),
            ("inductive", "inductive D : Prop\n  | x\n  | y"),
        ] {
            let all = cone_decl_members(kw, text);
            assert!(all.contains(&("rec".to_string(), false)), "{all:?}");
            assert!(!all.iter().any(|(n, _)| n.contains('.')), "{all:?}");
        }
    }

    #[test]
    fn test_cone_names_resolve_like_lean() {
        // 0 `Op.ux` (protected), 1 `ux`, 2 `Outer.ux`, 3 `Op.vx`, 4 `A.b`, 5 `Op.A.b`, 6 `Op.A`.
        let owned = ["Op.ux", "ux", "Outer.ux", "Op.vx", "A.b", "Op.A.b", "Op.A"];
        let mut by_name: HashMap<String, Vec<usize>> = HashMap::new();
        for (idx, name) in owned.iter().enumerate() {
            by_name.entry(name.to_string()).or_default().push(idx);
        }
        let mut protected = vec![Vec::new(); owned.len()];
        protected[0].push("Op.ux".to_string());
        let mut lookup = ConeNames {
            by_name: &by_name,
            tops: (0..owned.len()).collect(),
            protected,
            aliases: HashMap::new(),
        };
        // `export Op (ux)` in `Outer.Inner` at position 6.
        lookup
            .aliases
            .entry("Outer.Inner.ux".to_string())
            .or_default()
            .push((0, "Op.ux".to_string(), 6));
        let in_scope = |namespace: &str, opens: Vec<ConeOpen>| ConeScope {
            at: 9,
            prefixes: cone_scope_prefixes(namespace, &[]),
            opens: Rc::new(opens),
        };
        let indices = |found: Vec<(usize, String)>| -> Vec<usize> {
            found.into_iter().map(|(i, _)| i).collect()
        };
        let inner = in_scope("Outer.Inner", Vec::new());
        // The alias of the protected `Op.ux` is skipped by `ux`, not by `Inner.ux`.
        assert_eq!(indices(lookup.resolve(&inner, 10, "ux")), [2]);
        assert_eq!(indices(lookup.resolve(&inner, 10, "Inner.ux")), [0]);
        // Before the `export`, there is no alias.
        assert_eq!(
            indices(lookup.resolve(&inner, 6, "Inner.ux")),
            Vec::<usize>::new()
        );
        let opened = |hiding: &[&str]| {
            vec![ConeOpen::Namespace {
                prefix: "Op.".to_string(),
                hiding: hiding.iter().map(|h| h.to_string()).collect(),
            }]
        };
        // At the root, `open Op` merges with the root `ux` but skips the protected `Op.ux`;
        // `vx` comes only from the `open`; `hiding` drops it; a root dotted name is final.
        let root = in_scope("", opened(&[]));
        assert_eq!(indices(lookup.resolve(&root, 10, "ux")), [1]);
        assert_eq!(indices(lookup.resolve(&root, 10, "vx")), [3]);
        assert_eq!(
            indices(lookup.resolve(&in_scope("", opened(&["vx"])), 10, "vx")),
            Vec::<usize>::new()
        );
        assert_eq!(indices(lookup.resolve(&root, 10, "A.b")), [4]);
        assert_eq!(indices(lookup.resolve(&root, 10, "_root_.Op.A.b")), [5]);
        // `open Op renaming vx → wx` and `open Op (A)`: `wx` and `A.b` through them.
        let renamed = in_scope(
            "",
            vec![ConeOpen::Alias {
                name: "wx".to_string(),
                namespaces: vec!["Op".to_string()],
                id: "vx".to_string(),
                scope: in_scope("", Vec::new()),
            }],
        );
        assert_eq!(indices(lookup.resolve(&renamed, 10, "wx")), [3]);
        assert_eq!(
            indices(lookup.resolve(&renamed, 10, "vx")),
            Vec::<usize>::new()
        );
        // `open Op (A)` makes `A.b` name `Op.A.b` (the root `A.b` is final where it exists).
        let explicit = in_scope(
            "Inner",
            vec![ConeOpen::Alias {
                name: "A".to_string(),
                namespaces: vec!["Op".to_string()],
                id: "A".to_string(),
                scope: in_scope("", Vec::new()),
            }],
        );
        let mut without_root = lookup.by_name.clone();
        without_root.remove("A.b");
        let lookup = ConeNames {
            by_name: &without_root,
            ..lookup
        };
        assert_eq!(indices(lookup.resolve(&explicit, 10, "A.b")), [5]);
        // Every name the alias is a prefix of, component by component: `open Op (S)` and
        // `open Op renaming S → R` make `S.A.bar` and `R.A.bar` name `Op.S.A.bar`, not `S.A`
        // with a field.
        let owned = ["Op.S", "Op.S.A.bar", "S.A", "Op.SA.bar"];
        let mut by_name: HashMap<String, Vec<usize>> = HashMap::new();
        for (idx, name) in owned.iter().enumerate() {
            by_name.entry(name.to_string()).or_default().push(idx);
        }
        let lookup = ConeNames {
            by_name: &by_name,
            tops: vec![0; owned.len()],
            protected: vec![Vec::new(); owned.len()],
            aliases: HashMap::new(),
        };
        for name in ["S", "R"] {
            let aliased = in_scope(
                "",
                vec![ConeOpen::Alias {
                    name: name.to_string(),
                    namespaces: vec!["Op".to_string()],
                    id: "S".to_string(),
                    scope: in_scope("", Vec::new()),
                }],
            );
            assert_eq!(
                indices(lookup.resolve(&aliased, 10, &format!("{name}.A.bar"))),
                [1]
            );
            assert_eq!(indices(lookup.resolve(&aliased, 10, name)), [0]);
            // A prefix of the components, not of the text: `SA.bar` is not under `S`.
            assert_eq!(
                indices(lookup.resolve(&aliased, 10, &format!("{name}A.bar"))),
                Vec::<usize>::new()
            );
        }
    }

    #[test]
    fn test_cone_dropped_names_in_unknown_identifier_errors() {
        let dropped_with = |names: &[(&str, bool)], prefixes: &[&str]| ConeDropped {
            names: names.iter().map(|&(n, p)| (n.to_string(), p)).collect(),
            prefixes: prefixes.iter().map(|p| p.to_string()).collect(),
        };
        let dropped = dropped_with(
            &[
                ("ChC.Nat.succ_add", false),
                ("ChA.Nat.add", false),
                ("helper", false),
            ],
            &["ChC.Nat.", "ChC.", "ChA.Nat.", "ChA.", ""],
        );
        let names = |err: &str| cone_dropped_names_in_error(err, &dropped);
        assert_eq!(
            names("NsRepro/Anon.lean:18:21: error: Unknown identifier `succ_add`\n[TurboLean.KernelGate] declaration `ChC.Nat.add_zero` transitively depends on disallowed axiom `sorryAx`"),
            ["ChC.Nat.succ_add"]
        );
        assert_eq!(
            names("Shard.lean:9:44: error(lean.unknownIdentifier): Unknown identifier `add`"),
            ["ChA.Nat.add"]
        );
        assert_eq!(names("unknown identifier 'helper'"), ["helper"]);
        // An unknown namespace names the first dropped declarations in it.
        let makers = dropped_with(
            &[
                ("Col.a", false),
                ("Colx.b", false),
                ("Col.c", false),
                ("Col.d.e", false),
                ("Col.f", false),
            ],
            &[""],
        );
        assert_eq!(
            cone_dropped_names_in_error("error: unknown namespace 'Col'", &makers),
            ["Col.a", "Col.c", "Col.d.e"]
        );
        assert_eq!(
            names("unknown constant `ChC.Nat.succ_add`\nUnknown identifier `Nat.add`"),
            ["ChC.Nat.succ_add", "ChA.Nat.add"]
        );
        for err in [
            "Unknown identifier `missing_name`",
            "Unknown identifier `dd`",
            "Unknown identifier `succ`",
            "Tactic `rfl` failed: The left-hand side\n  zero + zero\nis not definitionally equal to the right-hand side",
        ] {
            assert!(names(err).is_empty(), "{err}");
        }
        assert!(
            cone_dropped_failure_note("Unknown identifier `missing_name`", &dropped).is_empty()
        );
        assert!(
            cone_dropped_failure_note("Unknown identifier `succ_add`", &dropped)
                .starts_with("Shard reconstruction dropped `ChC.Nat.succ_add`")
        );
        assert!(names("Unknown identifier `_root_.succ_add`").is_empty());
        // A dropped declaration counts only under a lookup prefix of the kept declarations:
        // `add_comm` at the root cannot reach `MyNat.add_comm`, and an atomic name skips a
        // `protected` declaration in a namespace as Lean does.
        let error = "Unknown identifier `add_comm`";
        let unreachable = dropped_with(&[("MyNat.add_comm", false)], &[""]);
        assert!(cone_dropped_names_in_error(error, &unreachable).is_empty());
        let reachable = dropped_with(&[("MyNat.add_comm", false)], &["MyNat.", ""]);
        assert_eq!(
            cone_dropped_names_in_error(error, &reachable),
            ["MyNat.add_comm"]
        );
        let protected = dropped_with(&[("Good.helper", true)], &["Good.", ""]);
        assert!(cone_dropped_names_in_error("Unknown identifier `helper`", &protected).is_empty());
        assert_eq!(
            cone_dropped_names_in_error("Unknown identifier `Good.helper`", &protected),
            ["Good.helper"]
        );
        // The same through the cone builder: the note names `N.other` for an error inside
        // `namespace N`, and nothing for a root `add_comm` beside a dropped `MyNat.add_comm`.
        for (src, decl, error, expected) in [
            (
                "namespace N\ntheorem other : True := trivial\ntheorem good : True := trivial\nend N\n",
                "N.good",
                "Unknown identifier `other`",
                &["N.other"][..],
            ),
            (
                "theorem MyNat.add_comm (a b : Nat) : a + b = b + a := Nat.add_comm a b\n\ntheorem good (a b : Nat) : a + b = b + a := add_comm a b\n",
                "good",
                "Unknown identifier `add_comm`",
                &[][..],
            ),
            // An `open`ed namespace is a lookup prefix; a name it hides is kept, as the `open`
            // names it.
            (
                "namespace Op\ntheorem ux : True := trivial\nend Op\nopen Op\ntheorem good : True := trivial\n",
                "good",
                "Unknown identifier `ux`",
                &["Op.ux"][..],
            ),
            (
                "namespace Op\ntheorem ux : True := trivial\ntheorem vx : True := trivial\nend Op\nopen Op hiding vx\ntheorem good : True := trivial\n",
                "good",
                "Unknown identifier `vx`",
                &[][..],
            ),
            (
                "namespace Op\ntheorem ux : True := trivial\ntheorem vx : True := trivial\nend Op\nopen Op hiding vx\ntheorem good : True := trivial\n",
                "good",
                "Unknown identifier `ux`",
                &["Op.ux"][..],
            ),
        ] {
            let split = split_lean_source(src, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, decl)
                .unwrap()
                .unwrap();
            let cone = build_decl_cone(src, &split.shards[idx]);
            assert_eq!(
                cone_dropped_names_in_error(error, &cone.dropped),
                expected,
                "{decl}"
            );
        }
    }
}

#[cfg(test)]
pub(crate) fn compute_fission_store_key(
    toolchain: &str,
    prefix_env_hash: &str,
    sub_shard_key: &str,
) -> String {
    compute_fission_store_key_with_args(toolchain, prefix_env_hash, sub_shard_key, &[])
}

pub(crate) fn compute_fission_store_key_with_args(
    toolchain: &str,
    prefix_env_hash: &str,
    sub_shard_key: &str,
    lean_args: &[String],
) -> String {
    let allowed = splitter::allowed_axioms();
    let mut base = if allowed.len() > splitter::STANDARD_AXIOMS.len() {
        let ax_hash = blake3::hash(allowed.join(",").as_bytes()).to_hex();
        format!(
            "fission-v8:{}:{}:{}:{}:{}:ax:{}",
            crate::zygote::ZYGOTE_SCANNER_VERSION,
            crate::zygote::ZYGOTE_REPLAY_VERSION,
            toolchain,
            prefix_env_hash,
            sub_shard_key,
            &ax_hash.as_str()[..24]
        )
    } else {
        format!(
            "fission-v8:{}:{}:{}:{}:{}",
            crate::zygote::ZYGOTE_SCANNER_VERSION,
            crate::zygote::ZYGOTE_REPLAY_VERSION,
            toolchain,
            prefix_env_hash,
            sub_shard_key
        )
    };
    if let Some(opts_digest) = crate::module_builder::effective_lean_args_digest(lean_args) {
        base.push_str(":opts:");
        base.push_str(&opts_digest);
    }
    base
}

fn subshard_receipt_provenance_ok(store: &TurboStore, blob_hash: &str) -> bool {
    let Some(bytes) = store.read_verified_blob(blob_hash) else {
        return false;
    };
    let Ok(val) = serde_json::from_slice::<serde_json::Value>(&bytes) else {
        return false;
    };
    let version = |field: &str| val[field].as_u64().and_then(|v| u32::try_from(v).ok());
    crate::zygote::verifier_provenance_ok(
        version("scanner_version").unwrap_or(0),
        version("replay_version").unwrap_or(0),
    )
}

pub(super) fn store_has_provenanced_subshard(store: &TurboStore, key: &str) -> bool {
    store
        .batch_get_theorem_shards_readonly(std::slice::from_ref(&key.to_string()), "trusted")
        .ok()
        .and_then(|m| m.get(key).cloned())
        .is_some_and(|bh| subshard_receipt_provenance_ok(store, &bh))
}

pub(super) fn extract_decl_source_from_file(
    active_src: &str,
    shard: &splitter::TheoremShard,
) -> String {
    let extracted = splitter::extract_shard_orig_decl(active_src, shard);
    if !extracted.is_empty() {
        return extracted;
    }
    if !shard.signature_text.is_empty() && !shard.proof_text.is_empty() {
        return format!("{} := {}", shard.signature_text, shard.proof_text);
    }
    String::new()
}

pub(super) fn target_hygiene_violations(
    split: &splitter::SplitResult,
    shard: &splitter::TheoremShard,
    allow_sorry: bool,
) -> Vec<String> {
    let on_shard_lines = |item: &String| {
        item.strip_prefix('L')
            .and_then(|r| r.split_once(": "))
            .and_then(|(ln, _)| ln.parse::<usize>().ok())
            .is_some_and(|ln| shard.start_line <= ln && ln <= shard.end_line)
    };
    let mut items: Vec<String> = if allow_sorry {
        split.hygiene.disallowed_items_modulo_sorry()
    } else {
        split.hygiene.disallowed_items()
    };
    items.retain(on_shard_lines);
    if items.is_empty() {
        let text = format!("{}\n{}", shard.signature_text, shard.proof_text);
        let fresh = splitter::audit_hygiene(&splitter::strip_lean_comments(&text));
        items = if allow_sorry {
            fresh.disallowed_items_modulo_sorry()
        } else {
            fresh.disallowed_items()
        };
    }
    items
}

pub(super) fn shard_text_contains_sorry_or_admit(shard: &splitter::TheoremShard) -> bool {
    let text = format!("{}\n{}", shard.signature_text, shard.proof_text);
    let rep = splitter::audit_hygiene(&splitter::strip_lean_comments(&text));
    rep.has_sorry
}

#[derive(Clone)]
struct ConeTopSpan<'a> {
    start_line: usize,
    end_line: usize,
    orig_text: &'a str,
    clean_text: &'a str,
}

fn cone_is_letter_like(c: char) -> bool {
    let v = c as u32;
    (0x03b1..=0x03c9).contains(&v)
        || (0x0391..=0x03a9).contains(&v)
        || (0x03ca..=0x03fb).contains(&v)
        || (0x1f00..=0x1ffe).contains(&v)
        || (0x2100..=0x214f).contains(&v)
        || (0x1d400..=0x1d7ff).contains(&v)
        || (0x00c0..=0x00ff).contains(&v) && v != 0x00d7 && v != 0x00f7
        || (0x0100..=0x017f).contains(&v)
}

fn cone_is_subscript_alnum(c: char) -> bool {
    let v = c as u32;
    (0x2080..=0x2089).contains(&v)
        || (0x2090..=0x209c).contains(&v)
        || (0x1d62..=0x1d6a).contains(&v)
        || v == 0x2c7c
}

fn cone_is_id_first(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_' || cone_is_letter_like(c)
}

fn cone_is_id_rest(c: char) -> bool {
    c.is_ascii_alphanumeric()
        || matches!(c, '_' | '\'' | '!' | '?')
        || cone_is_letter_like(c)
        || cone_is_subscript_alnum(c)
}

fn cone_take_leading_ident(s: &str) -> Option<(&str, &str)> {
    let mut pos = 0usize;
    let mut last_valid_end = 0usize;
    while pos < s.len() {
        let seg_end = if let Some(gend) = splitter::scan_lean_guillemet_ident_end(s, pos) {
            gend
        } else {
            let mut chars = s[pos..].char_indices();
            let (_, c0) = chars.next()?;
            if !cone_is_id_first(c0) {
                break;
            }
            let mut end_rel = c0.len_utf8();
            for (rel, ch) in chars {
                if cone_is_id_rest(ch) {
                    end_rel = rel + ch.len_utf8();
                } else {
                    break;
                }
            }
            pos + end_rel
        };
        if seg_end == pos {
            break;
        }
        last_valid_end = seg_end;
        if s.as_bytes().get(seg_end) == Some(&b'.') {
            pos = seg_end + 1;
        } else {
            break;
        }
    }
    (last_valid_end > 0).then(|| (&s[..last_valid_end], &s[last_valid_end..]))
}

fn cone_is_top_level_cmd_start(trimmed: &str) -> bool {
    const STARTERS: &[&str] = &[
        "module",
        "import ",
        "public import ",
        "public section",
        "namespace",
        "section",
        "noncomputable section",
        "meta section",
        "end",
        "open ",
        "variable ",
        "variables ",
        "universe ",
        "universes ",
        "set_option ",
        "attribute ",
        "export ",
        "include ",
        "omit ",
        "@[",
        "private ",
        "protected ",
        "noncomputable ",
        "scoped ",
        "local ",
        "unsafe ",
        "partial ",
        "nonrec ",
        "public ",
        "meta ",
        "theorem ",
        "lemma ",
        "def ",
        "abbrev ",
        "instance ",
        "inductive ",
        "coinductive ",
        "structure ",
        "class ",
        "axiom ",
        "opaque ",
        "constant ",
        "example ",
        "alias ",
        "assert_not_exists ",
        "assert_not_imported",
        "library_note ",
        "add_decl_doc ",
        "grind_pattern ",
        "initialize_simps_projections ",
        "compile_inductive%",
        "declare_aesop_rule_sets",
        "register_simp_attr",
        "simproc",
        "dsimproc",
        "builtin_simproc",
        "builtin_dsimproc",
        "mutual",
        "deriving ",
        "#check",
        "#eval",
        "#print",
        "#guard_msgs",
        "#guard_panic",
        "#guard",
        "#info_trees",
        "#time",
        "#with_exporting",
        "#exit",
        "#where",
        "#version",
        "#recall",
        "#show_deprecated_modules",
        "#import_path",
        "#discr_tree_key",
        "#discr_tree_simp_key",
        "#reduce",
        "#synth",
        "run_cmd",
        "initialize ",
        "builtin_initialize ",
        "syntax ",
        "macro ",
        "macro_rules",
        "elab ",
        "elab_rules",
        "notation ",
        "infix",
        "prefix",
        "postfix",
    ];
    STARTERS.iter().any(|s| trimmed.starts_with(s))
        || matches!(
            trimmed.trim_end(),
            "private"
                | "protected"
                | "noncomputable"
                | "scoped"
                | "local"
                | "unsafe"
                | "partial"
                | "nonrec"
                | "public"
                | "meta"
                | "module"
        )
}

fn cone_starts_command(clean: &str, keyword: &str) -> bool {
    let after = splitter::strip_decl_prefixes(clean);
    after == keyword
        || after
            .strip_prefix(keyword)
            .is_some_and(|rest| rest.starts_with(char::is_whitespace))
}

fn cone_has_unbalanced_delimiters(clean_chunk: &str) -> bool {
    let bytes = clean_chunk.as_bytes();
    let (mut paren, mut bracket, mut brace, mut strict_brace) = (0i32, 0i32, 0i32, 0i32);
    let mut i = 0usize;
    while i < bytes.len() {
        if let Some(end) = splitter::scan_lean_norm_literal_end(clean_chunk, i) {
            i = end;
            continue;
        }
        if bytes[i..].starts_with("⦃".as_bytes()) {
            strict_brace += 1;
            i += "⦃".len();
            continue;
        }
        if bytes[i..].starts_with("⦄".as_bytes()) {
            strict_brace = (strict_brace - 1).max(0);
            i += "⦄".len();
            continue;
        }
        match bytes[i] {
            b'(' => paren += 1,
            b')' => paren = (paren - 1).max(0),
            b'[' => bracket += 1,
            b']' => bracket = (bracket - 1).max(0),
            b'{' => brace += 1,
            b'}' => brace = (brace - 1).max(0),
            _ => {}
        }
        i += 1;
    }
    paren > 0 || bracket > 0 || brace > 0 || strict_brace > 0
}

/// A chunk that cannot stand as a command of its own: unbalanced, only modifiers, or only
/// `... in` prefixes (`open B in`, `set_option o v in`), which belong to the command after
/// them, so the cone keeps or drops them with it.
fn cone_is_incomplete_prefix_only(orig_chunk: &str, clean_chunk: &str) -> bool {
    let trimmed = clean_chunk.trim();
    if trimmed.is_empty() {
        return !orig_chunk.trim_start().starts_with("/-!");
    }
    cone_has_unbalanced_delimiters(trimmed)
        || splitter::strip_decl_prefixes(trimmed).is_empty()
        || splitter::strip_leading_in_command_prefixes(trimmed)
            .trim()
            .is_empty()
}

fn cone_segment_commands<'a>(
    src: &'a str,
    clean: &'a str,
    base_line: usize,
    track_scopes: bool,
    max_indent: Option<usize>,
) -> Vec<ConeTopSpan<'a>> {
    if src.is_empty() || src.len() != clean.len() {
        return Vec::new();
    }
    let masked_code = splitter::mask_lean_lexemes(src, true);
    let bytes = src.as_bytes();
    let total_len = bytes.len();
    let mut spans = Vec::new();
    let mut cur_start_line = base_line;
    let mut cur_byte_start = 0usize;
    let mut cur_byte_end = 0usize;
    let mut cur_cmd_indent: Option<usize> = None;
    let mut mutual_depth = 0usize;
    let mut scope_depth = 0usize;
    let mut pos = 0usize;
    let mut line_idx = 0usize;

    while pos < total_len {
        let line_start = pos;
        let mut line_end = pos;
        while line_end < total_len && bytes[line_end] != b'\n' {
            line_end += 1;
        }
        let next_pos = (line_end + 1).min(total_len);
        let line_end_no_cr =
            line_end - usize::from(line_end > line_start && bytes[line_end - 1] == b'\r');
        let line_num = base_line + line_idx;
        let masked_line = &masked_code[line_start..line_end_no_cr];
        let clean_line = &clean[line_start..line_end_no_cr];
        let orig_line = &src[line_start..line_end_no_cr];
        let has_code = !masked_line.trim().is_empty();
        let trimmed_orig = orig_line.trim_start();
        let starts_doc = trimmed_orig.starts_with("/--") || trimmed_orig.starts_with("/-!");

        if !has_code && !starts_doc {
            cur_byte_end = line_end_no_cr;
            pos = next_pos;
            line_idx += 1;
            continue;
        }

        let indent = if has_code {
            masked_line.len() - masked_line.trim_start().len()
        } else {
            orig_line.len() - trimmed_orig.len()
        };
        let trimmed = clean_line.trim_start();
        let at_cmd_indent = match max_indent {
            Some(mi) => indent <= mi,
            None => cur_cmd_indent.is_none_or(|base| indent <= base),
        };

        // `mutual` may follow `... in` prefixes on its line (`open Ns in mutual`), as the
        // splitter's `is_mutual_line_start` reads it.
        let opens_mutual = cone_starts_command(
            splitter::strip_leading_in_command_prefixes(trimmed),
            "mutual",
        );
        if track_scopes && mutual_depth > 0 {
            if at_cmd_indent {
                if opens_mutual {
                    mutual_depth += 1;
                } else if cone_starts_command(trimmed, "end") {
                    mutual_depth -= 1;
                }
            }
            cur_byte_end = line_end_no_cr;
            pos = next_pos;
            line_idx += 1;
            continue;
        }

        let prev_orig = &src[cur_byte_start..cur_byte_end];
        let prev_clean = &clean[cur_byte_start..cur_byte_end];
        let prev_trimmed = prev_clean.trim();
        let prev_is_scope_hdr = track_scopes
            && (splitter::is_section_header_line(splitter::strip_decl_prefixes(prev_trimmed))
                || cone_starts_command(prev_trimmed, "namespace")
                || cone_starts_command(prev_trimmed, "end"));
        let can_start = at_cmd_indent || (scope_depth > 0 && prev_is_scope_hdr);

        if line_idx > 0
            && can_start
            && ((starts_doc
                && (indent == 0 || (scope_depth > 0 && at_cmd_indent) || max_indent.is_some()))
                || (!trimmed.is_empty() && cone_is_top_level_cmd_start(trimmed)))
            && !cone_is_incomplete_prefix_only(prev_orig, prev_clean)
        {
            spans.push(ConeTopSpan {
                start_line: cur_start_line,
                end_line: line_num - 1,
                orig_text: prev_orig,
                clean_text: prev_clean,
            });
            cur_start_line = line_num;
            cur_byte_start = line_start;
            cur_cmd_indent = None;
        }

        if !trimmed.is_empty() && cur_cmd_indent.is_none() {
            cur_cmd_indent = Some(indent);
        }

        if track_scopes && can_start {
            if splitter::is_section_header_line(splitter::strip_decl_prefixes(trimmed))
                || cone_starts_command(trimmed, "namespace")
            {
                scope_depth += 1;
            } else if cone_starts_command(trimmed, "end") && scope_depth > 0 {
                scope_depth -= 1;
            } else if opens_mutual {
                mutual_depth = 1;
            }
        }

        cur_byte_end = line_end_no_cr;
        pos = next_pos;
        line_idx += 1;
    }

    let final_end_line = base_line + line_idx.saturating_sub(1);
    if line_idx > 0 && final_end_line >= cur_start_line {
        spans.push(ConeTopSpan {
            start_line: cur_start_line,
            end_line: final_end_line,
            orig_text: &src[cur_byte_start..cur_byte_end],
            clean_text: &clean[cur_byte_start..cur_byte_end],
        });
    }
    spans
}

/// A `mutual` block's header (through the `mutual` line, with any `... in` prefixes before
/// it, as in `open Ns in mutual ... end`), its commands, and its `end` line.
fn cone_split_mutual_subspans<'a>(
    span: &ConeTopSpan<'a>,
) -> Option<(&'a str, Vec<ConeTopSpan<'a>>, &'a str)> {
    let orig = span.orig_text;
    let clean = span.clean_text;
    if orig.len() != clean.len() {
        return None;
    }
    let after_prefixes = splitter::strip_leading_in_command_prefixes(clean);
    if !cone_starts_command(after_prefixes, "mutual") {
        return None;
    }
    let mutual_at = clean.len() - after_prefixes.len();
    let first_nl = mutual_at + orig[mutual_at..].find('\n')?;
    let trimmed_end_len = clean.trim_end().len();
    if trimmed_end_len <= first_nl {
        return None;
    }
    let last_nl = clean[..trimmed_end_len].rfind('\n')?;
    if last_nl <= first_nl {
        return None;
    }
    let last_line_clean = clean[last_nl + 1..trimmed_end_len].trim();
    if !cone_starts_command(last_line_clean, "end") {
        return None;
    }
    let header_orig = &orig[..first_nl];
    let footer_orig = &orig[last_nl + 1..];
    let body_orig = &orig[first_nl + 1..last_nl];
    let body_clean = &clean[first_nl + 1..last_nl];
    if body_clean.trim().is_empty() {
        return None;
    }
    let min_indent = body_orig
        .lines()
        .zip(body_clean.lines())
        .filter(|(_, lc)| cone_is_top_level_cmd_start(lc.trim_start()))
        .map(|(lo, lc)| {
            lo.bytes()
                .take_while(|&b| b == b' ' || b == b'\t')
                .count()
                .min(lc.len() - lc.trim_start().len())
        })
        .min()?;
    // The body starts on the line after the header, which spans more than one line when
    // `... in` prefixes stand on lines of their own.
    let inner = cone_segment_commands(
        body_orig,
        body_clean,
        span.start_line + header_orig.matches('\n').count() + 1,
        false,
        Some(min_indent),
    );
    if inner.is_empty() {
        return None;
    }
    Some((header_orig, inner, footer_orig))
}

fn cone_unwrap_parens(mut text: &str) -> &str {
    text = text.trim();
    while let Some(inner) = text.strip_prefix('(') {
        let Some((body, tail)) = cone_split_top_level(inner, &[")"]) else {
            break;
        };
        if !tail.trim().is_empty() {
            break;
        }
        text = body.trim();
    }
    text
}

fn cone_application_parts(result: &str) -> Vec<(usize, usize)> {
    let mut start = 0;
    let mut depth = 0usize;
    let mut parts = Vec::new();
    for (offset, ch) in result.char_indices() {
        match ch {
            '(' | '[' | '{' | '⦃' => depth += 1,
            ')' | ']' | '}' | '⦄' => depth = depth.saturating_sub(1),
            _ => {}
        }
        if depth == 0 && ch.is_whitespace() {
            if start < offset {
                parts.push((start, offset));
            }
            start = offset + ch.len_utf8();
        }
    }
    if start < result.len() {
        parts.push((start, result.len()));
    }
    parts
}

fn cone_match_trigger(mut result: &str, simp: bool, instance: bool, head_only: bool) -> &str {
    loop {
        result = cone_unwrap_parens(result);
        if result.starts_with('∀')
            || cone_take_leading_ident(result).is_some_and(|(id, _)| id == "forall")
        {
            if let Some((_, tail)) = cone_split_top_level(result, &[","]) {
                result = tail;
                continue;
            }
        }
        if let Some((_, tail)) = cone_split_top_level(result, &["→", "->"]) {
            result = tail;
            continue;
        }
        break;
    }
    if simp {
        if cone_split_top_level(result, &["∧", "/\\"]).is_some() {
            return "";
        }
        if let Some((lhs, _)) = cone_split_top_level(result, &["=", "↔"]) {
            return lhs;
        }
    }
    if instance {
        let parts = cone_application_parts(result);
        if let Some(&(start, end)) = parts.first() {
            let head = &result[start..end];
            let head_base = head.strip_prefix("_root_.").unwrap_or(head);
            let head_base = head_base
                .split_once(".{")
                .map(|(b, _)| b)
                .unwrap_or(head_base);
            if head_only
                || matches!(
                    head_base,
                    "MonadStateOf"
                        | "MonadReaderOf"
                        | "MonadWithReaderOf"
                        | "MonadExceptOf"
                        | "MonadError"
                        | "MonadControl"
                        | "MonadControlT"
                        | "MonadLift"
                        | "MonadLiftT"
                        | "MonadFunctor"
                        | "MonadFunctorT"
                        | "Membership"
                        | "GetElem"
                        | "GetElem?"
                        | "Coe"
                        | "CoeTC"
                        | "CoeHead"
                        | "CoeFun"
                        | "CoeSort"
                        | "CoeOut"
                        | "CoeDep"
                        | "CoeTail"
                        | "CoeHTCT"
                        | "HasSubset"
                        | "HasSSubset"
                        | "HAdd"
                        | "HSub"
                        | "HMul"
                        | "HDiv"
                        | "HMod"
                        | "HPow"
                        | "HAppend"
                        | "HAnd"
                        | "HOr"
                        | "HXor"
                        | "HShiftLeft"
                        | "HShiftRight"
                )
            {
                return head.split_once(".{").map(|(b, _)| b).unwrap_or(head);
            }
        }
        if parts.len() >= 3 {
            return &result[..parts[1].1];
        }
    }
    result
}

fn cone_parameterized_alias(
    text: &str,
    kw: &str,
    name: &str,
    result: &str,
    has_type: bool,
) -> bool {
    let rest = splitter::strip_decl_prefixes(text);
    let after = rest.strip_prefix(kw).unwrap_or(rest).trim_start();
    let mut after = after.strip_prefix(name).unwrap_or("").trim_start();
    if let Some(universes) = after.strip_prefix(".{") {
        after = cone_split_top_level(universes, &["}"])
            .map(|(_, tail)| tail.trim_start())
            .unwrap_or("");
    }
    after.starts_with(['(', '[', '{', '⦃'])
        || (has_type && cone_split_top_level(result, &["→", "->"]).is_some())
        || cone_split_top_level(rest, &[":="]).is_some_and(|(_, body)| {
            let body = cone_unwrap_parens(body);
            body.starts_with(['λ', '∀'])
                || cone_take_leading_ident(body).is_some_and(|(id, _)| id == "fun")
        })
}

fn cone_classify_decl(clean_cmd: &str) -> Option<(&'static str, String)> {
    const KWS: &[&str] = &[
        "theorem",
        "lemma",
        "def",
        "abbrev",
        "structure",
        "class",
        "inductive",
        "coinductive",
        "instance",
        "axiom",
        "opaque",
        "constant",
        "example",
        "simproc_decl",
        "dsimproc_decl",
        "simproc",
        "dsimproc",
        "builtin_simproc",
        "builtin_dsimproc",
        "initialize",
        "builtin_initialize",
        "deriving",
    ];
    let rest = splitter::strip_decl_prefixes(clean_cmd);
    for &kw in KWS {
        if let Some(mut after) = rest.strip_prefix(kw) {
            if after.is_empty() || after.starts_with(char::is_whitespace) || after.starts_with('[')
            {
                after = after.trim_start();
                // `class inductive C` names `C`.
                if kw == "class" {
                    if let Some(("inductive", tail)) = cone_take_leading_ident(after) {
                        after = tail.trim_start();
                    }
                }
                if kw == "instance" && after.starts_with('(') {
                    if let Some((group, tail)) = cone_split_top_level(&after[1..], &[")"]) {
                        if group
                            .trim_start()
                            .strip_prefix("priority")
                            .is_some_and(|rest| {
                                rest.starts_with(char::is_whitespace) || rest.starts_with(":=")
                            })
                        {
                            after = tail.trim_start();
                        }
                    }
                }
                let anonymous_instance = kw == "instance"
                    && (after.starts_with(['[', '(', '{', '⦃'])
                        || after.starts_with("#[")
                        || after.starts_with("where"));
                if after.starts_with('[') {
                    if let Some(close_idx) = after.find(']') {
                        after = after[close_idx + 1..].trim_start();
                    }
                }
                let name = if matches!(kw, "example" | "deriving")
                    || anonymous_instance
                    || (matches!(kw, "initialize" | "builtin_initialize") && !after.contains(':'))
                {
                    String::new()
                } else {
                    cone_take_leading_ident(after)
                        .map(|(n, _)| n.to_string())
                        .unwrap_or_default()
                };
                return Some((kw, name));
            }
        }
    }
    None
}

/// Lean elaborates `theorem A.B.f` as `namespace A.B theorem f end A.B`
/// (`expandDeclNamespace?` in `Lean/Elab/Declaration.lean`), so short names inside it resolve
/// in `<current>.A.B` first. Returns those added namespace components: none for an atomic name,
/// a `_root_` name, or a command Lean does not expand this way.
fn cone_decl_implicit_namespace(clean_cmd: &str) -> Vec<String> {
    let Some((kw, raw_name)) = cone_classify_decl(clean_cmd) else {
        return Vec::new();
    };
    if !matches!(
        kw,
        "theorem"
            | "lemma"
            | "def"
            | "abbrev"
            | "structure"
            | "class"
            | "inductive"
            | "instance"
            | "axiom"
            | "opaque"
    ) {
        return Vec::new();
    }
    let mut components: Vec<String> = splitter::split_lean_name_components(&raw_name)
        .into_iter()
        .map(splitter::canonical_lean_name_component)
        .collect();
    if components.first().is_some_and(|c| c == "_root_") {
        return Vec::new();
    }
    components.pop();
    components
}

/// The namespace Lean adds around a `mutual` block: the common prefix of its declarations'
/// namespaces when every one of them is expanded (`expandMutualNamespace`), else none. The
/// block's other commands (`set_option`, `open`, `variable`) are its preamble, which Lean
/// moves out of the block first (`expandMutualPreamble`), so they do not count.
fn cone_mutual_implicit_namespace<'s, 'a: 's>(
    subs: impl IntoIterator<Item = &'s ConeTopSpan<'a>>,
) -> Vec<String> {
    let mut common: Option<Vec<String>> = None;
    for sub in subs
        .into_iter()
        .filter(|sub| cone_classify_decl(sub.clean_text).is_some())
    {
        let namespace = cone_decl_implicit_namespace(sub.clean_text);
        if namespace.is_empty() {
            return Vec::new();
        }
        common = Some(match common {
            None => namespace,
            Some(prev) => prev
                .into_iter()
                .zip(namespace)
                .take_while(|(a, b)| a == b)
                .map(|(a, _)| a)
                .collect(),
        });
    }
    common.unwrap_or_default()
}

fn cone_extract_ident_tokens(clean_text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut seen = HashSet::new();
    let mut pending = vec![clean_text];
    while let Some(text) = pending.pop() {
        let bytes = text.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            if let Some(end) = splitter::scan_lean_interpolated_string_end(text, i) {
                let mut j = i + 1;
                while j < end {
                    match bytes[j] {
                        b'\\' => {
                            j += 1;
                            if j < end {
                                j += text[j..].chars().next().unwrap().len_utf8();
                            }
                        }
                        b'{' => {
                            let start = j + 1;
                            j = start;
                            let mut depth = 1usize;
                            while j < end && depth > 0 {
                                if let Some(span) = splitter::skip_lean_lexeme(text, j) {
                                    j = span.end;
                                    continue;
                                }
                                match bytes[j] {
                                    b'{' => depth += 1,
                                    b'}' => depth -= 1,
                                    _ => {}
                                }
                                if depth > 0 {
                                    j += text[j..].chars().next().unwrap().len_utf8();
                                }
                            }
                            pending.push(&text[start..j]);
                            j = (j + 1).min(end);
                        }
                        _ => j += text[j..].chars().next().unwrap().len_utf8(),
                    }
                }
                i = end;
                continue;
            }
            if let Some(span) = splitter::skip_lean_lexeme(text, i) {
                if span.is_comment || span.is_literal {
                    i = span.end;
                    continue;
                }
            }
            if bytes[i..].starts_with(b".{") {
                i += 2;
                let mut depth = 1usize;
                while i < bytes.len() && depth > 0 {
                    if let Some(span) = splitter::skip_lean_lexeme(text, i) {
                        if span.is_comment || span.is_literal {
                            i = span.end;
                            continue;
                        }
                    }
                    match bytes[i] {
                        b'{' => depth += 1,
                        b'}' => depth -= 1,
                        _ => {}
                    }
                    i += text[i..].chars().next().unwrap().len_utf8();
                }
                continue;
            }
            if let Some((qual_tok, _)) = cone_take_leading_ident(&text[i..]) {
                let mut name = qual_tok;
                loop {
                    let canon = splitter::canonicalize_lean_name(name);
                    if !canon.is_empty() && seen.insert(canon.clone()) {
                        out.push(canon);
                    }
                    let Some((prefix, _)) = name.rsplit_once('.') else {
                        break;
                    };
                    if prefix.contains('«') && !prefix.contains('»') {
                        break;
                    }
                    name = prefix;
                }
                i += qual_tok.len();
                continue;
            }
            i += text[i..].chars().next().unwrap().len_utf8();
        }
    }
    out
}

fn cone_split_top_level<'a>(text: &'a str, separators: &[&str]) -> Option<(&'a str, &'a str)> {
    let mut depth = 0usize;
    let mut at = 0;
    while at < text.len() {
        if let Some(span) = splitter::skip_lean_lexeme(text, at) {
            at = span.end;
            continue;
        }
        let tail = &text[at..];
        if depth == 0 {
            if let Some(separator) = separators.iter().find(|&&separator| {
                tail.starts_with(separator)
                    && (separator != ":" || !tail.starts_with(":="))
                    && (separator != "="
                        || (!tail.starts_with("==")
                            && !tail.starts_with("=>")
                            && !text[..at].ends_with([':', '=', '!', '<', '>'])))
                    && (!separator.starts_with(char::is_alphabetic)
                        || cone_take_leading_ident(tail).is_some_and(|(name, _)| name == separator))
            }) {
                return Some((&text[..at], &text[at + separator.len()..]));
            }
        }
        if let Some((name, _)) = cone_take_leading_ident(tail) {
            at += name.len();
            continue;
        }
        let ch = tail.chars().next().unwrap();
        match ch {
            '(' | '[' | '{' | '⦃' => depth += 1,
            ')' | ']' | '}' | '⦄' => depth = depth.saturating_sub(1),
            _ => {}
        }
        at += ch.len_utf8();
    }
    None
}

fn cone_command_header(text: &str) -> &str {
    cone_split_top_level(text, &[":=", "=>", "where", "|"])
        .map(|(header, _)| header)
        .unwrap_or(text)
}

/// The first word of a command, after any `open ... in` or `set_option ... in` prefixes.
fn cone_command_word(text: &str) -> &str {
    splitter::strip_leading_in_command_prefixes(text)
        .split(char::is_whitespace)
        .next()
        .unwrap_or("")
}

/// A command that only reports on the environment (`#check`, `#print`, ...), also behind
/// `open ... in`: no declaration depends on it, so the cone leaves it out instead of keeping
/// what it names. `#eval` can change the environment, so it is not one.
fn cone_query_command(text: &str) -> bool {
    matches!(
        cone_command_word(text),
        "#check" | "#check_failure" | "#print" | "#reduce" | "#synth"
    )
}

/// The names a declaration references, and the names it binds as locals.
fn cone_dependency_tokens(text: &str) -> (Vec<String>, Vec<String>) {
    let masked = splitter::mask_lean_lexemes(text, true);
    let mut tokens = Vec::new();
    let mut pos = 0;
    let mut depth = 0usize;
    while pos < masked.len() {
        let tail = &masked[pos..];
        let token = if let Some((name, _)) = cone_take_leading_ident(tail) {
            name
        } else if tail.starts_with(":=") || tail.starts_with("=>") {
            &tail[..2]
        } else {
            &tail[..tail.chars().next().unwrap().len_utf8()]
        };
        if !token.trim().is_empty() {
            tokens.push((token, pos, pos + token.len(), depth));
        }
        match token {
            "(" | "[" | "{" | "⦃" => depth += 1,
            ")" | "]" | "}" | "⦄" => depth = depth.saturating_sub(1),
            _ => {}
        }
        pos += token.len();
    }
    let mut bindings: Vec<(&str, usize, usize, usize)> = Vec::new();
    let scope_end = |start: usize, depth: usize| {
        tokens
            .iter()
            .skip(start)
            .find(|(t, _, _, d)| *d <= depth && matches!(*t, ")" | "]" | "}" | "⦄" | ";"))
            .map(|t| t.1)
            .unwrap_or(text.len())
    };
    let signature_end = tokens
        .iter()
        .find(|t| t.3 == 0 && matches!(t.0, ":" | ":="))
        .map(|t| t.1)
        .unwrap_or(0);
    for (idx, &(token, start, _, d)) in tokens.iter().enumerate() {
        if matches!(token, "(" | "[" | "{" | "⦃") && d == 0 && start < signature_end {
            let Some(colon) = tokens
                .iter()
                .enumerate()
                .skip(idx + 1)
                .find(|(_, t)| t.3 <= d || t.0 == ":")
                .map(|(i, _)| i)
            else {
                continue;
            };
            if tokens[colon].0 != ":" {
                continue;
            }
            let Some(close) = tokens
                .iter()
                .enumerate()
                .skip(colon + 1)
                .find(|(_, t)| t.3 == d + 1 && matches!(t.0, ")" | "]" | "}" | "⦄"))
                .map(|(i, _)| i)
            else {
                continue;
            };
            for &(name, at, _, _) in &tokens[idx + 1..colon] {
                if cone_take_leading_ident(name).is_some_and(|(n, r)| n == name && r.is_empty()) {
                    bindings.push((name, at, tokens[close].2, text.len()));
                }
            }
        }
        if token == "fun" {
            let mut end = idx + 1;
            while end < tokens.len()
                && cone_take_leading_ident(tokens[end].0)
                    .is_some_and(|(n, r)| n == tokens[end].0 && r.is_empty())
            {
                end += 1;
            }
            if tokens.get(end).is_some_and(|t| t.0 == "=>") {
                let limit = scope_end(end + 1, d).min(
                    text[tokens[end].2..]
                        .find('\n')
                        .map(|n| tokens[end].2 + n)
                        .unwrap_or(text.len()),
                );
                for &(name, at, _, _) in &tokens[idx + 1..end] {
                    bindings.push((name, at, tokens[end].2, limit));
                }
            }
        }
        if matches!(token, "let" | "have") {
            let Some(&(name, at, _, _)) = tokens.get(idx + 1) else {
                continue;
            };
            if !cone_take_leading_ident(name).is_some_and(|(n, r)| n == name && r.is_empty()) {
                continue;
            }
            let Some(assign) = tokens
                .iter()
                .enumerate()
                .skip(idx + 2)
                .find(|(_, t)| t.3 <= d && matches!(t.0, ":=" | ";" | ")" | "]" | "}" | "⦄"))
                .filter(|(_, t)| t.0 == ":=")
                .map(|(i, _)| i)
            else {
                continue;
            };
            let rhs = tokens[assign].2;
            let semicolon = (tokens.get(assign + 1).is_none_or(|t| t.0 != "by"))
                .then(|| scope_end(assign + 1, d))
                .filter(|&end| text.as_bytes().get(end) == Some(&b';'));
            let column = start - text[..start].rfind('\n').map(|n| n + 1).unwrap_or(0);
            let newline = text[rhs..].match_indices('\n').find_map(|(offset, _)| {
                let after = rhs + offset + 1;
                let tail = &text[after..];
                let indent = tail.len() - tail.trim_start_matches([' ', '\t']).len();
                (!tail.trim().is_empty() && indent <= column).then_some(after)
            });
            if let Some(boundary) = semicolon.into_iter().chain(newline).min() {
                let limit = tokens
                    .iter()
                    .skip(assign + 1)
                    .find(|t| t.3 <= d && matches!(t.0, ")" | "]" | "}" | "⦄"))
                    .map(|t| t.1)
                    .unwrap_or(text.len())
                    .min(
                        text[boundary..]
                            .find('\n')
                            .map(|n| boundary + n)
                            .unwrap_or(text.len()),
                    );
                bindings.push((name, at, boundary, limit));
            }
        }
    }
    // The locals, for telling a local from a namespace at the head of a dotted reference: the
    // bindings above; the names a tactic or binder notation introduces (`intro x`,
    // `obtain ⟨x, y⟩ :=`, `∀ x,`, `| ctor x =>`), also on the lines after it; the names of
    // every binder group, Pi binders after the signature's `:` included; and `this`, which
    // `have :` binds without writing it. Reading too many names as locals only counts more
    // references as field notation.
    let is_atomic = |name: &str| {
        cone_take_leading_ident(name).is_some_and(|(n, r)| n == name && r.is_empty())
            && splitter::split_lean_name_components(name).len() == 1
    };
    let mut binders: Vec<String> = vec!["this".to_string()];
    let mut bind = |name: &str| {
        let name = splitter::canonicalize_lean_name(name);
        if !binders.contains(&name) {
            binders.push(name);
        }
    };
    for &(name, ..) in &bindings {
        bind(name);
    }
    // A group `(a b : T)`, `{a : T}`, `[inst : C]` or `⦃a : T⦄` anywhere, `{x // p}` and
    // `{x | p}`, and an unannotated binder group `(t)`, `{t}` or `⦃t⦄` of the signature, before
    // its `:` or `:=` and outside every bracket; an anonymous instance binder `[C α]` binds no
    // name, and `{a}` or `[a]` inside a term is a literal.
    for (idx, &(token, start, _, d)) in tokens.iter().enumerate() {
        if !matches!(token, "(" | "{" | "[" | "⦃") {
            continue;
        }
        let mut end = idx + 1;
        while tokens
            .get(end)
            .is_some_and(|t| t.3 == d + 1 && (t.0 == "_" || is_atomic(t.0)))
        {
            end += 1;
        }
        let Some(&(after, ..)) = tokens.get(end).filter(|_| end > idx + 1) else {
            continue;
        };
        let annotated = matches!(after, ":" | "|")
            || (after == "/" && tokens.get(end + 1).is_some_and(|t| t.0 == "/"));
        let unannotated = matches!(token, "(" | "{" | "⦃")
            && d == 0
            && matches!(after, ")" | "}" | "⦄")
            && start < signature_end;
        if annotated || unannotated {
            for &(name, ..) in &tokens[idx + 1..end] {
                if name != "_" {
                    bind(name);
                }
            }
        }
    }
    for (idx, &(token, start, _, _)) in tokens.iter().enumerate() {
        if !matches!(
            token,
            "intro"
                | "intros"
                | "rintro"
                | "obtain"
                | "rcases"
                | "with"
                | "ext"
                | "funext"
                | "rename_i"
                | "next"
                | "case"
                | "let"
                | "have"
                | "haveI"
                | "letI"
                | "replace"
                | "by_cases"
                | "by_contra"
                | "choose"
                | "set"
                | "generalize"
                | "wlog"
                | "suffices"
                | "rsuffices"
                | "cases"
                | "for"
                | "if"
                | "match"
                | "∀"
                | "∃"
                | "λ"
                | "fun"
                | "∑"
                | "∏"
                | "Σ"
                | "Π"
                | "∫"
                | "⨆"
                | "⨅"
                | "⋃"
                | "⋂"
                | "|"
        ) {
            continue;
        }
        // Binder notation reads the names of every group up to its `,`, `=>` or `↦`, over as
        // many lines as it takes, skipping each group's type (`fun (a b : T) ⟨c, d⟩ =>`).
        // `generalize h : e = x` binds after its `:` too. The other forms (`let ⟨a, b⟩ :=`,
        // `have h :`, `by_cases h :`, `intro a b`) stop at their first `:`, and at the end of
        // their line unless it ends right after the keyword (`obtain` on a line of its own) or
        // inside a group (`rintro ⟨a,` then `b⟩`). Reading too many names as locals only keeps
        // more declarations.
        // `if h : c then` and `match h : e with` bind `h`; `if c then` binds nothing.
        if matches!(token, "if" | "match") {
            if let [(name, ..), (":", ..), ..] = &tokens[idx + 1..] {
                if is_atomic(name) {
                    bind(name);
                }
            }
            continue;
        }
        let binder_notation = matches!(
            token,
            "∀" | "∃" | "λ" | "fun" | "∑" | "∏" | "Σ" | "Π" | "∫" | "⨆" | "⨅" | "⋃" | "⋂"
        );
        let whole_line = token == "generalize";
        let depth = tokens[idx].3;
        let mut angle = 0usize;
        let mut in_type = false;
        let mut prev_end = start + token.len();
        let mut on_line = false;
        for &(next, at, end, next_depth) in &tokens[idx + 1..] {
            let new_line = text[prev_end..at].contains('\n');
            if (new_line && !binder_notation && on_line && next_depth <= depth && angle == 0)
                || matches!(next, ":=" | "=>" | "↦" | ";" | "<;>")
                || (binder_notation && next == "," && next_depth == depth && angle == 0)
                || (!binder_notation && !whole_line && next == ":")
            {
                break;
            }
            on_line = true;
            prev_end = end;
            match next {
                "⟨" => angle += 1,
                "⟩" => angle = angle.saturating_sub(1),
                ":" => in_type = !whole_line,
                ")" | "]" | "}" | "⦄" => in_type = false,
                _ if !in_type && is_atomic(next) => bind(next),
                _ => {}
            }
        }
    }
    let mut filtered = text.as_bytes().to_vec();
    for (token, start, end, _) in tokens {
        if bindings.iter().any(|&(name, declaration, scope, limit)| {
            token == name && (start == declaration || (start >= scope && start < limit))
        }) {
            filtered[start..end].fill(b' ');
        }
    }
    (
        cone_extract_ident_tokens(std::str::from_utf8(&filtered).unwrap()),
        binders,
    )
}

/// Names written right after a `.` that does not join a qualified name: `.foo`, which Lean
/// resolves in the namespace of the expected type, and field access on a term that is not a
/// plain identifier, such as `(f x).foo` or `h.1.foo`.
fn cone_dot_field_names(text: &str) -> Vec<String> {
    let masked = splitter::mask_lean_lexemes(text, true);
    let mut fields = Vec::new();
    let mut pos = 0;
    while pos < masked.len() {
        let tail = &masked[pos..];
        let Some((name, _)) = cone_take_leading_ident(tail) else {
            pos += tail.chars().next().map_or(1, char::len_utf8);
            continue;
        };
        let before = &masked[..pos];
        if before.ends_with('.') && !before.ends_with("..") {
            for component in splitter::split_lean_name_components(name) {
                let field = splitter::canonical_lean_name_component(component);
                if !fields.contains(&field) {
                    fields.push(field);
                }
            }
        }
        pos += name.len();
    }
    fields
}

/// How an `open` command changes name resolution (Lean's `OpenDecl`).
#[derive(Clone, Debug, PartialEq)]
enum ConeOpen {
    /// `open Ns` or `open Ns hiding a b`: `Ns.x` for each `x` that is not hidden.
    Namespace { prefix: String, hiding: Vec<String> },
    /// `open Ns (a)` or `open Ns renaming a → b`: the name `b` stands for the declaration that
    /// `Ns.a`, for each namespace `Ns` names, resolves to where the `open` is.
    Alias {
        name: String,
        namespaces: Vec<String>,
        id: String,
        scope: ConeScope,
    },
}

/// Where a command resolves names: its top-level position, its namespaces as lookup prefixes
/// (innermost first, each ending in `.`, then the root `""`), and the `open`s in scope, latest
/// first. The `open`s are shared, not copied: an alias's scope holds the `open`s before it, so
/// copies would grow with every `open Ns (a)` in the file.
#[derive(Clone, Debug, Default, PartialEq)]
struct ConeScope {
    at: usize,
    prefixes: Vec<String>,
    opens: Rc<Vec<ConeOpen>>,
}

/// The `open`s and `variable`s in force for one command with `... in` prefixes, which add to
/// those of its scope for that command alone.
struct PrefixScope {
    opens: Vec<(usize, ConeOpen)>,
    now: Rc<Vec<ConeOpen>>,
    variables: Vec<(usize, String)>,
    variable_deps: Vec<(usize, Vec<String>)>,
}

/// The declarations an `open` requires to exist, which Lean checks where the `open` is: the
/// names it hides, renames or opens explicitly, with the namespaces they are in.
fn cone_open_requires(open: &ConeOpen) -> Option<(Vec<String>, Vec<String>)> {
    match open {
        ConeOpen::Namespace { prefix, hiding } if !hiding.is_empty() => Some((
            vec![prefix.trim_end_matches('.').to_string()],
            hiding.clone(),
        )),
        ConeOpen::Alias { namespaces, id, .. } => Some((namespaces.clone(), vec![id.clone()])),
        ConeOpen::Namespace { .. } => None,
    }
}

/// Add the `open`s a command parsed to those in force, at `depth`. A namespace `open` that is
/// already in force adds nothing: the one there is at `depth` or outside it, so it lasts as
/// long, and repeating an `open` does not grow the list.
fn cone_add_opens(opens: &mut Vec<(usize, ConeOpen)>, parsed: Vec<ConeOpen>, depth: usize) {
    for open in parsed {
        if matches!(open, ConeOpen::Namespace { .. }) && opens.iter().any(|(_, held)| *held == open)
        {
            continue;
        }
        opens.push((depth, open));
    }
}

/// The binders of a `variable` command: the text after `variable`.
fn cone_variable_binders(command: &str) -> Option<&str> {
    command
        .strip_prefix("variable")
        .filter(|rest| rest.starts_with(|c: char| c.is_whitespace() || "({[⦃".contains(c)))
}

/// The lookup prefixes of `namespace` followed by the components Lean adds for a dotted
/// declaration name: innermost first, then the root.
fn cone_scope_prefixes(namespace: &str, implicit: &[String]) -> Vec<String> {
    let components: Vec<&str> = splitter::split_lean_name_components(namespace)
        .into_iter()
        .chain(implicit.iter().map(String::as_str))
        .collect();
    let mut prefixes: Vec<String> = (1..=components.len())
        .rev()
        .map(|len| format!("{}.", components[..len].join(".")))
        .collect();
    prefixes.push(String::new());
    prefixes
}

/// An `export` command: where it is, the namespaces it names, each alias it adds with the name
/// it exports, and whether every name in it was read.
struct ConeExport {
    scope: ConeScope,
    namespaces: Vec<String>,
    entries: Vec<(String, String)>,
    read_all: bool,
}

/// The file's declarations by name and their `export` aliases, resolved the way Lean resolves a
/// global name (`ResolveName.resolveGlobalName`).
struct ConeNames<'a> {
    by_name: &'a HashMap<String, Vec<usize>>,
    tops: Vec<usize>,
    protected: Vec<Vec<String>>,
    /// Alias name to each declaration (index and name) it stands for, with the `export`'s
    /// position.
    aliases: HashMap<String, Vec<(usize, String, usize)>>,
}

impl ConeNames<'_> {
    /// The declarations named `key` before top-level position `before`; with `skip_protected`,
    /// not a `protected` one (`resolveQualifiedName` on an atomic name).
    fn declared(&self, key: &str, before: usize, skip_protected: bool) -> Vec<(usize, String)> {
        self.by_name
            .get(key)
            .into_iter()
            .flatten()
            .copied()
            .filter(|&i| {
                self.tops[i] < before
                    && !(skip_protected && self.protected[i].iter().any(|n| n == key))
            })
            .map(|i| (i, key.to_string()))
            .collect()
    }

    /// What the alias `key` stands for before `before`; with `skip_protected`, not a `protected`
    /// declaration (`getAliases (skipProtected := true)`).
    fn aliased(&self, key: &str, before: usize, skip_protected: bool) -> Vec<(usize, String)> {
        self.aliases
            .get(key)
            .into_iter()
            .flatten()
            .filter(|(i, target, at)| {
                *at < before && !(skip_protected && self.protected[*i].iter().any(|n| n == target))
            })
            .map(|(i, target, _)| (*i, target.clone()))
            .collect()
    }

    fn qualified(&self, key: &str, before: usize, atomic: bool) -> Vec<(usize, String)> {
        let mut found = self.declared(key, before, atomic);
        found.extend(self.aliased(key, before, atomic));
        found
    }

    /// What `Ns.id` names where `scope` is, for each namespace `Ns` (`resolveNameUsingNamespaces`,
    /// which `export` and `open Ns (a)` use).
    fn in_namespaces(
        &self,
        namespaces: &[String],
        id: &str,
        scope: &ConeScope,
    ) -> Vec<(usize, String)> {
        namespaces
            .iter()
            .flat_map(|namespace| self.resolve(scope, scope.at, &format!("{namespace}.{id}")))
            .collect()
    }

    /// The declarations `dep` names in `scope`, among those before `before`. The innermost
    /// namespace with a match wins; then the root, which is final for a dotted name
    /// (`resolveExact`) and which Lean otherwise merges with the matches of the `open`s
    /// (`resolveOpenDecls`), so a name an `open` also supplies keeps both declarations and the
    /// shard reports the same ambiguity, or makes the same choice, as the file. An atomic name
    /// skips `protected` declarations, and aliases of them, in a namespace or an `open`.
    fn resolve(&self, scope: &ConeScope, before: usize, dep: &str) -> Vec<(usize, String)> {
        if let Some(rooted) = dep.strip_prefix("_root_.") {
            return self.declared(rooted, before, false);
        }
        let components = splitter::split_lean_name_components(dep);
        let atomic = components.len() == 1;
        for prefix in scope.prefixes.iter().filter(|prefix| !prefix.is_empty()) {
            let found = self.qualified(&format!("{prefix}{dep}"), before, atomic);
            if !found.is_empty() {
                return found;
            }
        }
        let mut found = self.declared(dep, before, false);
        if !found.is_empty() && !atomic {
            return found;
        }
        found.extend(self.aliased(dep, before, atomic));
        let canonical: Vec<String> = components
            .iter()
            .map(|c| splitter::canonical_lean_name_component(c))
            .collect();
        for open in scope.opens.iter() {
            match open {
                ConeOpen::Namespace { prefix, hiding } if !hiding.iter().any(|h| h == dep) => {
                    found.extend(self.qualified(&format!("{prefix}{dep}"), before, atomic));
                }
                ConeOpen::Alias {
                    name,
                    namespaces,
                    id,
                    scope: open_scope,
                } => {
                    // `open Ns (a)` makes `a` name what `Ns.a` names, and `a.x.y` name
                    // `<what a names>.x.y` (Lean's `replacePrefix` in `resolveOpenDecls`).
                    let alias: Vec<String> = splitter::split_lean_name_components(name)
                        .into_iter()
                        .map(splitter::canonical_lean_name_component)
                        .collect();
                    let exact = name == dep;
                    let prefix = !exact
                        && canonical.len() > alias.len()
                        && canonical[..alias.len()] == alias[..];
                    if !exact && !prefix {
                        continue;
                    }
                    for (i, target) in self.in_namespaces(namespaces, id, open_scope) {
                        if exact {
                            found.push((i, target));
                        } else {
                            let rest = canonical[alias.len()..].join(".");
                            found.extend(self.declared(&format!("{target}.{rest}"), before, false));
                        }
                    }
                }
                _ => {}
            }
        }
        found
    }
}

/// Read `export Ns (a b)` (the text after `export`) with Lean's lexer rules, so `«b c»` and
/// `«a)b»` are one name each. A list it cannot read, or an empty one, leaves `read_all` false,
/// which keeps the command and every declaration it names in the cone.
fn cone_parse_export(
    rest: &str,
    scope: ConeScope,
    stack: &[splitter::ScopeFrame],
    namespace_of: impl Fn(&str) -> Vec<String>,
) -> ConeExport {
    let mut export = ConeExport {
        scope,
        namespaces: Vec::new(),
        entries: Vec::new(),
        read_all: false,
    };
    let Some((namespace, tail)) =
        cone_take_leading_ident(rest.trim_start()).filter(|(name, _)| !name.is_empty())
    else {
        return export;
    };
    export.namespaces = namespace_of(namespace);
    let Some(mut ids) = tail.trim_start().strip_prefix('(') else {
        return export;
    };
    loop {
        ids = ids.trim_start();
        if let Some(after) = ids.strip_prefix(')') {
            export.read_all = after.trim().is_empty() && !export.entries.is_empty();
            return export;
        }
        let Some((id, next)) = cone_take_leading_ident(ids).filter(|(id, _)| !id.is_empty()) else {
            return export;
        };
        let id = splitter::canonicalize_lean_name(id);
        export
            .entries
            .push((splitter::qualified_decl_name(&id, stack), id));
        ids = next;
    }
}

/// The opens of an `open` command (the text after `open`) where `scope` is, with each namespace
/// resolved by `namespace_of`. `open scoped` opens no names. A form it cannot read opens every
/// namespace it names, which keeps more declarations in the cone; a `renaming` it cannot read
/// gives `None`, since it names a declaration under another name.
fn cone_parse_open(
    rest: &str,
    scope: &ConeScope,
    namespace_of: impl Fn(&str) -> Vec<String>,
) -> Option<Vec<ConeOpen>> {
    let ident = |word: &str| {
        cone_take_leading_ident(word.trim())
            .filter(|(name, tail)| !name.is_empty() && tail.is_empty())
            .map(|(name, _)| splitter::canonicalize_lean_name(name))
    };
    let mut words: Vec<&str> = Vec::new();
    let mut tail = rest;
    loop {
        tail = tail.trim_start();
        let Some(ch) = tail.chars().next() else {
            break;
        };
        let (word, next) = cone_take_leading_ident(tail)
            .filter(|(name, _)| !name.is_empty())
            .unwrap_or_else(|| tail.split_at(ch.len_utf8()));
        if word == "in" {
            break;
        }
        words.push(word);
        tail = next;
    }
    // The namespace a word names; `_root_.` is read by `namespace_of`, so the word goes as written.
    let opened = |word: &str, hiding: &[String]| -> Vec<ConeOpen> {
        namespace_of(word.trim())
            .into_iter()
            .map(|namespace| ConeOpen::Namespace {
                prefix: format!("{namespace}."),
                hiding: hiding.to_vec(),
            })
            .collect()
    };
    let namespaces = |words: &[&str]| -> Vec<ConeOpen> {
        words
            .iter()
            .filter(|word| ident(word).is_some())
            .flat_map(|word| opened(word, &[]))
            .collect()
    };
    let explicit = |ns: &str, name: String, id: String| ConeOpen::Alias {
        name,
        namespaces: namespace_of(ns.trim()),
        id,
        scope: scope.clone(),
    };
    Some(match words.as_slice() {
        ["scoped", ..] => Vec::new(),
        [ns, "hiding", hidden @ ..] if ident(ns).is_some() && !hidden.is_empty() => {
            match hidden
                .iter()
                .map(|word| ident(word))
                .collect::<Option<Vec<_>>>()
            {
                Some(hiding) => opened(ns, &hiding),
                None => namespaces(&words),
            }
        }
        [ns, "renaming", pairs @ ..] if ident(ns).is_some() => {
            let mut renamed = Vec::new();
            let mut pairs = pairs;
            loop {
                let (from, to, tail) = match pairs {
                    [from, "→", to, tail @ ..] => (from, to, tail),
                    [from, "-", ">", to, tail @ ..] => (from, to, tail),
                    _ => return None,
                };
                renamed.push(explicit(ns, ident(to)?, ident(from)?));
                match tail {
                    [] => break,
                    [",", more @ ..] => pairs = more,
                    _ => return None,
                }
            }
            renamed
        }
        [ns, "(", inner @ .., ")"] if ident(ns).is_some() && !inner.is_empty() => {
            match inner
                .iter()
                .map(|word| ident(word))
                .collect::<Option<Vec<_>>>()
            {
                Some(names) => names
                    .into_iter()
                    .map(|name| explicit(ns, name.clone(), name))
                    .collect(),
                None => namespaces(&words),
            }
        }
        _ => namespaces(&words),
    })
}

/// A member's modifiers, read the way a declaration's are: whether they include `protected`,
/// and the text after them.
fn cone_member_modifiers(text: &str) -> (bool, &str) {
    let rest = splitter::strip_decl_prefixes(text);
    let prefix = &text[..text.len() - rest.len()];
    (
        cone_extract_ident_tokens(prefix)
            .iter()
            .any(|t| t == "protected"),
        rest,
    )
}

/// A leading atomic (one-component) identifier, canonicalized, and the text after it.
fn cone_atomic_ident(text: &str) -> Option<(String, &str)> {
    cone_take_leading_ident(text)
        .filter(|(name, _)| splitter::split_lean_name_components(name).len() == 1)
        .map(|(name, rest)| (splitter::canonicalize_lean_name(name), rest))
}

/// The names an `inductive`, `structure` or `class` declares under its own name, each with
/// whether it is `protected`, as Lean 4.36 adds them: the constructors; the fields; the
/// projection of each parent in `extends` (`to<P>` after the parent's head constant, or the
/// name of `name : P`); `rec` and `casesOn`, which are not `protected`, and `recOn`,
/// `noConfusion`, `noConfusionType`, `ctorIdx`, `below` and `brecOn`, which are or are
/// read as such; and under each constructor `inj`, `injEq`, `noConfusion` and `sizeOf_spec`,
/// unless the type is declared in `Prop`. A name read as `protected` that is not, or one
/// Lean does not add, only makes an atomic reference keep more declarations or fail.
fn cone_decl_members(kw: &str, clean_text: &str) -> Vec<(String, bool)> {
    let Some(mut after) = splitter::strip_decl_prefixes(clean_text).strip_prefix(kw) else {
        return Vec::new();
    };
    after = after.trim_start();
    let mut inductive = matches!(kw, "inductive" | "coinductive");
    if kw == "class" {
        if let Some(("inductive", tail)) = cone_take_leading_ident(after) {
            after = tail.trim_start();
            inductive = true;
        }
    } else if !inductive && kw != "structure" {
        return Vec::new();
    }
    let Some((_, after_name)) = cone_take_leading_ident(after) else {
        return Vec::new();
    };
    // A `:` (not `:=`) at the top level followed by `Prop` declares the type in `Prop`.
    fn in_prop(header: &str) -> bool {
        let mut rest = header;
        while let Some((_, tail)) = cone_split_top_level(rest, &[":"]) {
            if cone_take_leading_ident(tail.trim_start()).is_some_and(|(word, _)| word == "Prop") {
                return true;
            }
            rest = tail;
        }
        false
    }
    let mut members = Vec::new();
    let mut ctors = Vec::new();
    let prop;
    if inductive {
        prop = in_prop(
            cone_split_top_level(after_name, &["|", "where"]).map_or(after_name, |(h, _)| h),
        );
        // Each `|` outside brackets starts a constructor.
        let bytes = after_name.as_bytes();
        let mut depth = 0usize;
        let mut at = 0;
        while at < after_name.len() {
            if let Some(span) = splitter::skip_lean_lexeme(after_name, at) {
                at = span.end;
                continue;
            }
            let ch = after_name[at..].chars().next().unwrap();
            match ch {
                '(' | '[' | '{' | '⦃' | '⟨' => depth += 1,
                ')' | ']' | '}' | '⦄' | '⟩' => depth = depth.saturating_sub(1),
                '|' if depth == 0
                    && !matches!(bytes.get(at + 1), Some(b'|' | b'>'))
                    && (at == 0 || bytes[at - 1] != b'|') =>
                {
                    let (protected, rest) = cone_member_modifiers(&after_name[at + 1..]);
                    if let Some((name, _)) = cone_atomic_ident(rest) {
                        ctors.push(name.clone());
                        members.push((name, protected));
                    }
                }
                _ => {}
            }
            at += ch.len_utf8();
        }
    } else {
        // The fields follow `where`, or the deprecated `:=`.
        let (header, body) =
            cone_split_top_level(after_name, &["where", ":="]).unwrap_or((after_name, ""));
        prop = in_prop(header);
        if let Some((_, mut parents)) = cone_split_top_level(header, &["extends"]) {
            loop {
                let (parent, rest) = cone_split_top_level(parents, &[","]).unwrap_or((parents, ""));
                let parent = parent.trim_start();
                // `name : P` names the projection; otherwise it is `to` and the last component
                // of the parent's head constant, before a `:` that gives the structure's type.
                let named = cone_atomic_ident(parent).filter(|(_, tail)| {
                    let tail = tail.trim_start();
                    tail.starts_with(':') && !tail.starts_with(":=")
                });
                if let Some((name, _)) = named {
                    members.push((name, false));
                } else {
                    let term = cone_split_top_level(parent, &[":"]).map_or(parent, |(t, _)| t);
                    let term = cone_unwrap_parens(term);
                    let term = term.strip_prefix('@').unwrap_or(term);
                    if let Some((name, _)) = cone_take_leading_ident(term) {
                        if let Some(last) = splitter::split_lean_name_components(name).last() {
                            let component = splitter::canonical_lean_name_component(last);
                            members.push((format!("to{component}"), false));
                        }
                    }
                }
                if rest.is_empty() {
                    break;
                }
                parents = rest;
            }
        }
        // An optional `ctor ::` first, then one field (or bracketed group of fields) per line
        // at the fields' indentation (a `deriving` clause aside); deeper lines continue a
        // field, and a line of modifiers alone (`protected`) applies to the field after it.
        let mut fields = body;
        let (ctor_protected, rest) = cone_member_modifiers(body);
        match cone_atomic_ident(rest).filter(|(_, tail)| tail.trim_start().starts_with("::")) {
            Some((ctor, tail)) => {
                ctors.push(ctor.clone());
                members.push((ctor, ctor_protected));
                fields = &tail.trim_start()[2..];
            }
            None => {
                ctors.push("mk".to_string());
                members.push(("mk".to_string(), false));
            }
        }
        cone_structure_fields(fields, &mut members);
    }
    // `rec` and `casesOn`, and the `protected` auxiliary names.
    members.push(("rec".to_string(), false));
    members.push(("casesOn".to_string(), false));
    for name in [
        "recOn",
        "noConfusion",
        "noConfusionType",
        "ctorIdx",
        "below",
        "brecOn",
    ] {
        members.push((name.to_string(), true));
    }
    if !prop {
        for ctor in &ctors {
            for name in ["inj", "injEq", "noConfusion", "sizeOf_spec"] {
                members.push((format!("{ctor}.{name}"), false));
            }
        }
    }
    members
}

/// The fields of a `structure` or `class` (the text after `where` and any `ctor ::`), each
/// with whether it is `protected`, added to `members`.
fn cone_structure_fields(fields: &str, members: &mut Vec<(String, bool)>) {
    let is_deriving = |line: &str| {
        cone_take_leading_ident(cone_member_modifiers(line).1)
            .is_some_and(|(word, _)| word == "deriving")
    };
    let mut lines: Vec<&str> = fields.split('\n').collect();
    let first = lines.remove(0);
    let indent = |line: &str| line.len() - line.trim_start().len();
    let field_indent = lines
        .iter()
        .filter(|line| !line.trim().is_empty() && !is_deriving(line))
        .map(|line| indent(line))
        .min();
    // `Some(protected)` after a line of modifiers alone.
    let mut carried: Option<bool> = None;
    for (index, item) in std::iter::once(first).chain(lines).enumerate() {
        if item.trim().is_empty()
            || !(index == 0 || carried.is_some() || Some(indent(item)) == field_indent)
        {
            continue;
        }
        let (protected, mut rest) = cone_member_modifiers(item);
        let protected = protected | carried.take().unwrap_or(false);
        if rest.trim().is_empty() {
            carried = Some(protected);
            continue;
        }
        if is_deriving(item) {
            continue;
        }
        loop {
            rest = rest.trim_start();
            let Some(open) = rest.chars().next().filter(|c| "([{⦃".contains(*c)) else {
                break;
            };
            let inner = &rest[open.len_utf8()..];
            let (group, after_group) =
                cone_split_top_level(inner, &[")", "]", "}", "⦄"]).unwrap_or((inner, ""));
            let names = cone_split_top_level(group, &[":"]).map_or(group, |(names, _)| names);
            let mut names = names.trim_start();
            while let Some((name, tail)) = cone_atomic_ident(names) {
                members.push((name, protected));
                names = tail.trim_start();
            }
            rest = after_group;
        }
        while let Some((name, tail)) = cone_atomic_ident(rest) {
            members.push((name, protected));
            rest = tail.trim_start();
        }
    }
}

fn recover_decl_source(src: String, file: &Path) -> Result<String> {
    if src.is_empty() || fs::metadata(file)?.len() > src.len() as u64 {
        return fs::read_to_string(file)
            .with_context(|| format!("Read declaration source {}", file.display()));
    }
    Ok(src)
}

/// Where each line of a cone source came from in the file. The cone keeps its spans next to
/// each other, so its bytes do not change when a dropped declaration changes length (the
/// zygote's verified-shard cache and prefix checkpoints are keyed on them), and a shard error
/// is moved back to its source line instead.
#[derive(Default)]
struct ConeLines {
    /// `(cone line, source line)` where each run of consecutive source lines starts.
    segments: Vec<(usize, usize)>,
    /// The last source line the cone copied.
    last_source_line: usize,
}

impl ConeLines {
    /// The source line of cone line `line` (both 1-based). A whole-file cone maps each line to
    /// itself; the scope closings after the last span map to the last span's end.
    fn source_line(&self, line: usize) -> usize {
        match self.segments.iter().rev().find(|&&(cone, _)| cone <= line) {
            Some(&(cone, source)) => (source + (line - cone)).min(self.last_source_line),
            None => line,
        }
    }
}

/// A cone source under construction, with the source line of each of its lines.
struct ConeWriter {
    out: String,
    line: usize,
    lines: ConeLines,
}

impl ConeWriter {
    fn new(capacity: usize) -> Self {
        ConeWriter {
            out: String::with_capacity(capacity),
            line: 1,
            lines: ConeLines::default(),
        }
    }

    /// Append the text of a kept span that starts on source line `start_line`, separated from
    /// the previous kept span (ending on `prev_end_line`, if any) as in the source: by a space
    /// when they share a line, else by one newline.
    fn push_span(&mut self, prev_end_line: Option<usize>, start_line: usize, text: &str) {
        match prev_end_line {
            Some(prev) if prev == start_line => self.out.push(' '),
            Some(_) => {
                self.out.push('\n');
                self.line += 1;
                self.lines.segments.push((self.line, start_line));
            }
            None => self.lines.segments.push((self.line, start_line)),
        }
        self.push_text(text);
        let end_line = start_line + text.matches('\n').count();
        self.lines.last_source_line = self.lines.last_source_line.max(end_line);
    }

    /// Append text that is not from the source, such as a scope closing.
    fn push_text(&mut self, text: &str) {
        self.out.push_str(text);
        self.line += text.matches('\n').count();
    }
}

/// Rewrite the cone positions in a shard's diagnostics to the source lines they came from:
/// each `<file>:<line>:<column>` that names the checked file (`file_display`), the zygote's
/// placeholder for it, or an audited shard module, and each `- line <n> [` hotspot entry.
fn cone_source_positions(text: &str, lines: &ConeLines, file_display: &str) -> String {
    if lines.segments.is_empty() {
        return text.to_string();
    }
    let names_cone = |path: &str| {
        path == file_display
            || path == "<zygote-decl>"
            || path == "<zygote-shard>"
            || path.rsplit('/').next().is_some_and(|name| {
                name.starts_with("TurboAuditedShard_") && name.ends_with(".lean")
            })
    };
    // The byte range of the line number after `from`, if it is one.
    let number = |from: usize| {
        let end = from
            + text
                .get(from..)?
                .bytes()
                .take_while(u8::is_ascii_digit)
                .count();
        (end > from).then_some((from, end))
    };
    let mut ranges: Vec<(usize, usize)> = Vec::new();
    for (colon, _) in text.match_indices(':') {
        let Some((start, end)) = number(colon + 1) else {
            continue;
        };
        if text.as_bytes().get(end) != Some(&b':') || number(end + 1).is_none() {
            continue;
        }
        let path_start = text[..colon]
            .rfind(|c: char| c.is_whitespace() || matches!(c, '`' | '\'' | '"' | '(' | '['))
            .map_or(0, |at| at + 1);
        if names_cone(&text[path_start..colon]) {
            ranges.push((start, end));
        }
    }
    for (at, marker) in text.match_indices("- line ") {
        if let Some((start, end)) = number(at + marker.len()) {
            if text[end..].starts_with(" [") {
                ranges.push((start, end));
            }
        }
    }
    ranges.sort_unstable();
    let mut out = String::with_capacity(text.len());
    let mut copied = 0;
    for (start, end) in ranges {
        let Ok(line) = text[start..end].parse::<usize>() else {
            continue;
        };
        if start < copied {
            continue;
        }
        out.push_str(&text[copied..start]);
        out.push_str(&lines.source_line(line).to_string());
        copied = end;
    }
    out.push_str(&text[copied..]);
    out
}

/// Zygote diagnostics, which name the cone `<zygote-decl>` or `<zygote-shard>`, at source lines
/// and with the file's name. The lines are mapped first: a file name with a space or a bracket in
/// it cannot be read back out of the message.
fn cone_zygote_errors(errors: &str, lines: &ConeLines, file_display: &str) -> String {
    cone_source_positions(errors, lines, file_display)
        .replace("<zygote-decl>", file_display)
        .replace("<zygote-shard>", file_display)
}

/// The diagnostics of a remote `check-shard` failure for the cone, at source lines. The server
/// returns them, at cone lines, in the `error` field of a JSON body that may follow a prefix
/// such as the HTTP status; only that decoded field is mapped. `None` when there is no such
/// field to read, so a caller never shows a cone line under the file's name.
fn cone_remote_error(text: &str, lines: &ConeLines, file_display: &str) -> Option<String> {
    let body: serde_json::Value = serde_json::from_str(&text[text.find('{')?..]).ok()?;
    let error = body.get("error")?.as_str()?;
    let mapped = cone_zygote_errors(error, lines, file_display);
    (mapped != error).then_some(mapped)
}

/// The field names a declaration's references may look up, each with the reference.
#[derive(Default)]
struct ConeFieldRefs {
    /// From a reference on a local or a term (`x.foo`, `(e).foo`, `.foo`), whose type may be
    /// imported: they may name any `X.foo`.
    any_owner: Vec<(String, String)>,
    /// From an unresolved field access on a constant (`c.foo` on the file's `c`): they may
    /// name any `X.foo` but one whose `X` the file declares and the cone leaves out, since the
    /// constant's type, imported or the file's, is in the cone.
    constant_owner: Vec<(String, String)>,
    /// From a dotted name whose first component the resolver cannot place (`A.b` on a
    /// namespace `A`, or on a local the binder reader missed): they may name only an `X.foo`
    /// whose `X` the file declares and the cone keeps.
    kept_owner: Vec<(String, String)>,
}

/// Keep in the cone (`needed`) every dropped declaration that field notation in it may name,
/// with what it depends on, until nothing changes (a kept declaration's own references count
/// too). Field notation reaches `X.foo` in the namespace of a term's type, a parent's or an
/// unfolding's, which no name in the cone points at; kept, the shard elaborates the reference as
/// the file does and the audit sees what it uses. `names[i]`, `tops[i]`, `refs[i]` and
/// `dependencies[i]` describe declaration `i`; a declaration after `max_top_idx`, or after every
/// reference to its field, is never kept. Returns each kept declaration with the reference.
fn cone_field_notation_targets(
    names: &[&[String]],
    tops: &[usize],
    refs: &[ConeFieldRefs],
    dependencies: &[Vec<usize>],
    name_to_nodes: &HashMap<String, Vec<usize>>,
    max_top_idx: usize,
    needed: &mut [bool],
) -> Vec<(usize, String)> {
    let mut kept = Vec::new();
    loop {
        // Field name to the last position that references it, and the first reference.
        let mut any_owner: HashMap<&str, (usize, &str)> = HashMap::new();
        let mut constant_owner: HashMap<&str, (usize, &str)> = HashMap::new();
        let mut kept_owner: HashMap<&str, (usize, &str)> = HashMap::new();
        for (idx, node_refs) in refs.iter().enumerate().filter(|&(idx, _)| needed[idx]) {
            for (map, entries) in [
                (&mut any_owner, &node_refs.any_owner),
                (&mut constant_owner, &node_refs.constant_owner),
                (&mut kept_owner, &node_refs.kept_owner),
            ] {
                for (field, reference) in entries {
                    let entry = map
                        .entry(field.as_str())
                        .or_insert((tops[idx], reference.as_str()));
                    entry.0 = entry.0.max(tops[idx]);
                }
            }
        }
        let added: Vec<(usize, String)> = (0..names.len())
            .filter(|&idx| !needed[idx] && tops[idx] <= max_top_idx)
            .filter_map(|idx| {
                let reference = names[idx].iter().find_map(|name| {
                    let components = splitter::split_lean_name_components(name);
                    let (&field, owner) = components.split_last()?;
                    if owner.is_empty() {
                        return None;
                    }
                    fn reaches<'r>(
                        map: &HashMap<&str, (usize, &'r str)>,
                        field: &str,
                        top: usize,
                    ) -> Option<&'r str> {
                        map.get(field)
                            .filter(|&&(last, _)| top <= last)
                            .map(|&(_, reference)| reference)
                    }
                    let owners = name_to_nodes.get(&owner.join("."));
                    let owner_kept = |owners: &Vec<usize>| owners.iter().any(|&i| needed[i]);
                    // A constant's type may be imported, or unfold to an imported one
                    // (`c : Id Nat` reaches `Id.succ_ne_zero`): only an owner the file
                    // declares and the cone leaves out is no type of a term in the cone.
                    reaches(&any_owner, field, tops[idx])
                        .or_else(|| {
                            reaches(&constant_owner, field, tops[idx])
                                .filter(|_| owners.is_none_or(owner_kept))
                        })
                        .or_else(|| {
                            reaches(&kept_owner, field, tops[idx])
                                .filter(|_| owners.is_some_and(owner_kept))
                        })
                })?;
                Some((idx, reference.to_string()))
            })
            .collect();
        if added.is_empty() {
            return kept;
        }
        let mut pending: Vec<usize> = added.iter().map(|&(idx, _)| idx).collect();
        while let Some(idx) = pending.pop() {
            if !needed[idx] {
                needed[idx] = true;
                pending.extend(dependencies[idx].iter().copied());
            }
        }
        kept.extend(added);
    }
}

/// The declarations a cone left out, and where the declarations it kept look names up.
#[derive(Default)]
struct ConeDropped {
    /// Each dropped declaration's name, and whether it is `protected`, which an atomic
    /// reference in a namespace or through an `open` skips.
    names: Vec<(String, bool)>,
    /// The lookup prefixes of every declaration the cone kept, as `resolve` tries them: its
    /// namespaces, the root (`""`) and the namespaces it `open`s.
    prefixes: Vec<String>,
}

/// How many of the declarations that make a namespace the cone tries, for an `open` of it, before
/// it keeps none.
const CONE_NAMESPACE_MAKER_TRIALS: usize = 4;

/// A declaration's cone source and the declarations it left out.
struct DeclCone {
    source: String,
    /// The source line of each cone line.
    lines: ConeLines,
    dropped: ConeDropped,
    /// The declarations the cone keeps for field notation, with the reference that may name
    /// each, for a failure's message.
    field_note: Option<String>,
    /// How many declarations the cone tried for `open`s of namespaces only declarations make.
    #[cfg(test)]
    namespace_trials: usize,
}

impl DeclCone {
    fn whole_file(src: &str) -> Self {
        DeclCone {
            source: src.to_string(),
            lines: ConeLines::default(),
            dropped: ConeDropped::default(),
            field_note: None,
            #[cfg(test)]
            namespace_trials: 0,
        }
    }
}

pub(super) fn audited_cone_source(src: &str, shard: &splitter::TheoremShard) -> Result<String> {
    audited_decl_cone(src, shard).map(|cone| cone.source)
}

fn audited_decl_cone(src: &str, shard: &splitter::TheoremShard) -> Result<DeclCone> {
    anyhow::ensure!(
        !splitter::audit_hygiene(&splitter::strip_lean_comments(src))
            .effective_has_checking_weakening(),
        "Soundness hygiene violation: checking weakening in declaration source"
    );
    let cone = build_decl_cone(src, shard);
    let hygiene = splitter::audit_hygiene(&splitter::strip_lean_comments(&cone.source));
    // Items read `L<cone line>: <what>`; report the source line.
    let at_source_line = |item: String| match item
        .strip_prefix('L')
        .and_then(|rest| rest.split_once(':'))
        .and_then(|(line, rest)| Some((line.parse::<usize>().ok()?, rest)))
    {
        Some((line, rest)) => format!("L{}:{rest}", cone.lines.source_line(line)),
        None => item,
    };
    anyhow::ensure!(
        hygiene.is_clean_or_deferred_to_kernel_gate(),
        "Soundness hygiene violation in declaration cone: {}{}",
        hygiene
            .disallowed_items()
            .into_iter()
            .map(at_source_line)
            .collect::<Vec<_>>()
            .join(", "),
        cone.field_note
            .as_deref()
            .map(|note| format!(" (the cone keeps {note})"))
            .unwrap_or_default()
    );
    Ok(cone)
}

#[cfg(test)]
fn build_cone_scoped_decl_audit_source(src: &str, shard: &splitter::TheoremShard) -> String {
    build_decl_cone(src, shard).source
}

/// Declarations the cone dropped that a failed shard's `Unknown identifier` or `Unknown
/// constant` error names: the reported name under a lookup prefix of a kept declaration, so
/// only a dropped declaration Lean could have reached from the shard counts. For an `unknown
/// namespace` error, the first few dropped declarations in that namespace, any of which would
/// have made it.
fn cone_dropped_names_in_error(err_text: &str, dropped: &ConeDropped) -> Vec<String> {
    const NAMESPACE_MAKERS_NAMED: usize = 3;
    let mut starts: Vec<(usize, bool)> = [
        ("nknown identifier ", false),
        ("nknown constant ", false),
        ("nknown namespace ", true),
    ]
    .iter()
    .flat_map(|&(marker, namespace)| {
        err_text
            .match_indices(marker)
            .map(move |(at, _)| (at + marker.len(), namespace))
    })
    .collect();
    starts.sort_unstable();
    let mut names: Vec<String> = Vec::new();
    for (start, namespace) in starts {
        let rest = &err_text[start..];
        let Some(quote) = rest.chars().next().filter(|c| matches!(c, '`' | '\'')) else {
            continue;
        };
        let Some(len) = rest[1..].find(quote) else {
            continue;
        };
        let reported = &rest[1..1 + len];
        let rooted = reported.strip_prefix("_root_.");
        let reported = splitter::canonicalize_lean_name(rooted.unwrap_or(reported));
        let atomic = splitter::split_lean_name_components(&reported).len() == 1;
        let root_only = [String::new()];
        let prefixes = if rooted.is_some() {
            &root_only[..]
        } else {
            &dropped.prefixes[..]
        };
        for prefix in prefixes {
            let key = format!("{prefix}{reported}");
            if namespace {
                let members = format!("{key}.");
                let makers = dropped
                    .names
                    .iter()
                    .filter(|(name, _)| name.starts_with(&members))
                    .take(NAMESPACE_MAKERS_NAMED);
                for (name, _) in makers {
                    if !names.contains(name) {
                        names.push(name.clone());
                    }
                }
                continue;
            }
            for (name, protected) in &dropped.names {
                if *name == key
                    && !(atomic && !prefix.is_empty() && *protected)
                    && !names.contains(name)
                {
                    names.push(name.clone());
                }
            }
        }
    }
    names
}

/// A first line for a shard failure on a declaration the cone dropped, so the failure does not
/// read as one of the proof.
fn cone_dropped_failure_note(err_text: &str, dropped: &ConeDropped) -> String {
    let names = cone_dropped_names_in_error(err_text, dropped);
    if names.is_empty() {
        return String::new();
    }
    format!(
        "Shard reconstruction dropped `{}`, which the error below names: if Lean accepts the original file, the failure comes from the shard turbo-lean built, not from the proof.\n",
        names.join("`, `")
    )
}

fn build_decl_cone(src: &str, shard: &splitter::TheoremShard) -> DeclCone {
    let clean = splitter::strip_lean_comments(src);
    if clean.len() != src.len() {
        return DeclCone::whole_file(src);
    }
    let mut normalized = String::with_capacity(clean.len());
    for (original, stripped) in src.split_inclusive('\n').zip(clean.split_inclusive('\n')) {
        let indent = original.len() - original.trim_start().len();
        let code_start = stripped.len() - stripped.trim_start().len();
        if !stripped.trim().is_empty() && code_start > indent {
            normalized.push_str(&stripped[..indent]);
            normalized.push_str(&stripped[code_start..]);
        } else {
            normalized.push_str(stripped);
        }
    }
    let spans = cone_segment_commands(&normalized, &normalized, 1, true, None);
    if spans.is_empty() {
        return DeclCone::whole_file(src);
    }

    struct DeclNode {
        top_idx: usize,
        sub_idx: Option<usize>,
        implicit_dependency: bool,
        triggers: Vec<String>,
        transparent_alias: bool,
        rhs_deps: Vec<String>,
        parameterized_alias: bool,
        result_type: String,
        result_type_deps: Vec<String>,
        simp: bool,
        instance: bool,
        default_instance: bool,
        out_param_class: bool,
        has_out_param: bool,
        class_attr: bool,
        has_explicit_type: bool,
        attachment: bool,
        runtime_attachment: bool,
        /// The declaration's names that are `protected`, which an atomic reference in a
        /// namespace or through an `open` skips.
        protected_names: Vec<String>,
        /// Where the declaration resolves names.
        scope: ConeScope,
        /// The names the declaration binds as locals, with the section's `variable`s.
        binders: Vec<String>,
        /// The declaration's own name first, then the names Lean adds under it
        /// (`cone_decl_members`).
        names: Vec<String>,
        /// Whether the audit of a cone rejects the command (a `sorry`, an axiom, ...).
        dirty: bool,
        deps: Vec<String>,
        /// What the `open`s in the command's `... in` prefixes require to exist (where, the
        /// namespaces, the names), which the cone keeps with the declaration.
        open_requires: Vec<(ConeScope, Vec<String>, Vec<String>)>,
        dot_fields: Vec<String>,
    }

    let mut nodes: Vec<DeclNode> = Vec::new();
    let mut mutual_map: HashMap<usize, (&str, Vec<ConeTopSpan<'_>>, &str)> = HashMap::new();
    let mut scope_stack: Vec<splitter::ScopeFrame> = Vec::new();
    let mut opens: Vec<(usize, ConeOpen)> = Vec::new();
    // `opens`, latest first, as every scope shares it; rebuilt only when `opens` changes.
    let mut opens_now: Rc<Vec<ConeOpen>> = Rc::default();
    let snapshot = |opens: &[(usize, ConeOpen)]| -> Rc<Vec<ConeOpen>> {
        Rc::new(opens.iter().rev().map(|(_, open)| open.clone()).collect())
    };
    let mut variables: Vec<(usize, String)> = Vec::new();
    let mut variable_deps: Vec<(usize, Vec<String>)> = Vec::new();
    // `export` commands by position: the namespaces it names, each alias name with the name it
    // exports, and whether every name in the command was read.
    let mut exports: Vec<ConeExport> = Vec::new();
    // The namespaces so far: those of the declarations' names and of `namespace` commands.
    let mut namespaces: HashSet<String> = HashSet::new();
    // An `open` the cone cannot read, which may name a declaration under another name.
    let mut unreadable_open: Option<usize> = None;
    // The declarations an `open ... hiding`, `renaming` or `(...)` names, which Lean requires to
    // exist: where the `open` is, the namespaces, and the names.
    let mut open_names: Vec<(ConeScope, Vec<String>, Vec<String>)> = Vec::new();
    // An `open` of a namespace that only the file's declarations make (`inductive Col`, then
    // `open Col in ...`): where the `open` is, the namespace's candidates, the declarations
    // before it that make one of them, and when the cone writes the `open`. While it does, the
    // cone keeps one of the makers, as Lean rejects an `open` of a namespace that does not
    // exist.
    struct NamespaceNeed {
        at: usize,
        namespaces: Vec<String>,
        makers: Vec<usize>,
        owners: NeedOwners,
    }
    #[derive(Clone)]
    enum NeedOwners {
        /// A command the cone writes whatever it keeps (an `open`, a `variable`).
        Always,
        /// The declarations of the command or block the `open` is a prefix of.
        Declarations(std::ops::Range<usize>),
        /// An `export`, which the cone writes unless it leaves out all its targets.
        Export,
    }
    let mut namespace_needs: Vec<NamespaceNeed> = Vec::new();
    // The namespaces `namespace` commands opened so far, which exist whatever the cone keeps,
    // and for each namespace of the declarations so far, the declarations whose names are in it.
    let mut command_namespaces: HashSet<String> = HashSet::new();
    let mut namespace_makers: HashMap<String, Vec<usize>> = HashMap::new();
    // What each command that is no declaration names (`variable (x : T)`, `add_decl_doc d`),
    // where it is; the cone writes such a command, so it needs those declarations.
    let mut command_refs: Vec<(ConeScope, Vec<String>)> = Vec::new();
    let mut target_node_idx: Option<usize> = None;
    let mut target_top_idx: Option<usize> = None;
    // `A.B` is a namespace once `A.B.x` is declared or `namespace A.B` is opened, and so is `A`.
    let add_namespaces = |name: &str, namespaces: &mut HashSet<String>| {
        let mut prefix = name;
        while let Some((parent, _)) = prefix.rsplit_once('.') {
            namespaces.insert(parent.to_string());
            prefix = parent;
        }
    };
    // Every namespace the file's declarations are in, read the way the pass below names them
    // (their names and generated members, and `namespace` commands). A name does not depend on
    // how `open`s resolve, so this comes first: an `open`ed namespace outside it prefixes no
    // declaration of the file, so it cannot matter to the cone, and leaving it out keeps the
    // `open`s from growing with every guess an earlier `open` adds.
    let file_namespaces: HashSet<String> = {
        let mut found = HashSet::new();
        let mut stack: Vec<splitter::ScopeFrame> = Vec::new();
        for (top_idx, span) in spans.iter().enumerate() {
            // As below, a `mutual` block leaves the scope as it was.
            let mutual = cone_split_mutual_subspans(span);
            let commands: Vec<&str> = match &mutual {
                Some((_, inner, _)) => inner.iter().map(|sub| sub.clean_text).collect(),
                None => vec![splitter::strip_leading_in_command_prefixes(span.clean_text)],
            };
            for command in commands {
                if let Some((kw, raw_name)) = cone_classify_decl(command) {
                    let qual_name = splitter::qualified_decl_name(&raw_name, &stack);
                    add_namespaces(&qual_name, &mut found);
                    for (member, _) in cone_decl_members(kw, command) {
                        add_namespaces(&format!("{qual_name}.{member}"), &mut found);
                    }
                }
            }
            if mutual.is_some() {
                continue;
            }
            splitter::update_scope_stack_with_idx(&mut stack, span.orig_text, top_idx);
            if span.clean_text.trim_start().starts_with("namespace ") {
                add_namespaces(
                    &format!("{}.", splitter::qualified_decl_name("", &stack)),
                    &mut found,
                );
            }
        }
        found
    };
    // Lean's `resolveNamespace`: `name` in the innermost enclosing namespace (the root last)
    // where it names a namespace, and under each `open`ed namespace where it names one. A
    // namespace that exists only in imports is unknown here, so every candidate that may be
    // one counts: each enclosing level from the innermost out, up to the first the file makes
    // a namespace, and each `open`ed one. Opening more namespaces than Lean does only keeps
    // more declarations. An `open`ed one joined with the name is left out unless it is a
    // namespace of the file's declarations: nothing of the file is in it, and kept, the joins
    // of joins would double with every `open`. `_root_.` names the root.
    let resolve_namespace = |name: &str,
                             stack: &[splitter::ScopeFrame],
                             namespaces: &HashSet<String>,
                             opens: &[(usize, ConeOpen)]| {
        if let Some(rooted) = name.strip_prefix("_root_.") {
            return vec![splitter::canonicalize_lean_name(rooted)];
        }
        let name = splitter::canonicalize_lean_name(name);
        let mut found: Vec<String> = Vec::new();
        let namespace = splitter::qualified_decl_name("", stack);
        let mut prefix = namespace.as_str();
        loop {
            let candidate = if prefix.is_empty() {
                name.clone()
            } else {
                format!("{prefix}.{name}")
            };
            let known = namespaces.contains(&candidate);
            if !found.contains(&candidate) {
                found.push(candidate);
            }
            if known || prefix.is_empty() {
                break;
            }
            prefix = prefix.rsplit_once('.').map(|(p, _)| p).unwrap_or("");
        }
        for (_, open) in opens {
            if let ConeOpen::Namespace { prefix, hiding } = open {
                let candidate = format!("{prefix}{name}");
                if hiding.is_empty()
                    && file_namespaces.contains(&candidate)
                    && !found.contains(&candidate)
                {
                    found.push(candidate);
                }
            }
        }
        found
    };

    let register_decl_span = |sub_span: &ConeTopSpan<'_>,
                              top_idx: usize,
                              sub_idx: Option<usize>,
                              stack: &[splitter::ScopeFrame],
                              implicit_namespace: &[String],
                              opens: &Rc<Vec<ConeOpen>>,
                              variables: &[(usize, String)],
                              variable_deps: &[(usize, Vec<String>)],
                              open_requires: &[(ConeScope, Vec<String>, Vec<String>)],
                              nodes: &mut Vec<DeclNode>,
                              target_node_idx: &mut Option<usize>,
                              target_top_idx: &mut Option<usize>| {
        let attachment =
            splitter::strip_decl_prefixes(sub_span.clean_text).starts_with("attribute ");
        let Some((kw, raw_name)) = cone_classify_decl(sub_span.clean_text)
            .or_else(|| attachment.then(|| ("attribute", String::new())))
            .or_else(|| {
                [
                    "macro_rules",
                    "macro",
                    "syntax",
                    "notation",
                    "elab",
                    "elab_rules",
                    "infix",
                    "infixl",
                    "infixr",
                    "prefix",
                    "postfix",
                ]
                .into_iter()
                .find(|kw| cone_starts_command(sub_span.clean_text, kw))
                .map(|kw| (kw, String::new()))
            })
        else {
            return;
        };
        let qual_name = if raw_name.is_empty() {
            String::new()
        } else {
            splitter::qualified_decl_name(&raw_name, stack)
        };
        let is_target = sub_span.start_line <= shard.end_line
            && sub_span.end_line >= shard.start_line
            && (qual_name == shard.qualified_name
                || splitter::canonicalize_lean_name(&raw_name) == shard.name
                || splitter::decl_name_matches_target(&qual_name, &shard.rooted_name()));
        let mut names = Vec::new();
        let mut protected_names = Vec::new();
        if !qual_name.is_empty() {
            names.push(qual_name.clone());
            for (member, protected) in cone_decl_members(kw, sub_span.clean_text) {
                let member = format!("{qual_name}.{member}");
                if protected {
                    protected_names.push(member.clone());
                }
                if !names.contains(&member) {
                    names.push(member);
                }
            }
        }
        let (mut tokens, mut binders) = cone_dependency_tokens(sub_span.clean_text);
        for (_, variable) in variables {
            if !binders.contains(variable) {
                binders.push(variable.clone());
            }
        }
        // A section `variable` the declaration may use brings what its binder names.
        for (_, deps) in variable_deps {
            for dep in deps {
                if !tokens.contains(dep) {
                    tokens.push(dep.clone());
                }
            }
        }
        let header = if attachment {
            sub_span
                .clean_text
                .split_once(']')
                .map(|(header, _)| header)
                .unwrap_or("")
        } else {
            let rest = splitter::strip_decl_prefixes(sub_span.clean_text);
            &sub_span.clean_text[..sub_span.clean_text.len() - rest.len()]
        };
        let attributes = cone_extract_ident_tokens(header);
        let transparent_alias = kw == "abbrev"
            || attributes
                .iter()
                .any(|t| matches!(t.as_str(), "reducible" | "abbrev"));
        let rhs_deps = cone_split_top_level(sub_span.clean_text, &[":="])
            .map(|(_, body)| {
                cone_extract_ident_tokens(body)
                    .into_iter()
                    .filter(|token| tokens.contains(token))
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        let has_synthesis_attribute = attributes.iter().any(|t| {
            matches!(
                t.as_str(),
                "simp"
                    | "ext"
                    | "coe"
                    | "instance"
                    | "deriving"
                    | "elab_as_elim"
                    | "norm_cast"
                    | "aesop"
                    | "default_instance"
                    | "csimp"
                    | "implemented_by"
                    | "init"
                    | "builtin_init"
                    | "norm_num"
                    | "fun_prop"
                    | "positivity"
                    | "app_unexpander"
                    | "delab"
                    | "elab"
                    | "macro"
            )
        });
        let runtime_attachment = attributes
            .iter()
            .any(|t| matches!(t.as_str(), "implemented_by" | "csimp"));
        let implicit_dependency = kw != "example"
            && (matches!(
                kw,
                "instance"
                    | "deriving"
                    | "initialize"
                    | "builtin_initialize"
                    | "macro_rules"
                    | "macro"
                    | "syntax"
                    | "notation"
                    | "elab"
                    | "elab_rules"
                    | "infix"
                    | "infixl"
                    | "infixr"
                    | "prefix"
                    | "postfix"
            ) || has_synthesis_attribute);
        let signature = cone_command_header(splitter::strip_decl_prefixes(sub_span.clean_text));
        let explicit_type = cone_split_top_level(signature, &[":"]);
        let has_explicit_type = explicit_type.is_some();
        let result_type = explicit_type.map(|(_, result)| result).unwrap_or("");
        let simp = attributes
            .iter()
            .any(|t| matches!(t.as_str(), "simp" | "csimp"));
        let default_instance = attributes.iter().any(|t| t == "default_instance");
        let has_out_param = cone_extract_ident_tokens(signature)
            .iter()
            .any(|t| matches!(t.as_str(), "outParam" | "semiOutParam"));
        let class_attr = attributes.iter().any(|t| t == "class");
        let out_param_class = (kw == "class" || class_attr) && has_out_param;
        let instance = kw == "instance"
            || attributes
                .iter()
                .any(|t| matches!(t.as_str(), "instance" | "default_instance"));
        let result_type_deps = cone_extract_ident_tokens(result_type)
            .into_iter()
            .filter(|token| tokens.contains(token))
            .collect::<Vec<_>>();
        let parameterized_alias = !raw_name.is_empty()
            && cone_parameterized_alias(
                sub_span.clean_text,
                kw,
                &raw_name,
                result_type,
                has_explicit_type,
            );
        let mut triggers = cone_extract_ident_tokens(if attachment {
            sub_span
                .clean_text
                .split_once(']')
                .map(|(_, tail)| tail)
                .unwrap_or("")
        } else if has_explicit_type {
            cone_match_trigger(result_type, simp, instance, default_instance)
        } else {
            ""
        })
        .into_iter()
        .filter(|token| tokens.contains(token))
        .collect::<Vec<_>>();
        triggers.retain(|t| {
            t != kw
                && t != &splitter::canonicalize_lean_name(&raw_name)
                && !matches!(
                    t.as_str(),
                    "priority" | "where" | "term" | "command" | "tactic" | "max"
                )
        });
        // Names resolve in the explicit `namespace` stack plus the namespace Lean adds for a
        // dotted declaration name, innermost first (`ResolveName.resolveUsingNamespace`).
        let scope = ConeScope {
            at: top_idx,
            prefixes: cone_scope_prefixes(
                &splitter::qualified_decl_name("", stack),
                implicit_namespace,
            ),
            opens: Rc::clone(opens),
        };
        let idx = nodes.len();
        if is_target {
            *target_node_idx = Some(idx);
            *target_top_idx = Some(top_idx);
        }
        nodes.push(DeclNode {
            top_idx,
            sub_idx,
            implicit_dependency,
            triggers,
            transparent_alias,
            rhs_deps,
            parameterized_alias,
            result_type: result_type.to_string(),
            result_type_deps,
            simp,
            instance,
            default_instance,
            out_param_class,
            has_out_param,
            class_attr,
            has_explicit_type,
            attachment,
            runtime_attachment,
            protected_names: if attributes.iter().any(|t| t == "protected") {
                std::iter::once(qual_name.clone())
                    .chain(protected_names)
                    .collect()
            } else {
                protected_names
            },
            scope,
            binders,
            names,
            dirty: !splitter::audit_hygiene(sub_span.clean_text)
                .is_clean_or_deferred_to_kernel_gate(),
            deps: tokens,
            open_requires: open_requires.to_vec(),
            dot_fields: cone_dot_field_names(sub_span.clean_text),
        });
    };

    let scope_at =
        |top_idx: usize, stack: &[splitter::ScopeFrame], opens: &Rc<Vec<ConeOpen>>| ConeScope {
            at: top_idx,
            prefixes: cone_scope_prefixes(&splitter::qualified_decl_name("", stack), &[]),
            opens: Rc::clone(opens),
        };
    // The `... in` prefixes of a command or a `mutual` block (`open Op in`, `variable (x : T) in`),
    // which Lean expands to a section around it, so they apply to it alone: the `open`s and
    // `variable`s in force for it, from `local` on, and what its `open`s require to exist (the
    // names they hide, rename or name), which the cone keeps with what it declares.
    // An `open`: the `open`s it adds, what it requires to exist (the names it hides, renames or
    // names), and each namespace it names that only the file's declarations make, with the
    // declarations so far that make one of the namespace's candidates. Lean rejects an `open`
    // of a namespace that does not exist, and a `namespace` command makes one whatever the cone
    // keeps. `None` when the `open` cannot be read.
    let read_open = |rest: &str,
                     scope: &ConeScope,
                     stack: &[splitter::ScopeFrame],
                     namespaces: &HashSet<String>,
                     opens: &[(usize, ConeOpen)],
                     command_namespaces: &HashSet<String>,
                     namespace_makers: &HashMap<String, Vec<usize>>| {
        let asked: std::cell::RefCell<Vec<Vec<String>>> = Default::default();
        let parsed = cone_parse_open(rest, scope, |name| {
            let found = resolve_namespace(name, stack, namespaces, opens);
            asked.borrow_mut().push(found.clone());
            found
        })?;
        let requires: Vec<(ConeScope, Vec<String>, Vec<String>)> = parsed
            .iter()
            .filter_map(cone_open_requires)
            .map(|(ns, ids)| (scope.clone(), ns, ids))
            .collect();
        let made: Vec<(Vec<String>, Vec<usize>)> = asked
            .into_inner()
            .into_iter()
            .filter_map(|candidates| {
                if candidates.iter().any(|ns| command_namespaces.contains(ns)) {
                    return None;
                }
                let mut makers: Vec<usize> = candidates
                    .iter()
                    .filter_map(|ns| namespace_makers.get(ns))
                    .flatten()
                    .copied()
                    .collect();
                makers.sort_unstable();
                makers.dedup();
                (!makers.is_empty()).then_some((candidates, makers))
            })
            .collect();
        Some((parsed, requires, made))
    };
    let read_prefixes = |prefixes: &[String],
                         top_idx: usize,
                         stack: &[splitter::ScopeFrame],
                         namespaces: &HashSet<String>,
                         command_namespaces: &HashSet<String>,
                         namespace_makers: &HashMap<String, Vec<usize>>,
                         mut local: PrefixScope,
                         unreadable_open: &mut Option<usize>| {
        let depth = stack.len() + 1;
        let mut requires: Vec<(ConeScope, Vec<String>, Vec<String>)> = Vec::new();
        let mut made: Vec<(Vec<String>, Vec<usize>)> = Vec::new();
        for prefix in prefixes {
            if let Some(rest) = prefix.strip_prefix("open ") {
                let scope = scope_at(top_idx, stack, &local.now);
                match read_open(
                    rest,
                    &scope,
                    stack,
                    namespaces,
                    &local.opens,
                    command_namespaces,
                    namespace_makers,
                ) {
                    Some((parsed, open_requires, open_made)) => {
                        requires.extend(open_requires);
                        made.extend(open_made);
                        cone_add_opens(&mut local.opens, parsed, depth);
                        local.now = snapshot(&local.opens);
                    }
                    None => {
                        unreadable_open.get_or_insert(top_idx);
                    }
                }
            } else if let Some(rest) = cone_variable_binders(prefix) {
                let rest = rest.trim_end();
                let rest = rest.strip_suffix("in").unwrap_or(rest);
                let (deps, names) = cone_dependency_tokens(&format!("example {rest} : True"));
                local
                    .variables
                    .extend(names.into_iter().map(|name| (depth, name)));
                local.variable_deps.push((depth, deps));
            }
            // `set_option`, `universe`, `include` and `omit` name options, universes and
            // variables, no declaration.
        }
        (local, requires, made)
    };
    // The namespaces of `made` (from `read_open`) for the command at `at`, needed while the
    // cone writes the `open`s, as `owners` says.
    let push_needs = |needs: &mut Vec<NamespaceNeed>,
                      made: Vec<(Vec<String>, Vec<usize>)>,
                      at: usize,
                      owners: &NeedOwners| {
        needs.extend(made.into_iter().map(|(namespaces, makers)| NamespaceNeed {
            at,
            namespaces,
            makers,
            owners: owners.clone(),
        }));
    };
    for (top_idx, span) in spans.iter().enumerate() {
        let registered = nodes.len();
        if let Some((hdr, inner, ftr)) = cone_split_mutual_subspans(span) {
            let implicit_namespace = cone_mutual_implicit_namespace(&inner);
            // The block's `... in` prefixes apply to it, and so do its own `open` and `variable`
            // commands, which Lean moves into a `section` around the block
            // (`expandMutualPreamble`); all of them end with the block.
            let (_, prefixes) =
                splitter::strip_leading_in_command_prefixes_with_list(span.clean_text);
            let (mut block, requires, mut made) = read_prefixes(
                &prefixes,
                top_idx,
                &scope_stack,
                &namespaces,
                &command_namespaces,
                &namespace_makers,
                PrefixScope {
                    opens: opens.clone(),
                    now: Rc::clone(&opens_now),
                    variables: variables.clone(),
                    variable_deps: variable_deps.clone(),
                },
                &mut unreadable_open,
            );
            // What the block's own `open`s require is kept with its declarations, as what its
            // prefixes require is: the cone writes the block only with one of them.
            let mut block_requires: Vec<(ConeScope, Vec<String>, Vec<String>)> = Vec::new();
            let depth = scope_stack.len() + 1;
            for (s_idx, sub) in inner.iter().enumerate() {
                let sub_command = sub.clean_text.trim_start();
                if let Some(rest) = sub_command.strip_prefix("open ") {
                    let scope = scope_at(top_idx, &scope_stack, &block.now);
                    match read_open(
                        rest,
                        &scope,
                        &scope_stack,
                        &namespaces,
                        &block.opens,
                        &command_namespaces,
                        &namespace_makers,
                    ) {
                        Some((parsed, open_requires, open_made)) => {
                            block_requires.extend(open_requires);
                            made.extend(open_made);
                            cone_add_opens(&mut block.opens, parsed, depth);
                            block.now = snapshot(&block.opens);
                        }
                        None => {
                            unreadable_open.get_or_insert(top_idx);
                        }
                    }
                    continue;
                }
                if let Some(rest) = cone_variable_binders(sub_command) {
                    let (deps, names) = cone_dependency_tokens(&format!("example {rest} : True"));
                    block
                        .variables
                        .extend(names.into_iter().map(|name| (depth, name)));
                    block.variable_deps.push((depth, deps));
                    continue;
                }
                register_decl_span(
                    sub,
                    top_idx,
                    Some(s_idx),
                    &scope_stack,
                    &implicit_namespace,
                    &block.now,
                    &block.variables,
                    &block.variable_deps,
                    &requires,
                    &mut nodes,
                    &mut target_node_idx,
                    &mut target_top_idx,
                );
            }
            for node in &mut nodes[registered..] {
                node.open_requires.extend(block_requires.iter().cloned());
            }
            if nodes.len() > registered {
                push_needs(
                    &mut namespace_needs,
                    made,
                    top_idx,
                    &NeedOwners::Declarations(registered..nodes.len()),
                );
            }
            mutual_map.insert(top_idx, (hdr, inner, ftr));
        } else {
            // A command's `open` and `variable` prefixes (`open Op in cmd`) apply to it alone:
            // Lean expands `c₁ in c₂` to `section c₁ c₂ end`.
            let (inner_clean, prefixes) =
                splitter::strip_leading_in_command_prefixes_with_list(span.clean_text);
            let mut prefixed: Option<PrefixScope> = None;
            let mut prefix_requires: Vec<(ConeScope, Vec<String>, Vec<String>)> = Vec::new();
            let mut prefix_made: Vec<(Vec<String>, Vec<usize>)> = Vec::new();
            if !prefixes.is_empty() {
                let (local, requires, made) = read_prefixes(
                    &prefixes,
                    top_idx,
                    &scope_stack,
                    &namespaces,
                    &command_namespaces,
                    &namespace_makers,
                    PrefixScope {
                        opens: opens.clone(),
                        now: Rc::clone(&opens_now),
                        variables: variables.clone(),
                        variable_deps: variable_deps.clone(),
                    },
                    &mut unreadable_open,
                );
                prefixed = Some(local);
                prefix_requires = requires;
                prefix_made = made;
            }
            let inner_span = ConeTopSpan {
                clean_text: inner_clean,
                ..span.clone()
            };
            let (cmd_now, cmd_variables, cmd_variable_deps) = match &prefixed {
                Some(local) => (
                    Rc::clone(&local.now),
                    &local.variables[..],
                    &local.variable_deps[..],
                ),
                None => (Rc::clone(&opens_now), &variables[..], &variable_deps[..]),
            };
            register_decl_span(
                &inner_span,
                top_idx,
                None,
                &scope_stack,
                &cone_decl_implicit_namespace(inner_clean),
                &cmd_now,
                cmd_variables,
                cmd_variable_deps,
                &prefix_requires,
                &mut nodes,
                &mut target_node_idx,
                &mut target_top_idx,
            );
            if nodes.len() == registered {
                open_names.extend(prefix_requires);
            }
            // With no declaration, the prefixes are written with the command, as below.
            let written = !splitter::audit_hygiene(span.clean_text).has_sorry
                && !cone_query_command(span.clean_text);
            let owners = if nodes.len() > registered {
                Some(NeedOwners::Declarations(registered..nodes.len()))
            } else if !written {
                None
            } else if inner_clean.trim_start().starts_with("export ") {
                Some(NeedOwners::Export)
            } else {
                Some(NeedOwners::Always)
            };
            if let Some(owners) = &owners {
                push_needs(&mut namespace_needs, prefix_made, top_idx, owners);
            }
            splitter::update_scope_stack_with_idx(&mut scope_stack, span.orig_text, top_idx);
            let open_count = opens.len();
            opens.retain(|(depth, _)| *depth <= scope_stack.len());
            if opens.len() != open_count {
                opens_now = snapshot(&opens);
            }
            variables.retain(|(depth, _)| *depth <= scope_stack.len());
            variable_deps.retain(|(depth, _)| *depth <= scope_stack.len());
            let command = span.clean_text.trim_start();
            let inner_command = inner_clean.trim_start();
            let mut command_tokens: Option<Vec<String>> = None;
            if command.starts_with("namespace ") {
                let opened = format!("{}.", splitter::qualified_decl_name("", &scope_stack));
                add_namespaces(&opened, &mut namespaces);
                add_namespaces(&opened, &mut command_namespaces);
            }
            // An `open` lasts to the end of its scope; behind `in` it ends with its command, but
            // Lean still requires what it hides, renames or names to exist, and the cone writes
            // it whatever it keeps.
            if let Some(rest) = inner_command.strip_prefix("open ") {
                let depth = scope_stack.len();
                let now = prefixed.as_ref().map_or(&opens_now, |local| &local.now);
                let scope = scope_at(top_idx, &scope_stack, now);
                let parsed = read_open(
                    rest,
                    &scope,
                    &scope_stack,
                    &namespaces,
                    prefixed.as_ref().map_or(&opens, |local| &local.opens),
                    &command_namespaces,
                    &namespace_makers,
                );
                match parsed {
                    Some((parsed, open_requires, open_made)) => {
                        open_names.extend(open_requires);
                        if let Some(owners) = &owners {
                            push_needs(&mut namespace_needs, open_made, top_idx, owners);
                        }
                        if prefixed.is_none() {
                            cone_add_opens(&mut opens, parsed, depth);
                            opens_now = snapshot(&opens);
                        }
                    }
                    None => {
                        unreadable_open.get_or_insert(top_idx);
                    }
                }
            }
            if let Some(rest) = cone_variable_binders(inner_command) {
                // The binders of `variable (x : T) {y : U}` read as a signature's; behind `in`
                // they end with the command.
                let (deps, names) = cone_dependency_tokens(&format!("example {rest} : True"));
                if prefixed.is_none() {
                    for name in names {
                        variables.push((scope_stack.len(), name));
                    }
                    variable_deps.push((scope_stack.len(), deps.clone()));
                }
                command_tokens = Some(deps);
            }
            let cmd_now = prefixed.as_ref().map_or(&opens_now, |local| &local.now);
            // `open Ns in export ...` adds the aliases for good, as a bare `export` does, with
            // `Ns` open where it reads its names.
            if let Some(rest) = inner_command.strip_prefix("export ") {
                let export = cone_parse_export(
                    rest,
                    scope_at(top_idx, &scope_stack, cmd_now),
                    &scope_stack,
                    |name| {
                        let opens = prefixed.as_ref().map_or(&opens, |local| &local.opens);
                        resolve_namespace(name, &scope_stack, &namespaces, opens)
                    },
                );
                exports.push(export);
            }
            // `open Op in add_decl_doc ux` is read as `add_decl_doc ux`.
            let scope_command = matches!(
                cone_command_word(command),
                "namespace"
                    | "section"
                    | "noncomputable"
                    | "end"
                    | "open"
                    | "export"
                    | "set_option"
                    | "universe"
                    | "universes"
            );
            if nodes.len() == registered
                && !scope_command
                && !cone_query_command(command)
                && !splitter::audit_hygiene(span.clean_text).has_sorry
            {
                let tokens = command_tokens.unwrap_or_else(|| cone_extract_ident_tokens(command));
                command_refs.push((scope_at(top_idx, &scope_stack, cmd_now), tokens));
            }
        }
        for (idx, node) in nodes.iter().enumerate().skip(registered) {
            for name in &node.names {
                add_namespaces(name, &mut namespaces);
                let mut prefix = name.as_str();
                while let Some((parent, _)) = prefix.rsplit_once('.') {
                    let makers = namespace_makers.entry(parent.to_string()).or_default();
                    if makers.last() != Some(&idx) {
                        makers.push(idx);
                    }
                    prefix = parent;
                }
            }
        }
    }

    let Some(t_node_idx) = target_node_idx else {
        return DeclCone::whole_file(src);
    };
    let max_top_idx = target_top_idx.unwrap_or(spans.len() - 1);
    if unreadable_open.is_some_and(|at| at <= max_top_idx) {
        return DeclCone::whole_file(src);
    }

    let mut name_to_nodes: HashMap<String, Vec<usize>> = HashMap::new();
    for (idx, node) in nodes.iter().enumerate() {
        for nm in &node.names {
            name_to_nodes.entry(nm.clone()).or_default().push(idx);
        }
    }
    let is_protected = |i: usize, name: &str| nodes[i].protected_names.iter().any(|n| n == name);
    let mut lookup = ConeNames {
        by_name: &name_to_nodes,
        tops: nodes.iter().map(|node| node.top_idx).collect(),
        protected: nodes
            .iter()
            .map(|node| node.protected_names.clone())
            .collect(),
        aliases: HashMap::new(),
    };
    // `export Ns (a)` adds the alias `<namespace>.a` for what `Ns.a` names where the `export` is
    // (Lean's `resolveNameUsingNamespaces`, then `addAlias`), an earlier alias included. For
    // each `export`: the declarations it names, and whether every name it exports was found.
    let mut export_targets: HashMap<usize, (Vec<usize>, bool)> = HashMap::new();
    for export in &exports {
        let mut targets = Vec::new();
        let mut all_known = export.read_all;
        let mut added = Vec::new();
        for (alias, id) in &export.entries {
            let found = lookup.in_namespaces(&export.namespaces, id, &export.scope);
            all_known &= !found.is_empty();
            for (i, target) in found {
                targets.push(i);
                added.push((alias.clone(), i, target));
            }
        }
        for (alias, i, target) in added {
            lookup
                .aliases
                .entry(alias)
                .or_default()
                .push((i, target, export.scope.at));
        }
        let all_known = all_known && !targets.is_empty();
        export_targets.insert(export.scope.at, (targets, all_known));
    }
    let lookup = lookup;
    let resolve = |node: &DeclNode, dep: &str| -> Vec<usize> {
        lookup
            .resolve(&node.scope, node.top_idx + 1, dep)
            .into_iter()
            .map(|(i, _)| i)
            .collect()
    };
    let mut out_param_classes: Vec<_> = nodes.iter().map(|node| node.out_param_class).collect();
    let mut transparent_aliases: Vec<_> = nodes.iter().map(|node| node.transparent_alias).collect();
    for node in &nodes {
        if node.attachment && node.top_idx <= max_top_idx {
            for idx in node.triggers.iter().flat_map(|t| resolve(node, t)) {
                transparent_aliases[idx] |= node.transparent_alias && node.names.is_empty();
                out_param_classes[idx] |= node.class_attr && nodes[idx].has_out_param;
            }
        }
    }
    let trigger_references = |source: &DeclNode, policy: &DeclNode| -> Vec<usize> {
        if !source.has_explicit_type {
            return Vec::new();
        }
        let conclusion = cone_match_trigger(&source.result_type, false, false, false);
        let parts = cone_application_parts(conclusion);
        let local_out_param = parts.first().is_some_and(|&(start, end)| {
            let head_raw = &conclusion[start..end];
            let head_base = head_raw
                .split_once(".{")
                .map(|(b, _)| b)
                .unwrap_or(head_raw);
            resolve(source, head_base)
                .iter()
                .any(|&i| out_param_classes[i])
        });
        let trigger = cone_match_trigger(
            &source.result_type,
            policy.simp,
            policy.instance,
            policy.default_instance || local_out_param,
        );
        cone_extract_ident_tokens(trigger)
            .iter()
            .filter(|t| source.result_type_deps.contains(t))
            .flat_map(|t| resolve(source, t))
            .collect()
    };
    let expand_aliases = |references: Vec<usize>| {
        let erasing: Vec<_> = references
            .iter()
            .copied()
            .filter(|&i| transparent_aliases[i] && nodes[i].parameterized_alias)
            .collect();
        let mut pending = if erasing.is_empty() {
            references
        } else {
            erasing
        };
        let mut seen = vec![false; nodes.len()];
        let mut expanded = Vec::new();
        while let Some(idx) = pending.pop() {
            if seen[idx] {
                continue;
            }
            seen[idx] = true;
            if transparent_aliases[idx] {
                let rhs: Vec<_> = nodes[idx]
                    .rhs_deps
                    .iter()
                    .flat_map(|t| resolve(&nodes[idx], t))
                    .collect();
                let erasing: Vec<_> = rhs
                    .iter()
                    .copied()
                    .filter(|&i| transparent_aliases[i] && nodes[i].parameterized_alias)
                    .collect();
                pending.extend(if erasing.is_empty() { rhs } else { erasing });
            } else {
                expanded.push(idx);
            }
        }
        expanded
    };
    // What a declaration names, and what the `open`s in its `... in` prefixes require, read as
    // the `open`s kept for the whole file are (`resolveNameUsingNamespaces`, aliases included).
    let dependencies: Vec<Vec<usize>> = nodes
        .iter()
        .map(|node| {
            let required = node
                .open_requires
                .iter()
                .flat_map(|(scope, namespaces, ids)| {
                    ids.iter()
                        .flat_map(|id| lookup.in_namespaces(namespaces, id, scope))
                        .map(|(i, _)| i)
                });
            node.deps
                .iter()
                .flat_map(|dep| resolve(node, dep))
                .chain(required)
                .collect()
        })
        .collect();
    let closure = |seeds: Vec<usize>| {
        let mut seen = vec![false; nodes.len()];
        let mut pending = seeds;
        while let Some(idx) = pending.pop() {
            if !seen[idx] {
                seen[idx] = true;
                pending.extend(dependencies[idx].iter().copied());
            }
        }
        seen
    };
    let mut single_decl_by_top: HashMap<usize, usize> = HashMap::new();
    let mut mutual_decls_by_top: HashMap<usize, HashMap<usize, usize>> = HashMap::new();
    for (n_idx, node) in nodes.iter().enumerate() {
        if let Some(s_idx) = node.sub_idx {
            mutual_decls_by_top
                .entry(node.top_idx)
                .or_default()
                .insert(s_idx, n_idx);
        } else {
            single_decl_by_top.insert(node.top_idx, n_idx);
        }
    }
    // Field notation is what remains that no name in the cone points at: without the
    // declaration it reaches, Lean takes a parent's or an unfolding's, or fails.
    let field_refs_of = |node: &DeclNode| {
        let mut refs = ConeFieldRefs::default();
        for dep in node.deps.iter().filter(|dep| !dep.starts_with("_root_.")) {
            let components = splitter::split_lean_name_components(dep);
            let Some((&head, fields)) = components.split_first() else {
                continue;
            };
            if fields.is_empty() {
                continue;
            }
            // Lean reads `x.foo` on a local `x` as field notation before it looks for a
            // declaration `x.foo` (`resolveLocalName`), and an unresolved `c.foo` as field
            // notation on `c`. A name such as `Nat.add_comm` whose first component is not the
            // file's resolves among the imports; it is field notation only on a local missed.
            let entries = fields.iter().map(|field| (field.to_string(), dep.clone()));
            let dep_resolves = !resolve(node, dep).is_empty();
            let head_resolves = !resolve(node, head).is_empty();
            if node.binders.iter().any(|binder| binder == head) {
                refs.any_owner.extend(entries);
            } else if !dep_resolves && head_resolves {
                refs.constant_owner.extend(entries);
            } else if !dep_resolves || !head_resolves {
                refs.kept_owner.extend(entries);
            }
        }
        refs.any_owner.extend(
            node.dot_fields
                .iter()
                .map(|field| (field.clone(), format!(".{field}"))),
        );
        refs
    };
    let field_refs: Vec<ConeFieldRefs> = nodes.iter().map(field_refs_of).collect();
    // Field notation may reach each declaration by its own name, not by the names Lean adds
    // under a type (fields, constructors, `rec`, `casesOn`, ...): those exist whenever the
    // type does, and a value of one of the file's types gets that type from declarations that
    // name it, which the cone keeps.
    let names: Vec<&[String]> = nodes
        .iter()
        .map(|node| &node.names[..node.names.len().min(1)])
        .collect();
    let tops: Vec<usize> = nodes.iter().map(|node| node.top_idx).collect();
    let dirty = |sub: &ConeTopSpan<'_>| splitter::audit_hygiene(sub.clean_text).has_sorry;
    // The cone keeps every `open` before the target, so it keeps what they name.
    let open_named: Vec<usize> = open_names
        .iter()
        .filter(|(scope, ..)| scope.at <= max_top_idx)
        .flat_map(|(scope, namespaces, ids)| {
            ids.iter()
                .flat_map(|id| lookup.in_namespaces(namespaces, id, scope))
                .map(|(i, _)| i)
                .collect::<Vec<_>>()
        })
        .collect();
    // Likewise for every other command it writes that is no declaration, such as a `variable`
    // whose section closed before the target.
    let command_named: Vec<usize> = command_refs
        .iter()
        .filter(|(scope, _)| scope.at <= max_top_idx)
        .flat_map(|(scope, tokens)| {
            tokens
                .iter()
                .flat_map(|token| lookup.resolve(scope, scope.at, token))
                .map(|(i, _)| i)
                .collect::<Vec<_>>()
        })
        .collect();
    let mut needed = closure([vec![t_node_idx], open_named, command_named].concat());
    let mut field_kept = Vec::new();
    // Whether a declaration's dependencies reach one the audit rejects; this does not change as
    // the cone grows.
    let reaches_dirty: Vec<bool> = {
        let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); nodes.len()];
        for (idx, deps) in dependencies.iter().enumerate() {
            for &dep in deps {
                dependents[dep].push(idx);
            }
        }
        let mut reaches: Vec<bool> = nodes.iter().map(|node| node.dirty).collect();
        let mut pending: Vec<usize> = (0..nodes.len()).filter(|&i| reaches[i]).collect();
        while let Some(idx) = pending.pop() {
            for &dependent in &dependents[idx] {
                if !reaches[dependent] {
                    reaches[dependent] = true;
                    pending.push(dependent);
                }
            }
        }
        reaches
    };
    // An `open` the cone writes of a namespace that only the file's declarations make needs one
    // of them, as Lean rejects an `open` of a namespace that does not exist. Each maker is tried
    // once the cone has grown as far as it does without it, the type of that name first, and
    // passed over when its dependencies reach a declaration the audit rejects: the cone grows
    // from it, and it is kept only if the cone then keeps no such declaration beside those it
    // kept before; else the cone goes back to where it was. A namespace gets at most
    // `CONE_NAMESPACE_MAKER_TRIALS` such tries. With no maker kept, the namespace may come from
    // an import, and if it does not, the failure names the makers the cone left out.
    let need_active = |need: &NamespaceNeed, needed: &[bool]| {
        need.at <= max_top_idx
            && match &need.owners {
                NeedOwners::Always => true,
                NeedOwners::Declarations(owners) => owners.clone().any(|i| needed[i]),
                NeedOwners::Export => {
                    export_targets
                        .get(&need.at)
                        .is_none_or(|(targets, all_known)| {
                            !*all_known || targets.is_empty() || targets.iter().any(|&i| needed[i])
                        })
                }
            }
    };
    let mut settled = vec![false; namespace_needs.len()];
    let mut tried = vec![false; nodes.len()];
    let mut namespace_tries: HashMap<&[String], usize> = HashMap::new();
    // The maker being tried: the need, and the cone as it was before it.
    let mut trial: Option<(usize, Vec<bool>, usize)> = None;
    #[cfg(test)]
    let mut namespace_trials = 0usize;
    // Each pass can keep a declaration whose own references keep more: run them all until none
    // keeps anything new.
    loop {
        let mut grew = false;
        loop {
            let mut additions = Vec::new();
            for (idx, node) in nodes.iter().enumerate() {
                if needed[idx] || !node.implicit_dependency || node.top_idx > max_top_idx {
                    continue;
                }
                let matches_needed = if node.attachment {
                    node.triggers.is_empty()
                        || node.triggers.iter().any(|t| {
                            let resolved = resolve(node, t);
                            resolved.is_empty()
                                || resolved.into_iter().any(|i| {
                                    expand_aliases(trigger_references(&nodes[i], node))
                                        .iter()
                                        .all(|&r| needed[r])
                                })
                        })
                } else {
                    let references = if node.instance {
                        trigger_references(node, node)
                    } else if !node.has_explicit_type {
                        Vec::new()
                    } else {
                        node.triggers
                            .iter()
                            .flat_map(|t| resolve(node, t))
                            .collect()
                    };
                    expand_aliases(references).iter().all(|&i| needed[i])
                };
                if matches_needed {
                    additions.push(idx);
                }
            }
            if additions.is_empty() {
                break;
            }
            grew = true;
            for (idx, seen) in closure(additions).into_iter().enumerate() {
                needed[idx] |= seen;
            }
        }
        let kept = cone_field_notation_targets(
            &names,
            &tops,
            &field_refs,
            &dependencies,
            &name_to_nodes,
            max_top_idx,
            &mut needed,
        );
        grew |= !kept.is_empty();
        field_kept.extend(kept);
        let attachments: Vec<_> = nodes
            .iter()
            .enumerate()
            .filter(|(idx, node)| {
                node.top_idx <= max_top_idx
                    && (node.attachment || node.runtime_attachment)
                    && !needed[*idx]
                    && (dependencies[*idx].iter().any(|&i| needed[i])
                        || (node.runtime_attachment
                            && closure(vec![*idx])
                                .iter()
                                .enumerate()
                                .any(|(i, &seen)| seen && needed[i])))
            })
            .map(|(idx, _)| idx)
            .collect();
        // An `export` the cone keeps needs every declaration it names.
        let exported: Vec<_> = export_targets
            .iter()
            .filter(|&(&export_idx, (targets, all_known))| {
                export_idx <= max_top_idx && (!all_known || targets.iter().any(|&i| needed[i]))
            })
            .flat_map(|(_, (targets, _))| targets.iter().copied())
            .filter(|&i| !needed[i])
            .collect();
        // Lean adds the common namespace of a `mutual` block's dotted names
        // (`expandMutualNamespace`), so the elements the cone keeps must give the namespace all
        // of them give: keep the clean siblings, and if that is not enough, every one.
        let mut siblings = Vec::new();
        let mut whole_file = false;
        for (&top, (_, inner, _)) in &mutual_map {
            let Some(sub_map) = mutual_decls_by_top.get(&top) else {
                continue;
            };
            if top > max_top_idx || !sub_map.values().any(|&n| needed[n]) {
                continue;
            }
            let full = cone_mutual_implicit_namespace(inner);
            let kept_with = |extra: &dyn Fn(usize) -> bool| {
                cone_mutual_implicit_namespace(
                    inner
                        .iter()
                        .enumerate()
                        .filter(|(s_idx, sub)| match sub_map.get(s_idx) {
                            Some(&n) => needed[n] || extra(n),
                            None => !dirty(sub),
                        })
                        .map(|(_, sub)| sub),
                )
            };
            if kept_with(&|_| false) == full {
                continue;
            }
            let clean: Vec<usize> = inner
                .iter()
                .enumerate()
                .filter_map(|(s_idx, sub)| {
                    sub_map
                        .get(&s_idx)
                        .copied()
                        .filter(|&n| !needed[n] && !dirty(sub))
                })
                .collect();
            if kept_with(&|n| clean.contains(&n)) == full {
                siblings.extend(clean);
            } else if kept_with(&|_| true) == full {
                siblings.extend(sub_map.values().copied().filter(|&n| !needed[n]));
            } else {
                whole_file = true;
                break;
            }
        }
        if whole_file {
            // A maker that would make the cone the whole file is passed over.
            let Some((_, before, kept_len)) = trial.take() else {
                return DeclCone::whole_file(src);
            };
            needed = before;
            field_kept.truncate(kept_len);
            continue;
        }
        let more = [attachments, exported, siblings].concat();
        if !more.is_empty() {
            grew = true;
            for (idx, seen) in closure(more).into_iter().enumerate() {
                needed[idx] |= seen;
            }
        }
        if grew {
            continue;
        }
        // The cone grew as far as it does: settle the maker being tried, then start the next.
        if let Some((n_idx, before, kept_len)) = trial.take() {
            let adds_rejected = needed
                .iter()
                .zip(&before)
                .enumerate()
                .any(|(i, (&now, &was))| now && !was && nodes[i].dirty);
            if adds_rejected {
                needed = before;
                field_kept.truncate(kept_len);
            } else {
                settled[n_idx] = true;
            }
        }
        let mut next = None;
        for (n_idx, need) in namespace_needs.iter().enumerate() {
            if settled[n_idx] || !need_active(need, &needed) {
                continue;
            }
            let tries = namespace_tries
                .entry(need.namespaces.as_slice())
                .or_default();
            let maker = if need.makers.iter().any(|&i| needed[i])
                || *tries >= CONE_NAMESPACE_MAKER_TRIALS
            {
                None
            } else {
                let is_type = |i: usize| {
                    nodes[i]
                        .names
                        .first()
                        .is_some_and(|name| need.namespaces.contains(name))
                };
                need.makers
                    .iter()
                    .filter(|&&i| is_type(i))
                    .chain(need.makers.iter().filter(|&&i| !is_type(i)))
                    .copied()
                    .find(|&i| !tried[i] && !reaches_dirty[i])
            };
            match maker {
                Some(maker) => {
                    *tries += 1;
                    next = Some((n_idx, maker));
                    break;
                }
                None => settled[n_idx] = true,
            }
        }
        let Some((n_idx, maker)) = next else {
            break;
        };
        tried[maker] = true;
        #[cfg(test)]
        {
            namespace_trials += 1;
        }
        trial = Some((n_idx, needed.clone(), field_kept.len()));
        for (idx, seen) in closure(vec![maker]).into_iter().enumerate() {
            needed[idx] |= seen;
        }
    }
    for (idx, node) in nodes.iter().enumerate() {
        if node.top_idx > max_top_idx
            && node
                .deps
                .iter()
                .any(|s| matches!(s.as_str(), "implemented_by" | "csimp"))
        {
            let reachable = closure(vec![idx]);
            if reachable
                .iter()
                .enumerate()
                .any(|(i, &seen)| seen && needed[i])
            {
                return DeclCone::whole_file(src);
            }
        }
    }
    // An `export` of the file's declarations that the cone does not use is left out with them.
    let unused_export = |top_idx: usize| {
        export_targets
            .get(&top_idx)
            .is_some_and(|(targets, all_known)| {
                *all_known && !targets.is_empty() && !targets.iter().any(|&i| needed[i])
            })
    };
    let mut dropped = ConeDropped::default();
    for (idx, node) in nodes.iter().enumerate() {
        if needed[idx] {
            // A name an `open ... hiding` hides is kept (the `open` names it), so it is never
            // reported as dropped.
            let opened = node.scope.opens.iter().filter_map(|open| match open {
                ConeOpen::Namespace { prefix, .. } => Some(prefix),
                ConeOpen::Alias { .. } => None,
            });
            for prefix in node.scope.prefixes.iter().chain(opened) {
                if !dropped.prefixes.contains(prefix) {
                    dropped.prefixes.push(prefix.clone());
                }
            }
        } else if node.top_idx <= max_top_idx {
            for name in &node.names {
                dropped.names.push((name.clone(), is_protected(idx, name)));
            }
        }
    }

    let mut out = ConeWriter::new(src.len());
    let mut open_scopes: Vec<splitter::ScopeFrame> = Vec::new();
    let mut prev_end_line: Option<usize> = None;

    for (top_idx, span) in spans[..=max_top_idx].iter().enumerate() {
        if let Some((hdr, inner, ftr)) = mutual_map.get(&top_idx) {
            let sub_map = mutual_decls_by_top.get(&top_idx);
            let mut kept_subs: Vec<&ConeTopSpan<'_>> = Vec::new();
            let mut keeps_declaration = false;
            for (s_idx, sub) in inner.iter().enumerate() {
                // A `#check` in the block's preamble is left out as one at the top level is.
                let keep_sub = match sub_map.and_then(|m| m.get(&s_idx)) {
                    Some(&n_idx) => {
                        keeps_declaration |= needed[n_idx];
                        needed[n_idx]
                    }
                    None => {
                        !splitter::audit_hygiene(sub.clean_text).has_sorry
                            && !cone_query_command(sub.clean_text)
                    }
                };
                if keep_sub {
                    kept_subs.push(sub);
                }
            }
            // A block that keeps no declaration is left out: its preamble ends with it, and
            // what its prefixes require is kept only with its declarations.
            if !keeps_declaration {
                continue;
            }
            out.push_span(prev_end_line, span.start_line, hdr);
            let mut sub_prev_end = span.start_line + hdr.matches('\n').count();
            for sub in kept_subs {
                out.push_span(Some(sub_prev_end), sub.start_line, sub.orig_text);
                sub_prev_end = sub.end_line;
            }
            let ftr_start_line = span.end_line.saturating_sub(ftr.matches('\n').count());
            out.push_span(Some(sub_prev_end), ftr_start_line, ftr);
            prev_end_line = Some(span.end_line);
        } else if let Some(&n_idx) = single_decl_by_top.get(&top_idx) {
            if needed[n_idx] {
                out.push_span(prev_end_line, span.start_line, span.orig_text);
                prev_end_line = Some(span.end_line);
            }
        } else {
            splitter::update_scope_stack_with_idx(&mut open_scopes, span.orig_text, top_idx);
            if !splitter::audit_hygiene(span.clean_text).has_sorry
                && !unused_export(top_idx)
                && !cone_query_command(span.clean_text)
            {
                out.push_span(prev_end_line, span.start_line, span.orig_text);
                prev_end_line = Some(span.end_line);
            }
        }
    }
    out.push_text(&cone_scope_closings(&open_scopes));
    out.push_text("\n");
    let field_note = (!field_kept.is_empty()).then(|| {
        field_kept
            .iter()
            .filter_map(|(idx, reference)| {
                let name = nodes[*idx].names.first()?;
                Some(format!("`{name}`, which `{reference}` may name"))
            })
            .collect::<Vec<_>>()
            .join("; ")
    });
    DeclCone {
        source: out.out,
        lines: out.lines,
        dropped,
        field_note,
        #[cfg(test)]
        namespace_trials,
    }
}

/// The `end` commands that close `open_scopes`, innermost first, each on a line of its own.
fn cone_scope_closings(open_scopes: &[splitter::ScopeFrame]) -> String {
    let mut out = String::new();
    let mut i = open_scopes.len();
    while i > 0 {
        let top = &open_scopes[i - 1];
        if top.kind == splitter::ScopeKind::Namespace && !top.name.is_empty() {
            let group = top.open_span_idx;
            let mut start = i - 1;
            while start > 0
                && open_scopes[start - 1].kind == splitter::ScopeKind::Namespace
                && !open_scopes[start - 1].name.is_empty()
                && open_scopes[start - 1].open_span_idx == group
            {
                start -= 1;
            }
            let joined: Vec<&str> = open_scopes[start..i]
                .iter()
                .map(|f| f.name.as_str())
                .collect();
            out.push('\n');
            out.push_str("end ");
            out.push_str(&joined.join("."));
            i = start;
        } else {
            out.push('\n');
            if top.name.is_empty() {
                out.push_str("end");
            } else {
                out.push_str("end ");
                out.push_str(&top.name);
            }
            i -= 1;
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
pub(super) fn maybe_append_hotspot_diagnostics_for_source(
    store: &TurboStore,
    toolchain: &str,
    local_lean_path: &str,
    env_vars: &HashMap<String, String>,
    lean_bin: &Path,
    source: &str,
    file_name: Option<&str>,
    lean_args: &[String],
    err_text: &str,
) -> String {
    if !crate::zygote::text_indicates_timeout_or_heartbeat(err_text)
        || err_text.contains("[hotspot] ")
    {
        return String::new();
    }
    crate::zygote::diagnose_hotspots_with_zygote_pool(
        store,
        toolchain,
        local_lean_path,
        env_vars,
        lean_bin,
        source,
        file_name,
        None,
        lean_args,
    )
    .map(|(th, sh)| {
        let fmt = crate::zygote::format_hotspot_diagnostics(&th, &sh);
        if fmt.is_empty() {
            String::new()
        } else {
            format!("\n{fmt}")
        }
    })
    .unwrap_or_default()
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_single_decl(
    store: &mut TurboStore,
    db_warm_on_open: bool,
    json_output: bool,
    emit_stdout: bool,
    kernel_prov: &crate::kernel::KernelProvenance,
    t0: &Instant,
    file: &Path,
    resolved_file: &Path,
    canon_resolved_initial: &Path,
    canon_dir: &Path,
    toolchain: &str,
    target_decl: &str,
    src: String,
    cached_file_blake3: &mut Option<String>,
    split: &mut splitter::SplitResult,
    known_modified_vs_head: bool,
    _single_split_hits: usize,
    remote_http: Option<&str>,
    allow_sorry: bool,
) -> Result<serde_json::Value> {
    let decl_prep_started = Instant::now();
    let active_file = resolved_file.to_path_buf();
    let mut active_src = recover_decl_source(src, &active_file)?;

    let shard_idx =
        splitter::find_decl_shard_index(&split.shards, target_decl)?.with_context(|| {
            format!(
                "Declaration `{}` not found in {} (found {} theorem shards)",
                target_decl,
                file.display(),
                split.shards.len()
            )
        })?;
    if split.shards[shard_idx].signature_text.is_empty()
        || split.shards[shard_idx].proof_text.is_empty()
    {
        let end_line = split.shards[shard_idx].end_line;
        if active_src.is_empty() || active_src.lines().count() < end_line {
            if let Ok(full_src) = fs::read_to_string(&active_file) {
                active_src = full_src;
            }
        }
        let (sig, prf) =
            splitter::extract_shard_stmt_and_proof(&active_src, &split.shards[shard_idx]);
        if split.shards[shard_idx].signature_text.is_empty() {
            split.shards[shard_idx].signature_text = sig;
        }
        if split.shards[shard_idx].proof_text.is_empty() {
            split.shards[shard_idx].proof_text = prf;
        }
    }
    anyhow::ensure!(
        !split.hygiene.effective_has_checking_weakening(),
        "Soundness hygiene violation in {}: {:?}",
        active_file.display(),
        split.hygiene.disallowed_items()
    );
    // Every verdict, receipt and cache entry carries the resolved full Lean name.
    let resolved_decl = split.shards[shard_idx].decl_name().to_string();
    let target_decl = resolved_decl.as_str();
    let shard = &split.shards[shard_idx];
    let target_violations = target_hygiene_violations(split, shard, allow_sorry);
    if !target_violations.is_empty() {
        anyhow::bail!(
            "Soundness hygiene violation in `{}` ({}): {}",
            target_decl,
            file.display(),
            target_violations.join(", ")
        );
    }
    let shard_has_sorry = shard_text_contains_sorry_or_admit(shard);
    let DeclCone {
        source: cone_src,
        lines: cone_lines,
        dropped: cone_dropped,
        ..
    } = if allow_sorry {
        build_decl_cone(&active_src, shard)
    } else {
        audited_decl_cone(&active_src, shard)?
    };
    let dropped_note = |err_text: &str| cone_dropped_failure_note(err_text, &cone_dropped);
    let cone_file_display = file.display().to_string();
    // Shard diagnostics report cone lines; the user reads source lines.
    let at_source_lines = |text: &str| cone_source_positions(text, &cone_lines, &cone_file_display);
    let zygote_errors = |text: &str| cone_zygote_errors(text, &cone_lines, &cone_file_display);
    // A remote failure for the cone reports cone lines, which the server cannot map: add them at
    // source lines on top of the error, which stays the source of the chain.
    let at_source = |err: anyhow::Error, text: &str, is_fast: bool| -> anyhow::Error {
        match cone_remote_error(text, &cone_lines, &cone_file_display).filter(|_| !is_fast) {
            Some(mapped) => err.context(format!(
                "Remote shard check failed for `{target_decl}` at these source lines:\n{mapped}"
            )),
            None => err,
        }
    };
    let cone_clean_for_certification =
        splitter::audit_hygiene(&splitter::strip_lean_comments(&cone_src))
            .is_clean_for_certification();
    let clean_for_certification = split.hygiene.is_clean_for_certification();
    let allow_attested_cache_hit = clean_for_certification
        || (split.hygiene.is_clean_modulo_sorry() && cone_clean_for_certification);
    // Stat/split caches are not evidence of the identity in the current source.
    if active_src.is_empty() {
        active_src = fs::read_to_string(&active_file)?;
    }
    crate::phase_timing::record_active_span_since("split_and_hygiene", decl_prep_started);
    let attested = confirm_decl_identity_with_budget(
        &active_src,
        shard,
        canon_dir,
        &active_file,
        false,
        Some(*t0),
    )?;
    let expected_type_pair = [(
        attested.decl_name.clone(),
        attested.kernel_type_hash.clone(),
    )];
    let cas_lookup_started = Instant::now();
    let file_lean_args =
        crate::module_builder::try_resolve_lean_args_for_path(canon_dir, Some(&active_file))?;

    let shard_key = compute_shard_key_with_args(
        toolchain,
        shard,
        &file_lean_args,
        kernel_prov.shard_cache_digest().as_deref(),
    );
    let make_cache_hit_json = |coalesced: bool, elapsed_ms: u128| {
        let cached_consts =
            crate::shm_cache::lookup_distilled_constants(target_decl, &shard.signature_text);
        let feats = crate::matryoshka::parse_lean_stmt_features(target_decl, &shard.signature_text);
        let skel = crate::matryoshka::extract_tactic_skeleton(&shard.proof_text);
        let cached_proof_nodes = crate::shm_cache::lookup_distilled_proof_term_nodes(
            target_decl,
            &shard.signature_text,
        )
        .unwrap_or_else(|| {
            crate::matryoshka::estimate_decl_proof_term_nodes(
                target_decl,
                &shard.signature_text,
                &shard.proof_text,
            )
        });
        let mut hit_json = serde_json::json!({
            "status": "theorem_cache_hit",
            "decl": target_decl,
            "coalesced": coalesced,
            "shard_key": &shard_key,
            "interface_hash": &split.interface_hash,
            "prefix_env_hash": &shard.prefix_env_hash,
            "used_constants": cached_consts,
            "stmt_nodes": feats.stmt_nodes,
            "stmt_depth": feats.stmt_depth,
            "num_binders": feats.num_binders,
            "goal_head": feats.goal_head,
            "stmt_consts": feats.stmt_consts,
            "tactic_skeleton": skel,
            "proof_term_nodes": cached_proof_nodes,
            "compact_summary": format!("OK decl={} ms={} stage=cache_hit", target_decl, elapsed_ms),
            "estimated_tokens": 18,
            "elapsed_ms": elapsed_ms
        });
        insert_allow_sorry_fields(&mut hit_json, allow_sorry, false, &[]);
        kernel_prov.insert_json_fields(&mut hit_json);
        hit_json
    };

    if !allow_sorry && !clean_for_certification {
        let dirty_hit = allow_attested_cache_hit
            && !shard_has_sorry
            && db_warm_on_open
            && (store.has_attested_decl_receipt(
                &shard_key,
                "trusted",
                target_decl,
                &attested.kernel_type_hash,
            ) || store.has_attested_decl_receipt(
                &pack::client_attested_receipt_key(&shard_key),
                "trusted",
                target_decl,
                &attested.kernel_type_hash,
            ));
        crate::phase_timing::record_active_span_since("cas_lookup", cas_lookup_started);
        if dirty_hit {
            let elapsed_ms = t0.elapsed().as_millis();
            let out_json = make_cache_hit_json(false, elapsed_ms);
            if emit_stdout {
                if json_output {
                    println!("{}", serde_json::to_string_pretty(&out_json)?);
                } else {
                    println!(
                        "[turbo-lean] SHARD CACHE HIT `{}` (coalesced=false, {} ms)",
                        target_decl, elapsed_ms
                    );
                }
            }
            return Ok(out_json);
        }
        let elab_started = Instant::now();
        let (env_vars, _) = resolve_lake_env(store, canon_dir)?;
        let lean_bin = resolve_lean_bin(canon_dir)?;
        let (output, report) = crate::zygote::run_audited_lean_shard_at_with_full_report(
            &store.root,
            &store.fast_staging_dir(),
            Path::new(&lean_bin),
            &env_vars,
            Some(canon_dir),
            None,
            &cone_src,
            &HashSet::from([shard.rooted_name()]),
            false,
            false,
            &expected_type_pair,
            &file_lean_args,
            Some(crate::zygote::remaining_timeout_ms(None, *t0)),
        )?;
        if !(output.status.success() && !report.used_sorry && report.sorry_decls.is_empty()) {
            let combined_err = at_source_lines(&format!(
                "{}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            ));
            anyhow::bail!(
                "{}Soundness audit failed for `{target_decl}`: {combined_err}",
                dropped_note(&combined_err)
            );
        }
        let mut verified_via_fast_olean = false;
        let rooted_target = shard.rooted_name();
        let prefix = active_src
            .lines()
            .take(shard.start_line.saturating_sub(1))
            .collect::<Vec<_>>()
            .join("\n");
        if !splitter::audit_hygiene(&splitter::strip_lean_comments(&prefix)).has_sorry
            && !split.hygiene.has_unsafe
            && !split.hygiene.has_extern_or_implemented_by
            && !split
                .hygiene
                .flagged_items
                .iter()
                .any(|item| item.ends_with(": csimp"))
        {
            if let Some(outline_plan) =
                splitter::build_prefix_outline_plan_with_split(&active_src, split, &rooted_target)
            {
                let local_lean_path = resolve_remote_lean_path(canon_dir, Some(&env_vars));
                let orig_display = file.display().to_string();
                if let Ok((outline_dir, outline_mod)) = crate::zygote::ensure_prefix_outline_olean(
                    store,
                    toolchain,
                    &local_lean_path,
                    &env_vars,
                    Path::new(&lean_bin),
                    &outline_plan.outline_source,
                    &orig_display,
                    &file_lean_args,
                ) {
                    let delta_lp = if local_lean_path.is_empty() {
                        outline_dir.to_string_lossy().into_owned()
                    } else {
                        format!("{}:{}", outline_dir.display(), local_lean_path)
                    };
                    let delta_src = outline_plan.render_delta_shard_source(&outline_mod);
                    let mut delta_ev = env_vars.clone();
                    delta_ev.insert("LEAN_PATH".to_string(), delta_lp.clone());
                    let stub_targets = vec![rooted_target.clone()];
                    if let Ok(reply) = crate::zygote::eval_with_zygote_pool_for_targets_and_stubs(
                        store,
                        toolchain,
                        &delta_lp,
                        &delta_ev,
                        Path::new(&lean_bin),
                        &delta_src,
                        &stub_targets,
                        &outline_plan.outline_stubs,
                        Some(crate::zygote::remaining_timeout_ms(None, *t0)),
                        &file_lean_args,
                    ) {
                        if reply.import_ok
                            && reply.ok
                            && !reply.crashed
                            && !reply.timed_out
                            && crate::zygote::verify_attested_decl_types(
                                &reply.decl_types,
                                &expected_type_pair,
                            )
                            .is_ok()
                        {
                            verified_via_fast_olean = true;
                        }
                    }
                }
            }
        }
        let mut result = serde_json::json!({
            "status": "theorem_verified",
            "decl": target_decl,
            "shard_key": shard_key,
            "fast_olean_import": verified_via_fast_olean,
            "elapsed_ms": t0.elapsed().as_millis(),
            "compact_summary": format!("OK decl={target_decl} stage=kernel_audit"),
        });
        insert_allow_sorry_fields(&mut result, false, false, &[]);
        kernel_prov.insert_json_fields(&mut result);
        crate::phase_timing::record_active_span_since("elaboration", elab_started);
        if emit_stdout {
            if json_output {
                println!("{}", serde_json::to_string_pretty(&result)?);
            } else {
                println!("[turbo-lean] VERIFIED `{target_decl}` (kernel audit)");
            }
        }
        return Ok(result);
    }

    if allow_sorry {
        // Under `--allow-sorry`, a clean sibling shard may still hit `TheoremProofCAS`,
        // whereas any modulo-sorry check runs in-process without touching singleflight or CAS.
        // Always route `allow_sorry` through this branch even when `file` itself is lexically
        // `sorry`-free so a transitive `sorryAx` dependency from an imported workspace module
        // is reported as `verified_modulo_sorry` (and never cached in `TheoremProofCAS`).
        let sorry_clean_hit = !shard_has_sorry
            && allow_attested_cache_hit
            && db_warm_on_open
            && store.has_attested_decl_receipt(
                &shard_key,
                "trusted",
                target_decl,
                &attested.kernel_type_hash,
            );
        crate::phase_timing::record_active_span_since("cas_lookup", cas_lookup_started);
        if sorry_clean_hit {
            let elapsed_ms = t0.elapsed().as_millis();
            let out_json = make_cache_hit_json(false, elapsed_ms);
            if emit_stdout {
                if json_output {
                    println!("{}", serde_json::to_string_pretty(&out_json)?);
                } else {
                    println!(
                        "[turbo-lean] SHARD CACHE HIT `{}` (coalesced=false, {} ms)",
                        target_decl, elapsed_ms
                    );
                }
            }
            return Ok(out_json);
        }

        let t0 = &prewarm_local_check_zygote(store, canon_dir, toolchain, t0)?;
        let elab_started = Instant::now();
        let rooted_target = shard.rooted_name();
        let single_set = HashSet::from([rooted_target.clone()]);
        let full_shard_src = cone_src.clone();
        let (env_vars, env_cache_hit) = resolve_lake_env(store, canon_dir)?;
        let lean_bin = resolve_lean_bin(canon_dir)?;
        let local_lean_path = resolve_remote_lean_path(canon_dir, Some(&env_vars));
        let mut stub_targets: Vec<String> = single_set.iter().cloned().collect();
        stub_targets.sort();

        let mut verified_via_zygote = false;
        let mut zygote_env_cache_hit = false;
        let mut zygote_import_us = 0u64;
        let mut zygote_elab_us = 0u64;
        let mut heartbeats_used = 0u64;
        let mut proof_term_nodes = 0u64;
        let mut rss_delta_mb = 0i64;
        let mut peak_rss_mb = crate::zygote::measure_process_rss_mb(std::process::id());
        let mut used_constants: Vec<String> = Vec::new();
        let mut used_sorry = shard_has_sorry;
        let mut sorry_decls: Vec<String> = Vec::new();

        let reply = crate::zygote::eval_with_zygote_pool_for_targets_modulo_sorry(
            store,
            toolchain,
            &local_lean_path,
            &env_vars,
            Path::new(&lean_bin),
            &full_shard_src,
            &stub_targets,
            Some(crate::zygote::remaining_timeout_ms(None, *t0)),
            &file_lean_args,
            true,
        )
        .with_context(|| {
            format!(
                "Zygote check failed for `{}` in {} (lines {}..={})",
                target_decl,
                file.display(),
                shard.start_line,
                shard.end_line
            )
        })?;
        let c_abi_sound = unsafe {
            crate::splitter::turbo_spec_is_sound_decl_summary(0, 0, 0, if reply.ok { 0 } else { 1 })
                != 0
        };
        if reply.import_ok && reply.ok && !reply.crashed && !reply.timed_out && c_abi_sound {
            crate::zygote::verify_attested_decl_types(&reply.decl_types, &expected_type_pair)?;
            verified_via_zygote = true;
            zygote_env_cache_hit = reply.env_cache_hit;
            zygote_import_us = reply.import_us;
            zygote_elab_us = reply.elab_us;
            heartbeats_used = reply.heartbeats;
            proof_term_nodes = reply.proof_term_nodes;
            rss_delta_mb = reply.rss_delta_mb;
            peak_rss_mb = peak_rss_mb.max(reply.peak_rss_mb);
            used_constants = reply.used_constants;
            used_sorry |= reply.used_sorry || !reply.sorry_decls.is_empty();
            sorry_decls = reply.sorry_decls;
        } else if reply.crashed || reply.timed_out || reply.import_ok {
            let raw_err = zygote_errors(&reply.errors.join("\n"));
            let m_diags = extract_mismatch_diagnostics(&raw_err);
            let m_suffix = format_mismatch_diagnostics_summary(&m_diags);
            let h_fmt = crate::zygote::format_hotspot_diagnostics(
                &reply.timeout_hotspots,
                &reply.simp_hotspots,
            );
            let h_suffix = if h_fmt.is_empty() {
                String::new()
            } else {
                format!("\n{}", at_source_lines(&h_fmt))
            };
            anyhow::bail!(
                "{}lean check failed for `{}` in {} (lines {}..={}):\n{}{}{}",
                dropped_note(&raw_err),
                target_decl,
                file.display(),
                shard.start_line,
                shard.end_line,
                raw_err,
                m_suffix,
                h_suffix
            );
        }

        if !verified_via_zygote {
            let default_stack = env_vars
                .get("LEAN_STACK_SIZE_KB")
                .cloned()
                .or_else(|| std::env::var("LEAN_STACK_SIZE_KB").ok())
                .unwrap_or_else(|| "262144".to_string());
            let mut fallback_env = env_vars.clone();
            fallback_env.insert("LEAN_STACK_SIZE_KB".to_string(), default_stack);
            let (out, audit_rep) = crate::zygote::run_audited_lean_shard_with_sorry_report(
                store,
                Path::new(&lean_bin),
                &fallback_env,
                Some(canon_dir),
                &full_shard_src,
                &single_set,
                &expected_type_pair,
                &file_lean_args,
                Some(crate::zygote::remaining_timeout_ms(None, *t0)),
                true,
            )
            .with_context(|| {
                format!(
                    "Shard check failed for `{}` in {} (lines {}..={})",
                    target_decl,
                    file.display(),
                    shard.start_line,
                    shard.end_line
                )
            })?;
            if !out.status.success() {
                let orig_display = file.display().to_string();
                let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
                let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
                let combined_err = at_source_lines(&format!("{}\n{}", stdout, stderr));
                let m_diags = extract_mismatch_diagnostics(&combined_err);
                let m_suffix = format_mismatch_diagnostics_summary(&m_diags);
                let h_suffix = at_source_lines(&maybe_append_hotspot_diagnostics_for_source(
                    store,
                    toolchain,
                    &local_lean_path,
                    &fallback_env,
                    Path::new(&lean_bin),
                    &full_shard_src,
                    Some(&orig_display),
                    &file_lean_args,
                    &combined_err,
                ));
                anyhow::bail!(
                    "{}Shard check failed for `{}` in {} (lines {}..={}):\n{}{}{}",
                    dropped_note(&combined_err),
                    target_decl,
                    orig_display,
                    shard.start_line,
                    shard.end_line,
                    combined_err,
                    m_suffix,
                    h_suffix
                );
            }
            used_sorry |= audit_rep.used_sorry || !audit_rep.sorry_decls.is_empty();
            sorry_decls = audit_rep.sorry_decls;
        }

        if used_sorry && sorry_decls.is_empty() {
            sorry_decls.push(target_decl.to_string());
        }
        sorry_decls.sort();
        sorry_decls.dedup();

        let dur_ms = t0.elapsed().as_millis() as i64;
        if !used_sorry
            && !shard_has_sorry
            && sorry_decls.is_empty()
            && split.hygiene.is_clean_for_certification()
        {
            let receipt = make_attested_shard_receipt_bytes(
                target_decl,
                &shard.prefix_env_hash,
                &shard.stmt_hash,
                &shard.proof_hash,
                db::now_unix(),
                Some(&attested.kernel_type_hash),
            )?;
            store.batch_publish_theorem_shards(
                toolchain,
                "trusted",
                &[(
                    shard_key.clone(),
                    target_decl.to_string(),
                    receipt,
                    dur_ms.max(1),
                )],
            )?;
        }

        if proof_term_nodes == 0 {
            proof_term_nodes = crate::matryoshka::estimate_decl_proof_term_nodes(
                target_decl,
                &shard.signature_text,
                &shard.proof_text,
            );
        }
        let stmt_feats =
            crate::matryoshka::parse_lean_stmt_features(target_decl, &shard.signature_text);
        let tactic_skeleton = crate::matryoshka::extract_tactic_skeleton(&shard.proof_text);
        let status_str = if used_sorry {
            "verified_modulo_sorry"
        } else {
            "theorem_verified"
        };
        let compact_summary = if used_sorry {
            format!(
                "MODULO_SORRY decl={} sorry_count={} ms={} hbs={}",
                target_decl,
                sorry_decls.len(),
                dur_ms,
                heartbeats_used
            )
        } else {
            format!(
                "OK decl={} ms={} hbs={} stage={}",
                target_decl,
                dur_ms,
                heartbeats_used,
                if verified_via_zygote {
                    "zygote"
                } else {
                    "lean"
                }
            )
        };
        let mut out_json = serde_json::json!({
            "status": status_str,
            "allow_sorry": true,
            "used_sorry": used_sorry,
            "sorry_count": sorry_decls.len(),
            "sorry_decls": sorry_decls,
            "decl": target_decl,
            "shard_key": shard_key,
            "lake_env_cache_hit": env_cache_hit,
            "fast_olean_import": false,
            "zygote_used": verified_via_zygote,
            "zygote_env_cache_hit": zygote_env_cache_hit,
            "zygote_import_us": zygote_import_us,
            "zygote_elab_us": zygote_elab_us,
            "heartbeats_used": heartbeats_used,
            "proof_term_nodes": proof_term_nodes,
            "used_constants": used_constants,
            "stmt_nodes": stmt_feats.stmt_nodes,
            "stmt_depth": stmt_feats.stmt_depth,
            "num_binders": stmt_feats.num_binders,
            "goal_head": stmt_feats.goal_head,
            "stmt_consts": stmt_feats.stmt_consts,
            "tactic_skeleton": tactic_skeleton,
            "rss_delta_mb": rss_delta_mb,
            "peak_rss_mb": peak_rss_mb,
            "accelerator_assisted": false,
            "winning_accelerator": serde_json::Value::Null,
            "fission_cached_subshards": 0,
            "fission_verified_subshards": 0,
            "interface_hash": split.interface_hash,
            "prefix_env_hash": shard.prefix_env_hash,
            "total_shards_in_file": split.shards.len(),
            "compact_summary": compact_summary,
            "estimated_tokens": 18,
            "elapsed_ms": dur_ms
        });
        kernel_prov.insert_json_fields(&mut out_json);
        crate::phase_timing::record_active_span_since("elaboration", elab_started);
        if emit_stdout {
            if json_output {
                println!("{}", serde_json::to_string_pretty(&out_json)?);
            } else if used_sorry {
                println!(
                    "[turbo-lean] VERIFIED MODULO SORRY `{}` ({} sorry decl(s): [{}], {} ms)",
                    target_decl,
                    sorry_decls.len(),
                    sorry_decls.join(", "),
                    dur_ms
                );
            } else {
                println!(
                    "[turbo-lean] SHARD VERIFIED `{}` ({}/{} shards in file, env_cache_hit={}, fast_olean=false, zygote={}, interface_hash={}.., {} ms)",
                    target_decl,
                    1,
                    split.shards.len(),
                    env_cache_hit,
                    verified_via_zygote,
                    &split.interface_hash[..12],
                    dur_ms
                );
            }
        }
        return Ok(out_json);
    }

    if split.hygiene.is_clean_for_certification() {
        if let Some(remote_url) = remote_http {
            let remote_local_hit = db_warm_on_open
                && (store.has_attested_decl_receipt(
                    &shard_key,
                    "trusted",
                    target_decl,
                    &attested.kernel_type_hash,
                ) || store.has_attested_decl_receipt(
                    &pack::client_attested_receipt_key(&shard_key),
                    "trusted",
                    target_decl,
                    &attested.kernel_type_hash,
                ));
            crate::phase_timing::record_active_span_since("cas_lookup", cas_lookup_started);
            if remote_local_hit {
                let elapsed_ms = t0.elapsed().as_millis();
                let out_json = make_cache_hit_json(false, elapsed_ms);
                if emit_stdout {
                    if json_output {
                        println!("{}", serde_json::to_string_pretty(&out_json)?);
                    } else {
                        println!(
                            "[turbo-lean] SHARD CACHE HIT `{}` (coalesced=false, {} ms)",
                            target_decl, elapsed_ms
                        );
                    }
                }
                return Ok(out_json);
            }
            let elab_started = Instant::now();
            if active_src.is_empty() {
                active_src = fs::read_to_string(&active_file)
                    .with_context(|| format!("Failed to read {}", active_file.display()))?;
            }
            let canon_file = if active_file == resolved_file {
                canon_resolved_initial.to_path_buf()
            } else {
                active_file
                    .canonicalize()
                    .unwrap_or_else(|_| active_file.clone())
            };
            let rooted_target = shard.rooted_name();
            let single_set = HashSet::from([rooted_target.clone()]);
            let fast_olean_src = if split.shards.len() <= 1 {
                None
            } else {
                resolve_replayed_prebuilt_module_import(store, canon_dir, &canon_file).and_then(
                    |mod_imp| {
                        splitter::build_fast_olean_shard_source_with_split(
                            &active_src,
                            split,
                            &mod_imp,
                            &single_set,
                        )
                    },
                )
            };
            let endpoint = format!("{}/check-shard", remote_url.trim_end_matches('/'));
            let cached_env = if db_warm_on_open {
                let env_key = TurboStore::compute_lake_env_key(canon_dir);
                store.get_lake_env(&env_key).ok().flatten()
            } else {
                None
            };
            let local_lean_path = resolve_remote_lean_path(canon_dir, cached_env.as_ref());

            let fast_candidates: Vec<(&str, bool)> = fast_olean_src
                .as_ref()
                .map(|src| vec![(src.as_str(), true)])
                .unwrap_or_default();

            let mut resp_json = serde_json::Value::Null;
            let mut remote_status = String::from("unknown");
            let mut fast_olean_used = false;
            let mut last_err: Option<anyhow::Error> = None;

            let full_shard_src: String;
            let mut candidates = fast_candidates;
            if candidates.is_empty() {
                full_shard_src = cone_src.clone();
                candidates.push((full_shard_src.as_str(), false));
            }

            let effective_remote_args =
                crate::module_builder::validate_effective_lean_args(&file_lean_args)?;
            for (cand_src, is_fast) in &candidates {
                let is_fast = *is_fast;
                let req_body = serde_json::to_vec(&pack::CheckShardHttpRequest {
                    decl: target_decl.to_string(),
                    shard_key: shard_key.clone(),
                    shard_source: (*cand_src).to_string(),
                    interface_hash: split.interface_hash.clone(),
                    prefix_env_hash: shard.prefix_env_hash.clone(),
                    stmt_hash: shard.stmt_hash.clone(),
                    proof_hash: shard.proof_hash.clone(),
                    toolchain: toolchain.to_string(),
                    lean_path: local_lean_path.clone(),
                    skip_cas_lock: false,
                    allowed_axioms: Some(splitter::extra_allowed_axiom_patterns()),
                    lean_args: effective_remote_args.clone(),
                    targets: vec![rooted_target.clone()],
                    expected_kernel_type_hash: Some(attested.kernel_type_hash.clone()),
                })?;
                match pack::http_request("POST", &endpoint, "application/json", &req_body) {
                    Ok(resp_bytes) => {
                        match serde_json::from_slice::<serde_json::Value>(&resp_bytes) {
                            Ok(rj) => {
                                let st = rj
                                    .get("status")
                                    .and_then(|v| v.as_str())
                                    .unwrap_or("unknown")
                                    .to_string();
                                if st == "remote_theorem_verified"
                                    || st == "remote_theorem_cache_hit"
                                {
                                    let remote_type_ok = rj
                                        .get("kernel_type_hash")
                                        .and_then(|v| v.as_str())
                                        .is_some_and(|h| h == attested.kernel_type_hash)
                                        || rj
                                            .get("decl_types")
                                            .and_then(|v| {
                                                serde_json::from_value::<
                                                    std::collections::BTreeMap<String, String>,
                                                >(
                                                    v.clone()
                                                )
                                                .ok()
                                            })
                                            .is_some_and(|m| {
                                                crate::zygote::verify_attested_decl_types(
                                                    &m,
                                                    &expected_type_pair,
                                                )
                                                .is_ok()
                                            });
                                    if remote_type_ok {
                                        resp_json = rj;
                                        remote_status = st;
                                        fast_olean_used = is_fast;
                                        last_err = None;
                                        break;
                                    }
                                    last_err = Some(anyhow::anyhow!(
                                        "Remote shard check for `{target_decl}` on {endpoint} missed or mismatched `kernel_type_hash`"
                                    ));
                                } else {
                                    let err = anyhow::anyhow!(
                                        "Remote shard check failed on {}: {}",
                                        endpoint,
                                        rj
                                    );
                                    last_err = Some(at_source(err, &rj.to_string(), is_fast));
                                }
                            }
                            Err(e) => {
                                last_err = Some(anyhow::anyhow!(
                                    "Remote shard check on {endpoint} returned invalid JSON: {e}"
                                ));
                            }
                        }
                    }
                    Err(e) => {
                        let text = format!("{e:#}");
                        last_err = Some(at_source(e, &text, is_fast));
                    }
                }
            }
            if last_err.is_some() && !candidates.iter().any(|(_, is_fast)| !*is_fast) {
                let fallback_src = cone_src.clone();
                let req_body = serde_json::to_vec(&pack::CheckShardHttpRequest {
                    decl: target_decl.to_string(),
                    shard_key: shard_key.clone(),
                    shard_source: fallback_src,
                    interface_hash: split.interface_hash.clone(),
                    prefix_env_hash: shard.prefix_env_hash.clone(),
                    stmt_hash: shard.stmt_hash.clone(),
                    proof_hash: shard.proof_hash.clone(),
                    toolchain: toolchain.to_string(),
                    lean_path: local_lean_path.clone(),
                    skip_cas_lock: false,
                    allowed_axioms: Some(splitter::extra_allowed_axiom_patterns()),
                    lean_args: effective_remote_args,
                    targets: vec![rooted_target],
                    expected_kernel_type_hash: Some(attested.kernel_type_hash.clone()),
                })?;
                if let Ok(resp_bytes) =
                    pack::http_request("POST", &endpoint, "application/json", &req_body)
                {
                    if let Ok(rj) = serde_json::from_slice::<serde_json::Value>(&resp_bytes) {
                        let st = rj
                            .get("status")
                            .and_then(|v| v.as_str())
                            .unwrap_or("unknown")
                            .to_string();
                        let remote_type_ok = rj
                            .get("kernel_type_hash")
                            .and_then(|v| v.as_str())
                            .is_some_and(|h| h == attested.kernel_type_hash)
                            || rj
                                .get("decl_types")
                                .and_then(|v| {
                                    serde_json::from_value::<
                                        std::collections::BTreeMap<String, String>,
                                    >(v.clone())
                                    .ok()
                                })
                                .is_some_and(|m| {
                                    crate::zygote::verify_attested_decl_types(
                                        &m,
                                        &expected_type_pair,
                                    )
                                    .is_ok()
                                });
                        if (st == "remote_theorem_verified" || st == "remote_theorem_cache_hit")
                            && remote_type_ok
                        {
                            resp_json = rj;
                            remote_status = st;
                            fast_olean_used = false;
                            last_err = None;
                        }
                    }
                }
            }
            if let Some(err) = last_err {
                return Err(err);
            }

            let dur_ms = t0.elapsed().as_millis() as i64;
            let server_elapsed_ms = resp_json
                .get("server_elapsed_ms")
                .and_then(|v| v.as_u64())
                .unwrap_or(0);
            let receipt = make_attested_shard_receipt_bytes(
                target_decl,
                &shard.prefix_env_hash,
                &shard.stmt_hash,
                &shard.proof_hash,
                db::now_unix(),
                Some(&attested.kernel_type_hash),
            )?;
            store.batch_publish_theorem_shards(
                toolchain,
                "trusted",
                &[(
                    shard_key.clone(),
                    target_decl.to_string(),
                    receipt,
                    (server_elapsed_ms as i64).max(dur_ms),
                )],
            )?;

            let (_, out_json) = emit_remote_decl_result(
                json_output,
                emit_stdout,
                kernel_prov,
                &resp_json,
                &remote_status,
                target_decl,
                &shard_key,
                remote_url,
                fast_olean_used,
                &split.interface_hash,
                &shard.prefix_env_hash,
                split.shards.len(),
                dur_ms,
            )?;
            crate::phase_timing::record_active_span_since("elaboration", elab_started);
            return Ok(out_json);
        }
    }

    anyhow::ensure!(
        split.hygiene.is_clean_for_certification(),
        "Internal invariant violation: dirty file reached TheoremProofCAS path for `{target_decl}`"
    );

    let local_client_hit = !shard_has_sorry
        && db_warm_on_open
        && store.has_attested_decl_receipt(
            &pack::client_attested_receipt_key(&shard_key),
            "trusted",
            target_decl,
            &attested.kernel_type_hash,
        );
    crate::phase_timing::record_active_span_since("cas_lookup", cas_lookup_started);
    if local_client_hit {
        let elapsed_ms = t0.elapsed().as_millis();
        let out_json = make_cache_hit_json(false, elapsed_ms);
        if emit_stdout {
            if json_output {
                println!("{}", serde_json::to_string_pretty(&out_json)?);
            } else {
                println!(
                    "[turbo-lean] SHARD CACHE HIT `{}` (coalesced=false, {} ms)",
                    target_decl, elapsed_ms
                );
            }
        }
        return Ok(out_json);
    }

    let t0 = &prewarm_local_check_zygote(store, canon_dir, toolchain, t0)?;
    let sf_lookup_started = Instant::now();
    let singleflight_outcome =
        match store.acquire_singleflight(&shard_key, toolchain, "theorem_shard", "trusted")? {
            SingleflightOutcome::CacheHit { outputs, coalesced } => {
                if store.outputs_have_attested_decl_receipt(
                    &outputs,
                    target_decl,
                    &attested.kernel_type_hash,
                ) {
                    SingleflightOutcome::CacheHit { outputs, coalesced }
                } else {
                    store.invalidate_action_for_reattestation(&shard_key)?;
                    store.acquire_singleflight(&shard_key, toolchain, "theorem_shard", "trusted")?
                }
            }
            other => other,
        };
    crate::phase_timing::record_active_span_since("cas_lookup", sf_lookup_started);

    match singleflight_outcome {
        SingleflightOutcome::CacheHit { coalesced, .. } => {
            let elapsed_ms = t0.elapsed().as_millis();
            let out_json = make_cache_hit_json(coalesced, elapsed_ms);
            if emit_stdout {
                if json_output {
                    println!("{}", serde_json::to_string_pretty(&out_json)?);
                } else {
                    println!(
                        "[turbo-lean] SHARD CACHE HIT `{}` (coalesced={}, {} ms)",
                        target_decl, coalesced, elapsed_ms
                    );
                }
            }
            Ok(out_json)
        }
        SingleflightOutcome::Leader(lease) => {
            let elab_started = Instant::now();
            let same_as_initial = active_file == resolved_file;
            let canon_file = if same_as_initial {
                canon_resolved_initial.to_path_buf()
            } else {
                active_file
                    .canonicalize()
                    .unwrap_or_else(|_| active_file.clone())
            };
            let rooted_target = shard.rooted_name();
            let single_set = HashSet::from([rooted_target.clone()]);

            let proj_build_verified = !(known_modified_vs_head && same_as_initial)
                && split.hygiene.is_clean_for_certification()
                && cached_file_blake3
                    .as_deref()
                    .map(|h| is_file_hash_verified_in_lake_build(canon_dir, &canon_file, h))
                    .unwrap_or_else(|| {
                        if active_src.is_empty() {
                            active_src = fs::read_to_string(&active_file).unwrap_or_default();
                        }
                        is_file_verified_in_lake_build(canon_dir, &canon_file, &active_src)
                    });
            let prebuilt_mod =
                resolve_replayed_prebuilt_module_import(store, canon_dir, &canon_file);
            let mut verified_via_fast_olean = if proj_build_verified {
                if let (Some(ref mod_imp), Ok(cfg)) = (
                    &prebuilt_mod,
                    crate::module_builder::resolve_project_config(canon_dir),
                ) {
                    let lp = resolve_remote_lean_path(canon_dir, None);
                    crate::zygote::audit_compiled_shard_module_with_zygote(
                        store,
                        &cfg,
                        mod_imp,
                        &lp,
                        &[],
                        &[],
                        &single_set,
                        &expected_type_pair,
                        false,
                    )
                    .is_ok()
                } else {
                    false
                }
            } else {
                false
            };
            let mut verified_via_zygote = verified_via_fast_olean;
            let mut zygote_env_cache_hit = verified_via_fast_olean;
            let mut zygote_import_us = 0u64;
            let mut zygote_elab_us = 0u64;
            let mut heartbeats_used = 0u64;
            let mut proof_term_nodes = 0u64;
            let mut rss_delta_mb = 0i64;
            let mut peak_rss_mb = if verified_via_fast_olean {
                0
            } else {
                crate::zygote::measure_process_rss_mb(std::process::id())
            };
            let mut used_constants: Vec<String> = Vec::new();
            let mut fission_cached_subshards = 0usize;
            let mut fission_verified_subshards = 0usize;
            let mut accelerator_assisted = false;
            let mut winning_accelerator: Option<String> = None;

            let fast_lib_dir = canon_dir.join(".lake/build/lib/lean");
            let has_pkg_lib_dir = canon_dir.join(".lake/packages").is_dir();
            let fast_local_zygote_url = if !verified_via_zygote {
                let mut fast_ev = HashMap::new();
                if fast_lib_dir.exists() || has_pkg_lib_dir {
                    fast_ev.insert(
                        "LEAN_PATH".to_string(),
                        resolve_remote_lean_path(canon_dir, None),
                    );
                }
                pack::ensure_local_zygote_daemon(store, &fast_ev)
            } else {
                None
            };
            let (mut env_vars, mut env_cache_hit, mut lean_bin, local_lean_path) =
                if verified_via_zygote {
                    (
                        HashMap::new(),
                        db_warm_on_open,
                        resolve_lean_bin(canon_dir)?,
                        String::new(),
                    )
                } else if fast_lib_dir.exists()
                    || has_pkg_lib_dir
                    || fast_local_zygote_url.is_some()
                {
                    let lp = resolve_remote_lean_path(canon_dir, None);
                    let mut fast_ev = HashMap::new();
                    fast_ev.insert("LEAN_PATH".to_string(), lp.clone());
                    (fast_ev, db_warm_on_open, resolve_lean_bin(canon_dir)?, lp)
                } else {
                    let (ev, ech) = resolve_lake_env(store, canon_dir)?;
                    let lb = resolve_lean_bin(canon_dir)?;
                    let lp = resolve_remote_lean_path(canon_dir, Some(&ev));
                    (ev, ech, lb, lp)
                };

            if !verified_via_zygote && active_src.is_empty() {
                active_src = fs::read_to_string(&active_file)
                    .with_context(|| format!("Failed to read {}", active_file.display()))?;
            }

            let decl_src = if verified_via_zygote {
                String::new()
            } else {
                extract_decl_source_from_file(&active_src, shard)
            };
            let fission_sub_shards: Vec<splitter::FissionSubShard> =
                if !verified_via_zygote && decl_src.contains("have ") {
                    splitter::fission_theorem_have_blocks(&decl_src, &shard.name)
                } else {
                    Vec::new()
                };

            // Closed-Loop Incremental `FissionPlan` Replay:
            // When at least 1 prior `have` cut or conclusion sub-shard is already verified in CAS
            // under this exact `(toolchain, prefix_env_hash)`, skip re-elaborating cached sub-shards
            // and verify only the uncached/edited sub-shard(s) via `ZygoteWorker` (`0 sorryAx`).
            if !verified_via_zygote && fission_sub_shards.len() >= 2 {
                let fission_keys: Vec<String> = fission_sub_shards
                    .iter()
                    .map(|s| {
                        compute_fission_store_key_with_args(
                            toolchain,
                            &shard.prefix_env_hash,
                            &s.sub_shard_key,
                            &file_lean_args,
                        )
                    })
                    .collect();
                let cached_subs: HashMap<String, String> = store
                    .batch_get_theorem_shards_readonly(&fission_keys, "trusted")
                    .unwrap_or_default()
                    .into_iter()
                    .filter(|(_, bh)| subshard_receipt_provenance_ok(store, bh))
                    .collect();
                let fission_cold_enabled = std::env::var("TURBO_LEAN_FISSION_COLD").as_deref()
                    == Ok("1")
                    || crate::shm_cache::MemoryBudgetGovernor::detect().is_low_memory_mode();
                if !cached_subs.is_empty() || fission_cold_enabled {
                    if env_vars.len() <= 1 {
                        let (ev, ech) = resolve_lake_env(store, canon_dir)?;
                        lean_bin = resolve_lean_bin(canon_dir)?;
                        env_vars = ev;
                        env_cache_hit = ech;
                    }
                    let full_shard_src = cone_src.clone();
                    let (prefix_src, closing_suffix) = if !decl_src.is_empty() {
                        if let Some(pos) = full_shard_src.rfind(&decl_src) {
                            (
                                full_shard_src[..pos].to_string(),
                                full_shard_src[pos + decl_src.len()..].to_string(),
                            )
                        } else {
                            (String::new(), String::new())
                        }
                    } else {
                        (String::new(), String::new())
                    };
                    let stub_sig = if closing_suffix.trim().is_empty() {
                        format!("{} := sorry", shard.signature_text.trim_end())
                    } else {
                        format!(
                            "{} := sorry\n{}",
                            shard.signature_text.trim_end(),
                            closing_suffix.trim_start()
                        )
                    };
                    let prefix_type_matches = !shard.signature_text.trim().is_empty()
                        && crate::zygote::probe_stub_decl_types_via_zygote(
                            store,
                            toolchain,
                            &local_lean_path,
                            &env_vars,
                            Path::new(&lean_bin),
                            &prefix_src,
                            &stub_sig,
                            &file_lean_args,
                            None,
                        )
                        .is_ok_and(|rep| {
                            rep.import_ok
                                && rep.ok
                                && crate::zygote::verify_attested_decl_types(
                                    &rep.decl_types,
                                    &expected_type_pair,
                                )
                                .is_ok()
                        });

                    let mut cached_hits = 0;
                    let mut uncached_subs: Vec<(&splitter::FissionSubShard, &String, String)> =
                        Vec::new();
                    if prefix_type_matches {
                        for (sub, f_key) in fission_sub_shards.iter().zip(fission_keys.iter()) {
                            if cached_subs.contains_key(f_key) {
                                cached_hits += 1;
                            } else {
                                let sub_decl_full = if closing_suffix.trim().is_empty() {
                                    sub.sub_decl_source.clone()
                                } else {
                                    format!(
                                        "{}\n{}",
                                        sub.sub_decl_source,
                                        closing_suffix.trim_start()
                                    )
                                };
                                uncached_subs.push((sub, f_key, sub_decl_full));
                            }
                        }
                    }

                    if prefix_type_matches && uncached_subs.is_empty() {
                        fission_cached_subshards = cached_hits;
                        fission_verified_subshards = 0;
                        verified_via_zygote = true;
                        accelerator_assisted = true;
                        winning_accelerator = Some("builtin:cut-fission".to_string());
                    } else if prefix_type_matches {
                        let batch_t0 = Instant::now();
                        let uncached_decl_texts: Vec<String> = uncached_subs
                            .iter()
                            .map(|(_, _, full_txt)| full_txt.clone())
                            .collect();
                        if let Ok(reply) = crate::zygote::eval_subshards_batch_via_zygote(
                            store,
                            toolchain,
                            &local_lean_path,
                            &env_vars,
                            Path::new(&lean_bin),
                            &prefix_src,
                            &uncached_decl_texts,
                            &file_lean_args,
                        ) {
                            let c_abi_sound = unsafe {
                                crate::splitter::turbo_spec_is_sound_decl_summary(
                                    0,
                                    0,
                                    0,
                                    if reply.ok { 0 } else { 1 },
                                ) != 0
                            };
                            if reply.import_ok && reply.ok && c_abi_sound {
                                let per_sub_dur_ms = ((batch_t0.elapsed().as_millis() as i64)
                                    / (uncached_subs.len() as i64).max(1))
                                .max(1);
                                zygote_env_cache_hit |= reply.env_cache_hit;
                                zygote_import_us += reply.import_us;
                                zygote_elab_us += reply.elab_us;
                                heartbeats_used += reply.heartbeats;
                                proof_term_nodes += reply.proof_term_nodes;
                                rss_delta_mb = rss_delta_mb.max(reply.rss_delta_mb);
                                peak_rss_mb = peak_rss_mb.max(reply.peak_rss_mb);
                                for c in reply.used_constants {
                                    if !used_constants.contains(&c) {
                                        used_constants.push(c);
                                    }
                                }
                                let now_ts = db::now_unix();
                                let mut newly_verified_subshards: Vec<(
                                    String,
                                    String,
                                    Vec<u8>,
                                    i64,
                                )> = Vec::with_capacity(uncached_subs.len());
                                for (sub, f_key, _) in &uncached_subs {
                                    let sub_hash = blake3::hash(sub.sub_decl_source.as_bytes())
                                        .to_hex()
                                        .to_string();
                                    let receipt_bytes = serde_json::to_vec(&serde_json::json!({
                                        "decl": sub.step_label,
                                        "parent_decl": target_decl,
                                        "sub_shard_key": sub.sub_shard_key,
                                        "prefix_env_hash": shard.prefix_env_hash,
                                        "stmt_hash": sub_hash,
                                        "proof_hash": sub_hash,
                                        "verified_at": now_ts,
                                        "scanner_version": crate::zygote::ZYGOTE_SCANNER_VERSION,
                                        "replay_version": crate::zygote::ZYGOTE_REPLAY_VERSION,
                                    }))?;
                                    newly_verified_subshards.push((
                                        (*f_key).clone(),
                                        sub.step_label.clone(),
                                        receipt_bytes,
                                        per_sub_dur_ms,
                                    ));
                                }
                                store.batch_put_theorem_shards(
                                    toolchain,
                                    &newly_verified_subshards,
                                )?;
                                fission_cached_subshards = cached_hits;
                                fission_verified_subshards = uncached_subs.len();
                                verified_via_zygote = true;
                                accelerator_assisted = true;
                                winning_accelerator = Some("builtin:cut-fission".to_string());
                            }
                        }
                    }
                }
            }

            let fast_olean_src = if verified_via_zygote {
                None
            } else {
                prebuilt_mod.as_ref().and_then(|mod_imp| {
                    if split.shards.len() > 1 {
                        splitter::build_fast_olean_shard_source_with_split(
                            &active_src,
                            split,
                            mod_imp,
                            &single_set,
                        )
                    } else {
                        None
                    }
                })
            };

            let mut inflight_tx_open = false;
            let mut last_daemon_verify_err: Option<String> = None;
            let reply_json_matches_expected_type = |rj: &serde_json::Value| -> bool {
                rj.get("kernel_type_hash")
                    .and_then(|v| v.as_str())
                    .is_some_and(|h| h == attested.kernel_type_hash)
                    || rj
                        .get("decl_types")
                        .and_then(|v| {
                            serde_json::from_value::<std::collections::BTreeMap<String, String>>(
                                v.clone(),
                            )
                            .ok()
                        })
                        .is_some_and(|m| {
                            crate::zygote::verify_attested_decl_types(&m, &expected_type_pair)
                                .is_ok()
                        })
            };
            let mut try_zygote_src = |src_text: &str,
                                      ev: &HashMap<String, String>,
                                      record_err: bool|
             -> Option<serde_json::Value> {
                let zreq = pack::CheckShardHttpRequest {
                    decl: target_decl.to_string(),
                    shard_key: shard_key.clone(),
                    shard_source: src_text.to_string(),
                    interface_hash: split.interface_hash.clone(),
                    prefix_env_hash: shard.prefix_env_hash.clone(),
                    stmt_hash: shard.stmt_hash.clone(),
                    proof_hash: shard.proof_hash.clone(),
                    toolchain: toolchain.to_string(),
                    lean_path: local_lean_path.clone(),
                    skip_cas_lock: true,
                    allowed_axioms: Some(splitter::extra_allowed_axiom_patterns()),
                    lean_args: file_lean_args.clone(),
                    targets: vec![rooted_target.clone()],
                    expected_kernel_type_hash: Some(attested.kernel_type_hash.clone()),
                };
                if let Some(ref z_url) = fast_local_zygote_url {
                    let res = pack::try_zygote_url_check_shard_inner_with_inflight_detailed(
                        z_url,
                        &zreq,
                        || {
                            if !inflight_tx_open {
                                if let Ok(r_bytes) = make_attested_shard_receipt_bytes(
                                    target_decl,
                                    &shard.prefix_env_hash,
                                    &shard.stmt_hash,
                                    &shard.proof_hash,
                                    db::now_unix(),
                                    Some(&attested.kernel_type_hash),
                                ) {
                                    let single_pub = vec![(
                                        shard_key.clone(),
                                        target_decl.to_string(),
                                        r_bytes,
                                        1i64,
                                    )];
                                    if store
                                        .begin_inflight_publish_theorem_shards(
                                            toolchain,
                                            "trusted",
                                            &single_pub,
                                        )
                                        .is_ok()
                                    {
                                        inflight_tx_open = true;
                                    }
                                }
                            }
                        },
                    );
                    match res {
                        Ok(Some(r)) if reply_json_matches_expected_type(&r) => return Some(r),
                        Ok(Some(_)) => {
                            if record_err {
                                last_daemon_verify_err = Some(format!(
                                    "[TurboLean.KernelGate] kernel declaration type mismatch for `{target_decl}`"
                                ));
                            }
                        }
                        Ok(None) => {}
                        Err(e) => {
                            if record_err {
                                last_daemon_verify_err = Some(e.to_string());
                            }
                        }
                    }
                    if inflight_tx_open {
                        store.rollback_inflight_publish();
                        store.remove_singleflight_done(&shard_key);
                        inflight_tx_open = false;
                    }
                    return None;
                }
                match pack::try_local_zygote_check_shard_detailed(store, ev, &zreq) {
                    Ok(Some(r)) if reply_json_matches_expected_type(&r) => Some(r),
                    Ok(Some(_)) => {
                        if record_err {
                            last_daemon_verify_err = Some(format!(
                                "[TurboLean.KernelGate] kernel declaration type mismatch for `{target_decl}`"
                            ));
                        }
                        None
                    }
                    Ok(None) => None,
                    Err(e) => {
                        if record_err {
                            last_daemon_verify_err = Some(e.to_string());
                        }
                        None
                    }
                }
            };

            macro_rules! apply_zygote_json {
                ($zjson:expr) => {{
                    let zj = $zjson;
                    verified_via_zygote = true;
                    zygote_env_cache_hit = zj
                        .get("zygote_env_cache_hit")
                        .and_then(|v| v.as_bool())
                        .unwrap_or(false);
                    zygote_import_us = zj
                        .get("zygote_import_us")
                        .and_then(|v| v.as_u64())
                        .unwrap_or(0);
                    zygote_elab_us = zj
                        .get("zygote_elab_us")
                        .and_then(|v| v.as_u64())
                        .unwrap_or(0);
                    heartbeats_used = zj
                        .get("heartbeats")
                        .or_else(|| zj.get("heartbeats_used"))
                        .and_then(|v| v.as_u64())
                        .unwrap_or(heartbeats_used);
                    proof_term_nodes = zj
                        .get("proof_term_nodes")
                        .and_then(|v| v.as_u64())
                        .unwrap_or(proof_term_nodes);
                    if let Some(rd) = zj.get("rss_delta_mb").and_then(|v| v.as_i64()) {
                        rss_delta_mb = rd;
                    }
                    if let Some(pk) = zj.get("peak_rss_mb").and_then(|v| v.as_u64()) {
                        peak_rss_mb = peak_rss_mb.max(pk);
                    }
                    used_constants = zj
                        .get("used_constants")
                        .and_then(|v| v.as_array())
                        .map(|arr| {
                            arr.iter()
                                .filter_map(|x| x.as_str().map(str::to_string))
                                .collect()
                        })
                        .unwrap_or_default();
                    if proof_term_nodes > 0 {
                        crate::shm_cache::record_distilled_proof_term_nodes(
                            canon_dir,
                            target_decl,
                            &shard.signature_text,
                            proof_term_nodes,
                        );
                        if shard.name != target_decl {
                            crate::shm_cache::record_distilled_proof_term_nodes(
                                canon_dir,
                                &shard.name,
                                &shard.signature_text,
                                proof_term_nodes,
                            );
                        }
                    } else {
                        proof_term_nodes = crate::shm_cache::lookup_distilled_proof_term_nodes(
                            target_decl,
                            &shard.signature_text,
                        )
                        .unwrap_or_else(|| {
                            crate::matryoshka::estimate_decl_proof_term_nodes(
                                target_decl,
                                &shard.signature_text,
                                &shard.proof_text,
                            )
                        });
                    }

                    if !used_constants.is_empty() {
                        crate::shm_cache::record_distilled_constants(
                            target_decl,
                            &shard.signature_text,
                            &used_constants,
                        );
                    }
                }};
            }

            macro_rules! apply_zygote_reply {
                ($reply:expr) => {{
                    let rep = $reply;
                    verified_via_zygote = true;
                    zygote_env_cache_hit = rep.env_cache_hit;
                    zygote_import_us = rep.import_us;
                    zygote_elab_us = rep.elab_us;
                    heartbeats_used = rep.heartbeats;
                    proof_term_nodes = rep.proof_term_nodes;
                    rss_delta_mb = rep.rss_delta_mb;
                    peak_rss_mb = peak_rss_mb.max(rep.peak_rss_mb);
                    if !rep.used_constants.is_empty() {
                        crate::shm_cache::record_distilled_constants(
                            target_decl,
                            &shard.signature_text,
                            &rep.used_constants,
                        );
                    }
                    if rep.proof_term_nodes > 0 {
                        crate::shm_cache::record_distilled_proof_term_nodes(
                            canon_dir,
                            target_decl,
                            &shard.signature_text,
                            rep.proof_term_nodes,
                        );
                    }
                    used_constants = rep.used_constants;
                }};
            }

            if !verified_via_zygote {
                if let Some(ref fsrc) = fast_olean_src {
                    if let Some(zjson) = try_zygote_src(fsrc, &env_vars, false) {
                        verified_via_fast_olean = true;
                        apply_zygote_json!(&zjson);
                    }
                }
            }

            if !verified_via_zygote && fast_olean_src.is_none() {
                if let Some(outline_plan) = splitter::build_prefix_outline_plan_with_split(
                    &active_src,
                    split,
                    &rooted_target,
                ) {
                    if env_vars.len() <= 1 {
                        let (ev, ech) = resolve_lake_env(store, canon_dir)?;
                        lean_bin = resolve_lean_bin(canon_dir)?;
                        env_vars = ev;
                        env_cache_hit = ech;
                    }
                    let orig_display = file.display().to_string();
                    if let Ok((outline_dir, outline_mod)) =
                        crate::zygote::ensure_prefix_outline_olean(
                            store,
                            toolchain,
                            &local_lean_path,
                            &env_vars,
                            Path::new(&lean_bin),
                            &outline_plan.outline_source,
                            &orig_display,
                            &file_lean_args,
                        )
                    {
                        let delta_lp = if local_lean_path.is_empty() {
                            outline_dir.to_string_lossy().into_owned()
                        } else {
                            format!("{}:{}", outline_dir.display(), local_lean_path)
                        };
                        let delta_src = outline_plan.render_delta_shard_source(&outline_mod);
                        let mut delta_ev = env_vars.clone();
                        delta_ev.insert("LEAN_PATH".to_string(), delta_lp.clone());
                        let mut stub_targets: Vec<String> = single_set.iter().cloned().collect();
                        stub_targets.sort();
                        if let Ok(reply) =
                            crate::zygote::eval_with_zygote_pool_for_targets_and_stubs(
                                store,
                                toolchain,
                                &delta_lp,
                                &delta_ev,
                                Path::new(&lean_bin),
                                &delta_src,
                                &stub_targets,
                                &outline_plan.outline_stubs,
                                Some(crate::zygote::remaining_timeout_ms(None, *t0)),
                                &file_lean_args,
                            )
                        {
                            let c_abi_sound = unsafe {
                                crate::splitter::turbo_spec_is_sound_decl_summary(
                                    0,
                                    0,
                                    0,
                                    if reply.ok { 0 } else { 1 },
                                ) != 0
                            };
                            if reply.import_ok
                                && reply.ok
                                && !reply.crashed
                                && !reply.timed_out
                                && c_abi_sound
                                && crate::zygote::verify_attested_decl_types(
                                    &reply.decl_types,
                                    &expected_type_pair,
                                )
                                .is_ok()
                            {
                                verified_via_fast_olean = true;
                                apply_zygote_reply!(reply);
                            }
                        }
                    }
                }
            }

            if !verified_via_zygote && env_vars.is_empty() && fast_local_zygote_url.is_none() {
                let (ev, ech) = resolve_lake_env(store, canon_dir)?;
                lean_bin = resolve_lean_bin(canon_dir)?;
                env_vars = ev;
                env_cache_hit = ech;
            }

            if !verified_via_zygote && !verified_via_fast_olean {
                let full_shard_src = cone_src.clone();
                if !verified_via_zygote {
                    if let Some(zjson) = try_zygote_src(&full_shard_src, &env_vars, true) {
                        apply_zygote_json!(&zjson);
                    }
                }
                if !verified_via_zygote {
                    if let Some(daemon_err) = last_daemon_verify_err.take() {
                        let orig_display = file.display().to_string();
                        let raw_err = zygote_errors(&daemon_err);
                        let m_diags = extract_mismatch_diagnostics(&raw_err);
                        let m_suffix = format_mismatch_diagnostics_summary(&m_diags);
                        let h_suffix =
                            at_source_lines(&maybe_append_hotspot_diagnostics_for_source(
                                store,
                                toolchain,
                                &local_lean_path,
                                &env_vars,
                                Path::new(&lean_bin),
                                &full_shard_src,
                                Some(&orig_display),
                                &file_lean_args,
                                &raw_err,
                            ));
                        anyhow::bail!(
                            "{}lean check failed for `{}` in {} (lines {}..={}):\n{}{}{}",
                            dropped_note(&raw_err),
                            target_decl,
                            file.display(),
                            shard.start_line,
                            shard.end_line,
                            raw_err,
                            m_suffix,
                            h_suffix
                        );
                    }
                    if env_vars.len() <= 1 {
                        let (ev, ech) = resolve_lake_env(store, canon_dir)?;
                        lean_bin = resolve_lean_bin(canon_dir)?;
                        env_vars = ev;
                        env_cache_hit = ech;
                    }
                    let mut stub_targets: Vec<String> = single_set.iter().cloned().collect();
                    stub_targets.sort();
                    let reply = crate::zygote::eval_with_zygote_pool_for_targets(
                        store,
                        toolchain,
                        &local_lean_path,
                        &env_vars,
                        Path::new(&lean_bin),
                        &full_shard_src,
                        &stub_targets,
                        Some(crate::zygote::remaining_timeout_ms(None, *t0)),
                        &file_lean_args,
                    )
                    .with_context(|| {
                        format!(
                            "Zygote check failed for `{}` in {} (lines {}..={})",
                            target_decl,
                            file.display(),
                            shard.start_line,
                            shard.end_line
                        )
                    })?;
                    let c_abi_sound = unsafe {
                        crate::splitter::turbo_spec_is_sound_decl_summary(
                            0,
                            0,
                            0,
                            if reply.ok { 0 } else { 1 },
                        ) != 0
                    };
                    if reply.import_ok
                        && reply.ok
                        && !reply.crashed
                        && !reply.timed_out
                        && c_abi_sound
                    {
                        crate::zygote::verify_attested_decl_types(
                            &reply.decl_types,
                            &expected_type_pair,
                        )?;
                        apply_zygote_reply!(reply);
                    } else if reply.crashed || reply.timed_out || reply.import_ok {
                        let raw_err = zygote_errors(&reply.errors.join("\n"));
                        let m_diags = extract_mismatch_diagnostics(&raw_err);
                        let m_suffix = format_mismatch_diagnostics_summary(&m_diags);
                        let h_fmt = crate::zygote::format_hotspot_diagnostics(
                            &reply.timeout_hotspots,
                            &reply.simp_hotspots,
                        );
                        let h_suffix = if h_fmt.is_empty() {
                            String::new()
                        } else {
                            format!("\n{}", at_source_lines(&h_fmt))
                        };
                        anyhow::bail!(
                            "{}lean check failed for `{}` in {} (lines {}..={}):\n{}{}{}",
                            dropped_note(&raw_err),
                            target_decl,
                            file.display(),
                            shard.start_line,
                            shard.end_line,
                            raw_err,
                            m_suffix,
                            h_suffix
                        );
                    }
                }
                if !verified_via_zygote {
                    let default_stack = env_vars
                        .get("LEAN_STACK_SIZE_KB")
                        .cloned()
                        .or_else(|| std::env::var("LEAN_STACK_SIZE_KB").ok())
                        .unwrap_or_else(|| "262144".to_string());
                    let mut fallback_env = env_vars.clone();
                    fallback_env.insert("LEAN_STACK_SIZE_KB".to_string(), default_stack);
                    let out = crate::zygote::run_audited_lean_shard_with_types(
                        store,
                        Path::new(&lean_bin),
                        &fallback_env,
                        Some(canon_dir),
                        &full_shard_src,
                        &single_set,
                        &expected_type_pair,
                        &file_lean_args,
                        Some(crate::zygote::remaining_timeout_ms(None, *t0)),
                    )
                    .with_context(|| {
                        format!(
                            "Shard check failed for `{}` in {} (lines {}..={})",
                            target_decl,
                            file.display(),
                            shard.start_line,
                            shard.end_line
                        )
                    })?;

                    if !out.status.success() {
                        let orig_display = file.display().to_string();
                        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
                        let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
                        let combined_err = at_source_lines(&format!("{}\n{}", stdout, stderr));
                        let m_diags = extract_mismatch_diagnostics(&combined_err);
                        let m_suffix = format_mismatch_diagnostics_summary(&m_diags);
                        let h_suffix =
                            at_source_lines(&maybe_append_hotspot_diagnostics_for_source(
                                store,
                                toolchain,
                                &local_lean_path,
                                &fallback_env,
                                Path::new(&lean_bin),
                                &full_shard_src,
                                Some(&orig_display),
                                &file_lean_args,
                                &combined_err,
                            ));
                        anyhow::bail!(
                            "{}Shard check failed for `{}` in {} (lines {}..={}):\n{}{}{}",
                            dropped_note(&combined_err),
                            target_decl,
                            orig_display,
                            shard.start_line,
                            shard.end_line,
                            combined_err,
                            m_suffix,
                            h_suffix
                        );
                    }
                }
            }

            if proof_term_nodes == 0 {
                proof_term_nodes = crate::shm_cache::lookup_distilled_proof_term_nodes(
                    target_decl,
                    &shard.signature_text,
                )
                .unwrap_or_else(|| {
                    crate::matryoshka::estimate_decl_proof_term_nodes(
                        target_decl,
                        &shard.signature_text,
                        &shard.proof_text,
                    )
                });
            }

            if !used_constants.is_empty() {
                crate::shm_cache::record_distilled_constants(
                    target_decl,
                    &shard.signature_text,
                    &used_constants,
                );
                if shard.name != target_decl {
                    crate::shm_cache::record_distilled_constants(
                        &shard.name,
                        &shard.signature_text,
                        &used_constants,
                    );
                }
            } else if shard.proof_text.contains("simp") && !shard.proof_text.contains("simp only") {
                let cached_distilled = crate::shm_cache::lookup_distilled_constants(
                    target_decl,
                    &shard.signature_text,
                );
                if !cached_distilled.is_empty() {
                    used_constants = cached_distilled;
                }
            }

            let dur_ms = t0.elapsed().as_millis() as i64;
            let distilled_non_core: Vec<String> = used_constants
                .iter()
                .filter(|c| !crate::shm_cache::is_excluded_core_constant(c))
                .cloned()
                .collect();
            let distilled_list = if !distilled_non_core.is_empty() {
                &distilled_non_core
            } else {
                &used_constants
            };
            let has_distilled_hint = !distilled_list.is_empty()
                && shard.proof_text.contains("simp")
                && !shard.proof_text.contains("simp only");
            let compact_summary = if has_distilled_hint {
                format!(
                    "OK decl={} ms={} hbs={} hint=simp only [{}]",
                    target_decl,
                    dur_ms,
                    heartbeats_used,
                    distilled_list.join(", ")
                )
            } else {
                format!(
                    "OK decl={} ms={} hbs={} stage={}",
                    target_decl,
                    dur_ms,
                    heartbeats_used,
                    if verified_via_zygote {
                        "zygote"
                    } else {
                        "lean"
                    }
                )
            };
            let stmt_feats =
                crate::matryoshka::parse_lean_stmt_features(target_decl, &shard.signature_text);
            let tactic_skeleton = crate::matryoshka::extract_tactic_skeleton(&shard.proof_text);
            let emitted_used_constants = used_constants.clone();
            let mut out_json = serde_json::json!({
                "status": "theorem_verified",
                "decl": target_decl,
                "shard_key": shard_key,
                "lake_env_cache_hit": env_cache_hit,
                "fast_olean_import": verified_via_fast_olean,
                "zygote_used": verified_via_zygote,
                "zygote_env_cache_hit": zygote_env_cache_hit,
                "zygote_import_us": zygote_import_us,
                "zygote_elab_us": zygote_elab_us,
                "heartbeats_used": heartbeats_used,
                "proof_term_nodes": proof_term_nodes,
                "used_constants": emitted_used_constants,
                "stmt_nodes": stmt_feats.stmt_nodes,
                "stmt_depth": stmt_feats.stmt_depth,
                "num_binders": stmt_feats.num_binders,
                "goal_head": stmt_feats.goal_head,
                "stmt_consts": stmt_feats.stmt_consts,
                "tactic_skeleton": tactic_skeleton,
                "rss_delta_mb": rss_delta_mb,
                "peak_rss_mb": peak_rss_mb,
                "accelerator_assisted": accelerator_assisted,
                "winning_accelerator": winning_accelerator,
                "fission_cached_subshards": fission_cached_subshards,
                "fission_verified_subshards": fission_verified_subshards,
                "interface_hash": split.interface_hash,
                "prefix_env_hash": shard.prefix_env_hash,
                "total_shards_in_file": split.shards.len(),
                "compact_summary": compact_summary,
                "estimated_tokens": 18,
                "elapsed_ms": dur_ms
            });
            if has_distilled_hint {
                if let Some(obj) = out_json.as_object_mut() {
                    obj.insert(
                        "distilled_simp_hint".to_string(),
                        serde_json::Value::String(format!(
                            "simp only [{}]",
                            distilled_list.join(", ")
                        )),
                    );
                }
            }
            insert_allow_sorry_fields(&mut out_json, allow_sorry, false, &[]);
            kernel_prov.insert_json_fields(&mut out_json);
            if inflight_tx_open {
                store.commit_inflight_publish_for_lease(&lease.action_key)?;
            } else {
                let receipt = make_attested_shard_receipt_bytes(
                    target_decl,
                    &shard.prefix_env_hash,
                    &shard.stmt_hash,
                    &shard.proof_hash,
                    db::now_unix(),
                    Some(&attested.kernel_type_hash),
                )?;
                store.publish_action_with_blob(
                    &lease,
                    &receipt,
                    "expr_shard",
                    &format!("thm:{}", target_decl),
                    dur_ms,
                    "trusted",
                )?;
            }
            drop(lease);

            if db_warm_on_open
                && fission_sub_shards.len() >= 2
                && fission_cached_subshards == 0
                && fission_verified_subshards == 0
            {
                let now = db::now_unix();
                let per_sub_dur = (dur_ms / (fission_sub_shards.len() as i64).max(1)).max(1);
                let mut seed_items = Vec::with_capacity(fission_sub_shards.len());
                for sub in &fission_sub_shards {
                    let f_key = compute_fission_store_key_with_args(
                        toolchain,
                        &shard.prefix_env_hash,
                        &sub.sub_shard_key,
                        &file_lean_args,
                    );
                    let sub_hash = blake3::hash(sub.sub_decl_source.as_bytes())
                        .to_hex()
                        .to_string();
                    let sub_receipt = serde_json::to_vec(&serde_json::json!({
                        "decl": sub.step_label,
                        "parent_decl": target_decl,
                        "sub_shard_key": sub.sub_shard_key,
                        "prefix_env_hash": shard.prefix_env_hash,
                        "stmt_hash": sub_hash,
                        "proof_hash": sub_hash,
                        "seeded_from_full_decl": true,
                        "verified_at": now,
                        "scanner_version": crate::zygote::ZYGOTE_SCANNER_VERSION,
                        "replay_version": crate::zygote::ZYGOTE_REPLAY_VERSION,
                    }))?;
                    seed_items.push((f_key, sub.step_label.clone(), sub_receipt, per_sub_dur));
                }
                store.batch_put_theorem_shards(toolchain, &seed_items)?;
            }
            if emit_stdout {
                if json_output {
                    println!("{}", serde_json::to_string_pretty(&out_json)?);
                } else {
                    println!(
                        "[turbo-lean] SHARD VERIFIED `{}` ({}/{} shards in file, env_cache_hit={}, fast_olean={}, zygote={}, interface_hash={}.., {} ms)",
                        target_decl,
                        1,
                        split.shards.len(),
                        env_cache_hit,
                        verified_via_fast_olean,
                        verified_via_zygote,
                        &split.interface_hash[..12],
                        dur_ms
                    );
                }
            }
            if remote_http.is_none()
                && fast_local_zygote_url.is_none()
                && !crate::zygote::daemon_disabled()
            {
                let ev = if !env_vars.is_empty() {
                    env_vars
                } else if fast_lib_dir.exists() || has_pkg_lib_dir {
                    let mut fast_ev = HashMap::new();
                    fast_ev.insert(
                        "LEAN_PATH".to_string(),
                        resolve_remote_lean_path(canon_dir, None),
                    );
                    fast_ev
                } else {
                    resolve_lake_env(store, canon_dir)
                        .map(|(m, _)| m)
                        .unwrap_or_default()
                };
                pack::warm_local_zygote_daemon_nonblocking(store, &ev);
            }
            crate::phase_timing::record_active_span_since("elaboration", elab_started);
            Ok(out_json)
        }
    }
}
