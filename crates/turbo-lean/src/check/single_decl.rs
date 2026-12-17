use anyhow::{Context, Result};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::Path;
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

    fn cone_for(src: &str, decl: &str) -> Result<String> {
        let split = split_lean_source(src, &[]);
        let idx = splitter::find_decl_shard_index(&split.shards, decl)?.context(src.to_string())?;
        Ok(build_cone_scoped_decl_audit_source(src, &split.shards[idx]))
    }

    /// Each case's file must get the given Lean verdict (`true`: an error or `sorryAx` for
    /// `decl`), and its cone must reject (hygiene, an error or `sorryAx`) exactly when Lean does.
    /// Each case also runs with an unrelated sorry'd `stray` first, after any imports. The cone's
    /// hygiene refuses any `sorry`, so where Lean accepts, the cone must leave out `stray` and
    /// every sorry'd declaration, a dirty namesake included; where Lean rejects, the verdict is
    /// checked, and the cone as built where the hygiene refuses it. Cases run in parallel, one
    /// file each.
    fn assert_cone_agrees_with_lean(name: &str, cases: &[(String, &str, bool)]) -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let scratch = PrivateScratchDir::create(&verified_private_temp_scratch_base()?, name)?;
        let dir = &scratch.path;
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        let rejects = |file: String, text: &str, decl: &str| -> Result<bool> {
            fs::write(dir.join(&file), format!("{text}\n#print axioms {decl}\n"))?;
            let out = Command::new("lean").arg(&file).current_dir(dir).output()?;
            Ok(!out.status.success() || String::from_utf8_lossy(&out.stdout).contains("sorryAx"))
        };
        let check = |i: usize, (src, decl, lean_rejects): &(String, &str, bool)| -> Result<()> {
            assert_eq!(
                rejects(format!("F{i}.lean"), src, decl)?,
                *lean_rejects,
                "Lean on {src}"
            );
            // `stray` goes after the file's leading `import`s, where Lean takes a command.
            let header: usize = src
                .split_inclusive('\n')
                .take_while(|line| line.trim().is_empty() || line.starts_with("import "))
                .map(str::len)
                .sum();
            let (imports, rest) = src.split_at(header);
            let stray = format!("{imports}theorem stray : False := sorry\n{rest}");
            for (j, src) in [src, &stray].into_iter().enumerate() {
                let split = split_lean_source(src, &[]);
                let idx =
                    splitter::find_decl_shard_index(&split.shards, decl)?.context(src.clone())?;
                let cone = audited_cone_source(src, &split.shards[idx]);
                let cone_rejects = cone.as_ref().map_or(Ok(true), |cone| {
                    rejects(format!("C{i}_{j}.lean"), cone, decl)
                })?;
                assert_eq!(cone_rejects, *lean_rejects, "{src}\ncone: {cone:?}");
                // Where the hygiene refuses the cone, the cone as built must still reject: a cone
                // that keeps a sorry'd declaration but not what makes the target use it would
                // verify the target, with only that refusal in the way.
                if *lean_rejects && cone.is_err() {
                    let raw = build_cone_scoped_decl_audit_source(src, &split.shards[idx]);
                    let raw_rejects = rejects(format!("R{i}_{j}.lean"), &raw, decl)?;
                    assert!(raw_rejects, "built cone verifies: {src}\ncone: {raw}");
                }
                if !*lean_rejects {
                    let cone = cone.as_deref().unwrap_or_default();
                    let hygiene = splitter::audit_hygiene(&splitter::strip_lean_comments(cone));
                    let pruned = !cone.contains("theorem stray") && !hygiene.has_sorry;
                    assert!(pruned, "{src}\ncone: {cone}");
                }
            }
            Ok(())
        };
        let next = std::sync::atomic::AtomicUsize::new(0);
        let workers = std::thread::available_parallelism().map_or(1, |n| n.get().min(8));
        std::thread::scope(|scope| {
            let handles: Vec<_> = (0..workers)
                .map(|_| {
                    scope.spawn(|| -> Result<()> {
                        loop {
                            let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            let Some(case) = cases.get(i) else {
                                return Ok(());
                            };
                            check(i, case)?;
                        }
                    })
                })
                .collect();
            handles
                .into_iter()
                .try_for_each(|h| h.join().unwrap_or_else(|e| std::panic::resume_unwind(e)))
        })?;
        scratch.remove()?;
        Ok(())
    }

    /// #848 notes, case 1: `open N in` inside a declaration opens `N` for its body, even where
    /// `first` would skip the branch that fails for want of `N` in the cone.
    #[test]
    fn test_cone_in_command_open_joins_lookups() -> Result<()> {
        let file = |dirty: bool, open_clean: bool, goal: &str, proof: &str| {
            let dirty = ["trivial", "sorry"][dirty as usize];
            let open = ["", "open Clean\n"][open_clean as usize];
            format!(
                "namespace Clean\ntheorem ux : True := trivial\nend Clean\nnamespace Dirty\n\
                 theorem ux (b : Bool) : True := {dirty}\nend Dirty\n{open}\
                 theorem target : {goal} := by\n  {proof}\n"
            )
        };
        let first = "first | open Dirty in exact ux true | exact ux";
        let bullets = format!("constructor\n  · {first}\n  · exact ux");
        let qualified = "first | open Dirty in exact ux true | exact Clean.ux";
        let mut cases = Vec::new();
        for dirty in [true, false] {
            cases.push((file(dirty, true, "True", first), "target", dirty));
            cases.push((file(dirty, true, "True ∧ True", &bullets), "target", dirty));
            cases.push((file(dirty, false, "True", qualified), "target", dirty));
            cases.push((
                file(dirty, true, "True", "open Dirty in exact ux true"),
                "target",
                dirty,
            ));
        }
        // `open scoped` adds no names: `ux` stays `Clean.ux`.
        let scoped = file(true, true, "True", "open scoped Dirty in exact ux");
        cases.push((scoped, "target", false));
        // Inside `namespace Outer`, `open Dirty` is `Outer.Dirty`.
        let outer = format!(
            "namespace Outer\n{}end Outer\n",
            file(true, true, "True", first)
        );
        cases.push((outer, "Outer.target", true));
        // Under `open Dirty`, `open Inner` is also `Dirty.Inner`, in one command too, and inside
        // `open Dirty in`.
        let nested = |open: &str, proof: &str| {
            [true, false].map(|dirty| {
                let src = file(dirty, true, "True", proof);
                let src = swap(&src, "namespace Dirty\n", "namespace Dirty.Inner\n");
                let src = swap(&src, "end Dirty\n", &format!("end Dirty.Inner\n{open}"));
                (src, "target", dirty)
            })
        };
        let inner = "first | open Inner in exact ux true | exact ux";
        cases.extend(nested("open Dirty\n", inner));
        cases.extend(nested("", &swap(inner, "open Inner", "open Dirty Inner")));
        let in_dirty = swap(inner, "open Inner", "open Dirty in open Inner");
        cases.extend(nested("", &in_dirty));
        // On one line, `open Nat in theorem foo` is the declaration `foo`.
        let use_foo = "by first | exact foo | trivial";
        for dirty in [true, false] {
            let foo = ["trivial", "sorry"][usize::from(dirty)];
            let foo = format!("open Nat in theorem foo : True := {foo}\n");
            let src = format!("{foo}theorem target : True := {use_foo}\n");
            cases.push((src, "target", dirty));
        }
        assert_cone_agrees_with_lean("cone_local_open", &cases)
    }

    /// `cone_for` in a thread: `None` past `secs`, and a panic there is raised here. A thread
    /// past `secs` cannot be stopped, so it runs on until the test process ends.
    fn cone_within(src: &str, decl: &str, secs: u64) -> Option<Result<String>> {
        use std::sync::mpsc::RecvTimeoutError;
        let (src, decl) = (src.to_string(), decl.to_string());
        let (tx, rx) = std::sync::mpsc::channel();
        let worker = std::thread::spawn(move || tx.send(cone_for(&src, &decl)));
        match rx.recv_timeout(std::time::Duration::from_secs(secs)) {
            Ok(cone) => Some(cone),
            Err(RecvTimeoutError::Timeout) => None,
            Err(RecvTimeoutError::Disconnected) => match worker.join() {
                Err(panic) => std::panic::resume_unwind(panic),
                Ok(_) => unreachable!("the worker sends before it returns"),
            },
        }
    }

    /// `src` with `from` replaced by `to`, where `from` must occur: a case built from a template
    /// the template no longer matches would test the template unchanged.
    fn swap(src: &str, from: &str, to: &str) -> String {
        assert!(src.contains(from), "{from:?} is not in {src}");
        src.replace(from, to)
    }

    /// `open A B C ..` reads each name under those before it, which must not make 2^n readings:
    /// 24 imported namespaces, the file's own, a structure's first, and inside a declaration.
    #[test]
    fn test_cone_long_opens_stay_cheap() -> Result<()> {
        let core = "Nat List Array Option String Char Int Fin Bool Prod Sum Function Except Id \
                    Float Substring UInt8 UInt16 UInt32 UInt64 Subtype Sigma Thunk ByteArray";
        let own: String = (1..=24)
            .map(|i| format!("namespace A{i}\ntheorem z : True := trivial\nend A{i}\n"))
            .collect();
        let own_opens: Vec<String> = (1..=24).map(|i| format!("A{i}")).collect();
        let file = |dirty: bool, opens: &str, proof: &str| {
            let dirty = ["trivial", "sorry"][usize::from(dirty)];
            format!(
                "theorem zq : True := {dirty}\n{own}structure S where\n  x : Nat\n{opens}\
                 theorem target : True := {proof}\n"
            )
        };
        let mut cases = Vec::new();
        for dirty in [true, false] {
            let both = format!("open {}\nopen {core}\n", own_opens.join(" "));
            for (opens, proof) in [
                (format!("open {core}\n"), "zq".to_string()),
                (format!("open S {core}\n"), "zq".to_string()),
                (both, "zq".to_string()),
                (String::new(), format!("by\n  open {core} in exact zq")),
            ] {
                cases.push((file(dirty, &opens, &proof), "target", dirty));
            }
        }
        for (src, decl, _) in &cases {
            let cone = cone_within(src, decl, 60);
            assert!(cone.is_some_and(|cone| cone.is_ok()), "over 60 s: {src}");
        }
        assert_cone_agrees_with_lean("cone_long_opens", &cases)
    }

    /// Lean looks a name up at the root and in the opened namespaces together; two hits are an
    /// ambiguity error, so the cone keeps both rather than stopping at the root's.
    #[test]
    fn test_cone_root_and_opened_namespaces_are_one_candidate_set() -> Result<()> {
        let file = |root: &str, op: &str| {
            format!(
                "{root}namespace Op\ntheorem bad : True := sorry\n{op}end Op\nopen Op\n\
                 theorem target : True := ux\n"
            )
        };
        let root = "theorem ux : True := trivial\n";
        let set_open_in = "set_option autoImplicit true in\nopen Op in\n";
        let bad_ux = file(root, "theorem ux : True := sorry\n");
        let ok_ux = file("", "theorem ux : True := trivial\n");
        let ok_vx = file(root, "theorem vx : True := trivial\n");
        let sib_in = "open Op in\ntheorem sib : True := trivial\n";
        let mut cases = vec![
            (file(root, "theorem ux : True := sorry\n"), "target", true),
            (file(root, "theorem ux : True := trivial\n"), "target", true),
            (file(root, "theorem ux : True := bad\n"), "target", true),
            (
                file(root, "theorem vx : True := trivial\n"),
                "target",
                false,
            ),
            (file("", "theorem ux : True := trivial\n"), "target", false),
            (file("", "theorem ux : True := bad\n"), "target", true),
            // `open Op in` opens `Op` for the next command only, on its own line too.
            (
                swap(&bad_ux, "open Op\n", "open Op in #check (0 : Nat)\n"),
                "target",
                false,
            ),
            (swap(&bad_ux, "open Op\n", sib_in), "target", false),
            (swap(&bad_ux, "open Op\n", "open Op in\n"), "target", true),
            (swap(&ok_ux, "open Op\n", "open Op in\n"), "target", false),
            (
                swap(&ok_ux, "open Op\n", "open Op in\n#guard_msgs in\n"),
                "target",
                false,
            ),
            // `set_option .. in` takes the next line into its span, `open Op in` too.
            (swap(&bad_ux, "open Op\n", set_open_in), "target", true),
            (swap(&ok_vx, "open Op\n", set_open_in), "target", false),
        ];
        // `open Op in` before `mutual` opens `Op` for the block, and only for it.
        let (tail, ux) = (
            "open Op\ntheorem target : True := ux\n",
            "theorem ux : True := trivial\n",
        );
        let block = "open Op in\nmutual\ntheorem a : True := trivial\n\
                     theorem sib : True := trivial\nend\n";
        let inside = swap(block, "a : True := trivial", "target : True := ux");
        cases.push((swap(&file("", ux), tail, &inside), "target", false));
        let after = format!("{block}theorem target : True := ux\n");
        cases.push((swap(&bad_ux, tail, &after), "target", false));
        // Under `open Op`, `open Inner` is also `Op.Inner`, in one command too.
        let nested = |root: &str, ux: &str, opens: &str| {
            let src = swap(&file(root, ux), "namespace Op\n", "namespace Op.Inner\n");
            swap(&src, "end Op\nopen Op\n", &format!("end Op.Inner\n{opens}"))
        };
        for opens in ["open Op\nopen Inner\n", "open Op Inner\n"] {
            let dirty = nested(root, "theorem ux : True := sorry\n", opens);
            cases.push((dirty, "target", true));
            cases.push((nested("", ux, opens), "target", false));
        }
        // Inside `Outer`, `open T` opens the root `T` although a theorem is named `Outer.T`:
        // every reading stays, not only the innermost.
        let not_innermost = "theorem x : True := trivial\ntheorem keep : True := x\n\
                             namespace T\ntheorem x : True := sorry\nend T\nnamespace Outer\n\
                             theorem T : True := trivial\nopen T in\n\
                             theorem target : True := by\n  have := keep\n  exact x\nend Outer\n";
        cases.push((not_innermost.to_string(), "Outer.target", true));
        // ... and so does a command's own `open T in`.
        let in_body = "theorem x : True := trivial\ntheorem keep : True := x\n\
                       namespace T\ntheorem x : True := sorry\nend T\nnamespace Outer\n\
                       theorem T : True := trivial\ntheorem target : True := by\n  \
                       have := keep\n  open T in exact x\nend Outer\n";
        cases.push((in_body.to_string(), "Outer.target", true));
        // A simp lemma's trigger takes Lean's reading alone: inside `Outer`, `open T` is
        // `Outer.T`, so `f_zero` is about `Outer.T.f` and not also about the root `T.f`.
        let shadowed = |proof: &str| {
            format!(
                "namespace T\ndef f (n : Nat) : Nat := n\nend T\nnamespace Outer\nnamespace T\n\
                 def f (n : Nat) : Nat := n\nend T\nopen T\n\
                 @[simp] theorem f_zero : f 0 = 0 := {proof}\nend Outer\n\
                 theorem target : Outer.T.f 0 = 0 := by first | simp | rfl\n"
            )
        };
        cases.push((shadowed("sorry"), "target", true));
        cases.push((shadowed("rfl"), "target", false));
        // So a target about the root `T.f` does not use the sorry'd `f_zero`, and the cone, read
        // with every reading of `open T`, would keep it.
        let root_target = swap(&shadowed("sorry"), "target : Outer.T.f", "target : T.f");
        cases.push((root_target, "target", false));
        // For a trigger too the root and `Op` are one candidate set, and Lean picks by type: the
        // root `f` takes no argument, so `f_zero` is about `Op.f`.
        let overload = |proof: &str| {
            format!(
                "def f : Nat := 1\nnamespace Op\ndef f (n : Nat) : Nat := n\nend Op\nopen Op\n\
                 @[simp] theorem f_zero : f 0 = 0 := {proof}\n\
                 theorem target : Op.f 0 = 0 := by first | simp | rfl\n"
            )
        };
        cases.push((overload("sorry"), "target", true));
        cases.push((overload("rfl"), "target", false));
        // So it is under the lemma's own `open Op in`, on its line.
        let own = |proof: &str| {
            let src = overload(proof);
            swap(&src, "open Op\n@[simp]", "open Op in @[simp]")
        };
        cases.push((own("sorry"), "target", true));
        cases.push((own("rfl"), "target", false));
        // In `namespace Nat`, `open le` opens the core `Nat.le`, which holds no earlier
        // declaration of the file. That the file does not know, so where it names declarations
        // under `Nat.le` later, a lemma there may be about `Nat.le.f` or about the root `le.f`.
        let imported = |proof: &str| {
            format!(
                "namespace Nat\nopen le\ntheorem le.bad : True := {proof}\n\
                 theorem target : True := by first | exact bad | trivial\nend Nat\n"
            )
        };
        cases.push((imported("sorry"), "Nat.target", true));
        let shadowed_root = "namespace le\ndef f (n : Nat) : Nat := n\nend le\nnamespace Nat\n\
                             open le\ndef le.f (n : Nat) : Nat := n\n\
                             @[simp] theorem f_zero : f 0 = 0 := sorry\nend Nat\n\
                             theorem target : Nat.le.f 0 = 0 := by first | simp | rfl\n";
        cases.push((shadowed_root.to_string(), "target", true));
        // So does `open le` under `open Nat`, beside the root `le`: `foo 0` is not a `Bool`, so
        // `foo_zero` is about the later `Nat.le.foo`.
        let opened = |proof: &str| {
            format!(
                "namespace le\ndef foo (b : Bool) : Bool := b\nend le\nopen Nat\nopen le\n\
                 def Nat.le.foo (n : Nat) : Nat := n\n@[simp] theorem foo_zero : foo 0 = 0 := \
                 {proof}\ntheorem target : Nat.le.foo 0 = 0 := by first | simp | rfl\n"
            )
        };
        cases.push((opened("sorry"), "target", true));
        // At the root there is no outer reading: `open Nat` before the file's `Nat.foo` is read
        // as Lean reads it.
        let root_open = "open Nat\ntheorem Nat.foo : True := trivial\n\
                         theorem target : True := foo\n";
        cases.push((root_open.to_string(), "target", false));
        // `open Op in` on its own line applies to the `open Inner` after it, and Lean ends both
        // with that command: `f_zero` stays a lemma about `A.f` alone.
        let body = |proof: &str| {
            format!(
                "namespace A\ndef f (n : Nat) : Nat := n\nend A\nnamespace Op.Inner\n\
                 def f (n : Nat) : Nat := n\nend Op.Inner\nopen A\nopen Op in\nopen Inner\n\
                 @[simp] theorem f_zero : f 0 = 0 := {proof}\n\
                 theorem target : A.f 0 = 0 := by first | simp | rfl\n"
            )
        };
        cases.push((body("sorry"), "target", true));
        cases.push((body("rfl"), "target", false));
        // `#guard_msgs in` runs the `open Op` after it where it stands, so `Op` stays open.
        let guarded = |op: &str| swap(&file(root, op), "open Op\n", "#guard_msgs in\nopen Op\n");
        cases.push((guarded("theorem ux : True := sorry\n"), "target", true));
        cases.push((guarded("theorem vx : True := trivial\n"), "target", false));
        // So does `#info_trees in`, and so do both on the `open`'s own line; a `set_option .. in`
        // there ends it with its section. A file's own `elab ".." " in " c:command` may do
        // either, and there the cone is the whole file.
        for (prefix, stays) in [
            ("#info_trees in\n", true),
            ("#guard_msgs in ", true),
            ("#info_trees in ", true),
            ("set_option autoImplicit true in ", false),
        ] {
            let at = |op: &str| swap(&file(root, op), "open Op\n", &format!("{prefix}open Op\n"));
            cases.push((at("theorem ux : True := sorry\n"), "target", stays));
            cases.push((at("theorem vx : True := trivial\n"), "target", false));
        }
        let wrap = |op: &str| {
            let elab = "import Lean\nopen Lean Elab Command in\n\
                        elab \"wrap_cmd\" \" in \" c:command : command => elabCommand c\n";
            let src = swap(&file(root, op), "open Op\n", "wrap_cmd in\nopen Op\n");
            format!("{elab}{src}")
        };
        cases.push((wrap("theorem ux : True := sorry\n"), "target", true));
        // Whether `Outer.T` is a namespace when `open T` runs: it is for a structure and an empty
        // `namespace T`, so `f_zero` is about `Outer.T.f`, and for a `def T` or a theorem `T` with
        // a `match` in its statement (Lean's `T.match_1`); not for a theorem without one, a `match`
        // in its proof or a `where` helper notwithstanding, so `f_zero` is about the root `T.f`.
        // The file cannot tell for a `def` or a theorem, so there the cone audits the whole file.
        let named = |decl: &str, target: &str, proof: &str| {
            format!(
                "namespace T\ndef f (n : Nat) : Nat := n\nend T\nnamespace Outer\n{decl}\nopen T\n\
                 def T.f (n : Nat) : Nat := n\n@[simp] theorem f_zero : f 0 = 0 := {proof}\n\
                 end Outer\ntheorem target : {target}.f 0 = 0 := by first | simp | rfl\n"
            )
        };
        let theorem = "theorem T : True := trivial";
        let matched = "theorem T : True := match (0 : Nat) with\n  | 0 => trivial\n  \
                       | _ + 1 => trivial";
        let stated = "theorem T : (match (0 : Nat) with | _ => True) := trivial";
        let helper = "theorem T : True := aux\n  where aux : True := trivial";
        let def_match = "def T : Nat → Nat\n  | 0 => 0\n  | n + 1 => n";
        let structure = "structure T where\n  x : Nat";
        for (decl, target, rejects) in [
            (theorem, "T", true),
            (stated, "Outer.T", true),
            (helper, "T", true),
            (structure, "Outer.T", true),
            ("namespace T\nend T", "Outer.T", true),
            (def_match, "Outer.T", true),
            ("def T : Nat := 0", "T", true),
        ] {
            cases.push((named(decl, target, "sorry"), "target", rejects));
        }
        assert_cone_agrees_with_lean("cone_open_union", &cases)?;
        // The costs: a `def` without a `match`, or a theorem without one in its statement, makes
        // no namespace, so Lean reads `f_zero` as about the root `T.f` and verifies a target about
        // `Outer.T.f`, which the whole file's audit refuses; a theorem with one makes it, so the
        // same holds for a target about the root `T.f`, and for any such target a sorry anywhere
        // in the file does; where
        // the file names `Nat.le.bad` or `Nat.le.foo` after `open le`, so does a sorry anywhere;
        // where the type picks the root `f`, the cone keeps `f_zero` for `Op.f` all the same;
        // and behind an `... in` the cone does not know, the file's `Op.bad` refuses a clean
        // target.
        let stray_imported = format!("theorem stray : False := sorry\n{}", imported("trivial"));
        let stray_opened = format!("theorem stray : False := sorry\n{}", opened("rfl"));
        let stray_named = format!(
            "theorem stray : False := sorry\n{}",
            named(theorem, "T", "rfl")
        );
        let picked_root = "def f (n : Nat) : Nat := n\nnamespace Op\n\
                           def f (b : Bool) : Bool := b\nend Op\nopen Op\n\
                           @[simp] theorem f_zero : f 0 = 0 := sorry\n\
                           theorem target : Op.f true = true := by first | simp | rfl\n";
        for (costly, decl) in [
            (named("def T : Nat := 0", "Outer.T", "sorry"), "target"),
            (named(matched, "Outer.T", "sorry"), "target"),
            (named(helper, "Outer.T", "sorry"), "target"),
            (named(stated, "T", "sorry"), "target"),
            (stray_named, "target"),
            (stray_imported, "Nat.target"),
            (stray_opened, "target"),
            (picked_root.to_string(), "target"),
            (wrap("theorem vx : True := trivial\n"), "target"),
        ] {
            let split = split_lean_source(&costly, &[]);
            let idx = splitter::find_decl_shard_index(&split.shards, decl)?.context("target")?;
            assert!(audited_cone_source(&costly, &split.shards[idx]).is_err());
        }
        // Past `CONE_TRIGGER_READINGS_CAP` choices the lemma is kept: a root `gI` and an `Op.gI`
        // for each of nine names make 512, where two names make 4 and leave `lem` out.
        let decl = |i: usize| {
            format!("def g{i} : Nat := 0\nnamespace Op\ndef g{i} : Bool := true\nend Op\n")
        };
        for (names, kept) in [(9, true), (2, false)] {
            let decls: String = (0..names).map(&decl).collect();
            let sum: Vec<String> = (0..names).map(|i| format!("g{i}")).collect();
            let src = format!(
                "{decls}open Op\n@[simp] theorem lem : {} = 0 := sorry\n\
                 theorem target : True := trivial\n",
                sum.join(" + ")
            );
            let split = split_lean_source(&src, &[]);
            let idx =
                splitter::find_decl_shard_index(&split.shards, "target")?.context("target")?;
            let refused = audited_cone_source(&src, &split.shards[idx]).is_err();
            assert_eq!(refused, kept, "{names} names");
        }
        Ok(())
    }

    /// Past `CONE_OPEN_READINGS_CAP` open namespace readings in force, the cone is the whole
    /// file: here one per word, `S.W0` and on (the structure's `S` may hold generated names).
    #[test]
    fn test_cone_open_reading_cap_audits_the_whole_file() -> Result<()> {
        let file = |words: usize| {
            let words: Vec<String> = (0..words).map(|i| format!("W{i}")).collect();
            format!(
                "structure S where\n  x : Nat\nopen S {}\ntheorem stray : False := sorry\n\
                 theorem target : True := trivial\n",
                words.join(" ")
            )
        };
        for (words, whole) in [(CONE_OPEN_READINGS_CAP, true), (100, false)] {
            let src = file(words);
            let cone = cone_within(&src, "target", 60).context("over 60 s")??;
            assert_eq!(cone == src, whole, "{words} words");
        }
        Ok(())
    }

    /// #848 notes' generated members: inside `namespace T`, `toP` is Lean's parent projection
    /// `T.toP`, `val` a field, `inj` the constructor's `K.mk.inj`, `casesOn` the recursor. The
    /// cone keeps the declaration owning such an unlisted name and keeps looking past it.
    #[test]
    fn test_cone_keeps_owners_of_generated_names() -> Result<()> {
        let ok = |dirty: bool| ["trivial", "sorry"][dirty as usize];
        let shadow = |ty: &str, def: &str, ns: &str, dirty: bool| {
            let ok = ok(dirty);
            // A recursor's universe is fixed by its motive.
            let motive = matches!(def, "casesOn" | "rec");
            let pin = if motive {
                " (motive := fun _ => True)"
            } else {
                ""
            };
            format!(
                "theorem ok : True := {ok}\n{ty}\ndef {def} : Nat := 0\nnamespace {ns}\n\
                 theorem target : True := by\n  have := @{def}{pin}\n  trivial\nend {ns}\n"
            )
        };
        let p = "structure P where\n  q : Nat\n  h : ok = ok";
        let pa = "structure P (α : Type) where\n  q : α\n  h : ok = ok";
        let k = "inductive K\n  | mk (n : Nat) (h : ok = ok)";
        let mut owned = Vec::new();
        for dirty in [true, false] {
            for (ty, def, ns) in [
                (format!("{p}\nstructure T extends P"), "toP", "T"),
                (format!("{p}\nstructure T extends (P)"), "toP", "T"),
                (
                    format!("{p}\nstructure T extends myProj : P"),
                    "myProj",
                    "T",
                ),
                (format!("{pa}\nstructure T extends (P) Nat"), "toP", "T"),
                (format!("{pa}\nstructure T extends @P Nat"), "toP", "T"),
                (
                    "structure K where\n  val : Nat\n  h : ok = ok".into(),
                    "val",
                    "K",
                ),
                (
                    "structure K where\n  build ::\n  val : Nat\n  h : ok = ok".into(),
                    "build",
                    "K",
                ),
                (k.into(), "inj", "K.mk"),
                (k.into(), "injEq", "K.mk"),
                (k.into(), "sizeOf_spec", "K.mk"),
                (
                    "structure K where\n  n : Nat\n  h : ok = ok".into(),
                    "inj",
                    "K.mk",
                ),
                (k.into(), "casesOn", "K"),
                (k.into(), "rec", "K"),
            ] {
                owned.push((shadow(&ty, def, ns, dirty), format!("{ns}.target"), dirty));
            }
            for class in ["class C where", "class C :="] {
                let src = format!(
                    "{class}\n  val : True\ninstance inst : C := ⟨{}⟩\ntheorem val : True := \
                     trivial\nnamespace C\ntheorem target : True := val\nend C\n",
                    ok(dirty)
                );
                owned.push((src, "C.target".into(), dirty));
            }
        }
        // Inside `Outer`, `open S` opens the structure's `Outer.S`, which no listed name is
        // under; its `mk` is generated.
        let opened = "namespace Outer\nstructure S where\n  val : True\nopen S in\n\
                      theorem target : True := (mk trivial).val\nend Outer\n";
        owned.push((opened.to_string(), "Outer.target".into(), false));
        // A `def` owns its equation lemmas, named in full or, inside `namespace f`, as `eq_1`
        // behind a `first` that would skip the branch failing for want of `f` in the cone.
        for dirty in [true, false] {
            let body = ["n", "sorry"][usize::from(dirty)];
            let src = format!(
                "def f (n : Nat) : Nat := {body}\n\
                 theorem target : True := by\n  have := @f.eq_1\n  trivial\n"
            );
            owned.push((src, "target".into(), dirty));
            let body = ["1", "sorry"][usize::from(dirty)];
            let bare = format!(
                "def f : Nat := {body}\nnamespace f\n\
                 theorem target : True := by first | (have := @eq_1; trivial) | trivial\nend f\n"
            );
            owned.push((bare, "f.target".into(), dirty));
        }
        // A `where` or `let rec` helper `go` of `f` is `f.go`, whatever it is called: inside
        // `namespace f` and for `f.target`, `go` is Lean's `f.go`, not the root `go`. So is a
        // theorem's `where` helper.
        for dirty in [true, false] {
            let body = ["1", "sorry"][usize::from(dirty)];
            let where_def = format!("def f : Nat := go\n  where go : Nat := {body}");
            let let_rec = format!("def f : Nat :=\n  let rec go : Nat := {body}\n  go");
            for decl in [where_def, let_rec] {
                let header = format!(
                    "def go : Nat := 0\n{decl}\nnamespace f\ntheorem target : go = go := rfl\n\
                     end f\n"
                );
                owned.push((header, "f.target".into(), dirty));
                let dotted =
                    format!("def go : Nat := 0\n{decl}\ntheorem f.target : go = go := rfl\n");
                owned.push((dotted, "f.target".into(), dirty));
            }
            let theorem = format!(
                "theorem go : True := trivial\ntheorem f : True := go\n  where go : True := {}\n\
                 namespace f\ntheorem target : True := go\nend f\n",
                ok(dirty)
            );
            owned.push((theorem, "f.target".into(), dirty));
        }
        let cases: Vec<_> = owned
            .iter()
            .map(|(src, decl, rejects)| (src.clone(), decl.as_str(), *rejects))
            .collect();
        assert_cone_agrees_with_lean("cone_generated_names", &cases)?;
        // The cost: past an owner the lookup goes on, so a sorry'd root `go` refuses a target that
        // Lean reads as using the clean `f.go`.
        let costly = "def go : Nat := sorry\ndef f : Nat := go\n  where go : Nat := 1\n\
                      namespace f\ntheorem target : go = go := rfl\nend f\n";
        let split = split_lean_source(costly, &[]);
        let idx =
            splitter::find_decl_shard_index(&split.shards, "f.target")?.context("f.target")?;
        assert!(audited_cone_source(costly, &split.shards[idx]).is_err());
        Ok(())
    }

    /// `t.foo` is `T.foo`, which the resolver does not see; the cone answers it with the
    /// parent's `S.foo`. A dropped `T.foo` that reaches a sorry, by `(U.mk).bar` or by name,
    /// makes a field-notation `.foo` force the whole-file audit.
    #[test]
    fn test_cone_field_notation_reaching_sorry_through_a_dropped_declaration() -> Result<()> {
        let file = |dirty: bool, lemma: &str, body: &str| {
            let dirty = ["trivial", "sorry"][dirty as usize];
            format!(
                "structure S\ntheorem S.foo (s : S) : True := trivial\nstructure T extends S\n\
                 {lemma} := {dirty}\ntheorem T.foo (t : T) : True := {body}\n\
                 theorem target (t : T) : True ∧ True := ⟨t.foo, S.foo t.toS⟩\n"
            )
        };
        let via_field = "structure U\ntheorem U.bar (u : U) : True";
        let mut cases = Vec::new();
        for dirty in [true, false] {
            cases.push((file(dirty, via_field, "(U.mk).bar"), "target", dirty));
            cases.push((file(dirty, "theorem bad : True", "bad"), "target", dirty));
        }
        // `simp` uses `bad` with no word naming it.
        let simp_lemma = "def g : Nat := 0\n@[simp] theorem bad : g = 0";
        let dirty_simp = file(true, simp_lemma, "by\n  have : g = 0 := by simp\n  trivial");
        let clean_simp = swap(&dirty_simp, "g = 0 := sorry", "g = 0 := rfl");
        cases.push((dirty_simp, "target", true));
        cases.push((clean_simp, "target", false));
        // A `namespace`, `section` or `end` header names no declaration: the tainted `Bar` after
        // the unclean `wip` leaves the cone the target alone.
        let headers = "def g : Nat := 0\n@[simp] theorem wip : g = 0 := sorry\n\
                       structure Bar where x : Nat\nnamespace Bar\nsection Bar\n\
                       theorem one : True := trivial\nend Bar\nend Bar\n\
                       theorem target : 1 + 1 = 2 := rfl\n";
        cases.push((headers.to_string(), "target", false));
        // A `def` or a theorem owns no name Lean does not generate under it (`Foo.rfl`).
        for owner in ["def Foo : Nat := sorry", "theorem Foo : True := sorry"] {
            let src =
                format!("{owner}\nnamespace Foo\ntheorem target : 1 + 1 = 2 := rfl\nend Foo\n");
            cases.push((src, "Foo.target", false));
        }
        assert_cone_agrees_with_lean("cone_taint", &cases)
    }

    /// #848 notes, case 3: Lean wraps a `mutual` block in its members' common namespace, `A`
    /// here; pruned to `A.B.user`, the block's namespace becomes `A.B` and `helper` would be
    /// `A.B.helper`. The siblings stay whenever pruning would narrow the namespace.
    #[test]
    fn test_cone_mutual_pruning_keeps_the_block_namespace() -> Result<()> {
        let file = |outer: &str, helpers: &str, user: &str, other: &str| {
            let (open, close) = if outer.is_empty() {
                (String::new(), String::new())
            } else {
                (format!("namespace {outer}\n"), format!("end {outer}\n"))
            };
            format!(
                "{open}namespace A\n{helpers}end A\nmutual\ntheorem A.B.user : True := {user}\n\
                 theorem A.C.other : True := {other}\nend\n{close}"
            )
        };
        let nat = "theorem helper : True := trivial\ndef B.helper : Nat := 0\n";
        let two_refs = "(fun (_ : Nat) => helper) B.helper";
        // `open Nat in mutual` leaves the members as commands of their own.
        let in_mutual = file(
            "",
            "theorem helper : True := sorry\ntheorem B.helper : True := trivial\n",
            "helper",
            "trivial",
        );
        let in_mutual = swap(&in_mutual, "end A\nmutual\n", "end A\nopen Nat in mutual\n");
        let cases = [
            (
                format!("{in_mutual}theorem target : True := A.B.user\n"),
                "target",
                true,
            ),
            (file("", nat, two_refs, "trivial"), "A.B.user", false),
            (file("ChC", nat, two_refs, "trivial"), "ChC.A.B.user", false),
            (file("", nat, "helper", "trivial"), "A.B.user", false),
            (
                file(
                    "",
                    "theorem helper : True := trivial\ntheorem B.helper : True := sorry\n",
                    "helper",
                    "trivial",
                ),
                "A.B.user",
                false,
            ),
            (
                file(
                    "",
                    "theorem helper : True := sorry\ndef B.helper : Nat := 0\n",
                    two_refs,
                    "trivial",
                ),
                "A.B.user",
                true,
            ),
            // In `A.B`, `val` would be the projection `A.B.val`, a name the file never writes.
            (
                file(
                    "",
                    "theorem val : True := trivial\nstructure B where\n  val : Nat\n",
                    "(fun (_ : A.B) => val) ⟨0⟩",
                    "trivial",
                ),
                "A.B.user",
                false,
            ),
            // In `Nat.le`, `step` would be the imported `Nat.le.step`, which the file never names:
            // it does not fit `True` (a clean file refused), and it fits `step Nat.le.refl`, which
            // Lean rejects.
            (
                "theorem Nat.step : True := trivial\nmutual\ntheorem Nat.le.user : True := step\n\
                 theorem Nat.other : True := trivial\nend\ntheorem target : True := Nat.le.user\n"
                    .to_string(),
                "target",
                false,
            ),
            (
                "theorem Nat.step : True := trivial\nmutual\n\
                 theorem Nat.le.user : (0 : Nat) ≤ 0 + 1 := step Nat.le.refl\n\
                 theorem Nat.other : True := trivial\nend\n\
                 theorem target : (0 : Nat) ≤ 0 + 1 := Nat.le.user\n"
                    .to_string(),
                "target",
                true,
            ),
        ];
        assert_cone_agrees_with_lean("cone_mutual_namespace", &cases)?;
        // The cost: pruning the sorry'd `A.C.other` would narrow the namespace, so it stays and
        // the cone refuses `A.B.user`, which Lean verifies.
        let costly = file("", nat, "helper", "sorry");
        let split = split_lean_source(&costly, &[]);
        let idx = splitter::find_decl_shard_index(&split.shards, "A.B.user")?.context("user")?;
        assert!(audited_cone_source(&costly, &split.shards[idx]).is_err());
        Ok(())
    }

    /// A binder hides only its own scope: in `⟨fun x => x, x, keep⟩` the second `x` is `N.x`,
    /// as is `x` after `⟨fun x => x⟩`, and a constructor's `(x : Nat)` stops at the next `|`.
    /// Outside an inductive a `|` starts no constructor, so `id <| (x : True)` names `N.x`, and
    /// `⋃₀ x` takes no comma, so the `,` after it ends the `fun`.
    #[test]
    fn test_cone_binder_scopes_end_where_lean_ends_them() -> Result<()> {
        let file = |dirty: bool, decls: &str| {
            let dirty = ["trivial", "sorry"][dirty as usize];
            format!(
                "theorem x : True := trivial\ntheorem keep : True := x\nnamespace N\n\
                 theorem x : True := {dirty}\n{decls}end N\n"
            )
        };
        let anon = "theorem target : (True → True) ∧ True ∧ True := ⟨fun x => x, x, keep⟩\n";
        let close = "theorem target : True :=\n  \
                     (fun (_ : Nonempty (True → True)) (y : True) => keep) ⟨fun x => x⟩ x\n";
        let ctor = "inductive K\n  | a (x : Nat) : K\n  | b (h : x = x) : K\n\
                    theorem target : True := by\n  have := K.b\n  exact keep\n";
        let have = "theorem target : True ∧ True := ⟨have x := keep; x, x⟩\n";
        let let_ = "theorem target : True ∧ True := ⟨let x := keep; x, x⟩\n";
        let by_keep = |tactics: &str| format!("by\n  have := keep\n{tactics}");
        let pipe = by_keep("  exact id <| (x : True)\n");
        let pipe = format!("theorem target : True := {pipe}");
        let first = by_keep("  first | exact (x : True) | trivial\n");
        let first = format!("theorem target : True := {first}");
        let or = "theorem target (h : True ∨ True) : True :=";
        let rcases = by_keep("  rcases h with a | b\n  · exact (x : True)\n  · exact (x : True)\n");
        let rcases = format!("{or} {rcases}");
        let arms = "  cases h with\n  | inl a => exact (x : True)\n  | inr b => exact (x : True)\n";
        let arms = format!("{or} {}", by_keep(arms));
        let class_ctor = swap(ctor, "inductive K", "class inductive K");
        let union = "local notation \"⋃₀\" a => a\n\
                     theorem target : (True → True) ∧ True ∧ True := ⟨fun x => ⋃₀ x, x, keep⟩\n";
        let mut cases = Vec::new();
        for dirty in [true, false] {
            let more = [&pipe, &first, &rcases, &arms, &class_ctor].map(String::as_str);
            let terms = [anon, close, ctor, have, let_, union];
            for decls in terms.into_iter().chain(more) {
                cases.push((file(dirty, decls), "N.target", dirty));
            }
        }
        // Without a namesake: a dropped `bad` would leave `first` its clean branch, and a dropped
        // `lem` would leave the cone an unknown name.
        let first_bad = "theorem bad : True := sorry\n\
                         theorem target : True := by\n  first | exact (bad : True) | trivial\n";
        cases.push((first_bad.to_string(), "target", true));
        let pipe_lem = "theorem lem : True := trivial\n\
                        theorem target : True := id <| (lem : True)\n";
        cases.push((pipe_lem.to_string(), "target", false));
        // A `,` inside `⟨⟩` or of a `∀ y,` in a `fun` body does not end the binder's scope, and a
        // constructor's binders reach its own type.
        let pair = "theorem target : True → True ∧ True := fun x => ⟨x, x⟩\n";
        let forall = "theorem target : (fun x => ∀ y : True, x = y) keep := fun _ => rfl\n";
        let own = "inductive K\n  | a (x : Nat) (h : x = x) : K\n\
                   theorem target : True := by\n  have := K.a\n  exact keep\n";
        let class_own = swap(own, "inductive K", "class inductive K");
        for decls in [pair, forall, own, class_own.as_str()] {
            cases.push((file(true, decls), "N.target", false));
        }
        assert_cone_agrees_with_lean("cone_binder_scopes", &cases)
    }

    /// An `... in` prefix applies to the next command only: with `sib` dropped, `open Op in`,
    /// `set_option autoImplicit true in` and `attribute [local simp] helper in` must not reach
    /// `target`, where Lean never applies them.
    #[test]
    fn test_cone_in_prefix_goes_with_its_command() -> Result<()> {
        let ops = "def ux : Nat := 0\nnamespace Op\ntheorem ux : True := trivial\nend Op\n";
        let sib = "theorem sib : True := trivial\n";
        let no_auto = "set_option autoImplicit false\n";
        let auto_in = "set_option autoImplicit true in\n";
        // `ux` is the root `Nat` one in `target`; `Op.ux` only where `Op` is open.
        let both = "theorem target : True ∧ True := ⟨Op.ux, ux⟩\n";
        let op_ux = swap(both, ", ux⟩", ", Op.ux⟩");
        let unbound = "theorem target (h : P) : True := trivial\n";
        let bound = "theorem target (h : True) : True := trivial\n";
        let op_in = "open Op in\n";
        let chain = format!("{no_auto}{ops}{auto_in}{op_in}{sib}");
        let attr = "def f (n : Nat) : Nat := n\ntheorem helper : f 0 = 0 := rfl\n\
                    attribute [local simp] helper in\n";
        let simp = "theorem target : f 0 = 0 := by simp\n";
        let cases = [
            (format!("{attr}{sib}{simp}"), true),
            (format!("{attr}{simp}"), false),
            (format!("{ops}{op_in}{sib}{both}"), true),
            (format!("{ops}{op_in}{sib}{op_ux}"), false),
            (format!("{no_auto}{auto_in}{sib}{unbound}"), true),
            (format!("{no_auto}{auto_in}{sib}{bound}"), false),
            (format!("{chain}{unbound}"), true),
            // `set_option .. in` joins the next line's span; two `open .. in` lines are two.
            (format!("{ops}{op_in}open Nat in\n{sib}{both}"), true),
            (format!("{ops}{op_in}theorem target : True := ux\n"), false),
        ];
        let mut cases = Vec::from(cases.map(|(src, lean)| (src, "target", lean)));
        // A global `attribute [simp] helper in` is an error (Lean adds `simp` anyway); a scoped
        // one outlives `sib`, in its namespace and where that is opened again.
        let global = swap(attr, "local simp", "simp");
        cases.push((format!("{global}{sib}{simp}"), "target", true));
        let scoped = format!("namespace N\n{}{sib}", swap(attr, "local", "scoped"));
        cases.push((format!("{scoped}{simp}end N\n"), "N.target", false));
        let reopened = "end N\nopen N\ntheorem target : N.f 0 = 0 := by simp\n";
        cases.push((format!("{scoped}{reopened}"), "target", false));
        // So it does behind an `open .. in` on its line.
        let scoped_open = swap(&scoped, "attribute", "open Nat in attribute");
        cases.push((format!("{scoped_open}{simp}end N\n"), "N.target", false));
        cases.push((format!("{scoped_open}{reopened}"), "target", false));
        // A list that is not all `local` may outlive `sib` (a global entry, or a scoped one
        // beside a local one), so with `sib` dropped the cone is the whole file. Else the cone
        // keeps a sorry'd `helper` without the attribute that makes `simp` use it, and verifies
        // the target with only the hygiene refusal in the way.
        let sorried = |list: &str| {
            format!(
                "namespace N\ndef f (n : Nat) : Nat := n\ntheorem helper : f 0 = 0 := sorry\n\
                 attribute [{list}] helper in\n{sib}\
                 theorem target : f 0 = 0 := by first | simp | rfl\nend N\n"
            )
        };
        for list in ["simp", "local simp, scoped simp", "scoped simp, local simp"] {
            cases.push((sorried(list), "N.target", true));
        }
        // On one line, each `open .. in` applies to the command after it, read under those
        // before it (`Inner` is `A.Inner`), with a `set_option .. in` before or between them.
        let use_ux = "theorem target : True := by first | exact ux | trivial\n";
        for dirty in [true, false] {
            let ux = ["trivial", "sorry"][usize::from(dirty)];
            let ux = format!("theorem ux : True := {ux}\n");
            let in_a = format!("namespace A\n{ux}end A\nopen A in open Nat in\n{use_ux}");
            cases.push((in_a, "target", dirty));
            for line in [
                "open A in open Inner in",
                "open A in set_option autoImplicit true in open Inner in",
                "set_option autoImplicit true in open A in open Inner in",
            ] {
                let src = format!("namespace A.Inner\n{ux}end A.Inner\n{line}\n{use_ux}");
                cases.push((src, "target", dirty));
            }
        }
        assert_cone_agrees_with_lean("cone_in_prefix", &cases)?;
        // The cost: with a sorry anywhere, the whole file refuses a clean target there.
        let clean = swap(&sorried("local simp, scoped simp"), ":= sorry", ":= rfl");
        let costly = format!("theorem stray : False := sorry\n{clean}");
        let split = split_lean_source(&costly, &[]);
        let idx = splitter::find_decl_shard_index(&split.shards, "N.target")?.context("target")?;
        assert!(audited_cone_source(&costly, &split.shards[idx]).is_err());
        Ok(())
    }

    /// #790: a dotted declaration's body resolves short names in its implicit namespace first.
    #[test]
    fn test_cone_dotted_decl_implicit_namespace() -> Result<()> {
        for (inner_dirty, user) in [
            (true, "theorem Nat.user : True := helper"),
            (false, "theorem Nat.user : True := helper"),
            (true, "theorem _root_.Nat.user : True := helper"),
            (
                true,
                "mutual\ntheorem Nat.user : True := helper\ndef Nat.b := 0\nend",
            ),
            (
                false,
                "coinductive Nat.P | k : helper → P\ntheorem Nat.user : P := .k",
            ),
        ] {
            // `coinductive` keeps both scopes' candidates; `_root_` opens no namespace.
            let exact = !user.starts_with("coinductive");
            let uses_inner = exact && !user.contains("_root_");
            let (outer, inner) = [("sorry", "trivial"), ("trivial", "sorry")][inner_dirty as usize];
            let src = format!(
                "namespace ChC\ntheorem wip : False := sorry\ntheorem helper : True := {outer}\n\
                 theorem Nat.helper : True := {inner}\n{user}\nend ChC\n"
            );
            let decl = ["ChC.Nat.user", "Nat.user"][user.contains("_root_") as usize];
            let cone = cone_for(&src, decl)?;
            let names = ["theorem helper", "theorem Nat.helper"];
            let (keep, other) = (names[uses_inner as usize], names[!uses_inner as usize]);
            assert!(cone.contains(keep), "{cone}");
            assert!(!cone.contains("theorem wip"), "{cone}");
            assert!(!exact || !cone.contains(other), "{cone}");
        }
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let scratch =
            PrivateScratchDir::create(&verified_private_temp_scratch_base()?, "cone_dotted")?;
        let dir = &scratch.path;
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        let src = "namespace ChC\ntheorem wip : False := sorry\n\
                   inductive Nat where\n  | zero : Nat\n  | succ : Nat → Nat\n\
                   postfix:100 \"++\" => Nat.succ\n\
                   abbrev Nat.add : Nat → Nat → Nat\n  | .zero, m => m\n  \
                   | .succ n, m => (Nat.add n m)++\n\
                   instance Nat.instAdd : Add Nat where add := add\n\
                   theorem Nat.succ_add (n m : Nat) : n++ + m = (n + m)++ := by rfl\n\
                   theorem Nat.add_zero (n : Nat) : n + .zero = n := by\n  induction n with\n  \
                   | zero => rfl\n  | succ n ih => rw [succ_add, ih]\nend ChC\n";
        assert!(!cone_for(src, "ChC.Nat.add_zero")?.contains("theorem wip"));
        // Neon's counterexamples: Lean skips a `protected` match for an atomic name; escaped
        // field notation and unspaced/escaped selective `open`s keep the sorry'd declaration.
        let ce1 = |m| {
            format!(
                "theorem helper : True := trivial\ntheorem keep_root : True := helper\n\
                 namespace ChC\ntheorem helper : True := sorry\n\
                 {m} theorem Nat.helper : True := trivial\ntheorem Nat.user : True := by\n  \
                 have _ := keep_root\n  exact helper\nend ChC\n"
            )
        };
        let op = |ns: &str, open: &str| {
            format!(
                "def Op := Nat\nnamespace {ns}\ntheorem ux (s : Op) : True := sorry\n\
                 end {ns}\nopen {open}\ntheorem target (s : Op) : True := "
            )
        };
        let child = "structure Base where\n  x : Nat := 0\ntheorem Base.ux (_ : Base) : True := \
             trivial\ntheorem keep : True := Base.ux {}\nstructure Child extends Base\ntheorem \
             Child.ux (_ : Child) : True := sorry\ntheorem target (s : Child) : True := by\n  \
             have _ := keep\n  exact s.«ux»\n";
        // Neon (s837a2): `s!"{..}"` interpolations are live code naming the sorry'd `Child.ux`.
        // Keeping `Base.ux` without writing `.ux` (`k1`) is what made the s837a2 cone clean.
        let neon = |keep: &str| {
            format!(
                "structure Base where\n  x : Nat := 0\ndef Base.ux (_ : Base) : String := \"ok\"\n\
                 {keep}\nstructure Child extends Base\ndef Child.ux (_ : Child) : String := sorry\n\
                 theorem target (s : Child) : True := by\n  have _ := keep\n  "
            )
        };
        let k0 = "theorem keep : Base.ux {} = \"ok\" := rfl";
        let k1 = "namespace Base\ntheorem keep : ux {} = \"ok\" := rfl\nend Base\nopen Base";
        let have = |e: &str| format!("have _ : String := {e}\n  trivial\n");
        let op_in = r#"s!"{open Op(ux) in (fun _ => 0) (ux s)}""#;
        for (src, decl) in [
            (src.into(), "ChC.Nat.add_zero"),
            (ce1("protected"), "ChC.Nat.user"),
            (ce1("@[simp] protected"), "ChC.Nat.user"),
            (ce1("private protected"), "ChC.Nat.user"),
            (child.into(), "target"),
            (op("Op", "Op(ux)") + "ux s\n", "target"),
            (op("«A B»", "«A B» renaming ux → wx") + "wx s\n", "target"),
            (op("«A B»", "«A B» hiding ux") + "«A B».ux s\n", "target"),
            (neon(k0) + &have(r#"s!"{s.ux}""#), "target"),
            (neon(k1) + &have(r#"s!"{s.ux}""#), "target"),
            (neon(k1) + &have(r#"s!"{s!"{s.«ux»}"}""#), "target"),
            (op("Op", "Nat") + "by\n  " + &have(op_in), "target"),
        ] {
            let cone = cone_for(&src, decl)?;
            fs::write(dir.join("C.lean"), format!("{cone}\n#print axioms {decl}"))?;
            let mut lean = Command::new("lean");
            let out = lean.arg("C.lean").current_dir(dir).output()?;
            let stdout = String::from_utf8_lossy(&out.stdout);
            // Lean resolves `helper` to a `private protected` `ChC.Nat.helper` (clean).
            let dirty = decl != "ChC.Nat.add_zero" && !src.contains("private");
            let ok = stdout.contains("[sorryAx]") == dirty;
            assert!(out.status.success() && ok, "{cone}\n{stdout}");
        }
        scratch.remove()?;
        Ok(())
    }

    /// A dropped unclean declaration that `export`, `open ... renaming/hiding/(..)` or field
    /// notation could still denote forces a whole-file audit.
    #[test]
    fn test_cone_unmodeled_resolution_fails_closed() -> Result<()> {
        for ns in ["Op", "«A B»"] {
            let op = format!("def Op := Nat\nnamespace {ns}\ntheorem ux : Op → True := sorry\n");
            for (pre, proof, whole_file) in [
                ("export Op (ux)", "ux s", true),
                ("open NS renaming ux → vx", "vx s", true),
                ("open NS hiding ux", "trivial", true),
                ("", "by open NS(ux) in exact ux s", true),
                ("open Nat NS (ux) in", "ux s", true),
                ("alias vx := ux", "trivial", true),
                ("", "s.ux", true),
                ("", "s.«ux»", true),
                ("", "s. «ux»", true),
                ("", r#"s!"{s.ux}""#, true),
                ("", r#"m!"{s.«ux»}""#, true),
                ("", r#"s!"{s!"{s.ux}"}""#, true),
                ("", r#"s!"{open NS(ux) in ux s}""#, true),
                ("", r#"s!"{s}.{ux}""#, false),
                ("", "(s : Op).uxy", false),
                ("open NS", "trivial", false),
            ] {
                let pre = format!("end {ns}\n{}", pre.replace("NS", ns));
                let src = format!("{op}{pre}\ntheorem target (s : Op) : True := {proof}\n");
                let cone = cone_for(&src, "target")?;
                assert_eq!(cone == src, whole_file, "{cone}");
                assert!(whole_file || !cone.contains("theorem ux"), "{cone}");
            }
        }
        let neon = "structure Base where\n  ux : True := trivial\nstructure Sub extends Base\n\
                    namespace Sub\ntheorem ux (s : Sub) : True := sorry\nend Sub\n\
                    theorem target (s : Sub) : True := s.«ux»\n";
        assert_eq!(cone_for(neon, "target")?, neon);
        for cmd in ["class inductive\nA.B : Prop", "class abbrev\tA.B := Nat"] {
            assert_eq!(cone_classify_decl(cmd).unwrap().1, "A.B", "{cmd}");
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

fn cone_is_incomplete_prefix_only(orig_chunk: &str, clean_chunk: &str) -> bool {
    let trimmed = clean_chunk.trim();
    if trimmed.is_empty() {
        return !orig_chunk.trim_start().starts_with("/-!");
    }
    cone_has_unbalanced_delimiters(trimmed) || splitter::strip_decl_prefixes(trimmed).is_empty()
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

        if track_scopes && mutual_depth > 0 {
            if at_cmd_indent {
                if cone_starts_command(trimmed, "mutual") {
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
            } else if cone_starts_command(trimmed, "mutual") {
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

fn cone_split_mutual_subspans<'a>(
    span: &ConeTopSpan<'a>,
) -> Option<(&'a str, Vec<ConeTopSpan<'a>>, &'a str)> {
    let trimmed_clean = span.clean_text.trim_start();
    if !cone_starts_command(trimmed_clean, "mutual") {
        return None;
    }
    let orig = span.orig_text;
    let clean = span.clean_text;
    if orig.len() != clean.len() {
        return None;
    }
    let first_nl = orig.find('\n')?;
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
    let inner = cone_segment_commands(
        body_orig,
        body_clean,
        span.start_line + 1,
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

/// `clean_cmd` past the `open ... in` prefixes it starts with, which `strip_decl_prefixes` keeps:
/// on one line, `open Nat in theorem foo ..` is the declaration `foo`.
fn cone_skip_open_in_prefixes(clean_cmd: &str) -> &str {
    let mut cmd = clean_cmd;
    loop {
        let rest = splitter::strip_decl_prefixes(cmd);
        let Some(after) = rest
            .strip_prefix("open")
            .filter(|r| r.starts_with(char::is_whitespace))
        else {
            return cmd;
        };
        if cone_open_clause(&cone_words(after)[1..]).1.is_none() {
            return cmd;
        }
        let mut offset = 0;
        let in_end = after
            .split_inclusive(char::is_whitespace)
            .find_map(|piece| {
                offset += piece.len();
                (piece.trim_end() == "in").then_some(offset)
            });
        match in_end {
            Some(end) => cmd = &after[end..],
            None => return cmd,
        }
    }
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
        "irreducible_def",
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
    let rest = splitter::strip_decl_prefixes(cone_skip_open_in_prefixes(clean_cmd));
    for &kw in KWS {
        if let Some(mut after) = rest.strip_prefix(kw) {
            if after.is_empty() || after.starts_with(char::is_whitespace) || after.starts_with('[')
            {
                after = after.trim_start();
                if let (Some(("inductive" | "abbrev", r)), "class") =
                    (after.split_once(char::is_whitespace), kw)
                {
                    after = r.trim_start();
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

/// Namespace Lean opens around a dotted declaration's body (`expandDeclNamespace?`), and whether
/// that is certain: other kinds (`coinductive`, `irreducible_def`) keep both scopes' candidates.
fn cone_decl_implicit_namespace(clean_cmd: &str) -> (Vec<String>, bool) {
    let Some((kw, raw_name)) = cone_classify_decl(clean_cmd) else {
        return (Vec::new(), true);
    };
    let mut components = splitter::split_lean_name_components(&raw_name);
    if components.first().is_some_and(|c| *c == "_root_") {
        return (Vec::new(), true);
    }
    components.pop();
    let certain = "theorem lemma def abbrev structure class inductive instance axiom opaque"
        .split(' ')
        .any(|k| k == kw);
    let canon = splitter::canonical_lean_name_component;
    (components.into_iter().map(canon).collect(), certain)
}

/// The namespace Lean adds around a `mutual` block (`expandMutualNamespace`): the common prefix
/// of its declarations' namespaces when every declaration is expanded, else none. Any other
/// command in the block (a preamble Lean may hoist) makes the result uncertain.
fn cone_mutual_implicit_namespace(subs: &[ConeTopSpan<'_>]) -> (Vec<String>, bool) {
    let mut common: Option<Vec<String>> = None;
    let mut certain = true;
    for sub in subs {
        if cone_classify_decl(sub.clean_text).is_none() {
            certain = false;
            continue;
        }
        let (namespace, sure) = cone_decl_implicit_namespace(sub.clean_text);
        if namespace.is_empty() {
            return (Vec::new(), true);
        }
        certain &= sure;
        let prev = common.get_or_insert_with(|| namespace.clone());
        while !namespace.starts_with(prev) {
            prev.pop();
        }
    }
    (common.unwrap_or_default(), certain)
}

/// Lookup prefixes of `namespace` extended by a declaration's implicit namespace, innermost
/// first, then the root (`ChC` + `[Nat]` gives `ChC.Nat.`, `ChC.`, `""`).
fn cone_scope_prefixes(namespace: &str, implicit: &[String]) -> Vec<String> {
    let components: Vec<&str> = splitter::split_lean_name_components(namespace)
        .into_iter()
        .chain(implicit.iter().map(String::as_str))
        .collect();
    (0..=components.len())
        .rev()
        .map(|len| components[..len].iter().map(|c| format!("{c}.")).collect())
        .collect()
}

/// Whether a declaration has helpers of its own: a `where` clause or a `let rec`, each named
/// under the declaration (`where go` and `let rec go` in `f` are both `f.go`). A `where` that
/// gives a structure's fields counts too; that only keeps the declaration where a lookup tries a
/// name under it.
fn cone_has_helpers(clean_text: &str) -> bool {
    let mut words = clean_text
        .split(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '.' | '\'')))
        .filter(|word| !word.is_empty());
    let mut after_let = false;
    words.any(|word| {
        let helper = word == "where" || (after_let && word == "rec");
        after_let = word == "let";
        helper
    })
}

/// Whether Lean may generate `name` under a `def` or a theorem: an equation or unfolding lemma
/// (`f.eq_1`, `f.eq_def`), a matcher or an abstracted proof (`f.match_1`, `f.proof_1`), a
/// functional induction or cases principle, a congruence lemma, or a recursion helper
/// (`f._unary`).
fn cone_def_generated_name(name: &str) -> bool {
    let numbered = |prefix: &str| {
        name.strip_prefix(prefix)
            .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
    };
    numbered("eq_")
        || numbered("match_")
        || numbered("proof_")
        || matches!(
            name,
            "eq_def"
                | "eq_unfold"
                | "induct"
                | "induct_unfolding"
                | "mutual_induct"
                | "mutual_induct_unfolding"
                | "fun_cases"
                | "fun_cases_unfolding"
                | "fixpoint_induct"
                | "partial_correctness"
                | "congr_simp"
                | "_unary"
                | "_binary"
                | "_mutual"
                | "_unfold"
                | "_sunfold"
                | "_unsafe_rec"
        )
}

/// The namespaces an `open` clause opens and the index of the `in` ending it, from the words
/// after `open`: none for `open scoped`, and `X` for `open X hiding a`, `open X (a)` and
/// `open X renaming a → b`, whose other words name what `X` exports.
fn cone_open_clause<'a>(words: &[&'a str]) -> (Vec<&'a str>, Option<usize>) {
    let ident = |w: &str| {
        !matches!(w, "in" | "hiding" | "renaming")
            && cone_take_leading_ident(w).is_some_and(|(n, r)| n == w && r.is_empty())
    };
    let scoped = words.first() == Some(&"scoped");
    let mut i = usize::from(scoped);
    let names: Vec<&str> = words[i..]
        .iter()
        .copied()
        .take_while(|w| ident(w))
        .collect();
    i += names.len();
    let skip = |from: usize, keep: &dyn Fn(&str) -> bool| {
        words
            .get(from..)
            .map_or(0, |rest| rest.iter().take_while(|w| keep(w)).count())
    };
    match words.get(i).copied() {
        Some("hiding") => i += 1 + skip(i + 1, &ident),
        Some("renaming") => {
            i += 1 + skip(i + 1, &|w| ident(w) || matches!(w, "→" | "-" | ">" | ","));
        }
        Some("(") => i += 2 + skip(i + 1, &|w| w != ")"),
        _ => {}
    }
    let names = if scoped { Vec::new() } else { names };
    (names, (words.get(i) == Some(&"in")).then_some(i))
}

/// The namespaces `open N` may open: `N` under each of `scopes` (enclosing namespaces, the root
/// last) and under each of `opens`. `resolveNamespace` takes the innermost scope reading that
/// exists and every open one that exists, and an import can make one exist (`open le` in
/// `namespace Nat` opens the core `Nat.le`), so a dependency lookup tries every reading `keep`
/// takes: one that holds no declaration of the file only costs lookups.
fn cone_open_readings(
    name: &str,
    scopes: &[String],
    opens: &[String],
    keep: impl Fn(&str) -> bool,
) -> Vec<String> {
    let name = splitter::canonicalize_lean_name(name);
    let mut seen = HashSet::new();
    let readings = scopes
        .iter()
        .chain(opens)
        .map(|prefix| format!("{prefix}{name}"));
    readings
        .filter(|ns| keep(ns) && seen.insert(ns.clone()))
        .collect()
}

/// Of `open N`'s readings, the ones Lean takes when only the file's declarations exist: the
/// innermost scope reading `declared` holds a namespace (else the root one) and each open one it
/// holds. A reading `declared` says may be one (`Some(false)`: a `def` or a theorem, once Lean
/// adds its `f.match_1`) leaves no telling, `None`, and so does an inner scope or open reading
/// the file names declarations under only `later`: an import may already make it a namespace
/// (`open le` in `namespace Nat`, or under `open Nat`, is the core `Nat.le`), which Lean takes
/// over the outer readings or opens beside the root one. Trigger matching reads only these, so a
/// lemma about `Outer.T.f` is not also read as one about `T.f`.
fn cone_exact_open_readings(
    name: &str,
    scopes: &[String],
    opens: &[String],
    declared: impl Fn(&str) -> Option<bool>,
    later: impl Fn(&str) -> bool,
) -> Option<Vec<String>> {
    let name = splitter::canonicalize_lean_name(name);
    let read = |prefix: &String| format!("{prefix}{name}");
    let mut readings = Vec::new();
    let root = scopes.len().saturating_sub(1);
    for (i, ns) in scopes.iter().map(read).enumerate() {
        match declared(&ns) {
            Some(true) => {
                readings.push(ns);
                break;
            }
            Some(false) => return None,
            None if i < root && later(&ns) => return None,
            None => {}
        }
    }
    if readings.is_empty() {
        readings.push(name.clone());
    }
    for ns in opens.iter().map(read) {
        match declared(&ns) {
            Some(true) => readings.push(ns),
            Some(false) => return None,
            None if later(&ns) => return None,
            None => {}
        }
    }
    Some(readings)
}

/// Past this many choices of a candidate per name, a lemma is kept without reading them.
const CONE_TRIGGER_READINGS_CAP: usize = 256;

/// Whether the last word of `text` is `word`: an `... in` prefix ends with `in`.
fn cone_ends_with_word(text: &str, word: &str) -> bool {
    text.split_whitespace().last() == Some(word)
}

/// Past this many open namespace readings in force at once, the cone audits the whole file.
const CONE_OPEN_READINGS_CAP: usize = 4096;

/// What an `... in` prefix does to an `open` in the command after it. Lean's `c in cmd` is
/// `section c cmd end`, so that `open` ends with the section; `#guard_msgs in` and
/// `#info_trees in` elaborate `cmd` where they stand, so it stays in force. Of a chain, the
/// greatest kind holds; another prefix (a file's own `elab ".." " in " c:command`, say) may do
/// either, and the file is then audited whole.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum ConeInPrefix {
    InPlace,
    Unknown,
    Section,
}

/// The kind of the `... in` prefix that starts at `words[at]`.
fn cone_in_prefix_kind(words: &[&str], at: usize) -> ConeInPrefix {
    match words[at] {
        "open" | "set_option" | "attribute" | "include" | "omit" | "variable" | "universe" => {
            ConeInPrefix::Section
        }
        "#" if matches!(words.get(at + 1), Some(&("guard_msgs" | "info_trees"))) => {
            ConeInPrefix::InPlace
        }
        _ => ConeInPrefix::Unknown,
    }
}

/// Whether `clean_text` is `attribute [..] h in` with every entry `kind`: `scoped` ones outlive
/// the command after `in`, in their namespace and wherever that is opened again; `local` ones
/// end with that command.
fn cone_attribute_entries_are(clean_text: &str, kind: &str) -> bool {
    let rest = splitter::strip_decl_prefixes(clean_text).strip_prefix("attribute");
    let list = rest.and_then(|r| r.trim_start().strip_prefix('[')?.split_once(']'));
    list.is_some_and(|(list, _)| {
        list.split(',')
            .all(|entry| entry.split_whitespace().next() == Some(kind))
    })
}

/// What a name lookup in the cone is for. Lean looks a name up at the root and in the opened
/// namespaces as one candidate set and takes the candidate that fits (two that fit are an
/// ambiguity error). An attribute's target and an alias's right-hand side stop at the root's
/// hit; what a lemma or an instance is about is read over the whole set, with Lean's reading of
/// each open and the command's own `open ... in`s; a dependency the cone must keep also takes
/// every reading of the opens, and the owners of an unlisted name it tries before a hit, which
/// keep the lookup going. Each finds all that the one before it finds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ConeLookup {
    AttributeTarget,
    Trigger,
    Edge,
}

/// Identifiers (dotted, `«...»` kept whole) and symbol characters of `clean_text`, sans literals.
/// Interpolations (`s!"{e}"`, nested too) are scanned as segments, each starting with `;`.
fn cone_words(clean_text: &str) -> Vec<&str> {
    let mut words = vec![";"];
    let mut i = 0;
    while i < clean_text.len() {
        let rest = &clean_text[i..];
        let lexeme = splitter::skip_lean_lexeme(clean_text, i).filter(|s| s.is_literal);
        if let Some(end) = splitter::scan_lean_interpolated_string_end(clean_text, i) {
            let slices = cone_interpolations(clean_text, i, end);
            words.extend(slices.into_iter().flat_map(cone_words));
            i = end;
        } else if let Some(span) = lexeme {
            i = span.end;
        } else if let Some((ident, _)) = cone_take_leading_ident(rest) {
            words.push(ident);
            i += ident.len();
        } else {
            let len = rest.chars().next().map_or(1, char::len_utf8);
            if !rest.starts_with(char::is_whitespace) {
                words.push(&rest[..len]);
            }
            i += len;
        }
    }
    words
}

/// `export` or `open X renaming/hiding/(y)`: aliases the prefix resolver does not model.
fn cone_has_alias_command(clean_text: &str) -> bool {
    let words = cone_words(clean_text);
    words.iter().enumerate().any(|(i, w)| {
        *w == "export"
            || (*w == "open"
                && words[i + 1..]
                    .iter()
                    .take_while(|w| {
                        **w != "in" && (**w == "(" || cone_take_leading_ident(w).is_some())
                    })
                    .any(|w| matches!(*w, "(" | "renaming" | "hiding")))
    })
}

/// A `namespace`, `section` or `end` header, whose name refers to no declaration.
fn cone_is_scope_header(clean_text: &str) -> bool {
    let head = splitter::strip_decl_prefixes(clean_text.trim());
    let keyword = |kw: &str| {
        head.strip_prefix(kw)
            .is_some_and(|rest| rest.is_empty() || rest.starts_with(char::is_whitespace))
    };
    keyword("namespace") || keyword("end") || splitter::is_section_header_line(head)
}

/// The `{...}` expression slices of the interpolated string `text[start..end]`.
fn cone_interpolations(text: &str, start: usize, end: usize) -> Vec<&str> {
    let bytes = text.as_bytes();
    let mut slices = Vec::new();
    let mut j = start + 1;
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
                slices.push(&text[start..j]);
                j = (j + 1).min(end);
            }
            _ => j += text[j..].chars().next().unwrap().len_utf8(),
        }
    }
    slices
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
                pending.extend(cone_interpolations(text, i, end));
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
                    && (separator != "where"
                        || cone_take_leading_ident(tail).is_some_and(|(name, _)| name == "where"))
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

fn cone_dependency_tokens(text: &str) -> Vec<String> {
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
            "(" | "[" | "{" | "⦃" | "⟨" => depth += 1,
            ")" | "]" | "}" | "⦄" | "⟩" => depth = depth.saturating_sub(1),
            _ => {}
        }
        pos += token.len();
    }
    let mut bindings: Vec<(&str, usize, usize, usize)> = Vec::new();
    // `⋃₀ s` and `⋂₀ s` take no comma, unlike `⋃ i, s i`.
    let comma_head = |i: usize| {
        let (t, _, end, _) = tokens[i];
        let next = tokens.get(i + 1);
        let zero = next.is_some_and(|n| n.1 == end && n.0.starts_with('₀'));
        matches!(t, "∀" | "∃" | "Π" | "Σ" | "∑" | "∏" | "⋃" | "⋂") && !zero
    };
    // A binder's scope ends at its own bracket's close, `;` (when asked) or a `,` that is not
    // the comma of a `∀ y,`-style binder inside it (`⟨fun x => x, x⟩`).
    let scope_end = |start: usize, depth: usize, semicolon: bool| {
        let mut owed = 0usize;
        tokens
            .iter()
            .enumerate()
            .skip(start)
            .find(|&(i, (t, _, _, d))| {
                owed += usize::from(*d == depth && comma_head(i));
                match *t {
                    _ if *d > depth => false,
                    "," if owed > 0 => {
                        owed -= 1;
                        false
                    }
                    ";" => semicolon,
                    t => matches!(t, ")" | "]" | "}" | "⦄" | "⟩" | ","),
                }
            })
            .map(|(_, t)| t.1)
            .unwrap_or(text.len())
    };
    // Each constructor of an inductive (`| a (x : Nat) : K`) is a signature of its own, and its
    // binders end at the next top-level `|`; the declaration's own binders reach the end. The
    // `|`s of other commands (`<|`, `first |`, `rcases .. with a | b`, match arms) start none.
    let rest = splitter::strip_decl_prefixes(text);
    let rest = rest
        .strip_prefix("class")
        .filter(|r| r.starts_with(char::is_whitespace))
        .map_or(rest, str::trim_start);
    let inductive = cone_take_leading_ident(rest)
        .is_some_and(|(kw, _)| matches!(kw, "inductive" | "coinductive"));
    let bars: Vec<usize> = tokens
        .iter()
        .filter(|t| inductive && t.3 == 0 && t.0 == "|")
        .map(|t| t.1)
        .collect();
    let signature_ends: Vec<usize> = std::iter::once(0)
        .chain(bars.iter().map(|bar| bar + 1))
        .map(|from| {
            tokens[tokens.partition_point(|t| t.1 < from)..]
                .iter()
                .find(|t| t.3 == 0 && matches!(t.0, ":" | ":=" | "|"))
                .map_or(if from == 0 { 0 } else { text.len() }, |t| t.1)
        })
        .collect();
    for (idx, &(token, start, _, d)) in tokens.iter().enumerate() {
        let segment = bars.partition_point(|&bar| bar < start);
        if matches!(token, "(" | "[" | "{" | "⦃") && d == 0 && start < signature_ends[segment] {
            let limit = bars.get(segment).filter(|_| segment > 0);
            let limit = limit.copied().unwrap_or(text.len());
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
                    bindings.push((name, at, tokens[close].2, limit));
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
                let limit = scope_end(end + 1, d, true).min(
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
                .then(|| scope_end(assign + 1, d, true))
                .filter(|&end| text.as_bytes().get(end) == Some(&b';'));
            let column = start - text[..start].rfind('\n').map(|n| n + 1).unwrap_or(0);
            let newline = text[rhs..].match_indices('\n').find_map(|(offset, _)| {
                let after = rhs + offset + 1;
                let tail = &text[after..];
                let indent = tail.len() - tail.trim_start_matches([' ', '\t']).len();
                (!tail.trim().is_empty() && indent <= column).then_some(after)
            });
            if let Some(boundary) = semicolon.into_iter().chain(newline).min() {
                // The body after the `;` ends where a `fun`'s would (`⟨have x := a; x, x⟩`).
                let limit = scope_end(assign + 1, d, false).min(
                    text[boundary..]
                        .find('\n')
                        .map(|n| boundary + n)
                        .unwrap_or(text.len()),
                );
                bindings.push((name, at, boundary, limit));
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
    cone_extract_ident_tokens(std::str::from_utf8(&filtered).unwrap())
}

fn cone_extract_inductive_ctors(clean_text: &str) -> Vec<String> {
    let mut ctors = Vec::new();
    for line in clean_text.lines().skip(1) {
        let trimmed = line.trim_start();
        if let Some(rest) = trimmed.strip_prefix('|') {
            if let Some((name, _)) = cone_take_leading_ident(rest.trim_start()) {
                ctors.push(splitter::canonicalize_lean_name(name));
            }
        }
    }
    ctors
}

fn recover_decl_source(src: String, file: &Path) -> Result<String> {
    if src.is_empty() || fs::metadata(file)?.len() > src.len() as u64 {
        return fs::read_to_string(file)
            .with_context(|| format!("Read declaration source {}", file.display()));
    }
    Ok(src)
}

pub(super) fn audited_cone_source(src: &str, shard: &splitter::TheoremShard) -> Result<String> {
    anyhow::ensure!(
        !splitter::audit_hygiene(&splitter::strip_lean_comments(src))
            .effective_has_checking_weakening(),
        "Soundness hygiene violation: checking weakening in declaration source"
    );
    let cone = build_cone_scoped_decl_audit_source(src, shard);
    let hygiene = splitter::audit_hygiene(&splitter::strip_lean_comments(&cone));
    anyhow::ensure!(
        hygiene.is_clean_or_deferred_to_kernel_gate(),
        "Soundness hygiene violation in declaration cone: {}",
        hygiene.disallowed_items().join(", ")
    );
    Ok(cone)
}

fn build_cone_scoped_decl_audit_source(src: &str, shard: &splitter::TheoremShard) -> String {
    let clean = splitter::strip_lean_comments(src);
    if clean.len() != src.len() {
        return src.to_string();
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
        return src.to_string();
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
        prefixes: Vec<String>,
        local_opens: Vec<String>,
        // The readings of the command's own `open ... in`s, which `local_opens` holds too.
        own_opens: Vec<String>,
        // Whether the declaration's own name is a namespace: `Some(true)` for a structure, class
        // or inductive (`S.mk`), `Some(false)` for a `def` or a theorem, where Lean may add one
        // (`f.match_1`, a theorem's `T.match_1` from a `match` in its statement), `None` for an
        // `example`, which has no name.
        namespace: Option<bool>,
        // Whether the declaration has helpers of its own (`where go`, `let rec go`), which Lean
        // names under it (`f.go`) by any name.
        helpers: bool,
        uncertain_prefixes: usize,
        protected_decl: bool,
        names: Vec<String>,
        deps: Vec<String>,
        unclean: bool,
        text: String,
    }

    let mut nodes: Vec<DeclNode> = Vec::new();
    let mut mutual_map: HashMap<usize, (&str, Vec<ConeTopSpan<'_>>, &str)> = HashMap::new();
    let mut scope_stack: Vec<splitter::ScopeFrame> = Vec::new();
    // (scope depth, namespace, whether it is Lean's reading of the `open`).
    let mut opens: Vec<(usize, String, bool)> = Vec::new();
    let mut target_node_idx: Option<usize> = None;
    let mut target_top_idx: Option<usize> = None;
    // Whether the file so far makes `ns` a namespace: `namespace ns` entered it, a declaration is
    // named under it, or a structure is named it (`S.mk`, which `names` does not list); a `def`
    // or a theorem named it may (`f.match_1`; a theorem's `T.match_1` only from its statement).
    let mut entered: HashSet<String> = HashSet::new();
    let declared = |nodes: &[DeclNode], entered: &HashSet<String>, ns: &str| {
        let under = |n: &String| n.strip_prefix(ns).is_some_and(|r| r.starts_with('.'));
        let named = |node: &DeclNode| node.names.iter().any(|n| n == ns);
        let holds = |node: &DeclNode| {
            node.names.iter().any(under) || (node.namespace == Some(true) && named(node))
        };
        if entered.contains(ns) || nodes.iter().any(holds) {
            Some(true)
        } else {
            nodes
                .iter()
                .any(|n| n.namespace.is_some() && named(n))
                .then_some(false)
        }
    };
    // The file's declaration names, read ahead: an open namespace reaches one only if named in
    // it or one level under it (Lean generates `K.mk.inj`, no deeper namespace). Any other
    // reading finds nothing and is left out; read under one another, `open A B C ..` would give
    // 2^n of them.
    let (mut decl_names, mut decl_prefixes) = (HashSet::new(), HashSet::new());
    let mut stack = Vec::new();
    for (top_idx, span) in spans.iter().enumerate() {
        let inner = cone_split_mutual_subspans(span).map(|(_, inner, _)| inner);
        for sub in inner.as_deref().unwrap_or(std::slice::from_ref(span)) {
            let Some((kw, raw)) = cone_classify_decl(sub.clean_text) else {
                continue;
            };
            let name = splitter::qualified_decl_name(&raw, &stack);
            let def = (kw == "irreducible_def").then(|| format!("{name}_def"));
            for name in std::iter::once(name).chain(def).filter(|_| !raw.is_empty()) {
                for (end, _) in name.match_indices('.') {
                    decl_prefixes.insert(name[..end].to_string());
                }
                decl_prefixes.insert(name.clone());
                decl_names.insert(name);
            }
        }
        if inner.is_none() {
            splitter::update_scope_stack_with_idx(&mut stack, span.orig_text, top_idx);
        }
    }
    let reaches = |ns: &str| {
        let parts = splitter::split_lean_name_components(ns);
        let parent = parts[..parts.len().saturating_sub(1)].join(".");
        decl_prefixes.contains(ns) || decl_names.contains(&parent)
    };

    let register_decl_span = |sub_span: &ConeTopSpan<'_>,
                              top_idx: usize,
                              sub_idx: Option<usize>,
                              stack: &[splitter::ScopeFrame],
                              implicit: &(Vec<String>, bool),
                              opens: &[(usize, String, bool)],
                              nodes: &mut Vec<DeclNode>,
                              target_node_idx: &mut Option<usize>,
                              target_top_idx: &mut Option<usize>| {
        // The command past its own `open ... in`s, which the edges read below.
        let decl_text = cone_skip_open_in_prefixes(sub_span.clean_text);
        let attachment = splitter::strip_decl_prefixes(decl_text).starts_with("attribute ");
        let Some((kw, raw_name)) = cone_classify_decl(decl_text)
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
                .find(|kw| cone_starts_command(decl_text, kw))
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
        if !qual_name.is_empty() {
            names.push(qual_name.clone());
        }
        if kw == "irreducible_def" && !qual_name.is_empty() {
            names.push(format!("{qual_name}_def"));
        }
        if matches!(kw, "inductive" | "coinductive" | "class") {
            for ctor in cone_extract_inductive_ctors(sub_span.clean_text) {
                if !qual_name.is_empty() {
                    let qctor = format!("{qual_name}.{ctor}");
                    if !names.contains(&qctor) {
                        names.push(qctor);
                    }
                }
            }
        }
        let tokens = cone_dependency_tokens(sub_span.clean_text);
        let header = if attachment {
            decl_text
                .split_once(']')
                .map(|(header, _)| header)
                .unwrap_or("")
        } else {
            let rest = splitter::strip_decl_prefixes(decl_text);
            &decl_text[..decl_text.len() - rest.len()]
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
        let signature = cone_command_header(splitter::strip_decl_prefixes(decl_text));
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
            && cone_parameterized_alias(decl_text, kw, &raw_name, result_type, has_explicit_type);
        let mut triggers = cone_extract_ident_tokens(if attachment {
            decl_text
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
        let namespace = splitter::qualified_decl_name("", stack);
        let scopes = cone_scope_prefixes(&namespace, &implicit.0);
        // Lean's reading of each open namespace joins the lookups; the readings it may take
        // instead (an import's) are lookups of the edges only, after the root.
        let open_prefixes = |exact: bool| {
            let opens = opens.iter().rev().filter(move |open| open.2 == exact);
            opens.map(|(_, name, _)| format!("{name}."))
        };
        let mut prefixes = scopes.clone();
        prefixes.extend(open_prefixes(true));
        let mut local_opens: Vec<String> = open_prefixes(false).collect();
        // `open N in e` inside the command opens `N` for `e` (`first | open Dirty in exact ux
        // true | exact ux`): every scope's and every open namespace's reading of `N` joins the
        // edges' lookups. Lean opens the names one by one, each read under those already open,
        // and a nested `open Dirty in open Inner in` reads `Inner` under `Dirty` too.
        let words = cone_words(sub_span.clean_text);
        let mut this_open: Vec<String> = Vec::new();
        for (i, _) in words.iter().enumerate().filter(|(_, w)| **w == "open") {
            let (opened, in_at) = cone_open_clause(&words[i + 1..]);
            if in_at.is_none() {
                continue;
            }
            for name in opened {
                let open = opens.iter().map(|(_, open, _)| open).chain(&this_open);
                let open: Vec<_> = open.map(|ns| format!("{ns}.")).collect();
                let found = cone_open_readings(name, &scopes, &open, reaches);
                local_opens.extend(found.iter().map(|ns| format!("{ns}.")));
                this_open.extend(found);
            }
        }
        let own_opens: Vec<String> = this_open.iter().map(|ns| format!("{ns}.")).collect();
        debug_assert!(
            own_opens.iter().all(|ns| local_opens.contains(ns)),
            "a command's own `open ... in` readings are not among its edges' readings"
        );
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
            prefixes,
            local_opens,
            own_opens,
            namespace: match kw {
                "structure" | "class" | "inductive" | "coinductive" => Some(true),
                "example" => None,
                _ => Some(false),
            },
            helpers: cone_has_helpers(sub_span.clean_text),
            uncertain_prefixes: if implicit.1 { 0 } else { implicit.0.len() },
            protected_decl: attributes.iter().any(|t| t == "protected"),
            names,
            deps: tokens,
            unclean: !splitter::audit_hygiene(sub_span.clean_text).is_clean_for_certification(),
            text: sub_span.clean_text.replacen(raw_name.as_str(), "", 1),
        });
    };

    // What the `... in` prefixes of the spans before do to this one (`ConeInPrefix`): through a
    // chain of them, an `open` here ends with a section one of them opens.
    let mut around = ConeInPrefix::InPlace;
    // `open X in cmd` opens `X` for `cmd` only. When `cmd` is a later span, `X` waits in
    // `pending` through further `... in` prefixes.
    let mut pending: Vec<(usize, String, bool)> = Vec::new();
    // `open X in mutual` on one line is not read as a `mutual` block (its members and `end` are
    // commands of their own, with no block namespace), so a file with one at or before the
    // target is audited whole.
    let mut split_mutual = usize::MAX;
    for (top_idx, span) in spans.iter().enumerate() {
        let visible: Vec<_> = opens.iter().chain(&pending).cloned().collect();
        let carry = cone_ends_with_word(span.clean_text, "in");
        if cone_ends_with_word(span.clean_text, "mutual") {
            split_mutual = split_mutual.min(top_idx);
        }
        let mut next_pending = if carry { pending.clone() } else { Vec::new() };
        if let Some((hdr, inner, ftr)) = cone_split_mutual_subspans(span) {
            let implicit = cone_mutual_implicit_namespace(&inner);
            for (s_idx, sub) in inner.iter().enumerate() {
                register_decl_span(
                    sub,
                    top_idx,
                    Some(s_idx),
                    &scope_stack,
                    &implicit,
                    &visible,
                    &mut nodes,
                    &mut target_node_idx,
                    &mut target_top_idx,
                );
            }
            mutual_map.insert(top_idx, (hdr, inner, ftr));
        } else {
            register_decl_span(
                span,
                top_idx,
                None,
                &scope_stack,
                &cone_decl_implicit_namespace(span.clean_text),
                &visible,
                &mut nodes,
                &mut target_node_idx,
                &mut target_top_idx,
            );
            splitter::update_scope_stack_with_idx(&mut scope_stack, span.orig_text, top_idx);
            opens.retain(|(depth, _, _)| *depth <= scope_stack.len());
            // Entering `namespace A.B` makes `A` and `A.B` namespaces, empty or not.
            let namespace = splitter::qualified_decl_name("", &scope_stack);
            let ends = namespace.match_indices('.').map(|(end, _)| end);
            for end in ends.chain([namespace.len()]).filter(|&end| end > 0) {
                entered.insert(namespace[..end].to_string());
            }
            // `open` starts the command, or follows an `... in` whose span took its line in
            // (`set_option .. in` does, and so does one on the same line).
            let words = cone_words(span.clean_text);
            let starts = |i: usize| words[i] == "open" && matches!(words[i - 1], ";" | "in");
            let scopes = cone_scope_prefixes(&namespace, &[]);
            // Each name is also read under the namespaces this command opened before it, in an
            // earlier clause too; an entry is flagged when it is Lean's reading, which trigger
            // matching takes.
            let (mut this_exact, mut this_all) = (Vec::new(), Vec::new());
            // Where each command of the span starts: the first, and each after an `in`.
            let heads: Vec<usize> = (1..words.len())
                .filter(|&i| matches!(words[i - 1], ";" | "in"))
                .collect();
            for at in (1..words.len()).filter(|&i| starts(i)) {
                let (names, in_at) = cone_open_clause(&words[at + 1..]);
                // In a span ending with `in`, each `open ... in` applies to the next command
                // (`open A in open Nat in`); a command after an `in` in this span reads it as its
                // own; and an `open X` the prefixes before it, on this span or those before,
                // wrap in a section ends with it (Lean's `section open Op open X end`).
                let prefixes = heads.iter().take_while(|&&h| h < at);
                let kind = prefixes.fold(around, |k, &h| k.max(cone_in_prefix_kind(&words, h)));
                let target = match (in_at, kind) {
                    (None, ConeInPrefix::InPlace) => Some(&mut opens),
                    (None, ConeInPrefix::Unknown) => return src.to_string(),
                    (Some(_), _) if carry => Some(&mut next_pending),
                    _ => None,
                };
                if let Some(target) = target {
                    for name in names {
                        if visible.len() + this_all.len() > CONE_OPEN_READINGS_CAP {
                            return src.to_string();
                        }
                        let under = |exact_only: bool, this: &[String]| -> Vec<String> {
                            let open = visible.iter().filter(|open| open.2 || !exact_only);
                            let open = open.map(|(_, open, _)| open).chain(this);
                            open.map(|ns| format!("{ns}.")).collect()
                        };
                        let in_file = |ns: &str| declared(&nodes[..], &entered, ns);
                        // A later declaration of the file is under `ns`, and no earlier one is
                        // named `ns` (`in_file` answers for one first).
                        let later = |ns: &str| {
                            decl_prefixes.contains(ns)
                                && !nodes.iter().any(|n| n.names.iter().any(|m| m == ns))
                        };
                        let exact_opens = under(true, &this_exact);
                        let exact =
                            cone_exact_open_readings(name, &scopes, &exact_opens, in_file, later);
                        // Whether Lean added a namespace under a `def` or a theorem is not known
                        // here.
                        let Some(mut exact) = exact else {
                            return src.to_string();
                        };
                        exact.retain(|ns| reaches(ns));
                        let all = under(false, &this_all);
                        let all = cone_open_readings(name, &scopes, &all, reaches);
                        debug_assert!(
                            exact.iter().all(|ns| all.contains(ns)),
                            "Lean's reading of `open {name}` is not among its readings"
                        );
                        for ns in &all {
                            target.push((scope_stack.len(), ns.clone(), exact.contains(ns)));
                        }
                        this_exact.extend(exact);
                        this_all.extend(all);
                    }
                }
            }
        }
        pending = next_pending;
        around = if carry {
            let words = cone_words(span.clean_text);
            let heads = (1..words.len()).filter(|&i| matches!(words[i - 1], ";" | "in"));
            heads.fold(around, |k, h| k.max(cone_in_prefix_kind(&words, h)))
        } else {
            ConeInPrefix::InPlace
        };
        if opens.len() + pending.len() > CONE_OPEN_READINGS_CAP {
            return src.to_string();
        }
    }

    let Some(t_node_idx) = target_node_idx else {
        return src.to_string();
    };
    let max_top_idx = target_top_idx.unwrap_or(spans.len() - 1);
    if split_mutual <= max_top_idx {
        return src.to_string();
    }

    let mut name_to_nodes: HashMap<String, Vec<usize>> = HashMap::new();
    for (idx, node) in nodes.iter().enumerate() {
        for nm in &node.names {
            name_to_nodes.entry(nm.clone()).or_default().push(idx);
        }
    }
    // Lean generates names under a declaration that `names` does not list (`C.val`, `T.toP`,
    // `K.casesOn`, `K.mk.inj`, `f.eq_1`, `f.go` for a `where go`), so an unlisted `key` may still
    // exist: its owners. A `def` or a theorem owns its equation lemmas, matchers and recursion
    // helpers, and any name once it has `where` or `let rec` helpers of its own.
    let owners = |key: &str, before: usize| -> Vec<usize> {
        let components = splitter::split_lean_name_components(key);
        let owns = |i: usize, len: usize| match nodes[i].namespace {
            Some(true) => true,
            _ if nodes[i].helpers => true,
            Some(false) => cone_def_generated_name(components[len]),
            None => false,
        };
        (1..components.len())
            .flat_map(|len| {
                let owner = name_to_nodes.get(&components[..len].join("."));
                owner.into_iter().flatten().map(move |&i| (i, len))
            })
            .filter(|&(i, len)| owns(i, len) && nodes[i].top_idx <= before)
            .map(|(i, _)| i)
            .collect()
    };
    // The candidates for `dep` in `node`, by `ConeLookup`: past the root, a `Trigger` or an
    // `Edge` lookup reads on through the opens (`union`), and an `Edge` one takes every reading
    // of them and the owners of what it tries (`edges`).
    let lookup_once = |node: &DeclNode, dep: &str, lookup: ConeLookup| -> Vec<usize> {
        let edges = lookup == ConeLookup::Edge;
        let union = lookup != ConeLookup::AttributeTarget;
        let rooted = dep.strip_prefix("_root_.");
        let atomic = splitter::split_lean_name_components(dep).len() == 1;
        let mut opened = Vec::new();
        let mut in_opens = false;
        let local: &[String] = if edges {
            &node.local_opens
        } else if union {
            &node.own_opens
        } else {
            &[]
        };
        for (p_idx, prefix) in node.prefixes.iter().chain(local).enumerate() {
            in_opens |= union && prefix.is_empty();
            let key = rooted
                .map(str::to_owned)
                .unwrap_or_else(|| format!("{prefix}{dep}"));
            let candidates: Vec<_> = name_to_nodes
                .get(&key)
                .into_iter()
                .flatten()
                .copied()
                .filter(|&i| nodes[i].top_idx <= node.top_idx)
                .collect();
            if !candidates.is_empty() {
                // Atomic names skip `protected` matches; uncertain namespaces keep looking.
                let skipped = atomic && candidates.iter().any(|&i| nodes[i].protected_decl);
                opened.extend(candidates);
                if !in_opens && !skipped && p_idx >= node.uncertain_prefixes {
                    return opened;
                }
            } else if edges {
                opened.extend(owners(&key, node.top_idx));
            }
            if rooted.is_some() {
                break;
            }
            in_opens |= prefix.is_empty();
        }
        opened
    };
    // A narrower lookup's candidates are a wider one's too: a trigger misses no reading Lean may
    // take, and an edge keeps every candidate a trigger can be about.
    let resolve_with = |node: &DeclNode, dep: &str, lookup: ConeLookup| -> Vec<usize> {
        let found = lookup_once(node, dep, lookup);
        if cfg!(debug_assertions) {
            let narrower = match lookup {
                ConeLookup::Edge => Some(ConeLookup::Trigger),
                ConeLookup::Trigger => Some(ConeLookup::AttributeTarget),
                ConeLookup::AttributeTarget => None,
            };
            if let Some(narrower) = narrower {
                let narrow = lookup_once(node, dep, narrower);
                debug_assert!(
                    narrow.iter().all(|i| found.contains(i)),
                    "{lookup:?} lookup of {dep} misses {narrower:?} candidates"
                );
            }
        }
        found
    };
    let resolve = |node: &DeclNode, dep: &str| resolve_with(node, dep, ConeLookup::AttributeTarget);
    let resolve_trigger = |node: &DeclNode, dep: &str| resolve_with(node, dep, ConeLookup::Trigger);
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
    // The candidates of each name in what `source` is about, under `policy`'s attributes.
    let trigger_references = |source: &DeclNode, policy: &DeclNode| -> Vec<Vec<usize>> {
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
            resolve_trigger(source, head_base)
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
            .map(|t| resolve_trigger(source, t))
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
    // A lemma is about one candidate of each name, the one Lean's elaboration picks by type, so
    // it may apply in the cone when, for one choice of a candidate per name, its references are
    // all relevant. Past `CONE_TRIGGER_READINGS_CAP` choices it is kept.
    let some_reading_relevant = |mut choices: Vec<Vec<usize>>, relevant: &[bool]| {
        choices.retain(|c| !c.is_empty());
        choices.sort_unstable();
        choices.dedup();
        let readings = choices.iter().try_fold(1usize, |n, c| {
            n.checked_mul(c.len())
                .filter(|&n| n <= CONE_TRIGGER_READINGS_CAP)
        });
        let Some(readings) = readings else {
            return true;
        };
        (0..readings).any(|mut k| {
            let reading = choices.iter().map(|c| {
                let i = c[k % c.len()];
                k /= c.len();
                i
            });
            expand_aliases(reading.collect())
                .iter()
                .all(|&r| relevant[r])
        })
    };
    let dependencies: Vec<Vec<usize>> = nodes
        .iter()
        .map(|node| {
            node.deps
                .iter()
                .flat_map(|dep| resolve_with(node, dep, ConeLookup::Edge))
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
    let mut relevant = closure(vec![t_node_idx]);
    loop {
        let mut additions = Vec::new();
        for (idx, node) in nodes.iter().enumerate() {
            if relevant[idx] || !node.implicit_dependency || node.top_idx > max_top_idx {
                continue;
            }
            let matches_relevant = if node.attachment {
                node.triggers.is_empty()
                    || node.triggers.iter().any(|t| {
                        let resolved = resolve(node, t);
                        resolved.is_empty()
                            || resolved.into_iter().any(|i| {
                                let choices = trigger_references(&nodes[i], node);
                                some_reading_relevant(choices, &relevant)
                            })
                    })
            } else {
                let choices = if node.instance {
                    trigger_references(node, node)
                } else if !node.has_explicit_type {
                    Vec::new()
                } else {
                    node.triggers
                        .iter()
                        .map(|t| resolve_trigger(node, t))
                        .collect()
                };
                some_reading_relevant(choices, &relevant)
            };
            if matches_relevant {
                additions.push(idx);
            }
        }
        if additions.is_empty() {
            break;
        }
        for (idx, seen) in closure(additions).into_iter().enumerate() {
            relevant[idx] |= seen;
        }
    }
    // Pruning a `mutual` block can narrow the namespace Lean adds around it
    // (`expandMutualNamespace`), and in the narrower one a kept member's short name can find
    // another declaration, of the file (`helper` turning into `A.B.helper`) or of an import
    // (`step` turning into `Nat.le.step`): keep its other members whenever pruning narrows it.
    let mutual_members_to_keep = |needed: &[bool]| -> Vec<usize> {
        let mut keep = Vec::new();
        for (&top, (_, inner, _)) in &mutual_map {
            let members: Vec<usize> = (0..nodes.len())
                .filter(|&i| nodes[i].top_idx == top && nodes[i].sub_idx.is_some())
                .collect();
            let kept: Vec<usize> = members.iter().copied().filter(|&i| needed[i]).collect();
            if top > max_top_idx || kept.is_empty() || kept.len() == members.len() {
                continue;
            }
            let wide = cone_mutual_implicit_namespace(inner).0;
            let kept_subs: Vec<_> = kept
                .iter()
                .filter_map(|&i| nodes[i].sub_idx.map(|s| inner[s].clone()))
                .collect();
            if cone_mutual_implicit_namespace(&kept_subs).0 != wide {
                keep.extend(members.into_iter().filter(|&i| !needed[i]));
            }
        }
        keep
    };
    let mut needed = relevant;
    loop {
        let mut attachments: Vec<_> = nodes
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
        attachments.extend(mutual_members_to_keep(&needed));
        if attachments.is_empty() {
            break;
        }
        for (idx, seen) in closure(attachments).into_iter().enumerate() {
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
                return src.to_string();
            }
        }
    }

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

    // Fail closed (audit the whole file) when a dropped unclean declaration could be named in a
    // way the resolver does not model: aliasing `open`/`export`, `x.f`/`x.«f»`/`. f`, `alias`.
    let unquote = |c: &&str| c.replace(['«', '»'], "");
    let last_names = |set: &[bool]| -> HashSet<String> {
        (0..nodes.len())
            .filter(|&i| set[i])
            .flat_map(|i| &nodes[i].names)
            .filter_map(|n| splitter::split_lean_name_components(n).last().map(unquote))
            .collect()
    };
    let mentions = |names: &HashSet<String>, words: &[&str], any_position: bool| {
        words.iter().enumerate().any(|(i, w)| {
            let after_dot = any_position || (i > 0 && words[i - 1] == ".");
            splitter::split_lean_name_components(w)
                .into_iter()
                .skip(usize::from(!after_dot))
                .any(|c| names.contains(&unquote(&c)))
        })
    };
    // A dropped declaration that reaches a dropped unclean one, through a resolved name, a
    // field-notation word, or a later use of an unclean simp lemma, instance or notation that
    // needs no name, is as unsafe to name (`theorem T.foo (t : T) := (U.mk).bar`). The last is
    // by position: which later proofs elaborate through such an entry is not known here (a
    // file's own tactic macro can run `simp`), so every later dropped declaration is tainted.
    // Then a needed declaration naming one by its last component (`h.symm` and a tainted
    // `Foo.symm`), or a command of no declaration naming one anywhere, sends the cone to the
    // whole file. Keeping the named declaration instead would not do: what taints it by
    // position is not in its closure, so the cone could prove it without the sorry Lean uses,
    // and keeping that too puts a sorry in the cone, which the audit refuses all the same. A
    // `namespace`, `section` or `end` header names no declaration, so it is not such a command.
    let node_words: Vec<_> = nodes.iter().map(|node| cone_words(&node.text)).collect();
    let dropped = |i: usize| !needed[i] && nodes[i].top_idx <= max_top_idx;
    let mut tainted: Vec<bool> = (0..nodes.len())
        .map(|i| dropped(i) && nodes[i].unclean)
        .collect();
    loop {
        let names = last_names(&tainted);
        let implicit_from = (0..nodes.len())
            .filter(|&j| tainted[j] && nodes[j].implicit_dependency)
            .map(|j| nodes[j].top_idx)
            .min();
        let reached: Vec<usize> = (0..nodes.len())
            .filter(|&i| {
                !tainted[i]
                    && dropped(i)
                    && (dependencies[i].iter().any(|&j| tainted[j])
                        || implicit_from.is_some_and(|top| nodes[i].top_idx > top)
                        || mentions(&names, &node_words[i], false))
            })
            .collect();
        if reached.is_empty() {
            break;
        }
        for i in reached {
            tainted[i] = true;
        }
    }
    let dropped_unclean = last_names(&tainted);
    if !dropped_unclean.is_empty()
        && ((0..nodes.len())
            .any(|i| needed[i] && mentions(&dropped_unclean, &node_words[i], false))
            || spans[..=max_top_idx].iter().enumerate().any(|(i, span)| {
                cone_has_alias_command(span.clean_text)
                    || (!single_decl_by_top.contains_key(&i)
                        && !mutual_map.contains_key(&i)
                        && !cone_is_scope_header(span.clean_text)
                        && mentions(&dropped_unclean, &cone_words(span.clean_text), true))
            }))
    {
        return src.to_string();
    }

    let keep_sub = |top: usize, s_idx: usize, sub: &ConeTopSpan<'_>| {
        let sorry = || splitter::audit_hygiene(sub.clean_text).has_sorry;
        let node = mutual_decls_by_top.get(&top).and_then(|m| m.get(&s_idx));
        node.map_or_else(|| !sorry(), |&n| needed[n])
    };
    let kept = |top: usize| match (mutual_map.get(&top), single_decl_by_top.get(&top)) {
        (Some((_, inner, _)), _) => (0..inner.len()).any(|s| keep_sub(top, s, &inner[s])),
        (None, Some(&n_idx)) => needed[n_idx],
        (None, None) => !splitter::audit_hygiene(spans[top].clean_text).has_sorry,
    };
    // An `... in` prefix (`open Op in`, `set_option .. in`, `attribute [local simp] h in`)
    // applies to the next command that is not one, and goes with it: emitted alone, it would
    // apply to the next kept command. A scoped attribute outlives that command, so alone it is
    // emitted without its `in`.
    let carries = |top: usize| cone_ends_with_word(spans[top].clean_text, "in");
    let prefix_kept = |top: usize| {
        let command = (top + 1..=max_top_idx).find(|&j| !carries(j));
        command.is_some_and(kept)
    };

    let mut out = String::with_capacity(src.len());
    let mut open_scopes: Vec<splitter::ScopeFrame> = Vec::new();
    let mut prev_end_line: Option<usize> = None;

    for (top_idx, span) in spans[..=max_top_idx].iter().enumerate() {
        if let Some((hdr, inner, ftr)) = mutual_map.get(&top_idx) {
            let mut kept_subs: Vec<&ConeTopSpan<'_>> = Vec::new();
            for (s_idx, sub) in inner.iter().enumerate() {
                if keep_sub(top_idx, s_idx, sub) {
                    kept_subs.push(sub);
                }
            }
            if kept_subs.is_empty() {
                continue;
            }
            if let Some(pe) = prev_end_line {
                out.push(if pe == span.start_line { ' ' } else { '\n' });
            }
            out.push_str(hdr);
            let mut sub_prev_end = span.start_line + hdr.matches('\n').count();
            for sub in kept_subs {
                out.push(if sub_prev_end == sub.start_line {
                    ' '
                } else {
                    '\n'
                });
                out.push_str(sub.orig_text);
                sub_prev_end = sub.end_line;
            }
            let ftr_start_line = span.end_line.saturating_sub(ftr.matches('\n').count());
            out.push(if sub_prev_end == ftr_start_line {
                ' '
            } else {
                '\n'
            });
            out.push_str(ftr);
            prev_end_line = Some(span.end_line);
        } else if let Some(&n_idx) = single_decl_by_top.get(&top_idx) {
            let clean = cone_skip_open_in_prefixes(span.clean_text);
            let attribute = |kind| cone_attribute_entries_are(clean, kind);
            let text = if !carries(top_idx) || prefix_kept(top_idx) {
                Some(span.orig_text)
            } else if attribute("scoped") {
                span.orig_text
                    .trim_end()
                    .strip_suffix("in")
                    .map(str::trim_end)
            } else {
                None
            };
            // A needed prefix goes with its command only where Lean ends it there (`local`); a
            // global, mixed or erasing list may outlive it, and the cone is then the whole file.
            if needed[n_idx] && text.is_none() && !attribute("local") {
                return src.to_string();
            }
            if let (true, Some(text)) = (needed[n_idx], text) {
                if let Some(pe) = prev_end_line {
                    out.push(if pe == span.start_line { ' ' } else { '\n' });
                }
                out.push_str(text);
                prev_end_line = Some(span.end_line);
            }
        } else {
            splitter::update_scope_stack_with_idx(&mut open_scopes, span.orig_text, top_idx);
            if kept(top_idx) && (!carries(top_idx) || prefix_kept(top_idx)) {
                if let Some(pe) = prev_end_line {
                    out.push(if pe == span.start_line { ' ' } else { '\n' });
                }
                out.push_str(span.orig_text);
                prev_end_line = Some(span.end_line);
            }
        }
    }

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
    out.push('\n');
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
    let cone_src = if allow_sorry {
        build_cone_scoped_decl_audit_source(&active_src, shard)
    } else {
        audited_cone_source(&active_src, shard)?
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
        anyhow::ensure!(
            output.status.success() && !report.used_sorry && report.sorry_decls.is_empty(),
            "Soundness audit failed for `{target_decl}`: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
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
            let orig_display = file.display().to_string();
            let raw_err = reply
                .errors
                .join("\n")
                .replace("<zygote-decl>", &orig_display)
                .replace("<zygote-shard>", &orig_display);
            let m_diags = extract_mismatch_diagnostics(&raw_err);
            let m_suffix = format_mismatch_diagnostics_summary(&m_diags);
            let h_fmt = crate::zygote::format_hotspot_diagnostics(
                &reply.timeout_hotspots,
                &reply.simp_hotspots,
            );
            let h_suffix = if h_fmt.is_empty() {
                String::new()
            } else {
                format!("\n{h_fmt}")
            };
            anyhow::bail!(
                "lean check failed for `{}` in {} (lines {}..={}):\n{}{}{}",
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
                let combined_err = format!("{}\n{}", stdout, stderr);
                let m_diags = extract_mismatch_diagnostics(&combined_err);
                let m_suffix = format_mismatch_diagnostics_summary(&m_diags);
                let h_suffix = maybe_append_hotspot_diagnostics_for_source(
                    store,
                    toolchain,
                    &local_lean_path,
                    &fallback_env,
                    Path::new(&lean_bin),
                    &full_shard_src,
                    Some(&orig_display),
                    &file_lean_args,
                    &combined_err,
                );
                anyhow::bail!(
                    "Shard check failed for `{}` in {} (lines {}..={}):\n{}{}{}",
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
                                    last_err = Some(anyhow::anyhow!(
                                        "Remote shard check failed on {}: {}",
                                        endpoint,
                                        rj
                                    ));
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
                        last_err = Some(e);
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
                        let raw_err = daemon_err
                            .replace("<zygote-decl>", &orig_display)
                            .replace("<zygote-shard>", &orig_display);
                        let m_diags = extract_mismatch_diagnostics(&raw_err);
                        let m_suffix = format_mismatch_diagnostics_summary(&m_diags);
                        let h_suffix = maybe_append_hotspot_diagnostics_for_source(
                            store,
                            toolchain,
                            &local_lean_path,
                            &env_vars,
                            Path::new(&lean_bin),
                            &full_shard_src,
                            Some(&orig_display),
                            &file_lean_args,
                            &raw_err,
                        );
                        anyhow::bail!(
                            "lean check failed for `{}` in {} (lines {}..={}):\n{}{}{}",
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
                        let orig_display = file.display().to_string();
                        let raw_err = reply
                            .errors
                            .join("\n")
                            .replace("<zygote-decl>", &orig_display)
                            .replace("<zygote-shard>", &orig_display);
                        let m_diags = extract_mismatch_diagnostics(&raw_err);
                        let m_suffix = format_mismatch_diagnostics_summary(&m_diags);
                        let h_fmt = crate::zygote::format_hotspot_diagnostics(
                            &reply.timeout_hotspots,
                            &reply.simp_hotspots,
                        );
                        let h_suffix = if h_fmt.is_empty() {
                            String::new()
                        } else {
                            format!("\n{h_fmt}")
                        };
                        anyhow::bail!(
                            "lean check failed for `{}` in {} (lines {}..={}):\n{}{}{}",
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
                        let combined_err = format!("{}\n{}", stdout, stderr);
                        let m_diags = extract_mismatch_diagnostics(&combined_err);
                        let m_suffix = format_mismatch_diagnostics_summary(&m_diags);
                        let h_suffix = maybe_append_hotspot_diagnostics_for_source(
                            store,
                            toolchain,
                            &local_lean_path,
                            &fallback_env,
                            Path::new(&lean_bin),
                            &full_shard_src,
                            Some(&orig_display),
                            &file_lean_args,
                            &combined_err,
                        );
                        anyhow::bail!(
                            "Shard check failed for `{}` in {} (lines {}..={}):\n{}{}{}",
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
