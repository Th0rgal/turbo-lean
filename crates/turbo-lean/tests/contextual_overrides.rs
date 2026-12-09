#[allow(dead_code)]
#[path = "support/corpus.rs"]
mod corpus;
use serde_json::Value;
use std::{fs, process::Command};

/// End-to-end false-refutation regression for context-dependent theorems, ported from the
/// `test_15` case of `scripts/test_p0_trust_boundary.py` (deleted with the LeanNative split).
/// A declaration that only holds under a section-local instance or a shared `let` binding
/// must never be rejected by a counterexample computed under the standard semantics: the
/// elaborated context decides, not the surface notation. Heavy Lean-oracle regression,
/// deliberately NOT ignored: cargo test --release runs it in CI. Unlike the deleted script,
/// a missing `turbo-lean` binary or Lean toolchain fails this suite instead of passing it.
fn project(tag: &str, file: &str, src: &str) -> corpus::Temp {
    let tmp = corpus::Temp::new(tag);
    fs::write(
        tmp.0.join("lean-toolchain"),
        include_str!("../../../lean/lean-toolchain"),
    )
    .unwrap();
    fs::write(
        tmp.0.join("lakefile.toml"),
        "name = \"contextual\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(tmp.0.join(file), src).unwrap();
    tmp
}

fn run_json(tmp: &corpus::Temp, mode: &str, file: &str, decl: &str) -> Value {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_turbo-lean"));
    cmd.current_dir(&tmp.0)
        .env("TURBO_LEAN_NO_DAEMON", "1")
        .args(["--json", "--cache-dir"])
        .arg(tmp.0.join("cache"))
        .arg(mode)
        .arg(file)
        .args(["--decl", decl]);
    let out = corpus::run(&mut cmd);
    assert!(
        out.status.success(),
        "{mode} --decl {decl}: {}",
        corpus::diagnostic(&out)
    );
    serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "{mode} --decl {decl}: expected JSON stdout ({e}): {}",
            corpus::diagnostic(&out)
        )
    })
}

fn assert_verified_without_rejection(verdict: &Value) {
    assert_ne!(verdict["status"], "counterexample_rejected", "{verdict}");
    assert_eq!(verdict["status"], "theorem_verified", "{verdict}");
    assert_eq!(verdict["verified"], true, "{verdict}");
}

#[test]
fn contextual_instance_override_is_never_counterexample_rejected() {
    // `x + 1 = x` is false for the standard `UInt8` addition and true under the
    // section-local instance that returns its first argument. A refutation computed
    // from the standard semantics must not reject the theorem.
    let tmp = project(
        "ctx-instance",
        "ContextualValid.lean",
        concat!(
            "section\n",
            "local instance : HAdd UInt8 UInt8 UInt8 where\n",
            "  hAdd a _ := a\n",
            "theorem local_inst_valid (x : UInt8) : x + 1 = x := by rfl\n",
            "end\n",
        ),
    );
    let step = run_json(
        &tmp,
        "agent-step",
        "ContextualValid.lean",
        "local_inst_valid",
    );
    assert_verified_without_rejection(&step);
    let none = Vec::new();
    let certificates = step["accelerator_certificates"].as_array().unwrap_or(&none);
    assert!(
        !certificates
            .iter()
            .any(|c| c["kind"] == "counterexample_found"),
        "{step}"
    );

    let fc = run_json(
        &tmp,
        "fast-check",
        "ContextualValid.lean",
        "local_inst_valid",
    );
    assert_ne!(fc["status"], "counterexample_found", "{fc}");
    assert_ne!(fc["status"], "counterexample_rejected", "{fc}");
    assert!(fc["verified"].as_bool().unwrap_or(true), "{fc}");
}

#[test]
fn shared_let_binding_is_never_counterexample_rejected() {
    // Both sides of the equality share `y := 255`, so the statement is true by
    // `UInt8` wraparound; a reading that drops or duplicates the shared binding
    // would refute it.
    let tmp = project(
        "shared-let",
        "SharedLetValid.lean",
        concat!(
            "theorem let_shared_uint8 (x : UInt8) :\n",
            "  let y := 255;\n",
            "  (y + 1 = 0) = (x + y = x - 1) := by\n",
            "  cases x; decide +revert\n",
        ),
    );
    let step = run_json(
        &tmp,
        "agent-step",
        "SharedLetValid.lean",
        "let_shared_uint8",
    );
    assert_verified_without_rejection(&step);
}
