use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

#[path = "build_support/leansys_pin.rs"]
mod leansys_pin;

const TURBO_EXPORTS: &[&str] = &[
    "turbo_spec_validate_materialize_plan",
    "turbo_spec_materialize_mode_allowed",
    "turbo_spec_is_closed_section_needed",
    "turbo_spec_precompute_min_needed_idx",
    "turbo_spec_can_fission_have",
    "turbo_spec_sanitize_phase_options",
    "turbo_spec_sanitize_warning_as_error",
    "turbo_spec_sanitize_forbid_sorry_ax",
    "turbo_spec_is_sound_decl_summary",
    "turbo_spec_check_statement_pinned",
    "turbo_spec_node_effective_cost",
    "turbo_spec_is_remote_eligible",
    "turbo_spec_should_switch_route",
    "turbo_spec_classify_compute_target",
    "turbo_spec_splitmix64",
    "turbo_spec_boundary_u256_limb",
    "turbo_spec_gen_u256_limb",
    "turbo_spec_u256_lt",
    "turbo_spec_eval_u64_binop",
    "turbo_spec_step_verdict_consistent",
    "turbo_spec_affine_step_budget",
    "turbo_spec_loop_step_budget",
    "turbo_spec_check_step_budget_le",
    "turbo_spec_riscv_div_u64",
    "turbo_spec_riscv_rem_u64",
    "turbo_spec_zygote_lca_reuse_safe",
    "turbo_spec_audit_witness_gate",
    "turbo_spec_effective_cone_job_cap",
    "turbo_spec_is_scope_isolated_for_fast_olean",
    "turbo_spec_matryoshka_tier_router",
    "turbo_spec_verify_dag_schedule_step",
    "turbo_spec_verify_module_cache_key",
    "turbo_spec_verify_module_artifact_set",
    "turbo_spec_verify_static_lake_config",
    "turbo_spec_verify_slice_pass_gate",
    "turbo_spec_verify_tlz1_token",
    "turbo_spec_verify_lexer_comment_guard",
    "turbo_spec_verify_farkas_step",
    "turbo_spec_verify_ident_bloom",
    "turbo_spec_verify_audit_materialize_gate",
    "turbo_spec_verify_pack_trust_admission",
    "turbo_spec_verify_hygiene_item_admitted",
    "turbo_spec_route_kernel_engine",
    "turbo_spec_verify_receipt_provenance",
    "turbo_spec_verify_kernel_audit_admission",
    "turbo_spec_combined_step",
    "turbo_spec_pack_slice_span_u64",
    "turbo_spec_fastcheck_eval_u64_binop",
    "turbo_spec_has_domain_hazard_u64",
    "turbo_spec_fastcheck_rewrite_step",
    "turbo_spec_certify_cex_witnesses",
    "leansys_verify_slice_bounds",
    "leansys_verify_wal_frame",
    "leansys_verify_cas_digest",
    "leansys_check_http_bounds",
    "leansys_verify_jsonl_tape",
    "leansys_verify_ring_cursor",
    "leansys_verify_sst_block",
    "leansys_verify_poll_interest",
    "leansys_verify_rlimit_budget",
    "leansys_verify_composite_key_order",
    "leansys_verify_token_auth",
    "leansys_verify_log_window",
    "leansys_verify_jsonrpc_frame",
    "leansys_mix64_word",
    "leansys_gate_admit",
    "leansys_verify_par_chunk",
    "leansys_verify_arena_disjoint",
    "leansys_verify_snapshot_visibility",
    "leansys_verify_http_route_match",
    "leansys_verify_counterexample_triage",
    "leansys_verify_dag_wave_step",
    "leansys_verify_ios_jetsam_budget",
    "leansys_verify_worker_budget",
    "leansys_verify_page_aligned_buffer",
    "leansys_select_isa",
    "leansys_verify_isa_selection",
];

fn fnv1a64(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

fn find_elan_tool(tool_name: &str) -> Option<PathBuf> {
    if tool_name == "lean" {
        if let Ok(explicit) = env::var("TURBO_LEAN_BIN") {
            let p = PathBuf::from(explicit);
            if p.is_file() {
                return Some(p);
            }
        }
    }
    if let Ok(path_var) = env::var("PATH") {
        for dir in env::split_paths(&path_var) {
            let cand = dir.join(tool_name);
            if cand.is_file() {
                return Some(cand);
            }
        }
    }
    let mut roots = Vec::new();
    if let Ok(elan_home) = env::var("ELAN_HOME") {
        roots.push(PathBuf::from(elan_home));
    }
    if let Ok(home) = env::var("HOME") {
        roots.push(PathBuf::from(home).join(".elan"));
    }
    roots.push(PathBuf::from("/var/lib/sandboxed-node/caches/elan"));

    for root in roots {
        let bin_cand = root.join("bin").join(tool_name);
        if bin_cand.is_file() {
            return Some(bin_cand);
        }
        let tc_dir = root.join("toolchains");
        if let Ok(entries) = fs::read_dir(&tc_dir) {
            let mut dirs: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
            dirs.sort();
            dirs.reverse();
            for dir in dirs {
                let cand = dir.join("bin").join(tool_name);
                if cand.is_file() {
                    return Some(cand);
                }
            }
        }
    }
    None
}

fn collect_deterministic_files(root: &std::path::Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(root) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();
    for p in paths {
        let Ok(meta) = fs::symlink_metadata(&p) else {
            continue;
        };
        if meta.file_type().is_dir() {
            collect_deterministic_files(&p, out);
        } else if meta.file_type().is_file() {
            out.push(p);
        }
    }
}

fn hash_epoch_file(
    hasher: &mut blake3::Hasher,
    tag: &str,
    path: &std::path::Path,
    emit_rerun: bool,
) {
    if emit_rerun {
        println!("cargo:rerun-if-changed={}", path.display());
    }
    let bytes = fs::read(path).unwrap_or_else(|e| {
        panic!(
            "failed to read `{}` for TURBO_LEAN_BUILD_EPOCH: {e}",
            path.display()
        )
    });
    hasher.update(&(tag.len() as u64).to_le_bytes());
    hasher.update(tag.as_bytes());
    hasher.update(&(bytes.len() as u64).to_le_bytes());
    hasher.update(&bytes);
}

/// Runs `git --no-optional-locks` inside `repo_root` with inherited `GIT_*` repo-redirection
/// variables scrubbed and a ceiling preventing upward walk into an enclosing monorepo; returns
/// `None` outside a git checkout or when `git` fails.
fn git_out(repo_root: &Path, args: &[&str]) -> Option<String> {
    let mut cmd = Command::new("git");
    cmd.arg("--no-optional-locks")
        .args(args)
        .current_dir(repo_root);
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
    if let Some(parent) = repo_root.parent() {
        cmd.env("GIT_CEILING_DIRECTORIES", parent);
    }
    let out = cmd.output().ok()?;
    out.status
        .success()
        .then(|| String::from_utf8_lossy(&out.stdout).trim().to_string())
}

/// Verify that `repo_root` itself is the top-level directory of the git checkout (not a tarball
/// unpacked inside an unrelated enclosing repository).
fn is_own_git_checkout(repo_root: &Path) -> bool {
    let Ok(expected) = repo_root.canonicalize() else {
        return false;
    };
    let Some(top) = git_out(repo_root, &["rev-parse", "--show-toplevel"]) else {
        return false;
    };
    Path::new(&top).canonicalize().ok().as_ref() == Some(&expected)
}

/// `TURBO_LEAN_VERSION` = `<crate version> (<short commit>[-dirty])`, or `(unknown)` outside a
/// checkout, so `--version` names the commit a binary was built from. `TURBO_LEAN_GIT_REV`
/// overrides git probing when explicitly set. The best-effort `-dirty` flag covers tracked files
/// (and is also set conservatively if `git status` fails), recomputed whenever `HEAD` moves or
/// `build.rs` reruns for its watched source inputs.
fn emit_version_with_git_rev(repo_root: &Path) {
    println!("cargo:rerun-if-env-changed=TURBO_LEAN_GIT_REV");
    let pkg = env::var("CARGO_PKG_VERSION").unwrap_or_default();
    let env_override = env::var("TURBO_LEAN_GIT_REV")
        .ok()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty());
    let own_git = is_own_git_checkout(repo_root);
    let suffix = if let Some(ov) = env_override {
        ov
    } else if own_git {
        match git_out(repo_root, &["rev-parse", "--short=8", "HEAD"]) {
            Some(rev) if !rev.is_empty() => {
                // Fail-safe: only omit `-dirty` when `git status` succeeds with empty output.
                let proven_clean = git_out(
                    repo_root,
                    &["status", "--porcelain", "--untracked-files=no"],
                )
                .is_some_and(|s| s.is_empty());
                format!("{rev}{}", if proven_clean { "" } else { "-dirty" })
            }
            _ => "unknown".to_string(),
        }
    } else {
        "unknown".to_string()
    };
    println!("cargo:rustc-env=TURBO_LEAN_VERSION={pkg} ({suffix})");
    if !own_git {
        return;
    }
    // Watch HEAD (per worktree), the branch ref it names, packed-refs, and reftable/tables.list.
    // Cargo treats a missing `rerun-if-changed` path (such as `.git/packed-refs` in shallow CI
    // checkouts or a loose branch ref packed by `git gc`) as perpetually dirty and would re-run
    // `build.rs` on every `cargo` invocation. For a missing `refs/...` path, watch its nearest
    // existing ancestor directory inside `.git` (e.g. `.git/refs/heads`): creating a new loose ref
    // on the next commit creates a direct child in that ancestor, updating its mtime so `build.rs`
    // reruns once and switches back to watching the loose ref file directly.
    let git_dirs_canon: Vec<PathBuf> = ["--git-common-dir", "--git-dir"]
        .into_iter()
        .filter_map(|flag| git_out(repo_root, &["rev-parse", flag]))
        .filter(|s| !s.is_empty())
        .filter_map(|raw| {
            let p = Path::new(&raw);
            let full = if p.is_absolute() {
                p.to_path_buf()
            } else {
                repo_root.join(p)
            };
            full.canonicalize().ok()
        })
        .collect();
    let mut watched = vec![
        "HEAD".to_string(),
        "packed-refs".to_string(),
        "reftable/tables.list".to_string(),
    ];
    if let Some(r) = git_out(repo_root, &["symbolic-ref", "-q", "HEAD"]) {
        if !r.is_empty() {
            watched.push(r);
        }
    }
    let mut emitted = Vec::<PathBuf>::new();
    for w in watched {
        if let Some(raw) = git_out(repo_root, &["rev-parse", "--git-path", &w]) {
            if raw.is_empty() {
                continue;
            }
            let p = Path::new(&raw);
            let mut resolved = if p.is_absolute() {
                p.to_path_buf()
            } else {
                repo_root.join(p)
            };
            if w.starts_with("refs/") && !resolved.exists() {
                let mut q = resolved.clone();
                while !q.exists() && q.pop() {}
                let inside_git_subdir = match q.canonicalize().ok() {
                    Some(qc) if !git_dirs_canon.is_empty() => git_dirs_canon
                        .iter()
                        .any(|gd| qc.starts_with(gd) && qc != *gd),
                    _ => false,
                };
                if inside_git_subdir {
                    resolved = q;
                }
            }
            if resolved.exists() && !emitted.contains(&resolved) {
                println!("cargo:rerun-if-changed={}", resolved.display());
                emitted.push(resolved);
            }
        }
    }
}

fn main() {
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());
    let out_dir = PathBuf::from(env::var("OUT_DIR").unwrap());
    let repo_root = manifest_dir
        .parent()
        .and_then(|p| p.parent())
        .unwrap_or(&manifest_dir);
    emit_version_with_git_rev(repo_root);
    println!("cargo:rerun-if-changed=../../lean/TurboLean/PolicyGates.lean");
    println!("cargo:rerun-if-changed=../../lean/TurboLean/Kernel.lean");
    println!("cargo:rerun-if-changed=../../lean/TurboLean/Spec.lean");
    println!("cargo:rerun-if-changed=../../lean/TurboLean/Blake3.lean");
    println!("cargo:rerun-if-changed=../../lean/TurboLean/FastCheckCore.lean");
    println!("cargo:rerun-if-changed=../../lean/lean-toolchain");
    println!("cargo:rerun-if-changed=../../lean/lakefile.lean");
    println!("cargo:rerun-if-changed=../../lean/lake-manifest.json");
    println!("cargo:rerun-if-changed=Cargo.toml");
    println!("cargo:rerun-if-changed=src/zygote_fork_posix.lean");
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed=src");
    println!("cargo:rerun-if-changed=../../lean/TurboLean");
    let lean_dir = repo_root.join("lean");
    let policy_gates_lean = lean_dir.join("TurboLean/PolicyGates.lean");
    let kernel_lean = lean_dir.join("TurboLean/Kernel.lean");
    let spec_lean = lean_dir.join("TurboLean/Spec.lean");
    let blake3_lean = lean_dir.join("TurboLean/Blake3.lean");
    let fastcheck_core_lean = lean_dir.join("TurboLean/FastCheckCore.lean");
    let turbo_fastcheck_lean = lean_dir.join("TurboLean/FastCheck.lean");

    assert!(
        policy_gates_lean.is_file()
            && kernel_lean.is_file()
            && spec_lean.is_file()
            && blake3_lean.is_file()
            && fastcheck_core_lean.is_file()
            && turbo_fastcheck_lean.is_file(),
        "missing TurboLean/PolicyGates.lean, TurboLean/Kernel.lean, TurboLean/Spec.lean, TurboLean/Blake3.lean, TurboLean/FastCheckCore.lean, or TurboLean/FastCheck.lean under {}",
        lean_dir.display()
    );
    let turbo_fc_src = fs::read_to_string(&turbo_fastcheck_lean).unwrap_or_default();
    assert!(
        turbo_fc_src.contains("import TurboLean.FastCheckCore")
            && !turbo_fc_src.contains("structure Word256"),
        "TurboLean/FastCheck.lean must import `TurboLean.FastCheckCore` and must not duplicate `structure Word256`"
    );

    let lean_bin = find_elan_tool("lean").unwrap_or_else(|| {
        panic!(
            "Lean 4 toolchain required to build turbo-lean C-ABI kernel (`lean` not found in TURBO_LEAN_BIN, PATH, ELAN_HOME, or ~/.elan)"
        )
    });

    let lean_build_dir = out_dir.join("lean_build");
    let turbo_olean_dir = lean_build_dir.join("TurboLean");
    fs::create_dir_all(&turbo_olean_dir).unwrap();
    let policy_gates_olean = turbo_olean_dir.join("PolicyGates.olean");
    let kernel_olean = turbo_olean_dir.join("Kernel.olean");
    let spec_olean = turbo_olean_dir.join("Spec.olean");
    let blake3_olean = turbo_olean_dir.join("Blake3.olean");
    let fastcheck_core_olean = turbo_olean_dir.join("FastCheckCore.olean");
    let kernel_c_path = out_dir.join("TurboLean_Kernel_generated.c");
    let fastcheck_core_c_path = out_dir.join("TurboLean_FastCheckCore_generated.c");

    let mut lean_sys_lib = lean_dir.join(".lake/packages/lean-sys/.lake/build/lib/lean");
    let lean_sys_spec_c = lean_dir.join(".lake/packages/lean-sys/.lake/build/ir/LeanSys/Spec.c");
    let c_missing_expected_exports = |c_path: &std::path::Path, prefix: &str| -> bool {
        let Ok(src) = fs::read_to_string(c_path) else {
            return true;
        };
        TURBO_EXPORTS
            .iter()
            .filter(|sym| sym.starts_with(prefix))
            .any(|sym| !src.contains(sym))
    };
    if !lean_sys_lib.join("LeanSys.olean").is_file()
        || !lean_sys_lib.join("LeanSys/Gate.olean").is_file()
        || !lean_sys_lib.join("LeanSys/Spec.olean").is_file()
        || c_missing_expected_exports(&lean_sys_spec_c, "leansys_")
    {
        if let Some(lake_bin) = find_elan_tool("lake") {
            let _ = Command::new(&lake_bin)
                .current_dir(&lean_dir)
                .args(["build", "LeanSys"])
                .status();
        }
    }
    let lake_manifest_path = lean_dir.join("lake-manifest.json");
    // Pin-drift gate: the lakefile's `@ "<rev>"`, the manifest's resolved
    // `"rev"`, and (when readable) the checked-out package `HEAD` must all
    // name one revision; a mismatch fails the build naming every revision
    // and the hand-fix.
    if let Err(err) = leansys_pin::enforce_lean_sys_pin(&lean_dir) {
        panic!("{err}");
    }
    let lean_sys_olean = lean_sys_lib.join("LeanSys.olean");
    let lean_sys_gate_olean = lean_sys_lib.join("LeanSys/Gate.olean");
    if lean_sys_olean.is_file() && lean_sys_gate_olean.is_file() {
        let olean_bytes = fs::read(&lean_sys_olean).unwrap_or_default();
        let gate_bytes = fs::read(&lean_sys_gate_olean).unwrap_or_default();
        let digest = fnv1a64(&olean_bytes) ^ fnv1a64(&gate_bytes).rotate_left(13);
        assert!(
            !olean_bytes.is_empty() && !gate_bytes.is_empty() && digest != 0,
            "LeanSys.olean / LeanSys/Gate.olean digest verification failed"
        );
        println!("cargo:rustc-env=LEANSYS_OLEAN_DIGEST={digest:016x}");
    }
    let mut lean_path_dirs = vec![lean_build_dir.clone()];
    lean_sys_lib = lean_dir.join(".lake/packages/lean-sys/.lake/build/lib/lean");
    if lean_sys_lib.is_dir() {
        lean_path_dirs.push(lean_sys_lib);
    }
    let root_lib = lean_dir.join(".lake/build/lib/lean");
    if root_lib.is_dir() {
        lean_path_dirs.push(root_lib);
    }
    let spec_lean_path = env::join_paths(&lean_path_dirs).unwrap();

    let policy_status = Command::new(&lean_bin)
        .current_dir(&lean_dir)
        .arg("TurboLean/PolicyGates.lean")
        .arg("-o")
        .arg(&policy_gates_olean)
        .arg("-c")
        .arg(&kernel_c_path)
        .status()
        .unwrap_or_else(|e| panic!("failed to invoke lean on TurboLean/PolicyGates.lean: {e}"));
    assert!(
        policy_status.success() && kernel_c_path.is_file(),
        "lean failed to compile TurboLean/PolicyGates.lean to C"
    );

    let kernel_status = Command::new(&lean_bin)
        .current_dir(&lean_dir)
        .env("LEAN_PATH", &spec_lean_path)
        .arg("TurboLean/Kernel.lean")
        .arg("-o")
        .arg(&kernel_olean)
        .status()
        .unwrap_or_else(|e| panic!("failed to invoke lean on TurboLean/Kernel.lean: {e}"));
    assert!(
        kernel_status.success() && kernel_olean.is_file(),
        "lean failed to compile TurboLean/Kernel.lean"
    );

    let spec_status = Command::new(&lean_bin)
        .current_dir(&lean_dir)
        .env("LEAN_PATH", &spec_lean_path)
        .arg("TurboLean/Spec.lean")
        .arg("-o")
        .arg(&spec_olean)
        .status()
        .unwrap_or_else(|e| panic!("failed to invoke lean on TurboLean/Spec.lean: {e}"));
    assert!(
        spec_status.success() && spec_olean.is_file(),
        "lean failed to typecheck proofs in TurboLean/Spec.lean"
    );

    let blake3_status = Command::new(&lean_bin)
        .current_dir(&lean_dir)
        .env("LEAN_PATH", &spec_lean_path)
        .arg("TurboLean/Blake3.lean")
        .arg("-o")
        .arg(&blake3_olean)
        .status()
        .unwrap_or_else(|e| panic!("failed to invoke lean on TurboLean/Blake3.lean: {e}"));
    assert!(
        blake3_status.success() && blake3_olean.is_file(),
        "lean failed to compile TurboLean/Blake3.lean"
    );

    let fastcheck_core_status = Command::new(&lean_bin)
        .current_dir(&lean_dir)
        .env("LEAN_PATH", &spec_lean_path)
        .arg("TurboLean/FastCheckCore.lean")
        .arg("-o")
        .arg(&fastcheck_core_olean)
        .arg("-c")
        .arg(&fastcheck_core_c_path)
        .status()
        .unwrap_or_else(|e| panic!("failed to invoke lean on TurboLean/FastCheckCore.lean: {e}"));
    assert!(
        fastcheck_core_status.success()
            && fastcheck_core_olean.is_file()
            && fastcheck_core_c_path.is_file(),
        "lean failed to compile TurboLean/FastCheckCore.lean to C"
    );

    let c_text = fs::read_to_string(&kernel_c_path)
        .unwrap_or_else(|e| panic!("failed to read generated C file: {e}"));
    let fastcheck_core_c_text = fs::read_to_string(&fastcheck_core_c_path)
        .unwrap_or_else(|e| panic!("failed to read generated FastCheckCore C file: {e}"));
    let leansys_c_text = fs::read_to_string(&lean_sys_spec_c)
        .unwrap_or_else(|e| panic!("failed to read LeanSys/Spec.c: {e}"));
    assert!(
        !c_text.lines().any(|l| {
            l.starts_with("LEAN_EXPORT ") && (l.contains("leansys_") || l.contains("lean_native_"))
        }),
        "TurboLean/PolicyGates.lean must not redefine canonical `leansys_*` C-ABI exports"
    );
    assert!(
        !fastcheck_core_c_text.lines().any(|l| {
            l.starts_with("LEAN_EXPORT ") && (l.contains("leansys_") || l.contains("lean_native_"))
        }),
        "TurboLean/FastCheckCore.lean must not redefine canonical `leansys_*` C-ABI exports"
    );
    for sym in TURBO_EXPORTS {
        let in_kernel = c_text.contains(sym);
        let in_fastcheck_core = fastcheck_core_c_text.contains(sym);
        let in_leansys = leansys_c_text.contains(sym);
        let owner_count = (in_kernel as u8) + (in_fastcheck_core as u8) + (in_leansys as u8);
        assert_eq!(
            owner_count, 1,
            "C-ABI symbol `{sym}` must have a single canonical owner (in_kernel={in_kernel}, in_fastcheck_core={in_fastcheck_core}, in_leansys={in_leansys})"
        );
    }
    let filter_exports = |src: &str| -> String {
        src.lines()
            .map(|line| {
                if let Some(rest) = line.strip_prefix("LEAN_EXPORT ") {
                    if !TURBO_EXPORTS.iter().any(|sym| rest.contains(sym)) {
                        return format!("static __attribute__((unused)) {rest}");
                    }
                }
                line.to_string()
            })
            .collect::<Vec<_>>()
            .join("\n")
            + "\n"
    };
    let filtered_c = filter_exports(&c_text);
    fs::write(&kernel_c_path, &filtered_c)
        .unwrap_or_else(|e| panic!("failed to write filtered C file: {e}"));
    fs::write(
        &fastcheck_core_c_path,
        filter_exports(&fastcheck_core_c_text),
    )
    .unwrap_or_else(|e| panic!("failed to write filtered FastCheckCore C file: {e}"));
    let leansys_c_filtered_path = out_dir.join("LeanSys_Spec_generated.c");
    fs::write(&leansys_c_filtered_path, filter_exports(&leansys_c_text))
        .unwrap_or_else(|e| panic!("failed to write filtered LeanSys/Spec.c: {e}"));

    let lean_prefix = Command::new(&lean_bin)
        .current_dir(&lean_dir)
        .arg("--print-prefix")
        .output()
        .unwrap_or_else(|e| panic!("lean --print-prefix failed: {e}"));
    assert!(lean_prefix.status.success(), "lean --print-prefix failed");
    let prefix = String::from_utf8_lossy(&lean_prefix.stdout)
        .trim()
        .to_string();
    let include = PathBuf::from(&prefix).join("include");

    let raw_obj_path = out_dir.join("TurboLean_Kernel_raw.o");
    let fastcheck_core_raw_obj_path = out_dir.join("TurboLean_FastCheckCore_raw.o");
    let leansys_raw_obj_path = out_dir.join("LeanSys_Spec_raw.o");
    let gc_obj_path = out_dir.join("TurboLean_Kernel_gc.o");
    let lib_path = out_dir.join("libturbo_spec_cabi.a");

    // Honor cc-rs-style env overrides (CC_<target>, TARGET_CC, CC) so cross
    // builds (e.g. --target aarch64-unknown-linux-gnu) can name a cross
    // compiler for the C-ABI objects; fall back to host cc/clang/gcc lookup.
    let cargo_target = env::var("TARGET").unwrap_or_default();
    let target_underscored = cargo_target.replace('-', "_");
    for key in [
        format!("CC_{cargo_target}"),
        format!("CC_{target_underscored}"),
        format!("AR_{cargo_target}"),
        format!("AR_{target_underscored}"),
    ] {
        println!("cargo:rerun-if-env-changed={key}");
    }
    for tool in ["LD", "STRIP", "NM"] {
        println!("cargo:rerun-if-env-changed={tool}_{cargo_target}");
        println!("cargo:rerun-if-env-changed={tool}_{target_underscored}");
    }
    for key in [
        "TARGET_CC",
        "CC",
        "TARGET_AR",
        "AR",
        "TARGET_LD",
        "LD",
        "TARGET_STRIP",
        "STRIP",
        "TARGET_NM",
        "NM",
    ] {
        println!("cargo:rerun-if-env-changed={key}");
    }
    let mut cc_candidates: Vec<String> = Vec::new();
    for key in [
        format!("CC_{cargo_target}"),
        format!("CC_{target_underscored}"),
        "TARGET_CC".to_string(),
        "CC".to_string(),
    ] {
        if let Ok(v) = env::var(&key) {
            let v = v.trim().to_string();
            if !v.is_empty() && !cc_candidates.contains(&v) {
                cc_candidates.push(v);
            }
        }
    }
    for fallback in ["cc", "clang", "gcc"] {
        if !cc_candidates.iter().any(|c| c == fallback) {
            cc_candidates.push(fallback.to_string());
        }
    }
    let mut compiled = false;
    for compiler in &cc_candidates {
        let st1 = Command::new(compiler)
            .args([
                "-O3",
                "-fPIC",
                "-ffunction-sections",
                "-fdata-sections",
                "-c",
            ])
            .arg(format!("-I{}", include.display()))
            .arg(&kernel_c_path)
            .arg("-o")
            .arg(&raw_obj_path)
            .status();
        let st2 = Command::new(compiler)
            .args([
                "-O3",
                "-fPIC",
                "-ffunction-sections",
                "-fdata-sections",
                "-c",
            ])
            .arg(format!("-I{}", include.display()))
            .arg(&leansys_c_filtered_path)
            .arg("-o")
            .arg(&leansys_raw_obj_path)
            .status();
        let st3 = Command::new(compiler)
            .args([
                "-O3",
                "-fPIC",
                "-ffunction-sections",
                "-fdata-sections",
                "-c",
            ])
            .arg(format!("-I{}", include.display()))
            .arg(&fastcheck_core_c_path)
            .arg("-o")
            .arg(&fastcheck_core_raw_obj_path)
            .status();
        if let (Ok(s1), Ok(s2), Ok(s3)) = (st1, st2, st3) {
            if s1.success()
                && s2.success()
                && s3.success()
                && raw_obj_path.is_file()
                && leansys_raw_obj_path.is_file()
                && fastcheck_core_raw_obj_path.is_file()
            {
                compiled = true;
                break;
            }
        }
    }
    assert!(
        compiled,
        "failed to compile TurboLean/PolicyGates.c, TurboLean/FastCheckCore.c, and LeanSys/Spec.c with cc/clang/gcc"
    );

    // Binutils follow the same env conventions (TOOL_<target>, TARGET_TOOL,
    // TOOL). When cross-compiling with no override, prefer the
    // `<arch>-linux-gnu-` prefixed tool on PATH (the binutils naming cc-rs
    // derives for the gcc family) over the bare host tool.
    let cargo_host = env::var("HOST").unwrap_or_default();
    let resolve_tool = |tool: &str| -> String {
        let upper = tool.to_uppercase();
        for key in [
            format!("{upper}_{cargo_target}"),
            format!("{upper}_{target_underscored}"),
            format!("TARGET_{upper}"),
            upper.clone(),
        ] {
            if let Ok(v) = env::var(&key) {
                let v = v.trim().to_string();
                if !v.is_empty() {
                    return v;
                }
            }
        }
        if !cargo_target.is_empty() && cargo_target != cargo_host {
            let prefixed = format!("{}-{tool}", cargo_target.replace("-unknown-", "-"));
            let found = env::var("PATH").ok().is_some_and(|path_var| {
                env::split_paths(&path_var).any(|d| d.join(&prefixed).is_file())
            });
            if found {
                return prefixed;
            }
        }
        tool.to_string()
    };
    let ld_tool = resolve_tool("ld");
    let strip_tool = resolve_tool("strip");
    let nm_tool = resolve_tool("nm");
    let ar_tool = resolve_tool("ar");

    if cfg!(target_os = "macos") {
        let ld_status = Command::new(&ld_tool)
            .args(["-r"])
            .arg(&raw_obj_path)
            .arg(&fastcheck_core_raw_obj_path)
            .arg(&leansys_raw_obj_path)
            .arg("-o")
            .arg(&gc_obj_path)
            .status()
            .unwrap_or_else(|e| panic!("ld -r failed: {e}"));
        assert!(ld_status.success() && gc_obj_path.is_file(), "ld -r failed");
        let strip_status = Command::new(&strip_tool)
            .args(["-x"])
            .arg(&gc_obj_path)
            .status()
            .unwrap_or_else(|e| panic!("strip -x failed: {e}"));
        assert!(strip_status.success(), "strip -x failed");
    } else {
        let mut ld_args = vec!["-r".to_string(), "--gc-sections".to_string()];
        for sym in TURBO_EXPORTS {
            ld_args.push("-u".to_string());
            ld_args.push((*sym).to_string());
        }
        ld_args.push(raw_obj_path.display().to_string());
        ld_args.push(fastcheck_core_raw_obj_path.display().to_string());
        ld_args.push(leansys_raw_obj_path.display().to_string());
        ld_args.push("-o".to_string());
        ld_args.push(gc_obj_path.display().to_string());

        let ld_status = Command::new(&ld_tool)
            .args(&ld_args)
            .status()
            .unwrap_or_else(|e| panic!("ld -r --gc-sections failed: {e}"));
        assert!(
            ld_status.success() && gc_obj_path.is_file(),
            "ld -r --gc-sections failed on TurboLean_Kernel_raw.o + TurboLean_FastCheckCore_raw.o + LeanSys_Spec_raw.o"
        );

        let strip_status = Command::new(&strip_tool)
            .args(["--strip-unneeded"])
            .arg(&gc_obj_path)
            .status()
            .unwrap_or_else(|e| panic!("strip --strip-unneeded failed: {e}"));
        assert!(strip_status.success(), "strip --strip-unneeded failed");
    }

    let nm_undef = Command::new(&nm_tool)
        .args(["-P", "-u"])
        .arg(&gc_obj_path)
        .output()
        .unwrap_or_else(|e| panic!("nm -P -u failed: {e}"));
    assert!(nm_undef.status.success(), "nm -P -u failed");
    let undef_str = String::from_utf8_lossy(&nm_undef.stdout);
    assert!(
        undef_str.trim().is_empty(),
        "TurboLean_Kernel_gc.o contains undefined symbols:\n{undef_str}"
    );

    let mut nm_def_cmd = Command::new(&nm_tool);
    nm_def_cmd.arg("-P");
    if !cfg!(target_os = "macos") {
        nm_def_cmd.arg("--defined-only");
    }
    let nm_def = nm_def_cmd
        .arg(&gc_obj_path)
        .output()
        .unwrap_or_else(|e| panic!("nm -P failed: {e}"));
    assert!(nm_def.status.success(), "nm -P --defined-only failed");
    let def_str = String::from_utf8_lossy(&nm_def.stdout);
    for sym in TURBO_EXPORTS {
        let def_count = def_str
            .lines()
            .filter(|line| {
                let mut parts = line.split_whitespace();
                let name = parts.next().unwrap_or("");
                let kind = parts.next().unwrap_or("");
                (name == *sym || name.strip_prefix('_') == Some(*sym))
                    && (kind == "T" || kind == "t")
            })
            .count();
        assert_eq!(
            def_count, 1,
            "TurboLean_Kernel_gc.o must contain exactly 1 defined text symbol `{sym}`, found {def_count}:\n{def_str}"
        );
    }

    let _ = fs::remove_file(&lib_path);
    let ar_status = Command::new(&ar_tool)
        .args(["crs"])
        .arg(&lib_path)
        .arg(&gc_obj_path)
        .status()
        .unwrap_or_else(|e| panic!("ar crs failed: {e}"));
    assert!(
        ar_status.success() && lib_path.is_file(),
        "failed to create static library libturbo_spec_cabi.a"
    );

    let mut epoch_hasher = blake3::Hasher::new();
    epoch_hasher.update(b"turbo-lean-build-epoch:v1\0");
    hash_epoch_file(
        &mut epoch_hasher,
        "Cargo.toml",
        &manifest_dir.join("Cargo.toml"),
        true,
    );
    hash_epoch_file(
        &mut epoch_hasher,
        "build.rs",
        &manifest_dir.join("build.rs"),
        true,
    );
    let mut src_files = Vec::new();
    collect_deterministic_files(&manifest_dir.join("src"), &mut src_files);
    for p in &src_files {
        let rel = p
            .strip_prefix(&manifest_dir)
            .unwrap_or(p)
            .to_string_lossy()
            .replace('\\', "/");
        hash_epoch_file(&mut epoch_hasher, &rel, p, true);
    }
    let mut turbo_lean_files = Vec::new();
    collect_deterministic_files(&lean_dir.join("TurboLean"), &mut turbo_lean_files);
    for p in &turbo_lean_files {
        let rel = p
            .strip_prefix(repo_root)
            .unwrap_or(p)
            .to_string_lossy()
            .replace('\\', "/");
        hash_epoch_file(&mut epoch_hasher, &rel, p, true);
    }
    for (tag, opt_path, rerun) in [
        (
            "lean/lean-toolchain",
            Some(lean_dir.join("lean-toolchain").as_path()),
            true,
        ),
        (
            "lean/lakefile.lean",
            Some(lean_dir.join("lakefile.lean").as_path()),
            true,
        ),
        (
            "lean/lake-manifest.json",
            Some(lake_manifest_path.as_path()),
            true,
        ),
        (
            "out/PolicyGates.olean",
            Some(policy_gates_olean.as_path()),
            false,
        ),
        ("out/Kernel.olean", Some(kernel_olean.as_path()), false),
        ("out/Spec.olean", Some(spec_olean.as_path()), false),
        ("out/Blake3.olean", Some(blake3_olean.as_path()), false),
        (
            "out/FastCheckCore.olean",
            Some(fastcheck_core_olean.as_path()),
            false,
        ),
        (
            "out/TurboLean_Kernel_generated.c",
            Some(kernel_c_path.as_path()),
            false,
        ),
        (
            "out/TurboLean_FastCheckCore_generated.c",
            Some(fastcheck_core_c_path.as_path()),
            false,
        ),
        ("lean/LeanSys/Spec.c", Some(lean_sys_spec_c.as_path()), true),
        ("lean/LeanSys.olean", Some(lean_sys_olean.as_path()), true),
        (
            "lean/LeanSys/Gate.olean",
            Some(lean_sys_gate_olean.as_path()),
            true,
        ),
        ("out/libturbo_spec_cabi.a", Some(lib_path.as_path()), false),
    ] {
        if let Some(p) = opt_path {
            if p.is_file() {
                hash_epoch_file(&mut epoch_hasher, tag, p, rerun);
            }
        }
    }
    let build_epoch = epoch_hasher.finalize().to_hex();
    assert_eq!(build_epoch.len(), 64);
    println!("cargo:rustc-env=TURBO_LEAN_BUILD_EPOCH={build_epoch}");

    // The zygote worker cache key hashes its embedded Lean sources at runtime; this digest
    // covers the Rust side of its build: the module manifest and the compile/link recipe,
    // which all live in `zygote/worker.rs`. Unrelated CLI edits must not rebuild the worker.
    let mut recipe_hasher = blake3::Hasher::new();
    recipe_hasher.update(b"turbo-zygote-recipe:v1\0");
    hash_epoch_file(
        &mut recipe_hasher,
        "src/zygote/worker.rs",
        &manifest_dir.join("src/zygote/worker.rs"),
        true,
    );
    println!(
        "cargo:rustc-env=TURBO_LEAN_ZYGOTE_RECIPE_DIGEST={}",
        recipe_hasher.finalize().to_hex()
    );

    println!("cargo:rustc-link-search=native={}", out_dir.display());
    println!("cargo:rustc-link-lib=static=turbo_spec_cabi");

    // std (>= 1.89) references `pidfd_spawnp`/`pidfd_getpid@GLIBC_2.39` weakly, but LLD records the
    // version as required, so the prebuilt CLI would not even load on glibc < 2.39 (Ubuntu 22.04,
    // Debian 12, RHEL 9). Both are only used by the unstable `CommandExt::create_pidfd`; defining
    // them as null is what the weak lookup yields on an old glibc anyway. `release_binary.sh gate`
    // checks both the version requirements and the absence of dynamic exports. A
    // future dependency calling `libc::pidfd_spawnp` directly would crash instead of failing softly.
    if env::var("CARGO_CFG_TARGET_OS").is_ok_and(|os| os == "linux")
        && env::var("CARGO_CFG_TARGET_ENV").is_ok_and(|e| e == "gnu")
    {
        // --defsym also publishes these null symbols to loaded libraries. Keep them local.
        let script = out_dir.join("pidfd.ld");
        fs::write(
            &script,
            "HIDDEN(pidfd_spawnp = 0); HIDDEN(pidfd_getpid = 0);\n",
        )
        .expect("write pidfd linker script");
        println!("cargo:rustc-link-arg-bins={}", script.display());
    }
}
