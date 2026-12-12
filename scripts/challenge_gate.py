#!/usr/bin/env python3
"""Resolve roadmap contracts and run one focused reference check in a trusted checkout."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BOOK = ROOT / "roadmap/OPEN_CHALLENGES.md"

# Rust binary test path, integration target/test, or a fixed reference checker.
# The second field names evidence still required outside this runner.
TARGETS = {
    "TL-01": ("module_builder::tests::test_fast_local_build_soundness_isolation_and_audit_upgrade",
              "Lake artifact parity, cold trials and RSS"),
    "TL-02": ("pillar1_module_early_cutoff/module_early_cutoff_blocks_private_leakage_and_invalidates_on_public_or_import_all_edits",
              "Closure proof, randomized rebuild differential and timing"),
    "TL-03": ("module_builder::tests::test_dep_manifest_stat_fingerprint_is_age_gated_against_subsecond_rewrite",
              "Uncached parity, rename faults, syscall counts and TL-13"),
    "TL-04": ("dag_scheduler::tests::contract_mutants_and_fallback",
              "Structural proof, production traces and makespan"),
    "TL-05": ("db::tests::test_cross_device_materialize_and_fd_bound_install_reject_symlinks_and_races",
              "Full blob tamper coverage and warm timings"),
    "TL-06": ("pr_verify::pr_verify_tests::kernel_statement_fixtures",
              "Live proposal replay, HeaderPin mutants or plugin speedup"),
    "TL-07": ("p5_delta_tlpack_hydrate/delta_tlpack_untrusted_zstd_repack_does_not_clobber_trusted_base_pack_digest",
              "Atomicity proof, crash injection and throughput"),
    "TL-08": ("p5_cow_zygote_pool/regression_f7_cache_dir_isolation_and_dead_daemon_respawn",
              "N=16 isolation, PSS and p95"),
    "TL-09": ("check::tests::test_untrusted_subgoal_cuts_rejects_adversarial_sets_at_the_pinned_stage",
              "Full effect escape matrix and speedup"),
    "TL-10": ("fast_check::s6_agent_ux_tests::test_stage_b_diagonal_and_boundary_probes_reach_measure_zero_witnesses",
              "True-theorem controls, non-vacuity, kill rate and p95"),
    "TL-11": ("pillar3_mcp_fastcheck_diffs/mcp_tactic_proof_state_diffs_sequential_and_candidate_race_e2e",
              "Token counts and solve-rate parity"),
    "TL-12": ("pluggable_kernel_cli/kernel_alien_cached_streaming_leanexport_invalidation_tamper_and_multi_root",
              "G1 requires independent B1–B3 evidence including signed receipts and overhead"),
    "TL-13": ("c_abi::tests::test_two_sided_all_turbo_spec_policy_gates_exhaustive",
              "Trait purity, structural proofs and suite parity"),
    "TL-14": ("zygote::audit::module_kernel_audit_reply_tests::parse_module_kernel_audit_reply_rejects_contradictory_sorry_mismatched_and_ambiguous_replies",
              "Live kernel negative controls, audited cold trials and RSS"),
    "TL-15": ("p5_g1_csimp_posture/g1_transitive_csimp_posture_zero_env_pack_roundtrip_and_tamper_fails_closed",
              "Remote trust boundary and measured delta bytes"),
    "TL-16": ("bridge", "Upstream reduction proofs and mutant rejection"),
    "TL-17": ("m2_con_leche_model_contract/milestone_m2_g1b_real_olean_header_theorems_and_trusted_boundary",
              "Binary layout proof and corruption corpus"),
    "TL-18": ("alien", "G1, direct ingestion, security matrix, agreement and cold trials"),
    "TL-19": ("pluggable_kernel_cli/con_leche_exit_code_protocol_and_verified_cli_flags",
              "Real pinned binaries, swap rejection and toolchain matrix"),
    "TL-20": ("pluggable_kernel_cli/alien_kernel_security_gates_exit_codes_and_lockstep_cli",
              "Three-engine fuzzing and concurrent lockstep timings"),
}
CHECKERS = {
    "bridge": ("scripts/check_con_leche_bridge_sync.py", "--json"),
    "alien": ("scripts/check_alien_pin_sync.py",),
}


def command(selector):
    if selector in CHECKERS:
        script, *args = CHECKERS[selector]
        if not (ROOT / script).is_file():
            raise ValueError(f"missing checker {script}")
        return ["python3", "-B", script, *args]

    cargo = ["cargo", "test", "--locked"]
    group = None
    if re.fullmatch(r"\w+/\w+", selector, re.ASCII):
        target, name = selector.split("/")
        source = f"tests/{target}.rs"
        cargo.extend(["--test", target])
        exact = name
    elif re.fullmatch(r"\w+(?:::\w+){2,}", selector, re.ASCII):
        *modules, group, name = selector.split("::")
        source = "/".join(["src", *modules]) + ".rs"
        if modules == ["check"] and group == "tests":
            source = "src/check/tests.rs"
            group = None
        cargo.extend(["--bin", "turbo-lean"])
        exact = selector
    else:
        raise ValueError(f"invalid selector {selector!r}")
    rust = (ROOT / "crates/turbo-lean" / source).read_text()
    match = re.search(rf"^\s*#\[test\]\s+fn {name}\s*\(", rust, re.M)
    if not match:
        raise ValueError(f"missing test {name} in {source}")
    if group and re.findall(r"^mod (\w+) \{", rust[:match.start()], re.M)[-1:] != [group]:
        raise ValueError(f"wrong test module for {selector}")
    return cargo + ["--", "--exact", exact, "--show-output", "--color=never"]


def registry(selected=None):
    sections = re.split(r"^### `(TL-\d\d)`$", BOOK.read_text(), flags=re.M)
    if sections[1::2] != list(TARGETS):
        raise ValueError("challenge headings and registry differ")
    result = {}
    for (key, (selector, gap)), body in zip(TARGETS.items(), sections[2::2]):
        if selected and selected != key:
            continue
        fields = dict(re.findall(r"^- \*\*(.+?)\*\*:(.*(?:\n  - .*)*)", body, re.M))
        contract = {}
        for field in ("Reference Baseline", "Observable Contract", "Frozen Semantic Dependencies",
                      "Candidate Scope", "Promotion Criteria"):
            value = fields.get(field, "").strip()
            if not value or value.lower() in {"todo", "tbd", "..."}:
                raise ValueError(f"{key} missing {field}")
            paths = re.findall(r"`((?:scripts|crates|lean|docs|verification|plugins|benchmarks)/[^` ]+)`", value)
            paths.extend(re.findall(r"\]\(\.\./(benchmarks/[^)]+)\)", value))
            paths.extend("benchmarks/" + p for p in re.findall(r"`([\w-]+\.json)`", value))
            for path in paths:
                if not any(ROOT.glob(path)):
                    raise ValueError(f"{key} missing {path}")
            contract[field] = value
        result[key] = dict(contract, argv=command(selector), promotion="blocked",
                           outstanding=gap, reject="Failed check, violated observable contract, "
                           "changed frozen dependency or out-of-scope edit")
    if len({tuple(row["argv"]) for row in result.values()}) != len(result):
        raise ValueError("duplicate challenge command")
    return result


def run(argv):
    with tempfile.TemporaryDirectory(prefix="tl-challenge-") as tmp:
        if any((p / ".git").exists() for p in Path(tmp).resolve().parents):
            raise ValueError("fixtures require TMPDIR outside a checkout")
        env = dict(os.environ, TMPDIR=tmp, CARGO_TARGET_DIR=f"{tmp}/target",
                   TURBO_LEAN_WRITE_P5_BENCH="0")
        proc = subprocess.run(argv, cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE)
    output = proc.stdout
    print(output, file=sys.stderr, end="")
    if proc.returncode:
        return False
    if argv[0] == "python3":
        report = json.loads(output)
        return isinstance(report, dict) and report.get("ok") is True
    name = argv[argv.index("--exact") + 1]
    return (f"test {name} ... ok" in output.splitlines()
            and "test result: ok. 1 passed; 0 failed; 0 ignored;" in output
            and "skipping " not in output.lower())


def main(args=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("action", choices=["validate", "list", "show", "run"])
    parser.add_argument("id", nargs="?", choices=TARGETS)
    parser.add_argument("--dry-run", action="store_true")
    opts = parser.parse_args(args)
    if bool(opts.id) != (opts.action in ("show", "run")) or (opts.dry_run and opts.action != "run"):
        parser.error("use list, validate, show ID or run ID [--dry-run]")
    try:
        rows = registry(opts.id)
        if not opts.id:
            print(json.dumps(rows if opts.action == "list" else {"validated": len(rows)}))
            return 0
        row = rows[opts.id]
        status = "not_run"
        if opts.action == "run":
            status = "dry_run" if opts.dry_run else ("focused_pass" if run(row["argv"]) else "failed")
        print(json.dumps(dict(row, id=opts.id, status=status), indent=2, ensure_ascii=False))
        return int(status == "failed")
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    sys.exit(main())
