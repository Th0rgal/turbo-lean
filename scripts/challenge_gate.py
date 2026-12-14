#!/usr/bin/env python3
"""Resolve roadmap contracts and run one focused reference check in a trusted checkout."""
import argparse
from contextlib import nullcontext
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
# Each selector has a narrow evidence description and outstanding requirements.
TARGETS = {
    "TL-01": ("module_builder::tests::test_fast_local_build_soundness_isolation_and_audit_upgrade",
              "Fast-local isolation and audit upgrade", "Lake artifact parity, cold trials and RSS"),
    "TL-02": ("pillar1_module_early_cutoff/module_early_cutoff_blocks_private_leakage_and_invalidates_on_public_or_import_all_edits",
              "Invalidation and private leakage controls", "Positive early cutoff, closure proof, randomized rebuild differential and timing"),
    "TL-03": ("module_builder::tests::test_dep_manifest_stat_fingerprint_is_age_gated_against_subsecond_rewrite",
              "Manifest timestamp age guard", "Cold worker failure, uncached parity, rename faults, syscalls and TL-13"),
    "TL-04": ("dag_scheduler::tests::contract_mutants_and_fallback",
              "Schedule mutants and fallback", "Structural proof, production traces and makespan"),
    "TL-05": ("db::tests::test_materialize_into_worktree_zero_unlink_and_self_healing",
              "Detached artifact repair after corruption", "Cross-device, symlink and blob tamper coverage and warm timings"),
    "TL-06": ("pr_verify::pr_verify_tests::kernel_statement_fixtures",
              "PR statement pinning fixtures", "Plugin replay, SpeculativeGate, ElabAudit, HeaderPin mutants or plugin speedup"),
    "TL-07": ("p5_delta_tlpack_hydrate/delta_tlpack_untrusted_zstd_repack_does_not_clobber_trusted_base_pack_digest",
              "Delta import ledger trust under zstd repack", "TLCP shards, CAS namespace isolation, atomicity proof, crash injection and throughput"),
    "TL-08": ("p5_cow_zygote_pool/regression_f7_cache_dir_isolation_and_dead_daemon_respawn",
              "Two cache tenants and respawn on one worktree", "Socket confinement, shared CoW isolation at N=16, PSS and p95"),
    "TL-09": ("check::tests::test_untrusted_subgoal_cuts_rejects_adversarial_sets_at_the_pinned_stage",
              "Cut chain and shadowing mutants (requires bwrap)", "Effect gate, sandbox escape matrix and speedup"),
    "TL-10": ("fast_check::s6_agent_ux_tests::test_stage_b_diagonal_and_boundary_probes_reach_measure_zero_witnesses",
              "Diagonal and boundary probes", "True-theorem controls, non-vacuity, kill rate and p95"),
    "TL-11": ("pillar3_mcp_fastcheck_diffs/mcp_tactic_proof_state_diffs_sequential_and_candidate_race_e2e",
              "MCP proof-state diff and race", "Token counts and solve-rate parity"),
    "TL-12": ("pluggable_kernel_cli/kernel_alien_cached_streaming_leanexport_invalidation_tamper_and_multi_root",
              "B1 cache tampering and partitioning with stub key", "Live B1 key, B2 root resolution, B3 signed receipts and overhead"),
    "TL-13": ("c_abi::tests::test_two_sided_all_turbo_spec_policy_gates_exhaustive",
              "Legacy boolean C ABI policy gates", "Trait purity, structural proofs and suite parity"),
    "TL-14": ("zygote::audit::module_kernel_audit_reply_tests::parse_module_kernel_audit_reply_rejects_contradictory_sorry_mismatched_and_ambiguous_replies",
              "Synthetic audit reply rejection", "Replay, HMAC and live negative controls, audited cold trials and RSS"),
    "TL-15": ("p5_g1_csimp_posture/g1_transitive_csimp_posture_zero_env_pack_roundtrip_and_tamper_fails_closed",
              "Transitive csimp pack tampering", "Remote trust boundary and measured delta bytes"),
    "TL-16": ("bridge",
              "Static bridge pins and source tokens", "Typechecking, reduction proofs and mutant rejection"),
    "TL-17": ("m2_con_leche_model_contract/milestone_m2_g1b_real_olean_header_theorems_and_trusted_boundary",
              "Source assertions and Prelude header", "Lean compilation, sparse closure, layout proof and corruption corpus"),
    "TL-18": ("alien",
              "Alien repository and revision strings", "Running Alien, G1, direct ingestion, security matrix, agreement and cold trials"),
    "TL-19": ("pluggable_kernel_cli/con_leche_exit_code_protocol_and_verified_cli_flags",
              "Mock con-leche exit protocol", "Real pinned binaries, swap rejection and toolchain matrix"),
    "TL-20": ("pluggable_kernel_cli/alien_kernel_security_gates_exit_codes_and_lockstep_cli",
              "Mock Alien CLI security and lockstep", "Three-engine fuzzing and concurrent lockstep timings"),
}
CHECKERS = {
    "bridge": ("scripts/check_con_leche_bridge_sync.py", "--json"),
    "alien": ("scripts/check_alien_pin_sync.py",),
}


def rust_source(path):
    # Source lint only. libtest decides whether the exact test exists in this build.
    if not path.resolve(strict=True).is_relative_to(ROOT):
        raise ValueError(f"external source {path}")
    rust = path.read_text(encoding="utf-8")
    return re.sub(r'//[^\n]*|/\*.*?\*/|r(#*)".*?"\1|"(?:\\.|[^"\\])*"|\'[{}]\'', ' ', rust, flags=re.S)


def check_test(rust, group, name):
    match = re.search(rf'((?:#\[[^\]]+\]\s*)+)fn\s+{name}\s*\(', rust)
    if not match or "#[test]" not in match[1] or "ignore" in match[1]:
        raise ValueError(f"missing or ignored test {name}")
    stack = []
    for token in re.finditer(r'\bmod\s+(\w+)\s*\{|[{}]', rust[:match.start()]):
        if token[0] == "}":
            if not stack:
                raise ValueError(f"unbalanced scope before {name}")
            stack.pop()
        else:
            stack.append(token[1])
    if stack != ([group] if group else []):
        raise ValueError(f"wrong test scope for {name}")


def command(selector):
    if selector in CHECKERS:
        script, *args = CHECKERS[selector]
        if not (ROOT / script).is_file() or not (ROOT / script).resolve().is_relative_to(ROOT):
            raise ValueError(f"missing checker {script}")
        return [sys.executable, "-B", script, *args]
    crate = ROOT / "crates/turbo-lean"
    if re.fullmatch(r"\w+/\w+", selector, re.ASCII):
        target, exact = selector.split("/")
        check_test(rust_source(crate / f"tests/{target}.rs"), None, exact)
        flags = ["--test", target]
    elif re.fullmatch(r"\w+(?:::\w+){2,}", selector, re.ASCII):
        *modules, group, name = selector.split("::")
        base = crate.joinpath("src", *modules)
        rust = rust_source(base.with_suffix(".rs"))
        if re.search(rf"\bmod\s+{group}\s*;", rust):
            rust, group = rust_source(base / f"{group}.rs"), None
        check_test(rust, group, name)
        flags, exact = ["--bin", "turbo-lean"], selector
    else:
        raise ValueError(f"invalid selector {selector!r}")
    return ["cargo", "test", "--locked", *flags, "--", "--exact", exact, "--show-output", "--color=never"]


def check_paths(book):
    for link in re.findall(r"\]\(([^)#]+)\)", book):
        if not link.startswith("https://"):
            path = (ROOT / "roadmap" / link).resolve(strict=True)
            if not path.is_relative_to(ROOT):
                raise ValueError(f"external link {link}")
    for code in re.findall(r"`([^`\n]+)`", book):
        for path in code.split():
            if ".." in Path(path).parts or (path != "/" and Path(path).is_absolute()):
                raise ValueError(f"unsafe path {path}")
            if not re.match(r"(?:scripts|crates|lean|docs|verification|plugins|benchmarks|roadmap)/", path):
                continue
            matches = list(ROOT.glob(path))
            if not matches or not all(p.resolve(strict=True).is_relative_to(ROOT) for p in matches):
                raise ValueError(f"invalid path {path}")


def registry(selected=None):
    book = BOOK.read_text(encoding="utf-8")
    check_paths(book)
    sections = re.split(r"^### `(TL-\d\d)`$", book, flags=re.M)
    if sections[1::2] != list(TARGETS):
        raise ValueError("challenge headings and registry differ")
    result = {}
    for (key, (selector, evidence, gap)), body in zip(TARGETS.items(), sections[2::2]):
        body = re.split(r"^---$|^## ", body, maxsplit=1, flags=re.M)[0]
        fields = {}
        for label, value in re.findall(r"^- \*\*(.+?)\*\*:(.*(?:\n  - .*)*)", body, re.M):
            if label in fields or re.match(r"^(?:todo\b|tbd\b|\.{3})", value.strip(), re.I):
                raise ValueError(f"{key} invalid {label}")
            fields[label] = value.strip()
        required = ("Reference Baseline", "Observable Contract", "Frozen Semantic Dependencies",
                    "Candidate Scope", "Promotion Criteria", "Verification Gate")
        if not all(fields.get(k) for k in required):
            raise ValueError(f"{key} incomplete contract")
        result[key] = dict({k: fields[k] for k in required}, argv=command(selector),
                           check_kind="focused_reference_only", evidence=evidence, outstanding=gap,
                           mode="pin_sync_only" if selector in CHECKERS else "cargo",
                           executed=False, clears_verification_gate=False, clears_promotion=False,
                           promotion="blocked", reject="Failed check, violated observable contract, "
                           "changed frozen dependency or out-of-scope edit")
    if len({tuple(row["argv"]) for row in result.values()}) != len(result):
        raise ValueError("duplicate challenge command")
    return result if selected is None else {selected: result[selected]}


def passed(row, proc):
    out, err = proc.stdout, proc.stderr or ""
    print(err, out, sep="\n", file=sys.stderr)
    if proc.returncode or re.search(r"(?im)^\s*skip(?:ped|ping)?\b", out + "\n" + err):
        return False
    if row["mode"] == "pin_sync_only":
        report = json.loads(out)
        return isinstance(report, dict) and report.get("ok") is True
    name = row["argv"][row["argv"].index("--exact") + 1]
    lines = out.strip().splitlines()
    summary = r"test result: ok\. 1 passed; 0 failed; 0 ignored; 0 measured; \d+ filtered out(?:; finished in [\d.]+s)?"
    return (lines[:2] == ["running 1 test", f"test {name} ... ok"]
            and len(re.findall(r"^test result:", out + "\n" + err, re.M)) == 1
            and bool(re.fullmatch(summary, lines[-1])))


def run(row, dry):
    keep = "PATH HOME CARGO_HOME RUSTUP_HOME ELAN_HOME CARGO_BUILD_JOBS CARGO_NET_OFFLINE CARGO_PROFILE_DEV_DEBUG"
    env = {k: os.environ[k] for k in keep.split() if k in os.environ}
    try:
        cargo = row["mode"] == "cargo"
        if cargo:
            base = Path(os.environ.get("TMPDIR", "/tmp")).resolve(strict=True)
            if not base.is_dir() or any((p / ".git").exists() for p in (base, *base.parents)):
                raise ValueError("fixtures require TMPDIR outside a checkout")
        if dry:
            return "dry_run"
        scratch = tempfile.TemporaryDirectory(dir=base, prefix="") if cargo else nullcontext()
        with scratch as tmp:
            if cargo:
                for key, sub in (("TURBO_LEAN_STAGING_DIR", "st"), ("TURBO_LEAN_HOME", "home")):
                    env[key] = f"{tmp}/{sub}"
                    Path(env[key]).mkdir(mode=0o700)
                env.update(TMPDIR=tmp, CARGO_TARGET_DIR=f"{tmp}/target", XDG_CACHE_HOME=f"{tmp}/cache",
                           TURBO_LEAN_TELEMETRY="off", TURBO_LEAN_NO_REMOTE_TELEMETRY="1",
                           TURBO_LEAN_WRITE_P5_BENCH="0", GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_SYSTEM=os.devnull)
            proc = subprocess.run(row["argv"], cwd=ROOT, env=env, encoding="utf-8", capture_output=True)
            row["executed"] = True
            if passed(row, proc):
                return "focused_pass" if cargo else "pin_sync_pass"
    except (OSError, ValueError) as error:
        print(error, file=sys.stderr)
    return "failed"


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
        status = run(row, opts.dry_run) if opts.action == "run" else "not_run"
        print(json.dumps(dict(row, id=opts.id, status=status), indent=2, ensure_ascii=False))
        return int(status == "failed")
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    sys.exit(main())
