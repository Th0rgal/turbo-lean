#!/usr/bin/env python3
"""C05 mutation run: mutate each selection / classification decision in the real source, build the
test binary, run the tests that should catch it, restore. KILLED = a test failed (caught)."""
import os, subprocess, sys, json, time

REPO = os.path.expanduser("~/progc/tl")
SRC = os.path.join(REPO, "crates/turbo-lean/src")
TBIN = os.environ.get("TL_TEST_BIN", "/tmp/tl-c-target/debug/build/turbo-lean/5cbf34d8747169cf/out/turbo_lean-5cbf34d8747169cf")
ENV = dict(os.environ)
ENV["PATH"] = os.path.expanduser("~/.cargo/bin") + ":" + os.path.join(ENV.get("ELAN_HOME", os.path.expanduser("~/.elan")), "bin") + ":" + ENV["PATH"]
ENV.update(CARGO_TARGET_DIR="/tmp/tl-c-target", TMPDIR="/tmp/tl-c-tmp", CARGO_BUILD_JOBS="2",
           TURBO_LEAN_HOME="/tmp/tl-home-multi-agent")

M = [
    ("dep_cone.pinned_source", "module_builder/dep_cone.rs",
     "if installed_modules.is_empty() || source != DepConeSource::Pinned {", "if installed_modules.is_empty() {",
     ["test_dep_cone_retains"]),
    ("dep_cone.owner", "module_builder/dep_cone.rs",
     "if set.owner(module).ok().flatten().is_none()\n", "if false\n", ["test_dep_cone_retains"]),
    ("dep_cone.ffi", "module_builder/dep_cone.rs",
     "|| crate::splitter::module_has_allowed_ffi(module)", "|| false", ["test_dep_cone_retains"]),
    ("dep_cone.closure", "module_builder/dep_cone.rs",
     "if !closure_in_cones || producer_env", "if producer_env", ["test_dep_cone_retains"]),
    ("dep_cone.producer_env", "module_builder/dep_cone.rs",
     "if !closure_in_cones || producer_env.as_deref() != Some(env_dig.as_str()) {", "if !closure_in_cones {",
     ["test_dep_cone_retains"]),
    ("pack.domain", "pack/archive.rs", '    if td != "trusted"\n', "    if false\n", ["import_pack_replay_authority"]),
    ("pack.signature", "pack/archive.rs",
     "|| !pack_manifest_has_verified_ed25519(manifest, trusted_pubkey)", "|| false", ["import_pack_replay_authority"]),
    ("plan.kernel_audit", "zygote/audit.rs", "        if !kernel_audit\n            || is_untrusted",
     "        if false\n            || is_untrusted", ["snapshot_record_plan"]),
    ("plan.untrusted", "zygote/audit.rs", "            || is_untrusted\n            || crate::splitter::hygiene",
     "            || false\n            || crate::splitter::hygiene", ["snapshot_record_plan"]),
    ("plan.negative_control", "zygote/audit.rs", "|| crate::splitter::hygiene_negative_control_module(module)",
     "|| false", ["snapshot_record_plan"]),
    ("plan.record_flags", "zygote/audit.rs", "|| !(*record_rep || *record_aud)", "|| false", ["snapshot_record_plan"]),
    ("plan.record_gate", "zygote/audit.rs",
     "        if !kernel_audit {\n            return Ok(());\n        }\n        for (_, snap, replayed, audited) in self.groups {",
     "        for (_, snap, replayed, audited) in self.groups {", ["snapshot_record_plan"]),
    ("dispatch.ambient_conditional", "zygote/dispatch.rs", "    if policy.matches_ambient {", "    if true {",
     ["pool_gate_records"]),
    ("dispatch.matches_ambient", "zygote/dispatch.rs", "let matches_ambient = ambient_strict == strict_standard",
     "let matches_ambient = true || ambient_strict == strict_standard", ["pool_gate_records"]),
    ("sched.terminal_arm", "module_builder/host_effects.rs",
     "        Err(e) if !resource => Err(terminal_audit_failure(e)),\n", "",
     ["director_terminal_chunk_must_stop", "recover_failed_chunk"]),
    ("sched.recover_terminal", "module_builder/host_effects.rs",
     "} else if is_terminal_audit_failure(&chunk_err) {", "} else if false {",
     ["director_terminal_chunk_must_stop", "recover_failed_chunk"]),
    ("audit.resource_needs_blank_stdout", "zygote/audit.rs",
     "    o.stdout.iter().all(u8::is_ascii_whitespace)\n        &&", "    true\n        &&",
     ["director_invalid_reply_with_allocation"]),
    ("classify.rejection_first", "zygote/recovery.rs", "if has(REJECTION_MARKERS) || !diagnostics_ok {",
     "if !diagnostics_ok {", ["rejection_before_owned", "recovery::"]),
    ("attempt_outcome.resource_only", "zygote/audit.rs",
     "            if c.cancelled(&o.status)\n                && super::recovery::classify(",
     "            if c.cancelled(&o.status)\n                || super::recovery::classify(",
     ["rejection_before_owned", "wait_path_keeps"]),
    ("ladder.exact_coverage", "zygote/recovery.rs", "None if self.passed == self.modules => Step::Commit,",
     "None => Step::Commit,", ["director_commit_requires_all_modules"]),
    ("ladder.split_keeps_siblings", "zygote/recovery.rs",
     "                self.rung = Rung::SoloParts;\n                let mid = u.len() / 2;",
     "                let mid = u.len() / 2;", ["director_capacity_split", "director_split_resource_bounds"]),
    ("snapshot_pass.untrusted_replay_row", "module_builder/host_effects.rs",
     "let record_rep = replayed_now && !is_untrusted && !already_replayed;",
     "let record_rep = replayed_now && !already_replayed;", ["snapshot_pass_authority"]),
    ("snapshot_pass.already_replayed", "module_builder/host_effects.rs",
     "let record_rep = replayed_now && !is_untrusted && !already_replayed;",
     "let record_rep = replayed_now && !is_untrusted;", ["snapshot_pass_authority"]),
    ("snapshot_pass.replayed_now", "module_builder/host_effects.rs",
     "let record_rep = replayed_now && !is_untrusted && !already_replayed;",
     "let record_rep = !is_untrusted && !already_replayed;", ["snapshot_pass_authority"]),
    ("snapshot_pass.untrusted_audit_row", "module_builder/host_effects.rs",
     "let record_aud = audited_now && !is_untrusted;", "let record_aud = audited_now;", ["snapshot_pass_authority"]),
    ("incompatible.inner_unknown_fields", "zygote/audit.rs",
     "    #[derive(serde::Deserialize)]\n    #[serde(deny_unknown_fields)]\n    struct Reason {",
     "    #[derive(serde::Deserialize)]\n    struct Reason {", ["slice_incompatible_reply_is_exact_on_raw_bytes", "director_strict_incompatible"]),
    ("incompatible.lossy_utf8", "zygote/audit.rs",
     "serde_json::from_slice::<Reply>(lines.next()?)",
     "serde_json::from_str::<Reply>(&String::from_utf8_lossy(lines.next()?))",
     ["slice_incompatible_reply_is_exact_on_raw_bytes", "director_strict_incompatible"]),
    ("incompatible.objects_only", "zygote/audit.rs",
     "    serde_json::from_slice::<BTreeMap<String, BTreeMap<String, String>>>(line).ok()?;\n", "",
     ["director_incompatible_requires_objects"]),
    ("split.solo_gate", "zygote/audit.rs", "                if solo {", "                if false {",
     ["capacity_split_recurses", "capacity_exhausted_single", "solo_retries_are_gated"]),
    ("split.split_on_exhausted", "zygote/audit.rs", "                            if ladder.split_front_for_capacity() {",
     "                            if false {", ["capacity_split_recurses", "solo_retries_are_gated"]),
    ("split.driver_hook", "zygote/audit.rs", "Acquired::Exhausted { .. } if split(idx) =>",
     "Acquired::Exhausted { .. } if false =>", ["driver_defers_a_capacity"]),
    ("admission.operator_fallback", "zygote/audit.rs", "            self.operator_fallback_mb.map(|b| {",
     "            None::<u64>.map(|b: u64| {", ["solo_unit_gate_and_operator"]),
    ("admission.fallback_charges_reserved", "zygote/audit.rs",
     "                    .saturating_sub(self.reserved_mb.load(std::sync::atomic::Ordering::SeqCst))\n", "",
     ["solo_unit_gate_and_operator"]),
    ("admission.reserved_on_measured", "zygote/audit.rs", "let measured = probe().map(|h| h.saturating_sub(reserved));",
     "let measured = probe();", ["idle_headroom_charges_reserved"]),
    ("admission.operator_min", "zygote/audit.rs", "            (Some(h), Some(cap)) => Some(h.min(cap)),\n", "            (Some(h), Some(_)) => Some(h),\n",
     ["director_operator_competes", "idle_headroom_charges_reserved"]),
    ("isolation.gate_each_member", "zygote/audit.rs", "                            match gate(std::slice::from_ref(m)) {",
     "                            match UnitGate::Fits {", ["director_isolation_rechecks"]),
    ("isolation.sibling_ledger", "zygote/audit.rs", "                        failed_ends.push(status);\n", "",
     ["test_audit_compiled_modules_bisects_colliding"]),
    ("sched.prelaunch_terminal", "module_builder/host_effects.rs", "    ).map_err(terminal_audit_failure)?;\n    // The budget-derived",
     "    )?;\n    // The budget-derived", ["director_prelaunch_failure_is_terminal"]),
    ("selection.for_pass_audit_rule", "zygote/audit.rs", "        let record_aud = audited_now && !is_untrusted;\n        Self {",
     "        let record_aud = audited_now;\n        Self {", ["snapshot_pass_authority_grants_only_new_trusted_rows"]),
    ("oom.attribution_needs_rise", "zygote/recovery.rs", "if at_reap > at_spawn =>", "if at_reap >= at_spawn =>",
     ["oom_evidence"]),
]

def run(cmd, **kw):
    return subprocess.run(cmd, env=ENV, capture_output=True, text=True, **kw)

results = []
only = set(sys.argv[1:])
for name, rel, old, new, filters in M:
    if only and name not in only:
        continue
    path = os.path.join(SRC, rel)
    text = open(path).read()
    n = text.count(old)
    if n != 1:
        results.append({"mutation": name, "result": f"NOT-APPLIED (matches={n})"})
        print(name, results[-1]["result"], flush=True)
        continue
    open(path, "w").write(text.replace(old, new))
    t0 = time.time()
    try:
        b = run(["cargo", "test", "-p", "turbo-lean", "--bin", "turbo-lean", "--no-run"], cwd=REPO, timeout=900)
        if b.returncode != 0:
            res = "BUILD-ERROR"
            detail = b.stderr[-400:]
        else:
            r = run([TBIN, *filters, "--test-threads=2"], cwd=os.path.join(REPO, "crates/turbo-lean"), timeout=900)
            summary = [l for l in r.stdout.splitlines() if l.startswith("test result")]
            failed = [l.split()[1] for l in r.stdout.splitlines() if l.startswith("test ") and l.endswith("FAILED")]
            res = "KILLED" if r.returncode != 0 else "SURVIVED"
            detail = {"failed": failed, "summary": summary[-1] if summary else ""}
    finally:
        run(["git", "checkout", "--", path], cwd=REPO)
    results.append({"mutation": name, "file": rel, "tests": filters, "result": res, "detail": detail,
                    "secs": round(time.time() - t0)})
    print(name, res, detail if res != "KILLED" else detail["failed"], flush=True)

# Rebuild from the restored tree: otherwise the test binary left on disk is the last mutant's.
rebuilt = run(["cargo", "test", "-p", "turbo-lean", "--bin", "turbo-lean", "--no-run"], cwd=REPO, timeout=900).returncode == 0
print("test binary rebuilt from the clean tree:", rebuilt, flush=True)
if not rebuilt:
    # A stale (mutant) test binary must never be mistaken for the restored tree's.
    print("ERROR: rebuild from the restored tree failed", flush=True)
    sys.exit(2)
st = run(["git", "status", "--porcelain"], cwd=REPO).stdout
json.dump({"results": results, "tree_clean_after": st.strip() == ""}, open(os.environ.get("TL_MUTATION_OUT", "/tmp/c05_mutation_results.json"), "w"), indent=1)
print("tree clean after:", st.strip() == "", flush=True)
print("done", flush=True)
