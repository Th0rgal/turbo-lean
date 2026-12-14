"""Offline v1 run fixtures and scorer checks."""
import unittest

if __package__:
    from . import score_agent_trace as score
else:
    import score_agent_trace as score

def make_run(trace):
    corpus = trace["corpus"]
    tree = corpus["base_tree_sha256"]
    host = dict(arch="x86_64", kernel="6.8", cpu="fixture", vcpus=16, ram_gib=64, swap_gib=0)
    prov = dict(host=host, turbo_lean_rev="a"*40, turbo_lean_tree_sha="b"*40, execution_adapter="fixture",
                lake_bin_sha256="1"*64, lean_bin_sha256="2"*64, turbo_bin_sha256="3"*64,
                corpus_rev=corpus["rev"], lean_toolchain=corpus["lean_toolchain"], digest_mode=corpus["digest_mode"])

    def make_round(index, workers, wall):
        checks = [
            dict(slot=e["slot"], worker_id=i % workers, status=e["expected_status"], latency_s=0.01,
                 soundness_clean=True, error_code="", applied_before_sha256=e["before_sha256"],
                 applied_after_sha256=e["after_sha256"], post_edit_reset_sha256=e["before_sha256"])
            for i, e in enumerate(trace["edits"])
        ]
        reset = dict(pre_clean_tree_sha256=tree, post_clean_tree_sha256=tree,
                     stale_artifacts_found=0, cache_reset_verified=True)
        isolation = dict(cross_worker_leakage=0, workspace_paths_disjoint=True,
                         pollution_probe_ok=True, sqlite_integrity_ok=True)
        return dict(round_index=index, wall_s=wall, cpu_s=2*wall, peak_rss_mib=1024, checks=checks,
                    mem_available_min_mib=2048, disk_free_min_gib=20, reset=reset,
                    isolation=isolation, dispatch_order=trace["dispatch_order"].copy())

    runs = []
    for workers in trace["worker_ladder"]:
        for arm, wall in zip(trace["arms"], (10, 12, 5)):
            settings = dict(cache_topology=score.TOPOLOGY[arm][-1], timeout_s=60.0, max_memory_mb=4096,
                            cold_reset_each_round=True, forbid_sorry=True, forbid_native_decide=True,
                            policy_bypass=False, bin_sha256=prov["lake_bin_sha256"])
            if arm != "stock_lake":
                settings.update(bin_sha256=prov["turbo_bin_sha256"], csimp_policy="pinned",
                                audit_policy="strict", kernel_mode="standard")
            rounds = [make_round(i, workers, wall) for i in range(trace["min_rounds"])]
            runs.append(dict(workers=workers, arm=arm, settings=settings, rounds=rounds))
    return dict(schema="turbo_lean_agent_run_v1", trace_sha256=trace["trace_sha256"], provenance=prov, runs=runs)

class Replay(unittest.TestCase):
    def test_explicit_diagnostics(self):
        trace = score.producer.build_trace(synthetic_unbound=True)
        score.producer.verify_trace(trace, allow_synthetic=True)
        run = make_run(trace)
        self.assertRaises(score.FormatError, score.score_run, trace, run)
        report = score.score_run(trace, run, allow_synthetic=True)
        self.assertTrue(report["contract_ok"])
        self.assertFalse(report["promotion_claims_enabled"])
        self.assertEqual(report["cells"]["64"]["turbo_shared"]["verified_valid_edits"], 300)
