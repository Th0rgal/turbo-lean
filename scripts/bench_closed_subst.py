#!/usr/bin/env python3
"""Run TL-18 ClosedSubst interleaved benchmark (N=11 + A/A) and emit JSON receipt."""
import argparse, json, platform, statistics, subprocess
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def stats(vals: list[float]) -> dict[str, float]:
    s = sorted(vals)
    q1, q3 = statistics.median(s[: len(s) // 2]), statistics.median(s[(len(s) + 1) // 2 :])
    return {"median": round(statistics.median(s), 2), "min": round(s[0], 2),
            "max": round(s[-1], 2), "iqr": round(q3 - q1, 2)}


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--trials", type=int, default=11)
    ap.add_argument("--out", type=Path, default=ROOT / "benchmarks/closed_subst_receipt.json")
    ap.add_argument("--bin", type=Path, default=ROOT / "lean/.lake/build/bin/bench-closed-subst")
    args = ap.parse_args()
    if not args.bin.exists():
        subprocess.check_call(["lake", "build", "bench-closed-subst"], cwd=ROOT / "lean")
    rows: dict[str, dict] = defaultdict(lambda: {"ref": [], "opt": []})
    checksum = None
    for line in subprocess.check_output([str(args.bin), str(args.trials)], text=True).splitlines():
        p = line.split("\t")
        if p[0] == "CHECKSUM": checksum = p[1]
        elif p[0] == "TRIAL":
            _, name, cat, k, sz, iters, eq_ok, _t, ns_a, ns_b = p
            assert eq_ok == "true", f"Structural equality failed for {name}"
            it, r = int(iters), rows[name]
            r.update(name=name, category=cat, k=int(k), arg_size=int(sz), iters=it)
            r["ref"].append(round(int(ns_a) / it, 2)); r["opt"].append(round(int(ns_b) / it, 2))
    workloads, aa_checks = [], []
    for r in rows.values():
        rs, os_ = stats(r["ref"]), stats(r["opt"])
        paired = [round(a / b, 4) for a, b in zip(r["ref"], r["opt"]) if b > 0]
        entry = {"name": r["name"], "category": r["category"], "k": r["k"], "arg_size": r["arg_size"],
                 "iters": r["iters"], "eq_verified": True, "ref_ns_per_op": rs, "opt_ns_per_op": os_,
                 "speedup_ref_over_opt": round(rs["median"] / os_["median"], 4) if os_["median"] > 0 else 0.0,
                 "paired_speedup_median": round(statistics.median(paired), 4) if paired else 0.0,
                 "ref_trials_ns_per_op": r["ref"], "opt_trials_ns_per_op": r["opt"]}
        if r["category"] == "aa_noise":
            entry["aa_pct_diff"] = round((os_["median"] - rs["median"]) / rs["median"] * 100.0, 3)
            aa_checks.append(entry)
        else: workloads.append(entry)
    rev = subprocess.check_output(["git", "rev-parse", "--short", "HEAD"], cwd=ROOT, text=True).strip()
    receipt = {"schema": "closed_subst_bench_receipt_v1", "slice": "TL-16/TL-17/TL-18", "git_base_rev": rev,
               "host": platform.node(), "arch": platform.machine(),
               "lean_toolchain": (ROOT / "lean/lean-toolchain").read_text().strip(),
               "trials_interleaved": args.trials, "structural_eq_verified_all": True, "checksum": checksum,
               "aa_noise_check": aa_checks, "workloads": workloads}
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {args.out} ({len(workloads)} workloads, {len(aa_checks)} A/A checks)")
    return 0


if __name__ == "__main__": raise SystemExit(main())
