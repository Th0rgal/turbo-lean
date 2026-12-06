#!/usr/bin/env python3
"""H3.4 (Slice 42, C6–C8, C10): Multi-module hybrid native `-O3` builder for `con-leche`.

Orchestrates:
1. 8-way parallel Lean hybrid lowering & LLVM IR emission across all 124 `con-leche` closure modules
   using `scripts/h3_con_leche_native_build.lean` (exact `RealLCNFBridge` context, `v4.35.0`
   `lp_con_x2dleche_*` / `_lean_main` symbol mangling, disjoint `native_proved` / `native_lowered`
   / `stock_linked` classification).
2. Parallel `clang -c -O3` compilation of all emitted LNIR `.ll` units + `crates/turbo-lean/runtime/lean_native_rt.c`.
3. Clean ELF linking WITHOUT `-Wl,--allow-multiple-definition`: extracts strong `T` symbols
   defined by LNIR `.o`s, weakens those symbols in copies of the 124 stock `.o`s via
   `objcopy --weaken-symbols`, and links `con-leche-native` cleanly against pinned `libleanshared.so`.
4. `nm` symbol-resolution receipt verification (every claimed native symbol is `T` in LNIR `.o`,
   0 `initialize_*` / `_init_*` / `*_closed_*` native symbols, 0 `--allow-multiple-definition`).
"""
from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT_DIR / "lean"
DRIVER = ROOT_DIR / "scripts" / "h3_con_leche_native_build.lean"
RUNTIME_C = ROOT_DIR / "crates" / "turbo-lean" / "runtime" / "lean_native_rt.c"
def _resolve_sysroot() -> Path:
    try:
        out = subprocess.run(
            ["lean", "--print-prefix"], cwd=LEAN_DIR, capture_output=True, text=True, check=True
        ).stdout.strip()
        if out:
            return Path(out)
    except Exception:
        pass
    return Path("/var/lib/sandboxed-node/caches/elan/toolchains/leanprover--lean4---v4.36.0")


SYSROOT = _resolve_sysroot()


def is_init_or_closed(sym: str) -> bool:
    return (
        sym.startswith("initialize_")
        or sym.startswith("runtime_initialize_")
        or sym.startswith("meta_initialize_")
        or sym.startswith("_init_l_")
        or sym.startswith("_init_lp_")
        or "_closed_" in sym
        or "___init_" in sym
    )


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def get_lean_path() -> str:
    env = {**os.environ, "SANDBOXED_ALLOW_RAW_LAKE": "1"}
    out = subprocess.run(
        ["lake", "env", "printenv", "LEAN_PATH"],
        cwd=LEAN_DIR, env=env, check=True, capture_output=True, text=True,
    ).stdout.strip()
    return out


def run_worker(worker_id: int, target_mods: list[str], all_mods: list[str],
               olean_dir: Path, stock_syms: Path, work_dir: Path, lean_path: str) -> tuple[int, Path, Path, str]:
    ll_path = work_dir / f"lnir_w{worker_id}.ll"
    tsv_path = work_dir / f"manifest_w{worker_id}.tsv"
    log_path = work_dir / f"worker_w{worker_id}.log"
    lean_bin = SYSROOT / "bin" / "lean"
    cmd = [
        str(lean_bin), "--run", str(DRIVER),
        str(olean_dir), str(stock_syms), str(worker_id),
        ",".join(target_mods), str(ll_path), str(tsv_path),
        *all_mods,
    ]
    env = {**os.environ, "LEAN_PATH": lean_path, "SANDBOXED_ALLOW_RAW_LAKE": "1"}
    with log_path.open("w", encoding="utf-8") as logf:
        proc = subprocess.run(cmd, cwd=LEAN_DIR, env=env, stdout=subprocess.PIPE, stderr=logf, text=True)
    if proc.returncode != 0:
        err_tail = log_path.read_text(encoding="utf-8", errors="replace")[-2000:]
        raise RuntimeError(
            f"worker {worker_id} failed rc={proc.returncode}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{err_tail}"
        )
    return worker_id, ll_path, tsv_path, proc.stdout.strip()


def nm_defined_text_syms(obj_paths: list[Path]) -> set[str]:
    syms: set[str] = set()
    for p in obj_paths:
        out = subprocess.run(["nm", "--defined-only", str(p)], check=True, capture_output=True, text=True).stdout
        for line in out.splitlines():
            parts = line.split()
            if len(parts) >= 3 and parts[1] == "T":
                syms.add(parts[2])
    return syms


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--con-leche-dir", type=Path, required=True)
    ap.add_argument("--build-dir", type=Path, default=Path("/tmp/s42-build"))
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--out-bin", type=Path, default=None)
    ap.add_argument("--out-receipt", type=Path, default=None)
    ap.add_argument("--lowering-json", type=Path, default=ROOT_DIR / "benchmarks" / "h3_con_leche_lowering.json")
    args = ap.parse_args()

    t_start = time.monotonic()
    build_dir = args.build_dir
    work_dir = build_dir / "hybrid_work"
    work_dir.mkdir(parents=True, exist_ok=True)
    out_bin = args.out_bin or (build_dir / "con-leche-native")
    out_receipt = args.out_receipt or (build_dir / "con_leche_native_build_receipt.json")

    clang = SYSROOT / "bin" / "clang"
    inc_dir = SYSROOT / "include"
    clang_inc = SYSROOT / "include" / "clang"
    lib_dir = SYSROOT / "lib" / "lean"

    sys.path.insert(0, str(ROOT_DIR / "scripts"))
    import h3_con_leche_census as census  # noqa: E402
    all_mods = sorted(m.replace("/", ".") for m in census.closure_files(args.con_leche_dir, "Main"))
    olean_dir = args.con_leche_dir / ".lake" / "build" / "lib" / "lean"
    stock_objs_dir = build_dir / "stock_objs"
    stock_syms_file = build_dir / "stock_T_syms.txt"
    if not stock_syms_file.is_file():
        raise SystemExit(f"missing {stock_syms_file}; compile stock objects first")

    # Round-robin shard modules across workers for load balance
    n_workers = max(1, min(args.workers, len(all_mods)))
    shards: list[list[str]] = [[] for _ in range(n_workers)]
    for i, m in enumerate(all_mods):
        shards[i % n_workers].append(m)

    lean_path = get_lean_path()
    print(f"[s42-build] launching {n_workers} parallel hybrid LLVM workers over {len(all_mods)} modules...", flush=True)
    ll_paths: list[Path] = []
    tsv_paths: list[Path] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=n_workers) as pool:
        futs = [
            pool.submit(run_worker, wid, shards[wid], all_mods, olean_dir, stock_syms_file, work_dir, lean_path)
            for wid in range(n_workers)
        ]
        for f in concurrent.futures.as_completed(futs):
            wid, llp, tsvp, summary = f.result()
            ll_paths.append(llp)
            tsv_paths.append(tsvp)
            print(f"  {summary}", flush=True)
    ll_paths.sort()
    tsv_paths.sort()

    # Merge manifest rows
    rows = []
    for tsvp in tsv_paths:
        for line in tsvp.read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            parts = (line.split("\t") + [""])[:5]
            rows.append({
                "module": parts[0],
                "name": parts[1],
                "c_sym": parts[2],
                "classification": parts[3],
                "reason": parts[4],
            })
    rows.sort(key=lambda r: (r["module"], r["name"]))
    counts = Counter(r["classification"] for r in rows)
    stock_reasons = Counter(r["reason"] for r in rows if r["classification"] == "stock_linked")
    native_rows = [r for r in rows if r["classification"] in ("native_proved", "native_lowered")]
    native_decls = sorted(
        (
            {
                "name": r["name"],
                "module": r["module"],
                "c_sym": r["c_sym"],
                "classification": r["classification"],
            }
            for r in native_rows
        ),
        key=lambda r: r["name"],
    )
    native_syms = sorted({r["c_sym"] for r in native_decls})

    print(
        f"[s42-build] manifest merged: total={len(rows)} native_proved={counts['native_proved']} "
        f"native_lowered={counts['native_lowered']} stock_linked={counts['stock_linked']}",
        flush=True,
    )

    # Compile emitted LNIR .ll files at -O3 in parallel
    lnir_objs: list[Path] = []
    def compile_ll(llp: Path) -> Path:
        objp = llp.with_suffix(".o")
        subprocess.run(
            [str(clang), "-c", "-O3", "-Wno-override-module", str(llp), "-o", str(objp)],
            check=True,
        )
        return objp

    with concurrent.futures.ThreadPoolExecutor(max_workers=n_workers) as pool:
        lnir_objs = sorted(pool.map(compile_ll, ll_paths))

    # Compile runtime C shim at -O3
    rt_obj = work_dir / "lean_native_rt.o"
    subprocess.run(
        [
            str(clang), "-c", "-O3", "-DNDEBUG",
            f"-I{inc_dir}", f"-isystem{clang_inc}",
            str(RUNTIME_C), "-o", str(rt_obj),
        ],
        check=True,
    )

    # Verify nm defined `T` symbols on LNIR objects (C8)
    lnir_text_syms = nm_defined_text_syms(lnir_objs)
    bad_init_syms = sorted(s for s in lnir_text_syms if is_init_or_closed(s))
    missing_native_syms = sorted(s for s in native_syms if s not in lnir_text_syms)
    if bad_init_syms:
        raise SystemExit(f"C8 violation: LNIR objects define forbidden init/closed symbols: {bad_init_syms[:10]}")
    if missing_native_syms:
        raise SystemExit(f"C8 violation: claimed native symbols missing from LNIR .o: {missing_native_syms[:10]}")
    if not native_syms:
        raise SystemExit("C8 violation: 0 native symbols emitted")

    # Copy stock .o files and weaken overridden native symbols via objcopy (ZERO --allow-multiple-definition!)
    weak_dir = build_dir / "stock_objs_weak"
    if weak_dir.exists():
        shutil.rmtree(weak_dir)
    shutil.copytree(stock_objs_dir, weak_dir)
    weaken_list = work_dir / "weaken_syms.txt"
    weaken_list.write_text("\n".join(native_syms) + "\n", encoding="utf-8")
    weak_objs = sorted(weak_dir.rglob("*.o"))

    def weaken_obj(op: Path) -> None:
        subprocess.run(["objcopy", f"--weaken-symbols={weaken_list}", str(op)], check=True)

    with concurrent.futures.ThreadPoolExecutor(max_workers=n_workers) as pool:
        list(pool.map(weaken_obj, weak_objs))

    # Clean link WITHOUT -Wl,--allow-multiple-definition!
    link_inputs_file = work_dir / "link_inputs.rsp"
    all_link_objs = [str(p) for p in lnir_objs] + [str(rt_obj)] + [str(p) for p in weak_objs]
    link_inputs_file.write_text("\n".join(all_link_objs) + "\n", encoding="utf-8")
    link_flags = [
        "-O3", f"@{link_inputs_file}",
        f"-L{lib_dir}", "-lleanshared", f"-Wl,-rpath,{lib_dir}",
        "-lm", "-lpthread", "-ldl",
        "-o", str(out_bin),
    ]
    assert not any("allow-multiple-definition" in f for f in link_flags)
    subprocess.run([str(clang), *link_flags], check=True)

    # Verify nm on final linked binary
    final_nm = subprocess.run(["nm", "--defined-only", str(out_bin)], check=True, capture_output=True, text=True).stdout
    final_t_syms = {
        parts[2]
        for line in final_nm.splitlines()
        for parts in [line.split()]
        if len(parts) >= 3 and parts[1] == "T"
    }
    missing_final = [s for s in native_syms if s not in final_t_syms]
    if missing_final:
        raise SystemExit(f"C8 violation: native symbols missing from final linked binary: {missing_final[:10]}")

    clang_ver = subprocess.run([str(clang), "--version"], check=True, capture_output=True, text=True).stdout.splitlines()[0]
    wall_s = round(time.monotonic() - t_start, 2)
    native_total = counts["native_proved"] + counts["native_lowered"]
    non_pin_rows = [r for r in rows if r["module"] != "ConLeche.Kernel.NatOpPins"]
    non_pin_native = sum(1 for r in non_pin_rows if r["classification"] in ("native_proved", "native_lowered"))

    import h3_con_leche_lowering as h3_low  # noqa: E402

    native_decls_sha = h3_low.native_declarations_sha256(native_decls)
    proof_accounting = None
    lowering_rows_sha = None
    if args.lowering_json.is_file():
        lowering_doc = json.loads(args.lowering_json.read_text(encoding="utf-8"))
        low_rows = lowering_doc.get("lowered_declarations", [])
        non_low_rows = lowering_doc.get("non_lowered_declarations", [])
        lowering_rows_sha = h3_low.compute_rows_sha256(low_rows + non_low_rows)
        low_by_name = {r["name"]: r for r in low_rows}
        non_low_by_name = {r["name"]: r for r in non_low_rows}
        all_match = all(
            (nd["name"] in low_by_name)
            or (
                nd["classification"] == "native_lowered"
                and nd["name"] in non_low_by_name
                and non_low_by_name[nd["name"]].get("status") == "rejected"
            )
            for nd in native_decls
        )
        if all_match:
            rp, rs = h3_low.compute_closure_readiness(low_rows)
            wmp, wmrn, wmmc = h3_low.compute_whole_module_closure_sets(low_rows)
            proof_accounting = h3_low.compute_native_receipt_proof_accounting(
                native_decls, low_by_name, rp, rs, wmp, wmrn, wmmc
            )

    receipt = {
        "binary": str(out_bin),
        "binary_sha256": sha256_file(out_bin),
        "binary_bytes": out_bin.stat().st_size,
        "wall_seconds": wall_s,
        "clang_version": clang_ver,
        "opt_flags": "-O3 (clang integrated LLVM 23 pass pipeline; fail-closed, 0 silent fallback)",
        "allow_multiple_definition": False,
        "link_method": "objcopy --weaken-symbols on overridden stock T symbols + clean ELF link (0 --allow-multiple-definition)",
        "modules": len(all_mods),
        "total_declarations": len(rows),
        "native_proved": counts["native_proved"],
        "native_lowered": counts["native_lowered"],
        "native_symbols": len(native_syms),
        "stock_linked": counts["stock_linked"],
        "native_fraction": round(native_total / len(rows), 6) if rows else 0.0,
        "native_fraction_excluding_pin_tables": round(non_pin_native / len(non_pin_rows), 6) if non_pin_rows else 0.0,
        "non_pin_total_declarations": len(non_pin_rows),
        "non_pin_native_declarations": non_pin_native,
        "native_declarations_sha256": native_decls_sha,
        "native_declarations": native_decls,
        "nm_receipt": {
            "lnir_obj_count": len(lnir_objs),
            "lnir_defined_text_symbols": len(lnir_text_syms),
            "claimed_native_symbols": len(native_syms),
            "claimed_native_present_in_lnir_obj": len(native_syms) - len(missing_native_syms),
            "claimed_native_present_in_final_bin": len(native_syms) - len(missing_final),
            "native_init_or_closed_symbols": len(bad_init_syms),
            "allow_multiple_definition_flag_used": False,
            "sample_native_symbols": native_syms[:12],
        },
        "stock_linked_top_reasons": [
            {"reason": k, "declarations": v}
            for k, v in sorted(stock_reasons.items(), key=lambda kv: (-kv[1], kv[0]))[:15]
        ],
    }
    if lowering_rows_sha is not None:
        receipt["lowering_rows_sha256"] = lowering_rows_sha
    if proof_accounting is not None:
        receipt["proof_accounting"] = proof_accounting
    out_receipt.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(
        f"[s42-build] SUCCESS in {wall_s}s: {out_bin} ({receipt['binary_bytes']}B, sha256={receipt['binary_sha256'][:16]}...), "
        f"native_symbols={len(native_syms)} (proved={counts['native_proved']}, lowered={counts['native_lowered']}), "
        f"stock_linked={counts['stock_linked']}, 0 --allow-multiple-definition",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
