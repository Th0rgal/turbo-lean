#!/usr/bin/env python3
"""Deterministic matched edit-trace freezer and verifier (Program B, Stage 1).

CLI: freeze (--corpus-dir DIR | --synthetic-unbound) | verify-trace --trace FILE.
Exit codes: 0 valid, 2 malformed, pin drift, dirty checkout, or tamper.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass, field
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from typing import Any

TRACE_SCHEMA = "turbo_lean_agent_trace_v1"
WORKLOAD_ID = "program_b_batteries_matched_v1"
WORKER_LADDER = (1, 4, 8, 16, 32, 64)
ARMS = ("stock_lake", "turbo_isolated", "turbo_shared")
MIN_WAVES, MAX_WAVES = 4, 16
MIN_ROUNDS, MAX_ROUNDS = 5, 1000
EXPECTED_STATUS = {"valid_edit": "verified", "broken_proof": "proof_rejected", "repaired_control": "verified", "pollution_probe": "verified"}
_GROUP_ORDER = {"overlap-A": 0, "overlap-B": 1, "independent": 2, "control-broken": 3, "control-repaired": 4, "control-pollution": 5}
_INDEP = ("Nat", "Fin", "Array", "DList", "AssocList", "Range", "String", "BitVec", "Float", "List")
BASE_VALID_SLOTS: tuple[tuple[str, str], ...] = (
    *((f"Batteries.Data.{s}.Lemmas", "independent") for s in _INDEP),
    *(("Batteries.Data.Vector.Lemmas", "overlap-A"),) * 3,
    *(("Batteries.Data.UnionFind.Lemmas", "overlap-B"),) * 2,
)
BROKEN_MODULE = "Batteries.Data.BinomialHeap.Lemmas"
POLLUTION_MODULE = "Batteries.Data.Range.Lemmas"
PINNED_FILES: dict[str, tuple[str, str]] = {
    "Batteries/Data/Array/Lemmas.lean": ("f9d0d4a714f795512e4fc7894ca93f9771228578", "04106a37ab9abb9aed0e6db5f2ae33af24916fd97e3887673c5c9b599e2d7089"),
    "Batteries/Data/AssocList/Lemmas.lean": ("32ace22fe753706099c2390196f94466421ba24e", "7dcd280e135efe8311dc48f4449f50045e3ac89c705646941ce09312551f732c"),
    "Batteries/Data/BinomialHeap/Lemmas.lean": ("62be32827b292c56c66db28539ba3741d4db40a9", "d6ca698684275bd4bcaf5ebf772e59c26963a025e660ab577f8fbb4f59e2b818"),
    "Batteries/Data/BitVec/Lemmas.lean": ("ba1e87356eb8f26800ddf487185289ce3deabe84", "7c737b45907ddfb3916095be23d1bc7cde1868751f91f9eae7f54bbf242e55e0"),
    "Batteries/Data/DList/Lemmas.lean": ("6868cc741e7ad22176d82405f6379a8af86b0fdf", "56914d4703b7eacba36a8dad816ac6a1810b16a0b313a6bf9c700bfd3afa48e6"),
    "Batteries/Data/Fin/Lemmas.lean": ("b32e7771cbc343aeb2b591c418dfdd5c496e15f0", "ffc206ac6950a9938933d10fde6575e546681f35bb9de133ea12eaa8050cb023"),
    "Batteries/Data/Float/Lemmas.lean": ("10c45ac8ba0a7a97a2f0d757b37edcce48198bde", "46405c929d767146a792219445ef5a19dfa7766795fbd27784fc94f22300a709"),
    "Batteries/Data/List/Lemmas.lean": ("77864f1ce3fc305f0871e7c2f27178432db190a6", "a7ae23a343721211b28b75b0cc1916cb11e6d3273d9084570adfd17847d47dd2"),
    "Batteries/Data/Nat/Lemmas.lean": ("033c66ccd86bec86a178315038a9fd20cf6eace0", "9e65bceebc1a7afba02085dfbff33f7b023441cfe8f4b892b19158c81b418656"),
    "Batteries/Data/Range/Lemmas.lean": ("512684d279937767c1d325f7befada9288602fa0", "f5d144b7a4eda8544593ec36487a1a5e9dab46b81157e3a9ebd0a165e23b3d80"),
    "Batteries/Data/String/Lemmas.lean": ("a26c8a000b8c38abd66e9f826523b71cbb82c2f8", "d1ab20d01bb65a130b12e5b0e58460003bd3f850938002b90af13e7d5de96de4"),
    "Batteries/Data/UnionFind/Lemmas.lean": ("e72cb9ed50462499841e6e7d343c24c228c8ca94", "981a6003264fe0ce45dd0f43ad23455056f75885fd6955c1721903f2132bea95"),
    "Batteries/Data/Vector/Lemmas.lean": ("2fa8b6c2d7bcb73877852e3ca98116217759ddf0", "f48d7fb7a90dbaefbb55e871faf3efa8e7853ea5b78108befc8b21ca4a83d895"),
}

@dataclass(frozen=True)
class CorpusPin:
    name: str = "batteries"
    repo: str = "leanprover-community/batteries"
    rev: str = "66e469188fe07963e5cf666c7d4433f45b8131c5"
    tree_sha: str = "8b834e0208f1bc8eb66f1816519aef3982e7fb8b"
    lean_toolchain: str = "leanprover/lean4:v4.35.0"
    lean_toolchain_blob: str = "a6aff065db2882c535684f8c5bcd4f16e9a23915"
    lean_toolchain_sha256: str = "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c"
    files: dict[str, tuple[str, str]] = field(default_factory=lambda: dict(PINNED_FILES))

PINNED_CORPUS = CorpusPin()

class FormatError(ValueError):
    """Raised on malformed JSON, pin drift, dirty checkout, or trace tamper."""

def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise FormatError(msg)

def _is_int(value: Any) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)

def _sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()

def _strict_eq(left: Any, right: Any) -> bool:
    if type(left) is not type(right):
        return False
    if isinstance(left, dict):
        return left.keys() == right.keys() and all(_strict_eq(left[k], right[k]) for k in left)
    if isinstance(left, list):
        return len(left) == len(right) and all(_strict_eq(a, b) for a, b in zip(left, right))
    return left == right

def canonical_trace_digest(trace: dict[str, Any]) -> str:
    body = {k: v for k, v in trace.items() if k != "trace_sha256"}
    raw = json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return _sha256(raw.encode("utf-8"))

def _no_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for key, val in pairs:
        _req(key not in out, f"duplicate JSON key: {key}")
        out[key] = val
    return out

def load_json_strict(path: Path) -> dict[str, Any]:
    try:
        text = path.read_text(encoding="utf-8")
        data = json.loads(text, object_pairs_hook=_no_dup_keys, parse_constant=lambda t: _req(False, f"non-finite JSON: {t}"))
    except FormatError:
        raise
    except Exception as exc:
        raise FormatError(f"failed to parse {path}: {exc}") from exc
    _req(isinstance(data, dict), f"{path} root must be a JSON object")
    return data

def _git(root: Path, *args: str) -> bytes:
    proc = subprocess.run(["git", "-C", str(root), *args], capture_output=True, check=False)
    _req(proc.returncode == 0, f"git {' '.join(args)} failed in {root}")
    return proc.stdout

def _read_clean_file(root: Path, rel: str) -> bytes:
    cur = root
    for part in Path(rel).parts:
        cur = cur / part
        _req(cur.exists() and not cur.is_symlink(), f"missing or symlinked path: {rel}")
    _req(cur.is_file() and cur.resolve().is_relative_to(root), f"invalid file: {rel}")
    return cur.read_bytes()

def load_verified_corpus(corpus_dir: Path, pin: CorpusPin = PINNED_CORPUS) -> dict[str, bytes]:
    _req(corpus_dir.exists() and corpus_dir.is_dir(), f"missing corpus_dir: {corpus_dir}")
    root = corpus_dir.resolve()
    _req((root / ".git").exists(), f"corpus_dir is not a Git checkout: {corpus_dir}")
    _req(Path(_git(root, "rev-parse", "--show-toplevel").decode().strip()).resolve() == root, "corpus_dir must be repo root")
    for args, expected_val, err in (
        (("rev-parse", "--is-inside-work-tree"), "true", "not a Git worktree"),
        (("rev-parse", "--verify", "HEAD^{commit}"), pin.rev, "corpus commit rev drift"),
        (("rev-parse", "--verify", "HEAD^{tree}"), pin.tree_sha, "corpus root tree drift"),
    ):
        _req(_git(root, *args).decode().strip() == expected_val, err)
    _req(_git(root, "status", "--porcelain") == b"", "corpus checkout is not clean")

    expected = [("lean-toolchain", pin.lean_toolchain_blob, pin.lean_toolchain_sha256), *((r, b, s) for r, (b, s) in sorted(pin.files.items()))]
    verified: dict[str, bytes] = {}
    for rel, exp_blob, exp_sha256 in expected:
        disk_bytes = _read_clean_file(root, rel)
        _req(_git(root, "rev-parse", "--verify", f"HEAD:{rel}").decode().strip() == exp_blob, f"Git blob drift: {rel}")
        _req(disk_bytes == _git(root, "cat-file", "blob", exp_blob), f"disk/blob mismatch: {rel}")
        _req(_sha256(disk_bytes) == exp_sha256, f"file SHA-256 drift: {rel}")
        verified[rel] = disk_bytes
    _req(verified.pop("lean-toolchain").decode("utf-8").strip() == pin.lean_toolchain, "lean-toolchain text drift")
    return verified

def _build_edits(waves: int, base_bytes: dict[str, bytes], pin: CorpusPin, bound: bool) -> list[dict[str, Any]]:
    edits: list[dict[str, Any]] = []
    def _add(wave: int, mod: str, grp: str, role: str, snip: str, pair: int | None = None) -> int:
        slot, rel = len(edits) + 1, mod.replace(".", "/") + ".lean"
        raw_before, raw_patch = base_bytes[rel], snip.encode("utf-8")
        edits.append({
            "slot": slot, "wave": wave, "module": mod, "rel_path": rel, "group": grp,
            "role": role, "expected_status": EXPECTED_STATUS[role], "pair_slot": pair,
            "git_blob_sha1": pin.files[rel][0] if bound else None,
            "before_sha256": _sha256(raw_before), "after_sha256": _sha256(raw_before + raw_patch),
            "patch_sha256": _sha256(raw_patch), "snippet": snip,
        })
        return slot
    for wave in range(waves):
        for idx, (mod, grp) in enumerate(BASE_VALID_SLOTS, start=1):
            _add(wave, mod, grp, "valid_edit", f"\ntheorem _tl_agent_w{wave}_e{idx} : True := trivial\n")
        b_slot = _add(wave, BROKEN_MODULE, "control-broken", "broken_proof", f"\ntheorem _tl_agent_w{wave}_broken : False := by trivial\n")
        _add(wave, BROKEN_MODULE, "control-repaired", "repaired_control", f"\ntheorem _tl_agent_w{wave}_repaired : True := trivial\n", b_slot)
    _add(waves, POLLUTION_MODULE, "control-pollution", "pollution_probe", "\n-- _tl_pollution_probe_clean\n")
    return edits

def build_trace(
    *, waves: int = MIN_WAVES, min_rounds: int = MIN_ROUNDS,
    corpus_dir: Path | None = None, synthetic_unbound: bool = False, pin: CorpusPin = PINNED_CORPUS,
) -> dict[str, Any]:
    _req(_is_int(waves) and MIN_WAVES <= waves <= MAX_WAVES, f"waves must be in [{MIN_WAVES}, {MAX_WAVES}]")
    _req(_is_int(min_rounds) and MIN_ROUNDS <= min_rounds <= MAX_ROUNDS, f"min_rounds must be in [{MIN_ROUNDS}, {MAX_ROUNDS}]")
    _req((corpus_dir is not None) ^ bool(synthetic_unbound), "specify exactly one of corpus_dir or synthetic_unbound")
    bound = corpus_dir is not None
    base_bytes = (
        load_verified_corpus(corpus_dir, pin) if corpus_dir is not None
        else {rel: f"-- synthetic_unbound:{pin.rev}:{rel}\n".encode("utf-8") for rel in sorted(pin.files)}
    )
    edits = _build_edits(waves, base_bytes, pin, bound)
    dispatch = [e["slot"] for e in sorted(edits, key=lambda e: (_GROUP_ORDER[e["group"]], e["wave"], e["slot"]))]
    manifest = "\n".join(f"{rel}:{pin.files[rel][0] if bound else 'synthetic_unbound'}:{_sha256(base_bytes[rel])}" for rel in sorted(base_bytes))
    trace: dict[str, Any] = {
        "schema": TRACE_SCHEMA, "workload_id": WORKLOAD_ID, "frozen_before_run": True,
        "identical_across_arms_and_workers": True, "cold_reset_each_round": True,
        "corpus_bound": bound, "worker_ladder": list(WORKER_LADDER), "arms": list(ARMS),
        "waves": waves, "min_rounds": min_rounds, "edits": edits, "dispatch_order": dispatch,
        "corpus": {
            "name": pin.name, "repo": pin.repo, "rev": pin.rev,
            "tree_sha": pin.tree_sha if bound else None, "lean_toolchain": pin.lean_toolchain,
            "lean_toolchain_sha256": pin.lean_toolchain_sha256 if bound else None,
            "digest_mode": "corpus_files" if bound else "synthetic_unbound",
            "base_tree_sha256": _sha256(manifest.encode("utf-8")),
        },
    }
    trace["trace_sha256"] = canonical_trace_digest(trace)
    return trace

def verify_trace(
    trace: dict[str, Any], *, corpus_dir: Path | None = None,
    allow_synthetic: bool = False, pin: CorpusPin = PINNED_CORPUS,
) -> dict[str, Any]:
    _req(isinstance(trace, dict) and isinstance(trace.get("corpus"), dict), "trace must be a JSON object with corpus")
    mode, waves, min_rounds = trace["corpus"].get("digest_mode"), trace.get("waves"), trace.get("min_rounds")
    _req(_is_int(waves) and MIN_WAVES <= waves <= MAX_WAVES, "invalid trace waves")
    _req(_is_int(min_rounds) and MIN_ROUNDS <= min_rounds <= MAX_ROUNDS, "invalid trace min_rounds")
    if mode == "corpus_files":
        _req(corpus_dir is not None and not allow_synthetic, "corpus_files requires --corpus-dir and forbids --allow-synthetic")
        expected = build_trace(waves=waves, min_rounds=min_rounds, corpus_dir=corpus_dir, pin=pin)
    elif mode == "synthetic_unbound":
        _req(allow_synthetic and corpus_dir is None, "synthetic_unbound requires --allow-synthetic and forbids --corpus-dir")
        expected = build_trace(waves=waves, min_rounds=min_rounds, synthetic_unbound=True, pin=pin)
    else:
        raise FormatError(f"unsupported digest_mode: {mode!r}")
    digest = trace.get("trace_sha256")
    _req(isinstance(digest, str) and digest == canonical_trace_digest(trace), "trace_sha256 mismatch")
    _req(_strict_eq(trace, expected), "trace does not match canonical reconstructed workload")
    return {
        "ok": True, "schema": TRACE_SCHEMA, "workload_id": expected["workload_id"],
        "corpus_bound": expected["corpus_bound"], "digest_mode": mode, "waves": waves, "min_rounds": min_rounds,
        "trace_sha256": expected["trace_sha256"],
        "counts": {role: sum(1 for e in expected["edits"] if e["role"] == role) for role in EXPECTED_STATUS},
    }

def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest="cmd", required=True)
    pf = sub.add_parser("freeze", help="Produce canonical frozen matched edit-trace JSON")
    grp = pf.add_mutually_exclusive_group(required=True)
    grp.add_argument("--corpus-dir", type=Path, default=None)
    grp.add_argument("--synthetic-unbound", action="store_true")
    pf.add_argument("--waves", type=int, default=MIN_WAVES)
    pf.add_argument("--min-rounds", type=int, default=MIN_ROUNDS)
    pf.add_argument("--out", type=Path, default=None)
    pv = sub.add_parser("verify-trace", help="Verify frozen trace via canonical reconstruction")
    pv.add_argument("--trace", type=Path, required=True)
    pv.add_argument("--corpus-dir", type=Path, default=None)
    pv.add_argument("--allow-synthetic", action="store_true")
    args = ap.parse_args(argv)
    try:
        if args.cmd == "freeze":
            payload = build_trace(waves=args.waves, min_rounds=args.min_rounds, corpus_dir=args.corpus_dir, synthetic_unbound=args.synthetic_unbound)
            out = args.out
        else:
            payload = verify_trace(load_json_strict(args.trace), corpus_dir=args.corpus_dir, allow_synthetic=args.allow_synthetic)
            out = None
        text = json.dumps(payload, indent=2, sort_keys=True) + "\n"
        if out is not None:
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_text(text, encoding="utf-8")
        else:
            sys.stdout.write(text)
        return 0
    except FormatError as exc:
        sys.stderr.write(f"format error: {exc}\n")
        return 2

if __name__ == "__main__":
    raise SystemExit(main())
