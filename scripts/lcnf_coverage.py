#!/usr/bin/env python3
"""Horizon H1.0 Generated LCNF Coverage Matrix (`scripts/lcnf_coverage.py`).

Work-graph leaf **H1.0** (*RO*, `roadmap/HORIZONS.md` @ `b59eeef03fa9497bf700806136deeed36498dd71`):
- Outcome: Generated `LCNF` coverage matrix on `Batteries` and C1
- Owns: `scripts/lcnf_coverage.py`
- Needs: –
- Accept: CI job emits JSON (`python3 scripts/lcnf_coverage.py --json`)

Methodology & Honesty Rules:
- Every declaration count emitted by `--json` / `--check` is obtained in that same invocation by
  executing the real Lean 4 LCNF pipeline (`Lean.Compiler.LCNF.toImpure` +
  `builtinPassManager.impurePasses` with `maxHeartbeats := 0`) and invoking
  `LeanNative.IR.ingestLCNFImpureDecl` (which delegates to `RealLCNFBridge.lowerRealLCNFDecl`) on
  each compiled declaration. No number is emitted that this invocation did not measure.
- A corpus this invocation cannot measure is emitted as `measurement_source: "not_measured"` with a
  `reason` and no declaration counts; it never falls back to a stored constant.
- The output carries a `measurement_provenance` block (command, UTC date, revisions).
- From a clean checkout, `--check` / `--json` build `LeanNative.IR.Bridge` and its cone with
  `lake build` (~1 min, needs the pinned toolchain and the `lean-sys` checkout Lake fetches).
- No source-pattern heuristic is ever represented as executed lowering.
- As documented in `roadmap/HORIZONS.md` ("What the review found"), `lowerRealLCNFDecl` lowers a call
  to another local user function (`LetValue.fap`) to an `LNIR` `.call`. Rung **L2** gives both
  semantics a call table (`LEnv.funcs`, `evalCode`'s `FuncTable`) and proves the call case
  (`lowerLocalCall_sound`; the function-environment siblings live in `Proofs/LowerCalls.lean`,
  `lowerRealLCNFDecl_soundF`) for callees with a scalar or tuple
  result. The empty-table `lowerRealLCNFDecl_sound` is vacuous on such declarations (a local call
  evaluates to `unsupportedCall`). H3.1 adds `lowerRealLCNFDecl_sound_rt`, the same theorem
  quantified over every related pair of call tables (`FuncsRel`); the one audited `FuncsRel`
  witness (`funcsRel_empty`) carries the empty source table, under which every local call, self
  calls included, evaluates to `unsupportedCall`. Every lowered declaration with a local call
  therefore stays `lowered_unproved` (self-call-only rows beside the
  `lowered_vacuous_local_call` in-group callers) until a non-empty audited witness or the staged
  whole-module `lowerRealLCNFDecl_soundR` (`Proofs/LowerRec.lean`) lands audited.
- H1.0b: the external `leanprover-community/batteries` library pinned by
  `verification/c2-lake-packages/batteries` (`PINNED_BATTERIES_REV`) is the `external_batteries`
  corpus. With its `lake build Batteries` tree present it is measured live, with a breakdown of
  rejections by lowerer error (`rejection_blockers`), and compared with the committed results.
  Without the tree (CI, offline), `--check` verifies the committed pinned measurement and reports
  the corpus as offline-verified; `TURBO_REQUIRE_EXTERNAL_BATTERIES=1` makes the live run mandatory.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import datetime
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import tomllib
import unittest
from pathlib import Path
from typing import Any

ROOT_DIR = Path(__file__).resolve().parent.parent
PINNED_TOOLCHAIN = "leanprover/lean4:v4.35.0"
PINNED_CON_LECHE_REV = "501589f5680d9599dee1bcef30a420bc8924c490"
# Where a prebuilt, pinned con-leche `.olean` tree may be found. The pin is the
# `verification/con-leche-bridge` one; nothing is fetched or built here.
CON_LECHE_OLEANS_ENV = "TURBO_CON_LECHE_OLEANS"
RESULTS_FILE = ROOT_DIR / "scripts" / "lcnf_coverage_results.json"
RESULT_FIELDS = ("total_declarations", "proved", "lowered_unproved", "rejected", "rejected_not_lowered")
REJECTED_NOT_LOWERED_REASON = "mutual_cycle"
RATCHET_FILE = ROOT_DIR / "benchmarks" / "h1_coverage_ratchet.json"
# The H1.F lock file and its sha-256 pin (`spec_locked` in the ratchet summary). Re-pointed
# with the environment-architecture re-freeze (2026-12-02): the lock is
# `lean/LeanNative/SpecLocked.lean`, whose in-kernel `Expr`-hash gate runs on every
# `lake build`; this file-sha pin is the review-time level of the same Contract V1 lock.
# The retired `scripts/h1_mutant_matrix.py` carried the previous pin on
# `lean/LeanNative/Proofs/H1/SpecLocked.lean`.
SPEC_LOCKED_PATH = "lean/LeanNative/SpecLocked.lean"
SPEC_LOCKED_SHA256 = "72701dec973c5c0cdfbb33db0ebb95190c68cc82672434ef8e3f4f1c2abd2678"
# Floor on `theoremsAudited`, published in the ratchet summary; enforced in-gate by
# `scripts/contract.d/30_axiom_gate.sh` against the live audit JSON.
AUDITED_THEOREM_FLOOR = 904
# Review 074ffbc0 F4: with `scripts/h1_mutant_matrix.py` retired, the `#guard` pins in
# MUTANT_PIN_FILE are the only executable mutant-kill checks until the external matrix
# harness lands, and nothing numeric enforced their count. `--check` publishes the live
# count (`count_mutant_guard_pins`: elaborated commands only; comments, docstrings and
# string literals are stripped first) in the ratchet summary and fails when it drops
# below this floor. The floor is the count measured at the commit that set it (Pins 1-6,
# 15 `#guard` commands) and only moves toward more coverage: a commit that adds pins
# raises it in the same change; retiring a pin lowers it with a recorded reason, like
# the corpus floors below.
MUTANT_PIN_FILE = "lean/LeanNative/Proofs/LowerRefines.lean"
MUTANT_GUARD_PIN_FLOOR = 15
# W2-H1.4 coverage ratchet, enforced by `--check`. The bounds only move toward more proof: a
# commit that proves more lowers `max_lowered_unproved` or raises a `proved_share_floor`
# (proved, total) in the same change. `lowered_unproved` was 4 constructs before L1 deleted
# `lowerPureCode`. `batteries` is the in-toolchain `Init.Data` / `Std.Data` subcorpus;
# `external_batteries` is the pinned external Batteries library (H1.0b).
# H3.2-N1 (big_nat): 29 `batteries` declarations moved from rejected to lowered (1596 -> 1567).
# One is proved; the 28 that call admitted `Nat` operations are covered by
# `lowerRealLCNFDecl_sound_nat`, not by `lowerRealLCNFDecl_sound`, so they count as
# `lowered_unproved` (65 -> 93). The proved floors equal the live counts, so any drop fails.
# H3.1 Slice 5 (Stage 1D gate): `Bool`/wide/boxed-`Prod` records, opaque `String`/`Array`
# signatures, payload-ADT bodies and compiler-synthesised aux declarations now lower as Stage 1D.
# `batteries` moves 106 declarations out of rejected (1567 -> 1461): 21 are proved (113 -> 134)
# and 85 lower without a Stage 1B proof (93 -> 178); `c1` proves 2 more (1097 -> 1099).
# H3.2-A1 (Array shims, erased arguments dropped): `batteries` moves 44 declarations out of
# rejected (1461 -> 1417). Each calls an admitted `Array` operation, covered by
# `lowerRealLCNFDecl_sound_arr` / `_nat_arr`, not by `lowerRealLCNFDecl_sound`, so all 44 count
# as `lowered_unproved` (178 -> 222); the proved floors are unchanged.
# H3.2-A2 (raw `size_t` and allocation Array shims): `batteries` moves 37 more declarations out
# of rejected (1417 -> 1380), all calling an A2 entry covered by `lowerRealLCNFDecl_sound_nat_arr_a2`,
# so they count as `lowered_unproved` (222 -> 259); the proved floors are unchanged.
# H3.2-X Slice 10 (`String` callee shims, exact `mixHash`, private library closure): `batteries`
# moves 2 more declarations out of rejected (1380 -> 1378); they count as `lowered_unproved`
# (259 -> 261); the proved floors are unchanged.
# H3.2-A3 Slice 13a (`Array.propagateMark`/`markLinear`/`toList`/`mk`, `isExclusiveUnsafe`):
# `batteries` moves 1 more declaration out of rejected (1378 -> 1377), calling an A3 entry
# covered by `lowerRealLCNFDecl_sound_nat_arr_a3`, so it counts as `lowered_unproved` (261 -> 262);
# the proved floors are unchanged.
# H3.2-N3 Slice 17 (`Nat` bitwise shims: shiftRight/shiftLeft/land/lor/xor): `batteries` moves 6
# more declarations out of rejected (1377 -> 1371); they call an N3 entry covered by the runtime
# spec lemmas but not by `lowerRealLCNFDecl_sound`, so they count as `lowered_unproved` (262 -> 268);
# the proved floors are unchanged.
# H3.2-BA (Slice 18): 8 `Init.Data.ByteArray`/`Std.Data.ByteSlice` declarations that call the four
# `ByteArray` read shims on a boxed `ByteArray` now lower instead of being rejected (1371 -> 1363
# rejected). They are covered by `lowerRealLCNFDecl_sound_nat_arr_ba`, not `lowerRealLCNFDecl_sound`,
# so they count as `lowered_unproved` (268 -> 276); the proved floors are unchanged.
# H3.2-INT-LOCAL (Slice 19): the signed-scalar gate reads only the declaration's own code and its direct
# callees' signatures, not callee bodies, so one `std_init_data` declaration (1363 -> 1362 rejected)
# and one `c1` declaration (18 -> 17) whose callees only use `Int` internally now lower. They are not
# covered by `lowerRealLCNFDecl_sound` and count as `lowered_unproved` (batteries 276 -> 277,
# c1 99 -> 100 on this branch's re-derived corpus); the proved floors are unchanged.
# H3.2-INT (Slice 20): plain `Int` and its six admitted operations (`Int.ofNat`/`add`/`sub`/`decEq`/
# `decLt`/`decLe`) pass the signed gate, so four `std_init_data` declarations (1362 -> 1358 rejected)
# now lower. They are not covered by `lowerRealLCNFDecl_sound` and count as `lowered_unproved`
# (batteries 277 -> 281); c1 and the proved floors are unchanged.
# H3.2-REPR-NAME (Slice 24): the five `Nat.pow`/`String.ofList`/`USize.repr`/`Name.beq`/`getNumBits`
# shims admit one more `std_init_data` declaration (1363 -> 1362 rejected in the live measurement). It is
# covered by `lowerRealLCNFDecl_sound_rt_rn`, not `lowerRealLCNFDecl_sound`, so it counts as
# `lowered_unproved` (276 -> 277, within the 281 ceiling); the proved floors are unchanged.
# H3.2-CONV-BA-EMPTY (Slice 25): the `UInt8.toNat`/`UInt32.toNat`/`ByteArray.emptyWithCapacity`/
# `ByteArray.empty` shims admit four more `std_init_data` declarations (1362 -> 1358 rejected). They are
# covered by `lowerRealLCNFDecl_sound_rt_cb`, not `lowerRealLCNFDecl_sound`, so they count as
# `lowered_unproved` (277 -> 281, at the 281 ceiling); the proved floors are unchanged.
# H3.2-PANIC (Slice 26, 2026-12-04): the `panicCore` shim admits only a `Nat`/`String` literal default,
# so no `std_init_data` declaration changes (1358 rejected, 281 lowered_unproved; ceiling unchanged).
# H3.2-BA-SIG (Slice 27): a borrowed (`@&`) hosted Stage 1D `ByteArray` parameter that reaches only
# borrowed slots is a boxed `.objPtr`, so one `std_init_data` declaration (`ByteArray.toList`, whose
# `@&bs` reaches only `ByteArray.size`/`get!` and the borrowed `ByteArray.toList.loop` slot) now
# lowers (1358 -> 1357 rejected). It is not covered by `lowerRealLCNFDecl_sound` and counts as
# `lowered_unproved` (281 -> 282, ceiling 281 -> 282); c1, c2 and the proved floors are unchanged.
# H3.2-PROP-SIG (Slice 28): a proposition parameter of a Stage 1D signature (`allowBoxed`) is erased
# (`some false`), including a dependent one, so two `std_init_data` declarations whose only
# inadmissible slot was a proof (`ByteArray.Iterator.curr'`/`next'`, `it.hasNext = true`) now lower
# (1357 -> 1355 rejected). They are not covered by `lowerRealLCNFDecl_sound` and count as
# `lowered_unproved` (282 -> 284, ceiling 282 -> 284); c1, c2 and the proved floors are unchanged.
# H3.2-EXPRDATA (Slice 29): `Lean.Expr.mkData` / `Level.mkData` / `Expr.mkAppData` lower to derived
# runtime shims. No `std_init_data`, c1 or c2 declaration calls them, so every count and the ceiling
# are unchanged (1355 rejected, 284 lowered_unproved); only the bridge source digest moves.
# H3.2-PAP-LIB (Slice 30): `pap` admits copied `leanBody` library targets and zero-erased admitted
# runtime-shim targets (disjoint 3-tier `funId`s, `ByteArray` parameter exclusion across
# `BoxedWrapper`, fail-closed library closure). `std_init_data`, c1 and c2 are unchanged (1355
# rejected, 284 lowered_unproved, ceiling 284); only the bridge source digest moves.
# H3.2-PANIC-DEFAULTS (Slice 31): a `panicCore` default bound at LCNF type `obj` by a full application
# (or a constructor with fields, or a `String` literal) is admitted on the borrowed forwarder, and a
# `cidx = 0` nullary-constructor default is fused to `lean_native_rt_panic_fn_nullary`. One
# `std_init_data` declaration (`panic._at_.Array.eraseIdx!.spec_0._redArg`, default
# `Array.instInhabited._redArg`) now lowers (1355 -> 1354 rejected). It calls a runtime shim, so it
# counts as `lowered_unproved` (284 -> 285, ceiling 284 -> 285); c1, c2 and the proved floors are
# unchanged.
# Slice 32 (Protected-File Batch 1 — `@lean_native_dec_obj` `m_tag ≤ 243` + first-class hosted
# `ByteArray` + cross-type `setTag`): hosted `ByteArray` returns and owned/escaping `ByteArray`
# parameters lower as boxed objects (backed by `@lean_native_dec_obj` delegating `m_tag > 243` via
# `store i32 1` + `@lean_dec_ref_cold`), and cross-type `setTag` clears stale `activeCtor` to `none`.
# Fifteen `std_init_data` declarations now lower (1354 -> 1339 rejected): 2 move to `proved`
# (134 -> 136, floor ratcheted 134 -> 136) and 13 to `lowered_unproved` (285 -> 298, ceiling
# 285 -> 298); c1 and c2 are unchanged.
# Slice 33 (H3.2-BA-STR-PTR, 0 protected files): nine hosted `ByteArray`/`String` shims (five
# direct exported `libleanshared` forwarders, three `lean.h` static-inline shims, and target-split
# `ByteArray.isEmpty`). Two `std_init_data` declarations now lower (1339 -> 1337 rejected) and
# move to `lowered_unproved` (298 -> 300, ceiling 298 -> 300); c1, c2 and proved floors unchanged.
# The `c1` row was re-derived when `test_c1x_scalar_corpus_to_250` retired with
# Tests/C1xCorpus.lean: the corpus's ~2,794 sampled declarations (almost all
# vacuous_local_call) left the bucket, so the denominator moved from (1099, 3699,
# max 2582) to the measurement over the remaining eight frontend batch tests.
# The `c1` row was re-derived again when pass 2 stopped counting self-call-only
# declarations as proved (review 074ffbc0 F1: the depth-indexed-tables lemma behind
# that bucket was retired with the Proofs/H1 stack, and the one audited `FuncsRel`
# witness is empty): one row, the `C1Neg_direct_recursion` fixture, moved to
# lowered_unproved, so (783, 902, max 98) became (782, 902, max 99). The accounting
# tightened; no lowering regressed.
# Re-measured on the rebase (the floors below are the live counts): (788, 905, max 99).
# The local signed-scalar gate (Slice 19) moves one more `c1` declaration out of rejected
# (18 -> 17) on this re-derived corpus too, so max 99 became max 100; the proved floor is
# unchanged.
# The denominator reflects the current lowering (Nat/Array shims, Stage 1D records,
# closures) over the eight frontend batch tests; two declarations sit in a mutual cycle
# the per-declaration audit cannot run (`rejected_not_lowered`), while module-level
# lowering accepts such cycles.
# The `external_batteries` committed counts predate this reclassification: without a
# Batteries tree, `--check` publishes the committed measurement offline, so any rows the
# pass-2 rule would move there surface on the first `TURBO_REQUIRE_EXTERNAL_BATTERIES=1`
# live run, which re-derives the corpus and moves the floors with it.
# The constructor matrix's `Int` row split out of `Type.signed_scalars` after Slice 20: plain
# `Int` passes the signed gate and lowers via the six admitted shims (`intLCNFTable`), covered
# by `lowerRealLCNFDecl_sound_nat_arr_ba_int` rather than the base theorem, so it counts as
# `lowered_unproved` (matrix 1 -> 2); the fixed-width row stays rejected and `min_proved` is
# unchanged.
# Slice 34 (H3.2-SIG-C12, 0 protected files): signature classification under loose bvars (`Array #k`,
# 1-relevant-field generic-ctor unwrapping rejecting bare `.bvar`, `Decidable p` and bare scalar
# slots under binders) + single-ctor `knownFVarCtors` propagation (Rules A/B/C with shifted `.oproj`
# layout indexing and zero-field `lean_box(0)` exclusion). Eighty-four `std_init_data` declarations
# now lower (1337 -> 1253 rejected): 8 move to `proved` (136 -> 144, floor ratcheted 136 -> 144)
# and 76 to `lowered_unproved` (300 -> 376, ceiling 300 -> 376); c1 and c2 are unchanged.
# Slice 35 (H3.2-STR-BASEIO-C12, 0 protected files): 20 extended String/BaseIO/Nat/Array/Expr shims
# (`StrExtRuntime`/`StrExtLowering`), `libClosureMaxSize` 48 -> 96, and Part 3 C1.2 `cases`-arm
# `.oproj` (closed mono types with erased mono universe levels) + loose-bvar saturated `.fap` seeding.
# One additional `std_init_data` declaration now lowers (1253 -> 1252 rejected) and moves to
# `lowered_unproved` (376 -> 377, ceiling 376 -> 377); c1, c2 and proved floors are unchanged.
H1_COVERAGE_RATCHET: dict[str, Any] = {
    "matrix": {"min_proved": 34, "max_lowered_unproved": 2},
    "corpora": {
        "batteries": {
            "source": ("std_init_and_c2", "std_init_data"),
            "proved_share_floor": (144, 1773),
            "max_lowered_unproved": 377,
        },
        "c1": {"source": ("c1_corpus", None), "proved_share_floor": (788, 905), "max_lowered_unproved": 100},
        "c2": {
            "source": ("std_init_and_c2", "c2_lake_packages"),
            "proved_share_floor": (13, 32),
            "max_lowered_unproved": 19,
        },
        "external_batteries": {
            "source": ("external_batteries", None),
            "proved_share_floor": (59, 10658),
            "max_lowered_unproved": 1060,
        },
    },
}
VALID_MATRIX_STATUSES = frozenset({"proved", "lowered_unproved", "rejected"})
CON_LECHE_MODULE_PREFIXES = ("ConLeche.Kernel", "ConLeche.Cached", "ConLeche.Frontend", "ConLeche.Driver")
CON_LECHE_EXCLUDED_MODULES = frozenset({"ConLeche.Kernel.NatOpPins"})
CON_LECHE_EXCLUSION_REASON = (
    "`ConLeche.Kernel.NatOpPins` is excluded because it declares `@[implemented_by]` "
    "pins whose compiled bodies are compiler-generated wrappers rather than the "
    "authored program text; lowering them would measure the wrapper, not the source. "
    "The exclusion is by exact module name and is reported with the module count."
)
# Pinned con-leche revision -> expected module count after CON_LECHE_EXCLUDED_MODULES.
# Obtained at commit 501589f5680d9599dee1bcef30a420bc8924c490 by enumerating all `.lean`
# sources in `git ls-tree -r --name-only 501589f5680d9599dee1bcef30a420bc8924c490` (and
# matching `.olean` outputs of a full `lake build con-leche`) whose module name is
# `ConLeche`, `Main`, or starts with `CON_LECHE_MODULE_PREFIXES`, minus `ConLeche.Kernel.NatOpPins`
# (103 matching modules - 1 excluded = 102).
CON_LECHE_PINNED_MODULE_COUNTS: dict[str, int] = {
    "501589f5680d9599dee1bcef30a420bc8924c490": 102,
}
_LIVE_AUDIT_CACHE: dict[str, dict[str, Any]] = {}
_CON_LECHE_CACHE: dict[str, dict[str, Any]] = {}

# H1.0b: the external `leanprover-community/batteries` corpus, pinned by the nightly C2 Lake
# package `verification/c2-lake-packages/batteries` (PR #502). Nothing is fetched here: the
# live measurement runs on the tree `lake build Batteries` leaves in that package (or on
# `TURBO_BATTERIES_OLEANS`). Without a tree, `--check` verifies the committed pinned
# measurement offline (revision, module count, sums, blocker breakdown) and reports the
# corpus as `offline_verified`; `TURBO_REQUIRE_EXTERNAL_BATTERIES=1` makes the live run
# mandatory (nightly). A present tree at another revision or a partial tree fails closed.
PINNED_BATTERIES_REV = "66e469188fe07963e5cf666c7d4433f45b8131c5"
BATTERIES_REPOSITORY = "https://github.com/leanprover-community/batteries.git"
BATTERIES_PACKAGE_DIR = Path("verification") / "c2-lake-packages" / "batteries"
BATTERIES_OLEANS_ENV = "TURBO_BATTERIES_OLEANS"
REQUIRE_EXTERNAL_BATTERIES_ENV = "TURBO_REQUIRE_EXTERNAL_BATTERIES"
EXTERNAL_BATTERIES = "external_batteries"
# Pinned revision -> number of library modules: `Batteries` plus every `Batteries/**.lean` in
# `git ls-tree -r --name-only 66e469188fe07963e5cf666c7d4433f45b8131c5` (194 + 1; the
# `BatteriesTest` and `scripts` trees are not part of the `Batteries` library).
BATTERIES_PINNED_MODULE_COUNTS: dict[str, int] = {
    "66e469188fe07963e5cf666c7d4433f45b8131c5": 195,
}
EXTERNAL_BATTERIES_SCOPE = (
    "Non-aux compiled LCNF declarations of every module of the external "
    "`leanprover-community/batteries` library (`Batteries` and `Batteries.*`) at the pinned "
    "revision, audited as one group (a call between two Batteries declarations is a local call). "
    "Specializations that the compiler places in a Batteries module (`..._at_...spec_N`) are "
    "that module's declarations and are counted. Rejections are broken down by the lowerer's "
    "first error line with quoted names erased (`rejection_blockers`)."
)
# Most frequent blockers published in `benchmarks/h1_coverage_ratchet.json`; the results file
# keeps the full breakdown.
RATCHET_TOP_BLOCKERS = 10
_BATTERIES_CACHE: dict[str, dict[str, Any]] = {}

TRACKED_BRIDGE_FILES: dict[str, str] = {
    "lean/LeanNative/IR/Bridge.lean": "6e06a6767a74286fb98ad6d673f45424039fe3f2a1d1b02d750becd2c9f96cd7",
    "lean/LeanNative/IR/BoxedWrapper.lean": "09bdb5b179c730730aa2e3c6fe7805d629b2fd13a0659f5ec78e8fece270a24e",
    "lean/LeanNative/IR/RealLCNFBridge.lean": "e3b6edf7dc788649f092c5cc1b1d4251b373a52e3d36a8ad1e783adfcade9996",
    "lean/LeanNative/IR/RealLCNFSemantics.lean": "a5edd639ead2b02f96b9eb265a8099a46a27ec09de17016d0bcf444f657348ba",
    "lean/LeanNative/IR/RealLCNFShared.lean": "0aac362f1e714ac1c69412876f88eb255d2dcb36b5ce1daca0cb6e69029ea6ff",
    "lean/LeanNative/IR/RealLCNFCallSemantics.lean": "0538cd2697b6e9675c82077b792a96cdd5eca18a0875bbd004a8e060209df805",
    "lean/LeanNative/IR/RealLCNFRecSemantics.lean": "7e533f994a32257dc6f06c00cb5769d3e717bdd6fdf274ba60c774bc9c6007a0",
    "lean/LeanNative/Proofs/RealLCNFBridgeProofs.lean": "2a172988dda6e487d39441740ad776caee1dc3fe02a1e31ecb1e548bcf0c1b25",
    "lean/LeanNative/Proofs/LowerCalls.lean": "8f64243493e2145d5622988885c6d213e4b5703f34ecbd0a6345bd932e44fb2f",
    "lean/LeanNative/Proofs/LowerRec.lean": "5363454ab95e9a8e924e368cb9e1fd8d9826e72a5585c23baf88211358cc2ac7",
    "lean/LeanNative/Proofs/LowerRefines.lean": "bbc2c3f6a8aba0fe0e69ecf629d15b0f108e5a0107181e9369d584184ae10338",
    "lean/LeanNative/Proofs/RealLCNFBridge/ArrA2Step.lean": "bd438bcc811555e11971c4a3da909837697e769423923c9533c4d8db20247c06",
    "lean/LeanNative/Proofs/RealLCNFBridge/CallTable.lean": "96ae1e930d1d93e5e26f74683c2625c9099ba9936e7b9eb37181568391d2eadb",
    "lean/LeanNative/Proofs/RealLCNFBridge/CallsF.lean": "401f95de5f83b67eba242e8a45a1a890fe5377ac3df021a3989868d13758aff1",
    "lean/LeanNative/Proofs/RealLCNFBridge/CallsR.lean": "a34eedc4c68b528e435208adfd082febc5ebef9077596a2ae5c81ea26de8948c",
    "lean/LeanNative/Proofs/RealLCNFBridge/ClosureStep.lean": "b6fea984d65037cacdb7a9f9a49b27a6b787bb6cd6fc6f136d0547f54ec5e16c",
    "lean/LeanNative/Proofs/RealLCNFBridge/CtorIntrinsic.lean": "df7693a7c0d0dbc9f52b472b49a676bccbb8928fe36a4977b897ece60cd71876",
    "lean/LeanNative/Proofs/RealLCNFBridge/CtorScalarCall.lean": "8959ff57360bf47e47d729ac180a7c9db39a13527c648f730f5479304a261340",
    "lean/LeanNative/Proofs/RealLCNFBridge/JpTag.lean": "07ee98d3a9ac3d1100732ee519e7e20483812de85e039d44a92571696d747df4",
    "lean/LeanNative/Proofs/RealLCNFBridge/LetValue.lean": "01e70f385b8b64a8db89f4c73974ddc704cd6def0bac74e6af2eb5eb58dedd89",
    "lean/LeanNative/Proofs/RealLCNFBridge/LocalCall.lean": "8e672f7200434b4144d9fd763916e3b8c89aef3c46df1a877e5abe1ab640ced0",
    "lean/LeanNative/Proofs/RealLCNFBridge/RecModule.lean": "8a47247cac8ef8d285cd5706795226a95041e4dbbcc3fb5715d75f57bcedf081",
    "lean/LeanNative/Proofs/RealLCNFBridge/Scalar.lean": "9170330b0108be147579c1f37e416e4616960c1b9076a22fca3b374267f6d967",
    "lean/LeanNative/Proofs/RealLCNFBridge/StateInv.lean": "8bf58dceace88b447a134d4056b161e2930b838fb78d95655a42b60dbccbbc05",
    "lean/LeanNative/Proofs/RealLCNFBridge/StepCases.lean": "e851806a6d1f977512ef98828fa0796e548c6d459059d172cdafd54d1989d891",
    "lean/LeanNative/Proofs/RealLCNFBridge/StepMono.lean": "6ec65cd3a18e4109bef9c725e2121120e80330abc8190a64022816605e94354a",
    "lean/LeanNative/Proofs/RealLCNFBridge/UnaryCast.lean": "54d7db4cadfd202c0a823ba490a5f77d8de8801769bbc8b510b4e3387a1276c6",
    "lean/LeanNative/IR/BridgeHelpers.lean": "687c123e3c79502ea6b61f001b71f29caa12a23a5628888a7b081b242ffcdfb4",
    "lean/LeanNative/IR/BridgeHelpers/DeclIngestAndValidation.lean": "693d1468d100e8eefa0842c9496c0c2a760641df02b1fd972846689deb50ac39",
    "lean/LeanNative/IR/BridgeHelpers/HeapAndConstructors.lean": "c0362630146bcf9f25785ec49d69473bcdebe3c4532c1523b74168495bf54037",
    "lean/LeanNative/IR/BridgeHelpers/LibClosureIngest.lean": "8db5165fad04b2ab9aeceb3a1a7b36c72bc89a5935404312241928cc1d05fe3e",
    "lean/LeanNative/IR/BridgeHelpers/PanicNullaryFusion.lean": "06a8b335b1008a265ba7bdb6a12f57096b1743497f3a0667b4e0b14e02307f9c",
    "lean/LeanNative/IR/BridgeHelpers/PtrEqFusion.lean": "60650ccc938199da5050b5688f3b3ea068b823fc33b6018d214ba808ed377095",
    "lean/LeanNative/IR/BridgeHelpers/RealBridgeCtxAndSlices.lean": "6bbe78baea3039097e66729b5d728d7682f4179d91d28cc3552103cd0804db7e",
    "lean/LeanNative/IR/BridgeHelpers/StateAndIntrinsics.lean": "655f46f8bbf3f39ab486e9728d327aa1aec8c2d039b4dd5ac4637c06f0ca248c",
    "lean/LeanNative/IR/BridgeHelpers/TypesAndSigs.lean": "49b038f0b9a3b5aeb8824bde6f1d5d95fcd2d9414c866d235cea058543b85fc1",
}

LCNF_CONSTRUCTOR_MATRIX_SPEC: tuple[dict[str, str], ...] = (
    # 1. DeclValue (2 constructors)
    {
        "id": "DeclValue.code",
        "category": "DeclValue",
        "construct": "Lean.Compiler.LCNF.DeclValue.code",
        "status": "proved",
        "evidence_file": "lean/LeanNative/Proofs/RealLCNFBridgeProofs.lean",
        "evidence_symbol": "lowerRealLCNFDecl_sound",
        "notes": "Lowered by lowerRealLCNFDecl and proved refines evalRealLCNFDecl when evalRealLCNFDecl succeeds.",
    },
    {
        "id": "DeclValue.extern",
        "category": "DeclValue",
        "construct": "Lean.Compiler.LCNF.DeclValue.extern",
        "status": "rejected",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "Unsupported `@[extern]` declaration",
        "notes": "Fails closed on @[extern] declarations without an LCNF code body.",
    },
    # 2. Code (8 entries covering all constructors + recursive join-point split)
    {
        "id": "Code.let",
        "category": "Code",
        "construct": "Lean.Compiler.LCNF.Code.let",
        "status": "proved",
        "evidence_file": "lean/LeanNative/Proofs/RealLCNFBridgeProofs.lean",
        "evidence_symbol": "lowerImpureStepPure_sound_aux",
        "notes": "Lowered by lowerImpureLetDeclPure and proved sound in RealLCNFBridgeProofs.",
    },
    {
        "id": "Code.jp",
        "category": "Code",
        "construct": "Lean.Compiler.LCNF.Code.jp (non-recursive DAG)",
        "status": "proved",
        "evidence_file": "lean/LeanNative/Proofs/RealLCNFBridgeProofs.lean",
        "evidence_symbol": "lowerImpureStepPure_sound_aux",
        "notes": "Non-recursive join-point declarations are recorded in RealBridgeState.jpDecls and proved sound.",
    },
    {
        "id": "Code.jp.recursive",
        "category": "Code",
        "construct": "Lean.Compiler.LCNF.Code.jp (recursive loop)",
        "status": "rejected",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "unsupported recursive join point",
        "notes": "Recursive join points (hasJmpToPure = true) fail closed until rung L3 adds loop IR.",
    },
    {
        "id": "Code.jmp",
        "category": "Code",
        "construct": "Lean.Compiler.LCNF.Code.jmp",
        "status": "proved",
        "evidence_file": "lean/LeanNative/Proofs/RealLCNFBridgeProofs.lean",
        "evidence_symbol": "lowerImpureStepPure_sound_aux",
        "notes": "Join-point jumps bind parameters via bindJpCallArgsPure and inline the continuation.",
    },
    {
        "id": "Code.cases",
        "category": "Code",
        "construct": "Lean.Compiler.LCNF.Code.cases (Bool / Nat / scalar / enum / Stage-1D ADT)",
        "status": "proved",
        "evidence_file": "lean/LeanNative/Proofs/RealLCNFBridgeProofs.lean",
        "evidence_symbol": "lowerImpureStepPure_sound_aux",
        "notes": "Proved for Bool, scalar tags, multi-constructor enums, and Stage-1D 1/2-field heap ADTs.",
    },
    {
        "id": "Code.return",
        "category": "Code",
        "construct": "Lean.Compiler.LCNF.Code.return",
        "status": "proved",
        "evidence_file": "lean/LeanNative/Proofs/RealLCNFBridgeProofs.lean",
        "evidence_symbol": "lowerRealLCNFDecl_sound",
        "notes": "Returns mapped VarId or active constructor allocation.",
    },
    {
        "id": "Code.unreach",
        "category": "Code",
        "construct": "Lean.Compiler.LCNF.Code.unreach",
        "status": "proved",
        "evidence_file": "lean/LeanNative/Proofs/RealLCNFBridgeProofs.lean",
        "evidence_symbol": "lowerImpureStepPure_sound_aux",
        "notes": "Lowers to LNIRCode.unreachable and vacuously refines evalStep = .error.",
    },
    {
        "id": "Code.fun",
        "category": "Code",
        "construct": "Lean.Compiler.LCNF.Code.fun (local function / closure)",
        "status": "rejected",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "Unsupported local function",
        "notes": "Local function declarations and closures fail closed in RealLCNFBridge.",
    },
    # 3. Alt (3 constructors)
    {
        "id": "Alt.alt",
        "category": "Alt",
        "construct": "Lean.Compiler.LCNF.Alt.alt (.pure phase)",
        "status": "proved",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "orderAltsPure",
        "notes": "Ordered and lowered via lowerImpureStepPure.",
    },
    {
        "id": "Alt.ctorAlt",
        "category": "Alt",
        "construct": "Lean.Compiler.LCNF.Alt.ctorAlt (.impure phase)",
        "status": "proved",
        "evidence_file": "lean/LeanNative/Proofs/RealLCNFBridgeProofs.lean",
        "evidence_symbol": "lowerImpureStepPure_sound_aux",
        "notes": "Impure constructor alternatives lower to tag comparisons and proved ite chains.",
    },
    {
        "id": "Alt.default",
        "category": "Alt",
        "construct": "Lean.Compiler.LCNF.Alt.default",
        "status": "proved",
        "evidence_file": "lean/LeanNative/Proofs/RealLCNFBridgeProofs.lean",
        "evidence_symbol": "lowerImpureStepPure_sound_aux",
        "notes": "Default case alternative lowers as the fallback branch of the ite chain.",
    },
    # 4. LetValue & Code Impure Operations
    {
        "id": "LetValue.lit.num",
        "category": "LetValue",
        "construct": "Lean.Compiler.LCNF.LetValue.lit (.nat / .uint8 / .uint16 / .uint32 / .uint64 / .usize)",
        "status": "proved",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "lowerLitValuePure",
        "notes": "Numeric literals lower to masked constU64 or constBool with proved refinement. H3.2-N1: a `.nat` literal at an object type lowers to the tagged scalar word, or, above maxSmallNat, to one i64 constant per limb and allocCtor leanMPZTag (250) (lowerLetBigNatLit_sound).",
    },
    {
        "id": "LetValue.lit.str",
        "category": "LetValue",
        "construct": "Lean.Compiler.LCNF.LetValue.lit (.str)",
        "status": "proved",
        "evidence_file": "lean/LeanNative/Proofs/RealLCNFBridge/CtorScalarCall.lean",
        "evidence_symbol": "lowerLetStrLit_sound",
        "notes": "H3.2-S1: `let x := \"s\"` lowers in-IR to the UTF-8+NUL byte constants, their tuple and allocCtor strLitTag (249); the source allocates the same object (= Runtime.strLitSem). Covered by lowerRealLCNFDecl_sound; lowerRealLCNFDecl_sound_str lifts it to every runtime table.",
    },
    {
        "id": "LetValue.erased",
        "category": "LetValue",
        "construct": "Lean.Compiler.LCNF.LetValue.erased",
        "status": "proved",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "lowerImpureLetValuePure",
        "notes": "Erased proof/type bindings lower to unit/zero scalar constants when typed as unit/scalar.",
    },
    {
        "id": "LetValue.proj",
        "category": "LetValue",
        "construct": "Lean.Compiler.LCNF.LetValue.proj (.pure phase)",
        "status": "rejected",
        "evidence_file": "lean/LeanNative/IR/BridgeHelpers/DeclIngestAndValidation.lean",
        "evidence_symbol": "no impure LCNF form",
        "notes": "Pure-phase projections are not lowered: rung L1 removed lowerPureCode; a declaration without local impure LCNF fails closed.",
    },
    {
        "id": "LetValue.const",
        "category": "LetValue",
        "construct": "Lean.Compiler.LCNF.LetValue.const (.pure phase)",
        "status": "rejected",
        "evidence_file": "lean/LeanNative/IR/BridgeHelpers/DeclIngestAndValidation.lean",
        "evidence_symbol": "no impure LCNF form",
        "notes": "Pure-phase constant applications are not lowered: rung L1 removed lowerPureCode; a declaration without local impure LCNF fails closed.",
    },
    {
        "id": "LetValue.fvar",
        "category": "LetValue",
        "construct": "Lean.Compiler.LCNF.LetValue.fvar (zero-arg alias)",
        "status": "proved",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "lowerImpureLetValuePure",
        "notes": "Zero-argument fvar aliases copy the mapped variable or active constructor state.",
    },
    {
        "id": "LetValue.fvar.app",
        "category": "LetValue",
        "construct": "Lean.Compiler.LCNF.LetValue.fvar (non-empty args higher-order call)",
        "status": "rejected",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "unsupported higher-order fvar call",
        "notes": "Higher-order closure applications fail closed.",
    },
    {
        "id": "LetValue.ctor",
        "category": "LetValue",
        "construct": "Lean.Compiler.LCNF.LetValue.ctor (Bool / Enum / Prod / Stage-1D 1-2 field heap ADT)",
        "status": "proved",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "lowerRealCtor",
        "notes": "Proved for Bool, enums, flat scalar tuples, and Stage-1D non-recursive heap constructors.",
    },
    {
        "id": "LetValue.ctor.general",
        "category": "LetValue",
        "construct": "Lean.Compiler.LCNF.LetValue.ctor (general recursive/multi-field/scalar-payload ADT)",
        "status": "rejected",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "Unsupported payload-carrying constructor",
        "notes": "General recursive ADTs (>2 fields, mixed scalar/object payloads, or exported heap types) fail closed.",
    },
    {
        "id": "LetValue.fap.intrinsic",
        "category": "LetValue",
        "construct": "Lean.Compiler.LCNF.LetValue.fap (canonical UInt8/16/32/64, USize, Bool, cast, ByteArray/FloatArray slice intrinsics)",
        "status": "proved",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "lowerCanonicalIntrinsicPure?",
        "notes": "Proved in RealLCNFBridgeProofs against RealLCNFSemantics.evalLetValue.",
    },
    {
        "id": "LetValue.fap.local_call",
        "category": "LetValue",
        "construct": "Lean.Compiler.LCNF.LetValue.fap (call to local user declaration in ctx.localCallees)",
        "status": "proved",
        "evidence_file": "lean/LeanNative/Proofs/RealLCNFBridgeProofs.lean",
        "evidence_symbol": "lowerRealLCNFDecl_sound_rt",
        "notes": "Lowered to LNIRExpr.call; proved under every related pair of call tables (lowerLocalCall_sound, lowerRealLCNFDecl_sound_rt; the function-environment siblings are lowerRealLCNFDecl_soundF in Proofs/LowerCalls.lean and the fuel-indexed R-side in Proofs/LowerRec.lean) for callees with scalar, tuple or (H3.1, Stage 1D) heap-pointer results. The per-declaration driver counts every declaration with a local call, self calls included, as lowered_unproved: the one audited FuncsRel witness (funcsRel_empty) sends local calls to unsupportedCall, so corpus rows move to proved only when a non-empty audited witness lands.",
    },
    {
        "id": "LetValue.fap.gf_simd",
        "category": "LetValue",
        "construct": "Lean.Compiler.LCNF.LetValue.fap (GF(2^128) / BabyBear / Goldilocks SIMD intrinsic whitelist)",
        "status": "lowered_unproved",
        "evidence_file": "lean/LeanNative/IR/BridgeHelpers/StateAndIntrinsics.lean",
        "evidence_symbol": "tryLowerGfSimdIntrinsic",
        "notes": "Intercepted in BridgeHelpers before RealLCNFBridge with assurance := .tested; 0 hits across Std/Init+C2, C1, and con-leche.",
    },
    {
        "id": "LetValue.fap.general",
        "category": "LetValue",
        "construct": "Lean.Compiler.LCNF.LetValue.fap (self-tail recursion, mutual recursion, unmodeled external calls)",
        "status": "rejected",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "Unsupported external or non-scalar call",
        "notes": "Non-inlined recursive calls and unmodeled external functions fail closed in the driver (mutual_cycle). Recursion is exercised and value-tested through the fuel-indexed R-side substrate (evalRealLCNFDeclR/evalCodeR, Proofs/LowerRec.lean); whole-module lowering under one shared context is the staged direction recorded there, and the driver does not emit such modules.",
    },
    {
        "id": "LetValue.pap",
        "category": "LetValue",
        "construct": "Lean.Compiler.LCNF.LetValue.pap (partial application closure)",
        "status": "rejected",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "Unsupported partial application",
        "notes": "Partial application closure allocation fails closed.",
    },
    {
        "id": "LetValue.oproj",
        "category": "LetValue",
        "construct": "Lean.Compiler.LCNF.LetValue.oproj (tuple / Stage-1D object field projection)",
        "status": "proved",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "lowerImpureLetValuePure",
        "notes": "Lowers to projTuple or ctorGetObj and is proved sound in RealLCNFBridgeProofs.",
    },
    {
        "id": "LetValue.uproj",
        "category": "LetValue",
        "construct": "Lean.Compiler.LCNF.LetValue.uproj (USize field projection)",
        "status": "proved",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "lowerImpureLetValuePure",
        "notes": "Lowers to projTuple on flat tuples or ctorGetScalar on C1.2 layouts; arbitrary heap uproj fails closed.",
    },
    {
        "id": "LetValue.sproj",
        "category": "LetValue",
        "construct": "Lean.Compiler.LCNF.LetValue.sproj (unboxed scalar field projection)",
        "status": "proved",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "lowerImpureLetValuePure",
        "notes": "Lowers to projTuple on flat scalar tuples or ctorGetScalar on C1.2 layouts; general heap sproj fails closed.",
    },
    {
        "id": "LetValue.box",
        "category": "LetValue",
        "construct": "Lean.Compiler.LCNF.LetValue.box",
        "status": "proved",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "lowerImpureLetValuePure",
        "notes": "Boxes UInt64/USize/enum tags in flat tuples or Stage-1D heap ADT fields.",
    },
    {
        "id": "LetValue.unbox",
        "category": "LetValue",
        "construct": "Lean.Compiler.LCNF.LetValue.unbox",
        "status": "proved",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "lowerImpureLetValuePure",
        "notes": "Unboxes scalar/tagged values with proved width masking.",
    },
    {
        "id": "LetValue.isShared",
        "category": "LetValue",
        "construct": "Lean.Compiler.LCNF.LetValue.isShared (Stage-1D exclusivity check)",
        "status": "proved",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "unintercepted isShared",
        "notes": "Lowers to negated isExclusive on Stage-1D heap pointers; non-Stage-1D isShared fails closed.",
    },
    {
        "id": "LetValue.reset_reuse",
        "category": "LetValue",
        "construct": "Lean.Compiler.LCNF.LetValue.reset / LetValue.reuse",
        "status": "rejected",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "Unsupported heap reset instruction",
        "notes": "Legacy pure/impure reset/reuse outside Stage-1D del/setTag/oset fails closed on heap pointers.",
    },
    {
        "id": "Code.inc",
        "category": "Code",
        "construct": "Lean.Compiler.LCNF.Code.inc",
        "status": "proved",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "lowerRefOpPure",
        "notes": "Emits LNIRCode.incRef on heap/slice pointers and elides on unboxed scalars.",
    },
    {
        "id": "Code.dec",
        "category": "Code",
        "construct": "Lean.Compiler.LCNF.Code.dec",
        "status": "proved",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "lowerRefOpPure",
        "notes": "Emits LNIRCode.decRef on heap/slice pointers and elides on unboxed scalars.",
    },
    {
        "id": "Code.del",
        "category": "Code",
        "construct": "Lean.Compiler.LCNF.Code.del",
        "status": "proved",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "lean_native_del_obj",
        "notes": "Emits lean_native_del_obj in the Stage-1D reset/reuse pattern.",
    },
    {
        "id": "Code.setTag",
        "category": "Code",
        "construct": "Lean.Compiler.LCNF.Code.setTag (constructor tag mutation)",
        "status": "proved",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "lean_native_ctor_set_tag",
        "notes": "Emits lean_native_ctor_set_tag during Stage-1D constructor reuse.",
    },
    {
        "id": "Code.oset",
        "category": "Code",
        "construct": "Lean.Compiler.LCNF.Code.oset (Stage-1D object slot mutation)",
        "status": "proved",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "lean_native_ctor_set",
        "notes": "Emits lean_native_ctor_set on Stage-1D heap objects; fails closed on general heap types.",
    },
    {
        "id": "Code.uset",
        "category": "Code",
        "construct": "Lean.Compiler.LCNF.Code.uset (C1.2 USize slot mutation)",
        "status": "proved",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "lean_native_ctor_set_scalar",
        "notes": "Emits lean_native_ctor_set_scalar on statically known C1.2 layouts; fails closed otherwise.",
    },
    {
        "id": "Code.sset",
        "category": "Code",
        "construct": "Lean.Compiler.LCNF.Code.sset (C1.2 scalar slot mutation)",
        "status": "proved",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "Unsupported scalar field mutation",
        "notes": "Emits lean_native_ctor_set_scalar on statically known C1.2 layouts; fails closed otherwise.",
    },
    # 5. Arg (3 constructors)
    {
        "id": "Arg.fvar",
        "category": "Arg",
        "construct": "Lean.Compiler.LCNF.Arg.fvar",
        "status": "proved",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "lowerRealArg",
        "notes": "Resolves mapped FVarId in RealBridgeState.fvarMap.",
    },
    {
        "id": "Arg.type",
        "category": "Arg",
        "construct": "Lean.Compiler.LCNF.Arg.type",
        "status": "proved",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "collectSliceCallArgsPure",
        "notes": "Erased type arguments are filtered in slice/tuple/local-call lowering; runtime positions fail closed.",
    },
    {
        "id": "Arg.erased",
        "category": "Arg",
        "construct": "Lean.Compiler.LCNF.Arg.erased",
        "status": "proved",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "unsupported erased runtime argument in pure core",
        "notes": "Erased proof/prop arguments are filtered in slice/tuple/local-call lowering; runtime value positions fail closed.",
    },
    # 6. Ground Types & Signatures
    {
        "id": "Type.unsigned_scalars",
        "category": "Type",
        "construct": "UInt8 / UInt16 / UInt32 / UInt64 / USize / Bool / Multi-Ctor Enum / Flat Prod",
        "status": "proved",
        "evidence_file": "lean/LeanNative/IR/RealLCNFBridge.lean",
        "evidence_symbol": "lowerGroundImpureTypeWith",
        "notes": "Proved unboxed scalar, USize, enum tag, and flat tuple lowering.",
    },
    {
        "id": "Type.signed_scalars",
        "category": "Type",
        "construct": "Int8 / Int16 / Int32 / Int64 / ISize",
        "status": "rejected",
        "evidence_file": "lean/LeanNative/IR/BridgeHelpers/TypesAndSigs.lean",
        "evidence_symbol": "declUsesSignedScalarLocally",
        "notes": "Local scan (own code, kernel type/value, direct callee signatures) rejects fixed-width signed integer types fail-closed before lowering.",
    },
    {
        "id": "Type.signed_int",
        "category": "Type",
        "construct": "Int",
        "status": "lowered_unproved",
        "evidence_file": "lean/LeanNative/Runtime/IntLowering.lean",
        "evidence_symbol": "intLCNFTable",
        "notes": "H3.2-INT (Slice 20): plain Int and its six admitted operations lower via the intLCNFTable shims; other Int.* callees stay rejected (intCalleeRejected). Covered by lowerRealLCNFDecl_sound_nat_arr_ba_int, not the base theorem.",
    },
)


# Human-readable scope descriptions for the live-measured corpora. These carry no
# measurement numbers: every count in the emitted JSON comes from the audit run of the
# current invocation (see `build_live_corpora`).
CORPUS_SCOPES: dict[str, str] = {
    "std_init_and_c2": (
        "Non-aux compiled LCNF declarations across in-toolchain Std/Init core data structure "
        "modules (`Init.Data.{Array.Basic,Array.BinSearch,Array.QSort,ByteArray.Basic,BitVec.Basic,UInt.Basic}`, "
        "`Std.Data.{HashMap.Basic,DHashMap.Internal.Raw,TreeMap.Basic,ByteSlice}`) and Tier C2 "
        "multi-module Lake packages (`C2BitwiseScan`, `C2FieldButterfly`, `C2ProtocolMachine`, "
        "`C2CryptoSipHash`); subcorpora `std_init_data` and `c2_lake_packages` split the totals."
    ),
    "c1_corpus": (
        "Non-aux compiled LCNF declarations of the eight blocking Tier C1 3-way run test suites "
        "(`C1_CORPUS_TESTS` in `scripts/run_conformance_suite.py`): generated seed declaration "
        "batches, preamble helper declarations, Stage-1B declarations, and negative fail-closed "
        "boundary declarations. Compiler-generated auxiliary declarations matching "
        "`isCompilerGeneratedAuxDecl` (e.g. `_boxed`, `ctorIdx`, `recOn`, `casesOn`, `noConfusion`) "
        "are excluded while `_closed` constant helpers remain in scope; no `_redArg` or other "
        "auxiliary expansion is performed by this measurement. "
        "Compiled dynamically into a temporary module tree at run time."
    ),
}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


_LEAN_AUDIT_DRIVER_HEAD = r"""
import Lean
import Lean.Compiler.LCNF
import Lean.Compiler.LCNF.Main
import LeanNative.IR.Bridge
import LeanNative.Runtime.NatConvLowering

open Lean Lean.Compiler.LCNF LeanNative.IR

-- One-pass equivalent of `collectCodeLocalCallees localNames c`: the same traversal as
-- `codeHasSelfTailCall` (a `.fap` / `.pap` / `.const` let value names the callee), returning
-- the callee set restricted to `localSet` in one walk instead of one walk per local name
-- (quadratic on the ~10k-declaration external Batteries corpus).
partial def collectLocalCalleesInto (localSet : Std.HashSet Name) (acc : Std.HashSet Name)
    (c : Code .impure) : Std.HashSet Name :=
  match c with
  | .let d k =>
    let acc := match d.value with
      | .fap fn _ _ | .pap fn _ _ | .const fn _ _ _ => if localSet.contains fn then acc.insert fn else acc
      | _ => acc
    collectLocalCalleesInto localSet acc k
  | .fun d k _ | .jp d k => collectLocalCalleesInto localSet (collectLocalCalleesInto localSet acc d.value) k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
    collectLocalCalleesInto localSet acc k
  | .cases cs => cs.alts.foldl (fun a alt => collectLocalCalleesInto localSet a alt.getCode) acc
  | .jmp _ _ | .return _ | .unreach _ => acc

-- H3.2-N1: does the body call an admitted `Nat` operation/conversion (a bridge shim callee)?
-- Such a declaration is covered by `lowerRealLCNFDecl_sound_nat`, not by
-- `lowerRealLCNFDecl_sound`, so this measurement counts it `lowered_unproved`, never `proved`.
partial def callsNatRuntime (c : Code .impure) : Bool :=
  match c with
  | .let d k =>
    (match d.value with
      | .fap fn _ _ | .pap fn _ _ | .const fn _ _ _ => (LeanNative.Runtime.natRuntimeCalleeShim? fn).isSome
      | _ => false) || callsNatRuntime k
  | .fun d k _ | .jp d k => callsNatRuntime d.value || callsNatRuntime k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => callsNatRuntime k
  | .cases cs => cs.alts.any (fun alt => callsNatRuntime alt.getCode)
  | .jmp _ _ | .return _ | .unreach _ => false

-- H3.2-A1: does the body call an admitted `Array` operation (a bridge shim callee)? Covered by
-- `lowerRealLCNFDecl_sound_arr` / `_nat_arr`, not by `lowerRealLCNFDecl_sound`: `lowered_unproved`.
partial def callsArrRuntime (c : Code .impure) : Bool :=
  match c with
  | .let d k =>
    (match d.value with
      | .fap fn _ _ | .pap fn _ _ | .const fn _ _ _ => (LeanNative.Runtime.arrRuntimeCalleeShim? fn).isSome
      | _ => false) || callsArrRuntime k
  | .fun d k _ | .jp d k => callsArrRuntime d.value || callsArrRuntime k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => callsArrRuntime k
  | .cases cs => cs.alts.any (fun alt => callsArrRuntime alt.getCode)
  | .jmp _ _ | .return _ | .unreach _ => false

-- H3.2-BA: does the body call an admitted `ByteArray` read (a bridge shim callee)? Covered by
-- `lowerRealLCNFDecl_sound_nat_arr_ba`, not by `lowerRealLCNFDecl_sound`: `lowered_unproved`.
partial def callsBaRuntime (c : Code .impure) : Bool :=
  match c with
  | .let d k =>
    (match d.value with
      | .fap fn _ _ | .pap fn _ _ | .const fn _ _ _ => (LeanNative.Runtime.baRuntimeCalleeShim? fn).isSome
      | _ => false) || callsBaRuntime k
  | .fun d k _ | .jp d k => callsBaRuntime d.value || callsBaRuntime k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => callsBaRuntime k
  | .cases cs => cs.alts.any (fun alt => callsBaRuntime alt.getCode)
  | .jmp _ _ | .return _ | .unreach _ => false

-- H3.2-INT: does the body call one of the six admitted `Int` operations (a bridge shim callee)?
-- H3.2-REPR-NAME: the five `Nat.pow`/`String.ofList`/`USize.repr`/`Name.beq`/`getNumBits` shims
-- count too: their callers are covered by `lowerRealLCNFDecl_sound_rt_rn`, never `proved`.
-- H3.2-CONV-BA-EMPTY: likewise `UInt8.toNat`/`UInt32.toNat`/`ByteArray.emptyWithCapacity`/
-- `ByteArray.empty` (`lowerRealLCNFDecl_sound_rt_cb`).
-- H3.2-PANIC: likewise `panicCore` (`lowerRealLCNFDecl_sound_rt_panic`).
partial def callsIntRuntime (c : Code .impure) : Bool :=
  match c with
  | .let d k =>
    (match d.value with
      | .fap fn _ _ | .pap fn _ _ | .const fn _ _ _ =>
        (LeanNative.Runtime.intRuntimeCalleeShim? fn).isSome ||
          (LeanNative.Runtime.reprNameRuntimeCalleeShim? fn).isSome ||
          (LeanNative.Runtime.convBaEmptyRuntimeCalleeShim? fn).isSome ||
          (LeanNative.Runtime.panicRuntimeCalleeShim? fn).isSome ||
          (LeanNative.Runtime.baStrRuntimeCalleeShim? fn).isSome ||
          (LeanNative.Runtime.strExtRuntimeCalleeShim? fn).isSome
      | _ => false) || callsIntRuntime k
  | .fun d k _ | .jp d k => callsIntRuntime d.value || callsIntRuntime k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => callsIntRuntime k
  | .cases cs => cs.alts.any (fun alt => callsIntRuntime alt.getCode)
  | .jmp _ _ | .return _ | .unreach _ => false

-- H3.2-C1a: does the body apply a closure or build a partial application (a closure shim callee)?
-- Covered by `lowerRealLCNFDecl_sound_nat_arr_closure`, not by `lowerRealLCNFDecl_sound`. This
-- driver lowers with `allowClosures := false`, so such a body is rejected; the check keeps it
-- out of `proved` should that default ever change.
partial def callsClosureRuntime (c : Code .impure) : Bool :=
  match c with
  | .let d k =>
    (match d.value with
      | .fvar _ args => !args.isEmpty
      | .pap _ _ _ => true
      | _ => false) || callsClosureRuntime k
  | .fun d k _ | .jp d k => callsClosureRuntime d.value || callsClosureRuntime k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => callsClosureRuntime k
  | .cases cs => cs.alts.any (fun alt => callsClosureRuntime alt.getCode)
  | .jmp _ _ | .return _ | .unreach _ => false

-- H3.2-X 10a′/10b: does the body call an admitted `String` operation or `mixHash`?
-- Covered by `lowerRealLCNFDecl_sound_rt_all`, not by `lowerRealLCNFDecl_sound`.
partial def callsStrRuntime (c : Code .impure) : Bool :=
  match c with
  | .let d k =>
    (match d.value with
      | .fap fn _ _ | .pap fn _ _ | .const fn _ _ _ =>
        (LeanNative.Runtime.strSymOfLCNFName? fn).isSome || (LeanNative.Runtime.mixHashCalleeShim? fn).isSome
      | _ => false) || callsStrRuntime k
  | .fun d k _ | .jp d k => callsStrRuntime d.value || callsStrRuntime k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => callsStrRuntime k
  | .cases cs => cs.alts.any (fun alt => callsStrRuntime alt.getCode)
  | .jmp _ _ | .return _ | .unreach _ => false

-- `target` is in a mutual cycle iff it is reachable from its own callees (self-edges are
-- removed before the graph is built). Same search as a list-based walk, but the visited
-- set is a hash set and the frontier an array stack, so one query is O(V + E): the
-- external Batteries corpus has ~10k declarations, where a list-based walk is cubic.
partial def declInMutualCycle (declMap : Std.HashMap Name (List Name)) (target : Name) : Bool :=
  let rec reaches (visited : Std.HashSet Name) (frontier : Array Name) : Bool :=
    match frontier.back? with
    | none => false
    | some cur =>
      let rest := frontier.pop
      if cur == target then true
      else if visited.contains cur then reaches visited rest
      else reaches (visited.insert cur) ((declMap.getD cur []).foldl (·.push ·) rest)
  reaches {} (declMap.getD target []).toArray

def runCoreOnEnv (env : Environment) (x : CoreM α) : IO (Except String α) := do
  let ctx : Core.Context := { fileName := "<audit>", fileMap := default, maxHeartbeats := 0 }
  let st : Core.State := { env := env }
  let res ← (x.run' ctx st).toIO'
  match res with
  | .ok v => return .ok v
  | .error e => return .error (← e.toMessageData.toString)

def toImpureDecls (env : Environment) (decls : Array (Decl .pure)) : IO (Array (Decl .impure)) := do
  let res ← runCoreOnEnv env (CompilerM.run (phase := .mono) do
    let decls ← decls.mapM (fun d => d.internalize)
    let mut impDecls : Array (Decl .impure) ← toImpure.run decls
    for p in builtinPassManager.impurePasses do
      if h : p.phase.toPurity = .impure ∧ p.phaseOut.toPurity = .impure then
        let declsCast : Array (Decl p.phase.toPurity) := h.1.symm ▸ impDecls
        let next ← (withPhase .impure (p.run declsCast) : CompilerM _)
        impDecls := h.2 ▸ next
    return impDecls)
  match res with
  | .ok d => return d
  | .error e => throw (IO.userError s!"module toImpure conversion failed: {e}")

unsafe def auditMods (env : Environment) (mods : Array Name) (emitReasons : Bool := false) :
    IO (Nat × Nat × Nat × Nat × Nat) := do
  -- Fail closed: a module that cannot be converted to impure IR must fail the
  -- audit loudly, never contribute a silent zero, and a module missing from
  -- the imported environment must be named. The declaration set of this
  -- auditMods group (the std, C2, and C1 module groups are audited by separate
  -- auditMods calls, not one combined group) drives the local-callee
  -- classification, the call graph, and the bridge context, so a call to a
  -- user function declared in the same group is classified exactly like a
  -- same-module call (a vacuous local call), matching the eval
  -- `unsupportedCall` vacuity of `lowerRealLCNFDecl_sound` instead of being
  -- rejected or counted proved. With `emitReasons`, every rejection also prints
  -- one `AUDIT_REJECT:` line (`mutual_cycle`, or `lowerer:` + the first error line).
  let mut corpusDecls : Array (Name × Decl .impure) := #[]
  for modName in mods do
    let some modIdx := env.getModuleIdx? modName
      | throw (IO.userError s!"audit module `{modName}` not found in the imported environment")
    let mdecls := monoExt.getModuleEntries env modIdx
    let impDecls ← toImpureDecls env mdecls
    let impNonAux := impDecls.filter (fun d => !isCompilerGeneratedAuxDecl env d.name)
    for d in impNonAux do
      corpusDecls := corpusDecls.push (modName, d)
  let corpusNames := corpusDecls.map (·.2.name)
  let mut localSet : Std.HashSet Name := {}
  for n in corpusNames do localSet := localSet.insert n
  let mut callGraph : Std.HashMap Name (List Name) := {}
  for (_, d) in corpusDecls do
    if let .code c := d.value then
      callGraph := callGraph.insert d.name
        ((collectLocalCalleesInto localSet {} c).toList.filter (· != d.name))
  let mut tot := 0; let mut prv := 0; let mut unp := 0; let mut rej := 0; let mut cyc := 0
  -- Pass 1: lower every declaration; a lowered declaration with no local call is proved by the
  -- audited empty-table theorem, one with any local call (self calls included) goes to pass 2.
  let mut callers : Array Name := #[]
  for (_, d) in corpusDecls do
    tot := tot + 1
    if declInMutualCycle callGraph d.name then
      rej := rej + 1
      cyc := cyc + 1
      if emitReasons then IO.println "AUDIT_REJECT:mutual_cycle"
    else
      -- The bridge consults `localDeclNames` only through `RealBridgeCtx.findLocalCallee?`,
      -- which is queried at the `.fap` sites of this declaration's own body (and the bridge
      -- adds the declaration's own name). Passing the declaration's in-group callees is
      -- therefore the same lookup table as passing the whole group, without the bridge's
      -- per-declaration O(|group|^2) context build (~7 s per declaration on Batteries).
      let localCallees := (callGraph.getD d.name []).toArray
      let r ← runCoreOnEnv env (ingestLCNFImpureDecl d localCallees .x86_64 true)
      match r with
      | .ok _ =>
        -- The call test is the full traversal (`collectLocalCalleesInto`, no self-edge
        -- filter): it descends `.fun` and every RC/mutation continuation and counts
        -- `.pap`/`.const` references beside `.fap`, so a declaration whose run can take a
        -- local call never counts `proved` because of a walk gap (review F1, part 3).
        let hasCall := match d.value with
          | .code c => !(collectLocalCalleesInto localSet {} c).isEmpty
          | .extern _ => false
        let usesNat := match d.value with | .code c => callsNatRuntime c || callsArrRuntime c || callsBaRuntime c || callsIntRuntime c || callsClosureRuntime c || callsStrRuntime c | .extern _ => false
        if hasCall then callers := callers.push d.name
        else if usesNat then unp := unp + 1 else prv := prv + 1
      | .error e =>
        rej := rej + 1
        if emitReasons then
          let firstLine := (e.splitOn "\n").headD ""
          IO.println s!"AUDIT_REJECT:lowerer:{firstLine}"
  -- Pass 2: every lowered declaration with a local call stays `lowered_unproved`, self calls
  -- included. `lowerRealLCNFDecl_sound_rt` quantifies over related call-table pairs
  -- (`FuncsRel`), but the one audited witness (`funcsRel_empty`) carries the empty source
  -- table, which sends every local call to `unsupportedCall`, so no audited theorem covers a
  -- run that takes the call; the depth-indexed-tables lemma lives in
  -- `Proofs/RealLCNFBridge/RecModule.lean` for the library-closure proofs, but it is not an
  -- audited witness for these rows: this driver lowers each declaration under its own context,
  -- not as one shared-context module. These rows move back to
  -- `proved` only when a non-empty audited witness (the staged whole-module
  -- `lowerRealLCNFDecl_soundR` in `Proofs/LowerRec.lean`) lands.
  unp := unp + callers.size
  return (tot, prv, unp, rej, cyc)
"""

_LEAN_AUDIT_DRIVER_SRC = _LEAN_AUDIT_DRIVER_HEAD + r"""
unsafe def main (args : List String) : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot) (args.map System.FilePath.mk)
  let stdMods : Array Name := #[
    `Init.Data.Array.Basic, `Init.Data.Array.BinSearch, `Init.Data.Array.QSort,
    `Init.Data.ByteArray.Basic, `Init.Data.BitVec.Basic, `Init.Data.UInt.Basic,
    `Std.Data.HashMap.Basic, `Std.Data.DHashMap.Internal.Raw, `Std.Data.TreeMap.Basic, `Std.Data.ByteSlice
  ]
  let c2Mods : Array Name := #[
    `C2BitwiseScan.Swar, `C2BitwiseScan.Scan, `C2BitwiseScan,
    `C2FieldButterfly.Field, `C2FieldButterfly.Butterfly, `C2FieldButterfly,
    `C2ProtocolMachine.Types, `C2ProtocolMachine.Transition, `C2ProtocolMachine,
    `C2CryptoSipHash.SipRound, `C2CryptoSipHash.Mac, `C2CryptoSipHash
  ]
  let c1Mods : Array Name := #[
    @@C1_BATCH_MODS@@
    `C1Batch_stage1b,
    `C1Neg_closure_app, `C1Neg_direct_recursion, `C1Neg_mutual_recursion,
    `C1Neg_closure_param, `C1Neg_heap_adt, `C1Neg_string_lit,
    `C1Neg_unmodeled_extern_log2, `C1Neg_user_extern_decl,
    `C1Neg_signed_int8_param, `C1Neg_signed_int64_internal,
    `C1Neg_signed_int64_transitive, `C1Neg_single_ctor_enum
  ]
  let env ← importModules ((stdMods ++ c2Mods ++ c1Mods).map (fun m => { module := m })) {} (loadExts := true)
  let (st, sp, su, sr, sc) ← auditMods env stdMods
  let (c2t, c2p, c2u, c2r, c2c) ← auditMods env c2Mods
  let (c1t, c1p, c1u, c1r, c1c) ← auditMods env c1Mods
  IO.println s!"AUDIT_RESULT:{st},{sp},{su},{sr},{sc};{c2t},{c2p},{c2u},{c2r},{c2c};{c1t},{c1p},{c1u},{c1r},{c1c}"
"""


def _lean_audit_driver_src(batch_count: int) -> str:
    """The full audit driver, auditing every captured `batch_0..batch_{N-1}` C1 module."""
    if batch_count <= 0:
        raise RuntimeError("live C1 audit captured no fuzz batches")
    mods = "".join(f"`batch_{i}, " for i in range(batch_count))
    return _LEAN_AUDIT_DRIVER_SRC.replace("@@C1_BATCH_MODS@@", mods)


def _lean_audit_driver_for_modules(modules: list[str], emit_reasons: bool = False) -> str:
    """The same audit driver, restricted to an explicitly named module set."""
    names = ",\n    ".join(f"`{m}" for m in modules)
    reasons = " (emitReasons := true)" if emit_reasons else ""
    return _LEAN_AUDIT_DRIVER_HEAD + f"""
unsafe def main (args : List String) : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot) (args.map System.FilePath.mk)
  let mods : Array Name := #[
    {names}
  ]
  let env ← importModules (mods.map (fun m => {{ module := m }})) {{}} (loadExts := true)
  let (t, p, u, r, c) ← auditMods env mods{reasons}
  IO.println s!"AUDIT_RESULT:{{t}},{{p}},{{u}},{{r}},{{c}}"
"""


def _lean_env() -> dict[str, str]:
    env = dict(os.environ)
    extra_bins = [
        str(Path.home() / ".elan" / "bin"),
        "/var/lib/sandboxed-node/.elan/bin",
        "/var/lib/sandboxed-node/.cargo/bin",
    ]
    env["PATH"] = ":".join(extra_bins + [env.get("PATH", "")])
    return env


def _parse_audit_result_groups(
    stdout: str, stderr: str, expected_groups: int
) -> list[tuple[int, int, int, int, int]]:
    """Parse `AUDIT_RESULT:` output fail-closed, raising RuntimeError on missing/malformed output."""
    raw_lines = [ln.strip() for ln in stdout.splitlines() if ln.strip().startswith("AUDIT_RESULT:")]
    if not raw_lines:
        raise RuntimeError(
            f"Lean audit driver emitted no AUDIT_RESULT:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
        )
    payload = raw_lines[-1].split(":", 1)[1]
    parts = payload.split(";")
    if len(parts) != expected_groups:
        raise RuntimeError(
            f"Lean audit driver emitted malformed AUDIT_RESULT "
            f"(expected {expected_groups} group(s), got {len(parts)} in {payload!r}):\n"
            f"STDOUT:\n{stdout}\nSTDERR:\n{stderr}"
        )
    parsed: list[tuple[int, int, int, int, int]] = []
    for part in parts:
        fields = part.split(",")
        if len(fields) != 5:
            raise RuntimeError(
                f"Lean audit driver emitted malformed AUDIT_RESULT group {part!r}:\n"
                f"STDOUT:\n{stdout}\nSTDERR:\n{stderr}"
            )
        try:
            parsed.append(tuple(int(x) for x in fields))  # type: ignore[arg-type]
        except ValueError as exc:
            raise RuntimeError(
                f"Lean audit driver emitted non-integer AUDIT_RESULT group {part!r}: {exc}\n"
                f"STDOUT:\n{stdout}\nSTDERR:\n{stderr}"
            ) from exc
    return parsed


def _run_audit_driver(root_dir: Path, driver_src: str, lib_dirs: list[str]) -> tuple[int, int, int, int, int]:
    """Run one audit driver against `lib_dirs`; return (total, proved, unproved, rejected, rejected_not_lowered)."""
    return _run_audit_driver_with_output(root_dir, driver_src, lib_dirs)[0]


def _run_audit_driver_with_output(
    root_dir: Path, driver_src: str, lib_dirs: list[str]
) -> tuple[tuple[int, int, int, int, int], str]:
    """`_run_audit_driver`, also returning the driver's stdout (for `AUDIT_REJECT:` lines)."""
    lean_dir = root_dir / "lean"
    env = _lean_env()
    with tempfile.TemporaryDirectory(prefix="lcnf-audit-driver-") as tmp:
        driver_path = Path(tmp) / "AuditDriver.lean"
        driver_path.write_text(driver_src, encoding="utf-8")
        proc = subprocess.run(
            ["lake", "env", "lean", "--run", str(driver_path), *lib_dirs],
            cwd=str(lean_dir),
            env=env,
            capture_output=True,
            text=True,
        )
    if proc.returncode != 0:
        raise RuntimeError(f"Lean audit driver failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")
    return _parse_audit_result_groups(proc.stdout, proc.stderr, expected_groups=1)[0], proc.stdout


def measure_fixture_corpus(root_dir: Path, lean_body: str, mod_name: str = "FixtureCorpus") -> dict[str, Any]:
    """Compile a small Lean fixture module and measure it live with the real lowerer."""
    lean_dir = root_dir / "lean"
    _ensure_lean_build(root_dir)
    env = _lean_env()
    with tempfile.TemporaryDirectory(prefix="lcnf-fixture-") as tmp:
        root = Path(tmp)
        lf = root / f"{mod_name}.lean"
        lf.write_text(f"namespace {mod_name}\n{lean_body}\nend {mod_name}\n", encoding="utf-8")
        subprocess.run(
            ["lean", f"--root={root}", "-o", str(root / f"{mod_name}.olean"), str(lf)],
            cwd=str(lean_dir),
            env=env,
            check=True,
            capture_output=True,
            text=True,
        )
        tot, prv, unp, rej, cyc = _run_audit_driver(
            root_dir, _lean_audit_driver_for_modules([mod_name]), [str(root)]
        )
    return {
        "total_declarations": tot,
        "proved": prv,
        "lowered_unproved": unp,
        "rejected": rej,
        "rejected_not_lowered": cyc,
        "rejected_not_lowered_reason": REJECTED_NOT_LOWERED_REASON,
    }


def _ensure_lean_build(root_dir: Path) -> None:
    """Build the Lean library the audit driver imports, if it is not built yet.

    `--check` / `--json` must work from a clean checkout, so the one target the driver
    imports (`LeanNative.IR.Bridge`, and its cone) is built here when its `.olean` is
    missing. A warm tree is left untouched.
    """
    lean_dir = root_dir / "lean"
    bridge_olean = lean_dir / ".lake" / "build" / "lib" / "lean" / "LeanNative" / "IR" / "Bridge.olean"
    if bridge_olean.is_file():
        return
    proc = subprocess.run(
        ["lake", "build", "LeanNative.IR.Bridge"],
        cwd=str(lean_dir),
        env=_lean_env(),
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"`lake build LeanNative.IR.Bridge` failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )


def execute_live_lean_audit(root_dir: Path = ROOT_DIR) -> dict[str, Any]:
    cache_key = str(root_dir.resolve())
    if cache_key in _LIVE_AUDIT_CACHE:
        return _LIVE_AUDIT_CACHE[cache_key]

    lean_dir = root_dir / "lean"
    if not (lean_dir / "lakefile.lean").is_file() or not (root_dir / "scripts" / "test_scalar_frontend.py").is_file():
        return {"executed": False, "reason": "missing_lean_workspace"}
    _ensure_lean_build(root_dir)

    env = _lean_env()

    sys.path.insert(0, str(root_dir / "scripts"))
    import fuzz_lcnf_conformance as fuzzer  # type: ignore
    import test_scalar_frontend as tsf  # type: ignore

    with tempfile.TemporaryDirectory(prefix="lcnf-live-audit-") as tmp:
        tmp_path = Path(tmp)
        c1_dir = tmp_path / "c1_mods"
        c1_dir.mkdir(parents=True, exist_ok=True)
        # The executed-capture list: seven of the eight C1_CORPUS_TESTS batches
        # (scripts/run_conformance_suite.py). The eighth,
        # test_stage1b_narrow_abi_usize_bool_enums_joinpoints_and_divmod_zero, drives the
        # engines directly and never calls run_three_way_batch, so the capture stubs below
        # cannot execute it; its module enters the c1 corpus through the C1Batch_stage1b.lean
        # source slice further down. Seven names here is not a coverage gap: all eight
        # batches are measured.
        batch_methods = (
            "test_small_width_comparisons",
            "test_narrow_wrapping_arithmetic_shifts_and_div_zero",
            "test_join_point_param_swap_and_nested_helper_inlining",
            "test_chained_boolean_join_points_and_tuple_helpers",
            "test_unsigned_casts_and_input_dependent_boolean_branches",
            "test_c1_bitwise_rotations_clmul_swar_and_diamond_merges",
            "test_c1_multi_enum_state_machine_and_crc_polynomial_fold",
        )
        captured_batches: list[list[dict[str, Any]]] = []
        orig_probe = fuzzer.probe_engines
        orig_run = fuzzer.run_three_way_batch
        try:
            fuzzer.probe_engines = lambda *a, **kw: {"stock_lean_c": True, "lnir_eval": True, "c_abi_llvm": True}

            def _capture_batch(programs: list[dict[str, Any]], *_a: Any, **_kw: Any) -> dict[str, Any]:
                captured_batches.append(programs)
                return {
                    "executed_count": len(programs),
                    "mismatches": [],
                    "receipts": {
                        "sanitizers": {"asan": False, "ubsan": False, "ubsan_scope": "disabled"},
                        "llvm_ir_sha256": "0",
                        "compiled_llvm_ir_sha256": "0",
                    },
                }

            fuzzer.run_three_way_batch = _capture_batch
            tc = tsf.ScalarFrontend("test_small_width_comparisons")
            with open(os.devnull, "w", encoding="utf-8") as devnull:
                old_stdout = sys.stdout
                sys.stdout = devnull
                try:
                    for mname in batch_methods:
                        getattr(tc, mname)()
                finally:
                    sys.stdout = old_stdout
        finally:
            fuzzer.probe_engines = orig_probe
            fuzzer.run_three_way_batch = orig_run

        for b_idx, progs in enumerate(captured_batches):
            mod_name = f"batch_{b_idx}"
            lines = [f"namespace {mod_name}"]
            seen_pre: list[str] = []
            for p in progs:
                pre = p.get("preamble", "")
                if pre and pre not in seen_pre:
                    seen_pre.append(pre)
                    lines.append(pre)
            for p in progs:
                fn_name = f"fuzz_seed_{p['seed']}"
                expr = fuzzer.tree_to_lean_expr(p["tree"])
                lines.append(f"@[export {mod_name}_{fn_name}]")
                lines.append(f"def {fn_name} (x0 : UInt64) : UInt64 := {expr}")
            lines.append(f"end {mod_name}\n")
            (c1_dir / f"{mod_name}.lean").write_text("\n".join(lines), encoding="utf-8")

        s1b_src = Path(tsf.__file__).read_text(encoding="utf-8")
        s1b_body = s1b_src.split('lean_src = """inductive Mode where', 1)[1].split('"""', 1)[0]
        (c1_dir / "C1Batch_stage1b.lean").write_text(
            "namespace C1Batch_stage1b\ninductive Mode where" + s1b_body + "\nend C1Batch_stage1b\n",
            encoding="utf-8",
        )
        neg_snippets = {
            "closure_app": "def hoApply (f : UInt64 → UInt64) : UInt64 := f 1\ndef bad_clos_app (x : UInt64) : UInt64 := hoApply (· + x)\n",
            "direct_recursion": "partial def bad_rec (x : UInt64) : UInt64 := if x == 0 then 0 else bad_rec (x - 1)\n",
            "mutual_recursion": "mutual\npartial def ping (x : UInt64) : UInt64 := if x == 0 then 1 else pong (x - 1)\npartial def pong (x : UInt64) : UInt64 := if x == 0 then 2 else ping (x - 1)\nend\n",
            "closure_param": "def bad_clos (f : UInt64 → UInt64) (x : UInt64) : UInt64 := f x\n",
            "heap_adt": "inductive Boxed where | mk (x : UInt64) (s : String)\ndef bad_adt (b : Boxed) : UInt64 := match b with | .mk x _ => x\n",
            "string_lit": 'def bad_str (x : UInt64) : String := if x == 0 then "zero" else "nonzero"\n',
            "unmodeled_extern_log2": "@[export bad_log2]\ndef bad_log2 (x : UInt64) : UInt64 := x.log2\n",
            "user_extern_decl": '@[extern "c_magic"] opaque magic_ext : UInt64 → UInt64\n@[export call_magic]\ndef call_magic (x : UInt64) : UInt64 := magic_ext x\n',
            "signed_int8_param": "@[export bad_i8]\ndef bad_i8 (x : Int8) : Int8 := x + 1\n",
            "signed_int64_internal": "@[export bad_i64_inner]\ndef bad_i64_inner (x : UInt64) : UInt64 := (Int64.ofBitVec x.toBitVec / (-1 : Int64)).toBitVec.toNat.toUInt64\n",
            "signed_int64_transitive": "def sInner (x : UInt64) : UInt64 := (Int64.ofBitVec x.toBitVec / (-1 : Int64)).toBitVec.toNat.toUInt64\n@[export s_outer]\ndef sOuter (x : UInt64) : UInt64 := sInner x + 1\n",
            "single_ctor_enum": "inductive Solo where | only\n@[export bad_solo]\ndef bad_solo (s : Solo) : UInt8 := match s with | .only => 1\n",
        }
        for name, src in neg_snippets.items():
            mod_name = f"C1Neg_{name}"
            (c1_dir / f"{mod_name}.lean").write_text(
                f"namespace {mod_name}\n{src}\nend {mod_name}\n",
                encoding="utf-8",
            )

        lean_files = sorted(c1_dir.glob("*.lean"))

        def _compile_one(lf: Path) -> None:
            subprocess.run(
                ["lean", f"--root={c1_dir}", "-o", str(lf.with_suffix(".olean")), str(lf)],
                cwd=str(lean_dir),
                env=env,
                check=True,
                capture_output=True,
                text=True,
            )

        with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
            list(pool.map(_compile_one, lean_files))

        driver_path = tmp_path / "AuditDriver.lean"
        driver_path.write_text(_lean_audit_driver_src(len(captured_batches)), encoding="utf-8")

        c2_pkgs = ["C2BitwiseScan", "C2FieldButterfly", "C2ProtocolMachine", "C2CryptoSipHash"]
        c2_lib_dirs: list[str] = []
        for pkg in c2_pkgs:
            pkg_dir = root_dir / "verification" / "c2-lake-packages" / pkg
            lib_dir = pkg_dir / ".lake" / "build" / "lib" / "lean"
            if not lib_dir.is_dir():
                manifest = pkg_dir / "lake-manifest.json"
                had_manifest = manifest.exists()
                subprocess.run(["lake", "build"], cwd=str(pkg_dir), env=env, check=True, capture_output=True, text=True)
                if not had_manifest and manifest.exists():
                    manifest.unlink()
            c2_lib_dirs.append(str(lib_dir))

        proc = subprocess.run(
            ["lake", "env", "lean", "--run", str(driver_path), *c2_lib_dirs, str(c1_dir)],
            cwd=str(lean_dir),
            env=env,
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"Lean audit driver failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")
        (st, sp, su, sr, sc), (c2t, c2p, c2u, c2r, c2c), (c1t, c1p, c1u, c1r, c1c) = (
            _parse_audit_result_groups(proc.stdout, proc.stderr, expected_groups=3)
        )

    result = {
        "executed": True,
        "toolchain": PINNED_TOOLCHAIN,
        "std_init_and_c2": {
            "total_declarations": st + c2t,
            "proved": sp + c2p,
            "lowered_unproved": su + c2u,
            "rejected": sr + c2r,
            "rejected_not_lowered": sc + c2c,
            "rejected_not_lowered_reason": REJECTED_NOT_LOWERED_REASON,
            "subcorpora": {
                "std_init_data": {
                    "total_declarations": st,
                    "proved": sp,
                    "lowered_unproved": su,
                    "rejected": sr,
                    "rejected_not_lowered": sc,
                    "rejected_not_lowered_reason": REJECTED_NOT_LOWERED_REASON,
                },
                "c2_lake_packages": {
                    "total_declarations": c2t,
                    "proved": c2p,
                    "lowered_unproved": c2u,
                    "rejected": c2r,
                    "rejected_not_lowered": c2c,
                    "rejected_not_lowered_reason": REJECTED_NOT_LOWERED_REASON,
                },
            },
        },
        "c1_corpus": {
            "total_declarations": c1t,
            "proved": c1p,
            "lowered_unproved": c1u,
            "rejected": c1r,
            "rejected_not_lowered": c1c,
            "rejected_not_lowered_reason": REJECTED_NOT_LOWERED_REASON,
        },
    }
    _LIVE_AUDIT_CACHE[cache_key] = result
    return result


def _utc_now() -> str:
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _git_head(root_dir: Path) -> str:
    try:
        return subprocess.run(
            ["git", "rev-parse", "HEAD"],
            cwd=str(root_dir),
            capture_output=True,
            text=True,
            timeout=30,
            check=True,
        ).stdout.strip()
    except Exception:
        return "unknown"


def _con_leche_olean_root(root_dir: Path = ROOT_DIR) -> Path | None:
    """Where a prebuilt pinned con-leche `.olean` tree is, if there is one.

    `TURBO_CON_LECHE_OLEANS` wins. Otherwise the tree that `lake build` of
    `verification/con-leche-bridge` leaves behind is used when present.
    """
    raw = os.environ.get(CON_LECHE_OLEANS_ENV, "").strip()
    if raw:
        p = Path(raw)
        return p if p.is_dir() else None
    default = (
        root_dir / "verification" / "con-leche-bridge" / ".lake" / "packages"
        / "con-leche" / ".lake" / "build" / "lib" / "lean"
    )
    return default if default.is_dir() else None


def _con_leche_modules(olean_root: Path) -> list[str]:
    mods: list[str] = []
    for olean in olean_root.rglob("*.olean"):
        rel = olean.relative_to(olean_root).with_suffix("")
        name = ".".join(rel.parts)
        if name in CON_LECHE_EXCLUDED_MODULES:
            continue
        if name == "ConLeche" or name == "Main" or name.startswith(CON_LECHE_MODULE_PREFIXES):
            mods.append(name)
    return sorted(mods)


def _is_full_con_leche_build(olean_root: Path) -> bool:
    """True when `olean_root` sits inside a completed `lake build` that produced the `con-leche` executable."""
    # Standard Lake layout: `<checkout>/.lake/build/lib/lean` -> sibling `../../bin/con-leche`.
    for cand in (
        olean_root.parent.parent / "bin" / "con-leche",
        olean_root.parent / "bin" / "con-leche",
    ):
        if cand.is_file():
            return True
    return False


def measure_con_leche(root_dir: Path = ROOT_DIR) -> dict[str, Any]:
    """Measure the pinned con-leche corpus with the real lowerer, or say why not.

    Nothing is fetched or built: the caller points `TURBO_CON_LECHE_OLEANS` at an
    already-built tree of the pinned revision. Without one, or on a partial build,
    the corpus is reported as `not_measured` and carries no declaration number.
    When `PINNED_CON_LECHE_REV` has no entry in `CON_LECHE_PINNED_MODULE_COUNTS`, or
    a full built tree at `PINNED_CON_LECHE_REV` has a different module count, this
    returns `measurement_source = "error"` with a named `error_code`.
    """
    exclusion = {
        "excluded_modules": sorted(CON_LECHE_EXCLUDED_MODULES),
        "reason": CON_LECHE_EXCLUSION_REASON,
    }
    expected_count = CON_LECHE_PINNED_MODULE_COUNTS.get(PINNED_CON_LECHE_REV)
    if expected_count is None:
        return {
            "measurement_source": "error",
            "error_code": "unmapped_pinned_con_leche_revision",
            "pinned_revision": PINNED_CON_LECHE_REV,
            "reason": (
                f"unmapped_pinned_con_leche_revision: PINNED_CON_LECHE_REV={PINNED_CON_LECHE_REV!r} "
                f"has no expected module count in CON_LECHE_PINNED_MODULE_COUNTS"
            ),
            "exclusion": exclusion,
        }
    olean_root = _con_leche_olean_root(root_dir)
    cache_key = f"{root_dir.resolve()}|{PINNED_CON_LECHE_REV}|{expected_count}|{olean_root}"
    if cache_key in _CON_LECHE_CACHE:
        return _CON_LECHE_CACHE[cache_key]
    if olean_root is None:
        result = {
            "measurement_source": "not_measured",
            "reason": (
                f"no prebuilt pinned con-leche `.olean` tree: set {CON_LECHE_OLEANS_ENV} to a "
                f"`lake build` output directory of commit {PINNED_CON_LECHE_REV}; this script "
                "does not fetch or build that repository."
            ),
            "expected_module_count": expected_count,
            "exclusion": exclusion,
        }
        _CON_LECHE_CACHE[cache_key] = result
        return result
    # The checkout is the nearest ancestor that is a git work tree.
    rev = "unknown"
    probe = olean_root
    for _ in range(6):
        if (probe / ".git").exists():
            rev = _git_head(probe)
            break
        probe = probe.parent
    if rev != PINNED_CON_LECHE_REV:
        result = {
            "measurement_source": "not_measured",
            "reason": (
                f"prebuilt con-leche tree at `{olean_root}` is revision `{rev}`, not the pinned "
                f"`{PINNED_CON_LECHE_REV}`"
            ),
            "expected_module_count": expected_count,
            "exclusion": exclusion,
        }
        _CON_LECHE_CACHE[cache_key] = result
        return result
    modules = _con_leche_modules(olean_root)
    if not modules:
        result = {
            "measurement_source": "not_measured",
            "reason": f"no `ConLeche.*`/`Main` `.olean` modules under `{olean_root}`",
            "module_count": 0,
            "expected_module_count": expected_count,
            "exclusion": exclusion,
        }
        _CON_LECHE_CACHE[cache_key] = result
        return result
    if len(modules) != expected_count:
        if _is_full_con_leche_build(olean_root):
            result = {
                "measurement_source": "error",
                "error_code": "con_leche_module_count_mismatch",
                "commit_sha": PINNED_CON_LECHE_REV,
                "olean_root": str(olean_root),
                "module_count": len(modules),
                "expected_module_count": expected_count,
                "reason": (
                    f"con_leche_module_count_mismatch: full con-leche build at `{olean_root}` "
                    f"(revision {PINNED_CON_LECHE_REV}) has {len(modules)} modules after excluding "
                    f"{', '.join(sorted(CON_LECHE_EXCLUDED_MODULES))}, expected {expected_count}"
                ),
                "exclusion": exclusion,
            }
        else:
            result = {
                "measurement_source": "not_measured",
                "reason": (
                    f"partial con-leche tree under `{olean_root}` has {len(modules)} modules, "
                    f"whereas pinned revision {PINNED_CON_LECHE_REV} has {expected_count} "
                    f"after excluding {', '.join(sorted(CON_LECHE_EXCLUDED_MODULES))} "
                    f"({CON_LECHE_EXCLUSION_REASON}); refusing to measure a partial tree"
                ),
                "module_count": len(modules),
                "expected_module_count": expected_count,
                "exclusion": exclusion,
            }
        _CON_LECHE_CACHE[cache_key] = result
        return result
    total, proved, unproved, rejected, rejected_not_lowered = _run_audit_driver(
        root_dir, _lean_audit_driver_for_modules(modules), [str(olean_root)]
    )
    result = {
        "measurement_source": "live_invocation",
        "measured_at_utc": _utc_now(),
        "repository": "https://github.com/leanprover/con-leche.git",
        "commit_sha": PINNED_CON_LECHE_REV,
        "olean_root": str(olean_root),
        "module_count": len(modules),
        "expected_module_count": expected_count,
        "exclusion": exclusion,
        "total_declarations": total,
        "proved": proved,
        "lowered_unproved": unproved,
        "rejected": rejected,
        "rejected_not_lowered": rejected_not_lowered,
        "rejected_not_lowered_reason": REJECTED_NOT_LOWERED_REASON,
    }
    _CON_LECHE_CACHE[cache_key] = result
    return result


NO_BATTERIES_TREE = "no_prebuilt_batteries_tree"


def normalize_rejection_blocker(line: str) -> str:
    """Blocker category of one `AUDIT_REJECT:` payload: the first error line, names erased."""
    if line == "mutual_cycle":
        return line
    msg = line.removeprefix("lowerer:").removeprefix("[lean-native] ")
    msg = re.sub(r"`[^`]*`", "`_`", msg)
    return re.sub(r"(self-tail recursion in )[^\s:]+", r"\1_", msg).strip() or "<empty error>"


def parse_rejection_blockers(stdout: str) -> dict[str, int]:
    blockers: dict[str, int] = {}
    for ln in stdout.splitlines():
        if ln.startswith("AUDIT_REJECT:"):
            key = normalize_rejection_blocker(ln.removeprefix("AUDIT_REJECT:"))
            blockers[key] = blockers.get(key, 0) + 1
    return dict(sorted(blockers.items(), key=lambda kv: (-kv[1], kv[0])))


def _batteries_pin_error(root_dir: Path) -> str | None:
    """The package's Lake pins must name `PINNED_BATTERIES_REV` (checked offline).

    Both files are parsed structurally: `lake-manifest.json` must list exactly one revision
    for `BATTERIES_REPOSITORY`, and `lakefile.toml` must have a `[[require]]` entry for
    `batteries` (or that repository) whose `rev` is the pin. Malformed files are named errors.
    """
    pkg = root_dir / BATTERIES_PACKAGE_DIR
    parsed: dict[str, Any] = {}
    for name, parse in (("lake-manifest.json", json.loads), ("lakefile.toml", tomllib.loads)):
        try:
            parsed[name] = parse((pkg / name).read_text(encoding="utf-8"))
        except (OSError, ValueError) as exc:  # TOMLDecodeError and JSONDecodeError are ValueErrors
            return f"cannot read the Batteries Lake pin `{BATTERIES_PACKAGE_DIR}/{name}`: {exc}"
    manifest, lakefile = parsed["lake-manifest.json"], parsed["lakefile.toml"]
    packages = manifest.get("packages") if isinstance(manifest, dict) else None
    if not isinstance(packages, list) or not all(isinstance(p, dict) for p in packages):
        return f"`{BATTERIES_PACKAGE_DIR}/lake-manifest.json` must hold a `packages` list of objects"
    revs = [p.get("rev") for p in packages if p.get("url") == BATTERIES_REPOSITORY]
    if revs != [PINNED_BATTERIES_REV]:
        shown = [r if isinstance(r, str) else repr(r) for r in revs]
        return (
            f"`{BATTERIES_PACKAGE_DIR}/lake-manifest.json` pins Batteries at {shown} "
            f"but PINNED_BATTERIES_REV is {PINNED_BATTERIES_REV}"
        )
    requires = lakefile.get("require")
    if not isinstance(requires, list) or not all(isinstance(r, dict) for r in requires):
        return f"`{BATTERIES_PACKAGE_DIR}/lakefile.toml` must hold `[[require]]` tables"
    reqs = [r for r in requires if r.get("name") == "batteries" or r.get("git") == BATTERIES_REPOSITORY]
    lake_revs = [r.get("rev") if isinstance(r.get("rev"), str) else repr(r.get("rev")) for r in reqs]
    if lake_revs != [PINNED_BATTERIES_REV]:
        return (
            f"`{BATTERIES_PACKAGE_DIR}/lakefile.toml` requires Batteries at {lake_revs} "
            f"but PINNED_BATTERIES_REV is {PINNED_BATTERIES_REV}"
        )
    return None


def _batteries_olean_root(root_dir: Path) -> Path | None:
    raw = os.environ.get(BATTERIES_OLEANS_ENV, "").strip()
    if raw:
        return Path(raw)
    default = root_dir / BATTERIES_PACKAGE_DIR / ".lake" / "packages" / "batteries" / ".lake" / "build" / "lib" / "lean"
    return default if default.is_dir() else None


def _batteries_modules(olean_root: Path) -> list[str]:
    mods = (".".join(p.relative_to(olean_root).with_suffix("").parts) for p in olean_root.rglob("*.olean"))
    return sorted(m for m in mods if m == "Batteries" or m.startswith("Batteries."))


def measure_external_batteries(root_dir: Path = ROOT_DIR) -> dict[str, Any]:
    """Measure the pinned external Batteries corpus with the real lowerer, or say why not.

    No tree: `not_measured` (`not_measured_code` = `NO_BATTERIES_TREE`), which `--check`
    accepts against the committed pinned measurement; with `TURBO_REQUIRE_EXTERNAL_BATTERIES=1`
    it is an error. Pin drift, a wrong revision, or a partial tree are named errors.
    """
    olean_root = _batteries_olean_root(root_dir)
    cache_key = f"{root_dir.resolve()}|{olean_root}|{os.environ.get(REQUIRE_EXTERNAL_BATTERIES_ENV, '')}"
    if cache_key in _BATTERIES_CACHE:
        return _BATTERIES_CACHE[cache_key]

    def err(code: str, reason: str) -> dict[str, Any]:
        return {"measurement_source": "error", "error_code": code, "reason": f"{code}: {reason}"}

    expected = BATTERIES_PINNED_MODULE_COUNTS.get(PINNED_BATTERIES_REV)
    pin_error = _batteries_pin_error(root_dir)
    if expected is None:
        result = err("unmapped_pinned_batteries_revision", f"{PINNED_BATTERIES_REV} has no module count")
    elif pin_error is not None:
        result = err("batteries_pin_drift", pin_error)
    elif olean_root is None:
        if os.environ.get(REQUIRE_EXTERNAL_BATTERIES_ENV, "") == "1":
            result = err(
                "external_batteries_required",
                f"{REQUIRE_EXTERNAL_BATTERIES_ENV}=1 but no built tree: run `lake build Batteries` "
                f"in `{BATTERIES_PACKAGE_DIR}` or set {BATTERIES_OLEANS_ENV}",
            )
        else:
            result = {
                "measurement_source": "not_measured",
                "not_measured_code": NO_BATTERIES_TREE,
                "reason": (
                    f"no built Batteries tree (run `lake build Batteries` in `{BATTERIES_PACKAGE_DIR}` "
                    f"or set {BATTERIES_OLEANS_ENV}); `--check` verifies the committed measurement "
                    f"pinned at {PINNED_BATTERIES_REV} offline"
                ),
            }
    elif not olean_root.is_dir():
        result = err("batteries_tree_missing", f"{BATTERIES_OLEANS_ENV}=`{olean_root}` is not a directory")
    else:
        rev, probe = "unknown", olean_root.resolve()  # a relative env path must still reach `.git`
        for _ in range(6):
            if (probe / ".git").exists():
                rev = _git_head(probe)
                break
            probe = probe.parent
        modules = _batteries_modules(olean_root)
        if rev != PINNED_BATTERIES_REV:
            result = err("batteries_revision_mismatch", f"tree `{olean_root}` is at `{rev}`, pinned {PINNED_BATTERIES_REV}")
        elif len(modules) != expected:
            result = err(
                "batteries_module_count_mismatch",
                f"tree `{olean_root}` has {len(modules)} Batteries modules, pinned revision has {expected} "
                f"(partial build? run `lake build Batteries`)",
            )
        else:
            (tot, prv, unp, rej, cyc), out = _run_audit_driver_with_output(
                root_dir, _lean_audit_driver_for_modules(modules, emit_reasons=True), [str(olean_root)]
            )
            blockers = parse_rejection_blockers(out)
            if sum(blockers.values()) != rej or blockers.get("mutual_cycle", 0) != cyc:
                raise RuntimeError(
                    f"Batteries audit rejection lines ({sum(blockers.values())}, mutual_cycle="
                    f"{blockers.get('mutual_cycle', 0)}) do not match AUDIT_RESULT rejected={rej} cycles={cyc}"
                )
            result = {
                "measurement_source": "live_invocation",
                "measured_at_utc": _utc_now(),
                "scope": EXTERNAL_BATTERIES_SCOPE,
                "toolchain": PINNED_TOOLCHAIN,
                "repository": BATTERIES_REPOSITORY,
                "commit_sha": PINNED_BATTERIES_REV,
                "olean_root": str(olean_root),
                "module_count": len(modules),
                "total_declarations": tot,
                "proved": prv,
                "lowered_unproved": unp,
                "rejected": rej,
                "rejected_not_lowered": cyc,
                "rejected_not_lowered_reason": REJECTED_NOT_LOWERED_REASON,
                "rejection_blockers": blockers,
            }
    _BATTERIES_CACHE[cache_key] = result
    return result


def external_batteries_provenance(corp: dict[str, Any], measured_source_commit: str) -> dict[str, Any]:
    """Top-level `external_batteries` block of the results file (pins and blocker breakdown)."""
    return {
        "repository": BATTERIES_REPOSITORY,
        "commit_sha": corp["commit_sha"],
        "module_count": corp["module_count"],
        "measured_source_commit": measured_source_commit,
        "rejection_blockers": dict(corp["rejection_blockers"]),
    }


def validate_external_batteries(doc: dict[str, Any]) -> list[str]:
    """H1.0b: the committed baseline must hold a measured, pinned, self-consistent Batteries corpus."""
    corp = doc.get("corpora", {}).get(EXTERNAL_BATTERIES) if isinstance(doc.get("corpora"), dict) else None
    prov = doc.get(EXTERNAL_BATTERIES)
    if not isinstance(corp, dict) or "measurement_source" in corp:
        return [f"Results file must carry a measured `corpora.{EXTERNAL_BATTERIES}` (H1.0b)"]
    if not isinstance(prov, dict):
        return [f"Results file is missing the `{EXTERNAL_BATTERIES}` provenance block (H1.0b)"]
    errors: list[str] = []
    # The corpus counts themselves (types, sums, bounds) gate every offline use of this baseline.
    _validate_measured_entry(f"corpora.{EXTERNAL_BATTERIES}", corp, errors)
    if "subcorpora" in corp:
        errors.append(f"Results file `corpora.{EXTERNAL_BATTERIES}` must not carry subcorpora")
    tot = corp.get("total_declarations")
    if type(tot) is int and tot <= 0:
        # 0/0 would make every proved-share floor vacuous (0 * t < p * 0 is False).
        errors.append(f"Results file `corpora.{EXTERNAL_BATTERIES}.total_declarations` must be > 0, got {tot}")
    want = {
        "repository": BATTERIES_REPOSITORY,
        "commit_sha": PINNED_BATTERIES_REV,
        "module_count": BATTERIES_PINNED_MODULE_COUNTS.get(PINNED_BATTERIES_REV),
    }
    for key, value in want.items():
        if type(prov.get(key)) is not type(value) or prov.get(key) != value:
            errors.append(f"Results file `{EXTERNAL_BATTERIES}.{key}` is {prov.get(key)!r}, expected {value!r}")
    msc = prov.get("measured_source_commit")
    if not isinstance(msc, str) or not msc:
        errors.append(f"Results file `{EXTERNAL_BATTERIES}.measured_source_commit` is missing")
    if set(prov) != {*want, "measured_source_commit", "rejection_blockers"}:
        errors.append(f"Results file `{EXTERNAL_BATTERIES}` has unexpected keys {sorted(prov)}")
    blockers = prov.get("rejection_blockers")
    if not isinstance(blockers, dict) or not all(
        isinstance(k, str) and k and type(v) is int and v > 0 for k, v in blockers.items()
    ):
        return errors + [f"Results file `{EXTERNAL_BATTERIES}.rejection_blockers` must map names to positive integers"]
    if sum(blockers.values()) != corp.get("rejected"):
        errors.append(
            f"Results file `{EXTERNAL_BATTERIES}.rejection_blockers` sums to {sum(blockers.values())} "
            f"but the corpus records rejected={corp.get('rejected')}"
        )
    if blockers.get("mutual_cycle", 0) != corp.get("rejected_not_lowered"):
        errors.append(
            f"Results file `{EXTERNAL_BATTERIES}.rejection_blockers.mutual_cycle` is "
            f"{blockers.get('mutual_cycle', 0)} but rejected_not_lowered={corp.get('rejected_not_lowered')}"
        )
    return errors


def build_live_corpora(root_dir: Path = ROOT_DIR) -> dict[str, Any]:
    """Shape the emitted corpora from a measurement made in this invocation.

    Every count in a corpus marked `live_invocation` was measured by this call; a
    corpus that cannot be measured is emitted as `not_measured` with its reason and
    carries no number. To add a corpus, add one branch here and one entry in
    `CORPUS_SCOPES`; `check_coverage_report` iterates whatever is emitted.
    """
    live = execute_live_lean_audit(root_dir)
    corpora: dict[str, Any] = {}
    if not live.get("executed", False):
        corpora["std_init_and_c2"] = {
            "measurement_source": "not_measured",
            "reason": f"live audit did not execute: {live.get('reason', 'unknown')}",
        }
        corpora["c1_corpus"] = dict(corpora["std_init_and_c2"])
    else:
        bat = live["std_init_and_c2"]
        corpora["std_init_and_c2"] = {
            "measurement_source": "live_invocation",
            "measured_at_utc": _utc_now(),
            "scope": CORPUS_SCOPES["std_init_and_c2"],
            "toolchain": PINNED_TOOLCHAIN,
            "total_declarations": bat["total_declarations"],
            "proved": bat["proved"],
            "lowered_unproved": bat["lowered_unproved"],
            "rejected": bat["rejected"],
            "rejected_not_lowered": bat["rejected_not_lowered"],
            "rejected_not_lowered_reason": bat["rejected_not_lowered_reason"],
            "subcorpora": bat["subcorpora"],
        }
        c1 = live["c1_corpus"]
        corpora["c1_corpus"] = {
            "measurement_source": "live_invocation",
            "measured_at_utc": _utc_now(),
            "scope": CORPUS_SCOPES["c1_corpus"],
            "toolchain": PINNED_TOOLCHAIN,
            "total_declarations": c1["total_declarations"],
            "proved": c1["proved"],
            "lowered_unproved": c1["lowered_unproved"],
            "rejected": c1["rejected"],
            "rejected_not_lowered": c1["rejected_not_lowered"],
            "rejected_not_lowered_reason": c1["rejected_not_lowered_reason"],
        }
    corpora[EXTERNAL_BATTERIES] = measure_external_batteries(root_dir)
    corpora["con_leche_h3_benchmark"] = measure_con_leche(root_dir)
    return corpora


def build_coverage_report(root_dir: Path = ROOT_DIR) -> dict[str, Any]:
    file_digests: dict[str, dict[str, str | bool]] = {}
    for rel, pinned_sha in TRACKED_BRIDGE_FILES.items():
        p = root_dir / rel
        actual_sha = sha256_file(p) if p.is_file() else ""
        file_digests[rel] = {
            "pinned_sha256": pinned_sha,
            "actual_sha256": actual_sha,
            "matches": actual_sha == pinned_sha,
        }

    rows = [dict(r) for r in LCNF_CONSTRUCTOR_MATRIX_SPEC]
    for r in rows:
        status = r.get("status")
        if status not in VALID_MATRIX_STATUSES:
            raise ValueError(
                f"Matrix row `{r.get('id', '<unknown>')}` has invalid status {status!r}; "
                f"expected one of {sorted(VALID_MATRIX_STATUSES)}"
            )
    proved_cnt = sum(1 for r in rows if r["status"] == "proved")
    unproved_cnt = sum(1 for r in rows if r["status"] == "lowered_unproved")
    rejected_cnt = sum(1 for r in rows if r["status"] == "rejected")

    corpora = build_live_corpora(root_dir)

    return {
        "schemaVersion": "turbo-lean-lcnf-coverage-v2-live",
        "leaf_id": "H1.0",
        "toolchain": PINNED_TOOLCHAIN,
        "bridge_source_digests": file_digests,
        "lcnf_constructor_matrix": {
            "summary": {
                "total": len(rows),
                "proved": proved_cnt,
                "lowered_unproved": unproved_cnt,
                "rejected": rejected_cnt,
            },
            "rows": rows,
        },
        "corpora": corpora,
        "measurement_provenance": {
            "command": " ".join([sys.executable, *sys.argv]),
            "date_utc": _utc_now(),
            "revisions": {
                "toolchain": PINNED_TOOLCHAIN,
                "turbo_lean_head": _git_head(root_dir),
                "con_leche": PINNED_CON_LECHE_REV,
            },
        },
    }


def results_document(
    report: dict[str, Any], root_dir: Path = ROOT_DIR, previous: dict[str, Any] | None = None
) -> dict[str, Any]:
    """Build the committed baseline (`scripts/lcnf_coverage_results.json`) from a live report.

    Without a built Batteries tree the external corpus cannot be re-measured; its committed
    pinned measurement (`previous`, by default the results file) is carried over unchanged,
    including its own `measured_source_commit`.
    """
    head = _git_head(root_dir)
    corpora: dict[str, Any] = {}
    for cname, corp in report.get("corpora", {}).items():
        if corp.get("status") == "unknown" or corp.get("measurement_source") != "live_invocation":
            continue
        entry: dict[str, Any] = {f: corp[f] for f in RESULT_FIELDS if f in corp}
        if "rejected_not_lowered_reason" in corp:
            entry["rejected_not_lowered_reason"] = corp["rejected_not_lowered_reason"]
        if "subcorpora" in corp:
            entry["subcorpora"] = {
                sname: {
                    **{f: sc[f] for f in RESULT_FIELDS if f in sc},
                    **(
                        {"rejected_not_lowered_reason": sc["rejected_not_lowered_reason"]}
                        if "rejected_not_lowered_reason" in sc
                        else {}
                    ),
                }
                for sname, sc in corp["subcorpora"].items()
            }
        corpora[cname] = entry
    doc: dict[str, Any] = {
        "schemaVersion": "turbo-lean-lcnf-coverage-results-v1",
        "toolchain": PINNED_TOOLCHAIN,
        "measured_source_commit": head,
        "measured_source_commit_note": (
            "`measured_source_commit` is the commit of the tree the measurement was taken from "
            "(recorded when `--write-results` ran, i.e. the parent of the commit that updates this file)."
        ),
        "corpora": corpora,
    }
    ext = report.get("corpora", {}).get(EXTERNAL_BATTERIES, {})
    if ext.get("measurement_source") == "live_invocation":
        doc[EXTERNAL_BATTERIES] = external_batteries_provenance(ext, head)
    elif ext.get("not_measured_code") == NO_BATTERIES_TREE:
        if previous is None:
            previous = _load_json(root_dir / "scripts" / "lcnf_coverage_results.json")
        if isinstance(previous, dict) and not validate_external_batteries(previous):
            corpora[EXTERNAL_BATTERIES] = previous["corpora"][EXTERNAL_BATTERIES]
            doc[EXTERNAL_BATTERIES] = previous[EXTERNAL_BATTERIES]
    return doc


def _load_json(path: Path) -> Any:
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None


def _validate_measured_entry(path: str, entry: Any, errors: list[str], depth: int = 0) -> None:
    """Fail-closed validation of one measured baseline corpus/subcorpus entry."""
    if not isinstance(entry, dict):
        errors.append(f"Results file `{path}` must be a JSON object, got {type(entry).__name__}")
        return
    status = entry.get("status")
    if status is not None:
        errors.append(
            f"Results file `{path}` has unsupported `status` {status!r} (expected absent or null)"
        )
    if "measurement_source" in entry:
        source = entry["measurement_source"]
        if source == "not_measured":
            # An explicit `not_measured` stub is honest only with a reason and no counts.
            if not isinstance(entry.get("reason"), str) or not entry.get("reason"):
                errors.append(f"Results file `{path}` is marked not_measured but gives no reason")
            if any(k in entry for k in RESULT_FIELDS):
                errors.append(f"Results file `{path}` is marked not_measured yet carries declaration counts")
            if "subcorpora" in entry:
                errors.append(f"Results file `{path}` is marked not_measured yet carries subcorpora")
            return
        errors.append(
            f"Results file `{path}` has unsupported `measurement_source` {source!r} "
            f"(expected absent or 'not_measured')"
        )
    if depth > 0 and "subcorpora" in entry:
        # The supported schema is corpus -> subcorpora only. A deeper level has
        # no live counterpart to compare against, so accepting it would let a
        # fabricated subtree hide behind a valid parent sum.
        errors.append(
            f"Results file `{path}` carries subcorpora at unsupported depth "
            f"(only corpus -> subcorpora is supported)"
        )
        return
    for f in RESULT_FIELDS:
        if f not in entry:
            errors.append(f"Results file `{path}` is missing measured field `{f}`")
            continue
        v = entry[f]
        if isinstance(v, bool) or not isinstance(v, int):
            errors.append(
                f"Results file `{path}` field `{f}` must be an integer, got {type(v).__name__} {v!r}"
            )
        elif v < 0:
            errors.append(f"Results file `{path}` field `{f}` must be >= 0, got {v}")
    counts = [
        entry[f]
        for f in RESULT_FIELDS
        if isinstance(entry.get(f), int) and not isinstance(entry.get(f), bool)
    ]
    if len(counts) == len(RESULT_FIELDS):
        tot, prv, unp, rej, rnl = counts
        if prv + unp + rej != tot:
            errors.append(
                f"Results file `{path}` counts do not sum: "
                f"proved({prv}) + lowered_unproved({unp}) + rejected({rej}) != total_declarations({tot})"
            )
        if not 0 <= rnl <= rej:
            errors.append(
                f"Results file `{path}` rejected_not_lowered({rnl}) must be within 0..rejected({rej})"
            )
    reason = entry.get("rejected_not_lowered_reason")
    if reason != REJECTED_NOT_LOWERED_REASON:
        errors.append(
            f"Results file `{path}` field `rejected_not_lowered_reason` must be "
            f"{REJECTED_NOT_LOWERED_REASON!r}, got {reason!r}"
        )
    if "subcorpora" not in entry:
        return
    subs = entry["subcorpora"]
    if not isinstance(subs, dict) or not subs:
        errors.append(
            f"Results file `{path}`.subcorpora must be a non-empty JSON object, "
            f"got {type(subs).__name__ if not isinstance(subs, dict) else 'empty object'}"
        )
        return
    for sname, sc in subs.items():
        _validate_measured_entry(f"{path}.subcorpora.{sname}", sc, errors, depth=depth + 1)
    parent_ints = all(
        f in entry and isinstance(entry[f], int) and not isinstance(entry[f], bool)
        for f in RESULT_FIELDS
    )
    sub_ints = all(
        isinstance(sc, dict)
        and all(f in sc and isinstance(sc[f], int) and not isinstance(sc[f], bool) for f in RESULT_FIELDS)
        for sc in subs.values()
    )
    if parent_ints and sub_ints:
        for f in RESULT_FIELDS:
            summed = sum(sc[f] for sc in subs.values())
            if summed != entry[f]:
                errors.append(
                    f"Results file `{path}` subcorpora {f} sums to {summed} "
                    f"but the corpus records {entry[f]}"
                )


def validate_results_document(doc: Any) -> list[str]:
    """Fail-closed structural validation of the committed baseline document.

    Checks `schemaVersion`, `measured_source_commit`, and — for every measured
    corpus and subcorpus — the presence, integer types, sums, and
    `rejected_not_lowered` bounds of all defined measured fields, plus honest
    explicit `not_measured` stubs (reason required, no counts). Returns named
    errors; never raises.
    """
    if not isinstance(doc, dict):
        return ["Results file must be a JSON object"]
    errors: list[str] = []
    if doc.get("schemaVersion") != "turbo-lean-lcnf-coverage-results-v1":
        errors.append(
            "Results file schemaVersion must be `turbo-lean-lcnf-coverage-results-v1`, "
            f"got {doc.get('schemaVersion')!r}"
        )
    if doc.get("toolchain") != PINNED_TOOLCHAIN:
        errors.append(
            f"Results file toolchain mismatch: file={doc.get('toolchain')!r} "
            f"live={PINNED_TOOLCHAIN!r}"
        )
    msc = doc.get("measured_source_commit")
    if not isinstance(msc, str) or not msc:
        errors.append("Results file is missing `measured_source_commit`")
    if "corpora" not in doc:
        errors.append("Results file is missing `corpora`")
        return errors
    corpora = doc["corpora"]
    if not isinstance(corpora, dict):
        errors.append("Results file `corpora` must be a JSON object")
        return errors
    for cname, entry in corpora.items():
        if cname != EXTERNAL_BATTERIES:  # validated (with its provenance) just below
            _validate_measured_entry(f"corpora.{cname}", entry, errors)
    errors.extend(validate_external_batteries(doc))
    return errors


def _live_measured_status_error(cname: str, corp: Any) -> str | None:
    """Fail-closed status validation for a live corpus with a counted baseline.

    The existing measured live shape has no `status` (or an explicit null) and
    `measurement_source == "live_invocation"`. Any other status/source is an
    unmeasured or malformed entry and must not satisfy a baseline with counts.
    """
    if not isinstance(corp, dict):
        return f"Corpus `{cname}` live entry must be a JSON object, got {type(corp).__name__}"
    status = corp.get("status")
    if status is not None:
        return (
            f"Corpus `{cname}` is measured in scripts/lcnf_coverage_results.json "
            f"but the live entry has status {status!r}; counted baselines require "
            f"a measured live entry"
        )
    source = corp.get("measurement_source")
    if source != "live_invocation":
        return (
            f"Corpus `{cname}` is measured in scripts/lcnf_coverage_results.json "
            f"but the live entry measurement_source is {source!r}, not 'live_invocation'"
        )
    for field in RESULT_FIELDS:
        value = corp.get(field)
        if isinstance(value, bool) or not isinstance(value, int) or value < 0:
            return (
                f"Corpus `{cname}` is measured in scripts/lcnf_coverage_results.json "
                f"but the live entry field `{field}` is not a non-negative integer "
                f"(got {type(value).__name__} {value!r})"
            )
    return None


def check_coverage_report(
    root_dir: Path = ROOT_DIR,
    report: dict[str, Any] | None = None,
    verify_live: bool = False,
    results: dict[str, Any] | None = None,
    require_results: bool = False,
) -> dict[str, Any]:
    errors: list[str] = []
    skipped_corpora: list[str] = []
    offline_verified: list[str] = []
    rep = report if report is not None else build_coverage_report(root_dir)

    digests = rep.get("bridge_source_digests")
    if not isinstance(digests, dict):
        errors.append(
            f"Report `bridge_source_digests` must be a JSON object, got {type(digests).__name__}"
        )
    else:
        for rel, pinned_sha in TRACKED_BRIDGE_FILES.items():
            if rel not in digests:
                errors.append(f"Missing bridge source digest entry for {rel}")
                continue
            info = digests[rel]
            if not isinstance(info, dict):
                errors.append(
                    f"Bridge source digest entry for {rel} must be a JSON object, "
                    f"got {type(info).__name__}"
                )
                continue
            fpath = root_dir / rel
            if not fpath.is_file():
                errors.append(f"Missing tracked bridge file: {rel}")
                continue
            disk_sha = sha256_file(fpath)
            reported_pinned = info.get("pinned_sha256")
            reported_actual = info.get("actual_sha256")
            if (
                reported_pinned != pinned_sha
                or reported_actual != disk_sha
                or disk_sha != pinned_sha
            ):
                errors.append(
                    f"Bridge source digest mismatch for {rel}: "
                    f"pinned={pinned_sha} reported_pinned={reported_pinned!r} "
                    f"reported_actual={reported_actual!r} actual={disk_sha}"
                )

    for row in rep["lcnf_constructor_matrix"]["rows"]:
        status = row.get("status")
        if status not in VALID_MATRIX_STATUSES:
            errors.append(
                f"Matrix row `{row.get('id', '<unknown>')}` has invalid status {status!r}; "
                f"expected one of {sorted(VALID_MATRIX_STATUSES)}"
            )
        ev_file = root_dir / row["evidence_file"]
        if ev_file.is_file():
            txt = ev_file.read_text(encoding="utf-8")
            if row["evidence_symbol"] not in txt:
                errors.append(
                    f"Matrix row `{row['id']}` evidence symbol `{row['evidence_symbol']}` not found in {row['evidence_file']}"
                )
        else:
            errors.append(
                f"Matrix row `{row['id']}` evidence file not found: {row['evidence_file']}"
            )

    c_matrix = rep["lcnf_constructor_matrix"]
    c_sum = c_matrix["summary"]
    c_rows = c_matrix["rows"]
    if len(c_rows) != c_sum["total"]:
        errors.append("Matrix row count does not match summary.total")
    if c_sum["total"] != c_sum["proved"] + c_sum["lowered_unproved"] + c_sum["rejected"]:
        errors.append("Matrix summary counts do not sum to total")

    for cname, corp in rep.get("corpora", {}).items():
        source = corp.get("measurement_source")
        if corp.get("status") == "unknown":
            if not corp.get("reason"):
                errors.append(f"Corpus `{cname}` is unknown but gives no reason")
            if any(k in corp for k in RESULT_FIELDS):
                errors.append(f"Corpus `{cname}` is unknown yet carries declaration counts")
            continue
        if source == "not_measured":
            if not corp.get("reason"):
                errors.append(f"Corpus `{cname}` is not measured but gives no reason")
            if any(k in corp for k in RESULT_FIELDS):
                errors.append(f"Corpus `{cname}` is not measured yet carries declaration counts")
            continue
        if source == "error":
            code = corp.get("error_code", "corpus_measurement_error")
            errors.append(
                f"Corpus `{cname}` error [{code}]: {corp.get('reason', 'no reason given')}"
            )
            continue
        if source != "live_invocation":
            errors.append(
                f"Corpus `{cname}` carries no live measurement: "
                f"{corp.get('reason', 'no reason given')}"
            )
            continue
        bad_fields = [
            field
            for field in RESULT_FIELDS
            if isinstance(corp.get(field), bool)
            or not isinstance(corp.get(field), int)
            or corp[field] < 0
        ]
        if bad_fields:
            errors.append(
                f"Corpus `{cname}` live measured entry has invalid integer fields: "
                + ", ".join(bad_fields)
            )
            continue
        tot = corp["total_declarations"]
        if tot != corp["proved"] + corp["lowered_unproved"] + corp["rejected"]:
            errors.append(f"Corpus `{cname}` declaration counts do not sum to total_declarations")
        if "rejection_blockers" in corp:
            blockers = corp["rejection_blockers"]
            if not isinstance(blockers, dict) or not all(
                isinstance(k, str) and type(v) is int and v > 0 for k, v in blockers.items()
            ):
                errors.append(f"Corpus `{cname}` rejection_blockers must map names to positive integers")
            elif sum(blockers.values()) != corp["rejected"]:
                errors.append(f"Corpus `{cname}` rejection_blockers do not sum to rejected")
        rnl = corp.get("rejected_not_lowered")
        if (
            rnl is None
            or not (0 <= rnl <= corp["rejected"])
            or corp.get("rejected_not_lowered_reason") != REJECTED_NOT_LOWERED_REASON
        ):
            errors.append(f"Corpus `{cname}` missing valid `rejected_not_lowered` / `rejected_not_lowered_reason`")
        if "subcorpora" in corp:
            subs = corp["subcorpora"]
            if not isinstance(subs, dict) or not subs:
                errors.append(
                    f"Corpus `{cname}` subcorpora must be a non-empty JSON object, "
                    f"got {type(subs).__name__ if not isinstance(subs, dict) else 'empty object'}"
                )
            else:
                for sname, sc in subs.items():
                    if not isinstance(sc, dict):
                        errors.append(
                            f"Corpus `{cname}` subcorpus `{sname}` must be a JSON object, "
                            f"got {type(sc).__name__}"
                        )
                        continue
                    if "subcorpora" in sc:
                        errors.append(
                            f"Corpus `{cname}` subcorpus `{sname}` carries subcorpora at "
                            f"unsupported depth (only corpus -> subcorpora is supported)"
                        )
                    bad_sub_fields = [
                        f
                        for f in RESULT_FIELDS
                        if isinstance(sc.get(f), bool) or not isinstance(sc.get(f), int) or sc[f] < 0
                    ]
                    if bad_sub_fields:
                        errors.append(
                            f"Corpus `{cname}` subcorpus `{sname}` has invalid integer fields: "
                            + ", ".join(bad_sub_fields)
                        )
                    else:
                        if sc["total_declarations"] != sc["proved"] + sc["lowered_unproved"] + sc["rejected"]:
                            errors.append(
                                f"Corpus `{cname}` subcorpus `{sname}` declaration counts do not sum to total_declarations"
                            )
                        srnl = sc["rejected_not_lowered"]
                        if not (0 <= srnl <= sc["rejected"]) or (
                            sc.get("rejected_not_lowered_reason") != REJECTED_NOT_LOWERED_REASON
                        ):
                            errors.append(
                                f"Corpus `{cname}` subcorpus `{sname}` missing valid `rejected_not_lowered` / `rejected_not_lowered_reason`"
                            )
                sub_ints = all(
                    isinstance(sc, dict)
                    and all(
                        not isinstance(sc.get(f), bool) and isinstance(sc.get(f), int) and sc[f] >= 0
                        for f in RESULT_FIELDS
                    )
                    for sc in subs.values()
                )
                if sub_ints:
                    sub_tot = sum(s["total_declarations"] for s in subs.values())
                    sub_prv = sum(s["proved"] for s in subs.values())
                    sub_unp = sum(s["lowered_unproved"] for s in subs.values())
                    sub_rej = sum(s["rejected"] for s in subs.values())
                    sub_rnl = sum(s["rejected_not_lowered"] for s in subs.values())
                    if (sub_tot, sub_prv, sub_unp, sub_rej, sub_rnl) != (
                        tot,
                        corp["proved"],
                        corp["lowered_unproved"],
                        corp["rejected"],
                        corp.get("rejected_not_lowered", 0),
                    ):
                        errors.append(
                            f"Corpus `{cname}` subcorpora totals do not sum to corpus totals"
                        )

    baseline_doc = results
    if baseline_doc is None and require_results:
        results_path = root_dir / "scripts" / "lcnf_coverage_results.json"
        if not results_path.is_file():
            errors.append(f"Missing committed results file: {results_path.relative_to(root_dir)}")
        else:
            try:
                baseline_doc = json.loads(results_path.read_text(encoding="utf-8"))
            except json.JSONDecodeError as exc:
                errors.append(
                    f"Malformed JSON in {results_path.relative_to(root_dir)}: {exc}"
                )

    if baseline_doc is not None:
        errors.extend(validate_results_document(baseline_doc))
        base_corpora = baseline_doc.get("corpora", {}) if isinstance(baseline_doc, dict) else {}
        if not isinstance(base_corpora, dict):
            base_corpora = {}
        live_corpora = rep.get("corpora", {})
        status_failed: set[str] = set()
        ext_live = live_corpora.get(EXTERNAL_BATTERIES)
        ext_prov = baseline_doc.get(EXTERNAL_BATTERIES) if isinstance(baseline_doc, dict) else None
        if (
            isinstance(ext_live, dict)
            and ext_live.get("measurement_source") == "not_measured"
            and ext_live.get("not_measured_code") == NO_BATTERIES_TREE
            and isinstance(baseline_doc, dict)
            and not validate_external_batteries(baseline_doc)
        ):
            # H1.0b offline mode (CI without the nightly Batteries build): the committed pinned
            # measurement (counts and provenance) validated cleanly; nothing is compared live. A
            # baseline that fails validation is never offline-verified, so the counted-baseline
            # guard below names it too.
            offline_verified.append(EXTERNAL_BATTERIES)
        elif isinstance(ext_live, dict) and ext_live.get("measurement_source") == "live_invocation":
            for key in ("commit_sha", "module_count", "rejection_blockers"):
                if not isinstance(ext_prov, dict) or ext_prov.get(key) != ext_live.get(key):
                    errors.append(
                        f"Corpus `{EXTERNAL_BATTERIES}` `{key}` differs from scripts/lcnf_coverage_results.json "
                        f"(file={(ext_prov or {}).get(key)!r} vs live={ext_live.get(key)!r})"
                    )
        for cname, corp in live_corpora.items():
            if not isinstance(corp, dict):
                errors.append(
                    f"Live corpus `{cname}` must be a JSON object, got {type(corp).__name__}"
                )
                continue
            if cname in offline_verified:
                continue
            base_c = base_corpora.get(cname)
            if isinstance(base_c, dict) and base_c.get("measurement_source") != "not_measured":
                status_err = _live_measured_status_error(cname, corp)
                if status_err is not None:
                    errors.append(status_err)
                    status_failed.add(cname)
                    continue
            if corp.get("status") == "unknown":
                # External Batteries stays unknown and is not compared.
                continue
            if corp.get("measurement_source") in ("not_measured", "error"):
                # A live corpus that is absent from the baseline can be an honest
                # skip; a baseline entry is reconciled in the loop below.
                if (
                    corp.get("measurement_source") == "not_measured"
                    and cname not in base_corpora
                ):
                    skipped_corpora.append(cname)
                continue
            if cname not in base_corpora:
                errors.append(f"Corpus `{cname}` was measured live but is missing from scripts/lcnf_coverage_results.json")
                continue
            base_c = base_corpora[cname]
            if not isinstance(base_c, dict):
                continue  # already named by validate_results_document
            if base_c.get("measurement_source") == "not_measured":
                errors.append(
                    f"Corpus `{cname}` is measured live but scripts/lcnf_coverage_results.json marks it not_measured"
                )
                continue
            diffs = [f for f in RESULT_FIELDS if base_c.get(f) != corp.get(f)]
            if diffs:
                side_summary = ", ".join(
                    f"{f}={base_c.get(f)} vs {corp.get(f)}" for f in RESULT_FIELDS
                )
                errors.append(
                    f"Corpus `{cname}` differs from scripts/lcnf_coverage_results.json "
                    f"(file vs live): {side_summary}"
                )
            if base_c.get("rejected_not_lowered_reason") != corp.get("rejected_not_lowered_reason"):
                errors.append(
                    f"Corpus `{cname}` field `rejected_not_lowered_reason` differs from "
                    f"scripts/lcnf_coverage_results.json "
                    f"(file={base_c.get('rejected_not_lowered_reason')!r} vs "
                    f"live={corp.get('rejected_not_lowered_reason')!r})"
                )
            base_subs = base_c.get("subcorpora", {})
            if not isinstance(base_subs, dict):
                base_subs = {}  # already named by validate_results_document
            live_subs = corp.get("subcorpora", {})
            if not isinstance(live_subs, dict):
                live_subs = {}
            for sname, sc in live_subs.items():
                if sname not in base_subs:
                    errors.append(
                        f"Corpus `{cname}` subcorpus `{sname}` is missing from scripts/lcnf_coverage_results.json"
                    )
                    continue
                bsc = base_subs[sname]
                if not isinstance(bsc, dict):
                    continue  # already named by validate_results_document
                for f in RESULT_FIELDS:
                    if bsc.get(f) != sc.get(f):
                        errors.append(
                            f"Corpus `{cname}` subcorpus `{sname}` field `{f}` differs from "
                            f"scripts/lcnf_coverage_results.json (file={bsc.get(f)} vs live={sc.get(f)})"
                        )
                if bsc.get("rejected_not_lowered_reason") != sc.get("rejected_not_lowered_reason"):
                    errors.append(
                        f"Corpus `{cname}` subcorpus `{sname}` field `rejected_not_lowered_reason` differs "
                        f"from scripts/lcnf_coverage_results.json "
                        f"(file={bsc.get('rejected_not_lowered_reason')!r} vs "
                        f"live={sc.get('rejected_not_lowered_reason')!r})"
                    )
            for sname in base_subs:
                if sname not in live_subs:
                    errors.append(
                        f"Corpus `{cname}` has subcorpus `{sname}` in scripts/lcnf_coverage_results.json "
                        f"but the live report does not"
                    )
        for cname, base_c in base_corpora.items():
            live_c = live_corpora.get(cname)
            if live_c is None:
                errors.append(f"Corpus `{cname}` is in scripts/lcnf_coverage_results.json but missing from live report")
                continue
            if not isinstance(base_c, dict):
                continue  # already named by validate_results_document
            if cname in status_failed or cname in offline_verified:
                continue  # already named by the counted-baseline status guard / verified offline
            if base_c.get("measurement_source") == "not_measured":
                # An honest baseline stub matching a live not_measured report is
                # an intentional skip (e.g. an external corpus deliberately absent).
                if live_c.get("measurement_source") == "not_measured":
                    if cname not in skipped_corpora:
                        skipped_corpora.append(cname)
                elif live_c.get("status") == "unknown":
                    errors.append(
                        f"Corpus `{cname}` is marked not_measured in scripts/lcnf_coverage_results.json "
                        f"but the live entry has status 'unknown'"
                    )
                continue
            live_source = live_c.get("measurement_source")
            if live_source == "not_measured":
                errors.append(
                    f"Corpus `{cname}` is measured in scripts/lcnf_coverage_results.json "
                    f"but not_measured live; refusing to skip a baseline with counts"
                )
            elif live_source == "error":
                errors.append(
                    f"Corpus `{cname}` is measured in scripts/lcnf_coverage_results.json "
                    f"but the live measurement errored; refusing to skip a baseline with counts"
                )

    if verify_live:
        live = execute_live_lean_audit(root_dir)
        if not live.get("executed", False):
            errors.append(f"Live Lean lowerer execution failed: {live.get('reason', 'unknown')}")
        else:
            for cname in ("std_init_and_c2", "c1_corpus"):
                if cname not in live:
                    continue
                c_rep = rep.get("corpora", {}).get(cname, {})
                c_live = live[cname]
                if c_rep.get("measurement_source") != "live_invocation":
                    errors.append(f"Corpus `{cname}` has no live measurement to compare")
                    continue
                for field in RESULT_FIELDS:
                    if c_rep[field] != c_live[field]:
                        errors.append(
                            f"Corpus `{cname}` live execution mismatch on `{field}`: "
                            f"report={c_rep[field]} live={c_live[field]}"
                        )
        c_rep = rep.get("corpora", {}).get("con_leche_h3_benchmark", {})
        c_fresh = measure_con_leche(root_dir)
        if c_rep.get("measurement_source") == "live_invocation":
            if c_fresh.get("measurement_source") != "live_invocation":
                errors.append(
                    f"Corpus `con_leche_h3_benchmark` claims a live measurement but a fresh "
                    f"run cannot measure it: {c_fresh.get('reason', 'unknown')}"
                )
            else:
                for field in RESULT_FIELDS:
                    if c_rep[field] != c_fresh[field]:
                        errors.append(
                            f"Corpus `con_leche_h3_benchmark` live execution mismatch on `{field}`: "
                            f"report={c_rep[field]} live={c_fresh[field]}"
                        )

    return {
        "ok": len(errors) == 0,
        "errors": errors,
        "skipped_corpora": skipped_corpora,
        "offline_verified_corpora": offline_verified,
        "report": rep,
    }


def _ratchet_counts(
    rep: dict[str, Any], source: tuple[str, str | None], results: Any = None
) -> dict[str, Any] | None:
    cname, sname = source
    corp = rep.get("corpora", {}).get(cname)
    if (
        cname == EXTERNAL_BATTERIES
        and isinstance(corp, dict)
        and corp.get("not_measured_code") == NO_BATTERIES_TREE
        and isinstance(results, dict)
        and not validate_external_batteries(results)
    ):
        corp = {"measurement_source": "live_invocation", **results["corpora"][cname]}  # offline: pinned baseline
    if not isinstance(corp, dict) or corp.get("measurement_source") != "live_invocation":
        return None
    if sname is not None:
        corp = corp.get("subcorpora", {}).get(sname)
        if not isinstance(corp, dict):
            return None
    if any(isinstance(corp.get(f), bool) or not isinstance(corp.get(f), int) for f in RESULT_FIELDS):
        return None
    return {f: corp[f] for f in ("total_declarations", "proved", "lowered_unproved", "rejected")}


def _share(n: int, total: int) -> float:
    return round(n / total, 4) if total else 0.0


def _ratchet_external_batteries(rep: dict[str, Any], results: Any) -> dict[str, Any]:
    """Pins and blocker summary of the external Batteries corpus for the ratchet file.

    A live measurement in `rep` is the only source when present, so live counts are never
    paired with stale committed metadata. The validated committed results are used only in
    offline mode (no Batteries tree, `NO_BATTERIES_TREE`).
    """
    unknown = {"status": "unknown", "reason": "no valid pinned external Batteries measurement"}
    live = rep.get("corpora", {}).get(EXTERNAL_BATTERIES)
    if not isinstance(live, dict):
        return unknown
    if live.get("measurement_source") == "live_invocation":
        blockers = live.get("rejection_blockers")
        if (
            _ratchet_counts(rep, (EXTERNAL_BATTERIES, None)) is None
            or not isinstance(blockers, dict)
            or not all(isinstance(k, str) and type(v) is int and v > 0 for k, v in blockers.items())
            or not isinstance(live.get("commit_sha"), str)
            or type(live.get("module_count")) is not int
        ):
            return unknown
        prov, corp = external_batteries_provenance(live, ""), live
    elif (
        live.get("not_measured_code") == NO_BATTERIES_TREE
        and isinstance(results, dict)
        and not validate_external_batteries(results)
    ):
        prov, corp = results[EXTERNAL_BATTERIES], results["corpora"][EXTERNAL_BATTERIES]
    else:
        return unknown
    return {
        "status": "measured",
        "repository": prov["repository"],
        "commit_sha": prov["commit_sha"],
        "module_count": prov["module_count"],
        "rejected": corp["rejected"],
        "distinct_rejection_blockers": len(prov["rejection_blockers"]),
        "top_rejection_blockers": [
            {"blocker": k, "count": v, "share_of_rejected": _share(v, corp["rejected"])}
            for k, v in sorted(prov["rejection_blockers"].items(), key=lambda kv: (-kv[1], kv[0]))[
                :RATCHET_TOP_BLOCKERS
            ]
        ],
    }


def count_mutant_guard_pins(path: Path) -> int:
    """Count the executable `#guard` commands in a Lean source file.

    `--` line comments, (nested) `/- ... -/` block comments and string literals are
    stripped first, so a pin quoted in a docstring or commented out does not count:
    only commands the elaborator runs do. `#guard_msgs` is not `#guard`. A multi-line
    pin counts once (its continuation lines do not start with `#guard`), and a missing
    file counts 0 pins, which the ratchet floor then reports.
    """
    if not path.is_file():
        return 0
    text = path.read_text(encoding="utf-8")
    kept: list[str] = []
    i, n, block_depth, in_string = 0, len(text), 0, False
    while i < n:
        ch = text[i]
        if block_depth:
            if text.startswith("/-", i):
                block_depth, i = block_depth + 1, i + 2
            elif text.startswith("-/", i):
                block_depth, i = block_depth - 1, i + 2
            else:
                kept.append(ch if ch == "\n" else " ")
                i += 1
        elif in_string:
            if ch == "\\":
                kept.append(" ")
                i += 2  # an escape sequence never closes the literal
            else:
                if ch == '"':
                    in_string = False
                kept.append(ch if ch in ('"', "\n") else " ")
                i += 1
        elif text.startswith("/-", i):
            block_depth, i = 1, i + 2
        elif text.startswith("--", i):
            nl = text.find("\n", i)
            i = n if nl == -1 else nl
        else:
            if ch == '"':
                in_string = True
            kept.append(ch)
            i += 1
    return len(re.findall(r"(?m)^[ \t]*#guard\b", "".join(kept)))


def ratchet_report(rep: dict[str, Any], root_dir: Path = ROOT_DIR, results: Any = None) -> dict[str, Any]:
    """Machine-readable H1 coverage summary (`benchmarks/h1_coverage_ratchet.json`).

    Deterministic for a given tree: it carries no date or HEAD, so `--check` compares it
    byte-for-byte with the committed file. The external Batteries entry comes from the
    results document (`results`, by default the committed file), which `--check` has
    compared with the live measurement whenever a Batteries tree is present.
    """
    if results is None:
        results = _load_json(root_dir / "scripts" / "lcnf_coverage_results.json")
    corpora: dict[str, Any] = {}
    for label, cfg in H1_COVERAGE_RATCHET["corpora"].items():
        counts = _ratchet_counts(rep, cfg["source"], results)
        cname, sname = cfg["source"]
        entry: dict[str, Any] = {"source": cname if sname is None else f"{cname}.{sname}"}
        if counts is None:
            entry["measurement_source"] = "not_measured"
        else:
            tot = counts["total_declarations"]
            entry.update(counts)
            entry.update({
                "proved_share": _share(counts["proved"], tot),
                "lowered_unproved_share": _share(counts["lowered_unproved"], tot),
                "rejected_share": _share(counts["rejected"], tot),
            })
        floor_p, floor_t = cfg["proved_share_floor"]
        entry["ratchet"] = {
            "proved_share_floor": {"proved": floor_p, "total_declarations": floor_t},
            "max_lowered_unproved": cfg["max_lowered_unproved"],
        }
        corpora[label] = entry
    spec_path = root_dir / SPEC_LOCKED_PATH
    return {
        "schemaVersion": "turbo-lean-h1-coverage-ratchet-v1",
        "leaf_id": "H1.4",
        "toolchain": PINNED_TOOLCHAIN,
        "spec_locked": {
            "path": SPEC_LOCKED_PATH,
            "pinned_sha256": SPEC_LOCKED_SHA256,
            "actual_sha256": sha256_file(spec_path) if spec_path.is_file() else "",
        },
        "mutant_kill_matrix": {
            "record_file": MUTANT_PIN_FILE,
            "guard_pins": count_mutant_guard_pins(root_dir / MUTANT_PIN_FILE),
            "mechanism": (
                "executable #guard pins over the real lowering, elaborated on every"
                " lake build of the LeanNative library; the external matrix harness"
                " rides the driver slice"
            ),
            "ratchet": {"min_guard_pins": MUTANT_GUARD_PIN_FLOOR},
        },
        "audited_theorem_floor": AUDITED_THEOREM_FLOOR,
        "lcnf_constructor_matrix": {
            **rep["lcnf_constructor_matrix"]["summary"],
            "ratchet": dict(H1_COVERAGE_RATCHET["matrix"]),
        },
        "corpora": corpora,
        "external_batteries": _ratchet_external_batteries(rep, results),
    }


def check_coverage_ratchet(doc: dict[str, Any], committed: Any) -> list[str]:
    """Fail closed when proof coverage regresses or the committed summary is stale."""
    errors: list[str] = []
    spec = doc["spec_locked"]
    if spec["actual_sha256"] != spec["pinned_sha256"]:
        errors.append(
            f"{spec['path']} drifted: pinned sha256={spec['pinned_sha256']} actual={spec['actual_sha256']!r}"
        )
    m = doc["lcnf_constructor_matrix"]
    if m["lowered_unproved"] > m["ratchet"]["max_lowered_unproved"]:
        errors.append(
            f"Ratchet: matrix lowered_unproved={m['lowered_unproved']} exceeds "
            f"{m['ratchet']['max_lowered_unproved']}"
        )
    if m["proved"] < m["ratchet"]["min_proved"]:
        errors.append(f"Ratchet: matrix proved={m['proved']} below {m['ratchet']['min_proved']}")
    mk = doc["mutant_kill_matrix"]
    pins = mk.get("guard_pins")
    mk_ratchet = mk.get("ratchet")
    pin_floor = mk_ratchet.get("min_guard_pins") if isinstance(mk_ratchet, dict) else None
    if not (type(pins) is int and type(pin_floor) is int and pins >= 0 and pin_floor > 0):
        errors.append(
            f"Ratchet: mutant_kill_matrix guard_pins={pins!r} / min_guard_pins={pin_floor!r} "
            "must be a non-negative count under a positive integer floor"
        )
    elif pins < pin_floor:
        errors.append(
            f"Ratchet: mutant_kill_matrix guard_pins={pins} in {mk.get('record_file')} "
            f"dropped below the floor of {pin_floor}"
        )
    for label, entry in doc["corpora"].items():
        if entry.get("measurement_source") == "not_measured":
            errors.append(f"Ratchet: corpus `{label}` ({entry['source']}) was not measured live")
            continue
        floor = entry["ratchet"]["proved_share_floor"]
        counts = [entry.get(f) for f in ("total_declarations", "proved", "lowered_unproved")]
        floors = [floor.get("proved"), floor.get("total_declarations"), entry["ratchet"].get("max_lowered_unproved")]
        if not all(type(v) is int and v >= 0 for v in counts + floors):
            errors.append(f"Ratchet: corpus `{label}` ({entry['source']}) has non-integer or negative counts/bounds")
            continue
        if entry["total_declarations"] <= 0 or floor["total_declarations"] <= 0:
            # 0/0 would pass the cross-multiplied floor (0 * t < p * 0 is False).
            errors.append(
                f"Ratchet: corpus `{label}` ({entry['source']}) has total_declarations="
                f"{entry['total_declarations']} (floor {floor['total_declarations']}); an empty corpus "
                f"cannot satisfy proved_share_floor"
            )
            continue
        if entry["proved"] * floor["total_declarations"] < floor["proved"] * entry["total_declarations"]:
            errors.append(
                f"Ratchet: corpus `{label}` proved share {entry['proved']}/{entry['total_declarations']} "
                f"dropped below {floor['proved']}/{floor['total_declarations']}"
            )
        if entry["lowered_unproved"] > entry["ratchet"]["max_lowered_unproved"]:
            errors.append(
                f"Ratchet: corpus `{label}` lowered_unproved={entry['lowered_unproved']} exceeds "
                f"{entry['ratchet']['max_lowered_unproved']}"
            )
    if committed is None:
        errors.append(f"Missing committed ratchet summary: {RATCHET_FILE.relative_to(ROOT_DIR)}")
    elif committed != doc:
        errors.append(
            f"{RATCHET_FILE.relative_to(ROOT_DIR)} differs from the live ratchet summary; "
            "regenerate with `python3 scripts/lcnf_coverage.py --write-results`"
        )
    return errors


def _load_committed_ratchet(path: Path = RATCHET_FILE) -> Any:
    if not path.is_file():
        return None
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except json.JSONDecodeError:
        return {"malformed": True}


class TestLcnfCoverage(unittest.TestCase):
    def test_live_coverage_report_and_invariants(self) -> None:
        chk = check_coverage_report(ROOT_DIR, require_results=True)
        self.assertTrue(chk["ok"], chk["errors"])
        rep = chk["report"]
        self.assertEqual(rep["schemaVersion"], "turbo-lean-lcnf-coverage-v2-live")
        self.assertEqual(rep["leaf_id"], "H1.0")
        summary = rep["lcnf_constructor_matrix"]["summary"]
        rows = rep["lcnf_constructor_matrix"]["rows"]
        self.assertEqual(summary["total"], len(rows))
        self.assertEqual(
            summary["total"],
            summary["proved"] + summary["lowered_unproved"] + summary["rejected"],
        )
        bat = rep["corpora"]["std_init_and_c2"]
        self.assertEqual(bat["measurement_source"], "live_invocation")
        ext = rep["corpora"][EXTERNAL_BATTERIES]
        self.assertIn(ext["measurement_source"], ("live_invocation", "not_measured"))
        if ext["measurement_source"] == "not_measured":
            self.assertEqual(ext["not_measured_code"], NO_BATTERIES_TREE)
            self.assertIn(EXTERNAL_BATTERIES, chk["offline_verified_corpora"])
        self.assertGreater(bat["total_declarations"], 0)
        self.assertEqual(
            bat["total_declarations"],
            bat["proved"] + bat["lowered_unproved"] + bat["rejected"],
        )

    def test_json_corpus_numbers_come_from_live_measurement(self) -> None:
        # (a): `--json` must emit the same live measurement `--check` performs, never
        # stored constants. Every measured corpus carries measurement_source=live_invocation.
        proc = subprocess.run(
            [sys.executable, str(Path(__file__).resolve()), "--json"],
            capture_output=True,
            text=True,
            timeout=3600,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr[-2000:])
        data = json.loads(proc.stdout)
        for cname in ("std_init_and_c2", "c1_corpus"):
            corp = data["corpora"][cname]
            self.assertEqual(
                corp.get("measurement_source"),
                "live_invocation",
                f"corpus `{cname}` was not measured live in this invocation",
            )
        prov = data.get("measurement_provenance", {})
        self.assertIn("command", prov)
        self.assertIn("date_utc", prov)
        self.assertIn("revisions", prov)

    def test_unmeasured_corpus_carries_no_number(self) -> None:
        # (c): a corpus that cannot be measured is `not_measured` with a reason and no
        # declaration counts; that is honest output, so `--check` accepts it, but the
        # corpus never carries a stored fallback number.
        corp = measure_con_leche(ROOT_DIR)
        self.assertEqual(corp["measurement_source"], "not_measured")
        self.assertTrue(corp["reason"])
        for field in ("total_declarations", "proved", "lowered_unproved", "rejected"):
            self.assertNotIn(field, corp)
        rep = build_coverage_report(ROOT_DIR)
        self.assertEqual(rep["corpora"]["con_leche_h3_benchmark"]["measurement_source"], "not_measured")
        named = check_coverage_report(ROOT_DIR, rep)
        self.assertTrue(named["ok"], named["errors"])

    def test_not_measured_corpus_without_reason_fails_check(self) -> None:
        rep = build_coverage_report(ROOT_DIR)
        rep["corpora"]["con_leche_h3_benchmark"] = {"measurement_source": "not_measured"}
        chk = check_coverage_report(ROOT_DIR, rep)
        self.assertFalse(chk["ok"])
        self.assertTrue(any("con_leche_h3_benchmark" in e and "reason" in e for e in chk["errors"]))

    def test_con_leche_numbers_come_from_the_named_olean_tree(self) -> None:
        # (c): when a prebuilt pinned con-leche tree is named, its totals must come from
        # running the lowerer over it in this invocation, not from a stored table.
        import unittest.mock as mock

        with tempfile.TemporaryDirectory(prefix="cl-tree-") as tmp:
            root = Path(tmp)
            (root / ".git").mkdir()
            lib = root / "lib" / "lean" / "ConLeche" / "Kernel"
            lib.mkdir(parents=True)
            for name in ("Name", "Expr", "NatOpPins"):
                (lib / f"{name}.olean").write_bytes(b"")
            saved = os.environ.get("TURBO_CON_LECHE_OLEANS")
            os.environ["TURBO_CON_LECHE_OLEANS"] = str(root / "lib" / "lean")
            try:
                with mock.patch.object(
                    sys.modules[__name__], "_run_audit_driver", return_value=(100, 7, 11, 82, 4)
                ) as run, mock.patch.object(
                    sys.modules[__name__], "_git_head", return_value=PINNED_CON_LECHE_REV
                ), mock.patch.dict(
                    sys.modules[__name__].CON_LECHE_PINNED_MODULE_COUNTS, {PINNED_CON_LECHE_REV: 2}
                ):
                    corp = measure_con_leche(ROOT_DIR)
            finally:
                if saved is None:
                    os.environ.pop("TURBO_CON_LECHE_OLEANS", None)
                else:
                    os.environ["TURBO_CON_LECHE_OLEANS"] = saved
        self.assertEqual(corp["measurement_source"], "live_invocation")
        self.assertEqual(
            (corp["total_declarations"], corp["proved"], corp["lowered_unproved"], corp["rejected"]),
            (100, 7, 11, 82),
        )
        self.assertEqual(corp["commit_sha"], PINNED_CON_LECHE_REV)
        self.assertEqual(corp["module_count"], 2)
        self.assertEqual(corp["expected_module_count"], 2)
        self.assertEqual(corp["exclusion"]["excluded_modules"], ["ConLeche.Kernel.NatOpPins"])
        self.assertTrue(corp["exclusion"]["reason"])
        run.assert_called_once()
        # NatOpPins is excluded by name from the measured module set.
        self.assertNotIn("ConLeche.Kernel.NatOpPins", run.call_args.args[1])

    def test_not_measured_corpus_with_counts_fails_check(self) -> None:
        rep = build_coverage_report(ROOT_DIR)
        rep["corpora"]["con_leche_h3_benchmark"] = {
            "measurement_source": "not_measured",
            "reason": "test",
            "total_declarations": 14415,
        }
        chk = check_coverage_report(ROOT_DIR, rep)
        self.assertFalse(chk["ok"])
        self.assertTrue(any("con_leche_h3_benchmark" in e and "counts" in e for e in chk["errors"]))

    def test_detects_corrupted_corpus_total(self) -> None:
        rep = build_coverage_report(ROOT_DIR)
        rep["corpora"]["std_init_and_c2"]["rejected"] += 3
        chk = check_coverage_report(ROOT_DIR, rep)
        self.assertFalse(chk["ok"])
        self.assertTrue(any("std_init_and_c2" in e for e in chk["errors"]))

    def test_detects_bridge_digest_drift(self) -> None:
        import shutil

        with tempfile.TemporaryDirectory(prefix="lcnf-cov-") as tmp:
            root = Path(tmp)
            for rel in TRACKED_BRIDGE_FILES:
                src = ROOT_DIR / rel
                dst = root / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(src, dst)
            target = root / "lean/LeanNative/IR/Bridge.lean"
            target.write_text(target.read_text(encoding="utf-8") + "\n-- drift\n", encoding="utf-8")
            chk = check_coverage_report(root)
            self.assertFalse(chk["ok"])
            self.assertTrue(any("digest mismatch" in e for e in chk["errors"]))

    def test_executes_live_lean_lowerer_on_corpora(self) -> None:
        live = execute_live_lean_audit(ROOT_DIR)
        self.assertTrue(live["executed"], live)
        self.assertEqual(live["toolchain"], PINNED_TOOLCHAIN)
        for cname in ("std_init_and_c2", "c1_corpus"):
            corp = live[cname]
            self.assertGreater(corp["total_declarations"], 0, cname)
            self.assertEqual(
                corp["total_declarations"],
                corp["proved"] + corp["lowered_unproved"] + corp["rejected"],
                cname,
            )

    def test_con_leche_tree_is_discovered_where_the_bridge_builds_it(self) -> None:
        import unittest.mock as mock

        saved = os.environ.pop(CON_LECHE_OLEANS_ENV, None)
        try:
            with tempfile.TemporaryDirectory(prefix="cl-root-") as tmp:
                root = Path(tmp)
                self.assertIsNone(_con_leche_olean_root(root))
                lib = (
                    root / "verification" / "con-leche-bridge" / ".lake" / "packages"
                    / "con-leche" / ".lake" / "build" / "lib" / "lean"
                )
                lib.mkdir(parents=True)
                (lib / ".git").mkdir()  # stand-in for the checkout root marker
                self.assertEqual(_con_leche_olean_root(root), lib)
                # The env var overrides the default when both exist.
                other = root / "other"
                other.mkdir()
                os.environ[CON_LECHE_OLEANS_ENV] = str(other)
                self.assertEqual(_con_leche_olean_root(root), other)
                del os.environ[CON_LECHE_OLEANS_ENV]
                # An explicitly named path that does not exist means "no tree", not
                # a silent fallback to some other checkout.
                os.environ[CON_LECHE_OLEANS_ENV] = str(root / "gone")
                self.assertIsNone(_con_leche_olean_root(root))
        finally:
            os.environ.pop(CON_LECHE_OLEANS_ENV, None)
            if saved is not None:
                os.environ[CON_LECHE_OLEANS_ENV] = saved

    def test_cold_tree_builds_the_lean_library_once(self) -> None:
        # A clean CI checkout has no lean/.lake; the script must build what it imports.
        import unittest.mock as mock

        with tempfile.TemporaryDirectory(prefix="cold-lean-") as tmp:
            lean = Path(tmp) / "lean"
            lean.mkdir()
            with mock.patch.object(sys.modules[__name__], "subprocess") as sp:
                sp.run.return_value = mock.Mock(returncode=0, stdout="", stderr="")
                _ensure_lean_build(Path(tmp))
                self.assertEqual(sp.run.call_count, 1)
                self.assertEqual(sp.run.call_args.args[0], ["lake", "build", "LeanNative.IR.Bridge"])
                # A warm tree with the imported olean present is left alone.
                bridge = lean / ".lake" / "build" / "lib" / "lean" / "LeanNative" / "IR" / "Bridge.olean"
                bridge.parent.mkdir(parents=True)
                bridge.write_bytes(b"")
                _ensure_lean_build(Path(tmp))
                self.assertEqual(sp.run.call_count, 1)

    def test_detects_live_execution_count_mismatch(self) -> None:
        rep = build_coverage_report(ROOT_DIR)
        rep["corpora"]["c1_corpus"]["proved"] -= 1
        rep["corpora"]["c1_corpus"]["lowered_unproved"] += 1
        chk = check_coverage_report(ROOT_DIR, rep, verify_live=True)
        self.assertFalse(chk["ok"])
        self.assertTrue(any("live execution mismatch" in e for e in chk["errors"]))

    def test_never_classifies_more_than_six_join_points_without_running_lowerer(self) -> None:
        # Point 1: declarations with >6 join points must never skip the lowerer and be
        # classified as proved/rejected by a module-name heuristic. Either the lowerer
        # runs on them or they are reported in their own `not_evaluated` class.
        lean_dir = ROOT_DIR / "lean"
        _ensure_lean_build(ROOT_DIR)
        env = _lean_env()
        # A declaration in a `batch_*` module with >6 join points that applies a closure
        # parameter (which the real lowerer rejects; string literals lower since H3.2-S1).
        # Under the old `jps > 6` shortcut on `batch_*`, this is misclassified as `proved`
        # without running the lowerer!
        bad_many_jps = (
            "namespace batch_99\n"
            "@[export batch_99_bad]\n"
            "def bad_many_jps (f : UInt64 → UInt64) (x : UInt64) : UInt64 :=\n"
            "  let j1 := if x == 1 then 10 else 11\n"
            "  let j2 := if x == 2 then j1 + 1 else j1 + 2\n"
            "  let j3 := if x == 3 then j2 + 1 else j2 + 2\n"
            "  let j4 := if x == 4 then j3 + 1 else j3 + 2\n"
            "  let j5 := if x == 5 then j4 + 1 else j4 + 2\n"
            "  let j6 := if x == 6 then j5 + 1 else j5 + 2\n"
            "  let j7 := if x == 7 then j6 + 1 else j6 + 2\n"
            "  if j7 == 0 then f x else f j7\n"
            "end batch_99\n"
        )
        with tempfile.TemporaryDirectory(prefix="lcnf-jp6-") as tmp:
            root = Path(tmp)
            lf = root / "batch_99.lean"
            lf.write_text(bad_many_jps, encoding="utf-8")
            subprocess.run(
                ["lean", f"--root={root}", "-o", str(root / "batch_99.olean"), str(lf)],
                cwd=str(lean_dir),
                env=env,
                check=True,
                capture_output=True,
                text=True,
            )
            counts = _run_audit_driver(
                ROOT_DIR, _lean_audit_driver_for_modules(["batch_99"]), [str(root)]
            )
        self.assertEqual(counts[1], 0, f"unlowerable batch_99 decl with >6 join points was counted as proved: {counts}")
        self.assertGreaterEqual(counts[3], 1, f"expected rejected >= 1 from real lowerer: {counts}")
        self.assertNotIn('startsWith "batch_"', _LEAN_AUDIT_DRIVER_HEAD)
        self.assertNotIn("jps > 6", _LEAN_AUDIT_DRIVER_HEAD)

    def test_check_is_a_gate_against_committed_results_file(self) -> None:
        # Point 2: `--check` must compare the live measurement against the committed
        # `scripts/lcnf_coverage_results.json` written by `--write-results`, failing
        # with the corpus name and both sets of counts when they differ, and reporting
        # unmeasured corpora (con-leche in CI) as skipped while ignoring unknown
        # external Batteries.
        results_path = ROOT_DIR / "scripts" / "lcnf_coverage_results.json"
        self.assertTrue(results_path.is_file(), f"missing committed baseline {results_path}")
        baseline = json.loads(results_path.read_text(encoding="utf-8"))
        self.assertEqual(baseline.get("toolchain"), PINNED_TOOLCHAIN)
        self.assertTrue(baseline.get("measured_source_commit"))
        self.assertNotIn("con_leche_h3_benchmark", baseline.get("corpora", {}))

        rep = build_coverage_report(ROOT_DIR)
        chk_ok = check_coverage_report(ROOT_DIR, rep, results=baseline)
        self.assertTrue(chk_ok["ok"], chk_ok["errors"])
        self.assertIn("con_leche_h3_benchmark", chk_ok.get("skipped_corpora", []))

        drifted = json.loads(json.dumps(baseline))
        first_corpus = next(iter(drifted["corpora"]))
        drifted["corpora"][first_corpus]["proved"] += 1
        drifted["corpora"][first_corpus]["rejected"] -= 1
        chk_bad = check_coverage_report(ROOT_DIR, rep, results=drifted)
        self.assertFalse(chk_bad["ok"])
        self.assertTrue(
            any(first_corpus in e and "proved=" in e for e in chk_bad["errors"]),
            chk_bad["errors"],
        )

    # ------------------------------------------------------------------
    # H1.0a-V (split V): nested baseline validation. `--check` must gate
    # every defined measured field at every nesting level of
    # scripts/lcnf_coverage_results.json, not only the top-level corpus
    # fields, and the file itself must fail closed on invalid sums, wrong
    # types, and dishonest not_measured stubs.
    # ------------------------------------------------------------------

    def _v_fake_live_report(self) -> dict[str, Any]:
        # Live-report corpora shaped like build_coverage_report output and
        # derived FROM the committed baseline so top-level fields agree by
        # construction. Mock fixture: no Lean execution is involved here.
        results_path = ROOT_DIR / "scripts" / "lcnf_coverage_results.json"
        baseline = json.loads(results_path.read_text(encoding="utf-8"))
        corpora: dict[str, Any] = {}
        for cname, entry in baseline["corpora"].items():
            corp: dict[str, Any] = {"measurement_source": "live_invocation"}
            corp.update({f: entry[f] for f in RESULT_FIELDS if f in entry})
            if "rejected_not_lowered_reason" in entry:
                corp["rejected_not_lowered_reason"] = entry["rejected_not_lowered_reason"]
            if "subcorpora" in entry:
                corp["subcorpora"] = json.loads(json.dumps(entry["subcorpora"]))
            corpora[cname] = corp
        corpora[EXTERNAL_BATTERIES] = {  # the CI shape: no Batteries tree, verified offline
            "measurement_source": "not_measured",
            "not_measured_code": NO_BATTERIES_TREE,
            "reason": "no built Batteries tree (test fixture)",
        }
        corpora["con_leche_h3_benchmark"] = {
            "measurement_source": "not_measured",
            "reason": "no prebuilt pinned con-leche tree (test fixture)",
        }
        return {
            "bridge_source_digests": {
                rel: {"pinned_sha256": sha, "actual_sha256": sha, "matches": True}
                for rel, sha in TRACKED_BRIDGE_FILES.items()
            },
            "lcnf_constructor_matrix": {
                "rows": [],
                "summary": {"total": 0, "proved": 0, "lowered_unproved": 0, "rejected": 0},
            },
            "corpora": corpora,
        }

    def _v_committed_baseline(self) -> dict[str, Any]:
        results_path = ROOT_DIR / "scripts" / "lcnf_coverage_results.json"
        return json.loads(results_path.read_text(encoding="utf-8"))

    def test_check_accepts_valid_unchanged_results_file(self) -> None:
        # Control: the committed baseline against a live report derived from
        # it must pass, and the honest skip bookkeeping is preserved.
        chk = check_coverage_report(ROOT_DIR, self._v_fake_live_report(), results=self._v_committed_baseline())
        self.assertTrue(chk["ok"], chk["errors"])
        self.assertIn("con_leche_h3_benchmark", chk["skipped_corpora"])
        self.assertNotIn("external_batteries", chk["skipped_corpora"])
        self.assertEqual(chk["offline_verified_corpora"], [EXTERNAL_BATTERIES])

    def test_check_rejects_arbitrary_nested_subcorpus_mutation(self) -> None:
        # The reproduced defect: mutating `subcorpora.std_init_data.proved`
        # 16 -> 17 in the committed file passed `--check` because only
        # top-level fields were compared. Every defined measured field at
        # every nesting level must be gated: mutate each nested field in
        # turn and demand a named failure.
        baseline = self._v_committed_baseline()
        rep = self._v_fake_live_report()
        nested = {
            cname: corp["subcorpora"]
            for cname, corp in baseline["corpora"].items()
            if isinstance(corp, dict) and "subcorpora" in corp
        }
        self.assertTrue(nested, "committed baseline has no nested subcorpora to test")
        for cname, subs in nested.items():
            for sname, sc in subs.items():
                for f in RESULT_FIELDS:
                    drifted = json.loads(json.dumps(baseline))
                    drifted["corpora"][cname]["subcorpora"][sname][f] += 1
                    chk = check_coverage_report(ROOT_DIR, rep, results=drifted)
                    self.assertFalse(
                        chk["ok"],
                        f"nested mutation {cname}.subcorpora.{sname}.{f} passed --check",
                    )
                    self.assertTrue(
                        any(sname in e and f in e for e in chk["errors"]),
                        f"no named error for {cname}.subcorpora.{sname}.{f}: {chk['errors']}",
                    )
                if "rejected_not_lowered_reason" in sc:
                    drifted = json.loads(json.dumps(baseline))
                    drifted["corpora"][cname]["subcorpora"][sname]["rejected_not_lowered_reason"] = "drifted_reason"
                    chk = check_coverage_report(ROOT_DIR, rep, results=drifted)
                    self.assertFalse(
                        chk["ok"],
                        f"nested reason mutation {cname}.subcorpora.{sname} passed --check",
                    )
                    self.assertTrue(
                        any(
                            sname in e and "rejected_not_lowered_reason" in e for e in chk["errors"]
                        ),
                        f"no named error for {cname}.subcorpora.{sname}.rejected_not_lowered_reason: {chk['errors']}",
                    )

    def test_check_rejects_nested_drift_even_when_parent_sums_compensated(self) -> None:
        # Sharpest form of the defect: the file's internal sums stay valid and
        # every top-level field still matches the live report; only a nested
        # comparison can notice one declaration moved between subcorpora.
        baseline = self._v_committed_baseline()
        rep = self._v_fake_live_report()
        cname = "std_init_and_c2"
        self.assertIn(cname, baseline["corpora"])
        self.assertIn("subcorpora", baseline["corpora"][cname])
        drifted = json.loads(json.dumps(baseline))
        a, b = sorted(drifted["corpora"][cname]["subcorpora"])[:2]
        drifted["corpora"][cname]["subcorpora"][a]["proved"] += 1
        drifted["corpora"][cname]["subcorpora"][a]["lowered_unproved"] -= 1
        drifted["corpora"][cname]["subcorpora"][b]["proved"] -= 1
        drifted["corpora"][cname]["subcorpora"][b]["lowered_unproved"] += 1
        chk = check_coverage_report(ROOT_DIR, rep, results=drifted)
        self.assertFalse(chk["ok"], "sum-consistent nested drift passed --check")
        self.assertTrue(
            any("subcorpus" in e and a in e for e in chk["errors"]),
            chk["errors"],
        )
        self.assertTrue(
            any("subcorpus" in e and b in e for e in chk["errors"]),
            chk["errors"],
        )

    def test_check_rejects_missing_and_extra_subcorpora_in_results_file(self) -> None:
        baseline = self._v_committed_baseline()
        rep = self._v_fake_live_report()
        cname = next(c for c, corp in baseline["corpora"].items() if "subcorpora" in corp)
        subs = baseline["corpora"][cname]["subcorpora"]
        missing = json.loads(json.dumps(baseline))
        dropped = sorted(subs)[0]
        del missing["corpora"][cname]["subcorpora"][dropped]
        chk = check_coverage_report(ROOT_DIR, rep, results=missing)
        self.assertFalse(chk["ok"], "subcorpus missing from the results file passed --check")
        self.assertTrue(
            any(dropped in e and "missing" in e for e in chk["errors"]),
            chk["errors"],
        )
        extra = json.loads(json.dumps(baseline))
        extra["corpora"][cname]["subcorpora"]["surprise_corpus"] = json.loads(
            json.dumps(rep["corpora"][cname]["subcorpora"][sorted(subs)[0]])
        )
        chk_extra = check_coverage_report(ROOT_DIR, rep, results=extra)
        self.assertFalse(chk_extra["ok"], "extra subcorpus in the results file passed --check")
        self.assertTrue(
            any("surprise_corpus" in e for e in chk_extra["errors"]),
            chk_extra["errors"],
        )

    def test_results_file_validation_rejects_invalid_sums_types_and_schema(self) -> None:
        # The committed file itself must fail closed, independent of any live
        # comparison, on invalid sums, wrong types, and schema drift.
        baseline = self._v_committed_baseline()
        self.assertEqual(validate_results_document(baseline), [])

        top_sum = json.loads(json.dumps(baseline))
        top_sum["corpora"]["c1_corpus"]["total_declarations"] += 5
        errs = validate_results_document(top_sum)
        self.assertTrue(any("c1_corpus" in e and "sum" in e for e in errs), errs)

        nested_sum = json.loads(json.dumps(baseline))
        nested_sum["corpora"]["std_init_and_c2"]["subcorpora"]["std_init_data"]["total_declarations"] += 5
        errs = validate_results_document(nested_sum)
        self.assertTrue(any("subcorpora" in e and "sums to" in e for e in errs), errs)

        missing_field = json.loads(json.dumps(baseline))
        del missing_field["corpora"]["c1_corpus"]["proved"]
        errs = validate_results_document(missing_field)
        self.assertTrue(any("c1_corpus" in e and "proved" in e and "missing" in e for e in errs), errs)

        for bad in ("782", 782.0, True):
            wrong_type = json.loads(json.dumps(baseline))
            wrong_type["corpora"]["c1_corpus"]["proved"] = bad
            errs = validate_results_document(wrong_type)
            self.assertTrue(
                any("c1_corpus" in e and "integer" in e for e in errs),
                f"type {type(bad).__name__} not rejected: {errs}",
            )

        non_dict = json.loads(json.dumps(baseline))
        non_dict["corpora"]["c1_corpus"] = 42
        errs = validate_results_document(non_dict)
        self.assertTrue(errs)

        bad_subs = json.loads(json.dumps(baseline))
        bad_subs["corpora"]["std_init_and_c2"]["subcorpora"] = ["std_init_data"]
        errs = validate_results_document(bad_subs)
        self.assertTrue(any("subcorpora" in e for e in errs), errs)

        schema = json.loads(json.dumps(baseline))
        schema["schemaVersion"] = "v0"
        errs = validate_results_document(schema)
        self.assertTrue(any("schemaVersion" in e for e in errs), errs)

    def test_check_fail_closed_on_malformed_results_file(self) -> None:
        # `--check` must return named errors for a malformed file, never crash.
        rep = self._v_fake_live_report()
        for label, mutate in (
            ("non-dict corpus entry", lambda d: d["corpora"].update({"c1_corpus": 42})),
            (
                "subcorpora list",
                lambda d: d["corpora"]["std_init_and_c2"].update({"subcorpora": ["std_init_data"]}),
            ),
        ):
            drifted = json.loads(json.dumps(self._v_committed_baseline()))
            mutate(drifted)
            chk = check_coverage_report(ROOT_DIR, rep, results=drifted)
            self.assertFalse(chk["ok"], label)
            self.assertTrue(chk["errors"], label)

    def test_results_file_not_measured_stub_is_honest(self) -> None:
        # An explicit `not_measured` entry in the results file is honest only
        # with a reason and no counts, and a live-measured corpus whose
        # baseline is such a stub must fail closed instead of comparing
        # nothing.
        baseline = self._v_committed_baseline()
        rep = self._v_fake_live_report()

        honest = json.loads(json.dumps(baseline))
        honest["corpora"]["con_leche_h3_benchmark"] = {
            "measurement_source": "not_measured",
            "reason": "tree absent",
        }
        self.assertEqual(validate_results_document(honest), [])

        with_counts = json.loads(json.dumps(baseline))
        with_counts["corpora"]["con_leche_h3_benchmark"] = {
            "measurement_source": "not_measured",
            "reason": "x",
            "total_declarations": 5,
        }
        errs = validate_results_document(with_counts)
        self.assertTrue(any("counts" in e for e in errs), errs)

        no_reason = json.loads(json.dumps(baseline))
        no_reason["corpora"]["con_leche_h3_benchmark"] = {"measurement_source": "not_measured"}
        errs = validate_results_document(no_reason)
        self.assertTrue(any("reason" in e for e in errs), errs)

        stubbed = json.loads(json.dumps(baseline))
        stubbed["corpora"]["c1_corpus"] = {"measurement_source": "not_measured", "reason": "stub"}
        chk = check_coverage_report(ROOT_DIR, rep, results=stubbed)
        self.assertFalse(chk["ok"], "live-measured corpus with not_measured baseline stub passed --check")
        self.assertTrue(any("c1_corpus" in e for e in chk["errors"]), chk["errors"])

    def test_check_gate_covers_nested_subcorpora_with_live_report(self) -> None:
        # End-to-end with the real live measurement: the DeepSeek repro (a
        # nested `proved` mutation of the committed baseline) must fail
        # `--check` against the true live report, naming the nested path,
        # while the pristine file keeps passing.
        baseline = self._v_committed_baseline()
        rep = build_coverage_report(ROOT_DIR)
        chk_ok = check_coverage_report(ROOT_DIR, rep, results=baseline)
        self.assertTrue(chk_ok["ok"], chk_ok["errors"])
        drifted = json.loads(json.dumps(baseline))
        subs = drifted["corpora"]["std_init_and_c2"]["subcorpora"]
        target = next(name for name, sc in subs.items() if sc.get("proved", 0) > 0)
        subs[target]["proved"] += 1
        chk_bad = check_coverage_report(ROOT_DIR, rep, results=drifted)
        self.assertFalse(chk_bad["ok"], "nested baseline drift passed the live gate")
        self.assertTrue(
            any("subcorpus" in e and target in e and "proved" in e for e in chk_bad["errors"]),
            chk_bad["errors"],
        )

    def _nested_leaf_like(self, entry: dict[str, Any]) -> dict[str, Any]:
        leaf = {f: entry[f] for f in RESULT_FIELDS}
        leaf["rejected_not_lowered_reason"] = entry["rejected_not_lowered_reason"]
        return leaf

    def test_rejects_unsupported_deeper_subcorpora_in_baseline(self) -> None:
        # H1.0a-V2 defect 1: only one nested level was compared, so a fabricated
        # deeper subcorpus whose counts exactly sum to its parent passed both the
        # results-file validator and `--check`. Deeper nesting is not a supported
        # schema; it must fail closed instead of being silently ignored.
        baseline = self._v_committed_baseline()
        rep = self._v_fake_live_report()
        cname = "std_init_and_c2"
        parent = "std_init_data"
        entry = baseline["corpora"][cname]["subcorpora"][parent]
        entry["subcorpora"] = {"fabricated_leaf": self._nested_leaf_like(entry)}

        errs = validate_results_document(baseline)
        self.assertTrue(
            any(parent in e and "subcorpora" in e and "depth" in e.lower() for e in errs),
            f"deeper subcorpus accepted by results validator: {errs}",
        )
        chk = check_coverage_report(ROOT_DIR, rep, results=baseline)
        self.assertFalse(chk["ok"], "fabricated deeper subcorpus passed --check")
        self.assertTrue(
            any(parent in e and "subcorpora" in e for e in chk["errors"]),
            chk["errors"],
        )

    def test_rejects_unsupported_deeper_subcorpora_in_live_report(self) -> None:
        # A live report must not be able to smuggle an unsupported deeper level
        # past comparison either.
        rep = self._v_fake_live_report()
        parent = "std_init_data"
        entry = rep["corpora"]["std_init_and_c2"]["subcorpora"][parent]
        entry["subcorpora"] = {"fabricated_leaf": self._nested_leaf_like(entry)}
        chk = check_coverage_report(ROOT_DIR, rep, results=self._v_committed_baseline())
        self.assertFalse(chk["ok"], "live deeper subcorpus passed --check")
        self.assertTrue(
            any(parent in e and "subcorpora" in e for e in chk["errors"]),
            chk["errors"],
        )

    def test_nested_missing_extra_type_and_count_fail_closed(self) -> None:
        # Adversarial nested shapes: missing field, extra fabricated depth, wrong
        # type, and a count that breaks the parent sum must each yield a named
        # error, never a silent pass.
        baseline = self._v_committed_baseline()
        cname = "std_init_and_c2"
        parent = "std_init_data"
        mutations: list[tuple[str, dict[str, Any]]] = []

        missing = json.loads(json.dumps(baseline))
        del missing["corpora"][cname]["subcorpora"][parent]["proved"]
        mutations.append(("missing", missing))

        extra = json.loads(json.dumps(baseline))
        entry = extra["corpora"][cname]["subcorpora"][parent]
        entry["subcorpora"] = {"fabricated_leaf": self._nested_leaf_like(entry)}
        mutations.append(("extra-depth", extra))

        wrong_type = json.loads(json.dumps(baseline))
        wrong_type["corpora"][cname]["subcorpora"][parent]["proved"] = "16"
        mutations.append(("type", wrong_type))

        bad_count = json.loads(json.dumps(baseline))
        bad_count["corpora"][cname]["subcorpora"][parent]["total_declarations"] += 1
        mutations.append(("count", bad_count))

        for label, doc in mutations:
            errs = validate_results_document(doc)
            self.assertTrue(errs, f"nested {label} mutation passed results validation")

    def test_measured_baseline_corpus_cannot_be_skipped_as_live_not_measured(self) -> None:
        # H1.0a-V2 defect 2: a baseline entry with measured counts must fail closed
        # when the live report says `not_measured`; it must not be recorded as an
        # honest skip with nothing compared.
        baseline = self._v_committed_baseline()
        rep = self._v_fake_live_report()
        rep["corpora"]["c1_corpus"] = {
            "measurement_source": "not_measured",
            "reason": "test: could not measure live",
        }
        chk = check_coverage_report(ROOT_DIR, rep, results=baseline)
        self.assertFalse(chk["ok"], "measured baseline with live not_measured passed --check")
        self.assertTrue(
            any("c1_corpus" in e and "not_measured" in e for e in chk["errors"]),
            chk["errors"],
        )
        self.assertNotIn("c1_corpus", chk["skipped_corpora"])

    def test_baseline_not_measured_stub_still_skips_when_live_not_measured(self) -> None:
        # Preserve intentionally unmeasured external corpora: an honest
        # `not_measured` baseline stub matching a live `not_measured` report is
        # still a skip, not an error.
        baseline = self._v_committed_baseline()
        baseline["corpora"]["con_leche_h3_benchmark"] = {
            "measurement_source": "not_measured",
            "reason": "external corpus intentionally absent",
        }
        rep = self._v_fake_live_report()
        chk = check_coverage_report(ROOT_DIR, rep, results=baseline)
        self.assertTrue(chk["ok"], chk["errors"])
        self.assertIn("con_leche_h3_benchmark", chk["skipped_corpora"])

    def test_counted_baseline_live_status_truth_table(self) -> None:
        # SUBLEAF STATUS ONLY: for a baseline corpus carrying measured counts,
        # the live entry must be a valid measured entry. The complete truth
        # table: status must be absent/None (the existing measured shape) and
        # measurement_source must be exactly `live_invocation`; `unknown`,
        # `not_measured`, `error`, missing/null, wrong types, and unrecognized
        # values all fail closed. All RESULT_FIELDS must be present integers.
        # A baseline `not_measured` stub matching live `not_measured` remains a
        # legitimate skip (covered by the stub test above).
        baseline = self._v_committed_baseline()
        rep = self._v_fake_live_report()
        valid = json.loads(json.dumps(rep["corpora"]["c1_corpus"]))
        chk_ok = check_coverage_report(ROOT_DIR, rep, results=baseline)
        self.assertTrue(chk_ok["ok"], chk_ok["errors"])

        def entry(**changes: Any) -> dict[str, Any]:
            e = json.loads(json.dumps(valid))
            e.update(changes)
            return e

        def report(e: dict[str, Any]) -> dict[str, Any]:
            r = json.loads(json.dumps(rep))
            r["corpora"]["c1_corpus"] = e
            return r

        invalid: list[tuple[str, dict[str, Any]]] = []
        # Exact review repro shape: a live entry that only says unknown with a
        # reason (the external-corpus shape) must not satisfy a counted baseline.
        invalid.append(
            ("status unknown no counts", report({"status": "unknown", "reason": "review repro"}))
        )
        invalid.append(("status unknown with counts", report(entry(status="unknown"))))
        for label, value in (
            ("status not_measured", "not_measured"),
            ("status error", "error"),
            ("status unrecognized", "mystery"),
            ("status int", 7),
            ("status bool", True),
            ("status list", []),
        ):
            invalid.append((label, report(entry(status=value))))

        missing_source = entry()
        missing_source.pop("measurement_source", None)
        invalid.append(("source missing", report(missing_source)))
        invalid.append(("source null", report(entry(measurement_source=None))))
        invalid.append(("source not_measured", report(entry(measurement_source="not_measured"))))
        invalid.append(("source error", report(entry(measurement_source="error"))))
        invalid.append(("source unrecognized", report(entry(measurement_source="mystery"))))
        for label, value in (
            ("source int", 7),
            ("source bool", True),
            ("source list", []),
            ("source object", {}),
        ):
            invalid.append((label, report(entry(measurement_source=value))))

        for field in RESULT_FIELDS:
            missing_count = entry()
            missing_count.pop(field, None)
            invalid.append((f"count missing {field}", report(missing_count)))
            for label, value in (
                ("str", "1"),
                ("bool", True),
                ("null", None),
                ("float", 1.5),
                ("list", []),
            ):
                invalid.append(
                    (f"count {field} {label}", report(entry(**{field: value})))
                )

        for label, mutant in invalid:
            chk = check_coverage_report(ROOT_DIR, mutant, results=baseline)
            self.assertFalse(chk["ok"], f"{label} passed --check")
            self.assertTrue(
                any("c1_corpus" in e for e in chk["errors"]),
                f"{label}: {chk['errors']}",
            )

    def test_cli_check_rejects_unknown_live_status_for_counted_baseline(self) -> None:
        # CLI-adversarial status injection: drive `main()` with a live report
        # whose counted corpus is marked unknown and require the --check path to
        # return failure with a named error, not exit 0.
        import contextlib
        import io
        import unittest.mock as mock

        rep = self._v_fake_live_report()
        rep["corpora"]["c1_corpus"] = {
            "status": "unknown",
            "reason": "review repro: live status unknown",
        }
        out, err = io.StringIO(), io.StringIO()
        with mock.patch.object(
            sys.modules[__name__], "build_coverage_report", return_value=rep
        ), mock.patch.object(
            sys, "argv", ["lcnf_coverage.py", "--check"]
        ), contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = sys.modules[__name__].main()
        self.assertEqual(rc, 1, f"unknown live status passed CLI --check: {out.getvalue()}")
        self.assertIn("c1_corpus", err.getvalue())
        self.assertIn("status", err.getvalue().lower())

    # ------------------------------------------------------------------
    # H1.0a-S (split S): honest proof classification and fail-closed
    # measurement (DeepSeek soundness findings against the audit driver;
    # same two paths as H1.0a-V, after V).
    # ------------------------------------------------------------------

    def test_cross_module_user_call_is_vacuous_not_rejected(self) -> None:
        # Counterexample (real lowerer, two compiled modules): a declaration in
        # one measured module calling a user function declared in another
        # measured module. The per-module localSet misses the cross-module
        # callee, so the real lowerer fails it as an unsupported call and the
        # driver counts it `rejected`, while the honest classification for a
        # call into a measured corpus declaration is a vacuous local call
        # (`lowered_unproved`) — eval `unsupportedCall` makes the pinned
        # simulation vacuous exactly like the same-module helper case.
        lean_dir = ROOT_DIR / "lean"
        _ensure_lean_build(ROOT_DIR)
        env = _lean_env()
        with tempfile.TemporaryDirectory(prefix="lcnf-xmod-") as tmp:
            root = Path(tmp)
            (root / "SAux.lean").write_text(
                "namespace SAux\n"
                "@[export sa_one]\n"
                "def sa_one (x : UInt64) : UInt64 := x + 1\n"
                "end SAux\n",
                encoding="utf-8",
            )
            (root / "SCaller.lean").write_text(
                "import SAux\n"
                "namespace SCaller\n"
                "@[export sc_two]\n"
                "def sc_two (x : UInt64) : UInt64 := SAux.sa_one x + 1\n"
                "end SCaller\n",
                encoding="utf-8",
            )
            cenv = dict(env)
            cenv["LEAN_PATH"] = str(root)
            for name in ("SAux", "SCaller"):
                subprocess.run(
                    ["lean", f"--root={root}", "-o", str(root / f"{name}.olean"), str(root / f"{name}.lean")],
                    cwd=str(lean_dir),
                    env=cenv,
                    check=True,
                    capture_output=True,
                    text=True,
                )
            counts = _run_audit_driver(
                ROOT_DIR, _lean_audit_driver_for_modules(["SAux", "SCaller"]), [str(root)]
            )
        tot, prv, unp, rej, cyc = counts
        self.assertEqual(tot, 2, counts)
        self.assertEqual(prv, 1, counts)  # the callee itself lowers and proves
        self.assertEqual(unp, 1, counts)  # the cross-module caller is a vacuous local call
        self.assertEqual(rej, 0, counts)  # a corpus-local call is not an unsupported construct
        self.assertEqual(cyc, 0, counts)

    def test_self_call_only_declaration_is_lowered_unproved(self) -> None:
        # Review 074ffbc0 F1: pass 2 counted a lowered declaration whose only
        # local calls are self calls as `proved`, on the strength of the
        # depth-indexed-tables lemma retired with the Proofs/H1 stack. What is
        # left audited is `lowerRealLCNFDecl_sound_rt`, quantified over
        # `FuncsRel` witnesses, and the one audited witness (`funcsRel_empty`)
        # sends every local call, self calls included, to `unsupportedCall`,
        # so no audited theorem covers a run that takes the self call. The
        # non-tail self-call below still lowers per declaration (only the
        # module ingest fails closed on cycles), and must land
        # `lowered_unproved` beside the other vacuous local callers.
        res = measure_fixture_corpus(
            ROOT_DIR,
            "partial def self_nontail (x : UInt64) : UInt64 :=\n"
            "  if x == 0 then 0 else self_nontail (x - 1) + 1\n",
            mod_name="SelfCallFixture",
        )
        self.assertEqual(res["total_declarations"], 1, res)
        self.assertEqual(res["rejected"], 0, res)
        self.assertEqual(res["rejected_not_lowered"], 0, res)
        self.assertEqual(res["proved"], 0, res)
        self.assertEqual(res["lowered_unproved"], 1, res)

    def test_local_call_on_heap_value_is_lowered_unproved(self) -> None:
        # Review F1 (walk completeness): the pass-2 call test is the full
        # `collectLocalCalleesInto` traversal, which descends `.fun` and every
        # RC/mutation continuation (`.inc`/`.dec`/`.del`/`.oset`/`.uset`/`.sset`/
        # `.setTag`) and counts `.pap`/`.const` references beside `.fap`, so a
        # declaration whose run can take a local call never counts `proved`
        # because an instruction preceded the call. This fixture pins the heap
        # shape (an owned Stage-1D record projected and dropped before the
        # call); on today's impure-phase input its call is visible to a
        # `.let`-only walk too, so the pin guards against the audit's input
        # phase moving under it rather than reproducing a live miscount.
        res = measure_fixture_corpus(
            ROOT_DIR,
            "structure HPair where\n"
            "  a : UInt64\n"
            "  b : UInt64\n"
            "\n"
            "def hcallee (x : UInt64) : UInt64 := x + 1\n"
            "\n"
            "def hcaller (x : UInt64) : UInt64 :=\n"
            "  let p := HPair.mk x x\n"
            "  let n := p.a\n"
            "  hcallee n\n",
            mod_name="RcCallFixture",
        )
        self.assertEqual(res["total_declarations"], 2, res)
        self.assertEqual(res["rejected"], 0, res)
        self.assertEqual(res["rejected_not_lowered"], 0, res)
        self.assertEqual(res["proved"], 1, res)  # the callee itself
        self.assertEqual(res["lowered_unproved"], 1, res)  # the caller takes the call

    def test_audit_driver_never_silently_drops_a_module(self) -> None:
        # A module whose IR conversion fails must fail the audit loudly (never
        # `return #[]`), and a module missing from the imported environment
        # must never contribute a silent zero: both would understate the
        # published counts as if the declarations had been measured.
        self.assertNotIn(".error _ => return #[]", _LEAN_AUDIT_DRIVER_HEAD)
        self.assertIn("not found in the imported environment", _LEAN_AUDIT_DRIVER_HEAD)
        # Explicit live runtime failure reproduction: invoking `auditMods` on a
        # module absent from the imported environment must fail closed (non-zero
        # exit naming the missing module), never return 0 declarations.
        _ensure_lean_build(ROOT_DIR)
        missing_mod_driver = _LEAN_AUDIT_DRIVER_HEAD + r"""
unsafe def main (_args : List String) : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot) []
  let env ← importModules #[{ module := `Init.Data.UInt.Basic }] {} (loadExts := true)
  let _ ← auditMods env #[`DoesNotExist.MissingAuditModule]
  IO.println "AUDIT_RESULT:0,0,0,0,0"
"""
        with self.assertRaises(RuntimeError) as ctx:
            _run_audit_driver(ROOT_DIR, missing_mod_driver, [])
        self.assertIn("DoesNotExist.MissingAuditModule", str(ctx.exception))
        self.assertIn("not found in the imported environment", str(ctx.exception))

    def test_results_schema_rejects_missing_corpora_null_empty_subcorpora_and_bad_live_subcorpora(self) -> None:
        # Additional H1.0a-V schema fail-closed edges: missing `corpora` key,
        # explicit `subcorpora: null` / `subcorpora: {}`, and malformed live
        # subcorpora types or sums must all produce named errors, never crash.
        baseline = self._v_committed_baseline()
        no_corpora = json.loads(json.dumps(baseline))
        del no_corpora["corpora"]
        errs = validate_results_document(no_corpora)
        self.assertTrue(any("corpora" in e for e in errs), errs)

        for label, bad_sub in (("null", None), ("empty", {})):
            mut = json.loads(json.dumps(baseline))
            mut["corpora"]["c1_corpus"]["subcorpora"] = bad_sub
            errs = validate_results_document(mut)
            self.assertTrue(any("subcorpora" in e for e in errs), f"{label}: {errs}")

        rep = self._v_fake_live_report()
        rep_bad_type = json.loads(json.dumps(rep))
        rep_bad_type["corpora"]["std_init_and_c2"]["subcorpora"]["std_init_data"]["proved"] = "16"
        chk = check_coverage_report(ROOT_DIR, rep_bad_type, results=baseline)
        self.assertFalse(chk["ok"])
        self.assertTrue(any("std_init_data" in e for e in chk["errors"]), chk["errors"])

        rep_bad_sum = json.loads(json.dumps(rep))
        rep_bad_sum["corpora"]["std_init_and_c2"]["subcorpora"]["std_init_data"]["total_declarations"] += 1
        chk_sum = check_coverage_report(ROOT_DIR, rep_bad_sum, results=baseline)
        self.assertFalse(chk_sum["ok"])
        self.assertTrue(any("std_init_data" in e and "sum" in e for e in chk_sum["errors"]), chk_sum["errors"])

        stub_vs_unknown = json.loads(json.dumps(baseline))
        stub_vs_unknown["corpora"]["external_batteries"] = {
            "measurement_source": "not_measured",
            "reason": "stub",
        }
        rep_unk = json.loads(json.dumps(rep))
        rep_unk["corpora"][EXTERNAL_BATTERIES] = {"status": "unknown", "reason": "test unknown corpus"}
        chk_unk = check_coverage_report(ROOT_DIR, rep_unk, results=stub_vs_unknown)
        self.assertFalse(chk_unk["ok"])
        self.assertTrue(any("external_batteries" in e and "unknown" in e for e in chk_unk["errors"]), chk_unk["errors"])

    def test_corpus_scope_does_not_claim_aux_expansion_it_never_performs(self) -> None:
        # The scope text claimed compiler-generated `_closed` helpers were
        # "expanded by `expandCompilerAuxDecls`", but the measurement filters
        # compiler-generated auxiliary declarations out and never calls that
        # function (only the library's `ingestModuleDeclsWith` does). A scope
        # claim the measurement does not perform is dishonest output.
        self.assertNotIn("expandCompilerAuxDecls", CORPUS_SCOPES["c1_corpus"])

    def test_std_init_and_c2_renamed_and_external_batteries_separate_corpus(self) -> None:
        # Point 3: the corpus holding Init/Std + C2 is named `std_init_and_c2` (not a
        # misleading Batteries name), and external Batteries (H1.0b) is its own top-level
        # corpus: measured live with a blocker breakdown, or offline with no number.
        self.assertIn("std_init_and_c2", CORPUS_SCOPES)
        self.assertEqual(set(CORPUS_SCOPES.keys()), {"std_init_and_c2", "c1_corpus"})
        rep = build_coverage_report(ROOT_DIR)
        corpora = rep["corpora"]
        self.assertIn("std_init_and_c2", corpora)
        ext = corpora[EXTERNAL_BATTERIES]
        self.assertTrue(ext.get("reason") or ext.get("rejection_blockers"))
        if ext["measurement_source"] == "live_invocation":
            self.assertEqual(ext["commit_sha"], PINNED_BATTERIES_REV)
            self.assertEqual(ext["module_count"], BATTERIES_PINNED_MODULE_COUNTS[PINNED_BATTERIES_REV])
            self.assertEqual(sum(ext["rejection_blockers"].values()), ext["rejected"])
        else:
            for field in RESULT_FIELDS:
                self.assertNotIn(field, ext)

    # ------------------------------------------------------------------
    # H1.0b: external Batteries corpus, measured at the pinned revision and
    # verified offline in CI (no network, no Batteries build).
    # ------------------------------------------------------------------

    def _ext_live_from_baseline(self) -> dict[str, Any]:
        base = self._v_committed_baseline()
        rep = self._v_fake_live_report()
        prov = base[EXTERNAL_BATTERIES]
        rep["corpora"][EXTERNAL_BATTERIES] = {
            "measurement_source": "live_invocation",
            **base["corpora"][EXTERNAL_BATTERIES],
            "commit_sha": prov["commit_sha"],
            "module_count": prov["module_count"],
            "rejection_blockers": dict(prov["rejection_blockers"]),
        }
        return rep

    def test_external_batteries_committed_measurement_is_pinned_and_consistent(self) -> None:
        base = self._v_committed_baseline()
        self.assertEqual(validate_external_batteries(base), [])
        corp, prov = base["corpora"][EXTERNAL_BATTERIES], base[EXTERNAL_BATTERIES]
        self.assertGreater(corp["total_declarations"], 0)
        self.assertEqual(prov["commit_sha"], PINNED_BATTERIES_REV)
        self.assertIsNone(_batteries_pin_error(ROOT_DIR))
        self.assertEqual(sum(prov["rejection_blockers"].values()), corp["rejected"])
        ratchet = json.loads(RATCHET_FILE.read_text(encoding="utf-8"))
        self.assertEqual(ratchet["external_batteries"]["status"], "measured")
        self.assertEqual(ratchet["corpora"][EXTERNAL_BATTERIES]["total_declarations"], corp["total_declarations"])

    def test_external_batteries_offline_check_rejects_tampered_baseline(self) -> None:
        rep = self._v_fake_live_report()
        ok = check_coverage_report(ROOT_DIR, rep, results=self._v_committed_baseline())
        self.assertTrue(ok["ok"], ok["errors"])
        mutations: list[tuple[str, Any, str]] = [
            ("commit", lambda d: d[EXTERNAL_BATTERIES].update(commit_sha="0" * 40), "commit_sha"),
            ("modules", lambda d: d[EXTERNAL_BATTERIES].update(module_count=194), "module_count"),
            ("blocker sum", lambda d: d[EXTERNAL_BATTERIES]["rejection_blockers"].update(mutual_cycle=1), "mutual_cycle"),
            ("blocker type", lambda d: d[EXTERNAL_BATTERIES]["rejection_blockers"].update(x="1"), "positive integers"),
            ("extra key", lambda d: d[EXTERNAL_BATTERIES].update(note=1), "unexpected keys"),
            ("no provenance", lambda d: d.pop(EXTERNAL_BATTERIES), "provenance"),
            ("no corpus", lambda d: d["corpora"].pop(EXTERNAL_BATTERIES), "H1.0b"),
            (
                "stub corpus",
                lambda d: d["corpora"].update({EXTERNAL_BATTERIES: {"measurement_source": "not_measured", "reason": "x"}}),
                "H1.0b",
            ),
            ("count drift", lambda d: d["corpora"][EXTERNAL_BATTERIES].update(rejected=1), "sum"),
        ]
        for label, mutate, needle in mutations:
            bad = self._v_committed_baseline()
            mutate(bad)
            chk = check_coverage_report(ROOT_DIR, rep, results=bad)
            self.assertFalse(chk["ok"], label)
            self.assertTrue(any(needle in e for e in chk["errors"]), (label, chk["errors"]))
        # Only the exact no-tree code is an offline skip; any other not_measured fails closed.
        rep_bad = json.loads(json.dumps(rep))
        del rep_bad["corpora"][EXTERNAL_BATTERIES]["not_measured_code"]
        chk = check_coverage_report(ROOT_DIR, rep_bad, results=self._v_committed_baseline())
        self.assertFalse(chk["ok"])
        self.assertEqual(chk["offline_verified_corpora"], [])

    def test_external_batteries_live_measurement_is_compared_with_baseline(self) -> None:
        base = self._v_committed_baseline()
        rep = self._ext_live_from_baseline()
        ok = check_coverage_report(ROOT_DIR, rep, results=base)
        self.assertTrue(ok["ok"], ok["errors"])
        self.assertEqual(ok["offline_verified_corpora"], [])
        drift = json.loads(json.dumps(rep))
        blockers = drift["corpora"][EXTERNAL_BATTERIES]["rejection_blockers"]
        a, b = list(blockers)[:2]
        blockers[a] -= 1
        blockers[b] += 1
        chk = check_coverage_report(ROOT_DIR, drift, results=base)
        self.assertTrue(any("rejection_blockers" in e and "differs" in e for e in chk["errors"]), chk["errors"])
        drift = json.loads(json.dumps(rep))
        drift["corpora"][EXTERNAL_BATTERIES]["proved"] += 1
        drift["corpora"][EXTERNAL_BATTERIES]["rejected"] -= 1
        chk = check_coverage_report(ROOT_DIR, drift, results=base)
        self.assertTrue(any("external_batteries" in e and "proved=" in e for e in chk["errors"]), chk["errors"])

    def test_external_batteries_ratchet_and_results_are_identical_offline_and_live(self) -> None:
        base = self._v_committed_baseline()
        offline, live = self._v_fake_live_report(), self._ext_live_from_baseline()
        for rep in (offline, live):
            rep["lcnf_constructor_matrix"]["summary"] = {"total": 1, "proved": 1, "lowered_unproved": 0, "rejected": 0}
        r_off, r_live = ratchet_report(offline, ROOT_DIR, base), ratchet_report(live, ROOT_DIR, base)
        self.assertEqual(r_off["corpora"][EXTERNAL_BATTERIES], r_live["corpora"][EXTERNAL_BATTERIES])
        self.assertEqual(r_off["external_batteries"], r_live["external_batteries"])
        committed = json.loads(RATCHET_FILE.read_text(encoding="utf-8"))
        self.assertEqual(r_off["external_batteries"], committed["external_batteries"])
        top = r_off["external_batteries"]["top_rejection_blockers"]
        self.assertEqual([t["count"] for t in top], sorted((t["count"] for t in top), reverse=True))
        doc = results_document(offline, ROOT_DIR, previous=base)
        self.assertEqual(doc["corpora"][EXTERNAL_BATTERIES], base["corpora"][EXTERNAL_BATTERIES])
        self.assertEqual(doc[EXTERNAL_BATTERIES], base[EXTERNAL_BATTERIES])
        self.assertEqual(validate_external_batteries(results_document(live, ROOT_DIR)), [])

    def test_external_batteries_measurement_fails_closed_on_drift_wrong_tree_or_partial(self) -> None:
        import shutil
        from unittest import mock

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pkg = root / BATTERIES_PACKAGE_DIR
            pkg.mkdir(parents=True)
            for name in ("lake-manifest.json", "lakefile.toml"):
                shutil.copy(ROOT_DIR / BATTERIES_PACKAGE_DIR / name, pkg / name)
            tree = root / "oleans"
            (tree / "Batteries").mkdir(parents=True)
            (tree / "Batteries.olean").write_bytes(b"")
            (tree / "Batteries" / "Lean.olean").write_bytes(b"")

            def measure(**env: str) -> dict[str, Any]:
                _BATTERIES_CACHE.clear()
                with mock.patch.dict(os.environ, env, clear=False):
                    for k in (BATTERIES_OLEANS_ENV, REQUIRE_EXTERNAL_BATTERIES_ENV):
                        if k not in env:
                            os.environ.pop(k, None)
                    return measure_external_batteries(root)

            absent = measure()
            self.assertEqual(absent["measurement_source"], "not_measured")
            self.assertEqual(absent["not_measured_code"], NO_BATTERIES_TREE)
            self.assertEqual(measure(**{REQUIRE_EXTERNAL_BATTERIES_ENV: "1"})["error_code"], "external_batteries_required")
            self.assertEqual(measure(**{BATTERIES_OLEANS_ENV: str(root / "nope")})["error_code"], "batteries_tree_missing")
            with mock.patch(f"{__name__}._git_head", return_value="f" * 40):
                (tree / ".git").mkdir()
                wrong = measure(**{BATTERIES_OLEANS_ENV: str(tree)})
            self.assertEqual(wrong["error_code"], "batteries_revision_mismatch")
            with mock.patch(f"{__name__}._git_head", return_value=PINNED_BATTERIES_REV):
                partial = measure(**{BATTERIES_OLEANS_ENV: str(tree)})
            self.assertEqual(partial["error_code"], "batteries_module_count_mismatch")
            lakefile = pkg / "lakefile.toml"
            lakefile.write_text(lakefile.read_text(encoding="utf-8").replace(PINNED_BATTERIES_REV, "0" * 40))
            self.assertEqual(measure()["error_code"], "batteries_pin_drift")
        _BATTERIES_CACHE.clear()

    # --- Adversarial review of #521 (W2-H1.0b) regressions ---------------------------

    def test_review521_offline_check_never_verifies_tampered_counts(self) -> None:
        # Blocking 1: a baseline whose provenance is intact but whose corpus counts are
        # malformed was still listed as offline-verified.
        rep = self._v_fake_live_report()
        for label, field, value in (("str", "proved", "59"), ("bool", "rejected_not_lowered", True), ("missing", "proved", None)):
            bad = self._v_committed_baseline()
            if value is None:
                del bad["corpora"][EXTERNAL_BATTERIES][field]
            else:
                bad["corpora"][EXTERNAL_BATTERIES][field] = value
            self.assertTrue(validate_external_batteries(bad), label)
            chk = check_coverage_report(ROOT_DIR, rep, results=bad)
            self.assertFalse(chk["ok"], label)
            self.assertEqual(chk["offline_verified_corpora"], [], label)
            self.assertTrue(any(f"corpora.{EXTERNAL_BATTERIES}" in e and field in e for e in chk["errors"]), chk["errors"])

    def _run_main(self, argv: list[str], **patches: Any) -> tuple[int, str, str]:
        import contextlib
        import io
        from unittest import mock

        out, err = io.StringIO(), io.StringIO()
        m = sys.modules[__name__]
        with contextlib.ExitStack() as stack:
            stack.enter_context(mock.patch.object(sys, "argv", ["lcnf_coverage.py", *argv]))
            for name, value in patches.items():
                stack.enter_context(mock.patch.object(m, name, value))
            stack.enter_context(contextlib.redirect_stdout(out))
            stack.enter_context(contextlib.redirect_stderr(err))
            code = main()
        return code, out.getvalue(), err.getvalue()

    def test_review521_main_offline_check_on_tampered_baseline_fails_without_keyerror(self) -> None:
        # Blocking 1: `main()` raised `KeyError: 'proved'` printing the offline summary
        # when the tampered baseline left the ratchet entry without counts.
        rep = self._v_fake_live_report()
        bad = self._v_committed_baseline()
        bad["corpora"][EXTERNAL_BATTERIES]["proved"] = "59"
        real_check = check_coverage_report
        code, out, err = self._run_main(
            ["--check"],
            check_coverage_report=lambda root, **kw: real_check(root, rep, results=bad),
            _load_json=lambda path: json.loads(json.dumps(bad)),
        )
        self.assertEqual(code, 1)
        self.assertIn("external_batteries=skipped", out)
        self.assertIn("must be an integer", err)
        # Defence in depth: even if a corpus were listed offline-verified while the ratchet
        # entry has no counts, the summary line degrades to an error instead of raising.
        forged = real_check(ROOT_DIR, rep, results=self._v_committed_baseline())
        forged["offline_verified_corpora"] = [EXTERNAL_BATTERIES]
        code, out, _ = self._run_main(
            ["--check"],
            check_coverage_report=lambda root, **kw: forged,
            _load_json=lambda path: None,
        )
        self.assertEqual(code, 1)
        self.assertIn("external_batteries=error (offline baseline unusable)", out)

    def test_review521_zero_total_declarations_cannot_bypass_proved_share_floor(self) -> None:
        # Blocking 2: 0/0 passed `0 * 10658 < 59 * 0` (False) in the ratchet.
        rep = self._v_fake_live_report()
        zero = self._v_committed_baseline()
        zero["corpora"][EXTERNAL_BATTERIES].update(
            total_declarations=0, proved=0, lowered_unproved=0, rejected=0, rejected_not_lowered=0
        )
        zero[EXTERNAL_BATTERIES]["rejection_blockers"] = {}
        self.assertTrue(any("must be > 0" in e for e in validate_external_batteries(zero)))
        chk = check_coverage_report(ROOT_DIR, rep, results=zero)
        self.assertFalse(chk["ok"])
        self.assertEqual(chk["offline_verified_corpora"], [])
        ratchet = ratchet_report(rep, ROOT_DIR, self._v_committed_baseline())
        for label in ratchet["corpora"]:
            doc = json.loads(json.dumps(ratchet))
            doc["corpora"][label].update(total_declarations=0, proved=0, lowered_unproved=0, rejected=0)
            errs = check_coverage_ratchet(doc, doc)
            self.assertTrue(any(f"corpus `{label}`" in e and "total_declarations=0" in e for e in errs), (label, errs))
        doc = json.loads(json.dumps(ratchet))
        doc["corpora"][EXTERNAL_BATTERIES]["proved"] = True
        self.assertTrue(any("non-integer" in e for e in check_coverage_ratchet(doc, doc)))
        # bool provenance integers are rejected too (True == 1 must not pass as a count).
        b = self._v_committed_baseline()
        b[EXTERNAL_BATTERIES]["module_count"] = float(b[EXTERNAL_BATTERIES]["module_count"])
        self.assertTrue(any("module_count" in e for e in validate_external_batteries(b)))
        b = self._v_committed_baseline()
        b[EXTERNAL_BATTERIES]["rejection_blockers"]["mutual_cycle"] = True
        self.assertTrue(validate_external_batteries(b))

    def test_review074ffbc0_mutant_guard_pin_floor_enforced(self) -> None:
        # F4: retiring `scripts/h1_mutant_matrix.py` left the `#guard` pins as the only
        # mutant-kill checks with nothing numeric over them, so a commit deleting pins
        # passed `--check`. The ratchet now publishes the live pin count of
        # MUTANT_PIN_FILE under a floor that fails closed, like the corpus floors.
        rep = self._v_fake_live_report()
        ratchet = ratchet_report(rep, ROOT_DIR, self._v_committed_baseline())
        low = json.loads(json.dumps(ratchet))
        low["mutant_kill_matrix"]["guard_pins"] = 0
        errs = [e for e in check_coverage_ratchet(low, low) if "mutant_kill_matrix" in e]
        self.assertTrue(
            any("below the floor" in e for e in errs),
            f"a sub-floor pin count must fail the ratchet; got {errs}",
        )
        # The boundary: one below the floor fails, the exact floor passes.
        low["mutant_kill_matrix"]["guard_pins"] = MUTANT_GUARD_PIN_FLOOR - 1
        self.assertTrue(any("below the floor" in e for e in check_coverage_ratchet(low, low)))
        low["mutant_kill_matrix"]["guard_pins"] = MUTANT_GUARD_PIN_FLOOR
        self.assertFalse([e for e in check_coverage_ratchet(low, low) if "mutant_kill_matrix" in e])
        # The live summary carries the counter's answer over the real pin file and
        # satisfies the committed floor.
        mk = ratchet["mutant_kill_matrix"]
        self.assertEqual(mk["guard_pins"], count_mutant_guard_pins(ROOT_DIR / MUTANT_PIN_FILE))
        self.assertGreaterEqual(mk["guard_pins"], MUTANT_GUARD_PIN_FLOOR)
        self.assertFalse(
            [e for e in check_coverage_ratchet(ratchet, ratchet) if "mutant_kill_matrix" in e]
        )
        # Count/bound strictness, like the corpus floors: bools, strings, None and a
        # missing ratchet block are named errors, never a pass.
        for bad in (True, "15", None):
            doc = json.loads(json.dumps(ratchet))
            doc["mutant_kill_matrix"]["guard_pins"] = bad
            self.assertTrue(
                any("mutant_kill_matrix" in e for e in check_coverage_ratchet(doc, doc)), bad
            )
        doc = json.loads(json.dumps(ratchet))
        del doc["mutant_kill_matrix"]["ratchet"]
        self.assertTrue(any("mutant_kill_matrix" in e for e in check_coverage_ratchet(doc, doc)))
        # The counter reads elaborated commands only: a pin quoted in a doc block,
        # commented out, or inside a string literal does not count; `#guard_msgs` is
        # not `#guard`; an indented pin counts and a multi-line pin counts once.
        with tempfile.TemporaryDirectory() as td:
            sample = Path(td) / "Pins.lean"
            sample.write_text(
                "/-! every pin is a `#guard`\n"
                "#guard quoted-in-doc-block\n"
                "/- nested\n#guard still-commented\n-/ -/\n"
                "-- #guard commented-out\n"
                "#guard live1\n"
                "  #guard live2_indented\n"
                "#guard live3_spans\n"
                "  two_lines\n"
                "#guard_msgs in\n"
                'def s := "\n#guard inside-a-string"\n'
                "#guard live4\n",
                encoding="utf-8",
            )
            self.assertEqual(count_mutant_guard_pins(sample), 4)
            self.assertEqual(count_mutant_guard_pins(Path(td) / "Absent.lean"), 0)

    def test_review521_batteries_pin_error_parses_lake_files_structurally(self) -> None:
        # Blocking 3: substring matching on `lakefile.toml` and unvalidated manifest shape.
        import shutil

        src = ROOT_DIR / BATTERIES_PACKAGE_DIR
        good_manifest = (src / "lake-manifest.json").read_text(encoding="utf-8")
        good_lakefile = (src / "lakefile.toml").read_text(encoding="utf-8")
        manifest_obj = json.loads(good_manifest)
        other = "0" * 40

        def pkg_with(manifest: Any = None, lakefile: str | None = None) -> str | None:
            with tempfile.TemporaryDirectory() as tmp:
                pkg = Path(tmp) / BATTERIES_PACKAGE_DIR
                pkg.mkdir(parents=True)
                shutil.copy(src / "lake-manifest.json", pkg / "lake-manifest.json")
                shutil.copy(src / "lakefile.toml", pkg / "lakefile.toml")
                if manifest is not None:
                    (pkg / "lake-manifest.json").write_text(
                        manifest if isinstance(manifest, str) else json.dumps(manifest), encoding="utf-8"
                    )
                if lakefile is not None:
                    (pkg / "lakefile.toml").write_text(lakefile, encoding="utf-8")
                return _batteries_pin_error(Path(tmp))

        self.assertIsNone(pkg_with())

        def pkgs(*entries: Any) -> dict[str, Any]:
            return {**manifest_obj, "packages": list(entries)}

        good_pkg = manifest_obj["packages"][0]
        manifest_cases = {
            "not an object": [1, 2],
            "packages not a list": {**manifest_obj, "packages": {"batteries": good_pkg}},
            "package not an object": pkgs(good_pkg, "batteries"),
            "rev not a string": pkgs({**good_pkg, "rev": 7}),
            "two revisions": pkgs(good_pkg, {**good_pkg, "rev": other}),
            "drifted": pkgs({**good_pkg, "rev": other}),
            "no batteries": pkgs(),
            "malformed json": "{",
        }
        for label, manifest in manifest_cases.items():
            msg = pkg_with(manifest=manifest)
            self.assertIsNotNone(msg, label)
            self.assertIn("lake-manifest.json", msg, label)
            self.assertNotIn("lakefile.toml", msg, label)
        self.assertIn("7", pkg_with(manifest=pkgs({**good_pkg, "rev": 7})))
        lakefile_cases = {
            # The old substring check accepted the pin in a comment or another table.
            "pin only in comment": good_lakefile.replace(f'rev = "{PINNED_BATTERIES_REV}"', f'rev = "{other}"')
            + f'\n# rev = "{PINNED_BATTERIES_REV}"\n',
            "pin on another require": good_lakefile.replace(PINNED_BATTERIES_REV, other)
            + f'\n[[require]]\nname = "aesop"\ngit = "https://example.invalid/aesop"\nrev = "{PINNED_BATTERIES_REV}"\n',
            "drifted": good_lakefile.replace(PINNED_BATTERIES_REV, other),
            "no require": 'name = "c2-batteries"\n',
            "rev not a string": good_lakefile.replace(f'"{PINNED_BATTERIES_REV}"', "7"),
            "malformed toml": "[[require]\n",
        }
        for label, lakefile in lakefile_cases.items():
            msg = pkg_with(lakefile=lakefile)
            self.assertIsNotNone(msg, label)
            self.assertIn("lakefile.toml", msg, label)
            self.assertNotIn("lake-manifest.json", msg, label)

    def test_review521_ratchet_external_batteries_follows_live_measurement(self) -> None:
        # Blocking 4: with `results=None`, a live corpus' counts were paired with the
        # committed (stale) blockers/metadata.
        live = self._ext_live_from_baseline()
        live["lcnf_constructor_matrix"]["summary"] = {"total": 1, "proved": 1, "lowered_unproved": 0, "rejected": 0}
        ext = live["corpora"][EXTERNAL_BATTERIES]
        ext["rejection_blockers"] = {"new blocker `_`": ext["rejected"] - ext["rejected_not_lowered"]} | (
            {"mutual_cycle": ext["rejected_not_lowered"]} if ext["rejected_not_lowered"] else {}
        )
        ext["module_count"] = 196
        r = ratchet_report(live, ROOT_DIR)  # results=None: committed file is on disk
        eb = r["external_batteries"]
        self.assertEqual(eb["module_count"], 196)
        self.assertEqual(eb["distinct_rejection_blockers"], len(ext["rejection_blockers"]))
        self.assertEqual(eb["top_rejection_blockers"][0]["blocker"], "new blocker `_`")
        self.assertEqual(eb["rejected"], r["corpora"][EXTERNAL_BATTERIES]["rejected"])
        # Offline (no tree), the validated committed measurement is used even when results=None.
        offline = self._v_fake_live_report()
        offline["lcnf_constructor_matrix"]["summary"] = live["lcnf_constructor_matrix"]["summary"]
        committed = json.loads(RATCHET_FILE.read_text(encoding="utf-8"))
        self.assertEqual(ratchet_report(offline, ROOT_DIR)["external_batteries"], committed["external_batteries"])
        # Any other non-live state is unknown, not the stale committed block.
        err = json.loads(json.dumps(offline))
        err["corpora"][EXTERNAL_BATTERIES] = {"measurement_source": "error", "error_code": "x", "reason": "x"}
        self.assertEqual(ratchet_report(err, ROOT_DIR)["external_batteries"]["status"], "unknown")
        bad_live = json.loads(json.dumps(live))
        bad_live["corpora"][EXTERNAL_BATTERIES]["rejection_blockers"] = ["x"]
        self.assertEqual(ratchet_report(bad_live, ROOT_DIR)["external_batteries"]["status"], "unknown")

    def test_review521_malformed_live_rejection_blockers_are_named_errors(self) -> None:
        live = self._ext_live_from_baseline()
        for bad in (["mutual_cycle"], "x", {"x": "3"}, {"x": True}, {"x": None}):
            rep = json.loads(json.dumps(live))
            rep["corpora"][EXTERNAL_BATTERIES]["rejection_blockers"] = bad
            chk = check_coverage_report(ROOT_DIR, rep, results=self._v_committed_baseline())
            self.assertFalse(chk["ok"], bad)
            self.assertTrue(any("rejection_blockers must map" in e for e in chk["errors"]), (bad, chk["errors"]))

    def test_review521_relative_batteries_oleans_env_finds_ancestor_git(self) -> None:
        from unittest import mock

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pkg = root / BATTERIES_PACKAGE_DIR
            pkg.mkdir(parents=True)
            for name in ("lake-manifest.json", "lakefile.toml"):
                (pkg / name).write_text((ROOT_DIR / BATTERIES_PACKAGE_DIR / name).read_text(encoding="utf-8"))
            checkout = root / "batteries"
            tree = checkout / ".lake" / "build" / "lib" / "lean"
            tree.mkdir(parents=True)
            (checkout / ".git").mkdir()
            (tree / "Batteries.olean").write_bytes(b"")
            seen: list[Path] = []

            def head(p: Path) -> str:
                seen.append(p)
                return PINNED_BATTERIES_REV

            cwd = os.getcwd()
            _BATTERIES_CACHE.clear()
            try:
                os.chdir(tree)
                with mock.patch.dict(os.environ, {BATTERIES_OLEANS_ENV: "."}), mock.patch(
                    f"{__name__}._git_head", side_effect=head
                ):
                    os.environ.pop(REQUIRE_EXTERNAL_BATTERIES_ENV, None)
                    res = measure_external_batteries(root)
            finally:
                os.chdir(cwd)
                _BATTERIES_CACHE.clear()
            self.assertEqual([p.resolve() for p in seen], [checkout.resolve()])
            self.assertEqual(res["error_code"], "batteries_module_count_mismatch")

    def test_rejection_blocker_normalization_erases_names(self) -> None:
        self.assertEqual(normalize_rejection_blocker("mutual_cycle"), "mutual_cycle")
        self.assertEqual(
            normalize_rejection_blocker("lowerer:[lean-native] Unsupported constructor `Foo.bar`"),
            "Unsupported constructor `_`",
        )
        self.assertEqual(
            normalize_rejection_blocker(
                "lowerer:[lean-native] unsupported self-tail recursion in A.b._at_.C.spec_0: no qualified loop lowering"
            ),
            "unsupported self-tail recursion in _: no qualified loop lowering",
        )
        out = "AUDIT_REJECT:mutual_cycle\nAUDIT_REJECT:lowerer:x `a`\nAUDIT_REJECT:lowerer:x `b`\nAUDIT_RESULT:3,0,0,3,1\n"
        self.assertEqual(list(parse_rejection_blockers(out).items()), [("x `_`", 2), ("mutual_cycle", 1)])

    def test_con_leche_reports_natoppins_exclusion_and_rejects_partial_tree(self) -> None:
        # Point 4: con-leche output must state the NatOpPins exclusion and its reason
        # with the module count, record how many modules were found against how many
        # the pinned revision has, and report `not_measured` with a reason when they
        # differ.
        import unittest.mock as mock

        with tempfile.TemporaryDirectory(prefix="cl-partial-") as tmp:
            root = Path(tmp)
            (root / ".git").mkdir()
            lib = root / "lib" / "lean" / "ConLeche" / "Kernel"
            lib.mkdir(parents=True)
            for name in ("Name", "Expr", "NatOpPins"):
                (lib / f"{name}.olean").write_bytes(b"")
            saved = os.environ.get("TURBO_CON_LECHE_OLEANS")
            os.environ["TURBO_CON_LECHE_OLEANS"] = str(root / "lib" / "lean")
            try:
                with mock.patch.object(
                    sys.modules[__name__], "_run_audit_driver", return_value=(100, 7, 11, 82, 4)
                ) as run, mock.patch.object(
                    sys.modules[__name__], "_git_head", return_value=PINNED_CON_LECHE_REV
                ):
                    partial_corp = measure_con_leche(ROOT_DIR)
            finally:
                if saved is None:
                    os.environ.pop("TURBO_CON_LECHE_OLEANS", None)
                else:
                    os.environ["TURBO_CON_LECHE_OLEANS"] = saved
        self.assertEqual(partial_corp["measurement_source"], "not_measured")
        self.assertEqual(partial_corp.get("module_count"), 2)
        self.assertEqual(partial_corp.get("expected_module_count"), 102)
        self.assertIn("NatOpPins", partial_corp.get("reason", ""))
        self.assertIn("exclusion", partial_corp)
        self.assertIn("ConLeche.Kernel.NatOpPins", partial_corp["exclusion"]["excluded_modules"])
        self.assertTrue(partial_corp["exclusion"]["reason"])
        for field in RESULT_FIELDS:
            self.assertNotIn(field, partial_corp)
        run.assert_not_called()

    def test_fixture_corpus_counts_change_when_declaration_added_and_no_hardcoded_totals(self) -> None:
        # Point 5: a small fixture corpus is measured live, changed by adding a
        # declaration the lowerer rejects, and the counts are seen to change; test
        # methods must not hardcode historical corpus totals (1805, 902, 1704, 782).
        import inspect

        src_live = inspect.getsource(TestLcnfCoverage.test_live_coverage_report_and_invariants)
        src_exec = inspect.getsource(TestLcnfCoverage.test_executes_live_lean_lowerer_on_corpora)
        for num in ("1805", "1704", "902", "782"):
            self.assertNotIn(num, src_live + src_exec, f"hardcoded historical total {num} remains in test")

        base = measure_fixture_corpus(
            ROOT_DIR,
            "@[export fix_ok]\ndef fix_ok (x : UInt64) : UInt64 := x + 1\n",
        )
        grown = measure_fixture_corpus(
            ROOT_DIR,
            "@[export fix_ok]\ndef fix_ok (x : UInt64) : UInt64 := x + 1\n"
            "@[export fix_bad]\ndef fix_bad (f : UInt64 → UInt64) (x : UInt64) : UInt64 := f x\n",
        )
        self.assertGreater(grown["total_declarations"], base["total_declarations"])
        self.assertGreater(grown["rejected"], base["rejected"])
        self.assertEqual(grown["proved"], base["proved"])

    def test_con_leche_unmapped_pinned_revision_is_named_error(self) -> None:
        # Round-2 Point 1 (case 1): pinned con-leche revision missing from
        # CON_LECHE_PINNED_MODULE_COUNTS -> named error and non-zero exit.
        import unittest.mock as mock

        m = sys.modules[__name__]
        self.assertIn(PINNED_CON_LECHE_REV, getattr(m, "CON_LECHE_PINNED_MODULE_COUNTS", {}))
        _CON_LECHE_CACHE.clear()
        with mock.patch.object(m, "PINNED_CON_LECHE_REV", "deadbeef" * 5):
            unmapped = measure_con_leche(ROOT_DIR)
            chk_unmapped = check_coverage_report(
                ROOT_DIR,
                {**build_coverage_report(ROOT_DIR), "corpora": {"con_leche_h3_benchmark": unmapped}},
            )
        self.assertEqual(unmapped.get("measurement_source"), "error")
        self.assertEqual(unmapped.get("error_code"), "unmapped_pinned_con_leche_revision")
        self.assertFalse(chk_unmapped["ok"])
        self.assertTrue(
            any("unmapped_pinned_con_leche_revision" in e for e in chk_unmapped["errors"]),
            chk_unmapped["errors"],
        )

    def test_con_leche_full_tree_module_count_mismatch_is_named_error(self) -> None:
        # Round-2 Point 1 (case 2): a full built tree at the pinned revision whose
        # module count differs from CON_LECHE_PINNED_MODULE_COUNTS[rev] -> named error, non-zero exit.
        import unittest.mock as mock

        m = sys.modules[__name__]
        self.assertTrue(hasattr(m, "CON_LECHE_PINNED_MODULE_COUNTS"))
        with tempfile.TemporaryDirectory(prefix="cl-full-mismatch-") as tmp:
            root = Path(tmp)
            (root / ".git").mkdir()
            build_dir = root / ".lake" / "build"
            lib = build_dir / "lib" / "lean"
            (lib / "ConLeche" / "Kernel").mkdir(parents=True)
            for name in ("Name", "Expr", "NatOpPins"):
                (lib / "ConLeche" / "Kernel" / f"{name}.olean").write_bytes(b"")
            (build_dir / "bin").mkdir(parents=True)
            (build_dir / "bin" / "con-leche").write_bytes(b"")
            saved = os.environ.get(CON_LECHE_OLEANS_ENV)
            os.environ[CON_LECHE_OLEANS_ENV] = str(lib)
            try:
                _CON_LECHE_CACHE.clear()
                with mock.patch.object(
                    m, "_git_head", return_value=PINNED_CON_LECHE_REV
                ), mock.patch.dict(m.CON_LECHE_PINNED_MODULE_COUNTS, {PINNED_CON_LECHE_REV: 3}):
                    full_mismatch = measure_con_leche(ROOT_DIR)
            finally:
                if saved is None:
                    os.environ.pop(CON_LECHE_OLEANS_ENV, None)
                else:
                    os.environ[CON_LECHE_OLEANS_ENV] = saved
        self.assertEqual(full_mismatch.get("measurement_source"), "error")
        self.assertEqual(full_mismatch.get("error_code"), "con_leche_module_count_mismatch")
        chk_mismatch = check_coverage_report(
            ROOT_DIR,
            {**build_coverage_report(ROOT_DIR), "corpora": {"con_leche_h3_benchmark": full_mismatch}},
        )
        self.assertFalse(chk_mismatch["ok"])
        self.assertTrue(
            any("con_leche_module_count_mismatch" in e for e in chk_mismatch["errors"]),
            chk_mismatch["errors"],
        )

    def test_con_leche_absent_or_partial_tree_stays_not_measured(self) -> None:
        # Round-2 Point 1 (case 3): an absent or partial tree stays `not_measured` (exit 0)
        # while CON_LECHE_PINNED_MODULE_COUNTS maps the pinned revision.
        import unittest.mock as mock

        m = sys.modules[__name__]
        self.assertIn(PINNED_CON_LECHE_REV, getattr(m, "CON_LECHE_PINNED_MODULE_COUNTS", {}))
        with tempfile.TemporaryDirectory(prefix="cl-absent-partial-") as tmp:
            root = Path(tmp)
            (root / ".git").mkdir()
            lib = root / ".lake" / "build" / "lib" / "lean"
            (lib / "ConLeche" / "Kernel").mkdir(parents=True)
            for name in ("Name", "Expr", "NatOpPins"):
                (lib / "ConLeche" / "Kernel" / f"{name}.olean").write_bytes(b"")
            saved = os.environ.get(CON_LECHE_OLEANS_ENV)
            try:
                os.environ[CON_LECHE_OLEANS_ENV] = str(lib)
                _CON_LECHE_CACHE.clear()
                with mock.patch.object(m, "_git_head", return_value=PINNED_CON_LECHE_REV):
                    partial = measure_con_leche(ROOT_DIR)
                os.environ[CON_LECHE_OLEANS_ENV] = str(root / "nonexistent")
                _CON_LECHE_CACHE.clear()
                absent = measure_con_leche(ROOT_DIR)
            finally:
                if saved is None:
                    os.environ.pop(CON_LECHE_OLEANS_ENV, None)
                else:
                    os.environ[CON_LECHE_OLEANS_ENV] = saved
        for res in (partial, absent):
            self.assertEqual(res.get("measurement_source"), "not_measured")
            chk = check_coverage_report(
                ROOT_DIR,
                {**build_coverage_report(ROOT_DIR), "corpora": {"con_leche_h3_benchmark": res}},
            )
            self.assertTrue(chk["ok"], chk["errors"])

    def test_results_file_records_measured_source_commit_and_documents_it(self) -> None:
        # Round-2 Point 2: `scripts/lcnf_coverage_results.json` records `measured_source_commit`
        # (not `commit` / `generating_commit`), states in the file and in `--help` that it is
        # the commit of the tree the measurement was taken from, and `--check` does not
        # require it to match `HEAD`.
        results_path = ROOT_DIR / "scripts" / "lcnf_coverage_results.json"
        doc = json.loads(results_path.read_text(encoding="utf-8"))
        self.assertIn("measured_source_commit", doc)
        self.assertNotIn("commit", doc)
        self.assertNotIn("generating_commit", doc)
        self.assertIn("tree the measurement was taken from", doc.get("measured_source_commit_note", ""))

        help_proc = subprocess.run(
            [sys.executable, str(Path(__file__).resolve()), "--help"],
            capture_output=True,
            text=True,
            check=True,
        )
        self.assertIn("measured_source_commit", help_proc.stdout)
        self.assertIn("measurement was taken from", help_proc.stdout)

        rep = build_coverage_report(ROOT_DIR)
        other_commit_doc = json.loads(json.dumps(doc))
        other_commit_doc["measured_source_commit"] = "0123456789abcdef" * 2 + "01234567"
        chk = check_coverage_report(ROOT_DIR, rep, results=other_commit_doc)
        self.assertTrue(chk["ok"], chk["errors"])

    def test_rejected_not_lowered_mutual_cycle_reported_in_json_and_check_output(self) -> None:
        # Round-2 Point 3: declarations in mutual cycles stay counted in `rejected`,
        # and both JSON and `--check` output report per corpus how many of `rejected`
        # were not lowered (`rejected_not_lowered`) and why (`mutual_cycle`).
        mut = measure_fixture_corpus(
            ROOT_DIR,
            "mutual\n"
            "partial def ping (x : UInt64) : UInt64 := if x == 0 then 1 else pong (x - 1)\n"
            "partial def pong (x : UInt64) : UInt64 := if x == 0 then 2 else ping (x - 1)\n"
            "end\n"
            '@[export bad_str]\ndef bad_str (x : UInt64) : String := if x == 0 then "a" else "b"\n',
        )
        self.assertEqual(mut.get("rejected_not_lowered"), 2)
        self.assertEqual(mut.get("rejected_not_lowered_reason"), "mutual_cycle")
        self.assertGreaterEqual(mut["rejected"], 3)

        rep = build_coverage_report(ROOT_DIR)
        for cname in ("std_init_and_c2", "c1_corpus"):
            corp = rep["corpora"][cname]
            self.assertIn("rejected_not_lowered", corp)
            self.assertEqual(corp.get("rejected_not_lowered_reason"), "mutual_cycle")
            self.assertLessEqual(corp["rejected_not_lowered"], corp["rejected"])
        self.assertGreaterEqual(rep["corpora"]["c1_corpus"]["rejected_not_lowered"], 2)

        chk_proc = subprocess.run(
            [sys.executable, str(Path(__file__).resolve()), "--check"],
            capture_output=True,
            text=True,
            timeout=3600,
        )
        self.assertEqual(chk_proc.returncode, 0, chk_proc.stderr)
        self.assertIn("rejected_not_lowered", chk_proc.stdout)
        self.assertIn("mutual_cycle", chk_proc.stdout)

    def test_bridge_source_digests_rejects_spoofed_matches_partial_and_non_dict(self) -> None:
        import shutil

        # Non-dict bridge_source_digests must fail closed.
        for label, bad_digests in (("missing", None), ("list", []), ("str", "ok")):
            rep = self._v_fake_live_report()
            if label == "missing":
                rep.pop("bridge_source_digests", None)
            else:
                rep["bridge_source_digests"] = bad_digests
            chk = check_coverage_report(ROOT_DIR, rep)
            self.assertFalse(chk["ok"], f"{label} bridge_source_digests passed check")
            self.assertTrue(any("bridge_source_digests" in e for e in chk["errors"]), chk["errors"])

        # Empty or partial digest map missing any tracked file must fail closed.
        first_rel = next(iter(TRACKED_BRIDGE_FILES))
        for label, mutate in (
            ("empty", lambda d: d.clear()),
            ("partial", lambda d: d.pop(first_rel)),
        ):
            rep = self._v_fake_live_report()
            mutate(rep["bridge_source_digests"])
            chk = check_coverage_report(ROOT_DIR, rep)
            self.assertFalse(chk["ok"], f"{label} bridge_source_digests passed check")
            self.assertTrue(any(first_rel in e for e in chk["errors"]), chk["errors"])

        # Non-dict entry for a tracked file must fail closed.
        for bad_entry in (True, "deadbeef", ["sha"]):
            rep = self._v_fake_live_report()
            rep["bridge_source_digests"][first_rel] = bad_entry
            chk = check_coverage_report(ROOT_DIR, rep)
            self.assertFalse(chk["ok"], f"non-dict entry {bad_entry!r} passed check")
            self.assertTrue(any(first_rel in e for e in chk["errors"]), chk["errors"])

        # Spoofed `matches: True` with mismatched actual or pinned digests must fail closed.
        rep_bad_actual = self._v_fake_live_report()
        rep_bad_actual["bridge_source_digests"][first_rel] = {
            "pinned_sha256": TRACKED_BRIDGE_FILES[first_rel],
            "actual_sha256": "0" * 64,
            "matches": True,
        }
        chk = check_coverage_report(ROOT_DIR, rep_bad_actual)
        self.assertFalse(chk["ok"], "spoofed matches=True with bad actual_sha256 passed check")
        self.assertTrue(any("digest mismatch" in e and first_rel in e for e in chk["errors"]), chk["errors"])

        rep_bad_pinned = self._v_fake_live_report()
        rep_bad_pinned["bridge_source_digests"][first_rel] = {
            "pinned_sha256": "0" * 64,
            "actual_sha256": "0" * 64,
            "matches": True,
        }
        chk = check_coverage_report(ROOT_DIR, rep_bad_pinned)
        self.assertFalse(chk["ok"], "spoofed matches=True with forged pinned/actual passed check")
        self.assertTrue(any("digest mismatch" in e and first_rel in e for e in chk["errors"]), chk["errors"])

        # Even if caller supplies exact TRACKED_BRIDGE_FILES hashes + matches=True,
        # disk drift must be caught by recomputing sha256 directly.
        with tempfile.TemporaryDirectory(prefix="lcnf-cov-spoof-") as tmp:
            root = Path(tmp)
            for rel in TRACKED_BRIDGE_FILES:
                dst = root / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(ROOT_DIR / rel, dst)
            drifted = root / first_rel
            drifted.write_text(drifted.read_text(encoding="utf-8") + "\n-- spoofed\n", encoding="utf-8")
            chk_disk = check_coverage_report(root, self._v_fake_live_report())
            self.assertFalse(chk_disk["ok"], "disk drift passed check when report forged matches=True")
            self.assertTrue(
                any("digest mismatch" in e and first_rel in e for e in chk_disk["errors"]),
                chk_disk["errors"],
            )

    def test_check_rejects_negative_live_parent_counts(self) -> None:
        # Self-summing negative parent count (proved=-5, lowered_unproved=5, total=0)
        # must fail closed even without a baseline results file.
        rep = self._v_fake_live_report()
        rep["corpora"]["c1_corpus"].update(
            {
                "total_declarations": 0,
                "proved": -5,
                "lowered_unproved": 5,
                "rejected": 0,
                "rejected_not_lowered": 0,
            }
        )
        chk = check_coverage_report(ROOT_DIR, rep)
        self.assertFalse(chk["ok"], "self-summing negative live parent count passed check")
        self.assertTrue(any("c1_corpus" in e and "proved" in e for e in chk["errors"]), chk["errors"])

        # Also rejected when compared against committed baseline.
        chk_with_base = check_coverage_report(ROOT_DIR, rep, results=self._v_committed_baseline())
        self.assertFalse(chk_with_base["ok"])
        self.assertTrue(any("c1_corpus" in e for e in chk_with_base["errors"]), chk_with_base["errors"])

        # Negative rejected_not_lowered or total_declarations must also fail closed.
        for field in RESULT_FIELDS:
            rep_neg = self._v_fake_live_report()
            rep_neg["corpora"]["c1_corpus"][field] = -1
            chk_neg = check_coverage_report(ROOT_DIR, rep_neg)
            self.assertFalse(chk_neg["ok"], f"negative live parent field {field} passed check")
            self.assertTrue(
                any("c1_corpus" in e and field in e for e in chk_neg["errors"]),
                chk_neg["errors"],
            )

    def test_results_entry_allowlists_status_measurement_source_and_reason(self) -> None:
        baseline = self._v_committed_baseline()

        # status: absent or explicit None is accepted for measured entries.
        null_status = json.loads(json.dumps(baseline))
        null_status["corpora"]["c1_corpus"]["status"] = None
        self.assertEqual(validate_results_document(null_status), [])

        # Any non-null status is rejected on measured entries, subcorpora, and not_measured stubs.
        for bad_status in ("unknown", "proved", "error", 1, True):
            mut = json.loads(json.dumps(baseline))
            mut["corpora"]["c1_corpus"]["status"] = bad_status
            errs = validate_results_document(mut)
            self.assertTrue(
                any("c1_corpus" in e and "status" in e for e in errs),
                f"status={bad_status!r} was not rejected: {errs}",
            )

            sub_mut = json.loads(json.dumps(baseline))
            sub_mut["corpora"]["std_init_and_c2"]["subcorpora"]["std_init_data"]["status"] = bad_status
            sub_errs = validate_results_document(sub_mut)
            self.assertTrue(
                any("std_init_data" in e and "status" in e for e in sub_errs),
                f"subcorpus status={bad_status!r} was not rejected: {sub_errs}",
            )

        stub_bad_status = json.loads(json.dumps(baseline))
        stub_bad_status["corpora"]["con_leche_h3_benchmark"] = {
            "measurement_source": "not_measured",
            "reason": "absent",
            "status": "unknown",
        }
        errs = validate_results_document(stub_bad_status)
        self.assertTrue(any("con_leche_h3_benchmark" in e and "status" in e for e in errs), errs)

        # measurement_source: only absent or "not_measured" is allowed.
        for bad_source in ("live_invocation", "error", "unknown", "", None, 42):
            mut = json.loads(json.dumps(baseline))
            mut["corpora"]["c1_corpus"]["measurement_source"] = bad_source
            errs = validate_results_document(mut)
            self.assertTrue(
                any("c1_corpus" in e and "measurement_source" in e for e in errs),
                f"measurement_source={bad_source!r} was not rejected: {errs}",
            )

        # rejected_not_lowered_reason must equal REJECTED_NOT_LOWERED_REASON.
        for bad_reason in ("other_reason", "", None, 123):
            mut = json.loads(json.dumps(baseline))
            mut["corpora"]["c1_corpus"]["rejected_not_lowered_reason"] = bad_reason
            errs = validate_results_document(mut)
            self.assertTrue(
                any("c1_corpus" in e and "rejected_not_lowered_reason" in e for e in errs),
                f"rejected_not_lowered_reason={bad_reason!r} was not rejected: {errs}",
            )
            sub_mut = json.loads(json.dumps(baseline))
            sub_mut["corpora"]["std_init_and_c2"]["subcorpora"]["std_init_data"][
                "rejected_not_lowered_reason"
            ] = bad_reason
            sub_errs = validate_results_document(sub_mut)
            self.assertTrue(
                any("std_init_data" in e and "rejected_not_lowered_reason" in e for e in sub_errs),
                f"subcorpus rejected_not_lowered_reason={bad_reason!r} was not rejected: {sub_errs}",
            )

    def test_check_rejects_missing_matrix_evidence_file(self) -> None:
        rep = self._v_fake_live_report()
        rep["lcnf_constructor_matrix"] = {
            "summary": {"total": 1, "proved": 1, "lowered_unproved": 0, "rejected": 0},
            "rows": [
                {
                    "id": "Fake.missing_evidence",
                    "category": "Code",
                    "construct": "Fake",
                    "status": "proved",
                    "evidence_file": "lean/LeanNative/IR/DoesNotExist.lean",
                    "evidence_symbol": "anything",
                    "notes": "test missing evidence file",
                }
            ],
        }
        chk = check_coverage_report(ROOT_DIR, rep)
        self.assertFalse(chk["ok"], "missing matrix evidence file silently passed check")
        self.assertTrue(
            any("Fake.missing_evidence" in e and "DoesNotExist.lean" in e for e in chk["errors"]),
            chk["errors"],
        )

    def test_matrix_row_status_outside_allowlist_is_rejected(self) -> None:
        import unittest.mock as mock

        m = sys.modules[__name__]
        for bad_status in ("partial", "unknown", "", None):
            bad_row = {
                "id": "Fake.bad_status",
                "category": "Code",
                "construct": "Fake",
                "status": bad_status,
                "evidence_file": "lean/LeanNative/IR/Bridge.lean",
                "evidence_symbol": "ingestLCNFImpureDecl",
                "notes": "invalid status test",
            }
            with mock.patch.object(m, "LCNF_CONSTRUCTOR_MATRIX_SPEC", (bad_row,)):
                with self.assertRaises(ValueError) as ctx:
                    build_coverage_report(ROOT_DIR)
            self.assertIn("Fake.bad_status", str(ctx.exception))
            self.assertIn("invalid status", str(ctx.exception).lower())

            rep = self._v_fake_live_report()
            rep["lcnf_constructor_matrix"] = {
                "summary": {"total": 1, "proved": 1, "lowered_unproved": 0, "rejected": 0},
                "rows": [bad_row],
            }
            chk = check_coverage_report(ROOT_DIR, rep)
            self.assertFalse(chk["ok"], f"report row status={bad_status!r} passed check")
            self.assertTrue(
                any("Fake.bad_status" in e and "invalid status" in e.lower() for e in chk["errors"]),
                chk["errors"],
            )

    def test_audit_driver_missing_or_malformed_result_raises_runtime_error(self) -> None:
        import unittest.mock as mock

        m = sys.modules[__name__]
        # _run_audit_driver exiting 0 without AUDIT_RESULT: must raise RuntimeError, not IndexError.
        with mock.patch.object(
            m.subprocess, "run", return_value=mock.Mock(returncode=0, stdout="ok without marker\n", stderr="")
        ):
            with self.assertRaises(RuntimeError) as ctx:
                _run_audit_driver(ROOT_DIR, "def main : IO Unit := pure ()", [])
        self.assertIn("AUDIT_RESULT", str(ctx.exception))

        # _parse_audit_result_groups (used by execute_live_lean_audit) exiting 0 without AUDIT_RESULT:
        # or with truncated groups must raise RuntimeError, not IndexError.
        for bad_stdout in ("completed with no marker\n", "AUDIT_RESULT:1,1,0,0,0\n", "AUDIT_RESULT:1,2;3,4;5,6\n"):
            with self.assertRaises(RuntimeError) as ctx:
                _parse_audit_result_groups(bad_stdout, "", expected_groups=3)
            self.assertIn("AUDIT_RESULT", str(ctx.exception))



def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--json", action="store_true", help="Emit full coverage report JSON to stdout")
    ap.add_argument(
        "--check",
        action="store_true",
        help=(
            "Verify bridge digests, symbols, and live lowerer counts against "
            "scripts/lcnf_coverage_results.json (`measured_source_commit` records the commit "
            "of the tree the measurement was taken from and is not compared to HEAD)"
        ),
    )
    ap.add_argument(
        "--write-results",
        action="store_true",
        help=(
            "Write the live measurement to scripts/lcnf_coverage_results.json, recording "
            "`measured_source_commit` as the commit of the tree the measurement was taken from"
        ),
    )
    ap.add_argument(
        "--ratchet-report",
        action="store_true",
        help="Emit the H1 coverage ratchet summary JSON (benchmarks/h1_coverage_ratchet.json) to stdout",
    )
    ap.add_argument("--self-test", action="store_true", help="Run embedded unit tests")
    args = ap.parse_args()

    if args.self_test:
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestLcnfCoverage)
        res = unittest.TextTestRunner(verbosity=2).run(suite)
        return 0 if res.wasSuccessful() else 1

    if args.write_results and args.check:
        print("  [ERROR] --write-results and --check are mutually exclusive", file=sys.stderr)
        return 2

    chk = check_coverage_report(ROOT_DIR, require_results=args.check)
    new_results = results_document(chk["report"], ROOT_DIR) if args.write_results else None
    ratchet = ratchet_report(chk["report"], ROOT_DIR, new_results)
    if args.check:
        ratchet_errors = check_coverage_ratchet(ratchet, _load_committed_ratchet())
        chk["errors"].extend(ratchet_errors)
        chk["ok"] = chk["ok"] and not ratchet_errors
    if args.write_results:
        RESULTS_FILE.write_text(
            json.dumps(new_results, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
        )
        print(f"[lcnf-coverage] wrote {RESULTS_FILE.relative_to(ROOT_DIR)}", file=sys.stderr)
        RATCHET_FILE.parent.mkdir(parents=True, exist_ok=True)
        RATCHET_FILE.write_text(json.dumps(ratchet, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(f"[lcnf-coverage] wrote {RATCHET_FILE.relative_to(ROOT_DIR)}", file=sys.stderr)
        if not args.json:
            return 0 if chk["ok"] else 1

    if args.ratchet_report:
        print(json.dumps(ratchet, indent=2, sort_keys=True))
        return 0 if chk["ok"] else 1

    if args.json or not args.check:
        out = dict(chk["report"])
        out["ok"] = chk["ok"]
        out["errors"] = chk["errors"]
        print(json.dumps(out, indent=2, sort_keys=True))
    else:
        ms = chk["report"]["lcnf_constructor_matrix"]["summary"]
        corpora = chk["report"]["corpora"]
        parts = [
            f"[lcnf-coverage] ok={chk['ok']} "
            f"matrix={ms['proved']}/{ms['total']} proved "
            f"({ms['lowered_unproved']} lowered_unproved, {ms['rejected']} rejected)"
        ]
        for label, cname in (
            ("std_init_and_c2", "std_init_and_c2"),
            ("c1", "c1_corpus"),
            ("external_batteries", EXTERNAL_BATTERIES),
            ("con_leche", "con_leche_h3_benchmark"),
        ):
            corp = corpora.get(cname, {})
            base = ratchet["corpora"].get(EXTERNAL_BATTERIES, {})
            if cname in chk["offline_verified_corpora"] and not (
                type(base.get("proved")) is int and type(base.get("total_declarations")) is int
            ):
                parts.append(f"{label}=error (offline baseline unusable)")
            elif cname in chk["offline_verified_corpora"]:
                parts.append(
                    f"{label}={base['proved']}/{base['total_declarations']} proved "
                    f"(offline: committed measurement pinned at {PINNED_BATTERIES_REV[:8]})"
                )
            elif corp.get("measurement_source") == "live_invocation":
                parts.append(
                    f"{label}={corp['proved']}/{corp['total_declarations']} proved "
                    f"(+{corp['lowered_unproved']} vacuous_local_call, "
                    f"{corp['rejected']} rejected incl. "
                    f"rejected_not_lowered={corp['rejected_not_lowered']} "
                    f"[{corp['rejected_not_lowered_reason']}])"
                )
            elif corp.get("measurement_source") == "error":
                parts.append(f"{label}=error ({corp.get('error_code', 'error')})")
            else:
                parts.append(f"{label}=skipped (not measured)")
        print(" ".join(parts))
    if not chk["ok"]:
        for err in chk["errors"]:
            print(f"  [ERROR] {err}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
