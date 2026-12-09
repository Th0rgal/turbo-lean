#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

TOOLCHAIN="$(tr -d '[:space:]' < "$ROOT_DIR/lean/lean-toolchain")"
TOOLCHAIN_DIR="leanprover--lean4---${TOOLCHAIN#leanprover/lean4:}"
export PATH="$ROOT_DIR/target/release:$PATH:${ELAN_HOME:-$HOME/.elan}/toolchains/$TOOLCHAIN_DIR/bin:${ELAN_HOME:-$HOME/.elan}/bin:${CARGO_HOME:-$HOME/.cargo}/bin"

SKIP_LAKE_BUILD="${SKIP_LAKE_BUILD:-0}"
SKIP_TRUSTED_CI_VERIFY="${SKIP_TRUSTED_CI_VERIFY:-0}"

TMP_WORK="$(mktemp -d "${TMPDIR:-/tmp}/turbo-ci-verify.XXXXXX")"
trap 'rm -rf "$TMP_WORK"' EXIT
export TMP_WORK

TURBO_BIN="${TURBO_AUDITOR_BIN:-$ROOT_DIR/target/release/turbo-lean}"
if [ ! -x "$TURBO_BIN" ]; then
  TURBO_BIN="$(command -v turbo-lean || true)"
fi
if [ -z "$TURBO_BIN" ] || [ ! -x "$TURBO_BIN" ]; then
  echo "[FAIL] Missing turbo-lean auditor: ${TURBO_AUDITOR_BIN:-$ROOT_DIR/target/release/turbo-lean}" >&2
  exit 1
fi

echo "[1/4] Checking doc & context ratchet (--sync-docs)..."
python3 "$ROOT_DIR/scripts/sync_docs_inventory.py" --check

echo "[2/4] Auditing TurboLean specs & proof modules via turbo-lean audit-spec..."
"$TURBO_BIN" --json audit-spec lean/TurboLean/Spec.lean | python3 -c "import json,sys; d=json.load(sys.stdin); assert d['ok'] and d['vacuous_specs']==0 and d['trivial_specs']==0 and d['tight_specs']==d['total_specs_audited'] and d['tight_specs']==100 and d['total_specs_audited']==100 and len(d.get('droppable_hypotheses',[]))==0 and len(d.get('horizontal_packing_warnings',[]))==0, d; print(f'TurboLean/Spec.lean: {d[\"tight_specs\"]}/{d[\"total_specs_audited\"]} non_vacuous_and_tight (0 warnings, 0 droppable hypotheses)')"

AUDIT_PROOF_FILES=(
  lean/TurboLean/ConLeche.lean
  lean/TurboLean/ElabAudit.lean
  lean/TurboLean/ProvedRuns.lean
  lean/TurboLean/Proofs/KernelElabProofs.lean
  lean/TurboLean/Proofs/ProvedRunsProofs.lean
)
for pf in "${AUDIT_PROOF_FILES[@]}"; do
  if [ ! -f "$pf" ]; then
    echo "[FAIL] Proof file missing: $pf" >&2
    exit 1
  fi
  "$TURBO_BIN" --json audit-spec "$pf" --policy strict-proofs | python3 -c "import json,sys
d = json.load(sys.stdin)
assert (
    d['ok']
    and d['vacuous_specs'] == 0
    and d['trivial_specs'] == 0
    and d['tight_specs'] == d['total_specs_audited']
    and len(d.get('droppable_hypotheses', [])) == 0
    and len(d.get('horizontal_packing_warnings', [])) == 0
), d
print(f\"{d['file']}: {d['tight_specs']}/{d['total_specs_audited']} strict-proofs ok\")"
done

if [ "$SKIP_TRUSTED_CI_VERIFY" != "1" ]; then
  "$TURBO_BIN" --json ci-verify --project-dir lean --mode trusted --receipt "$TMP_WORK/ci-receipt.json" >/dev/null
  rm -f "$TMP_WORK/ci-receipt.json"
fi

echo "[3/4] Building TurboLean (unless SKIP_LAKE_BUILD=1) & verifying AxiomAudit, turbo-lean-native, and kernel gate audit..."
if [ "$SKIP_LAKE_BUILD" != "1" ]; then
  (cd lean && lake build)
fi
./lean/.lake/build/bin/turbo-lean-native self-test
(cd lean && lake env lean --stdin) <<'LEAN'
import TurboLean.Proofs.AxiomAudit
import TurboLean.Tests.ZygoteWorkerSplitPin
import TurboLean.Tests.KernelAuditCtorIdxTests
#eval show IO Unit from do
  let rep := TurboLean.Proofs.verifiedAxiomAuditReport
  if !rep.passed || !rep.forbiddenAxiomsFound.isEmpty then
    throw <| IO.userError s!"TurboLean AxiomAudit failed: {repr rep}"
  IO.println s!"[turbo-lean] AxiomAudit={rep.theoremsAudited} theorems (0 sorryAx, 0 non-standard axioms); ZygoteWorkerSplitPin & KernelAuditCtorIdxTests OK"
LEAN
python3 -m unittest -v "$ROOT_DIR/scripts/test_kernel_gate_audit.py"
python3 "$ROOT_DIR/scripts/bench_mcp_eval.py" --self-test

echo "[4/4] Checking Rust workspace..."
if [ "$SKIP_LAKE_BUILD" != "1" ]; then
  cargo check --locked --release -j 1
else
  cargo metadata --locked --format-version 1 >/dev/null
fi
echo "[turbo-lean] ALL CI VERIFICATION GATES PASSED (0 sorryAx)"
