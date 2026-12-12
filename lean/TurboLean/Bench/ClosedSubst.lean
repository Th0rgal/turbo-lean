import TurboLean.Checker.ClosedSubst

/-! Vertical Slice 3 (TL-18): Interleaved N-trial benchmark + A/A noise check for `inst0Fast`. -/

namespace TurboLean.Bench.ClosedSubst
open ConLeche TurboLean.Checker.ClosedSubst

def exprSize : Expr → Nat
  | .bvar _ | .sort _ | .const _ _ => 1
  | .app f x | .lam f x | .forallE f x => 1 + exprSize f + exprSize x
  | .letE t v b => 1 + exprSize t + exprSize v + exprSize b

def exprTag : Expr → UInt64
  | .bvar n => 1 + n.toUInt64 | .sort _ => 2 | .const _ _ => 3
  | .app _ _ => 4 | .lam _ _ => 5 | .forallE _ _ => 6 | .letE _ _ _ => 7

def mkBalanced : Nat → Expr → Expr → Expr
  | 0, _, rightLeaf | 1, _, rightLeaf => rightLeaf
  | n + 2, leaf, rightLeaf =>
    let l := (n + 2) / 2
    .app (mkBalanced l leaf leaf) (mkBalanced (n + 2 - l) leaf rightLeaf)

def mkArg (size : Nat) (isOpen : Bool) : Expr :=
  .letE (.sort .zero) (.const "k" [])
    (mkBalanced ((size - 2) / 2) (.const "k" []) (if isOpen then .bvar 1 else .const "k" []))

def mkBody (k : Nat) : Expr :=
  if k == 0 then mkArg 64 false else .lam (.sort .zero) (mkBalanced k (.bvar 1) (.bvar 1))

@[noinline] def timeBatch (f : Expr → Expr → Expr) (arg : Expr)
    (bodies : Array Expr) (iters : Nat) : IO (Nat × UInt64) := do
  let t0 ← IO.monoNanosNow
  let mut acc : UInt64 := 0
  for i in [:iters] do acc := acc + exprTag (f arg (bodies[i &&& 1]!))
  return ((← IO.monoNanosNow) - t0, acc)

structure Case where
  (name category : String) (k argSize iters : Nat) (isOpen isAA : Bool)

def runCase (trials : Nat) (c : Case) : IO UInt64 := do
  let arg := mkArg c.argSize c.isOpen
  let bodies := #[mkBody c.k, mkBody c.k]
  if exprSize arg != c.argSize || closedAt 0 arg == c.isOpen then
    throw <| IO.userError s!"fixture invariant violated for {c.name}"
  let fnA := Expr.inst0
  let fnB := if c.isAA then Expr.inst0 else inst0Fast
  let eqOk := fnA arg (bodies[0]!) == fnB arg (bodies[0]!)
  if !eqOk then throw <| IO.userError s!"structural equality mismatch on {c.name}"
  let mut sink := (← timeBatch fnA arg bodies (max 1 (c.iters / 4))).2 +
    (← timeBatch fnB arg bodies (max 1 (c.iters / 4))).2
  for t in [:trials] do
    let (nsA, nsB, s) ← if t % 2 == 0 then do
      let (a, sa) ← timeBatch fnA arg bodies c.iters; let (b, sb) ← timeBatch fnB arg bodies c.iters
      pure (a, b, sa + sb)
    else do
      let (b, sb) ← timeBatch fnB arg bodies c.iters; let (a, sa) ← timeBatch fnA arg bodies c.iters
      pure (a, b, sa + sb)
    sink := sink + s
    IO.println s!"TRIAL\t{c.name}\t{c.category}\t{c.k}\t{c.argSize}\t{c.iters}\t{eqOk}\t{t}\t{nsA}\t{nsB}"
  return sink

def cases : List Case :=
  ([64, 512, 4096].flatMap fun sz => [1, 8, 64, 512].map fun k =>
    Case.mk s!"closed_k{k}_s{sz}" "repeated_closed" k sz
      (max 8 (min 4000 (400000 / max 1 (k * sz)))) false false) ++ [
    Case.mk "open_k1_s512" "open_arg" 1 512 800 true false,
    Case.mk "open_k8_s512" "open_arg" 8 512 200 true false,
    Case.mk "open_k1_s4096" "open_arg" 1 4096 150 true false,
    Case.mk "open_k8_s4096" "open_arg" 8 4096 40 true false,
    Case.mk "absent_k0_s512" "absent_var" 0 512 2000 false false,
    Case.mk "absent_k0_s4096" "absent_var" 0 4096 400 false false,
    Case.mk "aa_ref_vs_ref_k8_s512" "aa_noise" 8 512 200 false true,
    Case.mk "aa_ref_vs_ref_k64_s512" "aa_noise" 64 512 40 false true]
end TurboLean.Bench.ClosedSubst

def main (args : List String) : IO Unit := do
  let trials := match args with | [n] => (n.toNat?).getD 11 | _ => 11
  let sink ← TurboLean.Bench.ClosedSubst.cases.foldlM
    (fun acc c => return acc + (← TurboLean.Bench.ClosedSubst.runCase trials c)) 0
  IO.println s!"CHECKSUM\t{sink}"
