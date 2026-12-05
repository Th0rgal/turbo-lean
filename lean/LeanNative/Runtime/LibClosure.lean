import LeanNative.Runtime.InitCalls
import Lean.Compiler.NameMangling

/-!
# H3.2-X Slice 10a: module-private library closure (pure admission model)

A call to a non-module constant whose compiled behaviour is its Lean body (`initClassOf = leanBody`:
no `@[extern]`, no `@[implemented_by]`) is admitted by copying that body, and the body of every
library constant it reaches, into the module under a private symbol `_lean_native_lib_<mangle>`.
The copy never links against the stock `l_<mangle>` definition, and a closed term (`_closed`) is
recomputed by its copy on every use instead of being read from a persistent global.

`libClosureAccepts base es` is the admission check the bridge runs on the collected closure: every
entry is `leanBody` and lowered, and every callee of an entry is either handled without a copy
(`base`) or is itself an entry. Anything else rejects the caller (fail-closed).
-/

namespace LeanNative.Runtime

/-- Prefix of every library copy symbol. It starts with `_`, unlike stock (`l_`), `lean_*` runtime
    and `lean_native_*` shim symbols. -/
def libSymbolPrefix : String := "_lean_native_lib_"

/-- Private symbol of the module copy of library constant `n`. -/
def libSymbol (n : Lean.Name) : String := libSymbolPrefix ++ n.mangle ""

/-- Only a constant compiled from its Lean body may be copied. -/
def libCalleeAdmit : InitReason → Bool
  | .leanBody => true
  | _ => false

/-- One collected closure member. -/
structure LibEntry where
  name    : Lean.Name
  reason  : InitReason
  callees : List Lean.Name
  lowered : Bool
  deriving Repr, Inhabited

/-- Admission of a collected closure (`base c`: `c` needs no copy). -/
def libClosureAccepts (base : Lean.Name → Bool) (es : List LibEntry) : Bool :=
  es.all fun e => libCalleeAdmit e.reason && e.lowered &&
    e.callees.all fun c => base c || es.any (·.name == c)

/-- Upper bound on the size of a copied closure. -/
def libClosureMaxSize : Nat := 96

#guard libSymbol `List.range.loop == "_lean_native_lib_List_range_loop"
#guard libClosureAccepts (fun _ => false) [⟨`a, .leanBody, [`b], true⟩, ⟨`b, .leanBody, [], true⟩]
#guard !libClosureAccepts (fun _ => false) [⟨`a, .leanBody, [`b], true⟩]
#guard !libClosureAccepts (fun _ => false) [⟨`a, .implementedBy `a', [], true⟩]
#guard !libClosureAccepts (fun _ => false) [⟨`a, .leanBody, [], false⟩]

end LeanNative.Runtime
