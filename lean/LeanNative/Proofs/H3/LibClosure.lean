import LeanNative.Proofs.H1.RecursionAndJoinPoints
import LeanNative.IR.BridgeHelpers.LibClosureIngest
import LeanNative.Proofs.H3.StrBridge

/-!
# H3.2-X Slice 10a: module-private library closure

A library constant is copied into the module only if it is compiled from its Lean body
(`libCalleeAdmit`, hence no `@[extern]` / `@[implemented_by]`), only together with its whole
transitive closure (`libClosureAccepts`), under a private symbol that is never a stock `l_<c>`
symbol nor a runtime intrinsic (`libSymbol`), and never as a persistent simple ground value
(`libCopyMetadata`). The copies plus the caller form a (possibly recursive) module lowered by
`lowerRealLCNFDecl`, so `H1.lowerRealLCNFRecModule_sound` is the end-to-end theorem
(`lowerRealLCNFDecl_sound_lib`).
-/

namespace LeanNative.Proofs.H3.LibClosure

open Lean Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics
open LeanNative.Runtime
open LeanNative.Proofs.H1 (ModuleCallees lowerRealLCNFRecModule_sound)

/-! ### Private symbols (mutant M6) -/

theorem libSymbol_head (n : Name) : (libSymbol n).toList.head? = some '_' := by
  simp [libSymbol, libSymbolPrefix]

theorem ne_of_head? {s t : String} (h : s.toList.head? ≠ t.toList.head?) : s ≠ t :=
  fun e => h (e ▸ rfl)

/-- A library copy is never the stock `l_<c>` definition it copies. -/
theorem libSymbol_ne_stock (n : Name) (s : String) : libSymbol n ≠ "l_" ++ s :=
  ne_of_head? (by rw [libSymbol_head]; simp)

/-- A library copy is never a `lean_*` runtime or `lean_native_*` shim symbol. -/
theorem libSymbol_ne_lean (n : Name) (s : String) : libSymbol n ≠ "lean_" ++ s :=
  ne_of_head? (by rw [libSymbol_head]; simp)

theorem libSymbol_not_builtin (n : Name) : libSymbol n ∉ builtinCallNames := by
  intro h
  simp only [builtinCallNames, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h <;>
    exact absurd (congrArg (fun s => s.toList.head?) h) (by rw [libSymbol_head]; decide)

/-- Mutant M6: linking the copy under the stock symbol `l_<c>` is not what `libSymbol` produces. -/
def stockSymbol (n : Name) : String := "l_" ++ n.mangle ""

theorem stock_symbol_mutant_killed (n : Name) : libSymbol n ≠ stockSymbol n :=
  libSymbol_ne_stock n _

/-! ### Admission (mutants M1, M2) -/

theorem libCalleeAdmit_iff (r : InitReason) : libCalleeAdmit r = true ↔ r = .leanBody := by
  cases r <;> simp [libCalleeAdmit]

/-- Mutant M2: an `@[implemented_by]` constant is never copied. -/
theorem implementedBy_not_admitted (i : Name) : libCalleeAdmit (.implementedBy i) = false := rfl

/-- An `@[extern]` constant is never copied, with or without a runtime-table symbol. -/
theorem extern_not_admitted (s : String) :
    libCalleeAdmit (.externNotInTable s) = false ∧ libCalleeAdmit (.runtimeTable s) = false :=
  ⟨rfl, rfl⟩

/-- An admitted copy has neither `@[extern]` nor `@[implemented_by]` in the real environment. -/
theorem libCalleeAdmit_noForeign (env : Environment) (c : Name)
    (h : libCalleeAdmit (initReasonOf env c) = true) : hasForeignImpl env c = false := by
  have hr := (libCalleeAdmit_iff _).1 h
  exact initClassOf_leanBody_noForeign env c (by simp [initClassOf, hr, InitReason.cls])

/-- An accepted closure: every member is a lowered `leanBody` constant, and is closed under calls. -/
theorem libClosureAccepts_sound {base : Name → Bool} {es : List LibEntry}
    (h : libClosureAccepts base es = true) :
    ∀ e ∈ es, e.reason = .leanBody ∧ e.lowered = true ∧
      ∀ c ∈ e.callees, base c = true ∨ ∃ e' ∈ es, e'.name = c := by
  intro e he
  have := List.all_eq_true.1 h e he
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at this
  exact ⟨(libCalleeAdmit_iff _).1 this.1.1, this.1.2, this.2⟩

/-- Mutant M2 at closure level: an `@[implemented_by]` member rejects the whole closure. -/
theorem implementedBy_member_rejected (base : Name → Bool) (es : List LibEntry) (e : LibEntry)
    (he : e ∈ es) (i : Name) (hr : e.reason = .implementedBy i) : libClosureAccepts base es = false := by
  cases hacc : libClosureAccepts base es with
  | false => rfl
  | true => have := (libClosureAccepts_sound hacc e he).1; rw [hr] at this; exact nomatch this

/-- A member that does not lower rejects the whole closure (no partial closure). -/
theorem unlowered_member_rejected (base : Name → Bool) (es : List LibEntry) (e : LibEntry)
    (he : e ∈ es) (hl : e.lowered = false) : libClosureAccepts base es = false := by
  cases hacc : libClosureAccepts base es with
  | false => rfl
  | true => have := (libClosureAccepts_sound hacc e he).2.1; rw [hl] at this; exact nomatch this

/-- Mutant M1: checking only the direct callees' admission, not that the closure is closed. -/
def libClosureAcceptsDirectOnly (es : List LibEntry) : Bool :=
  es.all fun e => libCalleeAdmit e.reason && e.lowered

/-- A closure whose member calls an uncopied, unserved constant is rejected. -/
theorem open_closure_rejected (base : Name → Bool) (es : List LibEntry) (e : LibEntry) (he : e ∈ es)
    (c : Name) (hc : c ∈ e.callees) (hb : base c = false) (hn : ∀ e' ∈ es, e'.name ≠ c) :
    libClosureAccepts base es = false := by
  cases hacc : libClosureAccepts base es with
  | false => rfl
  | true =>
    rcases (libClosureAccepts_sound hacc e he).2.2 c hc with h | ⟨e', he', hname⟩
    · rw [hb] at h; exact nomatch h
    · exact absurd hname (hn e' he')

def m1Witness : List LibEntry := [⟨`List.range, .leanBody, [`List.range.loop], true⟩]

/-- Mutant M1 killed: the direct-only check accepts an open closure that `libClosureAccepts` rejects. -/
theorem transitive_mutant_killed :
    libClosureAcceptsDirectOnly m1Witness = true ∧ libClosureAccepts (fun _ => false) m1Witness = false := by
  decide

/-! ### Fresh closed terms (mutant M7) -/

/-- A library copy is never a persistent simple ground value, and carries the private symbol. -/
theorem libCopyMetadata_fresh (m : LCNFDeclMetadata) :
    (libCopyMetadata m).isSimpleGround = false ∧ (libCopyMetadata m).mangledSymbol = libSymbol m.declName :=
  ⟨rfl, rfl⟩

/-- Mutant M7 (a `_closed` copy read from the stock persistent global): the copy's symbol is never
    the stock symbol of the closed term, so a call to it runs the copy's body. -/
theorem closed_copy_not_global (m : LCNFDeclMetadata) :
    (libCopyMetadata m).mangledSymbol ≠ stockSymbol m.declName :=
  stock_symbol_mutant_killed m.declName

/-! ### End-to-end -/

/-- The context maps each copied closure member, and no other name, to the member's private symbol. -/
def LibCalleesWF (ctx : RealBridgeCtx) (copies : List (Decl .impure)) : Prop :=
  ∀ d ∈ copies, ∀ fn, ctx.findLocalCallee? fn = some (libSymbol d.name) ↔ fn = d.name

theorem moduleCallees_lib (ctx : RealBridgeCtx) (copies : List (Decl .impure)) (h : LibCalleesWF ctx copies) :
    ModuleCallees ctx (copies.map fun d => (d, libSymbol d.name)) := by
  intro e he
  rcases List.mem_map.1 he with ⟨d, hd, rfl⟩
  exact ⟨libSymbol_not_builtin d.name, h d hd⟩

/-- H3.2-X 10a declaration theorem: a caller whose library callees are copied as a lowered module
    under their private symbols is reproduced, at every call depth, by its lowered body under the
    copies' `LNIR` table. -/
theorem lowerRealLCNFDecl_sound_lib (fuel : Nat) (ctx : RealBridgeCtx) (copies : List (Decl .impure))
    (ds : List LNIRDecl) (depth : Nat) (decl : Decl .impure) (mangled : String) (d : LNIRDecl)
    (args : List Val) (hst hst' : HeapState) (v : Val) (hwf : LibCalleesWF ctx copies)
    (hmod : lowerRealLCNFModule fuel ctx (copies.map fun c => (c, libSymbol c.name)) = .ok ds)
    (hd : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst
      (recModuleFuncEnv fuel ctx ((copies.map fun c => (c, libSymbol c.name)).map Prod.fst) depth) =
        .ok (v, hst')) :
    evalDeclWith fuel (recFuncTable fuel ds depth) d args hst = .ok (v, hst') :=
  lowerRealLCNFRecModule_sound fuel ctx _ ds depth decl mangled d args hst hst' v
    (moduleCallees_lib ctx copies hwf) hmod hd h_eval

end LeanNative.Proofs.H3.LibClosure

namespace LeanNative.Proofs.H3.LibClosure

open Lean Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics
open LeanNative.Runtime
open LeanNative.Proofs (FuncsRel lowerRealLCNFDecl_sound_with)
open LeanNative.Proofs.H1 (ModuleCallees funcsRel_with)

/-- Library copies over a base (runtime shim) table: at depth `k + 1` every copy runs under the
    depth-`k` table, and every name that is not a copy falls back to the base table. -/
def libRecEnv (fuel : Nat) (ctx : RealBridgeCtx) (base : Name → Option FnSem) (ds : List (Decl .impure)) :
    Nat → Name → Option FnSem
  | 0 => base
  | k + 1 => fun n => (moduleFuncEnvWith fuel ctx (libRecEnv fuel ctx base ds k) ds n).or (base n)

/-- `LNIR` side of `libRecEnv`. -/
def libRecTable (fuel : Nat) (base : FuncTable) (ds : List LNIRDecl) : Nat → FuncTable
  | 0 => base
  | k + 1 => fun s => (moduleFuncTableWith fuel (libRecTable fuel base ds k) ds s).or (base s)

theorem moduleFuncTableWith_isSome_name {fuel : Nat} {inner : FuncTable} :
    ∀ {ds : List LNIRDecl} {s : String}, (moduleFuncTableWith fuel inner ds s).isSome → ∃ d ∈ ds, d.name = s
  | [], _, h => nomatch h
  | d :: ds, s, h => by
    dsimp only [moduleFuncTableWith] at h
    by_cases hs : s == d.name
    · exact ⟨d, .head _, (beq_iff_eq.mp hs).symm⟩
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
      rcases moduleFuncTableWith_isSome_name h with ⟨d', hd', hn⟩
      exact ⟨d', .tail _ hd', hn⟩

theorem lowerRealLCNFModule_names {fuel : Nat} {ctx : RealBridgeCtx} :
    ∀ {entries : List (Decl .impure × String)} {ds : List LNIRDecl},
      lowerRealLCNFModule fuel ctx entries = .ok ds → ∀ d ∈ ds, ∃ e ∈ entries, d.name = e.2
  | [], ds, h => by cases h; intro d hd; exact nomatch hd
  | (decl, sym) :: rest, ds, h => by
    rcases LeanNative.Proofs.H1.lowerRealLCNFModule_cons h with ⟨d, ds', hd, hrest, rfl⟩
    intro d' hd'
    rcases List.mem_cons.1 hd' with rfl | hd'
    · exact ⟨_, .head _, LeanNative.Proofs.H1.lowerRealLCNFDecl_name hd⟩
    · rcases lowerRealLCNFModule_names hrest d' hd' with ⟨e, he, hn⟩
      exact ⟨e, .tail _ he, hn⟩

/-- The copies and the base table are related at every depth, provided no base symbol is a copy symbol. -/
theorem funcsRel_libRec (fuel : Nat) (ctx : RealBridgeCtx) (copies : List (Decl .impure)) (ds : List LNIRDecl)
    (sf : Name → Option FnSem) (tf : FuncTable) (hbase : FuncsRel ctx sf tf)
    (hwf : LibCalleesWF ctx copies)
    (hmod : lowerRealLCNFModule fuel ctx (copies.map fun c => (c, libSymbol c.name)) = .ok ds)
    (hdisj : ∀ n, tf (libSymbol n) = none) :
    ∀ k, FuncsRel ctx (libRecEnv fuel ctx sf copies k) (libRecTable fuel tf ds k)
  | 0 => hbase
  | k + 1 => by
    have hm := funcsRel_with fuel ctx _ _ (funcsRel_libRec fuel ctx copies ds sf tf hbase hwf hmod hdisj k)
      _ ds (moduleCallees_lib ctx copies hwf) hmod
    have hm' : FuncsRel ctx (moduleFuncEnvWith fuel ctx (libRecEnv fuel ctx sf copies k) copies)
        (moduleFuncTableWith fuel (libRecTable fuel tf ds k) ds) := by
      have : (copies.map fun c => (c, libSymbol c.name)).map Prod.fst = copies := by
        simp [List.map_map, Function.comp_def]
      rw [this] at hm; exact hm
    exact MixHashBridge.funcsRel_or hm' hbase fun s h₁ h₂ => by
      rcases moduleFuncTableWith_isSome_name h₁ with ⟨d, hd, rfl⟩
      rcases lowerRealLCNFModule_names hmod d hd with ⟨e, he, hn⟩
      rcases List.mem_map.1 he with ⟨c, -, rfl⟩
      rw [hn, hdisj] at h₂; exact nomatch h₂

/-- H3.2-X 10a declaration theorem over a base table: a caller of copied library constants and of
    base (runtime shim) callees is reproduced by its lowered body under the copies' `LNIR` table
    layered over the base table. -/
theorem lowerRealLCNFDecl_sound_lib_over (fuel : Nat) (ctx : RealBridgeCtx) (copies : List (Decl .impure))
    (ds : List LNIRDecl) (sf : Name → Option FnSem) (tf : FuncTable) (hbase : FuncsRel ctx sf tf)
    (hwf : LibCalleesWF ctx copies)
    (hmod : lowerRealLCNFModule fuel ctx (copies.map fun c => (c, libSymbol c.name)) = .ok ds)
    (hdisj : ∀ n, tf (libSymbol n) = none) (k : Nat)
    (decl : Decl .impure) (mangled : String) (d : LNIRDecl) (args : List Val) (hst hst' : HeapState) (v : Val)
    (hd : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (libRecEnv fuel ctx sf copies k) = .ok (v, hst')) :
    evalDeclWith fuel (libRecTable fuel tf ds k) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _
    (funcsRel_libRec fuel ctx copies ds sf tf hbase hwf hmod hdisj k) hd h_eval

open LeanNative.Proofs.H3.StrBridge LeanNative.Proofs.H3.ClosureBridge LeanNative.Proofs.H3.ArrayBridge

theorem shim_find_none {α : Type} (shim : α → String) (xs : List α)
    (hp : ∀ a ∈ xs, (shim a).toList.head? = some 'l') (n : Name) :
    xs.find? (fun a => shim a == libSymbol n) = none := by
  rw [List.find?_eq_none]
  intro a ha he
  have := congrArg (fun s => s.toList.head?) (beq_iff_eq.mp he)
  simp only [hp a ha, libSymbol_head] at this
  exact nomatch this

theorem rtPrefix_head (stem : String) : ("lean_native_rt_" ++ stem).toList.head? = some 'l' := by
  simp

/-- No runtime shim symbol is a library copy symbol. -/
theorem rtBridgeFuncTable_lib_none (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (n : Name) : rtBridgeFuncTable arch cfuel fns o (libSymbol n) = none := by
  have h1 := shim_find_none NatRtSym.shim NatRtSym.all (fun a _ => rtPrefix_head _) n
  have h2 := shim_find_none NatConvSym.shim NatConvSym.all (fun a _ => rtPrefix_head _) n
  have h3 := shim_find_none ArrSym.shim ArrSym.all (fun a _ => rtPrefix_head _) n
  have h4 := shim_find_none ClosureRtSym.shim ClosureRtSym.all (fun a _ => rtPrefix_head _) n
  have h5 := shim_find_none StrSym.shim StrSym.all (fun a _ => rtPrefix_head _) n
  have h6 : (libSymbol n == mixHashShim) = false := by
    rw [beq_eq_false_iff_ne]; intro he
    have := congrArg (fun s => s.toList.head?) he
    simp only [libSymbol_head, mixHashShim] at this
    exact nomatch this
  simp only [rtBridgeFuncTable, natArrClosureBridgeFuncTable, closureBridgeFuncTable, natArrBridgeFuncTable,
    natBridgeFuncTable, arrBridgeFuncTable, strMixBridgeFuncTable, strBridgeFuncTable, mixHashBridgeFuncTable,
    h1, h2, h3, h4, h5, h6, Option.map_none, Option.none_or, Bool.false_eq_true, ↓reduceIte]

/-- H3.2-X 10a + all runtime shims: a caller of copied library constants and of every admitted
    runtime shim family is reproduced, at every call depth, by its lowered body. -/
theorem lowerRealLCNFDecl_sound_lib_rt (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat) (fns : ClosureFnTable)
    (o : StrOracle) (hn : NatBridge.NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx)
    (hs : StrCalleesWF ctx) (hm : MixHashBridge.MixHashCalleesWF ctx)
    (copies : List (Decl .impure)) (ds : List LNIRDecl) (hwf : LibCalleesWF ctx copies)
    (hmod : lowerRealLCNFModule fuel ctx (copies.map fun c => (c, libSymbol c.name)) = .ok ds) (k : Nat)
    (decl : Decl .impure) (mangled : String) (d : LNIRDecl) (args : List Val) (hst hst' : HeapState) (v : Val)
    (hd : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst
      (libRecEnv fuel ctx (rtCalleeSem? ctx.arch cfuel fns o) copies k) = .ok (v, hst')) :
    evalDeclWith fuel (libRecTable fuel (rtBridgeFuncTable ctx.arch cfuel fns o) ds k) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_lib_over fuel ctx copies ds _ _ (funcsRel_rt ctx cfuel fns o hn ha hc hs hm) hwf hmod
    (rtBridgeFuncTable_lib_none ctx.arch cfuel fns o) k decl mangled d args hst hst' v hd h_eval

end LeanNative.Proofs.H3.LibClosure
