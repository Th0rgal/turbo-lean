import LeanNative.Runtime.InitCalls

/-!
`LEAN_PATH=<con-leche>/.lake/build/lib/lean:$LEAN_PATH lake env lean --run ../scripts/h3_init_call_classes.lean`
(H3.2-X Gate 2, `docs/H3_RUNTIME_OBJECTS.md` §3.4).

Imports the `con-leche` `Main` module (the `exe_closure` of `benchmarks/h3_con_leche_census.json`),
takes every declaration of a `con-leche` module (`Main`, `ConLeche*`) with LCNF as a root, and
walks the `mono` (fallback `base`) LCNF call graph. Every constant outside `con-leche` that is
reached (constructors excepted: they are allocations) is classified by `LeanNative.Runtime.initReasonOf`, the classifier the bridge uses. The
walk continues through a `leanBody` constant (its body is compiled) and stops at `tableEntry` /
`unsupported` constants (their body is never compiled). Output: JSON on stdout, sorted by name.
-/

open Lean Lean.Compiler.LCNF LeanNative.Runtime

def isConLecheModule (m : Name) : Bool :=
  m == `Main || m.getRoot.toString.startsWith "ConLeche"

partial def codeConsts (acc : Array Name) : Code .pure → Array Name
  | .let d k =>
    let acc := match d.value with
      | .const n _ _ => acc.push n
      | _ => acc
    codeConsts acc k
  | .fun d k | .jp d k => codeConsts (codeConsts acc d.value) k
  | .cases c => c.alts.foldl (fun acc alt => codeConsts acc alt.getCode) acc
  | _ => acc

def pureDecl? (env : Environment) (n : Name) : Option (Decl .pure) :=
  (getDeclCore? env monoExt n).orElse fun _ => getDeclCore? env baseExt n

def callees (env : Environment) (n : Name) : Array Name :=
  match pureDecl? env n with
  | some d => match d.value with
    | .code c => codeConsts #[] c
    | _ => #[]
  | none => #[]

def jsonStr (s : String) : String := (Json.str s).compress

unsafe def main (_ : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Main }] {} (loadExts := true)
  let modOf (n : Name) : Option Name :=
    (env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?
  let isLocal (n : Name) : Bool :=
    match modOf n with
    | some m => isConLecheModule m
    | none => true
  let roots := env.constants.fold (init := #[]) fun acc n _ =>
    if isLocal n && (pureDecl? env n).isSome then acc.push n else acc
  let mut seen : Std.HashSet Name := {}
  let mut out : Std.HashMap Name InitReason := {}
  let mut work := roots
  let mut ctors := 0
  for r in roots do seen := seen.insert r
  while h : 0 < work.size do
    let n := work.back
    work := work.pop
    for c in callees env n do
      if seen.contains c then continue
      seen := seen.insert c
      -- A constructor application is an allocation (`.ctor` in impure LCNF), not a call.
      if (env.find? c).any (·.isCtor) then
        ctors := ctors + 1
        continue
      if isLocal c then
        work := work.push c
      else
        let r := initReasonOf env c
        out := out.insert c r
        if r.cls == .leanBody then work := work.push c
  let rows := out.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  IO.println "{"
  IO.println s!"  \"roots\": {roots.size},"
  IO.println s!"  \"constructors_skipped\": {ctors},"
  IO.println "  \"constants\": ["
  for h : i in [:rows.size] do
    let (c, r) := rows[i]
    let mod := (modOf c).map toString |>.getD ""
    let sep := if i + 1 < rows.size then "," else ""
    IO.println s!"    \{\"c\": {jsonStr c.toString}, \"module\": {jsonStr mod}, \"class\": {jsonStr r.cls.tag}, \"reason\": {jsonStr r.tag}}{sep}"
  IO.println "  ]"
  IO.println "}"
  return 0
