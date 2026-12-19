import ConLecheBridge.Soundness
import ConLeche.Verify.Frontend.Olean.Emit
import ConLeche.Verify.Frontend.Olean.Lazy
import ConLeche.Verify.Frontend.Olean.Reads
import ConLeche.Verify.Cached.DeclPushes
import ConLeche.Verify.Cached.StreamIndex

namespace ConLecheBridge

open ConLeche
open ConLeche.Frontend

universe w

/-! ## Restricted `.olean` closure read (`--constant=`) -/

/-- The `some cs` counterpart of `readOleans_closure_thm_in_prepared_filled_stream`. Upstream
`Olean.readOleansAt_thm` covers only `constants = none`. When the read starts from the named
constants `cs`, a `.thm` constant of a module of the import closure whose name is in `cs` still
appears, with its statement, in the prepared and filled stream. -/
theorem readOleans_restricted_closure_thm_in_prepared_filled_stream
    {sp : Olean.SearchPath} {roots cs : Array Name} {jobs : Nat} {fs : FS}
    {rd : Olean.OleanRead} {m : Name} {d : Olean.ModDecoded}
    {c : Olean.CEntryF Name Expr} {v : Expr} {all : List Name}
    {pre : PreludeIx} {used : Declaration → Array Name} {F : Expr → Expr}
    {hs hs' : HS}
    (hrd : (Olean.readOleansAt sp roots (some cs) jobs : ModelIO _) fs hs (.ok (.ok rd)) hs')
    (hcl : Olean.InClosure sp fs roots m)
    (hv : Olean.ViewOf sp fs m d)
    (hc : c ∈ d.constants) (hk : c.kind = .thm v all) (hcs : c.name ∈ cs) :
    ∃ v',
      Declaration.thmDecl ⟨c.name, c.levelParams, c.type⟩ v' ∈
        (prepareD pre rd.decls used).decls.map (Cached.fillDecl F) := by
  obtain ⟨order, ls, mg, rs, -, h1, h2, hco, hcr, hstand, hm, hb, hr, hds, -, -⟩ :=
    Olean.readOleansAt_ok rfl hrd
  have hrs : rs = cs := by
    simp only [Bool.false_eq_true, ↓reduceIte, Olean.rootConstants] at hr
    split at hr
    · cases hr
    · cases hr
      rfl
  subst hrs
  have : m ∈ ls.map (·.name) := by
    rw [h1]
    simpa using hcl.mem_order hco hcr
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp this
  obtain ⟨i, f, -, hf, hload⟩ := h2 l hl
  obtain ⟨f', hf', hview⟩ := hv
  obtain rfl := Olean.readFiles_unique hf hf'
  obtain ⟨r, a, sk, skels, hreg, -, hsk, hskels, -, -, hlazy⟩ := Olean.loadAt_spec hload
  obtain ⟨sk', hsk', hspec⟩ := Olean.view_parts hreg hview
  rw [hsk] at hsk'
  cases hsk'
  obtain ⟨loc, hloc, hcs'⟩ := Olean.mapM_mem_inv hspec (by simpa using hc)
  obtain ⟨s, hs1, hs2⟩ := Olean.constSpec_parts hcs'
  obtain ⟨s', hs'mem, hs'⟩ := Olean.mapM_mem hskels hloc
  rw [hs1] at hs'
  cases hs'
  obtain ⟨e, he, hent⟩ := hlazy.of_skel _ hs'mem
  obtain ⟨hn, hlp, hty, hth⟩ := Olean.lazyEntry_of_spec hs2 hent
  obtain ⟨_, _, _, -, hkind, -, -⟩ := hth v all hk
  obtain ⟨c', hc', hst⟩ := hstand l hl e (by simpa using he)
  obtain ⟨-, hk2, hk3, -⟩ := Olean.mergeAll_ok hm
  obtain ⟨v', all', hk5, hn', hlp', hty'⟩ : ∃ v' all', c'.kind = .thm v' all' ∧
      c'.name = e.name ∧ c'.levelParams = e.levelParams ∧ c'.type = e.type := by
    rcases hst with rfl | ⟨n1, t1, l1, k1⟩
    · exact ⟨_, all, hkind, rfl, rfl, rfl⟩
    · rw [hkind] at k1
      cases hk' : c'.kind <;> simp_all [Olean.KindStands]
  have hmem := Olean.declsOf_thm (fun n x hx => (hk2 n x hx).1) hk3 hds hb
    (by rw [hn]; exact hcs) hc' hk5
  rw [hn', hlp', hty', show e.name = c.name from hn, show e.levelParams = c.levelParams from hlp,
    show e.type = c.type from hty] at hmem
  exact ⟨F v', Array.mem_map_of_mem (f := Cached.fillDecl F) (Frontend.mem_prepareD hmem)⟩

private theorem toArray_isEmpty_eq_false_of_mem_filterMap {cs : List String} {n : Name}
    (h : n ∈ cs.toArray.filterMap Olean.parseConstName) : cs.toArray.isEmpty = false := by
  simp only [Array.isEmpty, decide_eq_false_iff_not]
  intro h0
  simp [Array.size_eq_zero_iff.mp h0] at h

/-- A `--constant=` run that exits 0 has checked the theorem it names. For a `.thm` constant of
the import closure whose name is among the parsed `--constant=` flags, the prepared and filled
stream holds its record, the stream is accepted, and the accepted environment has a model. -/
theorem driver_turbo_olean_constant_exit_zero_checks_named_theorem (V : Type w) [SetTheory V]
    {jobsStr dirs : String} {jobs : Nat} {constants roots : List String}
    {m : Name} {fs : FS} {hs hs' : HS} {d : Olean.ModDecoded}
    {c : Olean.CEntryF Name Expr} {v : Expr} {all : List Name}
    (hjobs : Driver.jobsCount jobsStr = .ok jobs)
    (hnamed : c.name ∈ constants.toArray.filterMap Olean.parseConstName)
    (hcl : Olean.InClosure (Driver.searchPathOf dirs) fs
      (roots.toArray.filterMap Olean.parseModName) m)
    (hv : Olean.ViewOf (Driver.searchPathOf dirs) fs m d)
    (hmem : c ∈ d.constants) (hk : c.kind = .thm v all)
    (h : (Driver.runArgs
      (["--verified", "--jobs=" ++ jobsStr, "--olean", "--search-path=" ++ dirs] ++
        constants.map ("--constant=" ++ ·) ++ ("--" :: roots)) : ModelIO _) fs hs (.ok 0) hs') :
    ∃ pre rd env v',
      builtinPreludeE = .ok pre ∧
      Declaration.thmDecl ⟨c.name, c.levelParams, c.type⟩ v' ∈
        (prepareD pre rd.decls (Driver.usedOf (some (Driver.searchPathOf dirs, rd)))).decls.map
          (Cached.fillDecl (Driver.fillOf (Driver.searchPathOf dirs) fs rd.values)) ∧
      Cached.checkDecls .verified natOpPinSets Cached.maxNatSizeDefault
        ((prepareD pre rd.decls (Driver.usedOf (some (Driver.searchPathOf dirs, rd)))).decls.map
          (Cached.fillDecl (Driver.fillOf (Driver.searchPathOf dirs) fs rd.values))) = .ok env ∧
      Nonempty (Model V env) := by
  obtain ⟨pre, rd, env, hpre, ⟨_, _, hrd⟩, hchk, hmodel⟩ :=
    driver_turbo_olean_exit_zero_model_exists V (constants := constants) (roots := roots) hjobs h
  simp only [toArray_isEmpty_eq_false_of_mem_filterMap hnamed, Bool.false_eq_true,
    ↓reduceIte] at hrd
  obtain ⟨v', hd⟩ :=
    readOleans_restricted_closure_thm_in_prepared_filled_stream
      (pre := pre) (used := Driver.usedOf (some (Driver.searchPathOf dirs, rd)))
      (F := Driver.fillOf (Driver.searchPathOf dirs) fs rd.values) hrd hcl hv hmem hk hnamed
  exact ⟨pre, rd, env, v', hpre, hd, hchk, hmodel⟩

/-- `driver_turbo_olean_false_never_exits_zero` for a nonempty `--constant=` list: a run that
names a `.thm` constant of type `False` from the import closure never exits 0. -/
theorem driver_turbo_olean_constant_false_never_exits_zero (V : Type w) [SetTheory V]
    {jobsStr dirs : String} {jobs : Nat} {constants roots : List String}
    {m : Name} {fs : FS} {d : Olean.ModDecoded}
    {c : Olean.CEntryF Name Expr} {v : Expr} {all : List Name}
    (hjobs : Driver.jobsCount jobsStr = .ok jobs)
    (hnamed : c.name ∈ constants.toArray.filterMap Olean.parseConstName)
    (hcl : Olean.InClosure (Driver.searchPathOf dirs) fs
      (roots.toArray.filterMap Olean.parseModName) m)
    (hv : Olean.ViewOf (Driver.searchPathOf dirs) fs m d)
    (hmem : c ∈ d.constants) (hk : c.kind = .thm v all)
    (hty : c.type = .const falseName []) :
    ¬ ModelIO.CanGive
      (Driver.runArgs
        (["--verified", "--jobs=" ++ jobsStr, "--olean", "--search-path=" ++ dirs] ++
          constants.map ("--constant=" ++ ·) ++ ("--" :: roots)))
      fs 0 := by
  rintro ⟨_, _, h⟩
  obtain ⟨_, _, env, _, -, hd, hchk, -⟩ :=
    driver_turbo_olean_constant_exit_zero_checks_named_theorem V hjobs hnamed hcl hv hmem hk h
  exact no_False_theorem_accepted V _ _ _ hd hty env hchk

/-! ## Checked-environment extension -/

/-- Acceptance is closed under taking a prefix of the stream, and the checked environment extends
along it. If `checkDecls .verified` accepts `ds ++ extra`, it accepts `ds`. The accepted
environment of `ds ++ extra` is that of `ds` pushed with the records of `extra`
(`Cached.streamEnv`), so its constants are those of `extra`, reversed, in front of those of `ds`.
The environment of `ds` has a model. -/
theorem checkDecls_extension_accepts_prefix_with_model (V : Type w) [SetTheory V]
    {pins : List NatOpPinSet} {maxNatSize : Nat} {ds extra : Array Declaration} {env' : Env}
    (hacc : Cached.checkDecls .verified pins maxNatSize (ds ++ extra) = .ok env') :
    ∃ env, Cached.checkDecls .verified pins maxNatSize ds = .ok env ∧
      env' = ConLeche.streamEnv extra.toList env ∧
      env'.consts = (Cached.recsConsts extra.toList).reverse ++ env.consts ∧
      Nonempty (Model V env) := by
  obtain ⟨n, fe, run, rfl⟩ := Cached.checkDecls_run .verified hacc
  have hfold := Cached.DeclsRun.foldlM .verified run
  simp only [Cached.sideRecords, Cached.solutionOf, Option.map_none, Array.toList_append, List.foldlM_append] at hfold
  cases hfst : ds.toList.foldlM (Cached.declStep .verified pins maxNatSize none)
      (0, mkFEnv Env.empty) with
  | error e => simp only [hfst, Bind.bind, Except.bind] at hfold <;> exact nomatch hfold
  | ok p₁ =>
    obtain ⟨n₁, fe₁⟩ := p₁
    simp only [hfst, Bind.bind, Except.bind] at hfold
    have hpre := Cached.checkDecls_of_run .verified (justify := none) (ds := ds)
      (Cached.DeclsRun.of_foldlM .verified ds.toList _ hfst)
    have henv := Cached.declsRun_env .verified
      (Cached.DeclsRun.of_foldlM .verified extra.toList _ hfold)
    exact ⟨fe₁.env, hpre, henv, henv ▸ Cached.streamEnv_consts _ _,
      bridgeModelOfAccept V hpre⟩

end ConLecheBridge
