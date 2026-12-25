import Transport

/-!
# Definitions as assertions are sound

If a model makes true the assertions that Noesis reads, then some model makes true those that
Kairos reads, in which a definition is an assertion about a new symbol.
-/

namespace Noesis.LogosTheories

set_option autoImplicit false
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

open Smtm SmtEval
open SmtLib (Env Entry Reading symbolName)
open SmtLib.Syntax (Expr Command Instance)

variable [Dialect] {code : ℝ ⊕ native_String × List SmtValue ≃ ℝ}
  {defs : native_String → Option Definition} {M W W' : SmtModel}
  {I : String → SmtValue} {D : List Constant}

/-- Values for the variables `xs`. -/
abbrev Values (M : SmtModel) : List Variable → List SmtValue → Prop :=
  List.Forall₂ fun x v => InSort M x.2 v

theorem Values.wf {xs : List Variable} {vs : List SmtValue} (h : Values M xs vs)
    (hxs : ∀ x ∈ xs, __smtx_type_wf x.2 = true) :
    List.Forall₂ (fun (x : Variable) v => __smtx_type_wf x.2 = true ∧ InSort M x.2 v) xs vs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons ⟨hxs _ (by simp), h⟩ (ih fun x hx => hxs x (by simp [hx]))

theorem cast_inSort {T : SmtType} {v : SmtValue} (h : InSort M T v) : cast T v = v := by
  unfold cast
  split
  · subst_vars
    obtain ⟨r, rfl⟩ := real_value_canonical h.1
    rfl
  · rfl

theorem value?_inSort {T : SmtType} {v : SmtValue} (h : InSort M T v)
    (hT : __smtx_type_wf T = true) : value? v = some v :=
  ite_eq_right (h.1 ▸ wf_some hT)

/-! ## The defined functions -/

theorem extend_partial (hdefs : DefinitionsOk defs) (h0 : code (.inl 0) = 0) (hW : model_wf W)
    {id : native_String} {d : Definition} (hd : defs id = some d) : ∀ (rest done : List SmtValue),
    Values W d.params (done ++ rest) →
    (smt (extend code defs W)).apply (partialValue code W d done) rest =
      some (partialValue code W d (done ++ rest)) := by
  obtain ⟨hok, hf⟩ := hdefs.ok hd
  have hwf : __smtx_type_wf (sortOf d.params d.result) = true := by
    have := hok.wf
    rwa [hok.sort] at this
  intro rest
  induction rest with
  | nil => intro done _; simp [smt]
  | cons v rest ih =>
    intro done hvs
    have hlen := hvs.length_eq
    simp only [List.length_append, List.length_cons] at hlen
    have hfits : Fits W d.params (done ++ [v]) := by
      refine ⟨by simp; omega, ?_⟩
      have := List.forall₂_take (done ++ [v]).length hvs
      rwa [show done ++ v :: rest = (done ++ [v]) ++ rest by simp, List.take_left'  rfl] at this
    have hval := hok.value (code := code) hW hf hfits
    have hwf' := sortOf_drop_wf hwf (done ++ [v]).length
    obtain ⟨x, hx⟩ : ∃ x, d.params.drop done.length = x :: d.params.drop (done ++ [v]).length := by
      refine ⟨d.params[done.length], ?_⟩
      rw [List.drop_eq_getElem_cons (by omega)]
      simp
    have hv : InSort W x.2 v := by
      have := List.forall₂_drop done.length hvs
      rw [hx, List.drop_left' rfl] at this
      cases this with | cons h _ => exact h
    have hfun : partialValue code W d done = .Fun (code (.inr (d.constant.id, done))) x.2
        (sortOf (d.params.drop (done ++ [v]).length) d.result) := by
      unfold partialValue
      rw [hx]
      rfl
    have hstep : applyOne (extend code defs W) (partialValue code W d done) v =
        some (partialValue code W d (done ++ [v])) := by
      have hne : code (.inr (d.constant.id, done)) ≠ native_default_fun_id := fun h => by
        simpa using code.injective (h.trans h0.symm)
      have hv' : v ≠ .NotValue := by
        rintro rfl
        have := sortOf_drop_wf hwf done.length
        rw [hx] at this
        exact (wf_function this).1 hv.1.symm
      rw [hfun]
      simp only [applyOne, __smtx_typeof_value, cast_inSort hv, apply_fun hv', native_eval_fun_apply]
      rw [ite_eq_right hne]
      simp only [model_fun_lookup, extend, Equiv.symm_apply_apply, hdefs.id hd ▸ hd, Option.map_some]
      rw [ite_eq_left hval]
      exact value?_inSort hval hwf'
    have := ih (done ++ [v]) (by simpa using hvs)
    simp only [smt, List.foldlM_cons, hstep, Option.bind_eq_bind, Option.bind_some] at this ⊢
    simpa using this

theorem extend_constant (hdefs : DefinitionsOk defs) {id : native_String} {d : Definition}
    (hd : defs id = some d) : native_model_lookup (extend code defs W) d.constant.id d.constant.sort =
      partialValue code W d [] := by
  simp [native_model_lookup, extend, model_key, hdefs.id hd ▸ hd]

theorem extend_extends (h0 : code (.inl 0) = 0) (hW : model_wf W) :
    Extends code (fun id => (defs id).isSome) W (extend code defs W) where
  wf := hW
  domain := rfl
  vars s T hT := by simp [native_model_var_lookup, extend, relabelAt_value hT]
  constants s T hs := by
    have : defs s = none := by simpa using hs
    simp [native_model_lookup, extend, model_key, this]
  apply := extend_apply h0

protected theorem Extends.pushAll {defined : native_String → Bool} : ∀ {xs : List Variable}
    {vs : List SmtValue} {W W' : SmtModel}, Extends code defined W W' → Values W xs vs →
    (∀ x ∈ xs, __smtx_type_wf x.2 = true) →
    Extends code defined (LogosTheories.pushAll W xs vs) (LogosTheories.pushAll W' xs vs)
  | [], _, _, _, h, _, _ => by simpa [LogosTheories.pushAll] using h
  | x :: xs, _, _, _, h, .cons hv hvs, hxs =>
    (h.push x.1 (hxs x (by simp)) hv).pushAll hvs fun y hy => hxs y (by simp [hy])

/-- The symbol `d` is the function that it is defined to be. -/
def Defined (M : SmtModel) (d : Definition) : Prop :=
  ∀ vs, Values M d.params vs →
    (smt M).apply (native_model_lookup M d.constant.id d.constant.sort) vs =
      some (__smtx_model_eval (pushAll M d.params vs) d.body)

theorem extend_defined (hdefs : DefinitionsOk defs) (h0 : code (.inl 0) = 0) (hW : model_wf W)
    {id : native_String} {d : Definition} (hd : defs id = some d)
    (hbody : firstOrder (fun id => (defs id).isSome) d.body = some .None) :
    Defined (extend code defs W) d := by
  intro vs hvs
  have hvs : Values W d.params vs := hvs
  obtain ⟨hok, hf⟩ := hdefs.ok hd
  have hwf : __smtx_type_wf (sortOf d.params d.result) = true := by
    have := hok.wf
    rwa [hok.sort] at this
  rw [extend_constant hdefs hd, extend_partial hdefs h0 hW hd vs [] hvs]
  have hdrop : d.params.drop vs.length = [] := by simp [hvs.length_eq]
  have hfree {s} (hs : (defs s).isSome = true) : reserved s = false := by
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hs
    exact hdefs.id he ▸ (hdefs.ok he).1.free
  have := ((extend_extends h0 hW).pushAll hvs (sortOf_wf hwf hf).1).carried hfree d.body hbody
  simp only [Carried, isFunction, Bool.false_eq_true, ite_false] at this
  have hv : partialValue code W d ([] ++ vs) = __smtx_model_eval (pushAll W d.params vs) d.body := by
    simp [partialValue, hdrop]
  exact congrArg some (hv.trans this.symm)

/-! ## Variables -/

theorem pushAll_other : ∀ {xs : List Variable} {vs : List SmtValue} {W : SmtModel} {x : Variable},
    x ∉ xs → native_model_var_lookup (pushAll W xs vs) x.1 x.2 = native_model_var_lookup W x.1 x.2
  | [], _, _, _, _ => by simp [pushAll]
  | _ :: _, [], _, _, _ => by simp [pushAll]
  | y :: ys, v :: vs, W, x, h => by
    simp only [List.mem_cons, not_or] at h
    exact (pushAll_other h.2).trans (push_other W v h.1)

theorem pushAll_values : ∀ {xs : List Variable} {vs : List SmtValue} (W : SmtModel), xs.Nodup →
    Values M xs vs → xs.map (fun x => native_model_var_lookup (pushAll W xs vs) x.1 x.2) = vs
  | [], _, _, _, .nil => rfl
  | x :: xs, _, W, h, .cons (b := v) _ hvs => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    simp only [List.map_cons, pushAll, pushAll_other hx, push_same, pushAll_values _ hxs hvs]

protected theorem World.pushAll : ∀ {xs : List Variable} {vs : List SmtValue} {W : SmtModel},
    World M I D W → (∀ x ∈ xs, __smtx_type_wf x.2 = true) → Values M xs vs →
    World M I D (LogosTheories.pushAll W xs vs)
  | [], _, _, h, _, _ => by simpa [LogosTheories.pushAll] using h
  | x :: _, _, _, h, hxs, .cons hv hvs =>
    (h.push x.1 (hxs x (by simp)) hv).pushAll (fun y hy => hxs y (by simp [hy])) hvs

theorem Variable.read_ok {x : Variable} (h : __smtx_type_wf x.2 = true) : x.read.Ok M I D := by
  refine ⟨?_, wf_some h, fun _ _ h => h x (by simp [Variable.read])⟩
  simp [Variable.read, __smtx_typeof, __smtx_typeof_guard_wf, native_ite, h]

theorem forAll_true {t : SmtTerm} (xs : List Variable) (hW : World M I D W)
    (hxs : ∀ x ∈ xs, __smtx_type_wf x.2 = true)
    (h : ∀ vs, Values M xs vs → __smtx_model_eval (pushAll W xs vs) t = .Boolean true) :
    __smtx_model_eval W (forAll xs t) = .Boolean true := by
  have eval_not {W : SmtModel} {t : SmtTerm} {b : Bool} (h : __smtx_model_eval W t = .Boolean b) :
      __smtx_model_eval W (if isDual true then .not t else t) = .Boolean (b ^^ isDual true) := by
    split <;> simp_all [__smtx_model_eval, __smtx_model_eval_not, native_not]
  have body : ∀ (xs : List Variable) {W : SmtModel}, World M I D W →
      (∀ x ∈ xs, __smtx_type_wf x.2 = true) →
      (∀ vs, Values M xs vs → __smtx_model_eval (pushAll W xs vs) t = .Boolean true) →
      __smtx_model_eval W (xs.foldr (fun x t => quantifier x.1 x.2 t)
        (if isDual true then .not t else t)) = .Boolean !isDual true := by
    intro xs
    induction xs with
    | nil =>
      intro W _ _ h
      simpa [pushAll] using eval_not (h [] .nil)
    | cons x xs ih =>
      intro W hW hxs h
      have hx := hxs x (by simp)
      have hall : ∀ v, InSort M x.2 v → _ := fun v hv =>
        ih (hW.push x.1 hx hv) (fun y hy => hxs y (by simp [hy])) fun vs hvs =>
          h (v :: vs) (.cons hv hvs)
      refine (eval_quantifier hW x.1 x.2 _).trans (bool_iff.mpr ?_)
      cases hd : Dialect.primitiveForall with
      | true =>
        refine iff_of_true (fun v hv => (hall v hv).trans ?_) ?_ <;> simp [isDual, hd]
      | false =>
        refine iff_of_false (fun ⟨v, hv, h⟩ => ?_) ?_
        · simpa [isDual, hd] using (hall v hv).symm.trans h
        · simp [isDual, hd]
  unfold forAll
  split
  · rename_i he
    obtain rfl := List.isEmpty_iff.mp he
    exact h [] .nil
  · simpa using eval_not (body xs hW hxs h)

theorem eval_eq_same (W : SmtModel) {s t : SmtTerm}
    (h : __smtx_model_eval W s = __smtx_model_eval W t) :
    __smtx_model_eval W (.eq s t) = .Boolean true := by
  simp only [__smtx_model_eval, h]
  generalize __smtx_model_eval W t = v
  cases v <;> simp [__smtx_model_eval_eq, native_veq]

/-! ## Reading a definition -/

theorem castReads_values {args : List Read} : ∀ {xs : List Variable} {args' : List Read},
    castReads (xs.map (·.2)) args = some args' → (∀ a ∈ args', a.Ok M I D) → World M I D W →
    Values M xs (valuesOf W args') := by
  induction args with
  | nil =>
    intro xs args' h _ _
    cases xs with
    | nil => obtain rfl := Option.some.inj h; exact .nil
    | cons => simp [castReads] at h
  | cons a args ih =>
    intro xs args' h hargs hW
    cases xs with
    | nil => simp [castReads] at h
    | cons x xs =>
      simp only [List.map_cons, castReads, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨b, hb, bs, hbs, h⟩ := h
      obtain rfl := Option.some.inj h
      have hok := hargs b (by simp)
      have hsort : b.sort = x.2 := by
        unfold castRead at hb
        split at hb <;> try contradiction
        obtain rfl := Option.some.inj hb
        rfl
      refine .cons ?_ (ih hbs (fun a ha => hargs a (by simp [ha])) hW)
      have := eval_inSort hW.wf hok.isTyped
      rw [hok.sort, hsort] at this
      simpa only [InSort, hW.domain] using this

theorem meaningOf_apply {ρ : Env (smt M)} {names : List String} {Ts : List SmtType} (T : SmtType)
    (body : Expr) {vs vs' : List (smt M).Val} (hl : vs.length = names.length)
    (hz : List.zipWith (smt M).cast Ts vs = vs') : meaningOf M ρ names Ts T body vs =
      (SmtLib.denote (smt M) (ρ.bindAll (names.zip vs')) body).map ((smt M).cast T) := by
  subst hz
  exact ite_eq_left hl

theorem zipWith_cast {xs : List Variable} {vs : List SmtValue} (h : Values M xs vs) :
    List.zipWith cast (xs.map (·.2)) vs = vs := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, List.zipWith_cons_cons, cast_inSort h, ih]

theorem readDefinition_ok {naming : Nat → String → native_String} {n : Nat} {name : String}
    {items asserted : List (String × Item)} {ρ : Env (smt M)} {c : Constant} {i : Item}
    {names : List String} {Ts : List SmtType} {T : SmtType} {body : Expr} {d : Definition} {r : Read}
    (hM : World M I D M) (hc : declare naming n name (Ts.foldr .FunType T) = some (c, i)) (hcD : c ∈ D)
    (h : readDefinition items asserted c names Ts T body = some (d, r))
    (hitems : ∀ {W}, World M I D W → Related M I D W items ρ)
    (hasserted : ∀ {W}, World M I D W → Related M I D W asserted ρ)
    (hd : d.fits = true) (hdefined : Defined M d) :
    (∀ {W}, World M I D W → ItemOk M I D W (constantItem c Ts)
      (.fn names.length (meaningOf M ρ names Ts T body))) ∧
      __smtx_model_eval M r.term = .Boolean true := by
  unfold readDefinition at h
  split at h <;> try contradiction
  rename_i hlen
  have hlen : names.length = Ts.length := by simpa using hlen
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨inlined, hinlined, value, hvalue, f, hf, h⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  generalize hxs : ((names.zip Ts).map fun (x, T) => ((native_string_lit x, T) : Variable)) = xs at *
  have hTs : xs.map (·.2) = Ts := by
    subst hxs
    simp only [List.map_map]
    exact List.map_snd_zip (by omega)
  have hxslen : xs.length = names.length := by rw [hlen, ← hTs, List.length_map]
  simp only [Definition.fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true'] at hd
  obtain ⟨⟨⟨⟨⟨hsort, hwf⟩, hbody⟩, -⟩, hfun⟩, hnodup⟩ := hd
  rw [hsort] at hwf
  have hxswf := (sortOf_wf hwf hfun).1
  -- The parameters as arguments.
  have hargs : ∀ a ∈ xs.map Variable.read, a.Ok M I D := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact Variable.read_ok (hxswf x hx)
  have hvalues {vs : List SmtValue} (hvs : Values M xs vs) :
      valuesOf (pushAll M xs vs) (xs.map Variable.read) = vs := by
    simpa [valuesOf, Function.comp_def, Variable.read, __smtx_model_eval] using
      pushAll_values M hnodup hvs
  have hlength {vs : List SmtValue} (hvs : Values M xs vs) : vs.length = names.length :=
    hvs.length_eq.symm.trans hxslen
  have hg {vs : List SmtValue} (hvs : Values M xs vs) : meaningOf M ρ names Ts T body vs =
      (SmtLib.denote (smt M) (ρ.bindAll (names.zip vs)) body).map ((smt M).cast T) :=
    meaningOf_apply T body (hlength hvs) (hTs ▸ zipWith_cast hvs)
  -- The value of the body, read in either way.
  have hread {is : List (String × Item)} {t : Read}
      (his : ∀ {W}, World M I D W → Related M I D W is ρ)
      (ht : applyDefined is names Ts T body [] (xs.map Variable.read) = some t)
      {vs : List SmtValue} (hvs : Values M xs vs) :
      meaningOf M ρ names Ts T body vs = some (__smtx_model_eval (pushAll M xs vs) t.term) := by
    have hW := hM.pushAll hxswf hvs
    have := (applyDefined_ok hargs ht hM (his hM)).2 hW (his hW)
    rw [hvalues hvs] at this
    refine (meaningOf_apply T body (hlength hvs) rfl).trans this
  -- The constant.
  obtain ⟨hname, hcsort, -, hci⟩ := declare_ok (I := I) (D := D) (M := M) hc
  have hread_c : Read.Ok M I D ⟨.UConst c.id c.sort, c.sort, [], 1⟩ := by
    have := hci hcD hM
    unfold declare at hc
    dsimp only at hc
    split at hc <;> try contradiction
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc)
    generalize I name = v at this
    cases this with | value h => exact h
  have hconstant : ∀ {W}, World M I D W → ItemOk M I D W (constantItem c Ts)
      (.fn names.length (meaningOf M ρ names Ts T body)) := by
    intro W hW
    have hlookup {W} (hW : World M I D W) : __smtx_model_eval W (.UConst c.id c.sort) =
        native_model_lookup M c.id c.sort := (hW.constants c hcD).trans (hM.constants c hcD).symm
    unfold constantItem
    split
    · rename_i he
      obtain rfl := List.isEmpty_iff.mp he
      obtain rfl : names = [] := by simpa using hlen
      obtain rfl : xs = [] := by simpa using hxslen
      have h2 := hdefined [] .nil
      exact .term hread_c ((hread hitems hinlined .nil).trans
        (h2.symm.trans (congrArg some (hlookup hW).symm)))
    · rw [hlen]
      refine .function fun {binders args r} hn hargs hr => ?_
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
      obtain ⟨args', ha, hr⟩ := hr
      obtain ⟨hargs', hvs⟩ := castReads_ok hargs ha
      obtain ⟨hok, hv⟩ := applyAll_ok hread_c hargs' hr
      refine ⟨hok, fun {W'} hW' => ?_⟩
      have hvs' := castReads_values (hTs ▸ ha) hargs' hW'
      have hv := hv hW'
      rw [hlookup hW'] at hv
      have h2 := hdefined _ hvs'
      have h3 := hread hitems hinlined hvs'
      have hl : (valuesOf W' args).length = names.length := by simp [hn, hlen]
      have h4 : meaningOf M ρ names Ts T body (valuesOf W' args) =
          meaningOf M ρ names Ts T body (valuesOf W' args') := by
        exact (meaningOf_apply T body hl (hvs hW').symm).trans (hg hvs').symm
      exact h4.trans (h3.trans (h2.symm.trans hv))
  refine ⟨hconstant, forAll_true xs hM hxswf fun vs hvs => ?_⟩
  have hW := hM.pushAll hxswf hvs
  refine eval_eq_same _ ?_
  have h1 := ((hconstant hW).applyTo_ok hW hargs hf).2
  have h2 := hread hasserted hvalue hvs
  rw [hvalues hvs] at h1
  exact Option.some.inj (h1.symm.trans ((ite_eq_left (hlength hvs)).trans h2))

/-! ## Reading commands -/

/-- If the constants have their values, and the assertions hold as Noesis reads them, they hold
as Kairos reads them. -/
theorem readAsserted_ok {naming : Nat → String → native_String} (hM : World M I D M)
    (cs : List Command) : ∀ {n : Nat} {items asserted : List (String × Item)} {ρ : Env (smt M)}
      {a : Asserted} {r : Reading (smt M)}, readAsserted naming n items asserted cs = some a →
      SmtLib.meaning (smt M) I ρ cs = some r →
      (∀ {W}, World M I D W → Related M I D W items ρ) →
      (∀ {W}, World M I D W → Related M I D W asserted ρ) →
      a.constants ⊆ D → (∀ d ∈ a.definitions, d.constant ∈ D ∧ d.fits = true ∧ Defined M d) →
      (∀ v ∈ r.assertions, v = some (.Boolean true)) →
      ∀ t ∈ a.assertions, __smtx_model_eval M t = .Boolean true := by
  induction cs with
  | nil => intro n items asserted ρ a r h; simp [readAsserted] at h
  | cons c rest ih =>
    intro n items asserted ρ a r h hr hitems hasserted hD hdefs htrue
    -- A symbol declared with the sort `T`.
    have declared : ∀ {name T k i a' r'}, declare naming n name T = some (k, i) →
        readAsserted naming (n + 1) ((name, i) :: items) ((name, i) :: asserted) rest = some a' →
        a = { a' with constants := k :: a'.constants } →
        SmtLib.meaning (smt M) I (ρ.bind name (.val (I name))) rest = some r' →
        r.assertions = r'.assertions → ∀ t ∈ a.assertions, __smtx_model_eval M t = .Boolean true := by
      intro name T k i a' r' hd ha' ha hr' hra
      subst ha
      have hk : k ∈ D := hD (by simp)
      have hi {W} (hW : World M I D W) := (declare_ok (I := I) (D := D) (M := M) hd).2.2.2 hk hW
      exact ih (a := a') ha' hr' (fun hW => (hitems hW).bind name (hi hW))
        (fun hW => (hasserted hW).bind name (hi hW)) (fun c hc => hD (List.mem_cons_of_mem _ hc))
        hdefs (hra ▸ htrue)
    cases c with
    | declareConst x s =>
      simp only [readAsserted, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨name, hx, h⟩ := h
      split at h <;> try contradiction
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨T, hT, ⟨k, i⟩, hd, a', ha', h⟩ := h
      simp only [SmtLib.meaning, hx, Option.bind_eq_bind, Option.bind_some] at hr
      split at hr <;> try contradiction
      simp only [Option.bind_eq_some_iff] at hr
      obtain ⟨_, _, r', hr', hr⟩ := hr
      exact declared hd ha' (Option.some.inj h).symm hr' (by rw [← Option.some.inj hr])
    | declareFun x args s =>
      simp only [readAsserted, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨name, hx, h⟩ := h
      split at h <;> try contradiction
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨Ts, hTs, T, hT, ⟨k, i⟩, hd, a', ha', h⟩ := h
      simp only [SmtLib.meaning, hx, Option.bind_eq_bind, Option.bind_some] at hr
      split at hr <;> try contradiction
      simp only [Option.bind_eq_some_iff] at hr
      obtain ⟨_, _, _, _, r', hr', hr⟩ := hr
      exact declared hd ha' (Option.some.inj h).symm hr' (by rw [← Option.some.inj hr])
    | defineFun f params s body =>
      simp only [readAsserted, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨name, hx, h⟩ := h
      split at h <;> try contradiction
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨names, hps, Ts, hTs, T, hT, item, hi, ⟨c, i⟩, hc, ⟨d, t⟩, hd, a', ha', h⟩ := h
      obtain rfl := Option.some.inj h
      rw [← sorts_mapM (M := M)] at hTs
      simp only [SmtLib.meaning, hx, hps, hTs, show (smt M).sort s = some T from hT,
        Option.bind_eq_bind, Option.bind_some] at hr
      split at hr <;> try contradiction
      have hcd : d.constant = c := by
        unfold readDefinition at hd
        split at hd <;> try contradiction
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
        obtain ⟨_, _, _, _, _, _, hd⟩ := hd
        rw [← (Prod.mk.inj (Option.some.inj hd)).1]
      obtain ⟨hdD, hfits, hdefined⟩ := hdefs d (by simp)
      obtain ⟨hconstant, ht⟩ := readDefinition_ok hM hc (hcd ▸ hdD) hd hitems hasserted hfits hdefined
      have hitem {W} (hW : World M I D W) :=
        readFunction_ok (M := M) (I := I) (D := D) (ρ := ρ) hi hW hitems
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ht
      · exact ih (a := a') ha' hr (fun hW => (hitems hW).bind name (hitem hW))
          (fun hW => (hasserted hW).bind name (hconstant hW)) hD
          (fun e he => hdefs e (List.mem_cons_of_mem _ he)) htrue u hu
    | declareDatatypes block =>
      simp only [readAsserted, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨new, hnew, h⟩ := h
      split at h <;> try contradiction
      obtain ⟨es, hes, hb⟩ := datatype_brings (M := M) (I := I) (D := D) hnew
      simp only [SmtLib.meaning, hes, Option.bind_eq_bind, Option.bind_some] at hr
      split at hr <;> try contradiction
      exact ih h hr (fun hW => hb.related hW (hitems hW)) (fun hW => hb.related hW (hasserted hW))
        hD hdefs htrue
    | declareInstances block =>
      simp only [readAsserted, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨new, hnew, h⟩ := h
      split at h <;> try contradiction
      obtain ⟨es, hes, hb⟩ := instance_brings (M := M) (I := I) (D := D) hnew
      simp only [SmtLib.meaning, hes, Option.bind_eq_bind, Option.bind_some] at hr
      split at hr <;> try contradiction
      exact ih h hr (fun hW => hb.related hW (hitems hW)) (fun hW => hb.related hW (hasserted hW))
        hD hdefs htrue
    | assertion F =>
      simp only [readAsserted, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨t, ht, h⟩ := h
      split at h <;> try contradiction
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨a', ha', h⟩ := h
      obtain rfl := Option.some.inj h
      simp only [SmtLib.meaning, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
      obtain ⟨r', hr', hr⟩ := hr
      obtain rfl := Option.some.inj hr
      have hv := (readAssertion_ok hM (hasserted hM) ht).2
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact Option.some.inj (hv.symm.trans (htrue _ (by simp)))
      · exact ih (a := a') ha' hr' hitems hasserted hD hdefs
          (fun v hv => htrue v (List.mem_cons_of_mem _ hv)) u hu
    | setLogic l => exact ih h hr hitems hasserted hD hdefs htrue
    | setInfo k v => exact ih h hr hitems hasserted hD hdefs htrue
    | setOption k v => exact ih h hr hitems hasserted hD hdefs htrue
    | checkSat =>
      obtain rfl := Option.some.inj h
      simp
    | declareSort x k => simp [readAsserted] at h
    | defineSort x ps s => simp [readAsserted] at h
    | exit => simp [readAsserted] at h

/-! ## Texts -/

/-- If no model makes true the assertions as Kairos reads them, the text is unsatisfiable. -/
theorem unsatisfiableAsserted {naming naming' : Nat → String → native_String} {text : String}
    {instances : List Instance} {p : Problem} {a : Asserted}
    (hp : readProblem naming' text instances = some p)
    (ha : readAssertedProblem naming text instances = some a) (hfits : a.fits p = true)
    (hf : ∀ W, model_wf W → ¬∀ t ∈ a.assertions, __smtx_model_eval W t = .Boolean true) :
    UnsatisfiableText text := by
  refine unsatisfiableText hp fun W hW hall => ?_
  obtain ⟨code, h0⟩ := Codes.exists_code
  simp only [Asserted.fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hfits
  obtain ⟨⟨⟨⟨hconstants, hnames⟩, hids⟩, hdefinitions⟩, hassertions⟩ := hfits
  have hfind {id d} (h : a.definition id = some d) : d ∈ a.definitions ∧ d.constant.id = id :=
    ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
  have hdefs : DefinitionsOk a.definition := by
    refine ⟨fun h => ?_, fun h => (hfind h).2⟩
    have := (hdefinitions _ (hfind h).1).1
    simp only [Definition.fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.not_eq_true'] at this
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩ := this
    exact ⟨⟨h1, h2, h3, h4⟩, h5⟩
  have hfree {s} (hs : (a.definition s).isSome = true) : reserved s = false := by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hs
    exact hdefs.id hd ▸ (hdefs.ok hd).1.free
  -- The model with the defined functions, and the value that it gives each name.
  let M := extend code a.definition W
  have hM : model_wf M := extend_wf hdefs hW
  let cs := a.constants ++ a.definitions.map (·.constant)
  let I : String → SmtValue := fun x =>
    match cs.find? (·.name = x) with
    | some c => native_model_lookup M c.id c.sort
    | none => .NotValue
  have hI : ∀ c ∈ cs, native_model_lookup M c.id c.sort = I c.name := by
    intro c hc
    simp only [I]
    split
    · rename_i d hd
      have hname : d.name = c.name := by simpa using List.find?_some hd
      rw [names_eq (List.pairwise_map.mp hnames) (List.mem_of_find?_eq_some hd) hc hname]
    · rename_i h
      simpa using List.find?_eq_none.mp h c hc
  have hworld : World M I cs M := ⟨⟨hM, rfl, rfl, fun _ _ _ => rfl⟩, hI⟩
  -- The assertions hold in it as Noesis reads them.
  obtain ⟨_, xs, hxs, hp⟩ := readProblem_ok hp
  obtain ⟨r, hr, hok⟩ := hp M I
  have htrue : ∀ v ∈ r.assertions, v = some (.Boolean true) := by
    have hw : World M I p.constants M :=
      ⟨hworld.toNear, fun c hc => hI c (List.mem_append_left _ (hconstants ▸ hc))⟩
    rw [hok.assertions trivial (List.Subset.refl _) hw]
    intro v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
    have := (extend_extends h0 hW).carried hfree t (hassertions t ht)
    simp only [Carried, isFunction, Bool.false_eq_true, ite_false] at this
    exact congrArg some (this.trans (hall t ht))
  -- So they hold as Kairos reads them.
  simp only [readAssertedProblem, Option.bind_eq_bind, Option.bind_eq_some_iff] at ha
  obtain ⟨xs', hxs', cs', hcs', cs'', hcs'', ha⟩ := ha
  obtain rfl := Option.some.inj ((Lexer.readText_iff.mpr hxs).symm.trans hxs')
  simp only [SmtLib.problemMeaning, hcs', hcs'', Option.bind_some] at hr
  refine hf M hM (readAsserted_ok hworld cs'' ha hr (fun _ _ => .none) (fun _ _ => .none)
    (List.subset_append_left _ _) (fun d hd => ⟨?_, (hdefinitions d hd).1, ?_⟩) htrue)
  · exact List.mem_append_right _ (List.mem_map_of_mem hd)
  · have hsome : a.definition d.constant.id = some d := by
      cases h : a.definition d.constant.id with
      | none => simpa using List.find?_eq_none.mp h d hd
      | some e =>
        obtain ⟨he, hid⟩ := hfind h
        exact congrArg some (List.inj_on_of_nodup_map hids he hd hid)
    exact extend_defined hdefs h0 hW hsome (hdefinitions d hd).2

end Noesis.LogosTheories
