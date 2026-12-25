import Definitions
import Codes
import Cpc.Proofs.Canonical.Eval

/-!
# A model with the defined functions

The functions of a Logos model are those in a table, and the table need not have the functions
that a problem defines. Here we add them. The functions that are there already get new numbers,
to make room. This changes the value of a term that compares functions or quantifies over them,
but not of the terms that `firstOrder` accepts.
-/

namespace Noesis.LogosTheories

set_option autoImplicit false
set_option linter.concreteInstances false

open Smtm SmtEval

theorem eval_inSort [Style] {W : SmtModel} (hW : model_wf W) {t : SmtTerm} (ht : typed t) :
    InSort W (__smtx_typeof t) (__smtx_model_eval W t) :=
  ⟨eval_type hW ht, model_eval_canonical W hW t
    (by simpa [typed, term_has_non_none_type] using ht)⟩

/-- Give the variables `xs` the values `vs`. -/
def pushAll : SmtModel → List Variable → List SmtValue → SmtModel
  | W, x :: xs, v :: vs => pushAll (native_model_push W x.1 x.2 v) xs vs
  | W, _, _ => W

/-! ## The model -/

section

variable (code : ℝ ⊕ native_String × List SmtValue ≃ ℝ)

/-- A function with its new number. -/
def relabel : SmtValue → SmtValue
  | .Fun e A B => .Fun (code (.inl e)) A B
  | v => v

def relabelAt (T : SmtType) (v : SmtValue) : SmtValue := if isFunction T then relabel code v else v

variable (defs : native_String → Option Definition) (W : SmtModel)

/-- The value of a defined symbol applied to `vs`, which may be too few arguments. -/
noncomputable def partialValue (d : Definition) (vs : List SmtValue) : SmtValue :=
  match (d.params.drop vs.length).map (·.2) with
  | [] => __smtx_model_eval (pushAll W d.params vs) d.body
  | A :: rest => .Fun (code (.inr (d.constant.id, vs))) A (rest.foldr .FunType d.result)

open Classical in
noncomputable def extend : SmtModel where
  usortDom := W.usortDom
  values key :=
    match if key.isVar then none else defs key.name with
    | some d => if key.ty = d.constant.sort then partialValue code W d []
      else relabelAt code key.ty (W.values key)
    | none => relabelAt code key.ty (W.values key)
  nativeFuns e A B v :=
    match code.symm e with
    | .inl r => relabelAt code B (native_eval_fun_apply W r A B v)
    | .inr (id, vs) =>
      match (defs id).map fun d => partialValue code W d (vs ++ [v]) with
      | some w => if InSort W B w then w else __smtx_type_default B
      | none => __smtx_type_default B

end

/-- What `extend` needs of a definition. -/
structure Definition.Ok (d : Definition) : Prop where
  sort : d.constant.sort = (d.params.map (·.2)).foldr .FunType d.result
  wf : __smtx_type_wf d.constant.sort = true
  body : __smtx_typeof d.body = d.result
  free : reserved d.constant.id = false

variable {code : ℝ ⊕ native_String × List SmtValue ≃ ℝ} {W W' : SmtModel}

theorem wf_function {A B : SmtType} (h : __smtx_type_wf (.FunType A B) = true) :
    A ≠ .None ∧ __smtx_type_wf B = true := by
  simp only [__smtx_type_wf, native_and, Bool.and_eq_true] at h
  refine ⟨?_, h.2⟩
  rintro rfl
  simp [__smtx_type_wf_component, __smtx_type_wf_rec, native_and] at h

theorem wf_argument {A B : SmtType} (h : __smtx_type_wf (.FunType A B) = true)
    (hA : isFunction A = false) : __smtx_type_wf A = true := by
  simp only [__smtx_type_wf, native_and, Bool.and_eq_true] at h
  cases A <;> first | exact h.1 | rfl | simp [isFunction] at hA

theorem relabelAt_inSort {T : SmtType} {v : SmtValue} (h : InSort W T v) :
    InSort W T (relabelAt code T v) := by
  unfold relabelAt
  split
  · cases v <;> simpa [relabel, InSort, __smtx_typeof_value, __smtx_value_canonical] using h
  · exact h

theorem relabelAt_default (h0 : code (.inl 0) = 0) (T : SmtType) :
    relabelAt code T (__smtx_type_default T) = __smtx_type_default T := by
  cases T <;> simp [relabelAt, isFunction, relabel, __smtx_type_default, native_default_fun_id, h0]

theorem relabelAt_value {T : SmtType} (h : isFunction T = false) (v : SmtValue) :
    relabelAt code T v = v := by simp [relabelAt, h]

/-- The sort of what a function gives. -/
def codomain : SmtValue → SmtType
  | .Fun _ _ B => B
  | _ => .None

theorem apply_functions (h : W'.nativeFuns = W.nativeFuns) (f v : SmtValue) :
    __smtx_model_eval_apply W' f v = __smtx_model_eval_apply W f v := by
  cases f <;> cases v <;>
    simp [__smtx_model_eval_apply, native_eval_fun_apply, model_fun_lookup, h]

theorem apply_fun {e : ℝ} {A B : SmtType} {v : SmtValue} (hv : v ≠ .NotValue) :
    __smtx_model_eval_apply W (.Fun e A B) v = native_eval_fun_apply W e A B v := by
  cases v <;> simp [__smtx_model_eval_apply] at hv ⊢

theorem extend_apply {defs : native_String → Option Definition} (h0 : code (.inl 0) = 0)
    (f v : SmtValue) :
    __smtx_model_eval_apply (extend code defs W) (relabel code f) v =
      relabelAt code (codomain f) (__smtx_model_eval_apply W f v) := by
  by_cases hv : v = .NotValue
  · subst hv
    have : ∀ (M : SmtModel) (f : SmtValue), __smtx_model_eval_apply M f .NotValue = .NotValue := by
      intro M f; cases f <;> rfl
    simp only [this, relabelAt, relabel, ite_self]
  cases f with
  | Fun e A B =>
    simp only [relabel, apply_fun hv, codomain, native_eval_fun_apply, native_default_fun_id]
    by_cases he : e = 0
    · simp [he, h0, relabelAt_default]
    · have : code (.inl e) ≠ 0 := fun h => he (Sum.inl_injective (code.injective (h.trans h0.symm)))
      simp [he, this, model_fun_lookup, extend, native_eval_fun_apply, native_default_fun_id]
  | _ => cases v <;> simp [relabel, relabelAt, isFunction, codomain, __smtx_model_eval_apply]

theorem pushAll_wf : ∀ {xs : List Variable} {vs : List SmtValue} {W : SmtModel}, model_wf W →
    List.Forall₂ (fun (x : Variable) v => __smtx_type_wf x.2 = true ∧ InSort W x.2 v) xs vs →
    model_wf (pushAll W xs vs) ∧ (pushAll W xs vs).usortDom = W.usortDom
  | [], _, W, hW, _ => by simpa [pushAll] using hW
  | x :: xs, _, W, hW, .cons (l₂ := vs) hv hvs =>
    pushAll_wf (W := native_model_push W x.1 x.2 _)
      (model_total_typed_push hW x.1 x.2 _ hv.1 hv.2.1 hv.2.2) hvs

theorem sortOf_wf : ∀ {xs : List Variable} {T : SmtType}, __smtx_type_wf (sortOf xs T) = true →
    (∀ x ∈ xs, isFunction x.2 = false) →
    (∀ x ∈ xs, __smtx_type_wf x.2 = true) ∧ __smtx_type_wf T = true
  | [], _, h, _ => ⟨by simp, h⟩
  | x :: xs, T, h, hxs => by
    have hx := wf_argument h (hxs x (by simp))
    obtain ⟨h1, h2⟩ := sortOf_wf (wf_function h).2 fun y hy => hxs y (by simp [hy])
    refine ⟨fun y hy => ?_, h2⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact h1 y hy

theorem sortOf_drop_wf {xs : List Variable} {T : SmtType} (h : __smtx_type_wf (sortOf xs T) = true) :
    ∀ n, __smtx_type_wf (sortOf (xs.drop n) T) = true := by
  intro n
  induction n generalizing xs with
  | zero => simpa using h
  | succ n ih =>
    cases xs with
    | nil => simpa using h
    | cons x xs => exact ih (wf_function h).2

/-- Values for the first variables of `xs`. -/
def Fits (W : SmtModel) (xs : List Variable) (vs : List SmtValue) : Prop :=
  vs.length ≤ xs.length ∧ List.Forall₂ (fun (x : Variable) v => InSort W x.2 v) (xs.take vs.length) vs

theorem Definition.Ok.value [Style] {d : Definition} (hd : d.Ok) (hW : model_wf W)
    (hf : ∀ x ∈ d.params, isFunction x.2 = false) {vs : List SmtValue} (hvs : Fits W d.params vs) :
    InSort W (sortOf (d.params.drop vs.length) d.result) (partialValue code W d vs) := by
  unfold partialValue
  have hwf : __smtx_type_wf (sortOf d.params d.result) = true := by
    have := hd.wf
    rwa [hd.sort] at this
  cases hdrop : d.params.drop vs.length with
  | nil =>
    have hlen : d.params.length ≤ vs.length := by simpa using hdrop
    have hall := hvs.2
    rw [List.take_of_length_le hlen] at hall
    obtain ⟨hwfs, hT⟩ := sortOf_wf hwf hf
    have : List.Forall₂ (fun (x : Variable) v => __smtx_type_wf x.2 = true ∧ InSort W x.2 v)
        d.params vs := by
      clear hvs hdrop hlen hwf hd hf
      generalize d.params = xs at hall hwfs
      induction hall with
      | nil => exact .nil
      | cons h _ ih =>
        exact .cons ⟨hwfs _ (by simp), h⟩ (ih fun x hx => hwfs x (by simp [hx]))
    obtain ⟨hwf', hdom⟩ := pushAll_wf hW this
    have hbody : typed d.body := by
      simp only [typed, hd.body, bne_iff_ne, ne_eq]
      rintro h
      rw [h] at hT
      simp [__smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec, native_and] at hT
    have := eval_inSort hwf' hbody
    rw [hd.body] at this
    simpa [sortOf, InSort, hdom] using this
  | cons x xs => simp [sortOf, InSort, __smtx_typeof_value, __smtx_value_canonical]

section

variable {defs : native_String → Option Definition}

/-- What is asked of the definitions: they are well formed, and are under their own names. -/
structure DefinitionsOk (defs : native_String → Option Definition) : Prop where
  ok : ∀ {id d}, defs id = some d → d.Ok ∧ ∀ x ∈ d.params, isFunction x.2 = false
  id : ∀ {id d}, defs id = some d → d.constant.id = id

theorem extend_wf [Style] (hdefs : DefinitionsOk defs) (hW : model_wf W) :
    model_wf (extend code defs W) := by
  have hvalues : ∀ isVar s T, __smtx_type_wf T = true →
      InSort W T ((extend code defs W).values ⟨isVar, s, T⟩) := by
    intro isVar s T hT
    have old := relabelAt_inSort (code := code) (T := T) (v := W.values ⟨isVar, s, T⟩)
      ⟨hW.1 _ _ _ hT, hW.2.1 _ _ _ hT⟩
    simp only [extend]
    split
    · rename_i d hd
      split
      · rename_i hs
        have hd' : defs s = some d := by
          cases isVar <;> simp at hd
          exact hd
        obtain ⟨hok, hf⟩ := hdefs.ok hd'
        have := hok.value (code := code) hW hf (vs := []) ⟨by simp, by simp⟩
        rw [hs, hok.sort]
        simpa using this
      · exact old
    · exact old
  refine ⟨fun b s T h => (hvalues b s T h).1, fun b s T h => (hvalues b s T h).2, ?_, hW.2.2.2⟩
  intro e A B v hwf hv
  obtain ⟨-, hB⟩ := wf_function hwf
  have hdefault : InSort W B (__smtx_type_default B) :=
    type_default_typed_canonical_of_type_wf hW.2.2.2 B hB
  change InSort W B _
  simp only [native_eval_fun_apply]
  split
  · exact hdefault
  · simp only [model_fun_lookup, extend]
    split
    · exact relabelAt_inSort (hW.2.2.1 _ _ _ _ hwf hv)
    · split
      · split
        · assumption
        · exact hdefault
      · exact hdefault

end

/-! ## Terms that keep their values -/

/-- `W'` has the functions of `W` under new numbers, and maybe more functions and other values
for the symbols `defined`. -/
structure Extends (code : ℝ ⊕ native_String × List SmtValue ≃ ℝ) (defined : native_String → Bool)
    (W W' : SmtModel) : Prop where
  wf : model_wf W
  domain : W'.usortDom = W.usortDom
  vars : ∀ s T, isFunction T = false → native_model_var_lookup W' s T = native_model_var_lookup W s T
  constants : ∀ s T, defined s = false →
    native_model_lookup W' s T = relabelAt code T (native_model_lookup W s T)
  apply : ∀ f v, __smtx_model_eval_apply W' (relabel code f) v =
    relabelAt code (codomain f) (__smtx_model_eval_apply W f v)

variable {defined : native_String → Bool}

theorem Extends.push (h : Extends code defined W W') (s : native_String) {T : SmtType} {v : SmtValue}
    (hT : __smtx_type_wf T = true) (hv : InSort W T v) :
    Extends code defined (native_model_push W s T v) (native_model_push W' s T v) where
  wf := model_total_typed_push h.wf s T v hT hv.1 hv.2
  domain := h.domain
  vars s' T' hT' := by
    simp only [native_model_var_lookup, native_model_push]
    split
    · rfl
    · exact h.vars s' T' hT'
  constants s' T' hs := by
    simpa [native_model_lookup, native_model_push, model_key] using h.constants s' T' hs
  apply f v' := by
    have h1 := apply_functions (W := W') (W' := native_model_push W' s T v) rfl
    have h2 := apply_functions (W := W) (W' := native_model_push W s T v) rfl
    rw [h1, h2]
    exact h.apply f v'

/-- What becomes of the value of a term. `T` is what `firstOrder` gives for it. -/
def Carried (code : ℝ ⊕ native_String × List SmtValue ≃ ℝ) (W W' : SmtModel) (t : SmtTerm)
    (T : SmtType) : Prop :=
  if isFunction T then __smtx_type_wf T = true ∧ __smtx_typeof_value (__smtx_model_eval W t) = T ∧
    __smtx_model_eval W' t = relabel code (__smtx_model_eval W t)
  else __smtx_model_eval W' t = __smtx_model_eval W t

theorem carried_value {t : SmtTerm} {r : Option SmtType} {T : SmtType}
    (h : ∀ {T}, r = some T → Carried code W W' t T) (hr : value r = some T) :
    T = .None ∧ __smtx_model_eval W' t = __smtx_model_eval W t := by
  unfold value at hr
  split at hr <;> try contradiction
  rename_i h'
  obtain rfl := Option.some.inj (h'.symm.trans hr)
  exact ⟨rfl, by simpa [Carried, isFunction] using h h'⟩

theorem then_some {a b : Option SmtType} {T : SmtType} (h : (a *> b) = some T) :
    (∃ S, a = some S) ∧ b = some T := by
  cases a <;> simp_all [SeqRight.seqRight]

/-- A constant that is a function on values that are not functions, such as division by 0. -/
theorem Extends.applyConstant (h : Extends code defined W W') {s : native_String} {A B : SmtType}
    (hs : defined s = false) (hwf : __smtx_type_wf (.FunType A B) = true) (hB : isFunction B = false)
    (v : SmtValue) :
    __smtx_model_eval_apply W' (native_model_lookup W' s (.FunType A B)) v =
      __smtx_model_eval_apply W (native_model_lookup W s (.FunType A B)) v := by
  rw [h.constants _ _ hs]
  obtain ⟨e, he⟩ := fun_value_canonical (h.wf.1 false s _ hwf)
  change native_model_lookup W s _ = _ at he
  rw [he]
  exact (h.apply (.Fun e A B) v).trans (relabelAt_value hB _)

/-- A constructor applied to some arguments. -/
def isData : SmtValue → Prop
  | .DtCons .. | .Apply .. | .NotValue => True
  | _ => False

theorem isData.apply {f : SmtValue} (h : isData f) (W W' : SmtModel) (v : SmtValue) :
    __smtx_model_eval_apply W' f v = __smtx_model_eval_apply W f v ∧
      isData (__smtx_model_eval_apply W f v) := by
  cases f <;> simp only [isData] at h <;> cases v <;> simp [__smtx_model_eval_apply, isData]

theorem construction_isData (W : SmtModel) : ∀ {t : SmtTerm}, isConstruction t = true →
    isData (__smtx_model_eval W t)
  | .DtCons .., _ => trivial
  | .Apply (.DtCons ..) x, h =>
    ((construction_isData W (t := .DtCons ..) h).apply W W (__smtx_model_eval W x)).2
  | .Apply (.Apply f y) x, h =>
    ((construction_isData W (t := .Apply f y) h).apply W W (__smtx_model_eval W x)).2

theorem wf_div : __smtx_type_wf (.FunType .Int .Int) = true ∧
    __smtx_type_wf (.FunType .Real .Real) = true := by
  constructor <;> simp [__smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec, native_and]

theorem map_diff_domain (h : W'.usortDom = W.usortDom) (a b : SmtValue) :
    __smtx_map_diff W' a b = __smtx_map_diff W a b := by
  obtain ⟨_, _, _⟩ := W
  obtain ⟨_, _, _⟩ := W'
  obtain rfl : _ = _ := h
  cases a <;> cases b <;> rfl

theorem seq_nth_constants (h : ∀ T, native_model_lookup W' native_oob_seq_nth_id (.Map (.Seq T)
      (.Map .Int T)) = native_model_lookup W native_oob_seq_nth_id (.Map (.Seq T) (.Map .Int T)))
    (a b : SmtValue) : __smtx_seq_nth W' a b = __smtx_seq_nth W a b := by
  unfold __smtx_seq_nth
  split <;> try rfl
  rename_i s n
  generalize __smtx_typeof_seq_value s = T
  cases T <;> simp only [__smtx_seq_nth_wrong, h]

theorem eval_push_congr {x : native_String} {S : SmtType} {a : SmtTerm} (hd : W'.usortDom = W.usortDom)
    (h : ∀ v, InSort W S v → __smtx_model_eval (native_model_push W' x S v) a =
      __smtx_model_eval (native_model_push W x S v) a) :
    __smtx_model_eval W' (.forall x S a) = __smtx_model_eval W (.forall x S a) ∧
      __smtx_model_eval W' (.exists x S a) = __smtx_model_eval W (.exists x S a) := by
  have hif {p q : Prop} (hp : Decidable p) (hq : Decidable q) (h : p ↔ q) :
      (if _ : p then SmtValue.Boolean true else .Boolean false) =
        if _ : q then SmtValue.Boolean true else .Boolean false := by
    by_cases hp' : p <;> simp [hp', ← h]
  constructor <;> simp only [__smtx_model_eval] <;> refine hif _ _ ?_
  · refine forall_congr' fun v => forall_congr' fun h1 => ?_
    rw [hd]
    exact forall_congr' fun h2 => by rw [h v ⟨h1, h2⟩]
  · refine exists_congr fun v => and_congr_right fun h1 => ?_
    rw [hd]
    exact and_congr_right fun h2 => by rw [h v ⟨h1, h2⟩]

/-- Whether an application of `f` is the application of its value. -/
def isSelector : SmtTerm → Bool
  | .DtSel .. | .DtTester .. => true
  | _ => false

theorem eval_application {f : SmtTerm} (h : isSelector f = false) (W : SmtModel) (x : SmtTerm) :
    __smtx_model_eval W (.Apply f x) =
      __smtx_model_eval_apply W (__smtx_model_eval W f) (__smtx_model_eval W x) := by
  cases f <;> first | rfl | contradiction

theorem firstOrder_application {f : SmtTerm} (h : isSelector f = false) (x : SmtTerm) :
    firstOrder defined (.Apply f x) = (value (firstOrder defined x) *>
      match firstOrder defined f with
      | some (.FunType A B) =>
        if __smtx_typeof x = A then some (if isFunction B then B else .None) else none
      | some _ => if isConstruction f then some .None else none
      | none => none) := by
  cases f <;> first | rfl | contradiction

theorem Extends.application [Style] (h : Extends code defined W W') {f x : SmtTerm} {S T : SmtType}
    (hs : isSelector f = false) (hf : firstOrder defined f = some S → Carried code W W' f S)
    (hx : __smtx_model_eval W' x = __smtx_model_eval W x)
    (ht : (match firstOrder defined f with
      | some (.FunType A B) =>
        if __smtx_typeof x = A then some (if isFunction B then B else .None) else none
      | some _ => if isConstruction f then some .None else none
      | none => none) = some T) (hS : firstOrder defined f = some S) :
    Carried code W W' (.Apply f x) T := by
  have hf := hf hS
  rw [hS] at ht
  have construction (hS : isFunction S = false) (hc : isConstruction f = true) :
      Carried code W W' (.Apply f x) .None := by
    simp only [Carried, hS, Bool.false_eq_true, ite_false] at hf
    change __smtx_model_eval W' _ = _
    rw [eval_application hs, eval_application hs, hf, hx]
    exact ((construction_isData W hc).apply W W' _).1
  split at ht
  · rename_i A B hAB
    obtain rfl := Option.some.inj hAB
    split at ht <;> try contradiction
    rename_i hA
    obtain rfl := Option.some.inj ht
    simp only [Carried, isFunction, ite_true] at hf
    obtain ⟨hwf, htype, hf⟩ := hf
    obtain ⟨hA', hB⟩ := wf_function hwf
    have hxT := eval_type h.wf (t := x) (by simpa [typed, hA] using hA')
    have hr : __smtx_typeof_value (__smtx_model_eval W (.Apply f x)) = B := by
      rw [eval_application hs]
      exact typeof_value_model_eval_apply_fun_value W h.wf hA' hwf htype (hxT.trans hA)
    have he : __smtx_model_eval W' (.Apply f x) =
        relabelAt code B (__smtx_model_eval W (.Apply f x)) := by
      rw [eval_application hs, eval_application hs, hf, hx, h.apply]
      obtain ⟨e, he⟩ := fun_value_canonical htype
      rw [he]
      rfl
    cases hB' : isFunction B with
    | true =>
      simp only [ite_true, Carried, hB']
      exact ⟨hB, hr, by simpa [relabelAt, hB'] using he⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact he.trans (relabelAt_value hB' _)
  · rename_i hn hS'
    split at ht <;> try contradiction
    rename_i hc
    obtain rfl := Option.some.inj ht
    obtain rfl := Option.some.inj hS'
    refine construction ?_ hc
    cases S <;> first | rfl | exact absurd rfl (hn _ _)
  · contradiction

end Noesis.LogosTheories
