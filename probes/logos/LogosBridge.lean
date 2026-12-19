import Noesis.Eunoia.Ethos
import Noesis.Proof.BoolInt
import Cpc.Proofs.TypePreservation.Full
import Cpc.Proofs.CommonBoolOps
import Cpc.Proofs.TypePreservation.Nonvacuity

/-! Model correspondence for Noesis terms and Logos assertions. -/

namespace Noesis.LogosBridge

open Eunoia SmtEval Smtm
open Noesis.Model (value quantify constValue interp Sorted RefutedTerms Assignment)

set_option linter.internalConstructors false

/-- SMT values and the curried operators needed to evaluate CPC applications. -/
inductive Value where
  | smt (v : SmtValue)
  | unary (f : SmtValue → SmtValue)
  | binary (f : SmtValue → SmtValue → SmtValue)

private def ofSmt : SmtValue → Option Value
  | .NotValue => none
  | v => some (.smt v)

private noncomputable def applyValue (M : SmtModel) : Value → Value → Option Value
  | .smt f, .smt v => ofSmt (__smtx_model_eval_apply M f v)
  | .unary f, .smt v => ofSmt (f v)
  | .binary f, .smt v => some (.unary (f v))
  | _, _ => none

noncomputable def signatureValue : String → Option Value
  | "true" => some (.smt (.Boolean true))
  | "false" => some (.smt (.Boolean false))
  | "not" => some (.unary __smtx_model_eval_not)
  | "and" => some (.binary __smtx_model_eval_and)
  | "or" => some (.binary __smtx_model_eval_or)
  | "=" => some (.binary __smtx_model_eval_eq)
  | "+" => some (.binary __smtx_model_eval_plus)
  | "*" => some (.binary __smtx_model_eval_mult)
  | "=>" => some (.binary __smtx_model_eval_imp)
  | "-" => some (.binary __smtx_model_eval__)
  | "-|2" => some (.unary __smtx_model_eval_uneg)
  | "<" => some (.binary __smtx_model_eval_lt)
  | ">" => some (.binary __smtx_model_eval_gt)
  | "<=" => some (.binary __smtx_model_eval_leq)
  | ">=" => some (.binary __smtx_model_eval_geq)
  | _ => none

/-- The sorts of the first fragment, including curried function declarations. -/
def readSort : Term → Option SmtType
  | .const "Bool" => some .Bool
  | .const "Int" => some .Int
  | .app (.app (.const "->") a) b => do
    let ty := SmtType.FunType (← readSort a) (← readSort b)
    if __smtx_type_wf ty then some ty else none
  | _ => none

private def sortedValue (M : SmtModel) (ty : SmtType) : Value → Prop
  | .smt v => __smtx_typeof_value v = ty ∧ __smtx_value_canonical M.usortDom v = true
  | _ => False

private noncomputable def boolValue (p : Prop) : Value :=
  .smt (.Boolean (Classical.propDecidable p |>.decide))

/-- An arbitrary Logos function interpretation supplies the values of declared functions. -/
noncomputable def model (M : SmtModel) : Noesis.Model where
  Val := Value
  Ty := SmtType
  sort := readSort
  inSort := sortedValue M
  bool := boolValue
  const := signatureValue
  numeral := fun n => some (.smt (.Numeral n))
  rational := fun _ _ => none
  binary := fun _ => none
  string := fun _ => none
  apply := applyValue M
  quantifier := fun q => if q = "forall" then some true else if q = "exists" then some false else none

@[simp] private theorem boolValue_true : boolValue True = .smt (.Boolean true) := by
  simp [boolValue]

/-- Each Logos model key records the CPC declaration it interprets. -/
abbrev Declarations := List (SmtModelKey × (String × Term))

def Declarations.constants (ds : Declarations) : List (String × Term) := ds.map Prod.snd

def Declarations.valid (ds : Declarations) : Prop :=
  ∀ d ∈ ds, readSort d.2.2 = some d.1.ty

private def Declarations.withValues (ds : Declarations) (M : SmtModel) (J : String → Value) :
    SmtModel :=
  { M with values := fun key =>
      match ds.lookup key with
      | some (name, _) =>
        match J name with
        | .smt v => v
        | _ => M.values key
      | none => M.values key }

private theorem lookup_mem {ds : Declarations} {key : SmtModelKey} {d : String × Term}
    (h : ds.lookup key = some d) : (key, d) ∈ ds := by
  obtain ⟨l, r, rfl, _⟩ := List.lookup_eq_some_iff.mp h
  simp

private theorem Declarations.withValues_wf {ds : Declarations} {M : SmtModel}
    {J : String → Value} (hd : ds.valid) (hM : model_wf M) (hJ : Sorted (model M) ds.constants J) :
    model_wf (ds.withValues M J) := by
  have lookupSorted : ∀ isVar name ty, __smtx_type_wf ty = true →
      sortedValue M ty (.smt ((ds.withValues M J).values ⟨isVar, name, ty⟩)) := by
    intro isVar name ty hwf
    let key : SmtModelKey := ⟨isVar, name, ty⟩
    change sortedValue M ty (.smt ((ds.withValues M J).values key))
    cases h : ds.lookup key with
    | none =>
      simpa [Declarations.withValues, h, sortedValue] using
        And.intro (hM.1 isVar name ty hwf) (hM.2.1 isVar name ty hwf)
    | some d =>
      obtain ⟨c, t⟩ := d
      have hm := lookup_mem h
      obtain ⟨s, hs, hv⟩ := hJ (c, t) (List.mem_map_of_mem hm)
      have hs' := hd (key, (c, t)) hm
      have he : s = ty := Option.some.inj (hs.symm.trans hs')
      subst s
      change sortedValue M ty (J c) at hv
      cases hc : J c <;> simp [Declarations.withValues, h, hc, sortedValue] at hv ⊢
      assumption
  exact ⟨fun b n t ht => (lookupSorted b n t ht).1, fun b n t ht => (lookupSorted b n t ht).2,
    hM.2.2.1, hM.2.2.2⟩

private structure World (base : SmtModel) (ds : Declarations) (J : String → Value) where
  smt : SmtModel
  wf : model_wf smt
  functions : smt.nativeFuns = base.nativeFuns
  domain : smt.usortDom = base.usortDom
  globals : ∀ name ty c t, ds.lookup (model_key name ty) = some (c, t) →
    J c = .smt (native_model_lookup smt name ty)

private def World.push {base ds J} (w : World base ds J) (name : native_String)
    (ty : SmtType) (v : SmtValue) (hwf : __smtx_type_wf ty = true)
    (h : sortedValue base ty (.smt v)) : World base ds J where
  smt := native_model_push w.smt name ty v
  wf := model_total_typed_push w.wf name ty v hwf h.1 (by
    change __smtx_value_canonical _ v = true
    rw [w.domain]
    exact h.2)
  functions := w.functions
  domain := w.domain
  globals := by
    intro n T c t hd
    simpa [native_model_lookup, native_model_push, model_key] using w.globals n T c t hd

private theorem Declarations.world {M : SmtModel} {ds : Declarations} {J : String → Value}
    (hd : ds.valid) (hM : model_wf M) (hJ : Sorted (model M) ds.constants J) :
    Nonempty (World M ds J) := by
  refine ⟨⟨ds.withValues M J, ds.withValues_wf hd hM hJ, rfl, rfl, ?_⟩⟩
  intro n T c t h
  obtain ⟨s, _, hv⟩ := hJ (c, t) (List.mem_map_of_mem (lookup_mem h))
  change sortedValue M s (J c) at hv
  cases hc : J c <;> simp [hc, sortedValue] at hv
  simp [Declarations.withValues, native_model_lookup, h, hc]

/-- Only Boolean and integer variables are bound in the first fragment. -/
inductive BaseSort where
  | bool | int
  deriving DecidableEq

def BaseSort.cpc : BaseSort → Term
  | .bool => .const "Bool"
  | .int => .const "Int"

def BaseSort.smt : BaseSort → SmtType
  | .bool => .Bool
  | .int => .Int

@[simp] private theorem BaseSort.readSort (b : BaseSort) : readSort b.cpc = some b.smt := by
  cases b <;> rfl

@[simp] private theorem BaseSort.wf (b : BaseSort) : __smtx_type_wf b.smt = true := by
  cases b <;> simp [BaseSort.smt, __smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec,
    native_and]

@[simp] private theorem BaseSort.cpc_eq {a b : BaseSort} : a.cpc = b.cpc ↔ a = b := by
  cases a <;> cases b <;> decide

@[simp] private theorem BaseSort.smt_eq {a b : BaseSort} : a.smt = b.smt ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem name_eq {x y : String} : native_string_lit x = native_string_lit y ↔ x = y := by
  rw [← String.toList_inj]
  exact List.map_inj_right (fun _ _ h => Char.toNat_inj.mp h)

private def Bound (M : SmtModel) (vars : List (String × BaseSort)) (N : SmtModel)
    (σ : Assignment (model M)) : Prop :=
  ∀ (x : String) (b : BaseSort), (x, b) ∈ vars →
    σ x b.cpc = some (.smt (native_model_var_lookup N (native_string_lit x) b.smt))

private theorem Bound.bind {M N vars σ} (h : Bound M vars N σ) (x : String) (b : BaseSort)
    (v : SmtValue) :
    Bound M ((x, b) :: vars) (native_model_push N (native_string_lit x) b.smt v)
      (σ.bind x b.cpc (.smt v)) := by
  intro y a hy
  by_cases he : y = x ∧ a = b
  · obtain ⟨rfl, rfl⟩ := he
    simp [Noesis.Model.Assignment.bind, native_model_push, native_model_var_lookup]
  · simp [Noesis.Model.Assignment.bind, native_model_push, native_model_var_lookup, name_eq, he]
    exact h y a (by simpa [Prod.mk.injEq, he] using hy)

/-- A CPC term and its SMT translation evaluate to the same value in corresponding
    environments. The variable context records where a CPC assignment is defined. -/
def Agrees (sig : Scope) (ds : Declarations) (vars : List (String × BaseSort))
    (cpc : Term) (smt : SmtTerm) : Prop :=
  ∀ (M : SmtModel) (J : String → Value) (w : World M ds J) (σ : Assignment (model M)),
    Bound M vars w.smt σ →
    value (model M) sig (interp (model M) ds.constants J) σ cpc =
      some (.smt (__smtx_model_eval w.smt smt))

private theorem ofSmt_eval {N : SmtModel} (hN : model_wf N) {t : SmtTerm}
    (ht : __smtx_typeof t ≠ .None) :
    ofSmt (__smtx_model_eval N t) = some (.smt (__smtx_model_eval N t)) := by
  have h := smt_model_eval_preserves_type_of_non_none N hN t ht
  cases he : __smtx_model_eval N t <;> simp [ofSmt]
  exact ht (h.symm.trans (by simp [he, __smtx_typeof_value]))

namespace Agrees

theorem constant {ds : Declarations} {sig vars name ty c t}
    (h : ds.lookup (model_key name ty) = some (c, t)) :
    Agrees sig ds vars (.const c) (.UConst name ty) := by
  intro M J w σ _
  have hm : c ∈ ds.constants.map Prod.fst :=
    List.mem_map_of_mem (List.mem_map_of_mem (lookup_mem h))
  simp [value, constValue, interp, hm, w.globals _ _ _ _ h, __smtx_model_eval]

theorem boundVar {ds : Declarations} {sig vars x b} (h : (x, b) ∈ vars) :
    Agrees sig ds vars (.var x b.cpc) (.Var (native_string_lit x) b.smt) :=
  fun _ _ _ _ hb => hb x b h

theorem numeral {ds : Declarations} {sig vars} (n : Int) :
    Agrees sig ds vars (.numeral n) (.Numeral n) :=
  fun _ _ _ _ _ => rfl

private theorem symbol {ds : Declarations} (M : SmtModel) (J : String → Value) {op : String}
    (h : op ∉ ds.constants.map Prod.fst) :
    constValue (model M) (interp (model M) ds.constants J) op = signatureValue op := by
  simp [constValue, interp, model, h]

theorem negation {ds : Declarations} {sig vars a A} (ha : Agrees sig ds vars a A)
    (hf : "not" ∉ ds.constants.map Prod.fst) (ht : __smtx_typeof (.not A) ≠ .None) :
    Agrees sig ds vars (.app (.const "not") a) (.not A) := by
  intro M J w σ hσ
  change (do
    let f ← constValue (model M) (interp (model M) ds.constants J) "not"
    let a ← value (model M) sig (interp (model M) ds.constants J) σ a
    applyValue M f a) = _
  rw [symbol M J hf, ha M J w σ hσ]
  exact ofSmt_eval w.wf ht

theorem opposite {ds : Declarations} {sig vars a A} (ha : Agrees sig ds vars a A)
    (hf : "-|2" ∉ ds.constants.map Prod.fst) (ht : __smtx_typeof (.uneg A) ≠ .None) :
    Agrees sig ds vars (.app (.const "-|2") a) (.uneg A) := by
  intro M J w σ hσ
  change (do
    let f ← constValue (model M) (interp (model M) ds.constants J) "-|2"
    let a ← value (model M) sig (interp (model M) ds.constants J) σ a
    applyValue M f a) = _
  rw [symbol M J hf, ha M J w σ hσ]
  exact ofSmt_eval w.wf ht

/-- The evaluated arguments of a binary operator with a nonbinding head. -/
private theorem binary {ds : Declarations} {sig vars a A b B op F f}
    (ha : Agrees sig ds vars a A) (hb : Agrees sig ds vars b B)
    (hf : op ∉ ds.constants.map Prod.fst)
    (hop : signatureValue op = some (.binary f))
    (hq : ∀ M, (model M).quantifier op = none)
    (he : ∀ M, __smtx_model_eval M F = f (__smtx_model_eval M A) (__smtx_model_eval M B))
    (ht : __smtx_typeof F ≠ .None) :
    Agrees sig ds vars (.app (.app (.const op) a) b) F := by
  intro M J w σ hσ
  rw [value]
  simp only [hq, symbol M J hf, hop, ha M J w σ hσ, hb M J w σ hσ]
  change ofSmt (f (__smtx_model_eval w.smt A) (__smtx_model_eval w.smt B)) = _
  rw [← he]
  exact ofSmt_eval w.wf ht

theorem truth {ds : Declarations} {sig vars}
    (h : "true" ∉ ds.constants.map Prod.fst) :
    Agrees sig ds vars (.const "true") (.Boolean true) := by
  intro M J w σ _
  exact symbol M J h

theorem falsity {ds : Declarations} {sig vars}
    (h : "false" ∉ ds.constants.map Prod.fst) :
    Agrees sig ds vars (.const "false") (.Boolean false) := by
  intro M J w σ _
  exact symbol M J h

/-- An application headed by a builtin binder is evaluated through its binder list. -/
private def ordinaryApplication : Term → Bool
  | .app (.const q) _ => q != "forall" && q != "exists"
  | _ => true

private theorem value_application (M : SmtModel) (sig : Scope) (I : String → Option Value)
    (σ : Assignment (model M)) {f : Term} (a : Term) (h : ordinaryApplication f = true) :
    value (model M) sig I σ (.app f a) = (do
      let fValue ← value (model M) sig I σ f
      let aValue ← value (model M) sig I σ a
      applyValue M fValue aValue) := by
  cases f with
  | app g b =>
    cases g with
    | const q =>
      have hq : q ≠ "forall" ∧ q ≠ "exists" := by simpa [ordinaryApplication] using h
      simp [value, model, hq.1, hq.2, Option.bind_eq_bind, Option.bind_assoc]
    | _ => rfl
  | _ => rfl

/-- The heads that translate as ordinary function application in this fragment. -/
private def functionHead : SmtTerm → Bool
  | .UConst .. | .Var .. | .Apply .. => true
  | _ => false

private theorem eval_application (M : SmtModel) {F : SmtTerm} (A : SmtTerm)
    (h : functionHead F = true) :
    __smtx_model_eval M (.Apply F A) =
      __smtx_model_eval_apply M (__smtx_model_eval M F) (__smtx_model_eval M A) := by
  cases F <;> first | rfl | contradiction

theorem application {ds : Declarations} {sig vars f F a A}
    (hf : Agrees sig ds vars f F) (ha : Agrees sig ds vars a A)
    (hOrd : ordinaryApplication f = true) (hHead : functionHead F = true)
    (ht : __smtx_typeof (.Apply F A) ≠ .None) :
    Agrees sig ds vars (.app f a) (.Apply F A) := by
  intro M J w σ hσ
  rw [value_application M sig (interp (model M) ds.constants J) σ a hOrd,
    hf M J w σ hσ, ha M J w σ hσ]
  have he (f v : SmtValue) : __smtx_model_eval_apply M f v =
      __smtx_model_eval_apply w.smt f v := by
    cases f <;> cases v <;> simp [__smtx_model_eval_apply, native_eval_fun_apply, model_fun_lookup,
      w.functions]
  change ofSmt (__smtx_model_eval_apply M _ _) = _
  rw [he, ← eval_application w.smt A hHead]
  exact ofSmt_eval w.wf ht

private theorem true_iff {N : SmtModel} (hN : model_wf N) {A : SmtTerm}
    (hA : __smtx_typeof A = .Bool) :
    __smtx_model_eval N (.not A) = .Boolean true ↔
      __smtx_model_eval N A ≠ .Boolean true := by
  obtain ⟨b, hb⟩ := smt_model_eval_bool_is_boolean N hN A hA
  rw [RuleProofs.model_eval_not_eq, hb]
  cases b <;> decide

/-- The list expression for a single CPC variable. -/
def binder (x : String) (b : BaseSort) : Term :=
  .app (.app (.const "eo::List::cons") (.var x b.cpc)) (.const "eo::List::nil")

theorem forallVar {ds : Declarations} {sig vars a A x b}
    (hs : binderShape sig "forall" = some ("eo::List::cons", .const "eo::List::nil"))
    (ha : Agrees sig ds ((x, b) :: vars) a A) (hA : __smtx_typeof A = .Bool) :
    Agrees sig ds vars (.app (.app (.const "forall") (binder x b)) a)
      (.not (.exists (native_string_lit x) b.smt (.not A))) := by
  classical
  intro M J w σ hσ
  have hq : (model M).quantifier "forall" = some true := rfl
  have hl : binderList "eo::List::cons" (.const "eo::List::nil") (binder x b) =
      some [(x, b.cpc)] := by simp [binderList, binder]
  simp only [value, hq, hs, hl, Option.bind_eq_bind, Option.bind_some, quantify]
  have hsort : (model M).sort b.cpc = some b.smt := b.readSort
  rw [hsort]
  simp only [↓reduceIte]
  change some (boolValue (∀ v, sortedValue M b.smt v →
    value (model M) sig (interp (model M) ds.constants J) (σ.bind x b.cpc v) a =
      some (model M).true)) = _
  let name := native_string_lit x
  let Good := fun v => sortedValue M b.smt (.smt v)
  let holds := fun v => __smtx_model_eval (native_model_push w.smt name b.smt v) A = .Boolean true
  have hCpc : (∀ v, sortedValue M b.smt v →
      value (model M) sig (interp (model M) ds.constants J) (σ.bind x b.cpc v) a =
        some (model M).true) ↔ ∀ v : SmtValue, Good v → holds v := by
    constructor
    · intro h v hv
      have h' := h (.smt v) hv
      rw [ha M J (w.push name b.smt v b.wf hv) _ (hσ.bind x b v)] at h'
      simpa [holds, World.push, Noesis.Model.true, model] using h'
    · intro h v hv
      cases v with
      | smt v =>
        rw [ha M J (w.push name b.smt v b.wf hv) _ (hσ.bind x b v)]
        simpa [holds, World.push, Noesis.Model.true, model] using h v hv
      | unary | binary => exact False.elim hv
  have hSmt : (∃ v, __smtx_typeof_value v = b.smt ∧
      __smtx_value_canonical w.smt.usortDom v = true ∧
      __smtx_model_eval (native_model_push w.smt name b.smt v) (.not A) = .Boolean true) ↔
        ∃ v, Good v ∧ ¬ holds v := by
    rw [w.domain]
    constructor
    · rintro ⟨v, ht, hc, hn⟩
      have hv : Good v := ⟨ht, hc⟩
      exact ⟨v, hv, (true_iff (w.push name b.smt v b.wf hv).wf hA).mp hn⟩
    · rintro ⟨v, hv, hn⟩
      exact ⟨v, hv.1, hv.2, (true_iff (w.push name b.smt v b.wf hv).wf hA).mpr hn⟩
  rw [propext hCpc, RuleProofs.model_eval_not_eq]
  change some (boolValue (∀ v, Good v → holds v)) =
    some (.smt (__smtx_model_eval_not (if _ then .Boolean true else .Boolean false)))
  rw [propext hSmt]
  by_cases h : ∀ v, Good v → holds v
  · have hn : ¬ ∃ v, Good v ∧ ¬ holds v := fun ⟨v, hv, hf⟩ => hf (h v hv)
    simp only [boolValue, ite_eq_right hn, decide_eq_true h]
    rfl
  · have hn : ∃ v, Good v ∧ ¬ holds v := by simpa using h
    simp only [boolValue, ite_eq_left hn, decide_eq_false h]
    rfl

end Agrees

private theorem agrees_left {sig ds vars ts es}
    (h : List.Forall₂ (fun t e => Agrees sig ds vars t (__eo_to_smt e)) ts es)
    {t} (ht : t ∈ ts) : ∃ e ∈ es, Agrees sig ds vars t (__eo_to_smt e) := by
  induction h with
  | nil => simp at ht
  | @cons t' e ts es hte _ ih =>
    rcases List.mem_cons.mp ht with rfl | hm
    · exact ⟨e, List.mem_cons_self, hte⟩
    · obtain ⟨e', he', hh⟩ := ih hm
      exact ⟨e', List.mem_cons_of_mem _ he', hh⟩

private theorem agrees_right {sig ds vars ts es}
    (h : List.Forall₂ (fun t e => Agrees sig ds vars t (__eo_to_smt e)) ts es)
    {e} (he : e ∈ es) : ∃ t ∈ ts, Agrees sig ds vars t (__eo_to_smt e) := by
  induction h with
  | nil => simp at he
  | @cons t e' ts es hte _ ih =>
    rcases List.mem_cons.mp he with rfl | hm
    · exact ⟨t, List.mem_cons_self, hte⟩
    · obtain ⟨t', ht', hh⟩ := ih hm
      exact ⟨t', List.mem_cons_of_mem _ ht', hh⟩

/-- Every matched assertion evaluates to true in this Logos model. -/
def Holds (M : SmtModel) (es : List Eo.Term) : Prop :=
  ∀ e ∈ es, __smtx_model_eval M (__eo_to_smt e) = .Boolean true

/-- Transfer Logos unsatisfiability for all matched terms to the original
query. The same proof works for assumptions and for reference assertions. -/
theorem refutedTerms_of_agreement {sig : Scope} {p : Query}
    {ds : Declarations} {es : List Eo.Term}
    (hd : ds.valid) (hc : p.consts = ds.constants)
    (ha : List.Forall₂ (fun t e => Agrees sig ds [] t (__eo_to_smt e)) p.formulas es)
    (hFalse : ∀ W, model_wf W → ¬ Holds W es)
    (M : SmtModel) (hM : model_wf M) : RefutedTerms (model M) sig p.consts p.formulas := by
  rw [RefutedTerms, hc]
  refine ⟨?_, ?_, ?_⟩
  · intro c hm
    obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hm
    change (readSort d.2.2).isSome
    rw [hd d hd']
    rfl
  · intro J hJ t hm
    obtain ⟨w⟩ := ds.world hd hM hJ
    obtain ⟨e, _, he⟩ := agrees_left ha hm
    rw [he M J w .empty (by simp [Bound])]
    rfl
  · rintro ⟨J, hJ, htrue⟩
    obtain ⟨w⟩ := ds.world hd hM hJ
    apply hFalse w.smt w.wf
    intro e he
    obtain ⟨t, hm, hAgree⟩ := agrees_right ha he
    have hValue := htrue t hm
    rw [hAgree M J w .empty (by simp [Bound])] at hValue
    simpa [Noesis.Model.true, model] using hValue

/-! ## Checking the fragment -/

/-- Kairos numbers declarations in order. Telos encodes the name.
Agreement is checked against the resulting keys in both cases. -/
def allocate (idOf : Nat → String → Nat) (i : Nat) : (cs : List (String × Term)) →
    Option {ds : Declarations // ds.valid ∧ cs = ds.constants}
  | [] => some ⟨[], by simp [Declarations.valid, Declarations.constants]⟩
  | c :: cs => do
    match hs : readSort c.2 with
    | none => none
    | some ty =>
      let ⟨ds, hd, hc⟩ ← allocate idOf (i + 1) cs
      let key := model_key (native_uconst_id (idOf i c.1)) ty
      return ⟨(key, c) :: ds, by
        constructor
        · intro d hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hs
          · exact hd d hm
        · simp [Declarations.constants, hc]⟩

private def require (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

private def checkBaseSort (t : Term) (T : SmtType) : Option {b : BaseSort // b.cpc = t ∧ b.smt = T} :=
  if h : t = .const "Bool" ∧ T = .Bool then some ⟨.bool, h.1.symm, h.2.symm⟩
  else if h : t = .const "Int" ∧ T = .Int then some ⟨.int, h.1.symm, h.2.symm⟩
  else none

private def checkTerms (sig : Scope) (ds : Declarations) (vars : List (String × BaseSort)) :
    (cpc : Term) → (smt : SmtTerm) → Option (PLift (Agrees sig ds vars cpc smt))
  | .const c, .UConst name T => do
    match h : ds.lookup (model_key name T) with
    | none => none
    | some (x, ty) =>
      let ⟨he⟩ ← require (c = x)
      return ⟨he ▸ Agrees.constant h⟩
  | .const c, .Boolean true => do
    let ⟨he⟩ ← require (c = "true")
    let ⟨hf⟩ ← require ("true" ∉ ds.constants.map Prod.fst)
    return ⟨he ▸ Agrees.truth hf⟩
  | .const c, .Boolean false => do
    let ⟨he⟩ ← require (c = "false")
    let ⟨hf⟩ ← require ("false" ∉ ds.constants.map Prod.fst)
    return ⟨he ▸ Agrees.falsity hf⟩
  | .numeral n, .Numeral m => do
    let ⟨he⟩ ← require (m = n)
    return ⟨by subst m; exact Agrees.numeral n⟩
  | .var x t, .Var name T => do
    let ⟨b, ht, hT⟩ ← checkBaseSort t T
    let ⟨hn⟩ ← require (native_string_lit x = name)
    let ⟨hm⟩ ← require ((x, b) ∈ vars)
    return ⟨by simpa only [ht, hT, hn] using Agrees.boundVar (sig := sig) (ds := ds) hm⟩
  | .app (.const "not") a, .not A => do
    let ⟨ha⟩ ← checkTerms sig ds vars a A
    let ⟨hf⟩ ← require ("not" ∉ ds.constants.map Prod.fst)
    let ⟨ht⟩ ← require (__smtx_typeof (.not A) ≠ .None)
    return ⟨Agrees.negation ha hf ht⟩
  | .app (.const "-|2") a, .uneg A => do
    let ⟨ha⟩ ← checkTerms sig ds vars a A
    let ⟨hf⟩ ← require ("-|2" ∉ ds.constants.map Prod.fst)
    let ⟨ht⟩ ← require (__smtx_typeof (.uneg A) ≠ .None)
    return ⟨Agrees.opposite ha hf ht⟩
  | .app (.app (.const "=>") a) b, .imp A B => do
    let ⟨ha⟩ ← checkTerms sig ds vars a A
    let ⟨hb⟩ ← checkTerms sig ds vars b B
    let ⟨hf⟩ ← require ("=>" ∉ ds.constants.map Prod.fst)
    let ⟨ht⟩ ← require (__smtx_typeof (.imp A B) ≠ .None)
    return ⟨Agrees.binary ha hb hf rfl (fun _ => rfl) (fun _ => rfl) ht⟩
  | .app (.app (.const "-") a) b, .neg A B => do
    let ⟨ha⟩ ← checkTerms sig ds vars a A
    let ⟨hb⟩ ← checkTerms sig ds vars b B
    let ⟨hf⟩ ← require ("-" ∉ ds.constants.map Prod.fst)
    let ⟨ht⟩ ← require (__smtx_typeof (.neg A B) ≠ .None)
    return ⟨Agrees.binary ha hb hf rfl (fun _ => rfl) (fun _ => rfl) ht⟩
  | .app (.app (.const "<") a) b, .lt A B => do
    let ⟨ha⟩ ← checkTerms sig ds vars a A
    let ⟨hb⟩ ← checkTerms sig ds vars b B
    let ⟨hf⟩ ← require ("<" ∉ ds.constants.map Prod.fst)
    let ⟨ht⟩ ← require (__smtx_typeof (.lt A B) ≠ .None)
    return ⟨Agrees.binary ha hb hf rfl (fun _ => rfl) (fun _ => rfl) ht⟩
  | .app (.app (.const ">") a) b, .gt A B => do
    let ⟨ha⟩ ← checkTerms sig ds vars a A
    let ⟨hb⟩ ← checkTerms sig ds vars b B
    let ⟨hf⟩ ← require (">" ∉ ds.constants.map Prod.fst)
    let ⟨ht⟩ ← require (__smtx_typeof (.gt A B) ≠ .None)
    return ⟨Agrees.binary ha hb hf rfl (fun _ => rfl) (fun _ => rfl) ht⟩
  | .app (.app (.const "<=") a) b, .leq A B => do
    let ⟨ha⟩ ← checkTerms sig ds vars a A
    let ⟨hb⟩ ← checkTerms sig ds vars b B
    let ⟨hf⟩ ← require ("<=" ∉ ds.constants.map Prod.fst)
    let ⟨ht⟩ ← require (__smtx_typeof (.leq A B) ≠ .None)
    return ⟨Agrees.binary ha hb hf rfl (fun _ => rfl) (fun _ => rfl) ht⟩
  | .app (.app (.const ">=") a) b, .geq A B => do
    let ⟨ha⟩ ← checkTerms sig ds vars a A
    let ⟨hb⟩ ← checkTerms sig ds vars b B
    let ⟨hf⟩ ← require (">=" ∉ ds.constants.map Prod.fst)
    let ⟨ht⟩ ← require (__smtx_typeof (.geq A B) ≠ .None)
    return ⟨Agrees.binary ha hb hf rfl (fun _ => rfl) (fun _ => rfl) ht⟩
  | .app (.app (.const "and") a) b, .and A B => do
    let ⟨ha⟩ ← checkTerms sig ds vars a A
    let ⟨hb⟩ ← checkTerms sig ds vars b B
    let ⟨hf⟩ ← require ("and" ∉ ds.constants.map Prod.fst)
    let ⟨ht⟩ ← require (__smtx_typeof (.and A B) ≠ .None)
    return ⟨Agrees.binary ha hb hf rfl (fun _ => rfl) (fun _ => rfl) ht⟩
  | .app (.app (.const "or") a) b, .or A B => do
    let ⟨ha⟩ ← checkTerms sig ds vars a A
    let ⟨hb⟩ ← checkTerms sig ds vars b B
    let ⟨hf⟩ ← require ("or" ∉ ds.constants.map Prod.fst)
    let ⟨ht⟩ ← require (__smtx_typeof (.or A B) ≠ .None)
    return ⟨Agrees.binary ha hb hf rfl (fun _ => rfl) (fun _ => rfl) ht⟩
  | .app (.app (.const "=") a) b, .eq A B => do
    let ⟨ha⟩ ← checkTerms sig ds vars a A
    let ⟨hb⟩ ← checkTerms sig ds vars b B
    let ⟨hf⟩ ← require ("=" ∉ ds.constants.map Prod.fst)
    let ⟨ht⟩ ← require (__smtx_typeof (.eq A B) ≠ .None)
    return ⟨Agrees.binary ha hb hf rfl (fun _ => rfl) (fun _ => rfl) ht⟩
  | .app (.app (.const "+") a) b, .plus A B => do
    let ⟨ha⟩ ← checkTerms sig ds vars a A
    let ⟨hb⟩ ← checkTerms sig ds vars b B
    let ⟨hf⟩ ← require ("+" ∉ ds.constants.map Prod.fst)
    let ⟨ht⟩ ← require (__smtx_typeof (.plus A B) ≠ .None)
    return ⟨Agrees.binary ha hb hf rfl (fun _ => rfl) (fun _ => rfl) ht⟩
  | .app (.app (.const "*") a) b, .mult A B => do
    let ⟨ha⟩ ← checkTerms sig ds vars a A
    let ⟨hb⟩ ← checkTerms sig ds vars b B
    let ⟨hf⟩ ← require ("*" ∉ ds.constants.map Prod.fst)
    let ⟨ht⟩ ← require (__smtx_typeof (.mult A B) ≠ .None)
    return ⟨Agrees.binary ha hb hf rfl (fun _ => rfl) (fun _ => rfl) ht⟩
  | .app (.app (.const "forall") (.app (.app (.const "eo::List::cons") (.var x t))
      (.const "eo::List::nil"))) a, .not (.exists name T (.not A)) => do
    let ⟨b, ht, hT⟩ ← checkBaseSort t T
    let ⟨hn⟩ ← require (native_string_lit x = name)
    let ⟨hs⟩ ← require (binderShape sig "forall" = some ("eo::List::cons", .const "eo::List::nil"))
    let ⟨ha⟩ ← checkTerms sig ds ((x, b) :: vars) a A
    let ⟨hA⟩ ← require (__smtx_typeof A = .Bool)
    return ⟨by simpa only [Agrees.binder, ht, hT, hn] using Agrees.forallVar hs ha hA⟩
  | .app f a, .Apply F A => do
    let ⟨hOrd⟩ ← require (Agrees.ordinaryApplication f = true)
    let ⟨hHead⟩ ← require (Agrees.functionHead F = true)
    let ⟨hf⟩ ← checkTerms sig ds vars f F
    let ⟨ha⟩ ← checkTerms sig ds vars a A
    let ⟨ht⟩ ← require (__smtx_typeof (.Apply F A) ≠ .None)
    return ⟨Agrees.application hf ha hOrd hHead ht⟩
  | _, _ => none
termination_by structural t => t

def checkFormulas (sig : Scope) (ds : Declarations) :
    (ts : List Term) → (es : List Eo.Term) →
    Option (PLift (List.Forall₂ (fun t e => Agrees sig ds [] t (__eo_to_smt e)) ts es))
  | [], [] => some ⟨.nil⟩
  | t :: ts, e :: es => do
    let ⟨he⟩ ← checkTerms sig ds [] t (__eo_to_smt e)
    let ⟨hs⟩ ← checkFormulas sig ds ts es
    return ⟨.cons he hs⟩
  | _, _ => none

/-! ## Boolean and integer operations in the Logos model -/

open Cvc5.Reference (Embedding Operations)

private def encode : SmtLib.BoolInt.Value → Value
  | .bool b => .smt (.Boolean b)
  | .int n => .smt (.Numeral n)

/-- The primitive heads after lowering. A declaration cannot shadow one of
these constants and the signature cannot treat one as a binder. -/
private def heads : List String :=
  ["true", "false", "not", "and", "or", "=>", "=", "+", "*", "-", "-|2", "<", "<=", ">", ">="]

def headsOk (sig : Scope) (q : Query) : Bool :=
  heads.all fun x => Cvc5.ordinaryHead sig x && decide (x ∉ q.consts.map Prod.fst)

private theorem operations {sig q} (h : headsOk sig q) (M : SmtModel) (J : String → Value) :
    Operations (Cvc5.semantics (model M) sig ((model M).interp q.consts J)) (some ∘ encode) := by
  let A := Cvc5.semantics (model M) sig ((model M).interp q.consts J)
  have atom (x : String) (hx : x ∈ heads) : A.atom x = signatureValue x := by
    have hn := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h x hx)).2
    simp [A, Cvc5.semantics, Model.constValue, Model.interp, hn, model]
  have app (x : String) (hx : x ∈ heads) (args : List (Option (model M).Val)) :
      A.apply x args = (model M).applyAllO (signatureValue x) args := by
    have ho := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h x hx)).1
    change (if Cvc5.ordinaryHead sig x then (model M).applyAllO (A.atom x) args else none) = _
    rw [ho, atom x hx]
    rfl
  change Operations A _
  constructor
  · exact atom "true" (by decide)
  · exact atom "false" (by decide)
  · intro n; rfl
  all_goals
    intros
    refine (app _ ?_ _).trans ?_
    · decide
    try rfl
  · rename_i x y
    have he : native_veq (.Boolean x) (.Boolean y) = decide (x = y) := by simp [native_veq]
    exact congrArg (fun b => some (Value.smt (.Boolean b))) he
  · rename_i x y
    have he : native_veq (.Numeral x) (.Numeral y) = decide (x = y) := by simp [native_veq]
    exact congrArg (fun b => some (Value.smt (.Boolean b))) he

noncomputable def embedding {sig q} (h : headsOk sig q) (M : SmtModel) :
    Embedding (model M) sig q where
  encode := encode
  truth := by simp [encode, Model.true, model]
  sorted v := by
    cases v with
    | bool => exact ⟨.Bool, rfl, rfl, rfl⟩
    | int => exact ⟨.Int, rfl, rfl, rfl⟩
  ops := operations h M

/-! ## From a Logos model back to a source assignment -/

open SmtLib.BoolInt (smt)
open Cvc5.Reference (base)

/-- The well-formedness of a Logos model fixes the shape of its Boolean
and integer values, including constants that occur in no assertion. -/
private theorem decode {M : SmtModel} (hM : model_wf M) (k : SmtModelKey)
    (s : Cvc5.BaseSort) (h : readSort s.cpc = some k.ty) :
    ∃ v, s.cpc = (base v).cpc ∧ encode v = .smt (M.values k) := by
  obtain ⟨isVar, name, ty⟩ := k
  cases s with
  | bool =>
    change some SmtType.Bool = some ty at h
    cases h
    obtain ⟨b, hb⟩ := bool_value_canonical (hM.1 isVar name .Bool (BaseSort.wf .bool))
    exact ⟨.bool b, rfl, congrArg Value.smt hb.symm⟩
  | int =>
    change some SmtType.Int = some ty at h
    cases h
    obtain ⟨i, hi⟩ := int_value_canonical (hM.1 isVar name .Int (BaseSort.wf .int))
    exact ⟨.int i, rfl, congrArg Value.smt hi.symm⟩

/-- Distinct source names let us assemble one assignment from all the keys.
This needs no inverse for either checker's numbering of symbols. -/
private theorem project {M : SmtModel} (hM : model_wf M) (ds : Declarations)
    (hd : ds.valid) (hn : (ds.constants.map Prod.fst).Nodup)
    (ht : ∀ c ∈ ds.constants, ∃ s : Cvc5.BaseSort, c.2 = s.cpc) :
    ∃ I : String → SmtLib.BoolInt.Value, ∀ d ∈ ds,
      d.2.2 = (base (I d.2.1)).cpc ∧ encode (I d.2.1) = .smt (M.values d.1) := by
  induction ds with
  | nil => exact ⟨fun _ => .bool false, by simp⟩
  | cons d ds ih =>
    change (d.2.1 :: (Declarations.constants ds).map Prod.fst).Nodup at hn
    obtain ⟨hf, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨I, hi⟩ := ih (fun a ha => hd a (List.mem_cons_of_mem _ ha)) hn
      (fun c hc => ht c (List.mem_cons_of_mem _ hc))
    obtain ⟨s, hs⟩ := ht d.2 List.mem_cons_self
    have hty := hd d List.mem_cons_self
    rw [hs] at hty
    obtain ⟨v, hv, he⟩ := decode hM d.1 s hty
    refine ⟨fun x => if x = d.2.1 then v else I x, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · simpa only [↓reduceIte] using And.intro (hs.trans hv) he
    · have hne : a.2.1 ≠ d.2.1 := by
        intro heq
        apply hf
        rw [← heq]
        exact List.mem_map_of_mem (List.mem_map_of_mem ha)
      simpa only [hne, ↓reduceIte] using hi a ha

/-- Every well-formed Logos model satisfying the compared assertions yields
a sorted assignment satisfying the original problem. -/
theorem satisfiableText_of_agreement {sig q ds es text p M}
    (hr : Cvc5.Reference.readText text = some p) (hl : Cvc5.lowerScript sig p = some q)
    (hh : headsOk sig q) (hd : Declarations.valid ds) (hc : q.consts = ds.constants)
    (ha : List.Forall₂ (fun t e => Agrees sig ds [] t (__eo_to_smt e)) q.formulas es)
    (hM : model_wf M) (hall : Holds M es) : SmtLib.SatisfiableText smt text := by
  let B := embedding hh M
  have hg := Cvc5.Reference.ground_of_lower hr hl
  obtain ⟨I, hi⟩ := project hM ds hd (hc ▸ hg.distinct) (hc ▸ hg.types)
  let w : World M ds (encode ∘ I) := by
    refine ⟨M, hM, rfl, rfl, ?_⟩
    intro n ty c t h
    exact (hi _ (lookup_mem h)).2
  refine Cvc5.Reference.satisfiableText_of_model B hr hl (by
    simp [B, embedding, encode, Model.true, model]) I ?_ ?_
  · rw [hc]
    intro c hm
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    exact (hi d hd).1
  · intro t ht
    obtain ⟨e, he, hagree⟩ := agrees_left ha ht
    rw [hc]
    refine (hagree M _ w .empty (by simp [Bound])).trans ?_
    change some (Value.smt (__smtx_model_eval M (__eo_to_smt e))) = _
    rw [hall e he]
    simp [Model.true, model]

end Noesis.LogosBridge
