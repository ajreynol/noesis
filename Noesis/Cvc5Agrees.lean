import Noesis.Cvc5Lowering

/-!
# Agreement with SMT-LIB expressions

The source model interprets the surface operators on all argument values.
Its atoms and primitive operators use the same interpretation as the CPC
model. This proof relates lexical environments, including parallel lets,
and shows that cvc5's arity transformations preserve the source value.
-/

namespace Noesis.Cvc5

open Eunoia

variable {N : Cpc.Model} {sig : Scope} {I : String → Option N.Val}

private def surfaceOp (A : Algebra (Option α)) : String → Option (List α → Option α)
  | "true" => some fun _ => A.atom "true"
  | "false" => some fun _ => A.atom "false"
  | op => (Kind.ofSymbol op).map fun k vs => shapeWith (interpretKind A) k (vs.map some)

/-- The corresponding SMT-LIB interpretation of the supported operators. -/
def smtModel (N : Cpc.Model) (sig : Scope) (I : String → Option N.Val) : SmtLib.Model where
  Val := N.Val
  Ty := N.Ty
  sort := fun s => (readSort s).bind fun ty => N.sort ty.cpc
  inSort := N.inSort
  bool := N.bool
  numeral := fun n => N.numeral n
  op := surfaceOp (semantics N sig I)
  apply := Problem.applyAllV N

private theorem interpretArgs_eq (A : Algebra α) :
    ∀ ts, interpretArgs A ts = ts.map (interpret A)
  | [] => rfl
  | t :: ts => by rw [interpretArgs, List.map_cons, interpretArgs_eq A]

theorem eval_shape (N : Cpc.Model) (sig : Scope) (I : String → Option N.Val)
    (k : Kind) (ts : List Expr) :
    eval N sig I (shape k ts) =
      shapeWith (interpretKind (semantics N sig I)) k (ts.map (eval N sig I)) := by
  apply map_shapeWith
  intro k args
  simp only [eval, interpret, interpretArgs_eq]
  rfl

private def bindingAgrees (N : Cpc.Model) (sig : Scope) (I : String → Option N.Val) :
    Option Binding → Option (SmtLib.Entry (smtModel N sig I)) → Prop
  | none, none => True
  | some (.global d), some (.val v) => I d.name = some v ∧ ordinaryHead sig d.name = true
  | some (.localExpr t), some (.fn 0 f) => ∀ v, f [] = some v → eval N sig I t = some v
  | _, _ => False

/-- Declarations have the same values in both readings. A let name stands for
    the value of its expression in the environment outside the let. -/
def EnvAgrees (N : Cpc.Model) (sig : Scope) (I : String → Option N.Val)
    (env : Env) (ρ : SmtLib.Env (smtModel N sig I)) : Prop :=
  ∀ x, bindingAgrees N sig I (env.lookup x) (ρ x)

theorem EnvAgrees.empty : EnvAgrees N sig I [] .empty :=
  fun _ => True.intro

private theorem EnvAgrees.bind {env : Env} {ρ : SmtLib.Env (smtModel N sig I)}
    (h : EnvAgrees N sig I env ρ) {x b e}
    (he : bindingAgrees N sig I (some b) (some e)) :
    EnvAgrees N sig I ((x, b) :: env) (ρ.bind x e) := by
  intro y
  by_cases hxy : y = x
  · subst y
    simpa [List.lookup, SmtLib.Env.bind] using he
  · have heq : (y == x) = false := beq_eq_false_iff_ne.mpr hxy
    simpa [List.lookup, SmtLib.Env.bind, hxy, heq] using h y

private theorem EnvAgrees.global {env : Env} {ρ : SmtLib.Env (smtModel N sig I)} {x d}
    (hr : EnvAgrees N sig I env ρ) (h : env.lookup x = some (.global d)) :
    ∃ v, ρ x = some (.val v) ∧ I d.name = some v ∧ ordinaryHead sig d.name = true := by
  have hx := hr x
  rw [h] at hx
  cases hρ : ρ x with
  | none => simp [hρ, bindingAgrees] at hx
  | some e => cases e <;> simp_all [bindingAgrees] <;> rfl

private theorem EnvAgrees.localExpr {env : Env} {ρ : SmtLib.Env (smtModel N sig I)} {x t}
    (hr : EnvAgrees N sig I env ρ) (h : env.lookup x = some (.localExpr t)) :
    ∃ f, ρ x = some (.fn 0 f) ∧ ∀ v, f [] = some v → eval N sig I t = some v := by
  have hx := hr x
  rw [h] at hx
  cases hρ : ρ x with
  | none => simp [hρ, bindingAgrees] at hx
  | some e =>
    cases e with
    | val => simp [hρ, bindingAgrees] at hx
    | fn n f =>
      cases n <;> simp_all [bindingAgrees] <;> (intros; rfl)

private theorem EnvAgrees.unbound {env : Env} {ρ : SmtLib.Env (smtModel N sig I)} {x}
    (hr : EnvAgrees N sig I env ρ) (h : env.lookup x = none) : ρ x = none := by
  have hx := hr x
  rw [h] at hx
  cases hρ : ρ x <;> simp_all [bindingAgrees]

private theorem readAtom_sound {env a t v} {ρ : SmtLib.Env (smtModel N sig I)}
    (hr : EnvAgrees N sig I env ρ) (ht : readAtom env a = some t)
    (hv : SmtLib.denoteAtom (smtModel N sig I) ρ a = some v) : eval N sig I t = some v := by
  cases hn : SmtLib.numeralValue a with
  | some n =>
    simp only [readAtom, hn] at ht
    obtain rfl := Option.some.inj ht
    simpa [SmtLib.denoteAtom, hn, smtModel, eval, interpret, semantics] using hv
  | none =>
    simp only [readAtom, hn, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨x, hx, ht⟩ := ht
    simp only [SmtLib.denoteAtom, hn, readSymbol_sound hx, Option.bind_eq_bind, Option.bind_some]
      at hv
    cases he : env.lookup x with
    | none =>
      simp only [he] at ht
      rw [hr.unbound he] at hv
      split at ht
      · obtain rfl := Option.some.inj ht
        simpa [eval, interpret, smtModel, surfaceOp, boolName] using hv
      · obtain rfl := Option.some.inj ht
        simpa [eval, interpret, smtModel, surfaceOp, boolName] using hv
      · contradiction
    | some b =>
      cases b with
      | global d =>
        simp only [he] at ht
        split at ht
        · obtain rfl := Option.some.inj ht
          obtain ⟨w, hρ, hI, _⟩ := hr.global he
          simp_all [eval, interpret, semantics, Cpc.constValue] <;> rfl
        · contradiction
      | localExpr t' =>
        have ht' : t' = t := by simpa [he] using ht
        subst t
        obtain ⟨f, hρ, hf⟩ := hr.localExpr he
        exact hf v (by simpa [hρ] using hv)

private theorem applyName_symbol {logic env f args t} (h : applyName logic env f args = some t) :
    ∃ x, SmtLib.symbolName f = some x := by
  simp only [applyName, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, _⟩ := h
  exact ⟨x, readSymbol_sound hx⟩

private theorem surfaceOp_kind {A : Algebra (Option α)} {x k}
    (h : Kind.ofSymbol x = some k) :
    surfaceOp A x = some (fun vs => shapeWith (interpretKind A) k (vs.map some)) := by
  have ht : x ≠ "true" := by intro e; simp [e, Kind.ofSymbol] at h
  have hf : x ≠ "false" := by intro e; simp [e, Kind.ofSymbol] at h
  rw [surfaceOp.eq_3 A x ht hf, h]
  rfl

private theorem applyName_sound {logic env f args t vs v} {ρ : SmtLib.Env (smtModel N sig I)}
    (hr : EnvAgrees N sig I env ρ) (ht : applyName logic env f args = some t)
    (ha : args.map (eval N sig I) = vs.map some)
    (hv : SmtLib.applyName (smtModel N sig I) ρ f vs = some v) : eval N sig I t = some v := by
  simp only [applyName, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
  obtain ⟨x, hx, ht⟩ := ht
  simp only [SmtLib.applyName, readSymbol_sound hx, Option.bind_eq_bind, Option.bind_some] at hv
  cases he : env.lookup x with
  | none =>
    simp only [he, Option.bind_eq_some_iff] at ht
    obtain ⟨k, hk, ht⟩ := ht
    split at ht
    · obtain rfl := Option.some.inj ht
      simpa [hr.unbound he, smtModel, surfaceOp_kind hk, eval_shape, ha] using hv
    · contradiction
  | some b =>
    cases b with
    | global d =>
      simp only [he] at ht
      split at ht
      · obtain rfl := Option.some.inj ht
        obtain ⟨w, hρ, hI, hd⟩ := hr.global he
        simp only [eval, interpret, interpretArgs_eq]
        change (semantics N sig I).apply d.name (args.map (eval N sig I)) = some v
        rw [ha]
        simpa [hρ, smtModel, semantics, hd, Cpc.constValue, hI, Problem.applyAllV] using hv
      · contradiction
    | localExpr => simp [he] at ht

mutual

/-- When SMT-LIB gives a value to a supported expression, the typed tree has
    that value in the corresponding interpretation. -/
theorem readExpr_sound {logic env} {ρ : SmtLib.Env (smtModel N sig I)} :
    ∀ s {t v}, EnvAgrees N sig I env ρ → readExpr logic env s = some t →
      SmtLib.denote (smtModel N sig I) ρ s = some v → eval N sig I t = some v
  | .atom a, _, _, hr, ht, hv => readAtom_sound hr ht hv
  | .expr (.atom f :: args), t, v, hr, ht, hv => by
    by_cases hf : f = "let"
    · subst f
      match args with
      | [.expr bs, body] =>
        simp only [readExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
        obtain ⟨typed, hbs, ht⟩ := ht
        split at ht
        · obtain ⟨entries, hes, hrel⟩ := bindings_sound bs hr hbs
          simp only [SmtLib.denote, hes, Option.bind_eq_bind, Option.bind_some] at hv
          exact readExpr_sound body (hrel _ _ hr) ht hv
        · contradiction
      | [] | [_] | [.atom _, _] | _ :: _ :: _ :: _ =>
        simp [readExpr, applyName, readSymbol, SmtLib.symbolName, SmtLib.reservedWords] at ht
    · rw [readExpr.eq_3 _ _ _ _ (by intros; simp_all)] at ht
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
      obtain ⟨ts, hts, ht⟩ := ht
      obtain ⟨x, hx⟩ := applyName_symbol ht
      rw [Problem.denote_app hx] at hv
      simp only [Option.bind_eq_some_iff] at hv
      obtain ⟨vs, hvs, hv⟩ := hv
      exact applyName_sound hr ht (readExprs_sound args hr hts hvs) hv
  | .expr [], _, _, _, ht, _ | .expr (.expr _ :: _), _, _, _, ht, _ => by simp [readExpr] at ht

theorem readExprs_sound {logic env} {ρ : SmtLib.Env (smtModel N sig I)} :
    ∀ ss {ts vs}, EnvAgrees N sig I env ρ → readExprs logic env ss = some ts →
      SmtLib.denoteList (smtModel N sig I) ρ ss = some vs → ts.map (eval N sig I) = vs.map some
  | [], _, _, _, ht, hv => by simp_all [readExprs, SmtLib.denoteList] <;> rfl
  | s :: ss, _, _, hr, ht, hv => by
    simp only [readExprs, SmtLib.denoteList, Option.bind_eq_bind, Option.bind_eq_some_iff,
      pure, Option.some.injEq] at ht hv
    obtain ⟨t, ht, ts, hts, rfl⟩ := ht
    obtain ⟨v, hv, vs, hvs, rfl⟩ := hv
    simp only [List.map_cons, readExpr_sound s hr ht hv, readExprs_sound ss hr hts hvs]
    rfl

private theorem bindings_sound {logic env} {ρ : SmtLib.Env (smtModel N sig I)} :
    ∀ bs {typed}, EnvAgrees N sig I env ρ → readBindings logic env bs = some typed →
      ∃ entries, SmtLib.letBindings (smtModel N sig I) ρ bs = some entries ∧
        ∀ env' ρ', EnvAgrees N sig I env' ρ' →
          EnvAgrees N sig I (typed.reverse ++ env') (ρ'.bindEntries entries)
  | [], _, _, ht => by
    simp only [readBindings, Option.some.injEq] at ht
    subst ht
    exact ⟨[], rfl, fun _ _ h => h⟩
  | .expr [.atom a, s] :: bs, _, hr, ht => by
    simp only [readBindings, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht
    obtain ⟨x, hx, t, ht, ts, hts, rfl⟩ := ht
    obtain ⟨entries, he, ih⟩ := bindings_sound bs hr hts
    refine ⟨(x, .fn 0 (fun _ => SmtLib.denote (smtModel N sig I) ρ s)) :: entries, ?_, ?_⟩
    · simp [SmtLib.letBindings, readSymbol_sound hx, he]
    · intro env' ρ' h
      rw [List.reverse_cons, List.append_assoc]
      exact ih _ _ (h.bind (fun _ hv => readExpr_sound s hr ht hv))
  | .atom _ :: _, _, _, ht
  | .expr [] :: _, _, _, ht
  | .expr [_] :: _, _, _, ht
  | .expr [.expr _, _] :: _, _, _, ht
  | .expr (_ :: _ :: _ :: _) :: _, _, _, ht => by simp [readBindings] at ht

end

/-- The term produced by both stages has the source expression's value. -/
theorem lowerReadExpr_sound {logic env s t term v} {ρ : SmtLib.Env (smtModel N sig I)}
    (hr : EnvAgrees N sig I env ρ) (ht : readExpr logic env s = some t)
    (hl : lowerExpr sig t = some term) (hv : SmtLib.denote (smtModel N sig I) ρ s = some v) :
    Cpc.value N sig I .empty term = some v :=
  (lowerExpr_sound N sig I hl).trans (readExpr_sound s hr ht hv)

end Noesis.Cvc5
