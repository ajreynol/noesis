import Noesis.Proof.BoolIntOps

/-!
# Total agreement on Boolean and integer expressions

The invariant records definedness as well as equality of values. Each expression
in a parallel let is checked before any of the new bindings are in scope.
-/

namespace Noesis.Cvc5.Reference

open SmtLib.BoolInt
open SmtLib (denote denoteAtom denoteList letBindings)

mutual
def supported : SmtLib.Syntax.Expr → Bool
  | .atom _ => true
  | .letE bs body => supportedBindings bs && supported body
  | .app f args =>
    ((SmtLib.symbolName f).bind Kind.ofSymbol).any (fun k => arity k args.length) &&
      supportedArgs args
  | .note body _ => supported body
  | .indexed .. | .qualified .. | .forallE .. | .existsE .. => false

def supportedArgs : List SmtLib.Syntax.Expr → Bool
  | [] => true
  | a :: as => supported a && supportedArgs as

def supportedBindings : List (String × SmtLib.Syntax.Expr) → Bool
  | [] => true
  | (_, a) :: bs => supported a && supportedBindings bs
end

variable {A : Algebra α} {e : Value → α}

def related (A : Algebra α) (e : Value → α) :
    Option Binding → Option (SmtLib.Entry smt) → Prop
  | none, none => True
  | some (.global d), some (.val v) => d.domain = [] ∧ Represents A e (.constant d) v
  | some (.localExpr t), some (.fn 0 f) => ∃ v : Value, f [] = some v ∧ Represents A e t v
  | _, _ => False

def EnvRel (A : Algebra α) (e : Value → α) (env : Env) (ρ : SmtLib.Env smt) : Prop :=
  ∀ x, related A e (env.lookup x) (ρ x)

theorem EnvRel.bind {env ρ x b z} (hr : EnvRel A e env ρ) (hb : related A e (some b) (some z)) :
    EnvRel A e ((x, b) :: env) (ρ.bind x z) := by
  intro y
  by_cases h : y = x
  · subst y
    simpa [List.lookup, SmtLib.Env.bind] using hb
  · simpa [List.lookup, SmtLib.Env.bind, h, beq_eq_false_iff_ne.mpr h] using hr y

private theorem atom {env ρ a t} (H : Operations A e) (hr : EnvRel A e env ρ)
    (ht : readAtom env a = some t) :
    ∃ v : Value, denoteAtom smt ρ a = some v ∧ Represents A e t v := by
  cases hn : SmtLib.numeralValue a with
  | some n =>
    simp only [readAtom, hn, Option.some.injEq] at ht
    subst t
    exact ⟨.int n, by rw [denoteAtom, hn]; rfl, rfl, H.num n⟩
  | none =>
    simp only [readAtom, hn, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨x, hx, ht⟩ := ht
    simp only [denoteAtom, hn, readSymbol_sound hx, Option.bind_eq_bind]
    have h := hr x
    cases he : env.lookup x with
    | none =>
      have hρ : ρ x = none := by cases hh : ρ x <;> simp_all [related]
      simp only [he] at ht
      simp only [hρ]
      split at ht
      · cases ht
        exact ⟨.bool true, rfl, rfl, H.truth⟩
      · cases ht
        exact ⟨.bool false, rfl, rfl, H.falsity⟩
      · contradiction
    | some b =>
      rw [he] at h ht
      cases b with
      | global d =>
        cases hh : ρ x with
        | none => simp [hh, related] at h
        | some entry =>
          cases entry with
          | fn | constructor => simp [hh, related] at h
          | val v =>
            simp only [hh, related] at h
            simp [h.1] at ht
            subst t
            exact ⟨v, rfl, h.2⟩
      | localExpr t' =>
        cases ht
        cases hh : ρ x with
        | none => simp [hh, related] at h
        | some entry =>
          cases entry with
          | val | constructor => simp [hh, related] at h
          | fn n f =>
            cases n with
            | zero => simpa only [hh, related] using h
            | succ => simp [hh, related] at h

private theorem application {env ρ logic f ts t vs} (H : Operations A e) (hr : EnvRel A e env ρ)
    (ht : applyName logic env f ts = some t)
    (ha : ((SmtLib.symbolName f).bind Kind.ofSymbol).any (fun k => arity k ts.length))
    (hs : ts.map Expr.sort = vs.map base) (hi : ts.map (interpret A) = vs.map e) :
    ∃ v : Value, SmtLib.applyName smt ρ f vs = some v ∧ Represents A e t v := by
  simp only [applyName, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
  obtain ⟨x, hx, ht⟩ := ht
  have h := hr x
  cases he : env.lookup x with
  | none =>
    have hρ : ρ x = none := by cases hh : ρ x <;> simp_all [related]
    simp only [he, Option.bind_eq_some_iff] at ht
    obtain ⟨k, hk, ht⟩ := ht
    split at ht
    · rename_i hc
      cases ht
      rw [readSymbol_sound hx, Option.bind_some, hk] at ha
      simp only [SmtLib.applyName, readSymbol_sound hx, Option.bind_eq_bind,
        Option.bind_some, hρ]
      rw [ofSymbol_eq hk]
      exact operation H k ts vs hs hi ha (Bool.and_eq_true_iff.mp hc).2
    · contradiction
  | some b =>
    rw [he] at h ht
    cases b with
    | localExpr => contradiction
    | global d =>
      have hd : d.domain = [] := by
        cases hh : ρ x with
        | none => simp [hh, related] at h
        | some entry => cases entry <;> simp [hh, related] at h; exact h.1
      cases ts <;> simp [hd] at ht

mutual
theorem expr {env ρ logic} (H : Operations A e) (hr : EnvRel A e env ρ) :
    ∀ s {t}, supported s → readExpr logic env s = some t →
      ∃ v : Value, denote smt ρ s = some v ∧ Represents A e t v
  | .atom a, _, _, ht => by rw [denote]; exact atom H hr ht
  | .app f args, _, ha, ht => by
    simp only [readExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨ts, hts, ht⟩ := ht
    obtain ⟨hk, ha⟩ := Bool.and_eq_true_iff.mp ha
    obtain ⟨vs, hv, hs, hi, hl⟩ := exprs H hr args ha hts
    rw [← hl] at hk
    rw [denote, hv]
    exact application H hr ht hk hs hi
  | .letE bs body, _, ha, ht => by
    simp only [readExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨typed, hbs, ht⟩ := ht
    obtain ⟨hb, ha⟩ := Bool.and_eq_true_iff.mp ha
    obtain ⟨es, hes, hrel⟩ := bindings H hr bs hb hbs
    split at ht
    · simpa only [denote, hes, Option.bind_eq_bind, Option.bind_some] using
        expr H (hrel _ _ hr) body ha ht
    · contradiction
  | .note body _, _, ha, ht => by
    rw [readExpr] at ht
    rw [denote]
    exact expr H hr body ha ht
  | .indexed .., _, ha, _ | .qualified .., _, ha, _
  | .forallE .., _, ha, _ | .existsE .., _, ha, _ => by contradiction

theorem exprs {env ρ logic} (H : Operations A e) (hr : EnvRel A e env ρ) :
    ∀ ss {ts}, supportedArgs ss → readExprs logic env ss = some ts →
      ∃ vs : List Value, denoteList smt ρ ss = some vs ∧
        ts.map Expr.sort = vs.map base ∧ ts.map (interpret A) = vs.map e ∧ ts.length = ss.length
  | [], _, _, ht => by cases ht; exact ⟨[], rfl, rfl, rfl, rfl⟩
  | a :: ss, _, ha, ht => by
    simp only [readExprs, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht
    obtain ⟨t, ht, ts, hts, rfl⟩ := ht
    obtain ⟨v, hv, hsort, hi⟩ := expr H hr a (Bool.and_eq_true_iff.mp ha).1 ht
    obtain ⟨vs, hvs, hs, he, hl⟩ := exprs H hr ss (Bool.and_eq_true_iff.mp ha).2 hts
    exact ⟨v :: vs, by rw [denoteList, hv, hvs]; rfl, by simp [hsort, hs], by simp [hi, he],
      by simp [hl]⟩

theorem bindings {env ρ logic} (H : Operations A e) (hr : EnvRel A e env ρ) :
    ∀ bs {typed}, supportedBindings bs → readBindings logic env bs = some typed →
      ∃ entries, letBindings smt ρ bs = some entries ∧
        ∀ env' ρ', EnvRel A e env' ρ' →
          EnvRel A e (typed.reverse ++ env') (ρ'.bindEntries entries)
  | [], _, _, ht => by cases ht; exact ⟨[], rfl, fun _ _ h => h⟩
  | (x,s) :: bs, _, ha, ht => by
    simp only [readBindings, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht
    obtain ⟨name, hn, t, ht, ts, hts, rfl⟩ := ht
    obtain ⟨v, hv, hv'⟩ := expr H hr s (Bool.and_eq_true_iff.mp ha).1 ht
    obtain ⟨es, hes, ih⟩ := bindings H hr bs (Bool.and_eq_true_iff.mp ha).2 hts
    refine ⟨(name, .fn 0 (fun _ => denote smt ρ s)) :: es, ?_, ?_⟩
    · simp [letBindings, readSymbol_sound hn, hes]
    · intro env' ρ' h
      rw [List.reverse_cons, List.append_assoc]
      exact ih _ _ (h.bind ⟨v, hv, hv'⟩)
end

end Noesis.Cvc5.Reference
