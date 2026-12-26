import EremosNames

/-!
# What Noesis reads where Eremos reads a term
-/

namespace Noesis.EremosSyntax

set_option autoImplicit false

open SmtLib (symbolName numeralValue literalValue)
open SmtLib.Syntax (Expr SortExpr SortScope SortedVar term terms bindings index sortedVar symbol)
open EremosLexer (atomOf ofSexp ofSexps ofSexps_eq)
open EremosSorts (Expands atomOf_symbol symbol_ok ofSexp_reserved atomOf_list)

/-! ## Shapes -/

theorem ofSexp_list {x : Sexp} {ts : List Eremos.Sexp} (h : ofSexp x = .list ts) :
    ∃ xs, x = .expr xs ∧ ofSexps xs = ts := by
  cases x with
  | atom a => rw [ofSexp] at h; exact (atomOf_list _ h).elim
  | expr xs => rw [ofSexp] at h; exact ⟨xs, rfl, Eremos.Sexp.list.inj h⟩

theorem ofSexps_cons {xs : List Sexp} {t : Eremos.Sexp} {ts : List Eremos.Sexp}
    (h : ofSexps xs = t :: ts) :
    ∃ y ys, xs = y :: ys ∧ ofSexp y = t ∧ ofSexps ys = ts := by
  cases xs with
  | nil => rw [ofSexps] at h; contradiction
  | cons y ys => rw [ofSexps] at h; exact ⟨y, ys, rfl, (List.cons.inj h).1, (List.cons.inj h).2⟩

theorem ofSexps_nil {xs : List Sexp} (h : ofSexps xs = []) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons y ys => rw [ofSexps] at h; contradiction

/-- An atom of Eremos that has no parentheses is an atom. -/
theorem ofSexp_atom {x : Sexp} {t : Eremos.Sexp} (h : ofSexp x = t) (ht : ∀ ts, t ≠ .list ts) :
    ∃ a, x = .atom a ∧ atomOf a.toList = t := by
  cases x with
  | atom a => rw [ofSexp] at h; exact ⟨a, rfl, h⟩
  | expr xs => rw [ofSexp] at h; exact (ht _ h.symm).elim

theorem word_atom : ∀ w ∈ ["let", "forall", "exists", "!", "_", "as"], ∀ s,
    atomOf w.toList ≠ .symbol s := by
  intro w hw s h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [atomOf, Eremos.Sexp.reservedWords,
    Lexer.isDigit, Lexer.inRange] at h

theorem word_name : ∀ w ∈ ["let", "forall", "exists", "!", "_", "as"], symbol w = none := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- A name that both read is the same. -/
theorem name_eq {a n s : String} (h : atomOf a.toList = .symbol s) (hn : symbolName a = some n) :
    n = s := by
  rcases atomOf_symbol hn with h' | ⟨h', -⟩ <;> rw [h'] at h
  · exact Eremos.Sexp.symbol.inj h
  · contradiction

theorem name_ok {a b s : String} (h : atomOf a.toList = .symbol s) (hn : symbol a = some b) :
    b = a ∧ symbolName a = some s := by
  obtain ⟨rfl, n, hn⟩ := symbol_ok hn
  exact ⟨rfl, name_eq h hn ▸ hn⟩

/-! ## Terms -/

theorem term_atom {a : String} {F : Expr} (h : term (.atom a) = some F) :
    F = .atom a ∧ ((numeralValue a).isSome ∨ (symbolName a).isSome ∨ (literalValue a).isSome) := by
  rw [term] at h
  split at h
  · rename_i hc
    exact ⟨(Option.some.inj h).symm, by simpa [or_assoc] using hc⟩
  · contradiction

theorem term_empty {w : String} {y : Sexp} {F : Expr} (hw : w ∈ ["let", "forall", "exists"]) :
    term (.expr [.atom w, .expr [], y]) ≠ some F := by
  intro h
  unfold term at h
  split at h <;> rename_i heq <;> simp only [Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq,
    reduceCtorEq, false_and, and_false] at heq
  · obtain ⟨rfl, -, -⟩ := heq
    simp at hw
  · obtain ⟨rfl, -, -⟩ := heq
    simp only [word_name _ (List.mem_append_left ["!", "_", "as"] hw), Option.bind_eq_bind,
      Option.bind_none] at h
    contradiction
  · contradiction

theorem term_let {ys : List Sexp} {y : Sexp} {F : Expr}
    (h : term (.expr [.atom "let", .expr ys, y]) = some F) :
    ∃ bs G, F = .letE bs G ∧ bindings ys = some bs ∧ term y = some G := by
  cases ys with
  | nil =>
    exact absurd h (term_empty (by simp))
  | cons z zs =>
    simp only [term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨bs, h1, G, h2, rfl⟩ := h
    exact ⟨bs, G, rfl, h1, h2⟩

theorem term_quantifier {exist : Bool} {ys : List Sexp} {y : Sexp} {F : Expr}
    (h : term (.expr [.atom (if exist then "exists" else "forall"), .expr ys, y]) = some F) :
    ∃ vs G, F = (if exist then .existsE vs G else .forallE vs G) ∧ ys.mapM sortedVar = some vs ∧
      term y = some G := by
  cases exist <;> cases ys with
  | nil => exact absurd h (term_empty (by simp))
  | cons z zs =>
    simp only [term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, ite_true, ite_false, Bool.false_eq_true] at h
    obtain ⟨vs, h1, G, h2, rfl⟩ := h
    exact ⟨vs, G, rfl, h1, h2⟩

theorem term_note {y : Sexp} {ys : List Sexp} {F : Expr} (h : term (.expr (.atom "!" :: y :: ys)) =
    some F) :
    term y = some F := by
  unfold term at h
  split at h <;> rename_i heq <;> simp only [Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq,
    reduceCtorEq, String.reduceEq, false_and] at heq
  · obtain ⟨-, rfl, rfl⟩ := heq
    split at h
    · exact h
    · contradiction
  · obtain ⟨rfl, -, -⟩ := heq
    simp only [word_name "!" (by simp), Option.bind_eq_bind, Option.bind_none] at h
    contradiction
  · contradiction

theorem term_index {f : String} {ys : List Sexp} {F : Expr}
    (h : term (.expr (.atom "_" :: .atom f :: ys)) = some F) :
    ∃ is, F = .indexed f is [] ∧ symbol f = some f ∧ ys.mapM index = some is := by
  unfold term at h
  split at h <;> rename_i heq <;> simp only [Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq,
    reduceCtorEq, String.reduceEq, false_and, and_false] at heq
  · obtain ⟨-, rfl, rfl⟩ := heq
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
      at h
    obtain ⟨g, h1, is, h2, rfl⟩ := h
    obtain rfl := (symbol_ok h1).1
    exact ⟨is, rfl, h1, h2⟩
  · obtain ⟨rfl, -, -⟩ := heq
    simp only [word_name "_" (by simp), Option.bind_eq_bind, Option.bind_none] at h
    contradiction
  · contradiction

theorem term_as {f : String} {y : Sexp} {F : Expr} (h : term (.expr [.atom "as", .atom f, y]) = some
    F) :
    ∃ s, F = .qualified f s [] ∧ symbol f = some f ∧ SmtLib.Syntax.sort y = some s := by
  simp only [term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    at h
  obtain ⟨g, h1, s, h2, rfl⟩ := h
  obtain rfl := (symbol_ok h1).1
  exact ⟨s, rfl, h1, h2⟩

theorem term_indexed {f : String} {y : Sexp} {ys : List Sexp} {F : Expr}
    (h : term (.expr [.expr (.atom "_" :: .atom f :: ys), y]) = some F) :
    ∃ is G, F = .indexed f is [G] ∧ symbol f = some f ∧ ys.mapM index = some is ∧
      term y = some G := by
  cases ys with
  | nil =>
    unfold term at h
    split at h <;> rename_i heq <;> simp only [Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq,
      reduceCtorEq, false_and, and_false] at heq
    contradiction
  | cons z zs =>
    simp only [term, terms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨g, h1, is, h2, gs, ⟨G, h3, -, rfl, rfl⟩, rfl⟩ := h
    obtain rfl := (symbol_ok h1).1
    exact ⟨is, G, rfl, h1, h2, h3⟩

theorem term_app {a s : String} {ys : List Sexp} {F : Expr} (ha : atomOf a.toList = .symbol s)
    (h : term (.expr (.atom a :: ys)) = some F) :
    ∃ gs, F = .app a gs ∧ symbolName a = some s ∧ terms ys = some gs := by
  unfold term at h
  split at h <;> rename_i heq <;> simp only [Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq,
    reduceCtorEq, false_and] at heq
  all_goals first
    | contradiction
    | (obtain ⟨rfl, rfl⟩ := heq
       simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
         at h
       obtain ⟨g, h1, gs, h2, rfl⟩ := h
       obtain ⟨rfl, h1⟩ := name_ok ha h1
       exact ⟨gs, rfl, h1, h2⟩)
    | (obtain ⟨rfl, -⟩ := heq
       exact absurd ha (word_atom _ (by simp) _))

/-! ## Terms without the names of sorts -/

/-- `F'` is `F` without the names of `scope`. -/
def ExpandsTerm (scope : SortScope) (F F' : Expr) : Prop := F.expand scope = some F' ∨ scope = [] ∧
    F' = F

def ExpandsTerms (scope : SortScope) : List Expr → List Expr → Prop :=
    List.Forall₂ (ExpandsTerm scope)

def ExpandsVars (scope : SortScope) : List SortedVar → List SortedVar → Prop :=
  List.Forall₂ fun p q => p.1 = q.1 ∧ Expands scope p.2 q.2

def ExpandsBindings (scope : SortScope) : List (String × Expr) → List (String × Expr) → Prop :=
  List.Forall₂ fun p q => p.1 = q.1 ∧ ExpandsTerm scope p.2 q.2

section

variable {scope : SortScope}

theorem same_all {α : Type} {P : α → α → Prop} (h : ∀ x, P x x) : ∀ xs : List α,
    List.Forall₂ P xs xs
  | [] => .nil
  | x :: xs => .cons (h x) (same_all h xs)

theorem expands_all : ∀ {es es' : List Expr}, Expr.expandAll scope es = some es' →
    ExpandsTerms scope es es'
  | [], es', h => by
    simp only [Expr.expandAll, Option.some.injEq] at h
    subst h
    exact .nil
  | e :: es, es', h => by
    simp only [Expr.expandAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨e', h1, es', h2, rfl⟩ := h
    exact .cons (.inl h1) (expands_all h2)

theorem expands_bindings : ∀ {bs bs' : List (String × Expr)}, Expr.expandBindings scope bs = some
    bs' →
    ExpandsBindings scope bs bs'
  | [], es', h => by
    simp only [Expr.expandBindings, Option.some.injEq] at h
    subst h
    exact .nil
  | (x, e) :: es, es', h => by
    simp only [Expr.expandBindings, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨e', h1, es', h2, rfl⟩ := h
    exact .cons ⟨rfl, .inl h1⟩ (expands_bindings h2)

theorem expands_vars : ∀ {bs bs' : List SortedVar}, SmtLib.Syntax.expandVars scope bs = some bs' →
    ExpandsVars scope bs bs'
  | [], es', h => by
    simp only [SmtLib.Syntax.expandVars, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact .nil
  | (x, e) :: es, es', h => by
    simp only [SmtLib.Syntax.expandVars, List.mapM_cons, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, ⟨e', h1, rfl⟩, es', h2, rfl⟩ := h
    exact .cons ⟨rfl, .inl h1⟩ (expands_vars h2)

theorem expands_atom {a : String} {F' : Expr} (h : ExpandsTerm scope (.atom a) F') :
    F' = .atom a := by
  rcases h with h | ⟨-, rfl⟩
  · simpa [Expr.expand, eq_comm] using h
  · rfl

theorem expands_app {f : String} {es : List Expr} {F' : Expr} (h : ExpandsTerm scope (.app f es) F')
    :
    ∃ es', F' = .app f es' ∧ ExpandsTerms scope es es' := by
  rcases h with h | ⟨hs, rfl⟩
  · simp only [Expr.expand, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨es', h1, rfl⟩ := h
    exact ⟨es', rfl, expands_all h1⟩
  · exact ⟨es, rfl, same_all (fun _ => .inr ⟨hs, rfl⟩) _⟩

theorem expands_indexed {f : String} {is : List String} {es : List Expr} {F' : Expr}
    (h : ExpandsTerm scope (.indexed f is es) F') : ∃ es', F' = .indexed f is es' ∧
       ExpandsTerms scope es es' := by
  rcases h with h | ⟨hs, rfl⟩
  · simp only [Expr.expand, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨es', h1, rfl⟩ := h
    exact ⟨es', rfl, expands_all h1⟩
  · exact ⟨es, rfl, same_all (fun _ => .inr ⟨hs, rfl⟩) _⟩

theorem expands_qualified {f : String} {s : SortExpr} {es : List Expr} {F' : Expr}
    (h : ExpandsTerm scope (.qualified f s es) F') :
    ∃ s' es', F' = .qualified f s' es' ∧ Expands scope s s' ∧ ExpandsTerms scope es es' := by
  rcases h with h | ⟨hs, rfl⟩
  · simp only [Expr.expand, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨s', h1, es', h2, rfl⟩ := h
    exact ⟨s', es', rfl, .inl h1, expands_all h2⟩
  · exact ⟨s, es, rfl, .inr ⟨hs, rfl⟩, same_all (fun _ => .inr ⟨hs, rfl⟩) _⟩

theorem expands_let {bs : List (String × Expr)} {e F' : Expr} (h : ExpandsTerm scope (.letE bs e)
    F') :
    ∃ bs' e', F' = .letE bs' e' ∧ ExpandsBindings scope bs bs' ∧ ExpandsTerm scope e e' := by
  rcases h with h | ⟨hs, rfl⟩
  · simp only [Expr.expand, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨bs', h1, e', h2, rfl⟩ := h
    exact ⟨bs', e', rfl, expands_bindings h1, .inl h2⟩
  · exact ⟨bs, e, rfl, same_all (fun _ => ⟨rfl, .inr ⟨hs, rfl⟩⟩) _, .inr ⟨hs, rfl⟩⟩

theorem expands_quantifier {exist : Bool} {vs : List SortedVar} {e F' : Expr}
    (h : ExpandsTerm scope (if exist then .existsE vs e else .forallE vs e) F') :
    ∃ vs' e', F' = (if exist then .existsE vs' e' else .forallE vs' e') ∧ ExpandsVars scope vs vs' ∧
      ExpandsTerm scope e e' := by
  rcases h with h | ⟨hs, rfl⟩
  · cases exist <;> simp only [ite_true, ite_false, Bool.false_eq_true, Expr.expand,
      Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h <;>
      obtain ⟨vs', h1, e', h2, rfl⟩ := h <;>
      exact ⟨vs', e', rfl, expands_vars h1, .inl h2⟩
  · exact ⟨vs, e, rfl, same_all (fun _ => ⟨rfl, .inr ⟨hs, rfl⟩⟩) _, .inr ⟨hs, rfl⟩⟩

end

end Noesis.EremosSyntax
