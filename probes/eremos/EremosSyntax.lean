import EremosNames

/-!
# What Noesis reads where Eremos reads a term
-/

namespace Noesis.EremosSyntax

set_option autoImplicit false

open SmtLib (symbolName numeralValue literalValue)
open SmtLib.Syntax (Expr SortExpr SortScope SortedVar term terms bindings index sortedVar symbol)
open EremosLexer (atomOf ofSexp ofSexps ofSexps_eq)
open EremosSorts (atomOf_symbol ofSexp_reserved atomOf_list)
open ReaderSyntax

/-! ## Uses of `as` -/

mutual

/-- How often `as` occurs. -/
def asCount : Sexp → Nat
  | .atom a => if a = "as" then 1 else 0
  | .expr xs => asCounts xs

def asCounts : List Sexp → Nat
  | [] => 0
  | x :: xs => asCount x + asCounts xs

end

theorem asCount_mem {y : Sexp} : ∀ {ys : List Sexp}, y ∈ ys → asCount y ≤ asCounts ys
  | x :: xs, h => by
    rw [asCounts]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := asCount_mem h
      omega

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

end Noesis.EremosSyntax
