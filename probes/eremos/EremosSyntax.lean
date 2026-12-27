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
open EremosNames (ProperNames hides hidesAny)
open ReaderSyntax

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

/-! ## The names of a text -/

theorem _root_.Noesis.EremosNames.ProperNames.symbol {a s : String} (h : ProperNames (.atom a)) (hs : atomOf a.toList = .symbol s) : Name s :=
  h.bars a.toList (by simp [Lexer.tokensOf]) s hs

theorem _root_.Noesis.EremosNames.ProperNames.atom {a s : String} (h : ProperNames (.atom a)) (hs : symbolName a = some s) : Name s := by
  rcases atomOf_symbol hs with h1 | ⟨h1, -⟩
  · exact h.symbol h1
  · have all : ∀ w ∈ Eremos.Sexp.reservedWords, Name w := by decide
    refine all s ?_
    unfold atomOf at h1
    split at h1
    · contradiction
    · repeat' split at h1
      all_goals try contradiction
      cases h1
      rename_i hc
      simpa only [List.contains_iff_mem] using hc

theorem mem_tokens {x : Sexp} {t : List Char} (ht : t ∈ Lexer.tokensOf x) : ∀ {xs : List Sexp}, x ∈ xs →
    t ∈ Lexer.tokensOfAll xs
  | y :: ys, h => by
    rw [Lexer.tokensOfAll]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_append_left _ ht
    · exact List.mem_append_right _ (mem_tokens ht h)

theorem _root_.Noesis.EremosNames.ProperNames.mem {x : Sexp} {xs : List Sexp} (h : ProperNames (.expr xs)) (hx : x ∈ xs) : ProperNames x where
  bars t ht := h.bars t (by
    rw [Lexer.tokensOf]
    exact List.mem_append_left _ (.tail _ (mem_tokens ht hx)))
  shown := by
    have key : ∀ {xs : List Sexp}, hidesAny (ofSexps xs) = false → x ∈ xs → hides (ofSexp x) = false := by
      intro xs h hx
      induction xs with
      | nil => cases hx
      | cons y ys ih =>
        simp only [ofSexps, hidesAny, Bool.or_eq_false_iff] at h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h.1.1
        · exact ih h.2 hx
    exact key (by simpa only [ofSexp, hides] using h.shown) hx

theorem symbolStart_bar : Lexer.isSymbolStart '|' = false := by decide

theorem symbolChar_bar : Lexer.isSymbolChar .problem '|' = false := by decide

theorem token_name {cs tok rest : List Char} (h : Lexer.Token .problem cs tok rest) {s : String}
    (hs : atomOf tok = .symbol s) : Name s := by
  have plain : '|' ∉ tok → Name s := by
    intro ht
    unfold atomOf at hs
    split at hs
    · cases hs; decide
    · split at hs
      · rename_i h
        exact absurd (h ▸ .head _) ht
      · repeat' split at hs
        all_goals cases hs
        simpa [Name] using ht
  have digit : ∀ {c : Char}, Lexer.isDigit c = true → c ≠ '|' := by
    rintro c hc rfl
    exact absurd hc (by decide)
  cases h with
  | lparen | rparen => exact plain (by decide)
  | @quoted xs _ h =>
    simp only [atomOf, List.cons_append, ite_true, List.dropLast_concat, Eremos.Sexp.symbol.injEq] at hs
    subst hs
    simpa [Name] using fun hm => absurd (h _ hm) (by decide)
  | string | binary | hex | keyword => simp [atomOf] at hs
  | numeral _ h => exact plain fun hm => digit (h _ hm) rfl
  | fraction hsep _ h _ h' =>
    refine plain fun hm => ?_
    simp only [List.mem_append, List.mem_cons] at hm
    rcases hm with hm | rfl | hm
    · exact digit (h _ hm) rfl
    · simp at hsep
    · exact digit (h' _ hm) rfl
  | symbol hc h =>
    refine plain fun hm => ?_
    rcases List.mem_cons.mp hm with h1 | h1
    · rw [← h1, symbolStart_bar] at hc
      cases hc
    · cases symbolChar_bar.symm.trans (h _ h1)

/-- The names of a text have no bars in them. -/
theorem proper_text {text : String} {xs : List Sexp} (h : Lexer.readText .problem text = some xs)
    (hs : ∀ x ∈ xs, hides (ofSexp x) = false) : ∀ x ∈ xs, ProperNames x := by
  obtain ⟨-, h⟩ := Lexer.readText_iff.mp h
  have key : ∀ {cs : List Char} {toks : List (List Char)}, Lexer.Lexes .problem cs toks →
      ∀ t ∈ toks, ∀ s, atomOf t = .symbol s → Name s := by
    intro cs toks h
    induction h with
    | nil | lastComment => simp
    | space _ _ ih | comment _ _ _ ih => exact ih
    | token h _ _ ih =>
      intro t ht s hs
      rcases List.mem_cons.mp ht with rfl | ht
      · exact token_name h hs
      · exact ih t ht s hs
  exact fun x hx => ⟨fun t ht => key h t (mem_tokens ht hx), hs x hx⟩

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
