import Std.Data.String.ToNat
import Reader
import Batteries.Data.String.Lemmas
import Batteries.Tactic.OpenPrivate

/-!
# What the parts of a text are for Noesis

These lemmas say what `Noesis.SmtLib.Syntax` and `Noesis.LogosTheories` make of each part of a
text. The theorems on the parsers of checkers use them.
-/

namespace Noesis.ReaderSyntax

set_option autoImplicit false
-- `Dialect` is an instance with no parameters.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

open Smtm SmtEval
open SmtLib (symbolName numeralValue literalValue digitsValue stringCodes)
open SmtLib.Syntax (Expr SortExpr SortDef SortScope SortedVar Command term terms bindings index
  sortedVar symbol expandCommands readNumerals)
open LogosTheories

/-! ## Names -/

/-- The characters of a name do not include the bar. -/
def Name (x : String) : Prop := '|' ∉ x.toList

instance (x : String) : Decidable (Name x) := by unfold Name; infer_instance

/-- The name of a tester is not a name. -/
theorem testerName_ne {x y : String} (hx : Name x) : SmtLib.testerName y ≠ x := by
  rintro rfl
  exact hx (by simp [SmtLib.testerName])

theorem name_updater {x y : String} (hx : Name x) : x ≠ SmtLib.updaterName y := by
  rintro rfl
  exact hx (by simp [SmtLib.updaterName])

theorem name_ascribed {x y z : String} (hx : Name x) : x ≠ SmtLib.ascribedName y z := by
  rintro rfl
  exact hx (by simp [SmtLib.ascribedName])

theorem tester_other {x y : String} (h : SmtLib.testerName x = SmtLib.updaterName y) : False := by
  have := congrArg (·.toList.head?) h
  simp [SmtLib.testerName, SmtLib.updaterName] at this

theorem tester_ascribed {x y z : String} (h : SmtLib.testerName x = SmtLib.ascribedName y z) : False := by
  have := congrArg (·.toList.head?) h
  simp [SmtLib.testerName, SmtLib.ascribedName] at this

theorem tester_inj {x y : String} (h : SmtLib.testerName x = SmtLib.testerName y) : x = y :=
  (String.append_right_inj "is|").mp h

theorem updater_inj {x y : String} (h : SmtLib.updaterName x = SmtLib.updaterName y) : x = y :=
  (String.append_right_inj _).mp h

theorem ascribed_updater {x y z : String} (h : SmtLib.ascribedName x y = SmtLib.updaterName z) : False := by
  have := congrArg (·.toList.head?) h
  simp [SmtLib.ascribedName, SmtLib.updaterName] at this

theorem ascribed_inj {x x' y y' : String} (hx : Name x) (hx' : Name x')
    (h : SmtLib.ascribedName x y = SmtLib.ascribedName x' y') : x = x' := by
  have h := congrArg String.toList h
  simp only [SmtLib.ascribedName, String.toList_append, List.append_assoc] at h
  have h := List.append_cancel_left h
  have before : ∀ {xs ys : List Char}, '|' ∉ xs → (xs ++ ('|' :: ys)).takeWhile (· ≠ '|') = xs := by
    intro xs ys hxs
    rw [List.takeWhile_append_of_pos]
    · simp
    · rintro c hc
      simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
      rintro rfl
      exact hxs hc
  have h1 := before (ys := y.toList) hx
  have h2 := before (ys := y'.toList) hx'
  exact String.toList_injective (h1.symm.trans ((congrArg _ h).trans h2))

/-! ## Characters -/

theorem isDigit_eq (c : Char) : Lexer.isDigit c = c.isDigit := by
  rw [Bool.eq_iff_iff, Char.isDigit_iff_toNat]
  simp only [Lexer.isDigit, Lexer.inRange, Bool.and_eq_true, decide_eq_true_eq]

/-! ## Sorts -/

theorem symbol_ok {a s : String} (h : SmtLib.Syntax.symbol a = some s) :
    s = a ∧ ∃ n, symbolName a = some n := by
  unfold SmtLib.Syntax.symbol at h
  split at h
  · rename_i hs
    exact ⟨(Option.some.inj h).symm, Option.isSome_iff_exists.mp hs⟩
  · contradiction

/-- `s'` is `s` without the names of `scope`. A file without such names is left as it is. -/
def Expands (scope : SortScope) (s s' : SortExpr) : Prop :=
  s.expand scope = some s' ∨ scope = [] ∧ s' = s

theorem sort_form {x : Sexp} {s : SortExpr} (h : SmtLib.Syntax.sort x = some s) :
    (∃ a, s = .name a) ∨ (∃ f a as, s = .app f (a :: as)) ∨ ∃ f is, s = .indexed f is := by
  unfold SmtLib.Syntax.sort at h
  split at h
  · obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .inl ⟨a, rfl⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨f, -, is, -, rfl⟩ := h
    exact .inr (.inr ⟨f, is, rfl⟩)
  · simp only [SmtLib.Syntax.sorts, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨f, -, _, ⟨a, -, as, -, rfl⟩, rfl⟩ := h
    exact .inr (.inl ⟨f, a, as, rfl⟩)
  · contradiction

/-- A name that the file does not declare stands for itself. -/
theorem expands_name {scope : SortScope} {a n : String} {s' : SortExpr} (ha : symbolName a = some n)
    (hn : symbolName n = some n) (hs : scope.lookup n = none) (h : Expands scope (.name a) s') :
    ∃ m, s' = .name m ∧ symbolName m = some n := by
  rcases h with h | ⟨-, rfl⟩
  · simp only [SortExpr.expand, ha, hs, Option.bind_eq_bind, Option.bind_some,
      Option.some.injEq] at h
    exact ⟨n, h.symm, hn⟩
  · exact ⟨a, rfl, ha⟩

/-- `ss'` are the sorts `ss` without the names of `scope`. -/
def ExpandsAll (scope : SortScope) (ss ss' : List SortExpr) : Prop :=
  SortExpr.expandAll scope ss = some ss' ∨ scope = [] ∧ ss' = ss

theorem sort_read [BlockOrder] {s : SortExpr} {T : SmtType} (h : sort s = some T) :
    LogosTheories.readSort s = some T := by
  simp only [sort, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨T', hT, h⟩ := h
  split at h
  · rw [hT, h]
  · contradiction

/-! ## Terms -/

theorem word_name : ∀ w ∈ ["let", "forall", "exists", "!", "_", "as"], symbol w = none := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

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

/-- The terms in annotations. -/
def noted : List Sexp → List Sexp
  | .atom ":pattern" :: .expr ps :: as => ps ++ noted as
  | .atom ":no-pattern" :: p :: as => p :: noted as
  | _ :: as => noted as
  | [] => []

theorem terms_append : ∀ {xs ys : List Sexp} {es fs : List Expr}, terms xs = some es → terms ys = some fs →
    terms (xs ++ ys) = some (es ++ fs)
  | [], _, _, _, h1, h2 => by
    obtain rfl := Option.some.inj h1
    exact h2
  | x :: xs, _, _, _, h1, h2 => by
    simp only [terms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h1
    obtain ⟨e, h3, es, h4, rfl⟩ := h1
    simp [terms, h3, terms_append h4 h2]

theorem patterns_noted : ∀ {as : List Sexp} {ps : List Expr}, SmtLib.Syntax.patterns as = some ps → terms (noted as) = some ps
  | [], _, h => h
  | a :: as, ps, h => by
    unfold SmtLib.Syntax.patterns at h
    unfold noted
    split at h
    · rename_i heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨es, h1, fs, h2, rfl⟩ := h
      exact terms_append h1 (patterns_noted h2)
    · rename_i heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨e, h1, fs, h2, rfl⟩ := h
      simp [terms, h1, patterns_noted h2]
    · rename_i h1 h2 heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      split
      · rename_i heq
        exact (h1 _ _ (List.cons.inj heq).1 (List.cons.inj heq).2).elim
      · rename_i heq
        exact (h2 _ _ (List.cons.inj heq).1 (List.cons.inj heq).2).elim
      · rename_i heq
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        exact patterns_noted h
      · contradiction
    · contradiction
termination_by as => sizeOf as

theorem term_note {y : Sexp} {ys : List Sexp} {F : Expr} (h : term (.expr (.atom "!" :: y :: ys)) =
    some F) :
    ∃ G ps, F = .note G ps ∧ term y = some G ∧ terms (noted ys) = some ps := by
  unfold term at h
  split at h <;> rename_i heq <;> simp only [Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq,
    reduceCtorEq, String.reduceEq, false_and] at heq
  · obtain ⟨-, rfl, rfl⟩ := heq
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨G, h1, ps, h2, rfl⟩ := h
      exact ⟨G, ps, rfl, h1, patterns_noted h2⟩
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

/-- Only `is` and `update` take the name of a declared symbol as an index. -/
theorem declared_none {f s : String} {is : List String} (hf : symbolName f = some s) (h1 : s ≠ "is")
    (h2 : s ≠ "update") :
    SmtLib.declaredIndexed f is = none := by
  unfold SmtLib.declaredIndexed
  split
  · simp only [hf, Option.bind_eq_bind, Option.bind_some]
  · rfl

/-! ## Terms without the names of sorts -/

/-- `F'` is `F` without the names of `scope`, and with `1.0` for `1` if `real`. -/
def ExpandsTerm (real : Bool) (scope : SortScope) (F F' : Expr) : Prop :=
  (F.numerals real).expand scope = some F' ∨ scope = [] ∧ F' = F.numerals real

def ExpandsTerms (real : Bool) (scope : SortScope) : List Expr → List Expr → Prop :=
  List.Forall₂ (ExpandsTerm real scope)

def ExpandsVars (scope : SortScope) : List SortedVar → List SortedVar → Prop :=
  List.Forall₂ fun p q => p.1 = q.1 ∧ Expands scope p.2 q.2

def ExpandsBindings (real : Bool) (scope : SortScope) :
    List (String × Expr) → List (String × Expr) → Prop :=
  List.Forall₂ fun p q => p.1 = q.1 ∧ ExpandsTerm real scope p.2 q.2

section

variable {real : Bool} {scope : SortScope}

theorem expands_all : ∀ {es es' : List Expr},
    Expr.expandAll scope (Expr.numeralsAll real es) = some es' ∨
      scope = [] ∧ es' = Expr.numeralsAll real es → ExpandsTerms real scope es es'
  | [], es', h => by
    obtain rfl : es' = [] := by
      rcases h with h | ⟨-, h⟩
      · exact (Option.some.inj h).symm
      · exact h
    exact .nil
  | e :: es, es', h => by
    rw [Expr.numeralsAll] at h
    rcases h with h | ⟨hs, rfl⟩
    · simp only [Expr.expandAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨e', h1, es', h2, rfl⟩ := h
      exact .cons (.inl h1) (expands_all (.inl h2))
    · exact .cons (.inr ⟨hs, rfl⟩) (expands_all (.inr ⟨hs, rfl⟩))

theorem expands_bindings : ∀ {bs bs' : List (String × Expr)},
    Expr.expandBindings scope (Expr.numeralsBindings real bs) = some bs' ∨
      scope = [] ∧ bs' = Expr.numeralsBindings real bs → ExpandsBindings real scope bs bs'
  | [], es', h => by
    obtain rfl : es' = [] := by
      rcases h with h | ⟨-, h⟩
      · exact (Option.some.inj h).symm
      · exact h
    exact .nil
  | (x, e) :: es, es', h => by
    rw [Expr.numeralsBindings] at h
    rcases h with h | ⟨hs, rfl⟩
    · simp only [Expr.expandBindings, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨e', h1, es', h2, rfl⟩ := h
      exact .cons ⟨rfl, .inl h1⟩ (expands_bindings (.inl h2))
    · exact .cons ⟨rfl, .inr ⟨hs, rfl⟩⟩ (expands_bindings (.inr ⟨hs, rfl⟩))

theorem expands_vars : ∀ {bs bs' : List SortedVar},
    SmtLib.Syntax.expandVars scope bs = some bs' ∨ scope = [] ∧ bs' = bs → ExpandsVars scope bs bs'
  | [], es', h => by
    obtain rfl : es' = [] := by
      rcases h with h | ⟨-, h⟩
      · exact (Option.some.inj h).symm
      · exact h
    exact .nil
  | (x, e) :: es, es', h => by
    rcases h with h | ⟨hs, rfl⟩
    · simp only [SmtLib.Syntax.expandVars, List.mapM_cons, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨_, ⟨e', h1, rfl⟩, es', h2, rfl⟩ := h
      exact .cons ⟨rfl, .inl h1⟩ (expands_vars (.inl h2))
    · exact .cons ⟨rfl, .inr ⟨hs, rfl⟩⟩ (expands_vars (.inr ⟨hs, rfl⟩))

theorem expands_atom {a : String} {F' : Expr} (h : ExpandsTerm real scope (.atom a) F') :
    F' = .atom (if real ∧ (numeralValue a).isSome then a ++ ".0" else a) := by
  rcases h with h | ⟨-, rfl⟩
  · simp only [Expr.numerals, Expr.expand] at h
    exact (Option.some.inj h).symm
  · rfl

/-- Only numerals change. -/
theorem expands_other {a : String} {F' : Expr} (h : ExpandsTerm real scope (.atom a) F')
    (ha : numeralValue a = none) : F' = .atom a := by
  simpa [ha] using expands_atom h

theorem expands_app {f : String} {es : List Expr} {F' : Expr}
    (h : ExpandsTerm real scope (.app f es) F') :
    ∃ es', F' = .app f es' ∧ ExpandsTerms real scope es es' := by
  rcases h with h | ⟨hs, rfl⟩
  · simp only [Expr.numerals, Expr.expand, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨es', h1, rfl⟩ := h
    exact ⟨es', rfl, expands_all (.inl h1)⟩
  · exact ⟨_, rfl, expands_all (.inr ⟨hs, rfl⟩)⟩

theorem expands_indexed {f : String} {is : List String} {es : List Expr} {F' : Expr}
    (h : ExpandsTerm real scope (.indexed f is es) F') :
    ∃ es', F' = .indexed f is es' ∧ ExpandsTerms real scope es es' := by
  rcases h with h | ⟨hs, rfl⟩
  · simp only [Expr.numerals, Expr.expand, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨es', h1, rfl⟩ := h
    exact ⟨es', rfl, expands_all (.inl h1)⟩
  · exact ⟨_, rfl, expands_all (.inr ⟨hs, rfl⟩)⟩

theorem expands_qualified {f : String} {s : SortExpr} {es : List Expr} {F' : Expr}
    (h : ExpandsTerm real scope (.qualified f s es) F') :
    ∃ s' es', F' = .qualified f s' es' ∧ Expands scope s s' ∧ ExpandsTerms real scope es es' := by
  rcases h with h | ⟨hs, rfl⟩
  · simp only [Expr.numerals, Expr.expand, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨s', h1, es', h2, rfl⟩ := h
    exact ⟨s', es', rfl, .inl h1, expands_all (.inl h2)⟩
  · exact ⟨s, _, rfl, .inr ⟨hs, rfl⟩, expands_all (.inr ⟨hs, rfl⟩)⟩

theorem expands_let {bs : List (String × Expr)} {e F' : Expr}
    (h : ExpandsTerm real scope (.letE bs e) F') :
    ∃ bs' e', F' = .letE bs' e' ∧ ExpandsBindings real scope bs bs' ∧
      ExpandsTerm real scope e e' := by
  rcases h with h | ⟨hs, rfl⟩
  · simp only [Expr.numerals, Expr.expand, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨bs', h1, e', h2, rfl⟩ := h
    exact ⟨bs', e', rfl, expands_bindings (.inl h1), .inl h2⟩
  · exact ⟨_, _, rfl, expands_bindings (.inr ⟨hs, rfl⟩), .inr ⟨hs, rfl⟩⟩

theorem expands_note {e F' : Expr} {ps : List Expr} (h : ExpandsTerm real scope (.note e ps) F') :
    ∃ e' ps', F' = .note e' ps' ∧ ExpandsTerm real scope e e' ∧ ExpandsTerms real scope ps ps' := by
  rcases h with h | ⟨hs, rfl⟩
  · simp only [Expr.numerals, Expr.expand, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨e', h1, ps', h2, rfl⟩ := h
    exact ⟨e', ps', rfl, .inl h1, expands_all (.inl h2)⟩
  · exact ⟨_, _, rfl, .inr ⟨hs, rfl⟩, expands_all (.inr ⟨hs, rfl⟩)⟩

theorem expands_quantifier {exist : Bool} {vs : List SortedVar} {e F' : Expr}
    (h : ExpandsTerm real scope (if exist then .existsE vs e else .forallE vs e) F') :
    ∃ vs' e', F' = (if exist then .existsE vs' e' else .forallE vs' e') ∧ ExpandsVars scope vs vs' ∧
      ExpandsTerm real scope e e' := by
  rcases h with h | ⟨hs, rfl⟩
  · cases exist <;> simp only [ite_true, ite_false, Bool.false_eq_true, Expr.numerals, Expr.expand,
      Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h <;>
      obtain ⟨vs', h1, e', h2, rfl⟩ := h <;>
      exact ⟨vs', e', rfl, expands_vars (.inl h1), .inl h2⟩
  · exact ⟨vs, e.numerals real, by cases exist <;> rfl, expands_vars (.inr ⟨hs, rfl⟩),
      .inr ⟨hs, rfl⟩⟩

end

/-! ## What Noesis reads -/

variable [Dialect]

section

variable {real : Bool} {scope : SortScope}

/-- Noesis reads the text `x` as `r`. -/
def Means (real : Bool) (scope : SortScope) (sc : Scope) (x : Sexp) (r : Read) : Prop :=
  ∃ F F', SmtLib.Syntax.term x = some F ∧ ExpandsTerm real scope F F' ∧ LogosTheories.read sc F' = some r

theorem means_all {sc : Scope} : ∀ {xs : List Sexp} {es es' : List Expr} {rs : List Read},
    SmtLib.Syntax.terms xs = some es → ExpandsTerms real scope es es' → LogosTheories.readAll sc es' =
      some rs →
    List.Forall₂ (Means real scope sc) xs rs
  | [], es, es', rs, h1, h2, h3 => by
    simp only [SmtLib.Syntax.terms, Option.some.injEq] at h1
    subst h1
    cases h2
    simp only [LogosTheories.readAll, Option.some.injEq] at h3
    subst h3
    exact .nil
  | x :: xs, es, es', rs, h1, h2, h3 => by
    simp only [SmtLib.Syntax.terms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h1
    obtain ⟨F, hF, Fs, hFs, rfl⟩ := h1
    cases h2 with
    | cons h4 h5 =>
      simp only [LogosTheories.readAll, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at h3
      obtain ⟨r, hr, rs, hrs, rfl⟩ := h3
      exact .cons ⟨F, _, hF, h4, hr⟩ (means_all hFs h5 hrs)

/-- What an annotated term and the terms in its annotations mean. -/
theorem means_note {sc : Scope} {y : Sexp} {ys : List Sexp} {r : Read}
    (h : Means real scope sc (.expr (.atom "!" :: y :: ys)) r) :
    Means real scope sc y r ∧ ∃ rs, List.Forall₂ (Means real scope sc) (noted ys) rs := by
  obtain ⟨F, F', h1, h2, h3⟩ := h
  obtain ⟨G, ps, rfl, h4, h5⟩ := term_note h1
  obtain ⟨G', ps', rfl, h6, h7⟩ := expands_note h2
  simp only [LogosTheories.read, Option.bind_eq_bind, Option.bind_eq_some_iff] at h3
  obtain ⟨r', h8, rs, h9, h3⟩ := h3
  obtain rfl := Option.some.inj h3
  exact ⟨⟨G, G', h4, h6, h8⟩, rs, means_all h5 h7 h9⟩

/-- What `readAtom` makes of an atom that is neither a numeral nor a symbol. -/
theorem read_literal {sc : Scope} {a : String} {r : Read} (h1 : numeralValue a = none)
    (h2 : symbolName a = none)
    (h : LogosTheories.read sc (.atom a) = some r) :
    ∃ v t, literalValue a = some v ∧ LogosTheories.literalTerm v = some t ∧
      r = ⟨t, __smtx_typeof t, [], 1⟩ := by
  simp only [LogosTheories.read, LogosTheories.readAtom, h1, h2, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, t, ht, h⟩ := h
  split at h
  · contradiction
  · exact ⟨v, t, hv, ht, (Option.some.inj h).symm⟩

theorem atom_cases {a : String} {F : Expr} (h : SmtLib.Syntax.term (.atom a) = some F)
    (h1 : numeralValue a = none)
    (h2 : symbolName a = none) : ∃ v, literalValue a = some v := by
  obtain ⟨-, h⟩ := term_atom h
  simpa [h1, h2, Option.isSome_iff_exists] using h

end

/-! ## Constants -/

theorem toNat_digits {ds : List Char} (hn : ds ≠ []) (hd : ∀ d ∈ ds, d.isDigit = true) :
    (String.ofList ds).toNat? = some (digitsValue 10 ds) := by
  have hu : ds.filter (· != '_') = ds := List.filter_eq_self.mpr fun x hx => by
    have := hd x hx
    simp only [bne_iff_ne]
    rintro rfl
    exact absurd this (by decide)
  rw [String.toNat?_eq_some_ofDigitChars (String.isNat_of_isDigit (by simpa using hn)
    (by simpa using hd)),
    String.toList_ofList, hu, Nat.ofDigitChars_eq_foldl, digitsValue]
  refine congrArg some (List.foldl_ext _ _ _ fun n d h => ?_)
  rw [ite_eq_left (hd d h)]

/-- The digits of a numeral. -/
theorem numeral_digits {a : String} {n : Nat} (h : numeralValue a = some n) : ∃ c cs,
    a.toList = c :: cs ∧ (∀ d ∈ c :: cs, d.isDigit = true) ∧ n = digitsValue 10 (c :: cs) := by
  unfold numeralValue at h
  split at h
  · rename_i hl
    exact ⟨_, _, hl, by simp, (Option.some.inj h).symm⟩
  · rename_i c cs _ hl
    split at h
    · rename_i hc
      have hd : ∀ d ∈ c :: cs, d.isDigit = true := by
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hc.1
        · exact List.all_eq_true.mp hc.2.2 d hd
      refine ⟨c, cs, hl, hd, (Option.some.inj h).symm.trans ?_⟩
      exact List.foldl_ext _ _ _ fun n d h => by rw [ite_eq_left (hd d h)]
    · contradiction
  · contradiction

/-- `1.0`, which is how Noesis reads `1` in a logic of reals. -/
theorem numeral_point {a : String} {n : Nat} (h : numeralValue a = some n) :
    numeralValue (a ++ ".0") = none ∧ symbolName (a ++ ".0") = none ∧
      ∃ d, literalValue (a ++ ".0") = some (.decimal d 1) ∧ mkRat d (10 ^ 1) = n := by
  obtain ⟨c, cs, hl, hd, hn⟩ := numeral_digits h
  have hl' : (a ++ ".0").toList = c :: (cs ++ ['.', '0']) := by simp [hl]
  have hc := hd c (by simp)
  have hne : ∀ d : Char, d.isDigit = false → c ≠ d := fun d hd e => by
    rw [e, hd] at hc; contradiction
  refine ⟨?_, ?_, digitsValue 10 (c :: cs ++ ['0']), ?_, ?_⟩
  · unfold numeralValue
    rw [hl']
    split
    · rename_i h; simp at h
    · rename_i h
      obtain ⟨-, rfl⟩ := List.cons.inj h
      rw [ite_eq_right (by simp [show Char.isDigit '.' = false from rfl])]
    · rfl
  · unfold symbolName
    rw [hl']
    split
    · rename_i h; exact absurd (List.cons.inj h).1 (hne '|' (by decide))
    · rename_i h
      obtain ⟨rfl, -⟩ := List.cons.inj h
      simp [hc]
    · rfl
  · have hw : (c :: cs ++ ['.', '0']).takeWhile Char.isDigit = c :: cs := by
      rw [List.takeWhile_append_of_pos hd]
      simp [show Char.isDigit '.' = false from rfl]
    have ha : String.ofList (c :: cs) = a := by rw [← hl]; simp
    unfold literalValue
    rw [hl']
    split
    · rename_i h; exact absurd (List.cons.inj h).1 (hne '#' (by decide))
    · rename_i h; exact absurd (List.cons.inj h).1 (hne '#' (by decide))
    · rename_i h; exact absurd (List.cons.inj h).1 (hne '"' (by decide))
    · rw [← List.cons_append]
      dsimp only
      rw [hw, List.drop_left, ha, h]
      simp [show Char.isDigit '0' = true from rfl]
  · subst hn
    have : digitsValue 10 (c :: cs ++ ['0']) = 10 * digitsValue 10 (c :: cs) := by
      simp [digitsValue]
    rw [this, Rat.mkRat_eq_div]
    push_cast
    ring

/-- Noesis's value of a digit. -/
def digit' (d : Char) : Nat := if d.isDigit then d.toNat - '0'.toNat else d.toLower.toNat -
    'a'.toNat + 10

theorem char_toNat (d : Char) : Char.ofNat d.toNat = d := Char.ofNat_toNat d

open private isHexDigit from Noesis.SmtLib.Syntax

theorem hex_ne {d c : Char} (h : isHexDigit d = true) (hc : isHexDigit c = false) : d ≠ c := by
  rintro rfl
  rw [h] at hc
  contradiction

theorem hex_quote : isHexDigit '"' = false := by decide
theorem hex_brace : isHexDigit '}' = false := by decide

theorem takeWhile_prefix {p : Char → Bool} {c : Char} (hc : p c = false) : ∀ {ds r : List Char},
    (∀ d ∈ ds, p d = true) →
    (ds ++ c :: r).takeWhile p = ds
  | [], r, _ => by simp [hc]
  | d :: ds, r, h => by
    rw [List.cons_append, List.takeWhile_cons_of_pos (h d (by simp)), takeWhile_prefix hc fun d
      h' => h d (by simp [h'])]

open String in
/-- Splitting at a separator that starts with `e` goes past text without `e`. -/
theorem split_digits {l r : List Char} {b : Pos.Raw} {acc : List String} {sep : String} {e : Char}
    (he : Pos.Raw.get sep 0 = e) :
    ∀ (m : List Char) (k : List Char), e ∉ m →
    splitOnAux (ofList (l ++ (k ++ m) ++ r)) sep b ⟨utf8Len (l ++ k)⟩ 0 acc =
      splitOnAux (ofList (l ++ (k ++ m) ++ r)) sep b ⟨utf8Len (l ++ (k ++ m))⟩ 0 acc
  | [], k, _ => by simp
  | c :: m, k, h => by
    have h1 : l ++ (k ++ c :: m) ++ r = (l ++ k) ++ c :: (m ++ r) := by simp
    have h2 : l ++ (k ++ c :: m) = l ++ ((k ++ [c]) ++ m) := by simp
    have hc : (c == e) = false := by
      simp only [beq_eq_false_iff_ne]; rintro rfl; simp at h
    conv => lhs; unfold splitOnAux
    rw [ite_eq_right (by rw [h1, atEnd_of_valid]; simp)]
    rw [ite_eq_right (by
      rw [h1, get_of_valid, he]
      simpa using hc)]
    have hn : Pos.Raw.next (ofList (l ++ (k ++ c :: m) ++ r)) (Pos.Raw.unoffsetBy ⟨utf8Len (l ++ k)⟩
      0) = ⟨utf8Len (l ++ (k ++ [c]))⟩ := by
      rw [h1]
      have : Pos.Raw.unoffsetBy ⟨utf8Len (l ++ k)⟩ 0 = (⟨utf8Len (l ++ k)⟩ : Pos.Raw) := by
        simp [Pos.Raw.unoffsetBy]
      rw [this, next_of_valid]
      simp [Nat.add_assoc]
    rw [hn, h2]
    exact split_digits he m (k ++ [c]) (by simp at h; exact h.2)

open String in
/-- Text without the separator is not split. -/
theorem split_none {sep : String} {e : Char} (he : Pos.Raw.get sep 0 = e) (hs : (sep == "") = false)
    {l : List Char} (hl : e ∉ l) : (ofList l).splitOn sep = [ofList l] := by
  unfold splitOn
  rw [ite_eq_right (by simp [hs])]
  have h1 := split_digits (l := []) (r := []) (b := 0) (acc := []) he l [] hl
  simp only [List.nil_append, List.append_nil, utf8Len_nil] at h1
  rw [show (0 : Pos.Raw) = ⟨0⟩ from rfl] at h1 ⊢
  rw [h1]
  unfold splitOnAux
  rw [ite_eq_left (by have := atEnd_of_valid l []; simp at this ⊢)]
  have h2 := extract_of_valid [] l []
  simp only [List.nil_append, List.append_nil, utf8Len_nil, Nat.zero_add] at h2
  dsimp only
  rw [h2]
  rfl

open String in
theorem split_point {l r : List Char} (hl : '.' ∉ l) (hr : '.' ∉ r) :
    (ofList (l ++ '.' :: r)).splitOn "." = [ofList l, ofList r] := by
  unfold splitOn
  rw [ite_eq_right (by decide)]
  have h1 := split_digits (l := []) (r := '.' :: r) (b := 0) (acc := []) (sep := ".") (e := '.')
    (by decide) l [] hl
  simp only [List.nil_append, utf8Len_nil] at h1
  rw [show (0 : Pos.Raw) = ⟨0⟩ from rfl] at h1 ⊢
  rw [h1]
  unfold splitOnAux
  rw [ite_eq_right (by rw [atEnd_of_valid]; simp)]
  rw [ite_eq_left (by rw [get_of_valid]; rfl)]
  have h2 : Pos.Raw.next (ofList (l ++ '.' :: r)) ⟨utf8Len l⟩ = ⟨utf8Len (l ++ ['.'])⟩ := by
    rw [next_of_valid]; simp
  have h3 : Pos.Raw.next "." ⟨0⟩ = ⟨1⟩ := by decide
  have h4 : (Pos.Raw.unoffsetBy ⟨utf8Len (l ++ ['.'])⟩ ⟨1⟩ : Pos.Raw) = ⟨utf8Len l⟩ := by
    have : '.'.utf8Size = 1 := by decide
    simp [Pos.Raw.unoffsetBy, this]
  dsimp only
  rw [h2, h3, h4, ite_eq_left (by decide)]
  have h5 := extract_of_valid [] l ('.' :: r)
  simp only [List.nil_append, utf8Len_nil, Nat.zero_add] at h5
  rw [h5]
  have h6 := split_digits (l := l ++ ['.']) (r := []) (b := ⟨utf8Len (l ++ ['.'])⟩)
    (acc := [ofList l]) (sep := ".") (e := '.') (by decide) r [] hr
  simp only [List.nil_append, List.append_nil, List.append_assoc, List.singleton_append] at h6
  have h7 : l ++ '.' :: r = (l ++ ['.']) ++ r := by simp
  rw [h6]
  unfold splitOnAux
  rw [ite_eq_left (by have := atEnd_of_valid (l ++ '.' :: r) []; simpa using this)]
  have h8 := extract_of_valid (l ++ ['.']) r []
  simp only [List.append_nil] at h8
  have h9 : utf8Len (l ++ ['.'] ++ r) = utf8Len (l ++ ['.']) + utf8Len r := utf8Len_append _ _
  rw [h7, h9, h8]
  rfl

theorem stringCodes_nil (n : Nat) : stringCodes n [] = [] := by cases n <;> rfl

/-! ## Commands -/

variable {naming : Nat → String → native_String}

/-- Noesis reads the problem `p` from the commands `cs` on, where `real` says whether numerals are
reals, and `is` lists what sort symbols make of other sorts. A file that has no names of sorts is
left as it is. -/
def ReadsFrom (is : List SmtLib.Syntax.Instance) (naming : Nat → String → native_String) (real : Bool) (scope : SortScope) (n k : Nat) (items : List (String × Item))
    (cs : List Command) (p : Problem) : Prop :=
  ∃ cs', (expandCommands is scope n (readNumerals real cs) = some cs' ∨
      scope = [] ∧ (readNumerals real cs).any Command.bindsSort = false ∧
        cs' = readNumerals real cs) ∧
    readCommands naming k items cs' = some p

section

variable {is : List SmtLib.Syntax.Instance} {real : Bool} {scope : SortScope} {n k : Nat} {items : List (String × Item)} {cs : List Command}
  {p : Problem}

theorem reads_const {x : String} {s : SortExpr}
    (h : ReadsFrom is naming real scope n k items (.declareConst x s :: cs) p) :
    ∃ s' T name c item p', Expands scope s s' ∧ sort s' = some T ∧ symbolName x = some name ∧
      declare naming k name T = some (c, item) ∧
      ReadsFrom is naming real scope n (k + 1) ((name, item) :: items) cs p' ∧ p'.assertions = p.assertions := by
  obtain ⟨cs', hcs, hp⟩ := h
  obtain ⟨s', rest, rfl, he, hrest⟩ : ∃ s' rest, cs' = .declareConst x s' :: rest ∧
      Expands scope s s' ∧ (expandCommands is scope n (readNumerals real cs) = some rest ∨
        scope = [] ∧ (readNumerals real cs).any Command.bindsSort = false ∧
        rest = readNumerals real cs) := by
    rcases hcs with h | ⟨h0, h1, rfl⟩
    · simp only [readNumerals, expandCommands, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨s', h1, rest, h2, rfl⟩ := h
      exact ⟨s', rest, rfl, .inl h1, .inl h2⟩
    · exact ⟨s, _, rfl, .inr ⟨h0, rfl⟩,
        .inr ⟨h0, by simpa [readNumerals, Command.bindsSort] using h1, rfl⟩⟩
  simp only [readCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
  obtain ⟨name, hname, hp⟩ := hp
  split at hp
  · contradiction
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hp
  obtain ⟨T, hT, ⟨c, item⟩, hc, p', hp', rfl⟩ := hp
  exact ⟨s', T, name, c, item, p', he, hT, hname, hc, ⟨rest, hrest, hp'⟩, rfl⟩

theorem reads_fun {x : String} {ss : List SortExpr} {s : SortExpr}
    (h : ReadsFrom is naming real scope n k items (.declareFun x ss s :: cs) p) :
    ∃ ss' s' Ts T name c item p', ExpandsAll scope ss ss' ∧ Expands scope s s' ∧
      ss'.mapM sort = some Ts ∧ sort s' = some T ∧ symbolName x = some name ∧
      declare naming k name (Ts.foldr .FunType T) = some (c, item) ∧
      ReadsFrom is naming real scope n (k + 1) ((name, item) :: items) cs p' ∧ p'.assertions = p.assertions := by
  obtain ⟨cs', hcs, hp⟩ := h
  obtain ⟨ss', s', rest, rfl, hes, he, hrest⟩ : ∃ ss' s' rest, cs' = .declareFun x ss' s' :: rest ∧
      ExpandsAll scope ss ss' ∧ Expands scope s s' ∧
      (expandCommands is scope n (readNumerals real cs) = some rest ∨
        scope = [] ∧ (readNumerals real cs).any Command.bindsSort = false ∧
        rest = readNumerals real cs) := by
    rcases hcs with h | ⟨h0, h1, rfl⟩
    · simp only [readNumerals, expandCommands, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨ss', h1, s', h2, rest, h3, rfl⟩ := h
      exact ⟨ss', s', rest, rfl, .inl h1, .inl h2, .inl h3⟩
    · exact ⟨ss, s, _, rfl, .inr ⟨h0, rfl⟩, .inr ⟨h0, rfl⟩,
        .inr ⟨h0, by simpa [readNumerals, Command.bindsSort] using h1, rfl⟩⟩
  simp only [readCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
  obtain ⟨name, hname, hp⟩ := hp
  split at hp
  · contradiction
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hp
  obtain ⟨Ts, hTs, T, hT, ⟨c, item⟩, hc, p', hp', rfl⟩ := hp
  exact ⟨ss', s', Ts, T, name, c, item, p', hes, he, hTs, hT, hname, hc, ⟨rest, hrest, hp'⟩, rfl⟩

/-- What is read of a definition. -/
theorem reads_defineFun {f : String} {params : List SortedVar} {s : SortExpr} {body : Expr}
    (h : ReadsFrom is naming real scope n k items (.defineFun f params s body :: cs) p) :
    ∃ params' s' body' name names Ts T item, ExpandsVars scope params params' ∧ Expands scope s s' ∧
      ExpandsTerm real scope body body' ∧ symbolName f = some name ∧ SmtLib.paramNames params' = some names ∧
      (params'.map (·.2)).mapM sort = some Ts ∧ sort s' = some T ∧ readFunction items names Ts T body' = some item ∧
      ReadsFrom is naming real scope n k ((name, item) :: items) cs p := by
  obtain ⟨cs', hcs, hp⟩ := h
  obtain ⟨params', s', body', rest, rfl, hes, he, hb, hrest⟩ : ∃ params' s' body' rest,
      cs' = .defineFun f params' s' body' :: rest ∧ ExpandsVars scope params params' ∧ Expands scope s s' ∧
      ExpandsTerm real scope body body' ∧ (expandCommands is scope n (readNumerals real cs) = some rest ∨
        scope = [] ∧ (readNumerals real cs).any Command.bindsSort = false ∧
        rest = readNumerals real cs) := by
    rcases hcs with h | ⟨h0, h1, rfl⟩
    · simp only [readNumerals, expandCommands, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨params', h1, s', h2, body', h3, rest, h4, rfl⟩ := h
      exact ⟨params', s', body', rest, rfl, expands_vars (.inl h1), .inl h2, .inl h3, .inl h4⟩
    · exact ⟨params, s, _, _, rfl, expands_vars (.inr ⟨h0, rfl⟩), .inr ⟨h0, rfl⟩, .inr ⟨h0, rfl⟩,
        .inr ⟨h0, by simpa [readNumerals, Command.bindsSort] using h1, rfl⟩⟩
  simp only [readCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
  obtain ⟨name, hname, hp⟩ := hp
  split at hp
  · contradiction
  simp only [Option.bind_eq_some_iff] at hp
  obtain ⟨names, hnames, Ts, hTs, T, hT, item, hi, hp⟩ := hp
  exact ⟨params', s', body', name, names, Ts, T, item, hes, he, hb, hname, hnames, hTs, hT, hi, ⟨rest, hrest, hp⟩⟩

/-- An option changes nothing, and a logic only what numerals are. -/
theorem reads_skip {c : Command} {real' : Bool} (hs : c.bindsSort = false)
    (hn : readNumerals real (c :: cs) = c :: readNumerals real' cs)
    (he : ∀ rest, expandCommands is scope n (c :: rest) =
      (expandCommands is scope n rest).bind fun rest => some (c :: rest))
    (hr : ∀ rest, readCommands naming k items (c :: rest) = readCommands naming k items rest)
    (h : ReadsFrom is naming real scope n k items (c :: cs) p) : ReadsFrom is naming real' scope n k items cs p := by
  obtain ⟨cs', hcs, hp⟩ := h
  rw [hn] at hcs
  rcases hcs with h | ⟨h0, h1, rfl⟩
  · rw [he, Option.bind_eq_some_iff] at h
    obtain ⟨rest, h, h'⟩ := h
    obtain rfl := Option.some.inj h'
    exact ⟨rest, .inl h, (hr _).symm.trans hp⟩
  · exact ⟨_, .inr ⟨h0, by simpa [hs] using h1, rfl⟩, (hr _).symm.trans hp⟩

/-- A sort symbol gets the next number, or what the list has for it. -/
theorem reads_declareSort {x : String} {arity : Nat}
    (h : ReadsFrom is naming real scope n k items (.declareSort x arity :: cs) p) : ∃ name, symbolName x = some name ∧
      ((arity = 0 ∧ ∀ i ∈ is, i.block ≠ []) ∧
          ReadsFrom is naming real ((name, .declared n) :: scope) (n + 1) k items cs p ∨
        (∀ i ∈ is, i.symbol = name → i.block = [] ∧ i.args.length = arity) ∧
          ReadsFrom is naming real ((name, .instances (is.filter (·.symbol = name))) :: scope) n k items cs p) := by
  obtain ⟨cs', hcs, hp⟩ := h
  rcases hcs with h | ⟨-, h1, -⟩
  · simp only [readNumerals, expandCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨name, hname, h⟩ := h
    split at h
    · contradiction
    split at h
    · exact ⟨name, hname, .inl ⟨‹_›, cs', .inl h, hp⟩⟩
    · split at h
      · rename_i h1
        exact ⟨name, hname, .inr ⟨fun i hi hs => h1 i (List.mem_filter.mpr ⟨hi, decide_eq_true hs⟩), cs', .inl h, hp⟩⟩
      · contradiction
  · simp [readNumerals, Command.bindsSort] at h1

theorem reads_sort {x : String} (h : ReadsFrom [] naming real scope n k items (.declareSort x 0 :: cs) p) :
    ∃ name, symbolName x = some name ∧
      ReadsFrom [] naming real ((name, .declared n) :: scope) (n + 1) k items cs p := by
  obtain ⟨cs', hcs, hp⟩ := h
  rcases hcs with h | ⟨-, h1, -⟩
  · simp only [readNumerals, expandCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨name, hname, h⟩ := h
    split at h
    · contradiction
    simp only [List.not_mem_nil, false_implies, implies_true, and_self, ite_true] at h
    exact ⟨name, hname, cs', .inl h, hp⟩
  · simp [readNumerals, Command.bindsSort] at h1

theorem reads_defineSort {x : String} {s : SortExpr}
    (h : ReadsFrom is naming real scope n k items (.defineSort x [] s :: cs) p) :
    ∃ name s', symbolName x = some name ∧ s.expand scope = some s' ∧
      ReadsFrom is naming real ((name, .defined [] s') :: scope) n k items cs p := by
  obtain ⟨cs', hcs, hp⟩ := h
  rcases hcs with h | ⟨-, h1, -⟩
  · simp only [readNumerals, expandCommands, Option.bind_eq_bind, Option.bind_eq_some_iff, List.mapM_nil,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨name, hname, _, rfl, h⟩ := h
    split at h
    · contradiction
    simp only [Option.bind_eq_some_iff, List.map_nil, List.nil_append] at h
    obtain ⟨s', hs, h⟩ := h
    exact ⟨name, s', hname, hs, cs', .inl h, hp⟩
  · simp [readNumerals, Command.bindsSort] at h1

end

/-! ## Assertions, and the end of the query -/

theorem reads_assertion {is : List SmtLib.Syntax.Instance} {real : Bool} {scope : SortScope} {n k : Nat} {items : List (String × Item)}
    {cs : List Command} {p : LogosTheories.Problem} {F : SmtLib.Syntax.Expr}
    (h : ReadsFrom is naming real scope n k items (.assertion F :: cs) p) : ∃ F' r p',
      ExpandsTerm real scope F F' ∧ readAssertion { items } F' = some r ∧ r.sort = .Bool ∧
      ReadsFrom is naming real scope n k items cs p' ∧ p.assertions = r.term :: p'.assertions := by
  obtain ⟨cs', hcs, hp⟩ := h
  obtain ⟨F', rest, rfl, he, hrest⟩ : ∃ F' rest, cs' = .assertion F' :: rest ∧
      ExpandsTerm real scope F F' ∧ (expandCommands is scope n (readNumerals real cs) = some rest ∨
        scope = [] ∧ (readNumerals real cs).any Command.bindsSort = false ∧
        rest = readNumerals real cs) := by
    rcases hcs with h | ⟨h0, h1, rfl⟩
    · simp only [readNumerals, expandCommands, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨F', h1, rest, h2, rfl⟩ := h
      exact ⟨F', rest, rfl, .inl h1, .inl h2⟩
    · exact ⟨F.numerals real, _, rfl, .inr ⟨h0, rfl⟩,
        .inr ⟨h0, by simpa [readNumerals, Command.bindsSort] using h1, rfl⟩⟩
  simp only [readCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
  obtain ⟨r, hr, hp⟩ := hp
  split at hp
  · contradiction
  rename_i hs
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hp
  obtain ⟨p', hp', rfl⟩ := hp
  exact ⟨F', r, p', he, hr, Classical.not_not.mp hs, ⟨rest, hrest, hp'⟩, rfl⟩

theorem command_assertion {x : Sexp} {F : SmtLib.Syntax.Expr}
    (hx : SmtLib.Syntax.command x = some (.assertion F)) :
    ∃ y, SmtLib.Syntax.term y = some F ∧ x = .expr [.atom "assert", y] := by
  unfold SmtLib.Syntax.command at hx
  split at hx
  all_goals first
    | (obtain ⟨F', hF, h⟩ := Option.map_eq_some_iff.mp hx
       obtain rfl := Command.assertion.inj h
       exact ⟨_, hF, rfl⟩)
    | (split at hx <;> simp at hx <;> done)
    | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
        Option.map_eq_map, Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false] at hx)

/-- `x` is a `check-sat-assuming`, and `cs` asserts its terms and then asks. -/
def Assumes (x : Sexp) (cs : List Command) : Prop :=
  ∃ ts Fs, x = .expr [.atom "check-sat-assuming", .expr ts] ∧ SmtLib.Syntax.terms ts = some Fs ∧
    cs = Fs.map .assertion ++ [.checkSat]

omit [LogosTheories.Dialect] in
/-- What `problem` makes of a command, or it is a `check-sat-assuming`. -/
theorem problem_command {x : Sexp} {xs : List Sexp} (h : ∀ ts, x ≠ .expr [.atom "check-sat-assuming", .expr ts]) :
    SmtLib.Syntax.problem (x :: xs) = (SmtLib.Syntax.command x).bind fun
      | .checkSat => some [.checkSat]
      | .exit => none
      | c => (SmtLib.Syntax.problem xs).map (c :: ·) := by
  rw [SmtLib.Syntax.problem.eq_3 _ _ h]
  cases SmtLib.Syntax.command x with
  | none => rfl
  | some c => cases c <;> first | rfl | (cases SmtLib.Syntax.problem xs <;> rfl)

omit [LogosTheories.Dialect] in
theorem command_not_assuming {x : Sexp} {c : Command} (hx : SmtLib.Syntax.command x = some c) (ts : List Sexp) :
    x ≠ .expr [.atom "check-sat-assuming", .expr ts] := by
  rintro rfl
  simp [SmtLib.Syntax.command] at hx

omit [LogosTheories.Dialect] in
theorem problem_cons {x : Sexp} {xs : List Sexp} {cs : List Command}
    (h : SmtLib.Syntax.problem (x :: xs) = some cs) : Assumes x cs ∨ ∃ c, SmtLib.Syntax.command x = some c ∧
      (c = .checkSat ∧ cs = [.checkSat] ∨
        c ≠ .checkSat ∧ ∃ rest, SmtLib.Syntax.problem xs = some rest ∧ cs = c :: rest) := by
  by_cases ha : ∃ ts, x = .expr [.atom "check-sat-assuming", .expr ts]
  · obtain ⟨ts, rfl⟩ := ha
    simp only [SmtLib.Syntax.problem, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨Fs, hF, rfl⟩ := h
    exact .inl ⟨ts, Fs, rfl, hF, rfl⟩
  rw [SmtLib.Syntax.problem.eq_3 _ _ fun ts h => ha ⟨ts, h⟩] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨c, hc, h⟩ := h
  refine .inr ⟨c, hc, ?_⟩
  split at h
  · exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · contradiction
  · rename_i hne _
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨rest, hrest, rfl⟩ := h
    exact .inr ⟨hne, rest, hrest, rfl⟩

theorem command_check {x : Sexp} (hx : SmtLib.Syntax.command x = some .checkSat) :
    x = .expr [.atom "check-sat"] := by
  unfold SmtLib.Syntax.command at hx
  split at hx
  all_goals first
    | rfl
    | (split at hx <;> simp at hx <;> done)
    | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
        Option.map_eq_map, Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false] at hx)

end Noesis.ReaderSyntax
