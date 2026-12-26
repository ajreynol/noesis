import TelosInputs
import TelosLexer

/-!
# Telos solves the right problem

Telos rewrites a script before it reads the terms, and collects what it read after. With what we
know of the terms, its assertions are those of Noesis's problem.
-/

namespace Noesis.TelosScript

set_option autoImplicit false

open Smtm SmtEval Eo
open SmtLib (symbolName)
open SmtLib.Syntax (SortScope SortExpr Expr SortedVar)
open ReaderSyntax
open LogosTheories (Read Item build)
open Telos (Node Op Kind TypeNode)
open Telos.Frontend (unquote sexpText)
open Telos.Frontend.Elab (Input M Entry canon varName readTerm)
open TelosState TelosNodes TelosTable TelosApply TelosFunctions TelosTyping TelosNames TelosAtoms
open TelosApplications TelosConstants TelosQuantifiers TelosScopes TelosVariables TelosTerms TelosDeclarations TelosCommands TelosInputs
open DatatypeSyntax TelosBinds TelosFields TelosSorts TelosBlockCommands

attribute [local instance] TelosTheories.style
open Telos.Frontend (termNotations unaryOps namedTerms desugar prepareScript Script inputAssertions)
open LogosTheories (readProblem)
open TelosLexer (ofSexp ofSexps ofSexps_eq)

/-! ## What Telos makes of a term before it reads it -/

theorem notations_app (cons : List String) (d : String → Bool) {h : String} (hh : h ≠ "as") (hi : h.startsWith "is-" = false) (args : List Telos.Sexp) :
    termNotations cons d (.expr (.atom h :: args)) = .expr (.atom (unquote h) :: args.map (termNotations cons d)) := by
  rw [termNotations]
  · simp only [hi, Bool.false_and, Bool.false_eq_true, ite_false]
    congr 2
    exact List.attach_map_val (f := termNotations cons d)
  · intro c T h1 h2
    exact hh h2

theorem notations_list (cons : List String) (d : String → Bool) {xs : List Telos.Sexp} (h : ∀ a args, xs ≠ .atom a :: args) :
    termNotations cons d (.expr xs) = .expr (xs.map (termNotations cons d)) := by
  rw [termNotations]
  · congr 1
    exact List.attach_map_val (f := termNotations cons d)
  · rintro c T rfl
    exact h _ _ rfl
  · rintro a args rfl
    exact h _ _ rfl

theorem unary_eq (xs : List Telos.Sexp) : unaryOps (.expr xs) = match xs with
    | [.atom op, t] => if ["and", "or", "+", "*"].contains op then unaryOps t else .expr [.atom op, unaryOps t]
    | xs => .expr (xs.map unaryOps) := by
  split
  · rw [unaryOps]
  · rename_i h
    rw [unaryOps]
    · congr 1
      exact List.attach_map_val (f := unaryOps)
    · intro op t he
      exact h op t (by simpa using he)

theorem unary_atom (a : String) : unaryOps (.atom a) = .atom a := by
  rw [unaryOps] <;> simp

mutual

theorem unary_notations (cons : List String) (d : String → Bool) : ∀ {x : Sexp}, clean x = true →
    unaryOps (termNotations cons d (ofSexp x)) = conv x
  | .atom a, _ => by rw [ofSexp, termNotations, unaryOps, conv] <;> simp
  | .expr xs, h => by
    rw [clean, Bool.and_eq_true] at h
    have ih := unary_all cons d h.2
    have h1 := h.1
    unfold clean.cleanHead at h1
    split at h1
    · rw [ofSexp, ofSexps, notations_list cons d (by simp), unary_eq]
      rfl
    · -- The head is a name.
      rename_i a ys
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at h1
      have ha : a ≠ "as" := by
        rintro rfl
        exact h1.1.1 (unquote_plain (by decide))
      rw [ofSexps, List.map_cons, convs] at ih
      have hs := (List.cons.inj ih).2
      rw [ofSexp, ofSexps, ofSexp, notations_app cons d ha h1.2, unary_eq, conv, convs, conv]
      rcases ys with _ | ⟨y, _ | ⟨z, zs⟩⟩
      · simp [ofSexps, convs, dropUnit, unaryOps]
      · simp only [ofSexps, List.map_cons, List.map_nil, convs, List.cons.injEq, and_true] at hs
        simp only [ofSexps, List.map_cons, List.map_nil, convs, dropUnit, hs]
      · simp only [ofSexps, List.map_cons, convs, List.cons.injEq] at hs
        simp only [ofSexps, List.map_cons, convs, dropUnit, hs, unaryOps, List.map_map]
        congr 3
        rw [← hs.2.2]
        rfl
    · -- The head is a list.
      rename_i zs ys
      rw [ofSexps, List.map_cons, convs] at ih
      obtain ⟨hz, hs⟩ := List.cons.inj ih
      rw [ofSexp, notations_list cons d (by intro a args; rw [ofSexps, ofSexp]; simp), ofSexps, List.map_cons, unary_eq, conv, convs]
      split at h1 <;> try contradiction
      rename_i hne
      split
      · rename_i op t heq
        rw [(List.cons.inj heq).1, unary_atom] at hz
        exact absurd hz.symm (hne op)
      · rw [List.map_cons, hz, List.map_map]
        unfold dropUnit
        split
        · rename_i heq
          exact absurd (List.cons.inj heq).1 (hne _)
        · rw [← hs]; rfl

theorem unary_all (cons : List String) (d : String → Bool) : ∀ {xs : List Sexp}, clean.cleanAll xs = true →
    (ofSexps xs).map (fun x => unaryOps (termNotations cons d x)) = convs xs
  | [], _ => rfl
  | x :: xs, h => by
    rw [clean.cleanAll, Bool.and_eq_true] at h
    rw [ofSexps, List.map_cons, unary_notations cons d h.1, unary_all cons d h.2, convs]

end

theorem named_eq {xs : List Telos.Sexp} (h : ∀ t n, xs ≠ [.atom "!", t, .atom ":named", .atom n])
    (hx : ∀ x ∈ xs, namedTerms x = []) : namedTerms (.expr xs) = [] := by
  rw [namedTerms]
  · dsimp only
    split <;> split
    all_goals first
      | rfl
      | (rw [List.flatMap_eq_nil_iff]
         rintro ⟨x, hm⟩ -
         exact hx x hm)
  · intro t n he
    exact h t n he

mutual

theorem no_names (cons : List String) (d : String → Bool) : ∀ {x : Sexp}, clean x = true → namedTerms (termNotations cons d (ofSexp x)) = []
  | .atom a, _ => by rw [ofSexp, termNotations, namedTerms] <;> simp
  | .expr xs, h => by
    rw [clean, Bool.and_eq_true] at h
    have ih := no_names_all cons d h.2
    have h1 := h.1
    have hall : ∀ x ∈ (ofSexps xs).map (termNotations cons d), namedTerms x = [] := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ih y hy
    unfold clean.cleanHead at h1
    split at h1
    · rw [ofSexp, ofSexps, notations_list cons d (by simp)]
      exact named_eq (by simp) (by simp)
    · rename_i a ys
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at h1
      have ha : a ≠ "as" := by
        rintro rfl
        exact h1.1.1 (unquote_plain (by decide))
      rw [ofSexps, ofSexp] at hall
      rw [ofSexp, ofSexps, ofSexp, notations_app cons d ha h1.2]
      refine named_eq (fun t n he => h1.1.2 (Telos.Sexp.atom.inj (List.cons.inj he).1)) fun x hx => ?_
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [namedTerms] <;> simp
      · exact hall x (List.mem_cons_of_mem _ hx)
    · rename_i zs ys
      rw [ofSexp, notations_list cons d (by intro a args; rw [ofSexps, ofSexp]; simp)]
      split at h1 <;> try contradiction
      rename_i hne
      refine named_eq (fun t n he => ?_) hall
      rw [ofSexps, List.map_cons] at he
      have hz := unary_notations cons d (x := .expr zs) (by
        have := h.2
        rw [clean.cleanAll, Bool.and_eq_true] at this
        exact this.1)
      rw [(List.cons.inj he).1, unary_atom] at hz
      exact hne _ hz.symm

theorem no_names_all (cons : List String) (d : String → Bool) : ∀ {xs : List Sexp}, clean.cleanAll xs = true →
    ∀ x ∈ ofSexps xs, namedTerms (termNotations cons d x) = []
  | [], _, x, hx => by simp [ofSexps] at hx
  | y :: ys, h, x, hx => by
    rw [clean.cleanAll, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact no_names cons d h.1
    · exact no_names_all cons d h.2 x hx

end

/-! ## Computations that may fail -/

/-- What `x` gives if it does not fail. -/
def Gives' {α : Type} (x : Except String α) (P : α → Prop) : Prop := ∀ a, x = .ok a → P a

variable {α β : Type}

theorem Gives'.bind {x : Except String α} {f : α → Except String β} {P : α → Prop} {Q : β → Prop} (h : Gives' x P)
    (hf : ∀ a, P a → Gives' (f a) Q) : Gives' (x >>= f) Q := by
  intro b hb
  cases x with
  | error e => cases hb
  | ok a => exact hf a (h a rfl) b hb

theorem Gives'.mono {x : Except String α} {P Q : α → Prop} (h : Gives' x P) (hpq : ∀ a, P a → Q a) : Gives' x Q :=
  fun a ha => hpq a (h a ha)

theorem bind_ok {x : Except String α} {f : α → Except String β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem gives_any {x : Except String α} : Gives' x fun _ => True := fun _ _ => trivial

theorem gives_ok {a : α} {P : α → Prop} (h : P a) : Gives' (.ok a) P := fun _ hb => by cases hb; exact h

theorem gives_pure {a : α} {P : α → Prop} (h : P a) : Gives' (pure a) P := gives_ok h

theorem gives_error {e : String} {P : α → Prop} : Gives' (.error e) P := fun _ hb => by cases hb

theorem gives_forIn {I : List α → β → Prop} : ∀ {xs : List α} {init : β} {f : α → β → Except String (ForInStep β)},
    I xs init → (∀ a rest b, I (a :: rest) b → Gives' (f a b) fun s => ∃ b', s = .yield b' ∧ I rest b') →
    Gives' (forIn xs init f) (I [])
  | [], init, f, h0, _ => by rw [List.forIn_nil]; exact gives_pure h0
  | x :: xs, init, f, h0, h => by
    rw [List.forIn_cons]
    refine (h x xs init h0).bind fun s hs => ?_
    obtain ⟨b', rfl, hb⟩ := hs
    exact gives_forIn hb h

/-! ## The rewriting of commands -/

/-- What Telos keeps while it rewrites commands: macros of sorts, names of sorts, constructors, the symbols
`is-C`, the commands so far, and the symbols. -/
abbrev Rewriting := List Telos.Frontend.SortMacro × Std.HashSet String × List String × List String × Array Telos.Sexp ×
  Std.HashMap String Bool

def constToFun : Telos.Sexp → Telos.Sexp
  | .expr [.atom "define-const", n, ty, t] => .expr [.atom "define-fun", n, .expr [], ty, t]
  | s => s

def namesOf : Telos.Sexp → List (String × Telos.Sexp)
  | .expr [.atom "assert", t] => namedTerms t
  | .expr [.atom "define-fun", _, .expr [], _, t] => namedTerms t
  | _ => []

def stripDefinition : Telos.Sexp → Telos.Sexp
  | .expr [.atom "define-fun", f, args, ty, t] => .expr [.atom "define-fun", f, args, ty, Telos.Frontend.stripAttrs t]
  | s => s

open Telos.Frontend (expandSort expandSorts newSortNames declaredCons stripNames stripAttrs substAtoms countAtoms) in
/-- The end of a round of Telos's loop. -/
def finish (atoms : Std.HashMap String Nat) (macros : List Telos.Frontend.SortMacro) (sorts : Std.HashSet String)
    (cons userIs : List String) (out : Array Telos.Sexp) (declared : Std.HashMap String Bool) (s : Telos.Sexp) :
    Except String (ForInStep Rewriting) := do
  let s := termNotations (cons.filter (!userIs.contains ·)) (declared.getD · false) (← expandSorts macros s)
  let s := constToFun s
  let cons := cons ++ declaredCons s
  let declared := declared.insertMany ((declaredCons s).map (·, false))
  let names := ((namesOf s).filter fun (n, _) => atoms.getD n 0 > 1).map fun (n, t) => (n, stripNames t)
  let here := countAtoms {} s
  let s := if names.any fun (n, _) => here.getD n 0 > 1 then
      names.foldl (fun s σ => substAtoms [σ] s) (stripNames s)
    else s
  let s := stripDefinition s
  let out ← forIn names (out.push s) fun (n, t) out =>
    pure (.yield (out.push (.expr [.atom "define-fun", .atom n, .expr [], .atom "Bool", stripAttrs t])))
  pure (.yield (macros, sorts, cons, userIs, out, declared.insertMany (names.map fun (n, _) => (n, false))))

open Telos.Frontend (expandSort newSortNames) in
/-- A round of Telos's loop. -/
def round (atoms : Std.HashMap String Nat) (s : Telos.Sexp) (st : Rewriting) : Except String (ForInStep Rewriting) :=
  let (macros, sorts, cons, userIs, out, declared) := st
  let k1 (sorts : Std.HashSet String) : Except String (ForInStep Rewriting) :=
    let k2 : PUnit → Except String (ForInStep Rewriting) := fun _ =>
      let sorts := sorts.insertMany (newSortNames s).1
      let k3 (userIs : List String) : Except String (ForInStep Rewriting) :=
        let k4 (declared : Std.HashMap String Bool) := finish atoms macros sorts cons userIs out declared s
        match s with
        | .expr (.atom d :: .atom x :: _) =>
          let isConst := d == "declare-fun" || d == "declare-const"
          if isConst || d == "define-fun" || d == "define-const" then
            k4 (declared.alter (unquote x) fun k => some (isConst && k.isNone))
          else k4 declared
        | _ => k4 declared
      match s with
      | .expr [.atom "define-sort", .atom n, .expr ps, body] => do
        pure (.yield (⟨canon n, ps.filterMap fun | .atom p => some (canon p) | _ => none, ← expandSort macros body⟩ :: macros,
          sorts, cons, userIs, out, declared))
      | _ => match s with
        | .expr (.atom d :: .atom x :: _) =>
          if (d == "declare-fun" || d == "declare-const" || d == "define-fun" || d == "define-const") &&
              x.startsWith "is-" then k3 ((x.drop 3).toString :: userIs) else k3 userIs
        | _ => k3 userIs
    match ((newSortNames s).1 ++ (newSortNames s).2).find? sorts.contains with
    | some x => do
      let r ← throw s!"Symbol '{x}' previously declared as a type"
      k2 r
    | _ => k2 ⟨⟩
  match s with
  | .expr [.atom "set-logic", .atom l] => k1 (Telos.Frontend.desugar.sortsOf l)
  | _ => k1 sorts

theorem desugar_eq (ss : List Telos.Sexp) : desugar ss = (do
    let st ← forIn ss ([], Telos.Frontend.desugar.sortsOf "ALL", [], [], #[], {})
      (round (ss.foldl Telos.Frontend.countAtoms {}))
    pure st.2.2.2.2.1.toList) := by
  unfold Telos.Frontend.desugar
  have h : ∀ f : Telos.Sexp → Rewriting → Except String (ForInStep Rewriting),
      f = round (ss.foldl Telos.Frontend.countAtoms {}) →
      (forIn ss (([], Telos.Frontend.desugar.sortsOf "ALL", [], [], #[], {}) : Rewriting) f >>= fun st =>
        pure st.2.2.2.2.1.toList) = (do
          let st ← forIn ss ([], Telos.Frontend.desugar.sortsOf "ALL", [], [], #[], {})
            (round (ss.foldl Telos.Frontend.countAtoms {}))
          pure st.2.2.2.2.1.toList : Except String (List Telos.Sexp)) := by
    rintro _ rfl
    rfl
  exact h _ (by
    funext s st
    rfl)

/-- Telos does nothing more to `t`, after its terms, than to keep it. -/
structure Kept (t : Telos.Sexp) : Prop where
  const : constToFun t = t
  names : namesOf t = []
  define : stripDefinition t = t

variable {atoms : Std.HashMap String Nat} {sorts : Std.HashSet String} {userIs : List String}
  {out : Array Telos.Sexp} {names : Std.HashMap String Bool} {s : Telos.Sexp}

theorem finish_ok {cons : List String} (h : ∀ cons d, Kept (termNotations cons d s)) :
    Gives' (finish atoms [] sorts cons userIs out names s) fun r => ∃ sorts' cons' userIs' names' c d,
      r = .yield ([], sorts', cons', userIs', out.push (termNotations c d s), names') := by
  unfold finish
  refine Gives'.bind (P := (· = s)) (gives_ok rfl) fun s' hs => ?_
  subst hs
  obtain ⟨h1, h3, h4⟩ := h (cons.filter (!userIs.contains ·)) (names.getD · false)
  dsimp only
  rw [h1, h3]
  simp only [List.filter_nil, List.map_nil, List.any_nil, Bool.false_eq_true, ite_false, List.forIn_nil, pure_bind]
  rw [h4]
  exact gives_pure ⟨_, _, _, _, _, _, rfl⟩

theorem round_ok {cons : List String} (h : ∀ cons d, Kept (termNotations cons d s))
    (hne : ∀ n ps body, s ≠ .expr [.atom "define-sort", .atom n, .expr ps, body]) :
    Gives' (round atoms s ([], sorts, cons, userIs, out, names)) fun r => ∃ sorts' cons' userIs' names' c d,
      r = .yield ([], sorts', cons', userIs', out.push (termNotations c d s), names') := by
  unfold round
  dsimp only
  repeat' first
    | exact finish_ok h
    | exact Gives'.bind (P := fun _ => False) gives_error fun _ h => h.elim
    | exact absurd rfl (hne _ _ _)
    | split

theorem desugar_ok {ss : List Telos.Sexp} (h : ∀ s ∈ ss, (∀ cons d, Kept (termNotations cons d s)) ∧
      ∀ n ps body, s ≠ .expr [.atom "define-sort", .atom n, .expr ps, body]) :
    Gives' (desugar ss) (List.Forall₂ (fun s s' => ∃ cons d, s' = termNotations cons d s) ss) := by
  rw [desugar_eq]
  refine Gives'.bind (gives_forIn (I := fun rest (st : Rewriting) => ∃ done sorts cons userIs names out,
    st = ([], sorts, cons, userIs, out, names) ∧ ss = done ++ rest ∧
      List.Forall₂ (fun s s' => ∃ cons d, s' = termNotations cons d s) done out.toList) ?_ ?_) fun st hst => ?_
  · exact ⟨[], _, _, _, _, _, rfl, rfl, .nil⟩
  · rintro s rest _ ⟨done, sorts, cons, userIs, names, out, rfl, rfl, hd⟩
    obtain ⟨h1, h2⟩ := h s (by simp)
    intro r hr
    obtain ⟨sorts', cons', userIs', names', c, d, rfl⟩ := round_ok h1 h2 r hr
    exact ⟨_, rfl, done ++ [s], _, _, _, _, _, rfl, by simp, by
      rw [Array.toList_push]
      exact List.rel_append hd (.cons ⟨c, d, rfl⟩ .nil)⟩
  · obtain ⟨done, _, _, _, _, out, rfl, rfl, hd⟩ := hst
    rw [List.append_nil]
    exact gives_pure hd

/-! ## The commands of a covered script -/

def heads : List String :=
  ["declare-const", "declare-fun", "declare-sort", "declare-datatype", "declare-datatypes", "set-logic", "set-option", "set-info", "assert", "check-sat",
    "exit", "get-model", "get-proof", "get-unsat-core"]

/-- A command of a covered script. -/
def Tame (x : Sexp) : Prop := (∃ seen seen', Covered seen x seen') ∨ okAfter x = true

theorem okFile_tame : ∀ {xs : List Sexp} {seen : List String}, okFile seen xs = true → ∀ x ∈ xs, Tame x
  | [], _, _, x, hx => by simp at hx
  | y :: ys, seen, h, x, hx => by
    unfold okFile at h
    split at h
    · contradiction
    · rename_i heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr (by decide)
      · exact .inr (List.all_eq_true.mp h x hx)
    · rename_i heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      split at h <;> try contradiction
      rename_i hc
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inl ⟨_, _, okCommand_ok hc⟩
      · exact okFile_tame h x hx

theorem tame_shape {x : Sexp} (h : Tame x) : ∃ c args, x = .expr (.atom c :: args) ∧ c ∈ heads ∧
    (c = "assert" → ∃ y, args = [y] ∧ clean y = true) := by
  rcases h with ⟨seen, seen', h⟩ | h
  · cases h with
    | option h => exact ⟨_, _, rfl, by rcases h with rfl | rfl <;> decide, by rcases h with rfl | rfl <;> simp⟩
    | assertion h1 h2 => exact ⟨_, _, rfl, by decide, fun _ => ⟨_, rfl, h2⟩⟩
    | _ => exact ⟨_, _, rfl, by decide, by simp⟩
  · unfold okAfter at h
    split at h <;> try contradiction
    refine ⟨_, _, rfl, ?_, ?_⟩
    · simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
    · rintro rfl
      exact absurd h (by decide)

theorem head_word {c : String} (h : c ∈ heads) : unquote c = c ∧ c ≠ "as" ∧
    c ∉ ["define-const", "define-fun", "define-sort"] ∧ ["and", "or", "+", "*"].contains c = false ∧
      c.startsWith "is-" = false := by
  simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨unquote_plain (by decide), by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem tame_notations {c : String} (h : c ∈ heads) (args : List Sexp) (cons : List String) (d : String → Bool) :
    termNotations cons d (ofSexp (.expr (.atom c :: args))) =
      .expr (.atom c :: (ofSexps args).map (termNotations cons d)) := by
  obtain ⟨h1, h2, -, -, h3⟩ := head_word h
  rw [ofSexp, ofSexps, ofSexp, notations_app cons d h2 h3, h1]

theorem tame_kept {x : Sexp} (h : Tame x) : (∀ cons d, Kept (termNotations cons d (ofSexp x))) ∧
    ∀ n ps body, ofSexp x ≠ .expr [.atom "define-sort", .atom n, .expr ps, body] := by
  obtain ⟨c, args, rfl, hc, ha⟩ := tame_shape h
  obtain ⟨-, -, hw, -⟩ := head_word hc
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
  obtain ⟨h1, h2, h3⟩ := hw
  have head : ∀ {w : String} {as bs : List Telos.Sexp}, c ≠ w →
      Telos.Sexp.expr (.atom c :: as) ≠ .expr (.atom w :: bs) := by
    intro w as bs hw he
    exact hw (Telos.Sexp.atom.inj (List.cons.inj (Telos.Sexp.expr.inj he)).1)
  refine ⟨fun cons d => ?_, fun n ps body => by rw [ofSexp, ofSexps, ofSexp]; exact head h3⟩
  rw [tame_notations hc]
  refine ⟨?_, ?_, ?_⟩
  · unfold constToFun
    split
    · rename_i heq; exact absurd heq (head h1)
    · rfl
  · unfold namesOf
    split
    · rename_i t heq
      by_cases hw : c = "assert"
      · obtain ⟨y, rfl, hy⟩ := ha hw
        rw [ofSexps, ofSexps, List.map_cons, List.map_nil] at heq
        rw [← (List.cons.inj (List.cons.inj (Telos.Sexp.expr.inj heq)).2).1]
        exact no_names cons d hy
      · exact absurd heq (head hw)
    · rename_i heq; exact absurd heq (head h2)
    · rfl
  · unfold stripDefinition
    split
    · rename_i heq; exact absurd heq (head h2)
    · rfl

/-- What Telos has for each command after its rewriting. -/
theorem desugar_tame {xs : List Sexp} (h : ∀ x ∈ xs, Tame x) : Gives' (desugar (ofSexps xs))
    (List.Forall₂ (fun x s => ∃ cons d, s = termNotations cons d (ofSexp x)) xs) := by
  intro ss hss
  have := desugar_ok (ss := ofSexps xs) (fun s hs => by
    rw [ofSexps_eq] at hs
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
    exact tame_kept (h x hx)) ss hss
  rw [ofSexps_eq] at this
  exact List.forall₂_map_left_iff.mp this

/-! ## The inputs of Telos's reader -/

theorem gives_else {x a b : Except String α} {P : α → Prop} (c : Bool) (hc : c = false)
    (hx : x = if c = true then a else b) (h : Gives' b P) : Gives' x P := by
  subst hc
  rw [hx]
  exact h

theorem gives_then {x a b : Except String α} {P : α → Prop} (c : Bool) (hc : c = true)
    (hx : x = if c = true then a else b) (h : Gives' a P) : Gives' x P := by
  subst hc
  rw [hx]
  exact h

/-- A value that is used under a name. -/
theorem gives_let {γ : Type} {v : γ} {f : γ → Except String α} {P : α → Prop} (h : ∀ y, y = v → Gives' (f y) P) :
    Gives' (have y := v; f y) P := h v rfl

open Lean Meta Elab Tactic in
/-- Give the first value of a computation a name, without looking into the rest. -/
elab "name_value" : tactic => withMainContext do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  let some x := type.getAppArgs[1]? | throwError "not about a computation"
  let .letE n t v b _ := x.headBeta.consumeMData | throwError "no value"
  let args := type.getAppArgs
  let e ← mkAppOptM ``gives_let #[some args[0]!, some t, some v, some (.lam n t b .default), some args[2]!]
  replaceMainGoal (← (← goal.apply e).mapM fun g => do g.replaceTargetDefEq (← Core.betaReduce (← g.getType)))

theorem unary_head {c : String} (h : ["and", "or", "+", "*"].contains c = false) (args : List Telos.Sexp) :
    unaryOps (.expr (.atom c :: args)) = .expr (.atom c :: args.map unaryOps) := by
  rw [unary_eq]
  split
  · rename_i heq
    obtain ⟨h1, rfl⟩ := List.cons.inj heq
    cases h1
    rw [h]
    rfl
  · rw [List.map_cons, unary_atom]

theorem conv_plain_expr {c : String} (h : c ∈ heads) (args : List Sexp) :
    conv (.expr (.atom c :: args)) = .expr (.atom c :: args.map conv) := by
  obtain ⟨h1, -, -, h4, -⟩ := head_word h
  rw [conv_expr (by rw [h1]; exact h4), h1]

theorem clean_command {c : String} (h : c ∈ heads) {args : List Sexp} (ha : clean.cleanAll args = true) :
    clean (.expr (.atom c :: args)) = true := by
  rw [clean, clean.cleanAll, ha]
  simp only [clean, clean.cleanHead, (head_word h).1, (head_word h).2.2.2.2]
  simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- What Telos has for a command when it collects the inputs. -/
theorem unary_command {c : String} (h : c ∈ heads) {args : List Sexp} (ha : clean.cleanAll args = true) (cons : List String) (d : String → Bool) :
    unaryOps (.expr (.atom c :: (ofSexps args).map (termNotations cons d))) = .expr (.atom c :: args.map conv) := by
  rw [← tame_notations h, unary_notations cons d (clean_command h ha), conv_plain_expr h]

theorem prepare_ok {text : String} {xs : List Sexp} (hr : Telos.readSexps text = .ok (ofSexps xs)) (h : ∀ x ∈ xs, Tame x) :
    Gives' (prepareScript text) fun p => p.inputs.toList = xs.flatMap inputOf ∧
      p.items.toList.map (·.1) = xs.flatMap kindOf := by
  unfold Telos.Frontend.prepareScript
  rw [show (Telos.Profile.time "frontend" (fun _ => "read s-expressions") fun _ => Telos.readSexps text) = .ok (ofSexps xs) from hr]
  refine Gives'.bind (P := (· = ofSexps xs)) (gives_ok rfl) fun ss hss => ?_
  subst hss
  refine Gives'.bind (desugar_tame h) fun ss hss => ?_
  refine Gives'.bind (gives_forIn (I := fun rest st => ∃ done todo, xs = done ++ todo ∧
    List.Forall₂ (fun x s => ∃ cons d, s = termNotations cons d (ofSexp x)) todo rest ∧
    st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.toList = done.flatMap inputOf ∧
    st.2.2.2.1.toList.map (·.1) = done.flatMap kindOf) ?_ ?_) fun st hst => ?_
  · exact ⟨[], xs, rfl, hss, rfl, rfl⟩
  · rintro s rest st ⟨done, todo, rfl, hf, h1, h2⟩
    obtain _ | @⟨x, _, todo, _, ⟨cons, d, rfl⟩, hf⟩ := hf
    have hx := h x (by simp)
    -- It is enough to say what the command adds.
    refine Gives'.mono (P := fun r => ∃ st', r = .yield st' ∧
      st'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.toList = st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.toList ++ inputOf x ∧
      st'.2.2.2.1.toList.map (·.1) = st.2.2.2.1.toList.map (·.1) ++ kindOf x) ?_ ?_
    · rcases hx with ⟨seen, seen', hx⟩ | hx
      · cases hx with
        | const h1 h2 h3 =>
          rename_i a x y
          have hu := unary_command (c := "declare-const") (by decide) (args := [.atom a, y])
            (by rw [clean.cleanAll, clean.cleanAll, clean.cleanAll, h3, clean]; rfl) cons d
          rw [tame_notations (by decide), conv_command _ (by simp [declaring])]
          rw [List.map_cons, List.map_cons, List.map_nil, conv] at hu ⊢
          rw [hu]
          refine Gives'.bind gives_any fun symbols _ => ?_
          exact gives_ok ⟨_, rfl, Array.toList_push, by simp [kindOf]⟩
        | func h1 h2 h3 h4 h5 h6 =>
          rename_i a x ys y
          have hu := unary_command (c := "declare-fun") (by decide) (args := [.atom a, .expr ys, y])
            (by rw [clean.cleanAll, clean.cleanAll, clean.cleanAll, clean.cleanAll, h4, h5, clean]; rfl) cons d
          rw [tame_notations (by decide), conv_command _ (by simp [declaring])]
          rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, conv, h6] at hu ⊢
          rw [hu]
          refine Gives'.bind gives_any fun symbols _ => ?_
          exact gives_ok ⟨_, rfl, Array.toList_push, by simp [kindOf]⟩
        | sort h1 h2 =>
          rename_i a x
          have hu := unary_command (c := "declare-sort") (by decide) (args := [.atom a, .atom "0"])
            (by rw [clean.cleanAll, clean.cleanAll, clean.cleanAll, clean, clean]; rfl) cons d
          rw [tame_notations (by decide), conv_command _ (by simp [declaring])]
          rw [List.map_cons, List.map_cons, List.map_nil, conv, conv] at hu ⊢
          rw [hu]
          refine Gives'.bind gives_any fun symbols _ => ?_
          exact gives_ok ⟨_, rfl, Array.toList_push, by simp [kindOf]⟩
        | datatype hB h1 h2 h3 =>
          rename_i a cs cs'
          have hu := unary_command (c := "declare-datatype") (by decide) (args := [.atom a, .expr cs])
            (by rw [clean.cleanAll, clean.cleanAll, clean.cleanAll, h3, clean]; rfl) cons d
          rw [tame_notations (by decide), conv_command _ (by simp [declaring])]
          rw [List.map_cons, List.map_cons, List.map_nil, conv] at hu ⊢
          rw [hu]
          refine Gives'.bind gives_any fun symbols _ => ?_
          refine Gives'.bind gives_any fun names _ => ?_
          exact gives_ok ⟨_, rfl, Array.toList_push, by simp [kindOf]⟩
        | datatypes hB h1 h2 h3 h4 h5 =>
          rename_i ds bodies B
          have hu := unary_command (c := "declare-datatypes") (by decide) (args := [.expr ds, .expr bodies])
            (by rw [clean.cleanAll, clean.cleanAll, clean.cleanAll, h4, h5]; rfl) cons d
          rw [tame_notations (by decide), conv_command _ (by simp [declaring])]
          rw [List.map_cons, List.map_cons, List.map_nil, h2, h3] at hu ⊢
          rw [hu]
          refine Gives'.bind gives_any fun symbols _ => ?_
          refine gives_else (((telosNames B).map fun x => Telos.Sexp.expr [.atom x, .atom "0"]).length !=
            ((B.map toTelos).map bodySexp).length) (by simp) rfl ?_
          refine Gives'.bind gives_any fun names _ => ?_
          exact gives_ok ⟨_, rfl, Array.toList_push, by simp [kindOf]⟩
        | logic h1 =>
          rename_i l
          have hu := unary_command (c := "set-logic") (by decide) (args := [.atom l])
            (by rw [clean.cleanAll, clean.cleanAll, clean]; rfl) cons d
          rw [tame_notations (by decide), conv_command _ (by simp [declaring])]
          rw [List.map_cons, List.map_nil, conv] at hu ⊢
          rw [hu]
          refine Gives'.bind gives_any fun symbols _ => ?_
          exact gives_ok ⟨_, rfl, Array.toList_push, by simp [kindOf]⟩
        | assertion h1 h2 =>
          rename_i y
          have hu := unary_command (c := "assert") (by decide) (args := [y])
            (by rw [clean.cleanAll, clean.cleanAll, h2]; rfl) cons d
          rw [tame_notations (by decide)]
          rw [List.map_cons, List.map_nil] at hu
          rw [hu]
          refine Gives'.bind gives_any fun symbols _ => ?_
          rcases Bool.eq_false_or_eq_true st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with hc | hc
          · exact gives_then _ hc rfl gives_error
          · refine gives_else _ hc rfl ?_
            exact gives_ok ⟨_, rfl, Array.toList_push, by simp [kindOf]⟩
        | option h1 =>
          rename_i c args
          have hc : c ∈ heads := by rcases h1 with rfl | rfl <;> decide
          obtain ⟨h2, h3⟩ := option_nothing args h1
          rw [tame_notations hc, h2, h3, List.append_nil, List.append_nil]
          rw [unary_head (head_word hc).2.2.2.1]
          generalize (ofSexps args).map (termNotations cons d) = args'
          refine Gives'.bind gives_any fun symbols _ => ?_
          rcases h1 with rfl | rfl
          · name_value; intro symbols' _
            name_value; intro placed _
            name_value; intro k1 e1
            have h1 : ∀ u m n, Gives' (k1 u m n) fun r => ∃ st', r = .yield st' ∧
                st'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.toList = st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.toList ∧
                st'.2.2.2.1.toList.map (·.1) = st.2.2.2.1.toList.map (·.1) := by
              intro u m n
              subst e1
              name_value; intro s hs
              name_value; intro k2 e2
              have h2 : ∀ u m n o, Gives' (k2 u m n o) fun r => ∃ st', r = .yield st' ∧
                  st'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.toList = st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.toList ∧
                  st'.2.2.2.1.toList.map (·.1) = st.2.2.2.1.toList.map (·.1) := by
                intro u m n o
                subst e2
                name_value; intro k3 e3
                have h3 : ∀ u m, Gives' (k3 u m) fun r => ∃ st', r = .yield st' ∧
                    st'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.toList = st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.toList ∧
                    st'.2.2.2.1.toList.map (·.1) = st.2.2.2.1.toList.map (·.1) := by
                  intro u m
                  subst e3 hs
                  exact gives_ok ⟨_, rfl, rfl, rfl⟩
                clear hs e3
                split
                · split
                  · exact h3 _ _
                  · exact h3 _ _
                · exact h3 _ _
              clear hs e2
              split <;> exact h2 _ _ _ _
            clear e1
            split
            · exact h1 _ _ _
            · split <;> exact h1 _ _ _
            · exact h1 _ _ _
          · exact gives_ok ⟨_, rfl, rfl, rfl⟩
      · unfold okAfter at hx
        split at hx <;> try contradiction
        rename_i c
        simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
        have hc : c ∈ heads := by rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
        rw [tame_notations hc]
        rw [unary_head (head_word hc).2.2.2.1]
        refine Gives'.bind gives_any fun symbols _ => ?_
        rcases hx with rfl | rfl | rfl | rfl | rfl <;>
          exact gives_ok ⟨_, rfl, by simp [inputOf, declaring], by simp [kindOf]⟩
    · rintro r ⟨st', rfl, h3, h4⟩
      refine ⟨st', rfl, done ++ [x], todo, by simp, hf, ?_, ?_⟩
      · rw [h3, h1, List.flatMap_append]; simp
      · rw [h4, h2, List.flatMap_append]; simp
  · obtain ⟨done, todo, rfl, hf, h1, h2⟩ := hst
    cases hf
    refine Gives'.bind gives_any fun symbols _ => gives_pure ?_
    rw [List.append_nil]
    exact ⟨h1, h2⟩

/-! ## The assertions of the script -/

open Telos.Frontend (Prepared Script ItemKind Assertion) in
/-- What Telos keeps of an item that is an assertion. -/
def assertedNodes : List ItemKind → List (Except String Node) → List (Except String Node)
  | .assert :: ks, r :: rs => r :: assertedNodes ks rs
  | _ :: ks, _ :: rs => assertedNodes ks rs
  | _, _ => []

theorem right_asserted {ks : List Telos.Frontend.ItemKind} {rs : List (Except String Node)} {ts : List SmtTerm}
    (h : Right ks rs ts) : ks.length = rs.length ∧
      List.Forall₂ (fun r t => ∀ n, r = .ok n → ∃ q : Read, q.term = t ∧ Shows n q) (assertedNodes ks rs) ts := by
  induction h with
  | nil => exact ⟨rfl, .nil⟩
  | decl _ ih => exact ⟨by simp [ih.1], ih.2⟩
  | assertion h _ ih => exact ⟨by simp [ih.1], .cons (fun n hn => ⟨_, rfl, h n hn⟩) ih.2⟩

def isAssert : Telos.Frontend.ItemKind → Bool
  | .assert => true
  | _ => false

theorem nodes_cons (k ks r rs) : assertedNodes (k :: ks) (r :: rs) =
    if isAssert k then r :: assertedNodes ks rs else assertedNodes ks rs := by
  cases k <;> rfl

/-- A loop that collects the assertions among its items, last first. -/
theorem collects {σ : Type} {reads : Array (Except String Node)} {lost : Except String Node}
    {f : (Telos.Frontend.ItemKind × String) × Nat → σ → Id (ForInStep σ)} {nodes : σ → List (Except String Node)}
    (hf : ∀ x s, ∃ s', f x s = pure (.yield s') ∧
      nodes s' = if isAssert x.1.1 then reads[x.2]?.getD lost :: nodes s else nodes s) :
    ∀ (items : List (Telos.Frontend.ItemKind × String)) (k : Nat) (s : σ), items.length + k = reads.size →
      (nodes (forIn (m := Id) (items.zipIdx k) s f).run).reverse =
        (nodes s).reverse ++ assertedNodes (items.map (·.1)) (reads.toList.drop k)
  | [], k, s, _ => by simp [assertedNodes]
  | x :: items, k, s, hk => by
    have hlt : k < reads.size := by simp at hk; omega
    obtain ⟨s', h1, h2⟩ := hf (x, k) s
    rw [List.zipIdx_cons, List.forIn_cons, h1, pure_bind]
    refine (collects (reads := reads) hf items (k + 1) s' (by simp at hk; omega)).trans ?_
    rw [h2, List.map_cons, List.drop_eq_getElem_cons (i := k) (by simpa using hlt), nodes_cons]
    dsimp only
    split <;> simp [hlt]

theorem build_nodes (p : Telos.Frontend.Prepared) (reads : Array (Except String Node)) (st : Telos.Frontend.Elab.State)
    (hl : p.items.size = reads.size) :
    (p.build reads st).assertions.map (·.node) = assertedNodes (p.items.toList.map (·.1)) reads.toList := by
  unfold Telos.Frontend.Prepared.build
  change List.map _ (List.reverse _) = _
  rw [List.map_reverse]
  refine Eq.trans (collects (reads := reads) (lost := .error "internal error: a lost item")
    (nodes := fun st : Nat × List Telos.Frontend.Query × List Telos.Frontend.Assertion × Std.HashMap Nat Telos.Frontend.Query ×
      List (String × Node) => st.2.2.1.map (·.node)) ?_ p.items.toList 0 (0, [], [], {}, []) (by simpa using hl)) (by simp)
  rintro ⟨⟨k, src⟩, i⟩ s
  cases k with
  | decl =>
    dsimp only
    split <;> exact ⟨_, rfl, rfl⟩
  | _ => exact ⟨_, rfl, rfl⟩

/-- The nodes that Telos solves are those it read. -/
theorem input_nodes {sc : Script} {ns : List Node} (h : inputAssertions sc = .ok ns) :
    sc.assertions.map (·.node) = ns.map .ok ∧ ∀ n ∈ ns, ∃ T, n.checkedType = some T := by
  unfold Telos.Frontend.inputAssertions at h
  obtain ⟨as, h1, h2⟩ := bind_ok h
  split at h2
  · rename_i hc
    cases h2
    constructor
    · clear h hc
      generalize sc.assertions = xs at h1
      induction xs generalizing ns with
      | nil => cases h1; rfl
      | cons x xs ih =>
        rw [List.mapM_cons] at h1
        obtain ⟨n, hn, h1⟩ := bind_ok h1
        obtain ⟨ns', hs, h1⟩ := bind_ok h1
        cases h1
        rw [List.map_cons, List.map_cons, ih hs]
        split at hn
        · rename_i heq
          split at hn
          · cases hn
            rw [heq]
          · cases hn
        · cases hn
    · intro n hn
      rw [Telos.Node.allCheckedBool_eq] at hc
      have := List.all_eq_true.mp hc n hn
      exact ⟨_, by simpa [Telos.Node.checkedBool] using this⟩
  · cases h2

/-! ## The theorem -/

/-- What there is before the first command. -/
def nothing : Env := ⟨{}, 0, false, 0, Cached []⟩

theorem good_nothing : Good nothing { cvc5Output := false } where
  globals := rfl
  commands := rfl
  real := rfl
  input := rfl
  sorts := rfl
  interned n m h := by simp at h
  bvars k n h := by simp at h

theorem no_entries (n : Nat) (k : String) : entries nothing.globals n k = [] := rfl

theorem no_meanings (k : String) : meanings nothing {} k = [] := rfl

theorem top_nothing : Top nothing false [] 0 [] [] where
  inside := {
    sorts := {
      sorts := fun x _ => rfl
      bool := ⟨rfl, rfl⟩ }
    items := fun x _ e he => by rw [no_meanings] at he; simp at he
    names := fun k h => absurd (no_meanings k) h
    operators := fun x _ h => absurd rfl h
    testers := fun x _ i h => by cases h
    terms := fun k e h => by cases h
    binders := fun v h => by simp at h
    vars := fun v h => by simp at h
    cached := fun _ _ => Iff.rfl
    words := fun w _ => no_meanings w }
  real := rfl
  count := rfl
  once := fun k ds h => by cases h
  sorts := fun x h => absurd rfl h
  symbols := fun x _ h => absurd rfl h
  names := fun x h => by simp at h
  closed := fun x s h => by cases h

theorem shown_terms : ∀ {ns : List Node} {ts : List SmtTerm},
    List.Forall₂ (fun r t => ∀ n, r = .ok n → ∃ q : Read, q.term = t ∧ Shows n q)
      (ns.map (Except.ok (ε := String))) ts →
    (∀ n ∈ ns, ∃ T, n.checkedType = some T) → ns.map TelosTheories.termOf = ts
  | [], _, h, _ => by cases h; rfl
  | n :: ns, _, h, ht => by
    rw [List.map_cons] at h
    cases h with
    | cons h1 h2 =>
      obtain ⟨q, rfl, hq⟩ := h1 n rfl
      obtain ⟨T, hT⟩ := ht n List.mem_cons_self
      rw [List.map_cons, shown_terms h2 fun m hm => ht m (List.mem_cons_of_mem _ hm)]
      congr 1
      exact (hq T hT).1.term

/-- **Telos reads the right problem.** If Noesis reads a text, the text is of the kind that `okFile` accepts,
and Telos reads it too, then the terms that Telos solves are the assertions of the problem. -/
theorem readScript_terms {text : String} {p : LogosTheories.Problem} {sc : Script} {ns : List Node}
    (hp : readProblem TelosTheories.naming text = some p)
    (hc : ∀ xs, Lexer.readText .problem text = some xs → okFile [] xs = true)
    (h : Telos.Frontend.readScript text = .ok sc) (hn : inputAssertions sc = .ok ns) :
    ns.map TelosTheories.termOf = p.assertions := by
  simp only [readProblem, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
  obtain ⟨xs, hxs, cs, hcs, cs', he, p', hp, h'⟩ := hp
  split at h'
  · obtain rfl := Option.some.inj h'
    have hread : ReadsFrom TelosTheories.naming false [] 0 0 [] cs p' := by
      refine ⟨cs', ?_, hp⟩
      unfold SmtLib.Syntax.resolve SmtLib.Syntax.expandSorts at he
      split at he
      · split at he
        · exact .inl he
        · contradiction
      · rename_i hb
        exact .inr ⟨rfl, by simpa using hb, (Option.some.inj he).symm⟩
    have hok := hc xs hxs
    unfold Telos.Frontend.readScript at h
    obtain ⟨q, hq, h⟩ := bind_ok h
    obtain ⟨hi, hk⟩ := prepare_ok (TelosLexer.readSexps_ok (Lexer.readText_iff.mp hxs)) (okFile_tame hok) q hq
    have hr := reads_inputs hok hcs hread top_nothing #[] _ good_nothing
    rw [← hi, ← readInputs_eq] at hr
    split at h
    · rename_i reads st hrun
      -- (the terms are as many as the items, or Telos refuses the script)
      replace h : (if reads.size != q.items.size then
          throw "internal error: the terms read are not those of the script" else pure (q.build reads st) :
            Except String Script) = .ok sc := h
      split at h
      · cases h
      change Telos.Frontend.Elab.readInputs q.inputs { cvc5Output := false } = _ at hrun
      rw [hrun] at hr
      obtain ⟨E', -, rs, h1, h2⟩ := hr
      cases h
      obtain rfl : rs = reads.toList := h1.symm
      obtain ⟨hlen, hall⟩ := right_asserted h2
      obtain ⟨h3, h4⟩ := input_nodes hn
      rw [build_nodes _ _ _ (by rw [← hk] at hlen; simpa using hlen), hk] at h3
      rw [h3] at hall
      exact shown_terms hall h4
    · cases h
  · contradiction

end Noesis.TelosScript
