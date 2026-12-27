import TelosInputs
import TelosLexer
import TelosSortDefinitions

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
open DatatypeSyntax TelosBinds TelosFields TelosSorts TelosBlockCommands TelosDefinitions

attribute [local instance] TelosTheories.style
open Telos.Frontend (termNotations unaryOps namedTerms desugar prepareScript Script inputAssertions)
open LogosTheories (readProblem)
open TelosLexer (ofSexp ofSexps ofSexps_eq)
open SortDefinitions (Defs inlineFile inlineCommand inlineSort reads_inline)
open TelosSortDefinitions (Named macrosOf okText okAtom_ok sort_expand command_expand check_expand check_inline)

/-! ## What Telos makes of a term before it reads it -/

/-- What Telos rewrites in a term does not occur here. -/
def still : Sexp → Bool
  | .atom a => unquote a == a && a != "as" && !a.startsWith "is-"
  | .expr xs => stillAll xs
where
  stillAll : List Sexp → Bool
    | [] => true
    | x :: xs => still x && stillAll xs

/-- `(! t …)` occurs only as the body of a quantifier, `(as f S)` only for the names `fs`, `(is-C t)` not at all, and
what is not a name does not become one. Telos rewrites the first three elsewhere before it reads a term. -/
def clean (fs : List String) : Sexp → Bool
  | .atom _ => true
  | .expr xs => (cleanHead xs && cleanAll xs) || cleanNotes xs
where
  cleanHead : List Sexp → Bool
    | [] => true
    | .atom h :: ys => (h == "as" && ascribed ys) || (unquote h != "as" && unquote h != "!" && !h.startsWith "is-")
    | .expr ys :: _ => match conv (.expr ys) with | .atom _ => false | _ => true
  ascribed : List Sexp → Bool
    | [.atom f, y] => fs.contains (unquote f) && f != "true" && f != "false" && still y
    | _ => false
  cleanNotes : List Sexp → Bool
    | [.atom q, .expr (.expr v :: vs), .expr (.atom "!" :: t :: as)] =>
      (q == "forall" || q == "exists") && clean fs (.expr (.expr v :: vs)) && clean fs t && cleanAll as
    | _ => false
  cleanAll : List Sexp → Bool
    | [] => true
    | x :: xs => clean fs x && cleanAll xs

/-- The same for a command. Telos does not read what is in `set-info` and `set-option`. -/
def cleanCommand (fs : List String) : Sexp → Bool
  | .expr (.atom c :: args) => ["set-info", "set-option"].contains c || clean.cleanAll fs args
  | _ => false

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

theorem notations_atom (cons : List String) (d : String → Bool) (a : String) :
    termNotations cons d (.atom a) = .atom (unquote a) := by rw [termNotations]

mutual

theorem still_notations (cons : List String) (d : String → Bool) : ∀ {x : Sexp}, still x = true →
    termNotations cons d (ofSexp x) = ofSexp x
  | .atom a, h => by
    simp only [still, Bool.and_eq_true, beq_iff_eq] at h
    rw [ofSexp, notations_atom, h.1.1]
  | .expr xs, h => by
    rw [still] at h
    have ih := still_all cons d h
    rcases xs with _ | ⟨a | ys, xs⟩
    · rw [ofSexp, ofSexps, notations_list cons d (by simp)]
      rfl
    · simp only [still.stillAll, still, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at h
      rw [ofSexps, List.map_cons] at ih
      rw [ofSexp, ofSexps, ofSexp, notations_app cons d h.1.1.2 h.1.2, h.1.1.1, (List.cons.inj ih).2]
    · rw [ofSexp, notations_list cons d (by intro a args; rw [ofSexps, ofSexp]; simp), ih]

theorem still_all (cons : List String) (d : String → Bool) : ∀ {xs : List Sexp}, still.stillAll xs = true →
    (ofSexps xs).map (termNotations cons d) = ofSexps xs
  | [], _ => rfl
  | x :: xs, h => by
    rw [still.stillAll, Bool.and_eq_true] at h
    rw [ofSexps, List.map_cons, still_notations cons d h.1, still_all cons d h.2]

end

/-- For Telos, `d` has the constants that are declared once. The names `fs`, which have `(as f S)`, are not among them. -/
def Unnamed (fs : List String) (d : String → Bool) : Prop := ∀ f ∈ fs, d f = false

variable {fs : List String} {d : String → Bool}

theorem ascribed_ok {ys : List Sexp} (h : clean.ascribed fs ys = true) : ∃ f y, ys = [.atom f, y] ∧ unquote f ∈ fs ∧
    (f == "true") = false ∧ (f == "false") = false ∧ still y = true := by
  unfold clean.ascribed at h
  split at h
  · simp only [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne] at h
    exact ⟨_, _, rfl, h.1.1.1, beq_eq_false_iff_ne.mpr h.1.1.2, beq_eq_false_iff_ne.mpr h.1.2, h.2⟩
  · contradiction

/-- Telos rewrites only the name in `(as f S)`. -/
theorem notations_as (cons : List String) (hd : Unnamed fs d) {f : String} {y : Sexp} (hf : unquote f ∈ fs)
    (h1 : (f == "true") = false) (h2 : (f == "false") = false) (hy : still y = true) :
    termNotations cons d (ofSexp (.expr [.atom "as", .atom f, y])) = .expr [.atom "as", .atom (unquote f), ofSexp y] ∧
      termNotations cons d (ofSexp y) = ofSexp y := by
  refine ⟨?_, still_notations cons d hy⟩
  rw [ofSexp, ofSexps, ofSexps, ofSexps, ofSexps, ofSexp, ofSexp]
  by_cases hb : ofSexp y = .atom "Bool"
  · rw [hb, termNotations, hd _ hf, h1, h2]
    simp
  · rw [termNotations, hd _ hf]
    · simp
    · exact hb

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

/-- A quantifier whose body has annotations. Telos keeps them. -/
theorem notes_ok {xs : List Sexp} (h : clean.cleanNotes fs xs = true) : ∃ q v vs t as,
    xs = [.atom q, .expr (.expr v :: vs), .expr (.atom "!" :: t :: as)] ∧ (q = "forall" ∨ q = "exists") ∧
      clean fs (.expr (.expr v :: vs)) = true ∧ clean fs t = true ∧ clean.cleanAll fs as = true := by
  unfold clean.cleanNotes at h
  split at h
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    exact ⟨_, _, _, _, _, rfl, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · contradiction

theorem quantifier_word {q : String} (hq : q = "forall" ∨ q = "exists") :
    unquote q = q ∧ q ≠ "as" ∧ q.startsWith "is-" = false ∧ ["and", "or", "+", "*"].contains q = false := by
  rcases hq with rfl | rfl <;> exact ⟨unquote_plain (by decide), by decide, by decide +kernel, by decide +kernel⟩

theorem notations_notes (cons : List String) (d : String → Bool) {q : String} {v vs as : List Sexp} {t : Sexp}
    (hq : q = "forall" ∨ q = "exists") :
    termNotations cons d (ofSexp (.expr [.atom q, .expr (.expr v :: vs), .expr (.atom "!" :: t :: as)])) =
      .expr [.atom q, termNotations cons d (ofSexp (.expr (.expr v :: vs))),
        .expr (.atom "!" :: termNotations cons d (ofSexp t) :: (ofSexps as).map (termNotations cons d))] := by
  obtain ⟨h1, h2, h3, -⟩ := quantifier_word hq
  have h4 : termNotations cons d (ofSexp (.expr (.atom "!" :: t :: as))) =
      .expr (.atom "!" :: termNotations cons d (ofSexp t) :: (ofSexps as).map (termNotations cons d)) := by
    rw [ofSexp, ofSexps, ofSexps, ofSexp, notations_app cons d (by decide) (by decide +kernel), unquote_plain (by decide), List.map_cons]
  rw [ofSexp, ofSexps, ofSexps, ofSexps, ofSexps, ofSexp, notations_app cons d h2 h3, h1, List.map_cons, List.map_cons, List.map_nil, h4]

/-- The variables of a quantifier stay a list. -/
theorem notations_vars (cons : List String) (d : String → Bool) (v vs : List Sexp) :
    termNotations cons d (ofSexp (.expr (.expr v :: vs))) = .expr ((ofSexps (.expr v :: vs)).map (termNotations cons d)) := by
  rw [ofSexp, notations_list cons d (by intro a args; rw [ofSexps, ofSexp]; simp)]

mutual

theorem unary_notations (cons : List String) (hd : Unnamed fs d) : ∀ {x : Sexp}, clean fs x = true →
    unaryOps (termNotations cons d (ofSexp x)) = conv x
  | .atom a, _ => by rw [ofSexp, termNotations, unaryOps, conv] <;> simp
  | .expr xs, h => by
    rw [clean, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    swap
    · obtain ⟨q, v, vs, t, as, rfl, hq, h1, h2, h3⟩ := notes_ok h
      obtain ⟨h4, -, -, h5⟩ := quantifier_word hq
      have ih1 := unary_notations cons hd h1
      have ih2 := unary_notations cons hd h2
      have ih3 := unary_all cons hd h3
      rw [notations_notes cons d hq, conv_expr (by rw [h4]; exact h5), h4, List.map_cons, List.map_cons, List.map_nil, conv_note, unary_eq]
      simp only [List.map_cons, List.map_nil, unary_atom, ih1]
      rw [unary_eq]
      have h6 : ["and", "or", "+", "*"].contains "!" = false := by decide +kernel
      rcases as with _ | ⟨a, as⟩
      · simp only [ofSexps, List.map_nil, h6, Bool.false_eq_true, ite_false, ih2]
      · rw [← convs_eq, ← ih3]
        simp only [ofSexps, List.map_cons, unary_atom, ih2, List.map_map]
        rfl
    have ih := unary_all cons hd h.2
    have h1 := h.1
    unfold clean.cleanHead at h1
    split at h1
    · rw [ofSexp, ofSexps, notations_list cons d (by simp), unary_eq]
      rfl
    · -- The head is a name.
      rename_i a ys
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', beq_iff_eq] at h1
      rcases h1 with ⟨rfl, h1⟩ | h1
      · obtain ⟨f, y, rfl, hf, hf1, hf2, hy⟩ := ascribed_ok h1
        obtain ⟨h2, h3⟩ := notations_as cons hd hf hf1 hf2 hy
        simp only [ofSexps, List.map_cons, List.map_nil, convs, h3, List.cons.injEq, and_true] at ih
        rw [h2, unary_eq, conv, convs, convs, convs, convs, conv, conv, show unquote "as" = "as" from unquote_plain (by decide)]
        simp only [List.map_cons, List.map_nil, unary_atom, ih.2.2]
        rfl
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

theorem unary_all (cons : List String) (hd : Unnamed fs d) : ∀ {xs : List Sexp}, clean.cleanAll fs xs = true →
    (ofSexps xs).map (fun x => unaryOps (termNotations cons d x)) = convs xs
  | [], _ => rfl
  | x :: xs, h => by
    rw [clean.cleanAll, Bool.and_eq_true] at h
    rw [ofSexps, List.map_cons, unary_notations cons hd h.1, unary_all cons hd h.2, convs]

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

theorem no_names (cons : List String) (hd : Unnamed fs d) : ∀ {x : Sexp}, clean fs x = true → namedTerms (termNotations cons d (ofSexp x)) = []
  | .atom a, _ => by rw [ofSexp, termNotations, namedTerms] <;> simp
  | .expr xs, h => by
    rw [clean, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    swap
    · obtain ⟨q, v, vs, t, as, rfl, hq, -⟩ := notes_ok h
      rw [notations_notes cons d hq, namedTerms]
      · rcases hq with rfl | rfl <;> rfl
      · rintro t' n he
        rcases hq with rfl | rfl <;> simp at he
    have ih := no_names_all cons hd h.2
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
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', beq_iff_eq] at h1
      rcases h1 with ⟨rfl, h1⟩ | h1
      · obtain ⟨f, y, rfl, hf, hf1, hf2, hy⟩ := ascribed_ok h1
        obtain ⟨h2, h3⟩ := notations_as cons hd hf hf1 hf2 hy
        have h4 := hall _ (List.mem_map_of_mem (f := termNotations cons d) (a := ofSexp y) (by simp [ofSexps]))
        rw [h3] at h4
        rw [h2]
        refine named_eq (by simp) fun x hx => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · rw [namedTerms] <;> simp
        · rw [namedTerms] <;> simp
        · exact h4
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
      have hz := unary_notations cons hd (x := .expr zs) (by
        have := h.2
        rw [clean.cleanAll, Bool.and_eq_true] at this
        exact this.1)
      rw [(List.cons.inj he).1, unary_atom] at hz
      exact hne _ hz.symm

theorem no_names_all (cons : List String) (hd : Unnamed fs d) : ∀ {xs : List Sexp}, clean.cleanAll fs xs = true →
    ∀ x ∈ ofSexps xs, namedTerms (termNotations cons d x) = []
  | [], _, x, hx => by simp [ofSexps] at hx
  | y :: ys, h, x, hx => by
    rw [clean.cleanAll, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact no_names cons hd h.1
    · exact no_names_all cons hd h.2 x hx

end

/-- `x` has no annotation at its start. -/
def Bare (x : Telos.Sexp) : Prop := ∀ t as, x ≠ .expr (.atom "!" :: t :: as)

theorem strip_eq {xs : List Telos.Sexp} (h : Bare (.expr xs)) (hb : ∀ x ∈ xs, Bare x)
    (hx : ∀ x ∈ xs, Telos.Frontend.stripAttrs x = x) : Telos.Frontend.stripAttrs (.expr xs) = .expr xs := by
  rw [Telos.Frontend.stripAttrs]
  · congr 1
    refine (List.attach_map_val (f := Telos.Frontend.stripAttrs)).trans ?_
    exact (List.map_congr_left hx).trans (List.map_id _)
  · rintro q vs t as rfl
    exact hb _ (by simp) t as rfl
  · rintro t as rfl
    exact h t as rfl

mutual

/-- Telos finds no annotations to remove. -/
theorem no_attrs (cons : List String) (hd : Unnamed fs d) : ∀ {x : Sexp}, clean fs x = true →
    Telos.Frontend.stripAttrs (termNotations cons d (ofSexp x)) = termNotations cons d (ofSexp x) ∧
      Bare (termNotations cons d (ofSexp x))
  | .atom a, _ => by
    rw [ofSexp, termNotations]
    exact ⟨by rw [Telos.Frontend.stripAttrs] <;> simp, fun _ _ h => by cases h⟩
  | .expr xs, h => by
    rw [clean, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    swap
    · obtain ⟨q, v, vs, t, as, rfl, hq, -, h2, -⟩ := notes_ok h
      rw [notations_notes cons d hq, notations_vars, Telos.Frontend.stripAttrs, (no_attrs cons hd h2).1]
      rcases hq with rfl | rfl <;> exact ⟨rfl, fun _ _ he => by simp at he⟩
    have ih := no_attrs_all cons hd h.2
    have h1 := h.1
    have hall : ∀ x ∈ (ofSexps xs).map (termNotations cons d), Telos.Frontend.stripAttrs x = x ∧ Bare x := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ih y hy
    unfold clean.cleanHead at h1
    split at h1
    · rw [ofSexp, ofSexps, notations_list cons d (by simp)]
      have : Bare (.expr (List.map (termNotations cons d) [])) := fun _ _ h => by cases h
      exact ⟨strip_eq this (by simp) (by simp), this⟩
    · rename_i a ys
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', beq_iff_eq] at h1
      rcases h1 with ⟨rfl, h1⟩ | h1
      · obtain ⟨f, y, rfl, hf, hf1, hf2, hy⟩ := ascribed_ok h1
        obtain ⟨h2, h3⟩ := notations_as cons hd hf hf1 hf2 hy
        have h4 := hall _ (List.mem_map_of_mem (f := termNotations cons d) (a := ofSexp y) (by simp [ofSexps]))
        rw [h3] at h4
        rw [h2]
        have atom : ∀ a, Telos.Frontend.stripAttrs (.atom a) = .atom a ∧ Bare (.atom a) := fun a =>
          ⟨by rw [Telos.Frontend.stripAttrs] <;> simp, fun _ _ h => by cases h⟩
        have hall' : ∀ x ∈ [Telos.Sexp.atom "as", .atom (unquote f), ofSexp y], Telos.Frontend.stripAttrs x = x ∧ Bare x := by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact atom _
          · exact atom _
          · exact h4
        have hbare : Bare (.expr [.atom "as", .atom (unquote f), ofSexp y]) := fun t as he => by simp at he
        exact ⟨strip_eq hbare (fun x hx => (hall' x hx).2) fun x hx => (hall' x hx).1, hbare⟩
      have ha : a ≠ "as" := by
        rintro rfl
        exact h1.1.1 (unquote_plain (by decide))
      rw [ofSexps, ofSexp] at hall
      rw [ofSexp, ofSexps, ofSexp, notations_app cons d ha h1.2]
      have hbare : Bare (.expr (.atom (unquote a) :: (ofSexps ys).map (termNotations cons d))) := fun t as he =>
        h1.1.2 (Telos.Sexp.atom.inj (List.cons.inj (Telos.Sexp.expr.inj he)).1)
      have hall' : ∀ x ∈ Telos.Sexp.atom (unquote a) :: (ofSexps ys).map (termNotations cons d),
          Telos.Frontend.stripAttrs x = x ∧ Bare x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨by rw [Telos.Frontend.stripAttrs] <;> simp, fun _ _ h => by cases h⟩
        · exact hall x (List.mem_cons_of_mem _ hx)
      exact ⟨strip_eq hbare (fun x hx => (hall' x hx).2) fun x hx => (hall' x hx).1, hbare⟩
    · rename_i zs ys
      rw [ofSexp, notations_list cons d (by intro a args; rw [ofSexps, ofSexp]; simp)]
      split at h1 <;> try contradiction
      rename_i hne
      have hbare : Bare (.expr ((ofSexps (.expr zs :: ys)).map (termNotations cons d))) := by
        intro t as he
        rw [ofSexps, List.map_cons] at he
        have hz := unary_notations cons hd (x := .expr zs) (by
          have := h.2
          rw [clean.cleanAll, Bool.and_eq_true] at this
          exact this.1)
        rw [(List.cons.inj (Telos.Sexp.expr.inj he)).1, unary_atom] at hz
        exact hne _ hz.symm
      exact ⟨strip_eq hbare (fun x hx => (hall x hx).2) fun x hx => (hall x hx).1, hbare⟩

theorem no_attrs_all (cons : List String) (hd : Unnamed fs d) : ∀ {xs : List Sexp}, clean.cleanAll fs xs = true →
    ∀ x ∈ ofSexps xs, Telos.Frontend.stripAttrs (termNotations cons d x) = termNotations cons d x ∧
      Bare (termNotations cons d x)
  | [], _, x, hx => by simp [ofSexps] at hx
  | y :: ys, h, x, hx => by
    rw [clean.cleanAll, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact no_attrs cons hd h.1
    · exact no_attrs_all cons hd h.2 x hx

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

/-- Telos does nothing more to `t`, after its terms, than to make a defined constant a function. -/
structure Kept (t : Telos.Sexp) : Prop where
  names : namesOf (constToFun t) = []
  define : stripDefinition (constToFun t) = constToFun t

variable {atoms : Std.HashMap String Nat} {sorts : Std.HashSet String} {userIs : List String}
  {out : Array Telos.Sexp} {names : Std.HashMap String Bool} {s : Telos.Sexp}

theorem unnamed_false {m : Std.HashMap String Bool} (h : Unnamed fs (m.getD · false)) (l : List String) :
    Unnamed fs ((m.insertMany (l.map (·, false))).getD · false) := by
  induction l generalizing m with
  | nil => simpa using h
  | cons x l ih =>
    rw [List.map_cons, Std.HashMap.insertMany_cons]
    refine ih fun f hf => ?_
    change (m.insert x false).getD f false = false
    rw [Std.HashMap.getD_insert]
    split
    · rfl
    · exact h f hf

theorem unnamed_alter {m : Std.HashMap String Bool} {x : String} {g : Option Bool → Option Bool} (hx : x ∉ fs)
    (h : Unnamed fs (m.getD · false)) : Unnamed fs ((m.alter x g).getD · false) := by
  intro f hf
  change (m.alter x g).getD f false = false
  rw [Std.HashMap.getD_alter, ite_eq_right]
  · exact h f hf
  · intro he
    exact hx (eq_of_beq he ▸ hf)

theorem finish_ok {ms : List Telos.Frontend.SortMacro} {t : Telos.Sexp} {cons : List String}
    (hx : Gives' (Telos.Frontend.expandSorts ms s) (· = t)) (h : ∀ cons d, Unnamed fs d → Kept (termNotations cons d t))
    (hn : Unnamed fs (names.getD · false)) :
    Gives' (finish atoms ms sorts cons userIs out names s) fun r => ∃ sorts' cons' userIs' names' c d,
      Unnamed fs d ∧ Unnamed fs (names'.getD · false) ∧ r = .yield (ms, sorts', cons', userIs', out.push (constToFun (termNotations c d t)), names') := by
  unfold finish
  refine Gives'.bind hx fun s' hs => ?_
  subst hs
  obtain ⟨h3, h4⟩ := h (cons.filter (!userIs.contains ·)) (names.getD · false) hn
  dsimp only
  rw [h3]
  simp only [List.filter_nil, List.map_nil, List.any_nil, Bool.false_eq_true, ite_false, List.forIn_nil, pure_bind]
  rw [h4]
  exact gives_pure ⟨_, _, _, _, _, _, hn, unnamed_false (unnamed_false hn _) [], rfl⟩

theorem round_ok {ms : List Telos.Frontend.SortMacro} {t : Telos.Sexp} {cons : List String}
    (hx : Gives' (Telos.Frontend.expandSorts ms s) (· = t)) (h : ∀ cons d, Unnamed fs d → Kept (termNotations cons d t))
    (hn : Unnamed fs (names.getD · false)) (hu : ∀ c x args, s = .expr (.atom c :: .atom x :: args) → unquote x ∉ fs)
    (hne : ∀ n ps body, s ≠ .expr [.atom "define-sort", .atom n, .expr ps, body]) :
    Gives' (round atoms s (ms, sorts, cons, userIs, out, names)) fun r => ∃ sorts' cons' userIs' names' c d,
      Unnamed fs d ∧ Unnamed fs (names'.getD · false) ∧ r = .yield (ms, sorts', cons', userIs', out.push (constToFun (termNotations c d t)), names') := by
  unfold round
  dsimp only
  repeat' first
    | exact finish_ok hx h hn
    | exact finish_ok hx h (unnamed_alter (hu _ _ _ rfl) hn)
    | exact finish_ok hx h (unnamed_alter (hu _ _ _ (by assumption)) hn)
    | exact Gives'.bind (P := fun _ => False) gives_error fun _ h => h.elim
    | exact absurd rfl (hne _ _ _)
    | split

/-- A round for a defined sort. -/
theorem round_define {ms : List Telos.Frontend.SortMacro} {n : String} {b b' : Telos.Sexp} {cons : List String}
    (hx : Gives' (Telos.Frontend.expandSort ms b) (· = b')) :
    Gives' (round atoms (.expr [.atom "define-sort", .atom n, .expr [], b]) (ms, sorts, cons, userIs, out, names)) fun r =>
      ∃ sorts', r = .yield (⟨canon n, [], b'⟩ :: ms, sorts', cons, userIs, out, names) := by
  unfold round
  generalize Telos.Frontend.newSortNames _ = new
  dsimp only
  split
  · rename_i heq
    exact absurd (Telos.Sexp.atom.inj (List.cons.inj (Telos.Sexp.expr.inj heq)).1) (by decide)
  generalize List.find? _ _ = clash
  split
  · exact Gives'.bind (P := fun _ => False) gives_error fun _ h => h.elim
  · refine Gives'.bind hx fun s' hs => ?_
    subst hs
    exact gives_pure ⟨_, rfl⟩

/-! ## The commands of a covered script -/

def heads : List String :=
  ["declare-const", "declare-fun", "define-const", "define-fun", "declare-sort", "declare-datatype", "declare-datatypes",
    "set-logic", "set-option", "set-info", "assert", "check-sat"]

/-- A command before the `check-sat` of a covered script. -/
def Tame (fs : List String) (x : Sexp) : Prop :=
  (∃ extent seen taken seen' taken', Covered extent seen taken x seen' taken') ∧ cleanCommand fs x = true

theorem command_clean {c : String} {args : List Sexp} (h : cleanCommand fs (.expr (.atom c :: args)) = true)
    (hc : ["set-info", "set-option"].contains c = false) : clean.cleanAll fs args = true := by
  rw [cleanCommand, hc] at h
  exact h

theorem check_not_tame (h : Tame fs (.expr [.atom "check-sat"])) : False := by
  obtain ⟨⟨_, _, _, _, _, h⟩, -⟩ := h
  generalize hx : Sexp.expr [.atom "check-sat"] = x at h
  cases h with
  | option h => rcases h with rfl | rfl <;> simp at hx
  | _ => simp at hx

theorem okFile_before {extent : Extent} : ∀ {xs : List Sexp} {seen taken : List String}, okFile extent seen taken xs = true →
    (∃ after, xs = before xs ++ .expr [.atom "check-sat"] :: after) ∧ ∀ x ∈ before xs, ∃ extent seen taken seen' taken', Covered extent seen taken x seen' taken'
  | [], _, _, h => by contradiction
  | y :: ys, seen, taken, h => by
    unfold okFile at h
    split at h
    · contradiction
    · rename_i heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      rw [before]
      exact ⟨⟨_, rfl⟩, by simp⟩
    · rename_i hne heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      split at h <;> try contradiction
      rename_i hc
      obtain ⟨⟨after, h1⟩, h2⟩ := okFile_before h
      rw [before.eq_3 _ _ hne]
      refine ⟨⟨after, congrArg (_ :: ·) h1⟩, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, _, _, _, _, okCommand_ok hc⟩
      · exact h2 x hx

theorem tame_shape {x : Sexp} (h : Tame fs x) : ∃ c args, x = .expr (.atom c :: args) ∧ c ∈ heads ∧
    (c = "assert" → ∃ y, args = [y] ∧ clean fs y = true) ∧
    (c = "define-const" → ∃ a y t, args = [a, y, t] ∧ clean fs t = true) ∧
    (c = "define-fun" → ∃ a ps y t, args = [a, ps, y, t] ∧ clean fs t = true) := by
  obtain ⟨⟨extent, seen, taken, seen', taken', h⟩, hc⟩ := h
  -- What is in a command is clean.
  have parts : ∀ {c args}, x = .expr (.atom c :: args) → ["set-info", "set-option"].contains c = false → clean.cleanAll fs args = true := by
    rintro c args rfl h1
    exact command_clean hc h1
  cases h with
  | option h => exact ⟨_, _, rfl, by rcases h with rfl | rfl <;> decide, by rcases h with rfl | rfl <;> simp⟩
  | assertion h1 =>
    have := parts rfl (by decide)
    simp only [clean.cleanAll, Bool.and_eq_true] at this
    exact ⟨_, _, rfl, by decide, fun _ => ⟨_, rfl, this.1⟩, by simp, by simp⟩
  | defConst h h1 h2 h3 =>
    have := parts rfl (by decide)
    simp only [clean.cleanAll, Bool.and_eq_true] at this
    exact ⟨_, _, rfl, by decide, by simp, fun _ => ⟨_, _, _, rfl, this.2.2.1⟩, by simp⟩
  | define h h1 h2 h3 =>
    have := parts rfl (by decide)
    simp only [clean.cleanAll, Bool.and_eq_true] at this
    exact ⟨_, _, rfl, by decide, by simp, by simp, fun _ => ⟨_, _, _, _, rfl, this.2.2.2.1⟩⟩
  | defineFun h h0 h1 h2 h3 =>
    have := parts rfl (by decide)
    simp only [clean.cleanAll, Bool.and_eq_true] at this
    exact ⟨_, _, rfl, by decide, by simp, by simp, fun _ => ⟨_, _, _, _, rfl, this.2.2.2.1⟩⟩
  | _ => exact ⟨_, _, rfl, by decide, by simp⟩

theorem head_word {c : String} (h : c ∈ heads) : unquote c = c ∧ c ≠ "as" ∧
    c ≠ "define-sort" ∧ ["and", "or", "+", "*"].contains c = false ∧
      c.startsWith "is-" = false := by
  simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨unquote_plain (by decide), by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem tame_notations {c : String} (h : c ∈ heads) (args : List Sexp) (cons : List String) (d : String → Bool) :
    termNotations cons d (ofSexp (.expr (.atom c :: args))) =
      .expr (.atom c :: (ofSexps args).map (termNotations cons d)) := by
  obtain ⟨h1, h2, -, -, h3⟩ := head_word h
  rw [ofSexp, ofSexps, ofSexp, notations_app cons d h2 h3, h1]

theorem const_other {c : String} (h : c ≠ "define-const") (args : List Telos.Sexp) :
    constToFun (.expr (.atom c :: args)) = .expr (.atom c :: args) := by
  unfold constToFun
  split
  · rename_i heq
    exact absurd (Telos.Sexp.atom.inj (List.cons.inj (Telos.Sexp.expr.inj heq)).1) h
  · rfl

/-- What Telos has for a command that is not `define-const`. -/
theorem tame_command {c : String} (h : c ∈ heads) (hc : c ≠ "define-const") (args : List Sexp) (cons : List String)
    (d : String → Bool) : constToFun (termNotations cons d (ofSexp (.expr (.atom c :: args)))) =
      .expr (.atom c :: (ofSexps args).map (termNotations cons d)) := by
  rw [tame_notations h, const_other hc]

theorem tame_kept {x : Sexp} (h : Tame fs x) : (∀ cons d, Unnamed fs d → Kept (termNotations cons d (ofSexp x))) ∧
    ∀ n ps body, ofSexp x ≠ .expr [.atom "define-sort", .atom n, .expr ps, body] := by
  obtain ⟨c, args, rfl, hc, ha, ha1, ha2⟩ := tame_shape h
  obtain ⟨-, -, hw, -⟩ := head_word hc
  have head : ∀ {w : String} {as bs : List Telos.Sexp}, c ≠ w →
      Telos.Sexp.expr (.atom c :: as) ≠ .expr (.atom w :: bs) := by
    intro w as bs hw he
    exact hw (Telos.Sexp.atom.inj (List.cons.inj (Telos.Sexp.expr.inj he)).1)
  refine ⟨fun cons d hd => ?_, fun n ps body => by rw [ofSexp, ofSexps, ofSexp]; exact head hw⟩
  -- What there is for a definition.
  have define : ∀ {a ps y : Telos.Sexp} {t : Sexp}, clean fs t = true →
      namesOf (.expr [.atom "define-fun", a, ps, y, termNotations cons d (ofSexp t)]) = [] ∧
        stripDefinition (.expr [.atom "define-fun", a, ps, y, termNotations cons d (ofSexp t)]) =
          .expr [.atom "define-fun", a, ps, y, termNotations cons d (ofSexp t)] := by
    intro a ps y t ht
    refine ⟨?_, ?_⟩
    · unfold namesOf
      split
      · rename_i heq
        simp at heq
      · rename_i heq
        simp only [Telos.Sexp.expr.injEq, List.cons.injEq, true_and, and_true] at heq
        rw [← heq.2.2.2]
        exact no_names cons hd ht
      · rfl
    rw [stripDefinition, (no_attrs cons hd ht).1]
  rw [tame_notations hc]
  by_cases h1 : c = "define-const"
  · obtain ⟨a, y, t, rfl, ht⟩ := ha1 h1
    subst h1
    exact ⟨(define ht).1, (define ht).2⟩
  by_cases h2 : c = "define-fun"
  · obtain ⟨a, ps, y, t, rfl, ht⟩ := ha2 h2
    subst h2
    simp only [ofSexps, List.map_cons, List.map_nil]
    exact ⟨by rw [const_other h1]; exact (define ht).1, by rw [const_other h1]; exact (define ht).2⟩
  refine ⟨?_, ?_⟩ <;> rw [const_other h1]
  · unfold namesOf
    split
    · rename_i t heq
      by_cases hw : c = "assert"
      · obtain ⟨y, rfl, hy⟩ := ha hw
        rw [ofSexps, ofSexps, List.map_cons, List.map_nil] at heq
        rw [← (List.cons.inj (List.cons.inj (Telos.Sexp.expr.inj heq)).2).1]
        exact no_names cons hd hy
      · exact absurd heq (head hw)
    · rename_i heq; exact absurd heq (head h2)
    · rfl
  · unfold stripDefinition
    split
    · rename_i heq; exact absurd heq (head h2)
    · rfl

theorem no_define {ds : Defs} {x : Sexp} (h : SortDefinitions.okCommand ds x = true) (n : String) (ps : List Telos.Sexp)
    (body : Telos.Sexp) : ofSexp x ≠ .expr [.atom "define-sort", .atom n, .expr ps, body] := by
  intro he
  obtain ⟨args, rfl⟩ : ∃ args, x = .expr (.atom "define-sort" :: args) := by
    rcases x with a | (_ | ⟨w | w, xs⟩) <;> simp only [ofSexp, ofSexps, Telos.Sexp.expr.injEq, List.cons.injEq, reduceCtorEq,
      Telos.Sexp.atom.injEq, false_and] at he
    exact ⟨xs, by rw [he.1]⟩
  unfold SortDefinitions.okCommand at h
  split at h <;> try contradiction
  all_goals
    rename_i heq
    simp only [Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq, String.reduceEq, false_and] at heq
  obtain ⟨rfl, rfl⟩ := heq
  simp at h

/-- A command that does not declare one of `fs` as a constant or function. -/
def unused (fs : List String) : Sexp → Bool
  | .expr (.atom _ :: .atom x :: _) => !fs.contains (unquote x)
  | _ => true

theorem unused_ok {x : Sexp} (h : unused fs x = true) (c a : String) (args : List Telos.Sexp)
    (hx : ofSexp x = .expr (.atom c :: .atom a :: args)) : unquote a ∉ fs := by
  rcases x with b | (_ | ⟨b | b, _ | ⟨a' | a', xs⟩⟩) <;> simp only [ofSexp, ofSexps, Telos.Sexp.expr.injEq, List.cons.injEq, reduceCtorEq,
    Telos.Sexp.atom.injEq, false_and, and_false] at hx
  obtain ⟨rfl, rfl, rfl⟩ := hx
  simpa [unused] using h

/-- What Telos has for a command after its rewriting. -/
def Written (fs : List String) (x : Sexp) (s : Telos.Sexp) : Prop := ∃ cons d, Unnamed fs d ∧ s = constToFun (termNotations cons d (ofSexp x))

/-- What Telos has for a text with the commands `b` before the `check-sat`: it may have anything after it. -/
def Rewritten (fs : List String) (b : List Sexp) (ss : List Telos.Sexp) : Prop :=
  ∃ ss1 ss2, ss = ss1 ++ .expr [.atom "check-sat"] :: ss2 ∧ List.Forall₂ (Written fs) b ss1

/-- Telos has the `check-sat` as it is. -/
theorem check_written (cons : List String) (d : String → Bool) :
    termNotations cons d (ofSexp (.expr [.atom "check-sat"])) = .expr [.atom "check-sat"] := by
  rw [tame_notations (by decide)]
  rfl

theorem forIn_adds {γ : Type} {g : γ → Telos.Sexp} : ∀ (xs : List γ) (out : Array Telos.Sexp),
    Gives' (forIn xs out fun x out => (pure (.yield (out.push (g x))) : Except String (ForInStep (Array Telos.Sexp))))
      fun out' => ∃ l, out'.toList = out.toList ++ l
  | [], out => gives_pure ⟨[], by simp⟩
  | x :: xs, out => by
    rw [List.forIn_cons]
    exact (forIn_adds xs (out.push (g x))).mono fun out' ⟨l, h⟩ => ⟨g x :: l, by simp [h]⟩

/-- A round of Telos's loop only adds commands. -/
theorem round_adds (st : Rewriting) : Gives' (round atoms s st) fun r => ∃ st', r = .yield st' ∧
    ∃ l, st'.2.2.2.2.1.toList = st.2.2.2.2.1.toList ++ l := by
  obtain ⟨ms, sorts, cons, userIs, out, names⟩ := st
  have fin : ∀ sorts userIs names, Gives' (finish atoms ms sorts cons userIs out names s) fun r => ∃ st', r = .yield st' ∧
      ∃ l, st'.2.2.2.2.1.toList = out.toList ++ l := by
    intro sorts userIs names
    unfold finish
    refine Gives'.bind gives_any fun s' _ => ?_
    dsimp only
    refine Gives'.bind (forIn_adds _ _) fun out' hout => ?_
    obtain ⟨l, h⟩ := hout
    exact gives_pure ⟨_, rfl, _ :: l, by rw [h]; simp; rfl⟩
  unfold round
  dsimp only
  repeat' first
    | exact fin _ _ _
    | exact Gives'.bind (P := fun _ => False) gives_error fun _ h => h.elim
    | exact Gives'.bind gives_any fun _ _ => gives_pure ⟨_, rfl, [], by simp⟩
    | split

/-- Where Telos's loop is: it has rewritten a part of the commands `b` and has the text `rest` to read, or it
is after the `check-sat`. -/
def Desugared (fs : List String) (b : List Sexp) (rest : List Telos.Sexp) (st : Rewriting) : Prop :=
  (∃ ds ys done todo after sorts cons userIs names out,
    st = (macrosOf ds, sorts, cons, userIs, out, names) ∧ rest = ofSexps ys ∧
      inlineFile okText ds ys = some (todo ++ .expr [.atom "check-sat"] :: after) ∧ b = done ++ todo ∧ Named ds ∧
      Unnamed fs (names.getD · false) ∧ (∀ y ∈ before ys, unused fs y = true) ∧ List.Forall₂ (Written fs) done out.toList) ∨
  Rewritten fs b st.2.2.2.2.1.toList

/-- What Telos has for each command after its rewriting: `b` are the commands without the defined sorts. -/
theorem desugar_tame {xs b after : List Sexp} (hi : inlineFile okText [] xs = some (b ++ .expr [.atom "check-sat"] :: after))
    (h : ∀ x ∈ b, Tame fs x) (hu : ∀ x ∈ before xs, unused fs x = true) : Gives' (desugar (ofSexps xs)) (Rewritten fs b) := by
  rw [desugar_eq]
  refine Gives'.bind (gives_forIn (I := Desugared fs b) ?_ ?_) fun st hst => ?_
  · exact .inl ⟨[], xs, [], b, after, _, _, _, _, _, rfl, rfl, hi, rfl, by simp [Named], fun f _ => by simp, hu, .nil⟩
  · rintro s rest st hst r hr'
    rcases hst with ⟨ds, ys, done, todo, after, sorts, cons, userIs, names, out, rfl, hr, hy, rfl, hd, hn, hu, hf⟩ | ⟨ss1, ss2, h1, h2⟩
    swap
    · obtain ⟨st', rfl, l, hl⟩ := round_adds st r hr'
      exact ⟨st', rfl, .inr ⟨ss1, ss2 ++ l, by rw [hl, h1]; simp, h2⟩⟩
    cases ys with
    | nil => simp [ofSexps] at hr
    | cons y ys =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj hr
      -- A command that stays.
      have stays : ∀ {x' : Sexp} {todo' : List Sexp}, y ≠ .expr [.atom "check-sat"] → x' ≠ .expr [.atom "check-sat"] →
          x' :: todo' = todo ++ .expr [.atom "check-sat"] :: after → inlineFile okText ds ys = some todo' →
          Gives' (Telos.Frontend.expandSorts (macrosOf ds) (ofSexp y)) (· = ofSexp x') →
          (Tame fs x' → ∀ n ps body, ofSexp y ≠ .expr [.atom "define-sort", .atom n, .expr ps, body]) →
          ∃ st', r = .yield st' ∧ Desugared fs (done ++ todo) (ofSexps ys) st' := by
        intro x' todo' hne hx ht h1 h2 h3
        rw [before.eq_3 _ _ hne] at hu
        rcases todo with _ | ⟨x, todo⟩
        · exact absurd (List.cons.inj ht).1 hx
        obtain ⟨rfl, rfl⟩ := List.cons.inj ht
        have htame := h x' (by simp)
        obtain ⟨sorts', cons', userIs', names', c, d, hd', hn', rfl⟩ :=
          round_ok h2 (tame_kept htame).1 hn (unused_ok (hu y (by simp))) (h3 htame) r hr'
        exact ⟨_, rfl, .inl ⟨ds, ys, done ++ [x'], todo, after, _, _, _, _, _, rfl, rfl, h1, by simp, hd, hn',
          fun y hy => hu y (by simp [hy]), by
          rw [Array.toList_push]
          exact List.rel_append hf (.cons ⟨c, d, hd', rfl⟩ .nil)⟩⟩
      unfold inlineFile at hy
      split at hy
      · simp at hy
      · rename_i a b zs heq
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        split at hy <;> try contradiction
        rename_i x hx
        split at hy <;> try contradiction
        rename_i hok
        rw [okText, Bool.and_eq_true, Bool.and_eq_true] at hok
        obtain ⟨x', hx', hx1, hc⟩ := okAtom_ok hok.1.1
        obtain rfl := Option.some.inj (hx'.symm.trans hx)
        have := round_define (n := a) (fun _ hz => sort_expand hd hok.2 hz) r (by simpa only [ofSexp, ofSexps] using hr')
        obtain ⟨sorts', rfl⟩ := this
        rw [before.eq_3 _ _ (by simp)] at hu
        refine ⟨_, rfl, .inl ⟨(x', _) :: _, ys, done, todo, after, _, _, _, _, _, by rw [hc]; rfl, rfl, hy, rfl, ?_, hn,
          fun y hy => hu y (by simp [hy]), hf⟩⟩
        intro d hd'
        rcases List.mem_cons.mp hd' with rfl | hd'
        · exact ⟨hx1, by rintro rfl; simp [hx] at hok⟩
        · exact hd d hd'
      · -- The `check-sat`.
        rename_i heq
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        obtain rfl : todo = [] := by
          rcases todo with _ | ⟨x, todo⟩
          · rfl
          · obtain ⟨rfl, -⟩ := List.cons.inj (Option.some.inj hy)
            exact (check_not_tame (h _ (by simp))).elim
        obtain ⟨sorts', cons', userIs', names', c, d, hd', hn', rfl⟩ :=
          round_ok (fun z hz => check_expand hz hd) (fun cons d _ => by
            rw [check_written]
            exact ⟨rfl, rfl⟩) hn (fun c x args h => by simp [ofSexp, ofSexps] at h) (fun n ps body h => by simp [ofSexp, ofSexps] at h) r hr'
        refine ⟨_, rfl, .inr ⟨out.toList, [], ?_, by simpa using hf⟩⟩
        rw [Array.toList_push, check_written]
        rfl
      · rename_i hne heq
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        split at hy
        · rename_i he
          obtain rfl := List.isEmpty_iff.mp he
          obtain ⟨todo', h1, h2⟩ := Option.map_eq_some_iff.mp hy
          exact stays hne hne h2 h1 (gives_ok rfl) fun h => (tame_kept h).2
        · rename_i he
          split at hy <;> try contradiction
          rename_i hok
          rw [Bool.and_eq_true] at hok
          obtain ⟨todo', h1, h2⟩ := Option.map_eq_some_iff.mp hy
          exact stays hne (fun h => hne (check_inline h)) h2 h1 (fun z hz => command_expand hd hok.1 hok.2 hz (by simpa using he))
            fun _ => no_define hok.1
  · rcases hst with ⟨ds, ys, done, todo, after, _, _, _, _, out, rfl, hr, hy, -⟩ | hst
    · cases ys with
      | cons => simp [ofSexps] at hr
      | nil => simp [inlineFile] at hy
    · exact gives_pure hst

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

theorem gives_cases {x a b : Except String α} {P : α → Prop} {c : Bool} (hx : x = if c = true then a else b)
    (ha : Gives' a P) (hb : Gives' b P) : Gives' x P := by
  rw [hx]
  split
  · exact ha
  · exact hb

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

theorem clean_command {c : String} (h : c ∈ heads) {args : List Sexp} (ha : clean.cleanAll fs args = true) :
    clean fs (.expr (.atom c :: args)) = true := by
  rw [clean, clean.cleanAll, ha, Bool.or_eq_true]
  left
  simp only [clean, clean.cleanHead, (head_word h).1, (head_word h).2.2.2.2, beq_eq_false_iff_ne.mpr (head_word h).2.1,
    Bool.false_and, Bool.false_or]
  simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- What Telos has for a command when it collects the inputs. -/
theorem unary_command {c : String} (h : c ∈ heads) {args : List Sexp} (ha : clean.cleanAll fs args = true) (cons : List String) (hd : Unnamed fs d) :
    unaryOps (.expr (.atom c :: (ofSexps args).map (termNotations cons d))) = .expr (.atom c :: args.map conv) := by
  rw [← tame_notations h, unary_notations cons hd (clean_command h ha), conv_plain_expr h]

def isAssert : Telos.Frontend.ItemKind → Bool
  | .assert => true
  | _ => false

/-- The variables of Telos's loop over the commands. -/
abbrev Collecting := Array String × Array String × Array (String × Telos.Frontend.DtDeclared) × Array (Telos.Frontend.ItemKind × String) ×
  Array (Telos.Frontend.Command ⊕ (Bool × List Nat)) × Bool × Bool × Array (String × String) × Option String × Option String ×
  Array Telos.Frontend.Symbol × Nat × Nat × Nat × Bool × Array Input

def Collecting.items (st : Collecting) : List Telos.Frontend.ItemKind := st.2.2.2.1.toList.map (·.1)

def Collecting.checked (st : Collecting) : Bool := st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

def Collecting.inputs (st : Collecting) : List Input := st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.toList

/-- After the `check-sat` there are more inputs and items, but no assertion. -/
def Adds (st st' : Collecting) : Prop :=
  st'.checked = true ∧ (∃ is, st'.inputs = st.inputs ++ is) ∧ ∃ ks, st'.items = st.items ++ ks ∧ ∀ k ∈ ks, isAssert k = false

theorem push_kind (items : Array (Telos.Frontend.ItemKind × String)) (k : Telos.Frontend.ItemKind) (x : String) :
    (items.push (k, x)).toList.map (·.1) = items.toList.map (·.1) ++ [k] := by simp

theorem adds_nothing {st st' : Collecting} (h1 : st'.checked = true) (h2 : st'.inputs = st.inputs) (h3 : st'.items = st.items) : Adds st st' :=
  ⟨h1, ⟨[], by simp [h2]⟩, [], by simp [h3]⟩

theorem adds_input {st st' : Collecting} {i : Input} (h1 : st'.checked = true) (h2 : st'.inputs = st.inputs ++ [i])
    (h3 : st'.items = st.items) : Adds st st' := ⟨h1, ⟨_, h2⟩, [], by simp [h3]⟩

theorem adds_item {st st' : Collecting} {i : Input} {k : Telos.Frontend.ItemKind} (h1 : st'.checked = true)
    (h2 : st'.inputs = st.inputs ++ [i]) (h3 : st'.items = st.items ++ [k]) (hk : isAssert k = false) : Adds st st' :=
  ⟨h1, ⟨_, h2⟩, _, h3, by simpa using hk⟩

/-- The terms of a `get-value`. -/
theorem value_loop : ∀ (ts : List Telos.Sexp) (items : Array (Telos.Frontend.ItemKind × String)) (direct : Array Input) (is : List Nat),
    Gives' (forIn ts (items, direct, is) fun t (st : Array (Telos.Frontend.ItemKind × String) × Array Input × List Nat) =>
        (pure (.yield (st.1.push (.value, sexpText t), st.2.1.push (.term t), st.2.2 ++ [st.1.size])) : Except String _))
      fun st => (∃ l, st.2.1.toList = direct.toList ++ l) ∧
        ∃ ks, st.1.toList.map (·.1) = items.toList.map (·.1) ++ ks ∧ ∀ k ∈ ks, isAssert k = false
  | [], items, direct, is => gives_pure ⟨⟨[], by simp⟩, [], by simp⟩
  | t :: ts, items, direct, is => by
    rw [List.forIn_cons]
    refine (value_loop ts _ _ _).mono ?_
    rintro st ⟨⟨l, h1⟩, ks, h2, h3⟩
    exact ⟨⟨.term t :: l, by simp [h1]⟩, .value :: ks, by simp [h2], by simpa [isAssert] using h3⟩

set_option maxHeartbeats 1000000 in
theorem prepare_ok {text : String} {xs b after : List Sexp} (hr : Telos.readSexps text = .ok (ofSexps xs))
    (hi : inlineFile okText [] xs = some (b ++ .expr [.atom "check-sat"] :: after)) (h : ∀ x ∈ b, Tame fs x)
    (hu : ∀ x ∈ before xs, unused fs x = true) :
    Gives' (prepareScript text) fun p => (∃ is, p.inputs.toList = b.flatMap inputOf ++ is) ∧
      ∃ ks, p.items.toList.map (·.1) = b.flatMap kindOf ++ ks ∧ ∀ k ∈ ks, isAssert k = false := by
  unfold Telos.Frontend.prepareScript
  rw [show (Telos.Profile.time "frontend" (fun _ => "read s-expressions") fun _ => Telos.readSexps text) = .ok (ofSexps xs) from hr]
  refine Gives'.bind (P := (· = ofSexps xs)) (gives_ok rfl) fun ss hss => ?_
  subst hss
  refine Gives'.bind (desugar_tame hi h hu) fun ss hss => ?_
  refine Gives'.bind (gives_forIn (β := Collecting) (I := fun rest st =>
    (∃ done todo ss1 ss2, b = done ++ todo ∧ rest = ss1 ++ .expr [.atom "check-sat"] :: ss2 ∧ List.Forall₂ (Written fs) todo ss1 ∧
      st.inputs = done.flatMap inputOf ∧ st.items = done.flatMap kindOf) ∨
    (st.checked = true ∧ (∃ is, st.inputs = b.flatMap inputOf ++ is) ∧ ∃ ks, st.items = b.flatMap kindOf ++ ks ∧ ∀ k ∈ ks, isAssert k = false))
    ?_ ?_) fun st hst => ?_
  · obtain ⟨ss1, ss2, h1, h2⟩ := hss
    exact .inl ⟨[], b, ss1, ss2, rfl, h1, h2, rfl, rfl⟩
  · rintro s rest st hst
    rcases hst with ⟨done, todo, ss1, ss2, rfl, hrest, hf, h1, h2⟩ | ⟨h1, ⟨is, h2⟩, ks, h3, h4⟩
    swap
    · -- After the `check-sat`.
      refine Gives'.mono (P := fun r => ∃ st', r = .yield st' ∧ Adds st st') ?_ ?_
      · clear h2 h3 h4 hss hu h hi hr
        generalize hP : (fun r => ∃ st', r = ForInStep.yield st' ∧ Adds st st') = P
        have same : ∀ {st' : Collecting}, st'.checked = true → st'.inputs = st.inputs → st'.items = st.items →
            Gives' (.ok (.yield st')) P := fun h1 h2 h3 => hP ▸ gives_ok ⟨_, rfl, adds_nothing h1 h2 h3⟩
        have input : ∀ {st' : Collecting} {i : Input}, st'.checked = true → st'.inputs = st.inputs ++ [i] → st'.items = st.items →
            Gives' (.ok (.yield st')) P := fun h1 h2 h3 => hP ▸ gives_ok ⟨_, rfl, adds_input h1 h2 h3⟩
        have item : ∀ {st' : Collecting} {i : Input} {k : Telos.Frontend.ItemKind}, st'.checked = true → st'.inputs = st.inputs ++ [i] →
            st'.items = st.items ++ [k] → isAssert k = false → Gives' (.ok (.yield st')) P :=
          fun h1 h2 h3 h4 => hP ▸ gives_ok ⟨_, rfl, adds_item h1 h2 h3 h4⟩
        have fails : ∀ {e : String} {f : PUnit → Except String (ForInStep Collecting)}, Gives' ((throw e : Except String PUnit) >>= f) P :=
          fun {e f} => Gives'.bind (P := fun _ => False) gives_error fun _ h => h.elim
        refine Gives'.bind gives_any fun symbols _ => ?_
        name_value; intro symbols' _
        name_value; intro placed _
        name_value; intro k1 e1
        have h2 : ∀ u m n, Gives' (k1 u m n) P := by
          intro u m n
          subst e1
          name_value; intro s hs
          clear hs
          name_value; intro k2 e2
          have h2 : ∀ u m n o, Gives' (k2 u m n o) P := by
            intro u m n o
            subst e2
            name_value; intro k3 e3
            have h3 : ∀ u m, Gives' (k3 u m) P := by
              intro u m
              subst e3
              split
              · split
                · exact same h1 rfl rfl
                · split
                  · exact input h1 Array.toList_push rfl -- `set-logic`
                  · exact same rfl rfl rfl -- `check-sat`
                  · exact same h1 rfl rfl -- `get-model`
                  · exact same h1 rfl rfl -- `get-proof`
                  · exact same h1 rfl rfl -- `echo`
                  · exact same h1 rfl rfl -- `get-info`
                  · -- `get-value`
                    split
                    · exact same h1 rfl rfl
                    · refine Gives'.bind (value_loop _ _ _ _) fun out hout => ?_
                      exact hP ▸ gives_ok ⟨_, rfl, h1, hout.1, hout.2⟩
                  · exact item h1 Array.toList_push (push_kind _ _ _) rfl -- `declare-const`
                  · exact item h1 Array.toList_push (push_kind _ _ _) rfl -- `declare-fun`
                  · exact input h1 Array.toList_push rfl -- `declare-sort`
                  · -- `declare-datatypes`
                    split
                    · exact fails
                    · exact Gives'.bind gives_any fun _ _ => input h1 Array.toList_push rfl
                  · exact Gives'.bind gives_any fun _ _ => input h1 Array.toList_push rfl -- `declare-datatype`
                  · exact input h1 Array.toList_push rfl -- `define-fun`
                  · exact item h1 Array.toList_push (push_kind _ _ _) rfl -- `simplify`
                  · exact gives_then _ h1 rfl fails -- `assert`
                  · exact same h1 rfl rfl -- `check-sat-assuming`
                  · split
                    · exact same h1 rfl rfl
                    · exact fails
                  · exact fails
              · exact fails
            clear e3
            split
            · split <;> exact h3 _ _
            · exact h3 _ _
          clear e2
          split <;> exact h2 _ _ _ _
        clear e1
        split
        · exact h2 _ _ _
        · split <;> exact h2 _ _ _
        · exact h2 _ _ _
      · rintro r ⟨st', rfl, h5, ⟨is', h6⟩, ks', h7, h8⟩
        refine ⟨st', rfl, .inr ⟨h5, ⟨is ++ is', by rw [h6, h2, List.append_assoc]⟩, ks ++ ks', by rw [h7, h3, List.append_assoc], ?_⟩⟩
        intro k hk
        rcases List.mem_append.mp hk with hk | hk
        · exact h4 k hk
        · exact h8 k hk
    obtain _ | @⟨x, _, todo, ss1, ⟨cons, d, hd, rfl⟩, hf⟩ := hf
    · -- The `check-sat`.
      obtain ⟨rfl, rfl⟩ := List.cons.inj hrest
      rw [unary_head (by decide +kernel)]
      refine Gives'.bind gives_any fun symbols _ => ?_
      exact gives_ok ⟨_, rfl, .inr ⟨rfl, ⟨[], by rw [List.append_nil, List.append_nil]; exact h1⟩, [], by rw [List.append_nil, List.append_nil]; exact h2, by simp⟩⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj hrest
    have hx := h x (by simp)
    -- It is enough to say what the command adds.
    refine Gives'.mono (P := fun r => ∃ st' : Collecting, r = .yield st' ∧
      st'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.toList = st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.toList ++ inputOf x ∧
      st'.2.2.2.1.toList.map (·.1) = st.2.2.2.1.toList.map (·.1) ++ kindOf x) ?_ ?_
    · obtain ⟨⟨extent, seen, taken, seen', taken', hx⟩, hcl⟩ := hx
      · cases hx with
        | const h1 h2 =>
          rename_i a x y
          have hu := unary_command (c := "declare-const") (by decide) (args := [.atom a, y])
            (command_clean hcl (by decide)) cons hd
          rw [tame_command (by decide) (by decide), conv_command _ (by simp [declaring])]
          rw [List.map_cons, List.map_cons, List.map_nil, conv] at hu ⊢
          rw [hu]
          refine Gives'.bind gives_any fun symbols _ => ?_
          exact gives_ok ⟨_, rfl, Array.toList_push, by simp [kindOf]⟩
        | func h1 h2 h3 h6 =>
          rename_i a x ys y
          have hu := unary_command (c := "declare-fun") (by decide) (args := [.atom a, .expr ys, y])
            (command_clean hcl (by decide)) cons hd
          rw [tame_command (by decide) (by decide), conv_command _ (by simp [declaring])]
          rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, conv, h6] at hu ⊢
          rw [hu]
          refine Gives'.bind gives_any fun symbols _ => ?_
          exact gives_ok ⟨_, rfl, Array.toList_push, by simp [kindOf]⟩
        | defConst h0 h1 h2 h3 =>
          rename_i a x y t
          have hu := unary_command (c := "define-fun") (by decide) (args := [.atom a, .expr [], y, t])
            (by
              have h := command_clean hcl (by decide)
              rw [clean.cleanAll, clean, Bool.true_and] at h
              rw [clean.cleanAll, clean, clean.cleanAll, h]
              rfl) cons hd
          have he : termNotations cons d (.expr []) = .expr [] := notations_list cons d (by simp)
          rw [show constToFun (termNotations cons d (ofSexp (.expr [.atom "define-const", .atom a, y, t]))) =
              .expr (.atom "define-fun" :: (ofSexps [.atom a, .expr [], y, t]).map (termNotations cons d)) by
            rw [tame_notations (by decide)]
            simp only [ofSexps, ofSexp, List.map_cons, List.map_nil, he]
            rfl]
          rw [show inputOf (.expr [.atom "define-const", .atom a, y, t]) =
            [.cmd (.expr [.atom "define-fun", conv (.atom a), .expr [], conv y, conv t])] from rfl]
          rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil, conv,
            show conv (.expr []) = .expr [] from rfl] at hu
          rw [conv]
          simp only [ofSexps, ofSexp, List.map_cons, List.map_nil, notations_atom] at hu ⊢
          rw [hu]
          refine Gives'.bind gives_any fun symbols _ => ?_
          refine gives_cases (c := !List.contains _ (unquote a)) rfl ?_ ?_ <;> exact gives_ok ⟨_, rfl, Array.toList_push, by simp [kindOf]⟩
        | define h0 h1 h2 h3 =>
          rename_i a x y t
          have hu := unary_command (c := "define-fun") (by decide) (args := [.atom a, .expr [], y, t])
            (command_clean hcl (by decide)) cons hd
          rw [tame_command (by decide) (by decide), conv_command _ (by simp [declaring])]
          rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil, conv,
            show conv (.expr []) = .expr [] from rfl] at hu ⊢
          simp only [ofSexps, ofSexp, List.map_cons, List.map_nil, notations_atom] at hu ⊢
          rw [hu]
          refine Gives'.bind gives_any fun symbols _ => ?_
          refine gives_cases (c := !List.contains _ (unquote a)) rfl ?_ ?_ <;> exact gives_ok ⟨_, rfl, Array.toList_push, by simp [kindOf]⟩
        | defineFun h0 hp h1 h2 h3 =>
          rename_i a x q qs y t
          have hu := unary_command (c := "define-fun") (by decide) (args := [.atom a, .expr (q :: qs), y, t])
            (command_clean hcl (by decide)) cons hd
          rw [tame_command (by decide) (by decide), conv_command _ (by simp [declaring])]
          rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil, conv,
            conv_list (okParams_mem hp)] at hu ⊢
          simp only [ofSexps, ofSexp, List.map_cons, List.map_nil, notations_atom] at hu ⊢
          rw [hu]
          refine Gives'.bind gives_any fun symbols _ => ?_
          refine gives_cases (c := !List.contains _ (unquote a)) rfl ?_ ?_ <;> exact gives_ok ⟨_, rfl, Array.toList_push, by simp [kindOf]⟩
        | sort h1 h2 =>
          rename_i a _ k _ _ _
          have hu := unary_command (c := "declare-sort") (by decide) (args := [.atom a, .atom k])
            (command_clean hcl (by decide)) cons hd
          rw [tame_command (by decide) (by decide), conv_command _ (by simp [declaring])]
          rw [List.map_cons, List.map_cons, List.map_nil, conv, conv] at hu ⊢
          rw [hu]
          refine Gives'.bind gives_any fun symbols _ => ?_
          exact gives_ok ⟨_, rfl, Array.toList_push, by simp [kindOf]⟩
        | datatype hf hB h1 h2 =>
          rename_i a cs cs'
          have hu := unary_command (c := "declare-datatype") (by decide) (args := [.atom a, .expr cs])
            (command_clean hcl (by decide)) cons hd
          rw [tame_command (by decide) (by decide), conv_command _ (by simp [declaring])]
          rw [List.map_cons, List.map_cons, List.map_nil, conv] at hu ⊢
          rw [hu]
          refine Gives'.bind gives_any fun symbols _ => ?_
          refine Gives'.bind gives_any fun names _ => ?_
          exact gives_ok ⟨_, rfl, Array.toList_push, by simp [kindOf]⟩
        | datatypes hf hB h1 h2 h3 =>
          rename_i ds bodies B
          have hu := unary_command (c := "declare-datatypes") (by decide) (args := [.expr ds, .expr bodies])
            (command_clean hcl (by decide)) cons hd
          rw [tame_command (by decide) (by decide), conv_command _ (by simp [declaring])]
          rw [List.map_cons, List.map_cons, List.map_nil, h2, h3] at hu ⊢
          rw [hu]
          refine Gives'.bind gives_any fun symbols _ => ?_
          refine gives_else (((telosNames B).map fun x => Telos.Sexp.expr [.atom x, .atom "0"]).length !=
            ((B.map toTelos).map bodySexp).length) (by simp) rfl ?_
          refine Gives'.bind gives_any fun names _ => ?_
          exact gives_ok ⟨_, rfl, Array.toList_push, by simp [kindOf]⟩
        | family hg hB h0 h1 h2 =>
          rename_i a cs d
          have hu := unary_command (c := "declare-datatype") (by decide) (args := [.atom a, .expr cs])
            (command_clean hcl (by decide)) cons hd
          rw [tame_command (by decide) (by decide), conv_command _ (by simp [declaring])]
          rw [List.map_cons, List.map_cons, List.map_nil, conv] at hu ⊢
          rw [hu]
          refine Gives'.bind gives_any fun symbols _ => ?_
          refine Gives'.bind gives_any fun names _ => ?_
          exact gives_ok ⟨_, rfl, Array.toList_push, by simp [kindOf]⟩
        | families hg hB h0 h1 h2 h3 =>
          rename_i ds bodies B
          have hu := unary_command (c := "declare-datatypes") (by decide) (args := [.expr ds, .expr bodies])
            (command_clean hcl (by decide)) cons hd
          rw [tame_command (by decide) (by decide), conv_command _ (by simp [declaring])]
          rw [List.map_cons, List.map_cons, List.map_nil, h2, h3] at hu ⊢
          rw [hu]
          refine Gives'.bind gives_any fun symbols _ => ?_
          refine gives_else ((B.map TelosGenericBlocks.headSexp).length != (B.map TelosGenericBlocks.genericSexp).length) (by simp) rfl ?_
          refine Gives'.bind gives_any fun names _ => ?_
          exact gives_ok ⟨_, rfl, Array.toList_push, by simp [kindOf]⟩
        | logic h1 h2 =>
          rename_i l
          have hu := unary_command (c := "set-logic") (by decide) (args := [.atom l])
            (command_clean hcl (by decide)) cons hd
          rw [tame_command (by decide) (by decide), conv_command _ (by simp [declaring])]
          rw [List.map_cons, List.map_nil, conv] at hu ⊢
          rw [hu]
          refine Gives'.bind gives_any fun symbols _ => ?_
          exact gives_ok ⟨_, rfl, Array.toList_push, by simp [kindOf]⟩
        | assertion h1 =>
          rename_i y
          have hu := unary_command (c := "assert") (by decide) (args := [y])
            (command_clean hcl (by decide)) cons hd
          rw [tame_command (by decide) (by decide)]
          rw [List.map_cons, List.map_nil] at hu
          rw [hu]
          refine Gives'.bind gives_any fun symbols _ => ?_
          rcases Bool.eq_false_or_eq_true st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with hc | hc
          · exact gives_then _ hc rfl gives_error
          · refine gives_else _ hc rfl ?_
            exact gives_ok ⟨_, rfl, Array.toList_push, by simp [kindOf]⟩
        | option h1 =>
          rename_i c args
          have hc : c ∈ heads ∧ c ≠ "define-const" := by rcases h1 with rfl | rfl <;> decide
          obtain ⟨h2, h3⟩ := option_nothing args h1
          rw [tame_command hc.1 hc.2, h2, h3, List.append_nil, List.append_nil]
          rw [unary_head (head_word hc.1).2.2.2.1]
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
    · rintro r ⟨st', rfl, h3, h4⟩
      refine ⟨st', rfl, .inl ⟨done ++ [x], todo, ss1, ss2, by simp, rfl, hf, ?_, ?_⟩⟩
      · exact (h3.trans (congrArg (· ++ inputOf x) h1)).trans (by simp)
      · exact (h4.trans (congrArg (· ++ kindOf x) h2)).trans (by simp)
  · rcases hst with ⟨done, todo, ss1, ss2, -, hrest, -⟩ | ⟨-, h2, h3⟩
    · simp at hrest
    · exact Gives'.bind gives_any fun symbols _ => gives_pure ⟨h2, h3⟩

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

theorem nodes_cons (k ks r rs) : assertedNodes (k :: ks) (r :: rs) =
    if isAssert k then r :: assertedNodes ks rs else assertedNodes ks rs := by
  cases k <;> rfl

/-- What comes after the assertions does not matter. -/
theorem nodes_append {ks ks' : List Telos.Frontend.ItemKind} {rs rs' : List (Except String Node)} (h : ks.length = rs.length)
    (hk : ∀ k ∈ ks', isAssert k = false) : assertedNodes (ks ++ ks') (rs ++ rs') = assertedNodes ks rs := by
  induction ks generalizing rs with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp h.symm
    change assertedNodes ks' rs' = []
    clear h
    induction ks' generalizing rs' with
    | nil => rfl
    | cons k ks' ih =>
      cases rs' with
      | nil => cases k <;> rfl
      | cons r rs' =>
        rw [nodes_cons, hk k (by simp)]
        exact ih fun k hk' => hk k (by simp [hk'])
  | cons k ks ih =>
    cases rs with
    | nil => simp at h
    | cons r rs => rw [List.cons_append, List.cons_append, nodes_cons, nodes_cons, ih (by simpa using h)]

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

variable {W : Whole}

/-- What there is before the first command. -/
def nothing : Env W := ⟨{}, 0, 0, false, 0, fun k => Cached W [] (k.1, k.2.1), fun _ _ _ => False⟩

theorem good_nothing : Good (W := W) nothing { cvc5Output := false } where
  globals := rfl
  commands := rfl
  real := rfl
  input := rfl
  sorts _ := rfl
  interned n m h := by simp at h
  bvars k n h := by simp at h
  expansions q u ns n h := by simp at h

theorem no_meanings (k : String) : meanings (W := W) nothing {} k = [] := rfl

theorem top_nothing : Top (W := W) nothing false [] 0 [] [] [] where
  inside := {
    sorts := {
      sorts := fun x _ => rfl
      bool := ⟨rfl, rfl⟩ }
    items := fun x _ e he => by rw [no_meanings] at he; simp at he
    names := fun k h => absurd (no_meanings k) h
    operators := fun x _ h => absurd rfl h
    parts := fun _ k e he => by
      rw [show entries (nothing (W := W)).globals (nothing (W := W)).commands k = [] from no_meanings (W := W) k] at he
      simp at he
    testers := fun x _ i h => by cases h
    ascribed := fun x _ y i h => by cases h
    readable := fun x s h => by cases h
    terms := fun k e h => by cases h
    binders := fun v h => by simp at h
    vars := fun v h => by simp at h
    again := fun h => nomatch h
    macros := fun x _ u ps re b h => by rw [no_meanings] at h; contradiction
    cached := fun _ _ _ => Iff.rfl
    words := fun w _ => no_meanings w }
  now := rfl
  real := rfl
  count := rfl
  before := fun k ds h => by cases h
  sorts := fun x h => absurd rfl h
  symbols := fun x _ h => absurd rfl h
  names := fun x h => by simp at h
  closed := fun x s h => by cases h
  later := fun _ _ _ _ _ => Iff.rfl
  unused := fun _ _ _ _ h => h
  flat := fun _ x d h => by cases h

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

mutual

/-- `fs` and the names `f` that a term or command has in `(as f S)`. -/
def ascribedIn (fs : List String) : Sexp → List String
  | .atom _ => fs
  | .expr [.atom "as", .atom f, _] => fs.insert (unquote f)
  | .expr xs => ascribedAll fs xs

def ascribedAll (fs : List String) : List Sexp → List String
  | [] => fs
  | x :: xs => ascribedAll (ascribedIn fs x) xs

end

/-- Which sorts a text without sorts that take sorts declares. -/
def extentOf (xs : List Sexp) : Extent :=
  if xs.any fun
    | .expr (.atom c :: _) => c == "declare-datatype" || c == "declare-datatypes"
    | _ => false
  then .blocks else .flat

/-- The scripts that the theorem covers. It does not matter what comes after the first `check-sat`. If `generic` is
true, then the text can have sorts that take sorts, but not defined sorts too. -/
def okScript (generic : Bool) (xs : List Sexp) : Bool :=
  let fs := ascribedAll [] (before xs)
  (before xs).all (unused fs) && match inlineFile okText [] xs with
    | some xs' => (!generic || decide (xs' = xs)) && (before xs').all (cleanCommand fs) && okFile (if generic then .generic else extentOf (before xs')) [] [] xs'
    | none => false

/-- The tables that Telos has at the end of a text. -/
def tablesOf (text : String) : Option Telos.Frontend.Elab.State :=
  match Telos.Frontend.prepareScript text with
  | .ok q => match Telos.Frontend.Elab.readInputs q.inputs { cvc5Output := false } with
    | .ok _ st => some st
    | .error .. => none
  | .error _ => none

theorem reads_terms {generic : Bool} {is : List SmtLib.Syntax.Instance} {text : String} {p : LogosTheories.Problem}
    {sc : Script} {ns : List Node} (hp : readProblem TelosTheories.naming text is = some p)
    (hl : if generic then ∃ f, tablesOf text = some f ∧ TelosInstances.fits is f = true else is = [])
    (hc : ∀ xs, Lexer.readText .problem text = some xs → okScript generic xs = true)
    (h : Telos.Frontend.readScript text = .ok sc) (hn : inputAssertions sc = .ok ns) :
    ns.map TelosTheories.termOf = p.assertions := by
  simp only [readProblem, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
  obtain ⟨xs, hxs, cs, hcs, cs', he, p', hp, h'⟩ := hp
  split at h'
  · obtain rfl := Option.some.inj h'
    have hread : ReadsFrom is TelosTheories.naming false [] 0 0 [] cs p' := by
      refine ⟨cs', ?_, hp⟩
      unfold SmtLib.Syntax.resolve SmtLib.Syntax.expandSorts at he
      split at he
      · split at he
        · exact .inl he
        · contradiction
      · rename_i hb
        exact .inr ⟨rfl, by simpa using hb, (Option.some.inj he).symm⟩
    have hok := hc xs hxs
    unfold okScript at hok
    dsimp only at hok
    generalize ascribedAll [] (before xs) = fs at hok
    rw [Bool.and_eq_true] at hok
    obtain ⟨hu, hok⟩ := hok
    split at hok <;> try contradiction
    rename_i xs' hi
    rw [Bool.and_eq_true, Bool.and_eq_true] at hok
    obtain ⟨⟨hsame, hclean⟩, hok⟩ := hok
    obtain ⟨cs1, hcs1, hread1⟩ : ∃ cs', SmtLib.Syntax.problem xs' = some cs' ∧
        ReadsFrom is TelosTheories.naming false [] 0 0 [] cs' p' := by
      cases generic with
      | false =>
        obtain rfl : is = [] := hl
        exact reads_inline hi hcs hread
      | true =>
        obtain rfl : xs' = xs := by simpa using hsame
        exact ⟨cs, hcs, hread⟩
    unfold Telos.Frontend.readScript at h
    obtain ⟨q, hq, h⟩ := bind_ok h
    obtain ⟨⟨after, ha⟩, ht⟩ := okFile_before hok
    obtain ⟨⟨later, hin⟩, ks, hk, hks⟩ := prepare_ok (TelosLexer.readSexps_ok (Lexer.readText_iff.mp hxs)) (hi.trans (congrArg some ha))
      (fun x hx => ⟨ht x hx, List.all_eq_true.mp hclean x hx⟩)
      (List.all_eq_true.mp hu) q hq
    split at h
    · rename_i reads st hrun
      -- (the terms are as many as the items, or Telos refuses the script)
      replace h : (if reads.size != q.items.size then
          throw "internal error: the terms read are not those of the script" else pure (q.build reads st) :
            Except String Script) = .ok sc := h
      split at h
      · cases h
      rename_i hsize
      change Telos.Frontend.Elab.readInputs q.inputs { cvc5Output := false } = _ at hrun
      -- The list fits the tables at the end of the text.
      obtain ⟨W, hW, hlists⟩ : ∃ W : Whole, W.final = st ∧ Lists W is (if generic then .generic else extentOf (before xs')) := by
        cases generic with
        | false =>
          have hg : extentOf (before xs') ≠ .generic := by unfold extentOf; split <;> simp
          exact ⟨⟨st, none, extentOf (before xs') == .flat, fun _ => rfl, fun _ h => by contradiction⟩, rfl, by
            rw [ite_eq_right (by simp)]
            exact ⟨rfl, by rw [ite_eq_right hg]; exact ⟨rfl, by simpa using hl⟩⟩⟩
        | true =>
          obtain ⟨f, hf, hfits⟩ := hl
          unfold tablesOf at hf
          rw [hq] at hf
          dsimp only at hf
          rw [hrun] at hf
          obtain rfl := Option.some.inj hf
          exact ⟨⟨st, some is, false, by simp, fun _ h => Option.some.inj h ▸ TelosInstances.fits_ok hfits⟩, rfl, rfl, rfl⟩
      rw [readInputs_eq, hin] at hrun
      obtain ⟨out, s1, l, h1, h2, h3⟩ := loop_split hrun
      have hr := reads_inputs (W := W) hlists hok hcs1 hread1 top_nothing #[] _ good_nothing
      rw [h1] at hr
      obtain ⟨E', -, rs, h3, h4⟩ := hr (by unfold TelosState.Below; rw [hW]; exact h3)
      obtain rfl : rs = out.toList := h3.symm
      cases h
      obtain ⟨hlen, hall⟩ := right_asserted h4
      obtain ⟨h5, h6⟩ := input_nodes hn
      rw [build_nodes _ _ _ (by simpa using Eq.symm (by simpa using hsize)), hk, h2, nodes_append hlen hks] at h5
      rw [h5] at hall
      exact shown_terms hall h6
    · cases h
  · contradiction

/-- **Telos reads the right problem.** If Noesis reads a text, the text is of the kind that `okScript` accepts,
and Telos reads it too, then the terms that Telos solves are the assertions of the problem. -/
theorem readScript_terms {text : String} {p : LogosTheories.Problem} {sc : Script} {ns : List Node}
    (hp : readProblem TelosTheories.naming text = some p)
    (hc : ∀ xs, Lexer.readText .problem text = some xs → okScript false xs = true)
    (h : Telos.Frontend.readScript text = .ok sc) (hn : inputAssertions sc = .ok ns) :
    ns.map TelosTheories.termOf = p.assertions :=
  reads_terms (generic := false) hp (by simp) hc h hn

/-- The same for texts with sorts that take sorts. Noesis reads them with the list `is` of what these make of others.
The list has to fit the tables that Telos has at the end, which the program `fits` checks. -/
theorem readScript_terms_generic {is : List SmtLib.Syntax.Instance} {f : Telos.Frontend.Elab.State} {text : String}
    {p : LogosTheories.Problem} {sc : Script} {ns : List Node}
    (hp : readProblem TelosTheories.naming text is = some p)
    (ht : tablesOf text = some f) (hf : TelosInstances.fits is f = true)
    (hc : ∀ xs, Lexer.readText .problem text = some xs → okScript true xs = true)
    (h : Telos.Frontend.readScript text = .ok sc) (hn : inputAssertions sc = .ok ns) :
    ns.map TelosTheories.termOf = p.assertions :=
  reads_terms (generic := true) hp (by simpa using ⟨f, ht, hf⟩) hc h hn

end Noesis.TelosScript
