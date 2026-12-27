import TelosApplications

/-!
# The testers and updaters that Telos reads

`((_ is C) x)` asks whether the constructor `C` made `x`, and `((_ update s) x y)` is `x` with the field `s` changed
to `y`. Telos finds `C` and `s` among the declarations.
-/

namespace Noesis.TelosTesters

set_option autoImplicit false

open Smtm SmtEval
open SmtLib.Syntax (SortScope)
open LogosTheories (Read Item)
open Telos (Node Op Kind TypeNode)
open Telos.Frontend
open Telos.Frontend.Elab (M Entry canon opTable resolveOp readArgs app)

attribute [local irreducible] opTable

open TelosState TelosNodes TelosTable TelosApply TelosFunctions TelosClashes TelosDatatypes TelosNames TelosAtoms TelosApplications
open TelosTables (Keeps)

attribute [local instance] TelosTheories.style

variable {W : Whole} {E : Env W} {l : Telos.Frontend.Elab.Scope} {xs : List Telos.Sexp} {rs : List Read}

/-- What Telos does with the declaration of the index. -/
def _root_.Noesis.TelosAtoms.Use.head : Use → Telos.Frontend.SmtOps.Head
  | .tester => .tester
  | .updater => .updater

set_option maxRecDepth 4000 in
theorem look_use (u : Use) : look u.word = [⟨u.word, 1, .exact u.arity, u.head⟩] := by cases u <;> rfl

/-- `((_ is C) x)` and `((_ update s) x y)` -/
theorem yields_use {u : Use} {f c y : String} {is : List Telos.Sexp} {i : Item} {r : Read} {vs : List LogosTheories.Variable}
    (hcanon : canon (unquote f) = u.word) (hc : NameOk c y) (his : is = [.atom (unquote c)])
    (hi : Serves W u (entries E.globals E.commands (key y)) i) (hr : i.applyTo vs rs = some r)
    {read : Telos.Frontend.Elab.Scope → (t : Telos.Sexp) → sizeOf t < sizeOf (Telos.Sexp.expr
      (.expr (.atom "_" :: .atom (unquote f) :: is) :: xs)) → M Node}
    {expand : (upto' : Nat) → upto' < E.commands → Telos.Frontend.Elab.Scope → Telos.Sexp → M Node}
    (hargs : List.Forall₂ (fun t r => ∀ ht, Yields E (read l t ht) (Shows · r)) xs rs)
    (hk : ∀ l t ht, Keeps (read l t ht) := by keeps) :
    Yields E (app E.commands l (.expr (.atom "_" :: .atom (unquote f) :: is)) xs read expand) (Shows · r) := by
  obtain ⟨e, g, h1, rfl, h2⟩ := hi
  simp only [LogosTheories.Item.applyTo] at hr
  split at hr <;> try contradiction
  rename_i hlen
  have hall : ∀ {P : (t : Telos.Sexp) → t ∈ xs → sizeOf t < sizeOf (Telos.Sexp.expr
      (.expr (.atom "_" :: .atom (unquote f) :: is) :: xs))},
      Yields E (readArgs xs fun t ht => read l t (P t ht)) (fun cs => List.Forall₂ Shows cs.toList rs) :=
    yields_readArgs (hargs.imp fun t r h ht => h _)
  have hsize : is.length = 1 := by rw [his]; rfl
  have harray : is.toArray = #[.atom (unquote c)] := by rw [his]
  unfold Telos.Frontend.Elab.app
  dsimp only
  split
  · contradiction
  · rename_i heq hread
    obtain ⟨-, h4⟩ := List.cons.inj (Telos.Sexp.expr.inj heq)
    obtain ⟨h5, rfl⟩ := List.cons.inj h4
    obtain rfl := Telos.Sexp.atom.inj h5
    obtain rfl := eq_of_heq hread
    rw [hcanon, opTable_look, look_use, ite_eq_right (by simp)]
    dsimp only
    refine yields_ite (fun h => absurd h (by simp [hsize])) fun _ => ?_
    refine hall.bind fun cs hcs => ?_
    split
    · rename_i d hd
      obtain rfl := resolve_one' hd
      unfold Telos.Frontend.Elab.opApp
      dsimp only
      rw [harray]
      have hes : Yields E (Telos.Frontend.Elab.globalEntries E.commands (canon (unquote c))) (· = [e]) := by
        rw [hc.canon, ← h1]
        exact yields_globalEntries _
      have h2 := h2 E hlen hcs hr
      cases u
      · refine hes.bind fun es hes => ?_
        subst hes
        refine yields_ite (fun _ => yields_fail) fun _ => ?_
        refine (yields_filterOne (P := (Shows · r)) ?_).bind fun ns hns => ?_
        · cases e <;> exact h2
        · obtain ⟨n, rfl, hn⟩ := hns
          exact yields_pure hn
      · refine yields_ite (fun _ => yields_fail) fun _ => hes.bind fun es hes => ?_
        subst hes
        refine (yields_filterOne (P := (Shows · r)) ?_).bind fun ns hns => ?_
        · cases e <;> exact h2
        · obtain ⟨n, rfl, hn⟩ := hns
          exact yields_pure hn
    · exact yields_throw
  · rename_i heq _
    exact absurd (List.cons.inj (Telos.Sexp.expr.inj heq)).1 (by simp)
  · rename_i h _
    exact (h _ _ _ rfl HEq.rfl).elim

end Noesis.TelosTesters
