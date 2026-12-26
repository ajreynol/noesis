import TelosApplications

/-!
# The testers that Telos reads

`((_ is C) x)` asks whether the constructor `C` made `x`. Telos finds `C` among the declarations.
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

open TelosState TelosNodes TelosTable TelosApply TelosFunctions TelosDatatypes TelosNames TelosAtoms TelosApplications

attribute [local instance] TelosTheories.style

variable {E : Env} {l : Telos.Frontend.Elab.Scope} {xs : List Telos.Sexp} {rs : List Read}

set_option maxRecDepth 4000 in
theorem look_is : look "is" = [⟨"is", 1, .exact 1, .tester⟩] := by rfl

theorem tester_node (T : TypeNode) (j : Nat) (cs : Array Node) :
    castNode (.node .APPLY_TESTER (.const (.dtCons T j))) cs = part .APPLY_TESTER (.dtCons T j) cs.toList := rfl

/-- `((_ is C) x)` -/
theorem yields_tester {f c y : String} {is : List Telos.Sexp} {i : Item} {r : Read} {vs : List LogosTheories.Variable}
    (hcanon : canon (unquote f) = "is") (hc : NameOk c y) (his : is = [.atom (unquote c)])
    (hi : Tests (entries E.globals E.commands (key y)) i) (hr : i.applyTo vs rs = some r)
    {read : Telos.Frontend.Elab.Scope → (t : Telos.Sexp) → sizeOf t < sizeOf (Telos.Sexp.expr
      (.expr (.atom "_" :: .atom (unquote f) :: is) :: xs)) → M Node}
    {expand : (upto' : Nat) → upto' < E.commands → Telos.Frontend.Elab.Scope → Telos.Sexp → M Node}
    (hargs : List.Forall₂ (fun t r => ∀ ht, Yields E (read l t ht) (Shows · r)) xs rs) :
    Yields E (app E.commands l (.expr (.atom "_" :: .atom (unquote f) :: is)) xs read expand) (Shows · r) := by
  obtain ⟨T, j, g, h1, rfl, h2⟩ := hi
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
  · rename_i heq _
    obtain ⟨-, h4⟩ := List.cons.inj (Telos.Sexp.expr.inj heq)
    obtain ⟨h5, rfl⟩ := List.cons.inj h4
    obtain rfl := Telos.Sexp.atom.inj h5
    rw [hcanon, opTable_look, look_is, ite_eq_right (by simp)]
    dsimp only
    refine yields_ite (fun h => absurd h (by simp [hsize])) fun _ => ?_
    refine hall.bind fun cs hcs => ?_
    split
    · rename_i d hd
      obtain rfl := resolve_one' hd
      unfold Telos.Frontend.Elab.opApp
      dsimp only
      rw [harray]
      refine Yields.bind (x := Telos.Frontend.Elab.globalEntries E.commands (canon (unquote c)))
        (by rw [hc.canon]; exact yields_globalEntries _) fun es hes => ?_
      rw [hes, h1]
      refine yields_ite (fun _ => yields_fail) fun _ => ?_
      refine (yields_filterOne (b := part .APPLY_TESTER (.dtCons T j) cs.toList) ?_).bind fun ns hns => ?_
      · exact Yields.map ((yields_mkApp _ _).mono fun m hm => by rw [hm, tester_node])
      · subst hns
        exact yields_pure (h2 hlen hcs hr)
    · exact yields_throw
  · rename_i heq _
    exact absurd (List.cons.inj (Telos.Sexp.expr.inj heq)).1 (by simp)
  · rename_i h _
    exact (h _ _ _ rfl HEq.rfl).elim

end Noesis.TelosTesters
