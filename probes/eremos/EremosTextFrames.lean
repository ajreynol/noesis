import EremosFrames

/-!
# An operator on strings only adds nodes

Lean needs more steps than its usual limit to split a match on the names of these operators.
`run.sh` checks this module without that limit.
-/

namespace Noesis.EremosNodes

set_option autoImplicit false

open Smtm SmtEval
open Eremos (Node Op Srt Builder ReadM Global Item Locals WordUnary WordBinary TextOp)
open Eremos.Reader

/-- The nodes among the results. -/
def itemNodes : Item → List Nat
  | .term i => [i]
  | .regex _ => []

theorem keeps_textOperator {args : List Nat} {x : String} {is : List Item}
    (h : ∀ i, .term i ∈ is → i ∈ args) : Keeps args itemNodes (applyTextOperator x is) := by
  have same : ∀ {args x r s}, Keeps args oneNode (applyTextOperator.mkSame x r s) := by
    intro args x r s; unfold applyTextOperator.mkSame; keeps []
  have only : ∀ {args x a}, Keeps args itemNodes (applyTextOperator.constantOnly x a) := by
    intro args x a; unfold applyTextOperator.constantOnly; keeps []
  have chain : ∀ {args} {f : Eremos.Regex → Eremos.Regex → ReadM Nat} {rs},
    (∀ {args} r s, Keeps args oneNode (f r s)) →
      Keeps args oneNode (applyTextOperator.chainOf f rs) := by
    intro args f rs hf
    unfold applyTextOperator.chainOf
    exact .bind (.mapM (fun x => hf x.1 x.2) _) fun _ => keeps_and (by simp; grind)
  have term : ∀ {args} {m : ReadM Nat}, Keeps args oneNode m →
    Keeps args itemNodes (do return .term (← m)) := by
    intro args m hm
    exact .bind hm fun _ => .pure (by simp [itemNodes])
  have regex : ∀ {args r}, Keeps args itemNodes (pure (.regex r)) := .pure (by simp [itemNodes])
  unfold applyTextOperator
  dsimp only
  have ht : ∀ ts, (is.mapM fun | .term i => some i | .regex _ => none) = some ts → ∀ i ∈ ts,
    i ∈ args := by
    intro ts ht i hi
    refine h i ?_
    clear h
    induction is generalizing ts with
    | nil => cases ht; cases hi
    | cons j is ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at ht
      obtain ⟨k, hk, ts, ht, rfl⟩ := ht
      cases j with
      | term j =>
        cases hk
        rcases List.mem_cons.mp hi with rfl | hi
        · simp
        · exact List.mem_cons_of_mem _ (ih ts ht hi)
      | regex r => cases hk
  generalize (is.mapM fun | .term i => some i | .regex _ => none : Option (List Nat)) = ts at ht ⊢
  keeps [term, regex, same, only, chain, keeps_not, keeps_int, keeps_left, keeps_chain, keeps_le,
    keeps_simple, keeps_text, keeps_textOp, keeps_prefix, keeps_suffix]
  rename_i i hi
  exact ht _ rfl _ hi

end Noesis.EremosNodes
