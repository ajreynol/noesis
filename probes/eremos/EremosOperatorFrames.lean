import EremosFrames

/-!
# An operator only adds nodes

Lean needs more steps than its usual limit to split a match on the names of all the operators.
`run.sh` checks this module without that limit.
-/

namespace Noesis.EremosNodes

set_option autoImplicit false

open Smtm SmtEval
open Eremos (Node Op Srt Builder ReadM Global Item Locals WordUnary WordBinary TextOp)
open Eremos.Reader

theorem keeps_operator {args : List Nat} {x : String} {is : List Nat} (h : ∀ i ∈ is, i ∈ args) :
    Keeps args oneNode (applyOperator x is) := by
  have key : ∀ {c : Prop} [Decidable c] {f : List Nat → ReadM Nat},
    (∀ as, Keeps (allNodes as ++ args) oneNode (f as)) →
      Keeps args oneNode (if c then pure is >>= f else mixed is x >>= f) := by
    intro c _ f hf
    split
    · exact .bind (.pure (by simpa using h)) hf
    · exact .bind (keeps_mixed h) hf
  unfold applyOperator
  refine key fun as => ?_
  clear key h
  keeps [keeps_mixed, keeps_reals, keeps_not, keeps_int, keeps_left, keeps_and, keeps_chain,
    keeps_add, keeps_mul, keeps_sub, keeps_neg, keeps_lt, keeps_le, keeps_ratio, keeps_divMod,
    keeps_distinct, keeps_toReal, keeps_real, keeps_isReal, keeps_width, keeps_unary, keeps_binary,
    keeps_wordLe, keeps_signedLt, keeps_signedLe, keeps_shift, keeps_signedDiv, keeps_signedRem,
    keeps_signedMod, keeps_negative, keeps_word]
  rename_i a init heq
  exact List.mem_append_left _ (List.mem_reverse.mp (by rw [heq]; simp))

end Noesis.EremosNodes
