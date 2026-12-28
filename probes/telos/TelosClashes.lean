import TelosTyping

/-!
# Functions with the name of an operator

A text may declare a function `is` or `set.insert`. For Noesis this hides the operator of that name.
Telos reads the operator too, and takes the first reading that has a type. We show that this is the
declared function: if the operator's reading has a type, then so do the arguments, and then the
function's reading has one as well. For that the arguments' types must be those that the function takes, and they
are, since valid types with the same sort are the same (`TelosTypes`).
-/

namespace Noesis.TelosClashes

set_option autoImplicit false

open Smtm SmtEval
open LogosTheories (Read)
open Telos (Node Op Kind TypeNode)
open Telos.Frontend
open Telos.Frontend.Elab (resolveOp isReading)
open TelosState TelosNodes TelosOperators TelosTable TelosApply TelosFunctions TelosTyping TelosTypes

attribute [local instance] TelosTheories.style

/-! ## Which names are covered -/

/-- The sort of a function with `k` arguments. -/
inductive Takes : Nat → TypeNode → Prop
  | result {T : TypeNode} : T.isFunction = false → Takes 0 T
  | argument {k : Nat} {A R : TypeNode} : Takes k R → Takes (k + 1) (.function A R)

/-- An operator declared so takes at least this many arguments. -/
def least (d : SmtOps.Decl) : Nat :=
  match d.head, d.arity with
  | .kind _, .exact n => n
  | .kind _, _ => 2
  | _, _ => 0

/-- Whether a function with `k` arguments can have the name `x` of an operator. The operator takes at least as many,
and one argument if there are none. With `is`, it is a tester. -/
def clashes (x : String) (k : Nat) : Bool :=
  x == "is" || (TelosTheories.builder x).isSome && (look x).all (fun d => decide (max k 1 ≤ least d)) &&
    !["and", "or", "+", "*"].contains x

theorem clashes_ok {x : String} {k : Nat} (h : clashes x k = true) : x = "is" ∨
    (∃ g, TelosTheories.builder x = some g) ∧ (∀ d ∈ look x, max k 1 ≤ least d) ∧ x ∉ ["and", "or", "+", "*"] := by
  unfold clashes at h
  rw [Bool.or_eq_true, beq_iff_eq] at h
  refine h.imp_right fun h => ?_
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨Option.isSome_iff_exists.mp h.1.1, h.1.2, by simpa using h.2⟩

theorem clashes_words {x : String} {k : Nat} (h : clashes x k = true) : x ∉ ["and", "or", "+", "*"] := by
  rcases clashes_ok h with rfl | h
  · decide
  · exact h.2.2

/-! ## The operator -/

set_option maxRecDepth 4000 in
theorem look_is : look "is" = [⟨"is", 1, .exact 1, .tester⟩] := by rfl

/-- An operator with too few arguments has no reading. -/
theorem opNode_least {x : String} {m : Nat} (h : ∀ d ∈ look x, m ≤ least d) {cs : List Node} (hl : cs.length < m) :
    opNode x cs = none := by
  cases hn : opNode x cs with
  | none => rfl
  | some n =>
    obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.mp hn
    have h3 := Nat.lt_of_lt_of_le hl (h d (mem_resolve h1))
    exfalso
    unfold least at h3
    unfold headNode at h2
    split at h3
    · rename_i _ _ k n hk ha
      rw [hk, ha] at h2
      simp only [combine, combineWith] at h2
      split at h2
      · omega
      · contradiction
    · rename_i _ _ k hk ha
      rw [hk] at h2
      simp only [combine] at h2
      unfold combineWith at h2
      rcases cs with _ | ⟨a, _ | ⟨b, cs⟩⟩
      · split at h2 <;> simp_all [LogosTheories.leftAssoc, LogosTheories.rightAssoc]
      · split at h2 <;> simp_all [LogosTheories.leftAssoc, LogosTheories.rightAssoc]
      · simp only [List.length_cons] at h3
        omega
    · omega

/-! ## The function -/

/-- An argument with a type has the type that the function takes, after the cast. -/
theorem cast_typed {A : TypeNode} {c : Node} {a : Read} (hA : A.valid = true) (hc : Shows c a) (ht : Typed c)
    (hs : A.asTy = LogosTheories.castSort A.asTy a.sort) : (castTo A c).checkedType = some A := by
  obtain ⟨T, hT⟩ := ht
  obtain ⟨hg, h1⟩ := hc T hT
  rw [← h1] at hs
  have harg : Arg c T := ⟨hT, fun i hi => hg.numeral i (hg.term.symm.trans hi)⟩
  unfold castTo
  by_cases hr : A = .real
  · subst hr
    rw [ite_eq_left rfl, (realNode_arg harg).1.type]
    by_cases hi : T = .integer
    · subst hi; rfl
    · rw [realType, ite_eq_right hi]
      refine congrArg some (asTy_inj (checked_valid hT) hA ?_)
      unfold LogosTheories.castSort at hs
      split at hs
      · rename_i h2
        exact absurd (asTy_int.mp h2.2) hi
      · exact hs.symm
  · rw [ite_eq_right hr, hT]
    refine congrArg some (asTy_inj (checked_valid hT) hA ?_)
    unfold LogosTheories.castSort at hs
    split at hs
    · rename_i h2
      exact absurd (asTy_real.mp h2.1) hr
    · exact hs.symm

/-- **A declared function has a type where it is applied to typed arguments** and Noesis reads it. -/
theorem applied_typed : ∀ {k : Nat} {F : TypeNode} {cs : List Node} {rs : List Read} {f r : Read}, Takes k F → F.valid = true →
    f.sort = F.asTy → List.Forall₂ Shows cs rs → (∀ c ∈ cs, Typed c) → LogosTheories.applyAll f rs = some r →
    k ≤ cs.length → ∃ ts T, (castList F cs).mapM Node.checkedType = some ts ∧
      Node.Checked.applyArgs F ts = some T ∧ T.isFunction = false
  | 0, F, [], _, _, _, .result h, _, _, .nil, _, _, _ => by
    refine ⟨[], F, by rw [castList_nil]; rfl, ?_, h⟩
    unfold Node.Checked.applyArgs
    cases F <;> rfl
  | 0, F, c :: cs, _, f, _, .result h, _, hf, .cons _ _, _, hr, _ => by
    simp only [LogosTheories.applyAll, hf] at hr
    split at hr
    · rename_i hF
      cases F <;> contradiction
    · contradiction
  | k + 1, _, [], _, _, _, .argument _, _, _, _, _, _, hl => by simp at hl
  | k + 1, .function A R, c :: cs, _, f, r, .argument hR, hv, hf, .cons (l₂ := rs) (b := a) hc hcs, ht, hr, hl => by
    simp only [TypeNode.valid, Bool.and_eq_true] at hv
    simp only [LogosTheories.applyAll, hf, TypeNode.asTy] at hr
    split at hr <;> try contradiction
    rename_i h1
    obtain ⟨ts, T, h2, h3, h4⟩ := applied_typed hR hv.2 rfl hcs (fun d hd => ht d (by simp [hd])) hr (by simpa using hl)
    refine ⟨A :: ts, T, ?_, ?_, h4⟩
    · rw [castList, List.mapM_cons, cast_typed hv.1.2 hc (ht c (by simp)) h1.1, h2]
      rfl
    · rw [Node.Checked.applyArgs, beq_self_eq_true, ite_eq_left rfl]
      exact h3

theorem declared_reading {k : Nat} {y : String} {F : TypeNode} (hF : Takes k F) (hv : F.valid = true) {cs : List Node} {rs : List Read}
    {f r : Read} (hf : Shows (.var y F) f) (hcs : List.Forall₂ Shows cs rs) (ht : ∀ c ∈ cs, Typed c)
    (hr : LogosTheories.applyAll f rs = some r) (hn : cs ≠ []) (hl : k ≤ cs.length) :
    isReading (castNode (.node .APPLY_UF (.var y F)) cs.toArray) = true := by
  have h1 : (Node.var y F).checkType = .symbol F := by
    rw [Node.checkType.eq_def]
    dsimp only
    rw [ite_eq_left hv]
  have h2 : (Node.var y F).checkedType = some F := by rw [Node.checkedType, h1]; rfl
  obtain ⟨ts, T, h3, h4, h5⟩ := applied_typed hF hv (hf F h2).2.symm hcs ht hr hl
  have h6 : (Node.app (.node .APPLY_UF (.var y F)) (castList F cs).toArray).checkedType = some T := by
    rw [Node.checkedType, checkType_app]
    dsimp only
    unfold Node.Checked.termApp
    rw [show ((castList F cs).map Node.checkType).mapM Node.Checked.type? = some ts by rw [List.mapM_map]; exact h3, h1]
    simp only [beq_self_eq_true, ite_true]
    cases ts with
    | nil =>
      have h7 : castList F cs = [] := List.length_eq_zero_iff.mp (List.Forall₂.length_eq (mapM_types h3))
      cases cs with
      | nil => contradiction
      | cons c cs => cases F <;> contradiction
    | cons t ts =>
      change (Node.Checked.ofType (Node.Checked.applyArgs F (t :: ts))).type? = _
      rw [h4]
      rfl
  unfold isReading
  rw [castNode_uf h2, h6]
  cases T <;> first | rfl | contradiction

/-- A function with `k` arguments and no function as a result takes no more. -/
theorem applied_most : ∀ {k : Nat} {F : TypeNode} {rs : List Read} {f r : Read}, Takes k F → f.sort = F.asTy →
    LogosTheories.applyAll f rs = some r → rs.length ≤ k
  | _, _, [], _, _, _, _, _ => Nat.zero_le _
  | 0, F, a :: rs, f, _, .result h, hf, hr => by
    simp only [LogosTheories.applyAll, hf] at hr
    split at hr
    · rename_i hF
      cases F <;> contradiction
    · contradiction
  | k + 1, .function A R, a :: rs, f, r, .argument hR, hf, hr => by
    simp only [LogosTheories.applyAll, hf, TypeNode.asTy] at hr
    split at hr <;> try contradiction
    exact Nat.succ_le_succ (applied_most hR rfl hr)

/-! ## The two together -/

/-- The first of two readings is the one, if it is typed where the other is. -/
theorem resolve_first {m : Node} {op : Option Node} (h : ∀ n, op = some n → isReading n = true → isReading m = true) :
    Telos.Frontend.Elab.resolve ([m] ++ op.toList) = some m := by
  cases op with
  | none => rfl
  | some n =>
    change ([m, n].find? isReading <|> [m, n].head?) = some m
    rw [List.find?_cons, List.find?_cons, List.find?_nil]
    cases hm : isReading m with
    | true => rfl
    | false =>
      cases hn : isReading n with
      | true => rw [h n rfl hn] at hm; contradiction
      | false => rfl

theorem reading_typed {n : Node} (h : isReading n = true) : Typed n := by
  unfold isReading at h
  split at h
  · contradiction
  · contradiction
  · exact ⟨_, ‹_›⟩

end Noesis.TelosClashes
