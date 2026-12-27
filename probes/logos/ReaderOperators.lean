import ReaderTerms

/-!
# Logos terms for the operators of the theories

Every operator that `Theories.lean` gives a meaning to has a Logos term in
`ReaderTerms.lean`. We prove here that the term evaluates to that meaning.
-/

namespace Noesis.LogosTheories

set_option autoImplicit false
-- `Style` is an instance with no parameters, so it is given wherever it is needed.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

open Smtm SmtEval
open SmtLib (Literal symbolName literalValue)

variable {M W : SmtModel} [Style]

/-! ## The operators -/

theorem Builds.minus : Builds M minus minusTerm where
  eval {W ts t} hW hts ht := by
    rcases ts with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [minusTerm, leftAssoc] at ht
    · simp only [minusTerm, Option.some.injEq] at ht
      simp only [LogosTheories.minus, List.map_cons, List.map_nil, ← ht]
      rfl
    · change leftAssoc .neg (a :: b :: rest) = some t at ht
      exact Builds.leftAssoc_eval (g := .neg) (f := fun _ => __smtx_model_eval__)
        (fun _ _ _ _ => rfl) hW ht
  sort {ts ts' t} hs ht := by
    rcases ts with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [minusTerm, leftAssoc] at ht
    · simp only [minusTerm, Option.some.injEq] at ht
      obtain ⟨a', _, rfl, ha, hr⟩ := sortsOf_cons hs
      obtain rfl := sortsOf_nil hr
      exact ⟨_, rfl, by simp only [← ht, __smtx_typeof, ha]⟩
    · obtain ⟨t', ht', hT⟩ := Builds.leftAssoc_sort (g := .neg)
        (fun _ _ _ _ ha hb => by simp only [__smtx_typeof, ha, hb]) hs ht
      obtain ⟨a', _, rfl, ha, hr⟩ := sortsOf_cons hs
      obtain ⟨b', _, rfl, hb, hr⟩ := sortsOf_cons hr
      exact ⟨t', ht', hT⟩

theorem Builds.select : Builds M (LogosTheories.binary LogosTheories.select) selectTerm where
  eval {W ts t} hW hts ht := by
    rcases ts with _ | ⟨a, _ | ⟨i, _ | ⟨_, _⟩⟩⟩ <;>
      simp only [selectTerm, sortsOf, List.map_nil, List.map_cons, reduceCtorEq] at ht
    · split at ht <;> simp_all
    · split at ht <;> try contradiction
      rename_i T U I a' i' hs hts'
      simp only [List.cons.injEq, and_true] at hs hts'
      obtain ⟨ha, rfl⟩ := hs
      obtain ⟨rfl, rfl⟩ := hts'
      obtain rfl := Option.some.inj ht
      have hv := (eval_type hW.wf (hts a (by simp))).trans ha
      simp only [LogosTheories.binary, LogosTheories.binaryIn, LogosTheories.select, List.map_cons,
        List.map_nil, hv, ← cast_eval hW.wf T (hts i (by simp))]
      rfl
    · split at ht <;> simp_all
  sort {ts ts' t} hs ht := by
    rcases ts with _ | ⟨a, _ | ⟨i, _ | ⟨_, _⟩⟩⟩
    · simp [selectTerm] at ht
    · simp [selectTerm] at ht
    · obtain ⟨a', _, rfl, ha, hr⟩ := sortsOf_cons hs
      obtain ⟨i', _, rfl, hi, hr⟩ := sortsOf_cons hr
      obtain rfl := sortsOf_nil hr
      simp only [selectTerm, sortsOf, List.map_nil, List.map_cons] at ht ⊢
      split at ht <;> try contradiction
      rename_i T U I b j hs hts'
      simp only [List.cons.injEq, and_true] at hs hts'
      obtain ⟨hm, rfl⟩ := hs
      obtain ⟨rfl, rfl⟩ := hts'
      obtain rfl := Option.some.inj ht
      simp only [hm]
      refine ⟨_, rfl, ?_⟩
      have hc := cast_sort T i
      have hc' := cast_sort T i'
      rw [← hi] at hc'
      simp only [__smtx_typeof, hc, hc', ← ha]
    · simp [selectTerm] at ht

theorem Builds.store : Builds M (LogosTheories.ternary LogosTheories.store) storeTerm where
  eval {W ts t} hW hts ht := by
    rcases ts with _ | ⟨a, _ | ⟨i, _ | ⟨e, _ | ⟨_, _⟩⟩⟩⟩
    · simp [storeTerm] at ht
    · simp [storeTerm] at ht
    · simp [storeTerm] at ht
    · simp only [storeTerm, sortsOf, List.map_nil, List.map_cons] at ht
      split at ht <;> try contradiction
      rename_i T U I E b j f hs hts'
      simp only [List.cons.injEq, and_true] at hs hts'
      obtain ⟨ha, rfl, rfl⟩ := hs
      obtain ⟨rfl, rfl, rfl⟩ := hts'
      obtain rfl := Option.some.inj ht
      have hv := (eval_type hW.wf (hts a (by simp))).trans ha
      simp only [LogosTheories.ternary, LogosTheories.store, List.map_cons, List.map_nil, hv,
        ← cast_eval hW.wf T (hts i (by simp)), ← cast_eval hW.wf U (hts e (by simp))]
      rfl
    · simp [storeTerm] at ht
  sort {ts ts' t} hs ht := by
    rcases ts with _ | ⟨a, _ | ⟨i, _ | ⟨e, _ | ⟨_, _⟩⟩⟩⟩
    · simp [storeTerm] at ht
    · simp [storeTerm] at ht
    · simp [storeTerm] at ht
    · obtain ⟨a', _, rfl, ha, hr⟩ := sortsOf_cons hs
      obtain ⟨i', _, rfl, hi, hr⟩ := sortsOf_cons hr
      obtain ⟨e', _, rfl, he, hr⟩ := sortsOf_cons hr
      obtain rfl := sortsOf_nil hr
      simp only [storeTerm, sortsOf, List.map_nil, List.map_cons] at ht ⊢
      split at ht <;> try contradiction
      rename_i T U I E b j f hs hts'
      simp only [List.cons.injEq, and_true] at hs hts'
      obtain ⟨hm, rfl, rfl⟩ := hs
      obtain ⟨rfl, rfl, rfl⟩ := hts'
      obtain rfl := Option.some.inj ht
      simp only [hm]
      refine ⟨_, rfl, ?_⟩
      have hc := cast_sort T i
      have hc' := cast_sort T i'
      have hd := cast_sort U e
      have hd' := cast_sort U e'
      rw [← hi] at hc'
      rw [← he] at hd'
      simp only [__smtx_typeof, hc, hc', hd, hd', ← ha]
    · simp [storeTerm] at ht

theorem Builds.ite : Builds M ite iteTerm where
  eval {W ts t} hW hts ht := by
    rcases ts with _ | ⟨c, ts⟩
    · simp [iteTerm] at ht
    change LogosTheories.arith (LogosTheories.binary (__smtx_model_eval_ite (__smtx_model_eval W c)))
      M (ts.map (__smtx_model_eval W)) = _
    refine arith_eval hW.wf ?_ (fun a ha => hts a (by simp [ha])) ht
    intro ts t _ ht
    rcases ts with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [binaryTerm] at ht
    simp [LogosTheories.binary, LogosTheories.binaryIn, ← ht, __smtx_model_eval]
  sort {ts ts' t} hs ht := by
    rcases ts with _ | ⟨c, ts⟩
    · simp [iteTerm] at ht
    obtain ⟨c', ts', rfl, hc, hr⟩ := sortsOf_cons hs
    refine arith_sort ?_ hr ht
    intro ts ts' t hs ht
    rcases ts with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [binaryTerm] at ht
    obtain ⟨a', _, rfl, ha, hr⟩ := sortsOf_cons hs
    obtain ⟨b', _, rfl, hb, hr⟩ := sortsOf_cons hr
    obtain rfl := sortsOf_nil hr
    exact ⟨_, rfl, by simp only [← ht, __smtx_typeof, hc, ha, hb]⟩

private theorem emptySeq_eval (W : SmtModel) (T : SmtType) :
    __smtx_model_eval W (emptySeqTerm T) = emptySeq T := by
  unfold emptySeqTerm
  split
  · rfl
  · rfl
  · cases T <;> simp_all [emptySeq, __smtx_model_eval]

private theorem emptySet_eval (W : SmtModel) (T : SmtType) :
    __smtx_model_eval W (emptySetTerm T) = emptySet T := by
  cases T <;> rfl

private theorem bits_eval (n : Nat → Int) (W : SmtModel) (T : SmtType) :
    __smtx_model_eval W (bitsTerm n T) = bits n T := by
  cases T <;> rfl

private theorem number_eval (n : Int) (W : SmtModel) (T : SmtType) :
    __smtx_model_eval W (numberTerm n T) = number n T := by
  cases T <;> rfl

theorem div_eval : Evals2 M div .div := by
  intro W a b hW
  simp only [__smtx_model_eval, div, hW.apply]
  rw [hW.reserved _ _ (by decide)]

theorem mod_eval : Evals2 M mod .mod := by
  intro W a b hW
  simp only [__smtx_model_eval, mod, hW.apply]
  rw [hW.reserved _ _ (by decide)]

theorem divide_eval : Evals2 M divide .qdiv := by
  intro W a b hW
  simp only [__smtx_model_eval, divide, hW.apply]
  rw [hW.reserved _ _ (by decide)]

private theorem nth_eval : Evals2 M __smtx_seq_nth .seq_nth := by
  intro W a b hW
  have h (s n T) : __smtx_seq_nth_wrong W s n T = __smtx_seq_nth_wrong M s n T := by
    cases T <;> simp only [__smtx_seq_nth_wrong]
    rw [hW.reserved _ _ (by decide)]
  simp only [__smtx_model_eval]
  cases __smtx_model_eval W a <;> cases __smtx_model_eval W b <;> simp only [__smtx_seq_nth, h]

private theorem choose_eval (W : SmtModel) (s : SmtTerm) (hW : Near M W) (hs : typed s) :
    __smtx_model_eval W (chooseTerm (__smtx_typeof s) s) = choose M (__smtx_model_eval W s) := by
  simp only [chooseTerm, choose, __smtx_model_eval, emptySet_eval, eval_type hW.wf hs]
  generalize __smtx_model_eval W s = v
  generalize emptySet _ = e
  have h : W = { W with usortDom := M.usortDom } := by rw [← hW.domain]
  rw [h]
  cases v <;> cases e <;> rfl

theorem toRealOp_eval (W : SmtModel) (a : SmtTerm) (hW : model_wf W) (ha : typed a) :
    __smtx_model_eval W (if __smtx_typeof a = .Real then a else .to_real a) =
      __smtx_to_real_coerce (__smtx_model_eval W a) := by
  have hT := eval_type hW ha
  split
  · rename_i h
    rw [h] at hT
    obtain ⟨r, hr⟩ := real_value_canonical hT
    simp [hr, __smtx_to_real_coerce]
  · rename_i h
    simp only [__smtx_model_eval]
    cases he : __smtx_model_eval W a <;> simp [__smtx_model_eval_to_real, __smtx_to_real_coerce]
    rw [he] at hT
    exact h (by simp [← hT, __smtx_typeof_value])

/-- Two tables that list the same operators in the same order, and agree on each. -/
abbrev TablesAgree (M : SmtModel) :=
  List.Forall₂ fun (f : String × Meaning) (g : String × Builder) => f.1 = g.1 ∧ Builds M f.2 g.2

private theorem agree_cons {x : String} {f : Meaning} {g : Builder} {fs : List (String × Meaning)}
    {gs : List (String × Builder)} (h : Builds M f g) (hs : TablesAgree M fs gs) :
    TablesAgree M ((x, f) :: fs) ((x, g) :: gs) := .cons ⟨rfl, h⟩ hs

/-- The sort of an operator's term is a function of the sorts of its arguments. -/
local macro "sorts" : tactic =>
  `(tactic| (try unfold Sorts1
             try unfold Sorts2
             try unfold Sorts3
             intros
             simp only [__smtx_typeof, *]))

-- Match the ways to combine arguments by name, without unfolding them.
attribute [local irreducible] constant unaryIn binaryIn binary ternary left right chain nary arith
  minus ite constantTerm unaryTerm sortedTerm binaryTerm ternaryTerm leftTerm rightTerm chainTerm
  pairwiseTerm naryTerm arithTerm iteTerm minusTerm selectTerm storeTerm
  orOne orOneTerm

set_option maxHeartbeats 1000000 in
-- One proof for each of the operators.
theorem operators_agree (M : SmtModel) : TablesAgree M operators builders := by
  unfold operators builders
  repeat' apply agree_cons
  all_goals first
    | exact List.Forall₂.nil
    | exact Builds.constant fun _ => rfl
    | exact Builds.unary (fun _ _ => rfl) (by sorts)
    | exact Builds.binary (fun _ _ _ => rfl) (by sorts)
    | exact Builds.ternary (fun _ _ _ _ => rfl) (by sorts)
    | exact Builds.right (fun _ _ _ => rfl) (by sorts)
    | exact Builds.left (fun _ _ _ => rfl) (by sorts)
    | exact Builds.chain (fun _ _ _ => rfl) (by sorts)
    | exact Builds.nary (fun _ _ _ => rfl) (fun _ _ => rfl) (by sorts)
    | exact Builds.nary (fun _ _ _ => rfl) (bits_eval _) (by sorts)
    | exact Builds.nary (fun _ _ _ => rfl) emptySeq_eval (by sorts)
    | exact Builds.orOne (Builds.nary (fun _ _ _ => rfl) (fun _ _ => rfl) (by sorts)) and_unit
    | exact Builds.orOne (Builds.nary (fun _ _ _ => rfl) (fun _ _ => rfl) (by sorts)) or_unit
    | exact Builds.orOne (Builds.arith (Builds.nary (fun _ _ _ => rfl) (number_eval _) (by sorts)))
        plus_unit
    | exact Builds.orOne (Builds.arith (Builds.nary (fun _ _ _ => rfl) (number_eval _) (by sorts)))
        mult_unit
    | exact Builds.arith (Builds.chain (fun _ _ _ => rfl) (by sorts))
    | exact Builds.arith (Builds.pairwise (fun _ _ _ => rfl) (by sorts))
    | exact Builds.arith Builds.minus
    | exact Builds.ite
    | exact Builds.select
    | exact Builds.store
    | exact Builds.divide divide_eval (by sorts)
    | exact tuple_agrees M
    | exact Builds.leftIn div_eval (by sorts)
    | exact Builds.binaryIn mod_eval (by sorts)
    | exact Builds.binaryIn nth_eval (by sorts)
    | exact Builds.sorted choose_eval (by intros; dsimp only [chooseTerm]; simp only [__smtx_typeof, *])
    | exact Builds.sorted (fun W a hW => toRealOp_eval W a hW.wf)
        (by intros; split <;> simp only [__smtx_typeof, *])
    | exact Builds.sorted (fun W a hW ha => by
        simp only [reduceAnd, eval_type hW.wf ha, ← bits_eval _ W]; rfl) (by sorts)
    | exact Builds.sorted (fun W a hW ha => by
        simp only [reduceOr, eval_type hW.wf ha, ← bits_eval _ W]; rfl) (by sorts)
    | exact Builds.sorted (fun W a hW ha => by
        simp only [eval_type hW.wf ha, ← emptySet_eval W]; rfl) (by sorts)
    | exact Builds.sorted (fun W a hW ha => by simp only [← choose_eval W a hW ha]; rfl)
        (by intros; simp only [chooseTerm, __smtx_typeof, *])

/-- Look the same operator up in both tables. -/
theorem builder_agrees {x : String} {g : Builder} (M : SmtModel) (h : builders.lookup x = some g) :
    ∃ f, operators.lookup x = some f ∧ Builds M f g := by
  have := operators_agree M
  generalize operators = fs at this
  generalize builders = gs at this h
  induction this with
  | nil => simp at h
  | @cons f g' fs gs hfg _ ih =>
    obtain ⟨x', f⟩ := f
    obtain ⟨y, g'⟩ := g'
    obtain ⟨rfl, ha⟩ := hfg
    simp only [List.lookup_cons] at h ⊢
    split at h
    · obtain rfl := Option.some.inj h
      exact ⟨f, by simp_all, ha⟩
    · obtain ⟨f', hf', ha'⟩ := ih h
      exact ⟨f', by simp_all, ha'⟩

/-- A name that is no operator here has no meaning either. -/
theorem builder_none {x : String} (h : builders.lookup x = none) : operators.lookup x = none := by
  have := operators_agree default
  generalize operators = fs at this
  generalize builders = gs at this h
  induction this with
  | nil => rfl
  | @cons f g' fs gs hfg _ ih =>
    obtain ⟨x', f⟩ := f
    obtain ⟨y, g'⟩ := g'
    obtain ⟨rfl, ha⟩ := hfg
    simp only [List.lookup_cons] at h ⊢
    split at h <;> try contradiction
    exact ih h

theorem indexed_agrees {f : String} {is : List String} {g : Builder} (M : SmtModel)
    (h : indexedTerm f is = some g) : ∃ m, indexed f is = some m ∧ Builds M m g := by
  simp only [indexedTerm, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, h⟩ := h
  simp only [indexed, hx, Option.bind_eq_bind, Option.bind_some]
  generalize numerals is = ns at h ⊢
  split at h
  case h_9 =>
    split at h <;> try contradiction
    rename_i hi
    obtain rfl := Option.some.inj h
    exact ⟨_, ite_eq_right hi, Builds.unary (fun _ _ => rfl) (by sorts)⟩
  case h_12 | h_13 =>
    obtain rfl := Option.some.inj h
    exact ⟨_, rfl, ofTuple_agrees M _ _⟩
  case h_14 =>
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_, by rw [hn]; rfl, Builds.constant fun _ => rfl⟩
  case h_15 =>
    obtain ⟨⟨w, n⟩, hn, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨LogosTheories.constant (.Binary w n), ?_, Builds.constant fun _ => rfl⟩
    split <;> simp_all
  all_goals
    obtain rfl := Option.some.inj h
    exact ⟨_, rfl, Builds.unary (fun _ _ => rfl) (by sorts)⟩

theorem qualified_agrees {f : String} {T : SmtType} {g : Builder} (M : SmtModel)
    (h : qualifiedTerm f T = some g) : ∃ m, qualified f T = some m ∧ Builds M m g := by
  simp only [qualifiedTerm, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, h⟩ := h
  simp only [qualified, hx, Option.bind_eq_bind, Option.bind_some]
  split at h <;> try contradiction
  all_goals obtain rfl := Option.some.inj h
  · exact ⟨_, rfl, Builds.constant fun W => emptySeq_eval W _⟩
  · exact ⟨_, rfl, Builds.constant fun W => emptySet_eval W _⟩

theorem literal_eval {l : Literal} {t : SmtTerm} (h : literalTerm l = some t) (W : SmtModel) :
    literal l = some (__smtx_model_eval W t) := by
  cases l with
  | string codes =>
    simp only [literalTerm] at h
    split at h <;> try contradiction
    rename_i hv
    obtain rfl := Option.some.inj h
    simp only [literal, hv, ↓reduceIte]
    rfl
  | _ => obtain rfl := Option.some.inj h; rfl

/-! ## Dialects -/

/-! ## The order of the datatypes in a block -/

/-- Whether some constructor needs no datatype of its block but those in `placed`. -/
def ready (placed : List (native_String × SmtDatatype)) : SmtDatatype → Bool
  | .null => false
  | .sum c rest => fieldsReady c || ready placed rest
where
  fieldsReady : SmtDatatypeCons → Bool
    | .unit => true
    | .cons (.TypeRef x) c => placed.any (·.1 = x) && fieldsReady c
    | .cons _ c => fieldsReady c

/-- As Logos's parser does it: put all that are ready before those in `placed`, and repeat. -/
def inRounds : (fuel : Nat) → (placed rest : List (native_String × SmtDatatype)) →
    List (native_String × SmtDatatype)
  | 0, placed, rest => rest ++ placed
  | n + 1, placed, rest =>
    inRounds n (rest.filter (fun d => ready placed d.2) ++ placed)
      (rest.filter fun d => !ready placed d.2)

theorem inRounds_perm : ∀ n placed rest, (inRounds n placed rest).Perm (rest ++ placed)
  | 0, _, _ => .refl _
  | n + 1, placed, rest => by
    refine (inRounds_perm n _ _).trans ?_
    rw [← List.append_assoc]
    exact (List.perm_append_comm.trans (List.filter_append_perm _ rest)).append_right placed

/-- How a checker writes the terms that it reads. Its operators may be other terms than those of
`builders`, but we prove that they have the meanings of `Theories.lean`. -/
class Dialect extends Style, BlockOrder where
  builder : String → Option Builder
  /-- The same for an operator that is outside of all quantifiers. -/
  outerBuilder : String → Option Builder
  /-- The same for an operator that is a whole assertion. -/
  assertedBuilder : String → Option Builder
  indexedBuilder : String → List String → Option Builder
  /-- The same for `(as f S)`. -/
  qualifiedBuilder : String → SmtType → Option Builder
  /-- How often at most a term repeats its arguments, given the operator, its indices and how many
  arguments it has. This is for the size of terms, and nothing is proved of it. -/
  copies : String → List String → Nat → Nat
  /-- `forall` is an operator and `exists` is its dual, not the other way round. -/
  primitiveForall : Bool
  /-- A variable is named by how many are bound outside it, not by its name in the file. -/
  numbersVariables : Bool
  builder_agrees : ∀ {x g}, builder x = some g → ∀ M,
    ∃ f, operators.lookup x = some f ∧ Builds M f g
  outerBuilder_agrees : ∀ {x g}, outerBuilder x = some g → ∀ M,
    ∃ f, operators.lookup x = some f ∧ Builds M f g
  assertedBuilder_agrees : ∀ {x g}, assertedBuilder x = some g → ∀ M,
    ∃ f, operators.lookup x = some f ∧ Builds M f g
  indexedBuilder_agrees : ∀ {f is g}, indexedBuilder f is = some g → ∀ M,
    ∃ m, indexed f is = some m ∧ Builds M m g
  qualifiedBuilder_agrees : ∀ {f T g}, qualifiedBuilder f T = some g → ∀ M,
    ∃ m, qualified f T = some m ∧ Builds M m g

/-- The terms that Logos translates CPC to. -/
@[reducible] def cpc (style : Style) : Dialect where
  toStyle := style
  order block := inRounds block.length [] block
  perm block := by simpa using inRounds_perm block.length [] block
  builder := (builders.lookup ·)
  outerBuilder := (builders.lookup ·)
  assertedBuilder := (builders.lookup ·)
  indexedBuilder := indexedTerm
  qualifiedBuilder := qualifiedTerm
  copies x _ n := if x = "tuple" then (List.range n).foldl (fun k i => k * (i + 1)) 1 else 1
  primitiveForall := false
  numbersVariables := false
  builder_agrees h M := LogosTheories.builder_agrees M h
  outerBuilder_agrees h M := LogosTheories.builder_agrees M h
  assertedBuilder_agrees h M := LogosTheories.builder_agrees M h
  indexedBuilder_agrees h M := indexed_agrees M h
  qualifiedBuilder_agrees h M := qualified_agrees M h

end Noesis.LogosTheories
