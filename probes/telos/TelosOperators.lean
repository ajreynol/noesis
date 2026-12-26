import TelosNodes

/-!
# The operators that Telos reads

Telos has a table of operators. For each that Noesis reads, except those of tuples, both build
the same term (`operators_right`). Here is also where Telos casts integers to reals.
-/

namespace Noesis.TelosOperators

set_option autoImplicit false

open Eo Smtm SmtEval
open Telos (Node Op Kind TypeNode AppShape)
open Telos.Frontend (SmtOps.Arity SmtOps.Decl SmtOps.Head)
open Telos.Frontend.Elab (resolveOp opTable)
open LogosTheories (Builder toRealTerm arithTerm toReals)
open TelosState TelosNodes
open TelosTheories (unmixed)

attribute [local instance] TelosTheories.style

/-! ## Casts -/

theorem arg_int {c : Node} {T : TypeNode} (h : Arg c T) : isInt c = decide (T = .integer) := by
  rw [isInt, h.type]; simp [Bool.beq_eq_decide_eq]

theorem arg_real {c : Node} {T : TypeNode} (h : Arg c T) : isReal c = decide (T = .real) := by
  rw [isReal, h.type]; simp [Bool.beq_eq_decide_eq]

def realType (T : TypeNode) : TypeNode := if T = .integer then .real else T

theorem realType_asTy (T : TypeNode) :
    (realType T).asTy = if T.asTy = .Int then .Real else T.asTy := by
  unfold realType
  by_cases h : T = .integer
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (mt asTy_int.mp h)]

theorem type_const (c : Telos.Const) : (Node.const c).checkedType = (Node.Checked.constant c).type? := by
  rw [Node.checkedType, Node.checkType.eq_def]

theorem realNode_other {c : Node} {T : TypeNode} (h : Arg c T) (hT : T ≠ .integer) : realNode c = c := by
  unfold realNode
  rw [h.type, ite_eq_left (by simpa using hT)]

theorem realNode_arg {c : Node} {T : TypeNode} (h : Arg c T) : Arg (realNode c) (realType T) ∧
    (realNode c).toSmt = toRealTerm T.asTy c.toSmt := by
  by_cases hT : T = .integer
  · subst hT
    have he : realType .integer = .real := rfl
    by_cases hc : ∃ i, c = .const (.integer i)
    · obtain ⟨i, rfl⟩ := hc
      have : realNode (.const (.integer i)) = .const (.rational i) := by
        unfold realNode; rw [h.type]; rfl
      rw [this, he]
      exact ⟨⟨type_const _, fun j hj => by simp [Node.toSmt, Node.toEo, Telos.Const.toEo, __eo_to_smt] at hj⟩, by
        simp [Node.toSmt, Node.toEo, Telos.Const.toEo, __eo_to_smt, toRealTerm, LogosTheories.asReal,
          TypeNode.asTy]⟩
    · have hr : realNode c = .app (.kind .TO_REAL) [c].toArray := by
        unfold realNode
        rw [h.type, ite_eq_right (by simp)]
        split
        · exact absurd ⟨_, rfl⟩ hc
        · rfl
      have hs : (Node.app (.kind .TO_REAL) [c].toArray).toSmt = .to_real c.toSmt :=
        (spine_eo (n := 1) (cs := [c]) rfl rfl).trans rfl
      rw [hr, he]
      refine ⟨⟨?_, fun i hi => by rw [hs] at hi; contradiction⟩, ?_⟩
      · rw [type_app (by simp [Applies]), types_mapM (.cons h.type .nil)]; rfl
      · rw [hs, toRealTerm, ite_eq_left (by rfl)]
        change _ = LogosTheories.asReal _
        unfold LogosTheories.asReal
        split
        · rename_i i hi
          exact absurd ⟨i, h.numeral i hi⟩ hc
        · rfl
  · rw [realNode_other h hT, realType, ite_eq_right hT, toRealTerm, ite_eq_right (mt asTy_int.mp hT)]
    exact ⟨h, rfl⟩

theorem realNodes {cs : List Node} {Ts : List TypeNode} (h : List.Forall₂ Arg cs Ts) :
    List.Forall₂ Arg (cs.map realNode) (Ts.map realType) ∧
      Terms (cs.map realNode) = toReals (Sorts Ts) (Terms cs) ∧
      Sorts (Ts.map realType) = (Sorts Ts).map fun T => if T = .Int then .Real else T := by
  induction h with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | cons h _ ih =>
    obtain ⟨h1, h2⟩ := realNode_arg h
    refine ⟨.cons h1 ih.1, ?_, ?_⟩
    · simp only [Terms, toReals, Sorts, List.map_cons, List.zipWith_cons_cons, h2]
      exact congrArg _ ih.2.1
    · simp only [Sorts, List.map_cons, realType_asTy]
      exact congrArg _ ih.2.2

theorem any_int {cs : List Node} {Ts : List TypeNode} (h : List.Forall₂ Arg cs Ts) :
    cs.any isInt = true ↔ .integer ∈ Ts := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    simp only [List.any_cons, arg_int h, Bool.or_eq_true, ih, decide_eq_true_eq, List.mem_cons]
    exact or_congr_left eq_comm

theorem any_real {cs : List Node} {Ts : List TypeNode} (h : List.Forall₂ Arg cs Ts) :
    cs.any isReal = true ↔ .real ∈ Ts := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    simp only [List.any_cons, arg_real h, Bool.or_eq_true, ih, decide_eq_true_eq, List.mem_cons]
    exact or_congr_left eq_comm

theorem mem_int {Ts : List TypeNode} : .Int ∈ Sorts Ts ↔ .integer ∈ Ts := by
  simp [Sorts, asTy_int]

theorem mem_real {Ts : List TypeNode} : .Real ∈ Sorts Ts ↔ .real ∈ Ts := by
  simp [Sorts, asTy_real]

theorem realNodes_other {cs : List Node} {Ts : List TypeNode} (h : List.Forall₂ Arg cs Ts)
    (hi : .integer ∉ Ts) : cs.map realNode = cs ∧ Ts.map realType = Ts := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons h _ ih =>
    simp only [List.mem_cons, not_or] at hi
    have := ih hi.2
    simp only [List.map_cons, realNode_other h (Ne.symm hi.1), this.1, this.2, realType,
      ite_eq_right (Ne.symm hi.1), and_self]

theorem arithTerm_other {g : Builder} {cs : List Node} {Ts : List TypeNode} (h : List.Forall₂ Arg cs Ts)
    (hm : ¬(.integer ∈ Ts ∧ .real ∈ Ts)) :
    arithTerm g (Sorts Ts) (Terms cs) = g (Sorts Ts) (Terms cs) := by
  unfold arithTerm
  split
  · rename_i hr
    have hr : .real ∈ Ts := mem_real.mp (by simpa using hr)
    obtain ⟨h1, h2⟩ := realNodes_other h fun hi => hm ⟨hi, hr⟩
    obtain ⟨-, h3, h4⟩ := realNodes h
    rw [← h3, ← h4, h1, h2]
  · rfl

/-- The arguments of an arithmetic operator, cast to reals if some are reals. -/
def lift (cs : List Node) : List Node :=
  if cs.any isInt && cs.any isReal then cs.map realNode else cs

theorem lift_args {cs : List Node} {Ts : List TypeNode} (h : List.Forall₂ Arg cs Ts) :
    ∃ Ts', List.Forall₂ Arg (lift cs) Ts' ∧
      ∀ g : Builder, arithTerm g (Sorts Ts) (Terms cs) = g (Sorts Ts') (Terms (lift cs)) := by
  unfold lift
  split
  · rename_i hc
    simp only [Bool.and_eq_true, any_int h, any_real h] at hc
    obtain ⟨h1, h2, h3⟩ := realNodes h
    refine ⟨_, h1, fun g => ?_⟩
    rw [arithTerm, ite_eq_left (by simpa using mem_real.mpr hc.2), h2, h3]
  · rename_i hc
    simp only [Bool.and_eq_true, any_int h, any_real h] at hc
    exact ⟨Ts, h, fun g => arithTerm_other h hc⟩

theorem lift_length (cs : List Node) : (lift cs).length = cs.length := by
  unfold lift; split <;> simp

/-- Operators whose arguments Telos casts if some are reals and some are integers. -/
def Mixes (k : Kind) : Prop := ∀ cs : List Node,
  castNode (.kind k) cs.toArray = .app (.kind k) (lift cs).toArray

theorem mixes {k : Kind} (h : ∀ cs : Array Node, castNode (.kind k) cs =
    if cs.any isInt && cs.any isReal then .app (.kind k) (cs.map realNode) else .app (.kind k) cs) :
    Mixes k := by
  intro cs
  rw [h, lift]
  simp only [List.any_toArray, List.map_toArray]
  split <;> rfl

theorem right_arith {k : Kind} {ar : SmtOps.Arity} {g : Builder} (hk : Mixes k)
    (har : ar = .rightAssocNil ∨ ar = .argList ∨ ∃ n, ar = .exact n)
    (h : Right g (combineWith (fun cs => .app (.kind k) cs.toArray) ar)) :
    Right (arithTerm g) (combine ar k) := by
  intro cs Ts n T t ha hn hT ht
  obtain ⟨Ts', h1, h2⟩ := lift_args ha
  rw [h2] at ht
  refine h h1 ?_ hT ht
  rw [← hn]
  rcases har with rfl | rfl | ⟨m, rfl⟩ <;> simp only [combine, combineWith, lift_length, hk cs]

/-! ## Comparisons -/

theorem links_smt {mk : List Node → Node} {f : SmtTerm → SmtTerm → SmtTerm} : ∀ (cs : List Node) (a : Node),
    (∀ p ∈ (a :: cs).zip cs, (mk [p.1, p.2]).toSmt = f p.1.toSmt p.2.toSmt) →
    (Terms ((a :: cs).zipWith (fun a b => mk [a, b]) cs)).foldr .and (.Boolean true) =
      LogosTheories.chainable.links f .and (.Boolean true) (Terms (a :: cs))
  | [], _, _ => rfl
  | b :: cs, a, h => by
    have := links_smt cs b fun p hp => h p (by simp at hp ⊢; exact .inr hp)
    simp only [Terms, List.zipWith_cons_cons, List.map_cons, List.foldr_cons,
      LogosTheories.chainable.links] at this ⊢
    rw [this, h (a, b) (by simp)]

/-- A comparison whose neighbours are applied without casts. -/
theorem chain_smt {mk : List Node → Node} {f : SmtTerm → SmtTerm → SmtTerm} {cs : List Node} {n : Node}
    (h : combineWith mk .chainable cs = some n)
    (hm : ∀ p ∈ cs.zip cs.tail, (mk [p.1, p.2]).toSmt = f p.1.toSmt p.2.toSmt) :
    LogosTheories.chainable f .and (.Boolean true) (Terms cs) = some n.toSmt := by
  match cs, h with
  | [a, b], h =>
    obtain rfl := Option.some.inj h
    rw [hm (a, b) (by simp)]; rfl
  | a :: b :: c :: rest, h =>
    obtain rfl := Option.some.inj h
    have h1 := links_smt (b :: c :: rest) a hm
    have h2 := nary_smt (k := .AND) (u := .and) (f := .and) (nl := .const (.Boolean true)) (unit := .Boolean true)
      rfl (fun _ _ => rfl) (a := mk [a, b]) (b := mk [b, c])
      (cs := (c :: rest).zipWith (fun a b => mk [a, b]) rest) rfl
    simp only [Terms, List.map_cons, LogosTheories.chainable, List.zipWith_cons_cons] at h1 h2 ⊢
    rw [h2, h1]

theorem chain_ne {f : SmtTerm → SmtTerm → SmtTerm} (hn : ∀ a b i, f a b ≠ .Numeral i) {ts : List SmtTerm}
    {t : SmtTerm} (h : LogosTheories.chainable f .and (.Boolean true) ts = some t) (i : Int) :
    t ≠ .Numeral i := by
  match ts, h with
  | [a, b], h => obtain rfl := Option.some.inj h; exact hn _ _ _
  | a :: b :: c :: rest, h => obtain rfl := Option.some.inj h; simp [LogosTheories.chainable.links]

theorem right_chain {k : Kind} {u : UserOp} {f : SmtTerm → SmtTerm → SmtTerm} (hk : Plain k)
    (hs : k.eoShape = .spine (.UOp u) (.exactly 2))
    (hf : ∀ a b, __eo_to_smt (.Apply (.Apply (.UOp u) a) b) = f (__eo_to_smt a) (__eo_to_smt b))
    (hn : ∀ a b i, f a b ≠ .Numeral i) : Right (LogosTheories.chainTerm f) (combine .chainable k) := by
  intro cs Ts n T t _ h _ ht
  rw [combine_plain hk] at h
  have := chain_smt h fun p _ => binary_smt hs hf p.1 p.2
  obtain rfl := Option.some.inj (this.symm.trans ht)
  exact ⟨rfl, fun i hi => absurd hi (chain_ne hn this i)⟩

/-- Where not both integers and reals are arguments, nothing is cast. -/
theorem lift_two {cs : List Node} {Ts : List TypeNode} (h : List.Forall₂ Arg cs Ts)
    (hm : ¬(.integer ∈ Ts ∧ .real ∈ Ts)) {a b : Node} (ha : a ∈ cs) (hb : b ∈ cs) :
    lift [a, b] = [a, b] := by
  unfold lift
  rw [ite_eq_right]
  intro hc
  simp only [Bool.and_eq_true, ← any_int h, ← any_real h, List.any_eq_true] at hm hc
  obtain ⟨⟨x, hx, h1⟩, y, hy, h2⟩ := hc
  exact hm ⟨⟨x, by simp at hx; rcases hx with rfl | rfl <;> assumption, h1⟩, y, by
    simp at hy; rcases hy with rfl | rfl <;> assumption, h2⟩

theorem unmixed_ok {g : Builder} {cs : List Node} {Ts : List TypeNode} {t : SmtTerm}
    (ht : unmixed (arithTerm g) (Sorts Ts) (Terms cs) = some t) :
    arithTerm g (Sorts Ts) (Terms cs) = some t ∧ (2 < cs.length → ¬(.integer ∈ Ts ∧ .real ∈ Ts)) := by
  unfold unmixed at ht
  split at ht
  · contradiction
  · rename_i hc
    refine ⟨ht, fun hl h => hc ⟨by simpa using hl, mem_int.mpr h.1, mem_real.mpr h.2⟩⟩

theorem right_mixed_chain {k : Kind} {u : UserOp} {f : SmtTerm → SmtTerm → SmtTerm} (hk : Mixes k)
    (hs : k.eoShape = .spine (.UOp u) (.exactly 2))
    (hf : ∀ a b, __eo_to_smt (.Apply (.Apply (.UOp u) a) b) = f (__eo_to_smt a) (__eo_to_smt b))
    (hn : ∀ a b i, f a b ≠ .Numeral i) :
    Right (unmixed (arithTerm (LogosTheories.chainTerm f))) (combine .chainable k) := by
  intro cs Ts n T t ha h hT ht
  obtain ⟨ht, hm⟩ := unmixed_ok ht
  match cs, h with
  | [a, b], h =>
    obtain rfl := Option.some.inj h
    refine right_arith (ar := .exact 2) (g := LogosTheories.chainTerm f) hk (.inr (.inr ⟨2, rfl⟩)) ?_ ha rfl hT ht
    intro cs Ts n T t _ h _ ht
    rw [combineWith] at h
    split at h <;> try contradiction
    rename_i hl
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
    obtain rfl := Option.some.inj h
    obtain rfl := Option.some.inj ht
    exact ⟨binary_smt hs hf a b, fun i hi => absurd hi (hn _ _ i)⟩
  | a :: b :: c :: rest, h =>
    have hm := hm (by simp)
    rw [arithTerm_other ha hm] at ht
    have := chain_smt h fun p hp => by
      have h1 := (List.of_mem_zip hp).1
      have h2 := List.mem_of_mem_tail (List.of_mem_zip hp).2
      rw [hk, lift_two ha hm h1 h2]
      exact binary_smt hs hf p.1 p.2
    obtain rfl := Option.some.inj (this.symm.trans ht)
    exact ⟨rfl, fun i hi => absurd hi (chain_ne hn this i)⟩

/-! ## Arithmetic -/

theorem combine_exact {k : Kind} {m : Nat} {cs : List Node} {n : Node}
    (h : combine (.exact m) k cs = some n) : cs.length = m ∧ n = castNode (.kind k) cs.toArray := by
  simp only [combine, combineWith] at h
  split at h
  · exact ⟨‹_›, (Option.some.inj h).symm⟩
  · contradiction

theorem type_two {k : Kind} (hk : Applies k) {a b : Node} {T : TypeNode}
    (h : (Node.app (.kind k) [a, b].toArray).checkedType = some T) :
    ∃ A B, a.checkedType = some A ∧ b.checkedType = some B ∧ Node.checkKind k [A, B] = some T := by
  rw [type_app hk] at h
  obtain ⟨Ts, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  match Ts, mapM_types h1 with
  | [A, B], .cons ha (.cons hb .nil) => exact ⟨A, B, ha, hb, h2⟩

theorem mixes_sub : Mixes .SUB := mixes fun _ => rfl
theorem castNode_neg (cs : Array Node) : castNode (.kind .NEG) cs = .app (.kind .NEG) cs := rfl
theorem castNode_div (cs : Array Node) : castNode (.kind .DIVISION) cs =
    if cs.any isInt then .app (.kind .DIVISION) (cs.map realNode) else .app (.kind .DIVISION) cs := rfl
theorem castNode_ite (c t e : Node) : castNode (.kind .ITE) [c, t, e].toArray =
    if (isReal t && isInt e) || (isInt t && isReal e) then
      .app (.kind .ITE) [c, realNode t, realNode e].toArray else .app (.kind .ITE) [c, t, e].toArray := rfl
theorem castNode_to_real (c : Node) : castNode (.kind .TO_REAL) [c].toArray =
    if isReal c then c else .app (.kind .TO_REAL) [c].toArray := rfl

theorem castNode_array {k : Kind} (hk : k = .SELECT ∨ k = .STORE) (a : Node) (cs : List Node) {i e : TypeNode}
    (ha : a.checkedType = some (.array i e)) : castNode (.kind k) (a :: cs).toArray =
      if (a :: cs).any isInt then .app (.kind k) (realAt [.array i e, i, e] (a :: cs).toArray)
      else .app (.kind k) (a :: cs).toArray := by
  rcases hk with rfl | rfl <;>
  · unfold castNode
    dsimp only
    rw [dite_eq_left (by simp)]
    simp only [List.any_toArray, List.getElem_toArray, List.getElem_cons_zero, ha]

attribute [local irreducible] castNode

theorem check_sub : Node.checkKind .SUB = Node.checkArith none := rfl
theorem check_division : Node.checkKind .DIVISION = Node.checkArith (some .real) := rfl

theorem sub_smt (a b : Node) :
    (Node.app (.kind .SUB) [a, b].toArray).toSmt = .neg a.toSmt b.toSmt :=
  binary_smt rfl (fun _ _ => rfl) a b

/-- Where not both integers and reals are arguments, no difference is cast. -/
theorem foldl_sub {cs : List Node} {Ts : List TypeNode} (h : List.Forall₂ Arg cs Ts)
    (hm : ¬(.integer ∈ Ts ∧ .real ∈ Ts)) : ∀ (xs : List Node) (a : Node), (∀ x ∈ xs, x ∈ cs) →
    (isInt a = true → .integer ∈ Ts) → (isReal a = true → .real ∈ Ts) →
    (xs.foldl (fun a b => castNode (.kind .SUB) [a, b].toArray) a).toSmt = (Terms xs).foldl .neg a.toSmt
  | [], _, _, _, _ => rfl
  | x :: xs, a, hx, h1, h2 => by
    have hxs := hx x (by simp)
    have e1 : isInt x = true → .integer ∈ Ts := fun hi =>
      (any_int h).mp (List.any_eq_true.mpr ⟨x, hxs, hi⟩)
    have e2 : isReal x = true → .real ∈ Ts := fun hi =>
      (any_real h).mp (List.any_eq_true.mpr ⟨x, hxs, hi⟩)
    have he : castNode (.kind .SUB) [a, x].toArray = .app (.kind .SUB) [a, x].toArray := by
      rw [mixes_sub, lift, ite_eq_right]
      intro hc
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true] at hc
      exact hm ⟨hc.1.elim h1 e1, hc.2.elim h2 e2⟩
    have type : ∀ T, (Node.app (.kind .SUB) [a, x].toArray).checkedType = some T →
        T = .integer ∧ isInt x = true ∨ T = .real ∧ isReal x = true := by
      intro T hT
      obtain ⟨A, B, -, hb, hk⟩ := type_two (k := .SUB) (by simp [Applies]) hT
      rw [check_sub] at hk
      unfold Node.checkArith at hk
      rw [isInt, isReal, hb]
      split at hk <;> simp_all
    rw [List.foldl_cons, he, foldl_sub h hm xs _ (fun y hy => hx y (by simp [hy])) ?_ ?_, sub_smt]
    · rfl
    · intro hi
      rw [isInt, beq_iff_eq] at hi
      exact (type _ hi).elim (fun h => e1 h.2) fun h => absurd h.1 (by simp)
    · intro hi
      rw [isReal, beq_iff_eq] at hi
      exact (type _ hi).elim (fun h => absurd h.1 (by simp)) fun h => e2 h.2

theorem right_sub : Right (unmixed (arithTerm LogosTheories.minusTerm)) (combine .leftAssoc .SUB) := by
  intro cs Ts n T t ha h hT ht
  obtain ⟨ht, hm⟩ := unmixed_ok ht
  match cs, h with
  | [a, b], h =>
    obtain rfl := Option.some.inj h
    refine right_arith (ar := .exact 2) (g := LogosTheories.minusTerm) mixes_sub (.inr (.inr ⟨2, rfl⟩)) ?_ ha rfl hT ht
    intro cs Ts n T t _ h _ ht
    rw [combineWith] at h
    split at h <;> try contradiction
    rename_i hl
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
    obtain rfl := Option.some.inj h
    obtain rfl := Option.some.inj ht
    exact ⟨sub_smt a b, fun i hi => by simp at hi⟩
  | a :: b :: c :: rest, h =>
    have hm := hm (by simp)
    rw [arithTerm_other ha hm] at ht
    obtain rfl := Option.some.inj h
    obtain rfl := Option.some.inj ht
    refine ⟨foldl_sub ha hm (b :: c :: rest) a (by simp +contextual) (fun hi => ?_) fun hi => ?_, fun i hi => ?_⟩
    · exact (any_int ha).mp (by simp [hi])
    · exact (any_real ha).mp (by simp [hi])
    · exact absurd hi (foldl_shape (P := fun t : SmtTerm => t ≠ .Numeral i)
      (fun _ _ h => by contradiction) _ _ (by simp))

theorem right_minus : Right (unmixed (arithTerm LogosTheories.minusTerm)) (combine (.exact 1) .NEG) := by
  intro cs Ts n T t ha h hT ht
  obtain ⟨ht, -⟩ := unmixed_ok ht
  rw [combine_plain castNode_neg, combineWith] at h
  split at h <;> try contradiction
  rename_i hl
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hl
  obtain rfl := Option.some.inj h
  obtain - | ⟨h1, h2⟩ := ha
  cases h2
  rename_i T1
  rw [arithTerm_other (.cons h1 .nil) (by simp only [List.mem_singleton]; rintro ⟨rfl, h⟩; contradiction)] at ht
  obtain rfl := Option.some.inj ht
  exact ⟨(spine_eo (n := 1) (cs := [c]) rfl rfl).trans rfl, fun i hi => by simp at hi⟩

theorem castNode_division (a b : Node) : castNode (.kind .DIVISION) [a, b].toArray =
    .app (.kind .DIVISION) [realNode a, realNode b].toArray := by
  rw [castNode_div]
  split
  · simp
  · rename_i h
    have : ∀ c ∈ [a, b], realNode c = c := by
      intro c hc
      unfold realNode
      rw [ite_eq_left]
      simp only [List.any_toArray, List.any_eq_true, not_exists, not_and] at h
      simpa [isInt] using h c hc
    rw [this a (by simp), this b (by simp)]

theorem division_smt (a b : Node) : (castNode (.kind .DIVISION) [a, b].toArray).toSmt =
    .qdiv (realNode a).toSmt (realNode b).toSmt := by
  rw [castNode_division]
  exact binary_smt rfl (fun _ _ => rfl) _ _

theorem division_real (a b : Node) : realNode (castNode (.kind .DIVISION) [a, b].toArray) =
    castNode (.kind .DIVISION) [a, b].toArray := by
  rw [castNode_division]
  generalize realNode a = a
  generalize realNode b = b
  unfold realNode
  rw [ite_eq_left]
  simp only [bne_iff_ne, ne_eq]
  intro h
  obtain ⟨A, B, -, -, hk⟩ := type_two (k := .DIVISION) (by simp [Applies]) h
  rw [check_division] at hk
  unfold Node.checkArith at hk
  split at hk <;> simp at hk

theorem right_division : Right (fun Ts ts => LogosTheories.leftAssoc .qdiv (toReals Ts ts))
    (combine .leftAssoc .DIVISION) := by
  intro cs Ts n T t ha h hT ht
  dsimp only at ht
  rw [← (realNodes ha).2.1] at ht
  have fold : ∀ (xs : List Node) (a : Node), realNode a = a →
      (xs.foldl (fun a b => castNode (.kind .DIVISION) [a, b].toArray) a).toSmt =
        (Terms (xs.map realNode)).foldl .qdiv a.toSmt := by
    intro xs
    induction xs with
    | nil => intro a _; rfl
    | cons x xs ih =>
      intro a hr
      rw [List.foldl_cons, ih _ (division_real a x), division_smt, hr]; rfl
  match cs, h with
  | a :: b :: rest, h =>
    obtain rfl := Option.some.inj h
    obtain rfl := Option.some.inj ht
    refine ⟨?_, fun i hi => ?_⟩
    · rw [fold _ _ (division_real a b), division_smt]
    · exact absurd hi (foldl_shape (P := fun t : SmtTerm => t ≠ .Numeral i)
      (fun _ _ h => by contradiction) _ _ (by simp))

theorem right_ite : Right LogosTheories.iteTerm (combine (.exact 3) .ITE) := by
  intro cs Ts n T t ha h hT ht
  obtain ⟨hl, rfl⟩ := combine_exact h
  obtain ⟨c, a, b, rfl⟩ := List.length_eq_three.mp hl
  obtain - | ⟨h1, h2⟩ := ha
  obtain ⟨Ts', h3, h4⟩ := lift_args h2
  have he : castNode (.kind .ITE) [c, a, b].toArray = .app (.kind .ITE) (c :: lift [a, b]).toArray := by
    rw [castNode_ite]
    have hx : ∀ x : Node, ¬(isReal x = true ∧ isInt x = true) := by
      intro x hx
      simp only [isReal, isInt, beq_iff_eq] at hx
      exact absurd (hx.1.symm.trans hx.2) (by simp)
    have : ((isReal a && isInt b) || (isInt a && isReal b)) = ([a, b].any isInt && [a, b].any isReal) := by
      have hA := hx a
      have hB := hx b
      simp only [List.any_cons, List.any_nil]
      generalize isReal a = p at hA ⊢
      generalize isInt a = q at hA ⊢
      generalize isReal b = p' at hB ⊢
      generalize isInt b = q' at hB ⊢
      revert hA hB
      cases p <;> cases q <;> cases p' <;> cases q' <;> decide
    unfold lift
    rw [this]
    split <;> rfl
  rw [he]
  obtain ⟨a', b', hab⟩ := List.length_eq_two.mp ((lift_length [a, b]).trans rfl)
  replace ht : arithTerm (LogosTheories.binaryTerm (.ite c.toSmt)) (Sorts _) (Terms [a, b]) = some t := ht
  rw [h4, hab] at ht
  obtain rfl := Option.some.inj ht
  rw [hab]
  exact ⟨(spine_eo (n := 3) (cs := [c, a', b']) rfl rfl).trans rfl, fun i hi => by simp at hi⟩

theorem right_to_real : Right (LogosTheories.sortedTerm fun T a => if T = .Real then a else .to_real a)
    (combine (.exact 1) .TO_REAL) := by
  intro cs Ts n T t ha h hT ht
  obtain ⟨hl, rfl⟩ := combine_exact h
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hl
  obtain - | ⟨h1, h2⟩ := ha
  cases h2
  obtain rfl := Option.some.inj ht
  rw [castNode_to_real, arg_real h1]
  simp only [asTy_real, decide_eq_true_eq]
  split
  · exact ⟨rfl, h1.numeral⟩
  · exact ⟨(spine_eo (n := 1) (cs := [c]) rfl rfl).trans rfl, fun i hi => by simp at hi⟩

/-! ## Arrays -/

/-- `c`, cast if `T` is the sort of the reals. -/
def castTo (T : TypeNode) (c : Node) : Node := if T = .real then realNode c else c

theorem castTo_smt {c : Node} {S T : TypeNode} (h : Arg c S) :
    (castTo T c).toSmt = LogosTheories.castTerm T.asTy S.asTy c.toSmt := by
  unfold castTo LogosTheories.castTerm
  simp only [asTy_real]
  split
  · exact (realNode_arg h).2
  · rfl

theorem castTo_other {c : Node} {T : TypeNode} (h : isInt c = false) : castTo T c = c := by
  unfold castTo
  split
  · unfold realNode
    rw [ite_eq_left (by simpa [isInt] using h)]
  · rfl

theorem asTy_map {T : TypeNode} {I E : SmtType} (h : T.asTy = .Map I E) :
    ∃ i e, T = .array i e ∧ i.asTy = I ∧ e.asTy = E := by
  cases T <;> simp [TypeNode.asTy, Node.tupleSmt] at h
  exact ⟨_, _, rfl, h⟩

theorem right_select : Right LogosTheories.selectTerm (combine (.exact 2) .SELECT) := by
  intro cs Ts n T t ha h hT ht
  obtain ⟨hl, rfl⟩ := combine_exact h
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
  obtain - | ⟨h1, - | ⟨h2, h3⟩⟩ := ha
  cases h3
  rename_i A B
  simp only [Sorts, List.map_cons, List.map_nil, Terms, LogosTheories.selectTerm] at ht
  split at ht <;> try contradiction
  rename_i I E J x y hs hts
  simp only [List.cons.injEq, and_true] at hs hts
  obtain ⟨hA, rfl⟩ := hs
  obtain ⟨rfl, rfl⟩ := hts
  obtain ⟨i, e, rfl, rfl, rfl⟩ := asTy_map hA
  obtain rfl := Option.some.inj ht
  have he : castNode (.kind .SELECT) [a, b].toArray = .app (.kind .SELECT) [a, castTo i b].toArray := by
    rw [castNode_array (by simp) a _ h1.type]
    split
    · simp [realAt, castTo, beq_iff_eq]
    · rename_i hi
      simp at hi
      rw [castTo_other hi.2]
  rw [he]
  exact ⟨(binary_smt (k := .SELECT) rfl (fun _ _ => rfl) _ _).trans (by rw [castTo_smt h2]), fun i hi => by simp at hi⟩

theorem right_store : Right LogosTheories.storeTerm (combine (.exact 3) .STORE) := by
  intro cs Ts n T t ha h hT ht
  obtain ⟨hl, rfl⟩ := combine_exact h
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hl
  obtain - | ⟨h1, - | ⟨h2, - | ⟨h3, h4⟩⟩⟩ := ha
  cases h4
  rename_i A B C
  simp only [Sorts, List.map_cons, List.map_nil, Terms, LogosTheories.storeTerm] at ht
  split at ht <;> try contradiction
  rename_i hs hts
  simp only [List.cons.injEq, and_true] at hs hts
  obtain ⟨hA, rfl, rfl⟩ := hs
  obtain ⟨rfl, rfl, rfl⟩ := hts
  obtain ⟨i, e, rfl, rfl, rfl⟩ := asTy_map hA
  obtain rfl := Option.some.inj ht
  have he : castNode (.kind .STORE) [a, b, c].toArray =
      .app (.kind .STORE) [a, castTo i b, castTo e c].toArray := by
    rw [castNode_array (by simp) a _ h1.type]
    split
    · simp [realAt, castTo, beq_iff_eq]
    · rename_i hi
      simp at hi
      rw [castTo_other hi.2.1, castTo_other hi.2.2]
  rw [he]
  exact ⟨((spine_eo (n := 3) (cs := [a, castTo i b, castTo e c]) rfl rfl).trans rfl).trans (by
    rw [← castTo_smt h2, ← castTo_smt h3]; rfl), fun i hi => by simp at hi⟩

end Noesis.TelosOperators
