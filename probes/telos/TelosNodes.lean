import TelosState

/-!
# The terms that Telos's applications stand for

Noesis builds a term for an operator with a `Builder`, and Telos builds a node. `Right g f` says
that they build the same from the same arguments, if the node is well typed. Here we prove it of
each way that Telos combines arguments, and in `TelosOperators.lean` of each operator.
-/

namespace Noesis.TelosNodes

set_option autoImplicit false

open Eo Smtm SmtEval
open Telos (Node Op Kind TypeNode AppShape)
open Telos.Frontend (SmtOps.Arity)
open LogosTheories (Builder)
open TelosState

attribute [local instance] TelosTheories.style

/-! ## Types -/

theorem checkType_app (op : Op) (cs : List Node) : (Node.app op cs.toArray).checkType =
    match op with
    | .kind k => .app k (cs.map Node.checkType)
    | .indexed k is => .indexed k is (cs.map Node.checkType)
    | .node k f => .termApp k f.checkType (match f with | .const c => some c | _ => none)
        (cs.map Node.checkType) := by
  have : cs.toArray.foldr (fun c acc => c.checkType :: acc) [] = cs.map Node.checkType := by
    rw [List.foldr_toArray]
    induction cs with
    | nil => rfl
    | cons c cs ih => rw [List.foldr_cons, ih, List.map_cons]
  rw [Node.checkType.eq_def]
  dsimp only
  rw [this]
  cases op with
  | node k f => cases f <;> rfl
  | _ => rfl

/-- Operators that bind no variables. -/
def Applies (k : Kind) : Prop := k ≠ .BOUND_VAR_LIST ∧ k ≠ .FORALL ∧ k ≠ .EXISTS

theorem type_app {k : Kind} (hk : Applies k) (cs : List Node) :
    (Node.app (.kind k) cs.toArray).checkedType =
      (cs.mapM Node.checkedType).bind (Node.checkKind k) := by
  have hm : (cs.map Node.checkType).mapM Node.Checked.type? = cs.mapM Node.checkedType := by
    rw [List.mapM_map]; rfl
  obtain ⟨h1, h2, h3⟩ := hk
  rw [Node.checkedType, checkType_app]
  dsimp only
  unfold Node.Checked.app
  split <;> try contradiction
  rw [hm]
  cases cs.mapM Node.checkedType with
  | none => rfl
  | some ts =>
    dsimp only [Option.bind_some]
    split <;> rename_i ht <;> rw [ht]
    · rfl
    · split
      · rename_i h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [h.2]; rfl
      · rfl

theorem mapM_types {cs : List Node} {Ts : List TypeNode} (h : cs.mapM Node.checkedType = some Ts) :
    List.Forall₂ (fun c T => c.checkedType = some T) cs Ts := by
  induction cs generalizing Ts with
  | nil => obtain rfl := Option.some.inj h; exact .nil
  | cons c cs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨T, h1, Ts, h2, rfl⟩ := h
    exact .cons h1 (ih h2)

theorem types_mapM {cs : List Node} {Ts : List TypeNode}
    (h : List.Forall₂ (fun c T => c.checkedType = some T) cs Ts) :
    cs.mapM Node.checkedType = some Ts := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [List.mapM_cons, h, ih]

theorem toSmt_app (op : Op) (cs : List Node) : (Node.app op cs.toArray).toSmt =
    __eo_to_smt (op.eoShape.toEo (cs.map Node.toEo)) := by
  rw [Node.toSmt, Node.toEo_app]

/-- A term that has a sort is a term. -/
theorem toSmt_ne {n : Node} {T : TypeNode} (h : n.checkedType = some T) : n.toSmt ≠ .None := by
  intro he
  have := Node.checkedType_sound h
  rw [Node.smtType, he] at this
  exact T.asTy_ne (this.symm.trans (by simp [__smtx_typeof]))

theorem typeof_toSmt {n : Node} {T : TypeNode} (h : n.checkedType = some T) :
    __smtx_typeof n.toSmt = T.asTy := Node.checkedType_sound h

theorem asTy_int {T : TypeNode} : T.asTy = .Int ↔ T = .integer := by
  cases T <;> simp [TypeNode.asTy, Node.tupleSmt]

theorem asTy_real {T : TypeNode} : T.asTy = .Real ↔ T = .real := by
  cases T <;> simp [TypeNode.asTy, Node.tupleSmt]

/-! ## What is proved of an operator -/

/-- An argument with the type `T`. Only a constant stands for a numeral, so Telos and Noesis cast
the same terms. -/
structure Arg (c : Node) (T : TypeNode) : Prop where
  type : c.checkedType = some T
  numeral : ∀ i, c.toSmt = .Numeral i → c = .const (.integer i)

/-- The node stands for `t`. -/
structure Gives (n : Node) (t : SmtTerm) : Prop where
  term : n.toSmt = t
  numeral : ∀ i, t = .Numeral i → n = .const (.integer i)

abbrev Terms (cs : List Node) : List SmtTerm := cs.map Node.toSmt
noncomputable abbrev Sorts (Ts : List TypeNode) : List SmtType := Ts.map TypeNode.asTy

/-- Telos builds the terms of `g` with `f`. -/
def Right (g : Builder) (f : List Node → Option Node) : Prop :=
  ∀ {cs : List Node} {Ts : List TypeNode} {n : Node} {T : TypeNode} {t : SmtTerm},
    List.Forall₂ Arg cs Ts → f cs = some n → n.checkedType = some T →
    g (Sorts Ts) (Terms cs) = some t → Gives n t

/-- An operator without casts. -/
def Plain (k : Kind) : Prop := ∀ cs, castNode (.kind k) cs = .app (.kind k) cs

/-- The arguments `cs` combined with `mk`, by the arity. -/
def combineWith (mk : List Node → Node) (ar : SmtOps.Arity) (cs : List Node) : Option Node :=
  match ar with
  | .exact n => if cs.length = n then some (mk cs) else none
  | .rightAssocNil | .argList => if cs.length < 2 then none else some (mk cs)
  | .leftAssoc => LogosTheories.leftAssoc (fun a b => mk [a, b]) cs
  | .rightAssoc => LogosTheories.rightAssoc (fun a b => mk [a, b]) cs
  | .chainable =>
    match cs with
    | [a, b] => some (mk [a, b])
    | a :: b :: c :: rest => some (.app (.kind .AND)
        ((a :: b :: c :: rest).zipWith (fun a b => mk [a, b]) (b :: c :: rest)).toArray)
    | _ => none

def combine (ar : SmtOps.Arity) (k : Kind) : List Node → Option Node :=
  combineWith (fun cs => castNode (.kind k) cs.toArray) ar

theorem combine_plain {k : Kind} (hk : Plain k) (ar : SmtOps.Arity) :
    combine ar k = combineWith (fun cs => .app (.kind k) cs.toArray) ar := by
  unfold combine
  congr
  funext cs
  exact hk _

variable {k : Kind} {u : UserOp}

theorem spine_eo {head : Term} {n : Nat} {cs : List Node} (hs : k.eoShape = .spine head (.exactly n))
    (hl : cs.length = n) :
    (Node.app (.kind k) cs.toArray).toSmt = __eo_to_smt ((cs.map Node.toEo).foldl .Apply head) := by
  rw [toSmt_app, Op.eoShape, hs, AppShape.toEo]
  simp [Telos.Arity.accepts, hl]

theorem right_constant {t : SmtTerm} (hk : Plain k) (hs : k.eoShape = .spine (.UOp u) (.exactly 0))
    (hf : __eo_to_smt (.UOp u) = t) (hn : ∀ i, t ≠ .Numeral i) :
    Right (LogosTheories.constantTerm t) (combine (.exact 0) k) := by
  intro cs Ts n T t' _ h _ ht
  rw [combine_plain hk, combineWith] at h
  split at h <;> try contradiction
  rename_i hl
  obtain rfl := List.length_eq_zero_iff.mp hl
  obtain rfl := Option.some.inj h
  obtain rfl := Option.some.inj ht
  exact ⟨(spine_eo hs rfl).trans hf, fun i hi => absurd hi (hn i)⟩

/-- A unary operator whose term may depend on the sort of its argument. -/
theorem right_sorted {f : SmtType → SmtTerm → SmtTerm} {g : Builder} (hk : Plain k)
    (hs : k.eoShape = .spine (.UOp u) (.exactly 1))
    (hg : ∀ T a t, g [T] [a] = some t → t = f T a)
    (hf : ∀ (c : Node) (T : TypeNode), c.checkedType = some T →
      (Node.app (.kind k) #[c]).checkedType ≠ none →
      __eo_to_smt (.Apply (.UOp u) c.toEo) = f T.asTy c.toSmt)
    (hn : ∀ T a i, f T a ≠ .Numeral i) : Right g (combine (.exact 1) k) := by
  intro cs Ts n T t' ha h hT ht
  rw [combine_plain hk, combineWith] at h
  split at h <;> try contradiction
  rename_i hl
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hl
  obtain rfl := Option.some.inj h
  obtain - | ⟨h1, h2⟩ := ha
  cases h2
  obtain rfl := hg _ _ _ ht
  exact ⟨(spine_eo hs rfl).trans (hf _ _ h1.type (by simpa using fun h => by simp [h] at hT)), fun i hi => absurd hi (hn _ _ i)⟩

theorem right_unary {f : SmtTerm → SmtTerm} (hk : Plain k)
    (hs : k.eoShape = .spine (.UOp u) (.exactly 1))
    (hf : ∀ a, __eo_to_smt (.Apply (.UOp u) a) = f (__eo_to_smt a))
    (hn : ∀ a i, f a ≠ .Numeral i) : Right (LogosTheories.unaryTerm f) (combine (.exact 1) k) :=
  right_sorted (f := fun _ => f) hk hs (fun _ _ _ h => (Option.some.inj h).symm) (fun _ _ _ _ => hf _)
    fun _ => hn

theorem right_binary {f : SmtTerm → SmtTerm → SmtTerm} (hk : Plain k)
    (hs : k.eoShape = .spine (.UOp u) (.exactly 2))
    (hf : ∀ a b, __eo_to_smt (.Apply (.Apply (.UOp u) a) b) = f (__eo_to_smt a) (__eo_to_smt b))
    (hn : ∀ a b i, f a b ≠ .Numeral i) : Right (LogosTheories.binaryTerm f) (combine (.exact 2) k) := by
  intro cs Ts n T t' _ h _ ht
  rw [combine_plain hk, combineWith] at h
  split at h <;> try contradiction
  rename_i hl
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
  obtain rfl := Option.some.inj h
  obtain rfl := Option.some.inj ht
  exact ⟨(spine_eo hs rfl).trans (hf _ _), fun i hi => absurd hi (hn _ _ i)⟩

theorem right_ternary {f : SmtTerm → SmtTerm → SmtTerm → SmtTerm} (hk : Plain k)
    (hs : k.eoShape = .spine (.UOp u) (.exactly 3))
    (hf : ∀ a b c, __eo_to_smt (.Apply (.Apply (.Apply (.UOp u) a) b) c) =
      f (__eo_to_smt a) (__eo_to_smt b) (__eo_to_smt c))
    (hn : ∀ a b c i, f a b c ≠ .Numeral i) :
    Right (LogosTheories.ternaryTerm f) (combine (.exact 3) k) := by
  intro cs Ts n T t' _ h _ ht
  rw [combine_plain hk, combineWith] at h
  split at h <;> try contradiction
  rename_i hl
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hl
  obtain rfl := Option.some.inj h
  obtain rfl := Option.some.inj ht
  exact ⟨(spine_eo hs rfl).trans (hf _ _ _), fun i hi => absurd hi (hn _ _ _ i)⟩

/-! ## Operators that nest -/

section

variable {mk : List Node → Node} {f : SmtTerm → SmtTerm → SmtTerm}

theorem foldl_smt (hm : ∀ a b, (mk [a, b]).toSmt = f a.toSmt b.toSmt) : ∀ (cs : List Node) (a : Node),
    (cs.foldl (fun a b => mk [a, b]) a).toSmt = (Terms cs).foldl f a.toSmt
  | [], _ => rfl
  | c :: cs, a => by rw [List.foldl_cons, foldl_smt hm cs, hm]; rfl

theorem leftAssoc_smt (hm : ∀ a b, (mk [a, b]).toSmt = f a.toSmt b.toSmt) {cs : List Node} {n : Node}
    (h : LogosTheories.leftAssoc (fun a b => mk [a, b]) cs = some n) :
    LogosTheories.leftAssoc f (Terms cs) = some n.toSmt := by
  match cs, h with
  | a :: b :: rest, h =>
    obtain rfl := Option.some.inj h
    rw [foldl_smt hm, hm]; rfl

theorem rightAssoc_smt (hm : ∀ a b, (mk [a, b]).toSmt = f a.toSmt b.toSmt) : ∀ {cs : List Node} {n : Node},
    LogosTheories.rightAssoc (fun a b => mk [a, b]) cs = some n →
    LogosTheories.rightAssoc f (Terms cs) = some n.toSmt
  | [a, b], n, h => by obtain rfl := Option.some.inj h; rw [hm]; rfl
  | a :: b :: c :: rest, n, h => by
    simp only [LogosTheories.rightAssoc, Option.map_eq_some_iff] at h
    obtain ⟨m, h, rfl⟩ := h
    have := rightAssoc_smt hm h
    simp only [Terms, List.map_cons, LogosTheories.rightAssoc] at this ⊢
    rw [this, hm]; rfl

theorem foldl_shape {α : Type} {P : α → Prop} {f : α → α → α} (hf : ∀ a b, P (f a b)) :
    ∀ (cs : List α) (a : α), P a → P (cs.foldl f a)
  | [], _, h => h
  | _ :: cs, _, _ => foldl_shape hf cs _ (hf _ _)

theorem leftAssoc_ne (hn : ∀ a b i, f a b ≠ .Numeral i) {ts : List SmtTerm} {t : SmtTerm}
    (h : LogosTheories.leftAssoc f ts = some t) (i : Int) : t ≠ .Numeral i := by
  match ts, h with
  | a :: b :: rest, h =>
    obtain rfl := Option.some.inj h
    exact foldl_shape (P := fun t => t ≠ .Numeral i) (fun a b => hn a b i) _ _ (hn _ _ _)

theorem rightAssoc_ne (hn : ∀ a b i, f a b ≠ .Numeral i) {ts : List SmtTerm} {t : SmtTerm}
    (h : LogosTheories.rightAssoc f ts = some t) (i : Int) : t ≠ .Numeral i := by
  match ts, h with
  | [a, b], h => obtain rfl := Option.some.inj h; exact hn _ _ _
  | a :: b :: c :: rest, h =>
    simp only [LogosTheories.rightAssoc, Option.map_eq_some_iff] at h
    obtain ⟨m, _, rfl⟩ := h
    exact hn _ _ _

end

theorem binary_smt {f : SmtTerm → SmtTerm → SmtTerm} (hs : k.eoShape = .spine (.UOp u) (.exactly 2))
    (hf : ∀ a b, __eo_to_smt (.Apply (.Apply (.UOp u) a) b) = f (__eo_to_smt a) (__eo_to_smt b))
    (a b : Node) : (Node.app (.kind k) [a, b].toArray).toSmt = f a.toSmt b.toSmt :=
  (spine_eo hs rfl).trans (hf _ _)

theorem right_left {f : SmtTerm → SmtTerm → SmtTerm} (hk : Plain k)
    (hs : k.eoShape = .spine (.UOp u) (.exactly 2))
    (hf : ∀ a b, __eo_to_smt (.Apply (.Apply (.UOp u) a) b) = f (__eo_to_smt a) (__eo_to_smt b))
    (hn : ∀ a b i, f a b ≠ .Numeral i) : Right (LogosTheories.leftTerm f) (combine .leftAssoc k) := by
  intro cs Ts n T t' _ h _ ht
  rw [combine_plain hk] at h
  have := leftAssoc_smt (f := f) (mk := fun cs => .app (.kind k) cs.toArray) (binary_smt hs hf) h
  obtain rfl := Option.some.inj (this.symm.trans ht)
  exact ⟨rfl, fun i hi => absurd hi (leftAssoc_ne hn this i)⟩

theorem right_right {f : SmtTerm → SmtTerm → SmtTerm} (hk : Plain k)
    (hs : k.eoShape = .spine (.UOp u) (.exactly 2))
    (hf : ∀ a b, __eo_to_smt (.Apply (.Apply (.UOp u) a) b) = f (__eo_to_smt a) (__eo_to_smt b))
    (hn : ∀ a b i, f a b ≠ .Numeral i) : Right (LogosTheories.rightTerm f) (combine .rightAssoc k) := by
  intro cs Ts n T t' _ h _ ht
  rw [combine_plain hk] at h
  have := rightAssoc_smt (f := f) (mk := fun cs => .app (.kind k) cs.toArray) (binary_smt hs hf) h
  obtain rfl := Option.some.inj (this.symm.trans ht)
  exact ⟨rfl, fun i hi => absurd hi (rightAssoc_ne hn this i)⟩

/-- `div_total` and the like: Telos nests them, and Noesis reads only two arguments. -/
theorem right_two {f : SmtTerm → SmtTerm → SmtTerm} (hk : Plain k)
    (hs : k.eoShape = .spine (.UOp u) (.exactly 2))
    (hf : ∀ a b, __eo_to_smt (.Apply (.Apply (.UOp u) a) b) = f (__eo_to_smt a) (__eo_to_smt b))
    (hn : ∀ a b i, f a b ≠ .Numeral i) : Right (LogosTheories.binaryTerm f) (combine .leftAssoc k) := by
  intro cs Ts n T t' ha h hT ht
  match cs, ht with
  | [a, b], ht => exact right_left hk hs hf hn ha h hT ht

/-- An operator that ends with its unit. -/
theorem nary_smt {f : SmtTerm → SmtTerm → SmtTerm} {nl : Telos.Nil} {unit : SmtTerm}
    (hs : k.eoShape = .rightAssocNil u nl)
    (hf : ∀ a b, __eo_to_smt (Telos.eoApp2 u a b) = f (__eo_to_smt a) (__eo_to_smt b))
    {a b : Node} {cs : List Node} (hu : __eo_to_smt (nl.eval u a.toEo) = unit) :
    (Node.app (.kind k) (a :: b :: cs).toArray).toSmt = (Terms (a :: b :: cs)).foldr f unit := by
  rw [toSmt_app, Op.eoShape, hs, AppShape.toEo]
  have : ∀ (nil : Term) (xs : List Node), __eo_to_smt (Telos.eoRightAssocNil u nil (xs.map Node.toEo)) =
      (Terms xs).foldr f (__eo_to_smt nil) := by
    intro nil xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, Telos.eoRightAssocNil, hf, ih]; rfl
  simp only [List.map_cons, List.length_cons, List.headD_cons]
  rw [ite_eq_left (by omega), ← hu]
  exact this _ (a :: b :: cs)

theorem right_nary {f : SmtTerm → SmtTerm → SmtTerm} {nl : Telos.Nil} {unit : SmtType → SmtTerm}
    {ar : SmtOps.Arity} (har : ar = .rightAssocNil) (hs : k.eoShape = .rightAssocNil u nl)
    (hf : ∀ a b, __eo_to_smt (Telos.eoApp2 u a b) = f (__eo_to_smt a) (__eo_to_smt b))
    (hu : ∀ (c : Node) (cs : List Node) (T : TypeNode), c.checkedType = some T →
      (Node.app (.kind k) (c :: cs).toArray).checkedType ≠ none →
      __eo_to_smt (nl.eval u c.toEo) = unit T.asTy)
    (hn : ∀ a b i, f a b ≠ .Numeral i) :
    Right (LogosTheories.naryTerm f unit) (combineWith (fun cs => .app (.kind k) cs.toArray) ar) := by
  subst har
  intro cs Ts n T t' ha h hT ht
  rw [combineWith] at h
  split at h <;> try contradiction
  rename_i hl
  obtain rfl := Option.some.inj h
  match cs, ha with
  | [], _ => simp at hl
  | [_], _ => simp at hl
  | a :: b :: cs, .cons h1 _ =>
    have := nary_smt (b := b) (cs := cs) hs hf (hu a (b :: cs) _ h1.type (by simp [hT]))
    simp only [LogosTheories.naryTerm, Terms, Sorts, List.map_cons, LogosTheories.withUnit,
      Option.some.injEq] at ht
    refine ⟨this.trans ?_, fun i hi => ?_⟩
    · rw [← ht]; rfl
    · rw [← ht] at hi; exact absurd hi (hn _ _ _)

end Noesis.TelosNodes
