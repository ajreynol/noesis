import TelosOperators

/-!
# Telos's table of operators

For each operator that Noesis reads, except `tuple`, Telos builds the same term
(`operators_right`).
-/

namespace Noesis.TelosTable

set_option autoImplicit false
set_option linter.internalConstructors false

open Eo Smtm SmtEval
open Telos (Node Op Kind TypeNode AppShape)
open Telos.Frontend (SmtOps.Arity SmtOps.Decl SmtOps.Head)
open Telos.Frontend.Elab (resolveOp opTable)
open LogosTheories (Builder toRealTerm arithTerm toReals)
open TelosState TelosNodes TelosOperators
open TelosTheories (unmixed)

attribute [local instance] TelosTheories.style

/-! ## Units that depend on a sort -/

/-- The sorts of the arguments of a well-typed application. -/
theorem typed_args {k : Kind} (hk : Applies k) {c : Node} {cs : List Node} {T : TypeNode}
    (h1 : c.checkedType = some T) (h : (Node.app (.kind k) (c :: cs).toArray).checkedType ≠ none) :
    ∃ Ts, Node.checkKind k (T :: Ts) ≠ none := by
  rw [type_app hk, List.mapM_cons, h1] at h
  cases hm : cs.mapM Node.checkedType with
  | none => rw [hm] at h; exact absurd rfl h
  | some Ts => rw [hm] at h; exact ⟨Ts, h⟩

theorem typedNil_eq (op : UserOp) {c : Node} {T : TypeNode} (h : c.checkedType = some T) :
    Telos.Nil.typed.eval op c.toEo = Telos.typedNilOfType op T.asTy := by
  rw [Telos.Nil.eval, Telos.typedNil]
  exact congrArg _ (typeof_toSmt h)

/-- What `right_nary` needs of a unit. -/
def Unit (k : Kind) (op : UserOp) (unit : SmtType → SmtTerm) : Prop :=
  ∀ (c : Node) (cs : List Node) (T : TypeNode), c.checkedType = some T →
    (Node.app (.kind k) (c :: cs).toArray).checkedType ≠ none →
    __eo_to_smt (Telos.Nil.typed.eval op c.toEo) = unit T.asTy

theorem unit_of {k : Kind} {op : UserOp} {unit : SmtType → SmtTerm} (hk : Applies k)
    (h : ∀ T Ts, Node.checkKind k (T :: Ts) ≠ none →
      __eo_to_smt (Telos.typedNilOfType op T.asTy) = unit T.asTy) : Unit k op unit := by
  intro c cs T h1 h2
  obtain ⟨Ts, h3⟩ := typed_args hk h1 h2
  rw [typedNil_eq op h1, h T Ts h3]

theorem unit_plus : Unit .ADD .plus (LogosTheories.numberTerm 0) :=
  unit_of (by simp [Applies]) fun T Ts h => by
    cases T <;> first | rfl | exact congrArg SmtTerm.Rational (by simp [native_mk_rational])

theorem unit_mult : Unit .MULT .mult (LogosTheories.numberTerm 1) :=
  unit_of (by simp [Applies]) fun T Ts h => by
    cases T <;> first | rfl | exact congrArg SmtTerm.Rational (by simp [native_mk_rational])

theorem unit_concat : Unit .BITVECTOR_CONCAT .concat fun _ => .Binary 0 0 :=
  unit_of (by simp [Applies]) fun T Ts h => by
    cases T <;> first | rfl | exact absurd (by cases Ts <;> rfl) h

theorem unit_bvand : Unit .BITVECTOR_AND .bvand (LogosTheories.bitsTerm fun w => 2 ^ w - 1) :=
  unit_of (by simp [Applies]) fun T Ts _ => by cases T <;> rfl

theorem unit_bvor : Unit .BITVECTOR_OR .bvor (LogosTheories.bitsTerm fun _ => 0) :=
  unit_of (by simp [Applies]) fun T Ts _ => by cases T <;> rfl

theorem unit_bvxor : Unit .BITVECTOR_XOR .bvxor (LogosTheories.bitsTerm fun _ => 0) :=
  unit_of (by simp [Applies]) fun T Ts _ => by cases T <;> rfl

theorem unit_bvadd : Unit .BITVECTOR_ADD .bvadd (LogosTheories.bitsTerm fun _ => 0) :=
  unit_of (by simp [Applies]) fun T Ts _ => by cases T <;> rfl

theorem unit_bvmul : Unit .BITVECTOR_MULT .bvmul (LogosTheories.bitsTerm fun w => 1 % 2 ^ w) :=
  unit_of (by simp [Applies]) fun T Ts _ => by cases T <;> rfl

theorem toEo_valid {T : TypeNode} (h : T.valid = true) :
    TypeNode.eoOfSmt T.asTy = T.toEo ∧ __eo_to_smt_type T.toEo = T.asTy := by
  have := TypeNode.valid_sound T h
  exact ⟨by rw [TypeNode.eoOfSmt, this.roundtrip], this.translation⟩

theorem unit_seq : Unit .STRING_CONCAT .str_concat LogosTheories.emptySeqTerm :=
  unit_of (by simp [Applies]) fun T Ts h => by
    by_cases hT : ∀ e, T ≠ .sequence e
    · cases T <;> first | rfl | exact absurd rfl (hT _)
    obtain ⟨e, rfl⟩ : ∃ e, T = .sequence e := by simpa using hT
    have hc : ∀ e, Node.checkKind .STRING_CONCAT (.sequence e :: Ts) =
        if (TypeNode.sequence e).valid then Node.sameArgs (.sequence e) (.sequence e) (.sequence e :: Ts)
        else none := fun _ => rfl
    have hv : (TypeNode.sequence e).valid = true := by
      by_contra hv
      exact h ((hc e).trans (ite_eq_right hv))
    obtain ⟨h1, h2⟩ := toEo_valid hv
    have he : e.asTy ≠ .Char := e.asTy_ne_char
    rw [show (TypeNode.sequence e).asTy = .Seq e.asTy from rfl] at h1 h2 ⊢
    have e1 : Telos.typedNilOfType .str_concat (.Seq e.asTy) =
        .UOp1 .seq_empty (TypeNode.eoOfSmt (.Seq e.asTy)) := by
      generalize e.asTy = E at he ⊢
      cases E <;> first | rfl | exact absurd rfl he
    have e2 : LogosTheories.emptySeqTerm (.Seq e.asTy) = .seq_empty e.asTy := by
      generalize e.asTy = E at he ⊢
      cases E <;> first | rfl | exact absurd rfl he
    rw [e1, e2, h1]
    change __eo_to_smt_seq_empty (__eo_to_smt_type _) = _
    rw [h2]
    generalize e.asTy = E at he ⊢
    cases E <;> rfl

theorem right_plain {k : Kind} {ar : SmtOps.Arity} {g : Builder}
    (hk : ∀ cs, castNode (.kind k) cs = .app (.kind k) cs)
    (h : Right g (combineWith (fun cs => .app (.kind k) cs.toArray) ar)) : Right g (combine ar k) := by
  rw [combine_plain hk]; exact h

/-- Telos never applies such an operator to one argument (`TelosNotations.lean`). -/
theorem right_or_one {k : Kind} {T : SmtType → Bool} {one : SmtType → SmtTerm → SmtTerm} {g : Builder}
    (h : Right g (combine .rightAssocNil k)) :
    Right (LogosTheories.orOneTerm T one g) (combine .rightAssocNil k) := by
  intro cs Ts n S t ha hn hS ht
  refine h ha hn hS ?_
  match cs, Ts, ht with
  | [_], _, _ => simp [combine, combineWith] at hn
  | [], _, ht => simpa [LogosTheories.orOneTerm] using ht
  | _ :: _ :: _, _, ht => simpa [LogosTheories.orOneTerm] using ht

/-! ## Terms that depend on a sort -/

theorem right_bvredand : Right (LogosTheories.sortedTerm fun T a =>
    .bvcomp a (.bvnot (LogosTheories.bitsTerm (fun _ => 0) T))) (combine (.exact 1) .BITVECTOR_REDAND) :=
  right_sorted (fun _ => rfl) rfl (fun _ _ _ h => (Option.some.inj h).symm) (fun c T h h' => by
    obtain ⟨Ts, h3⟩ := typed_args (cs := []) (by simp [Applies]) h h'
    change SmtTerm.bvcomp c.toSmt (.bvnot (.Binary (__eo_to_smt_bv_size (__smtx_typeof c.toSmt)) 0)) = _
    rw [typeof_toSmt h]
    cases T <;> first | rfl | exact absurd rfl h3) (by simp)

theorem right_bvredor : Right (LogosTheories.sortedTerm fun T a =>
    .bvnot (.bvcomp a (LogosTheories.bitsTerm (fun _ => 0) T))) (combine (.exact 1) .BITVECTOR_REDOR) :=
  right_sorted (fun _ => rfl) rfl (fun _ _ _ h => (Option.some.inj h).symm) (fun c T h h' => by
    obtain ⟨Ts, h3⟩ := typed_args (cs := []) (by simp [Applies]) h h'
    change SmtTerm.bvnot (.bvcomp c.toSmt (.Binary (__eo_to_smt_bv_size (__smtx_typeof c.toSmt)) 0)) = _
    rw [typeof_toSmt h]
    cases T <;> first | rfl | exact absurd rfl h3) (by simp)

theorem right_set_is_empty : Right (LogosTheories.sortedTerm fun T s =>
    .eq s (LogosTheories.emptySetTerm T)) (combine (.exact 1) .SET_IS_EMPTY) :=
  right_sorted (fun _ => rfl) rfl (fun _ _ _ h => (Option.some.inj h).symm) (fun c T h h' => by
    obtain ⟨Ts, h3⟩ := typed_args (cs := []) (by simp [Applies]) h h'
    change SmtTerm.eq c.toSmt (.set_empty (__eo_to_smt_set_elem_type (__smtx_typeof c.toSmt))) = _
    rw [typeof_toSmt h]
    cases T <;> first | rfl | exact absurd rfl h3) (by simp)

theorem right_set_choose : Right (LogosTheories.sortedTerm LogosTheories.chooseTerm)
    (combine (.exact 1) .SET_CHOOSE) :=
  right_sorted (fun _ => rfl) rfl (fun _ _ _ h => (Option.some.inj h).symm) (fun c T h h' => by
    obtain ⟨Ts, h3⟩ := typed_args (cs := []) (by simp [Applies]) h h'
    change SmtTerm.map_diff c.toSmt (.set_empty (__eo_to_smt_set_elem_type (__smtx_typeof c.toSmt))) = _
    rw [typeof_toSmt h]
    cases T <;> first | rfl | exact absurd rfl h3) (by simp [LogosTheories.chooseTerm])

theorem right_set_is_singleton : Right (LogosTheories.sortedTerm fun T s =>
    .eq s (.set_singleton (LogosTheories.chooseTerm T s))) (combine (.exact 1) .SET_IS_SINGLETON) :=
  right_sorted (fun _ => rfl) rfl (fun _ _ _ h => (Option.some.inj h).symm) (fun c T h h' => by
    obtain ⟨Ts, h3⟩ := typed_args (cs := []) (by simp [Applies]) h h'
    change SmtTerm.eq c.toSmt (.set_singleton (.map_diff c.toSmt
      (.set_empty (__eo_to_smt_set_elem_type (__smtx_typeof c.toSmt))))) = _
    rw [typeof_toSmt h]
    cases T <;> first | rfl | exact absurd rfl h3) (by simp)

/-! ## `distinct` -/

theorem distinct_pairs (s : SmtTerm) (S : Term) : ∀ cs : List Node,
    __eo_to_smt_distinct_pairs s (Telos.eoRightAssocNil ._at__at_TypedList_cons
      (.Apply (.UOp ._at__at_TypedList_nil) S) (cs.map Node.toEo)) =
    (Terms cs).foldr (fun b acc => .and (.not (.eq s b)) acc) (.Boolean true)
  | [] => rfl
  | c :: cs => by
    rw [List.map_cons, Telos.eoRightAssocNil, Telos.eoApp2, __eo_to_smt_distinct_pairs, distinct_pairs s S cs]
    rfl

theorem distinct_all (S : Term) : ∀ cs : List Node,
    __eo_to_smt_distinct (Telos.eoRightAssocNil ._at__at_TypedList_cons
      (.Apply (.UOp ._at__at_TypedList_nil) S) (cs.map Node.toEo)) =
    LogosTheories.pairwise.all (fun a b => .not (.eq a b)) .and (.Boolean true) (Terms cs)
  | [] => rfl
  | c :: cs => by
    rw [List.map_cons, Telos.eoRightAssocNil, Telos.eoApp2, __eo_to_smt_distinct, distinct_pairs, distinct_all S cs]
    rfl

theorem right_distinct : Right (arithTerm (LogosTheories.pairwiseTerm fun a b => .not (.eq a b)))
    (combine .argList .DISTINCT) := by
  refine right_arith (mixes fun _ => rfl) (.inr (.inl rfl)) ?_
  intro cs Ts n T t ha h hT ht
  rw [combineWith] at h
  split at h <;> try contradiction
  obtain rfl := Option.some.inj h
  match cs, ha, ht with
  | a :: b :: rest, .cons h1 _, ht =>
    obtain rfl := Option.some.inj ht
    refine ⟨?_, fun i hi => by simp [LogosTheories.pairwise.all] at hi⟩
    have hne := toSmt_ne hT
    rw [toSmt_app] at hne ⊢
    have hs : (Op.kind .DISTINCT).eoShape = .typedList .distinct := rfl
    rw [hs, AppShape.toEo, ite_eq_left (by simp)] at hne ⊢
    have hn := typedNil_eq ._at__at_TypedList_cons h1.type
    rw [Telos.Nil.eval, Telos.typedNilOfType, ite_eq_right (TypeNode.asTy_ne _)] at hn
    rw [List.map_cons, List.headD_cons, hn] at hne ⊢
    change native_ite _ _ _ ≠ _ at hne
    change native_ite _ _ _ = _
    unfold native_ite at hne ⊢
    split at hne
    · contradiction
    · rename_i hc
      rw [ite_eq_right hc, ← List.map_cons, distinct_all]
      rfl

/-! ## The table -/

/-- The declarations of `x`. -/
def look (x : String) : List SmtOps.Decl :=
  Telos.Frontend.SmtOps.decls.toList.filter (·.name == x)

/-- What `opApp` builds from a declaration without indices. -/
def headNode (d : SmtOps.Decl) (cs : List Node) : Option Node :=
  match d.head with
  | .bool b => if cs.isEmpty then some (.const (.boolean b)) else none
  | .kind k => combine d.arity k cs
  | _ => none

/-- What Telos builds for `x` applied to `cs`, if no symbol of that name is declared. -/
def opNode (x : String) (cs : List Node) : Option Node :=
  (resolveOp (look x).toArray 0 cs.length).bind (headNode · cs)

theorem orElse_some {α : Type} {a b : Option α} {c : α} (h : (a <|> b) = some c) : a = some c ∨ b = some c := by
  cases a with
  | none => exact .inr h
  | some _ => exact .inl h

theorem resolve_one {d : SmtOps.Decl} {m : Nat} {d' : SmtOps.Decl}
    (h : resolveOp [d].toArray 0 m = some d') : d' = d := by
  unfold resolveOp at h
  have hm : ∀ {p : SmtOps.Decl → Bool} {q : SmtOps.Decl → Bool} {e : SmtOps.Decl},
      ([d].toArray.filter p).find? q = some e → e = d := by
    intro p q e he
    have := Array.mem_of_find?_eq_some he
    simpa using (Array.mem_filter.mp this).1
  dsimp only at h
  rcases orElse_some h with h | h <;> exact hm h

theorem one {x : String} {ar : SmtOps.Arity} {k : Kind} {g : Builder}
    (hl : look x = [⟨x, 0, ar, .kind k⟩]) (h : Right g (combine ar k)) : Right g (opNode x) := by
  intro cs Ts n T t ha hn hT ht
  obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.mp hn
  rw [hl] at h1
  obtain rfl := resolve_one h1
  exact h ha h2 hT ht

theorem boolean {x : String} {b : Bool} (hl : look x = [⟨x, 0, .exact 0, .bool b⟩]) :
    Right (LogosTheories.constantTerm (.Boolean b)) (opNode x) := by
  intro cs Ts n T t ha hn hT ht
  obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.mp hn
  rw [hl] at h1
  obtain rfl := resolve_one h1
  cases cs with
  | nil =>
    obtain rfl := Option.some.inj h2
    obtain rfl := Option.some.inj ht
    exact ⟨by simp [Node.toSmt, Node.toEo, Telos.Const.toEo], fun i hi => by simp at hi⟩
  | cons => contradiction

set_option maxRecDepth 100000 in
theorem minus : Right (unmixed (arithTerm LogosTheories.minusTerm)) (opNode "-") := by
  intro cs Ts n T t ha hn hT ht
  obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.mp hn
  rw [show look "-" = [⟨"-", 0, .leftAssoc, .kind .SUB⟩, ⟨"-", 0, .exact 1, .kind .NEG⟩] by rfl] at h1
  have : d = ⟨"-", 0, .leftAssoc, .kind .SUB⟩ ∨ d = ⟨"-", 0, .exact 1, .kind .NEG⟩ := by
    unfold resolveOp at h1
    rcases orElse_some h1 with h | h <;>
      simpa using (Array.mem_filter.mp (Array.mem_of_find?_eq_some h)).1
  rcases this with rfl | rfl
  · exact right_sub ha h2 hT ht
  · exact right_minus ha h2 hT ht

/-- The names whose builders are `unmixed`. -/
def mixed : List String := ["=", "<", "<=", ">", ">=", "-"]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem builders_right : ∀ p ∈ LogosTheories.builders, p.1 ≠ "tuple" →
    Right (if p.1 ∈ mixed then unmixed p.2 else p.2) (opNode p.1) := by
  unfold LogosTheories.builders
  simp only [List.forall_mem_cons]
  exact ⟨
    fun _ => boolean (by rfl),
    fun _ => boolean (by rfl),
    fun _ => one (k := .NOT) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .AND) (ar := .rightAssocNil) (by rfl) (right_or_one (right_plain (fun _ => rfl) (right_nary rfl rfl (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (by simp)))),
    fun _ => one (k := .OR) (ar := .rightAssocNil) (by rfl) (right_or_one (right_plain (fun _ => rfl) (right_nary rfl rfl (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (by simp)))),
    fun _ => one (k := .IMPLIES) (ar := .rightAssoc) (by rfl) (right_right (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .XOR) (ar := .leftAssoc) (by rfl) (right_left (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .EQUAL) (ar := .chainable) (by rfl) (right_mixed_chain (mixes fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .DISTINCT) (ar := .argList) (by rfl) (right_distinct),
    fun _ => one (k := .ITE) (ar := .exact 3) (by rfl) (right_ite),
    fun _ => one (k := .ADD) (ar := .rightAssocNil) (by rfl) (right_or_one (right_arith (mixes fun _ => rfl) (.inl rfl) (right_nary rfl rfl (fun _ _ => rfl) unit_plus (by simp)))),
    fun _ => one (k := .MULT) (ar := .rightAssocNil) (by rfl) (right_or_one (right_arith (mixes fun _ => rfl) (.inl rfl) (right_nary rfl rfl (fun _ _ => rfl) unit_mult (by simp)))),
    fun _ => minus,
    fun _ => one (k := .LT) (ar := .chainable) (by rfl) (right_mixed_chain (mixes fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .LEQ) (ar := .chainable) (by rfl) (right_mixed_chain (mixes fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .GT) (ar := .chainable) (by rfl) (right_mixed_chain (mixes fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .GEQ) (ar := .chainable) (by rfl) (right_mixed_chain (mixes fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .DIVISION) (ar := .leftAssoc) (by rfl) (right_division),
    fun _ => one (k := .INTS_DIVISION) (ar := .leftAssoc) (by rfl) (right_left (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .INTS_MODULUS) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .INTS_DIVISION_TOTAL) (ar := .leftAssoc) (by rfl) (right_two (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .INTS_MODULUS_TOTAL) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .DIVISION_TOTAL) (ar := .leftAssoc) (by rfl) (right_two (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .ABS) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .TO_REAL) (ar := .exact 1) (by rfl) (right_to_real),
    fun _ => one (k := .TO_INTEGER) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .IS_INTEGER) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .POW2) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .INTS_LOG2) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .INTS_ISPOW2) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .SELECT) (ar := .exact 2) (by rfl) (right_select),
    fun _ => one (k := .STORE) (ar := .exact 3) (by rfl) (right_store),
    fun _ => one (k := .BITVECTOR_CONCAT) (ar := .rightAssocNil) (by rfl) (right_plain (fun _ => rfl) (right_nary rfl rfl (fun _ _ => rfl) (unit := fun _ => .Binary 0 0) unit_concat (by simp))),
    fun _ => one (k := .BITVECTOR_NOT) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_NEG) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_AND) (ar := .rightAssocNil) (by rfl) (right_plain (fun _ => rfl) (right_nary rfl rfl (fun _ _ => rfl) unit_bvand (by simp))),
    fun _ => one (k := .BITVECTOR_OR) (ar := .rightAssocNil) (by rfl) (right_plain (fun _ => rfl) (right_nary rfl rfl (fun _ _ => rfl) unit_bvor (by simp))),
    fun _ => one (k := .BITVECTOR_XOR) (ar := .rightAssocNil) (by rfl) (right_plain (fun _ => rfl) (right_nary rfl rfl (fun _ _ => rfl) unit_bvxor (by simp))),
    fun _ => one (k := .BITVECTOR_ADD) (ar := .rightAssocNil) (by rfl) (right_plain (fun _ => rfl) (right_nary rfl rfl (fun _ _ => rfl) unit_bvadd (by simp))),
    fun _ => one (k := .BITVECTOR_MULT) (ar := .rightAssocNil) (by rfl) (right_plain (fun _ => rfl) (right_nary rfl rfl (fun _ _ => rfl) unit_bvmul (by simp))),
    fun _ => one (k := .BITVECTOR_NAND) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_NOR) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_XNOR) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_COMP) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_SUB) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_UDIV) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_UREM) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_SDIV) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_SREM) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_SMOD) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_SHL) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_LSHR) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_ASHR) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_ULE) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_UGT) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_UGE) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_SLT) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_SLE) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_SGT) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_SGE) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_UADDO) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_SADDO) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_UMULO) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_SMULO) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_USUBO) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_SSUBO) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_SDIVO) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_ULT) (ar := .chainable) (by rfl) (right_chain (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_NEGO) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_ULTBV) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_SLTBV) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_ITE) (ar := .exact 3) (by rfl) (right_ternary (fun _ => rfl) rfl (fun _ _ _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_REDAND) (ar := .exact 1) (by rfl) (right_bvredand),
    fun _ => one (k := .BITVECTOR_REDOR) (ar := .exact 1) (by rfl) (right_bvredor),
    fun _ => one (k := .BITVECTOR_UBV_TO_INT) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_UBV_TO_INT) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .BITVECTOR_SBV_TO_INT) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .STRING_CONCAT) (ar := .rightAssocNil) (by rfl) (right_plain (fun _ => rfl) (right_nary rfl rfl (fun _ _ => rfl) unit_seq (by simp))),
    fun _ => one (k := .STRING_LENGTH) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .STRING_SUBSTR) (ar := .exact 3) (by rfl) (right_ternary (fun _ => rfl) rfl (fun _ _ _ => rfl) (by simp)),
    fun _ => one (k := .STRING_CHARAT) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .STRING_CONTAINS) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .STRING_PREFIX) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .STRING_SUFFIX) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .STRING_INDEXOF) (ar := .exact 3) (by rfl) (right_ternary (fun _ => rfl) rfl (fun _ _ _ => rfl) (by simp)),
    fun _ => one (k := .STRING_REPLACE) (ar := .exact 3) (by rfl) (right_ternary (fun _ => rfl) rfl (fun _ _ _ => rfl) (by simp)),
    fun _ => one (k := .STRING_REPLACE_ALL) (ar := .exact 3) (by rfl) (right_ternary (fun _ => rfl) rfl (fun _ _ _ => rfl) (by simp)),
    fun _ => one (k := .STRING_UPDATE) (ar := .exact 3) (by rfl) (right_ternary (fun _ => rfl) rfl (fun _ _ _ => rfl) (by simp)),
    fun _ => one (k := .STRING_REV) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .STRING_TO_LOWER) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .STRING_TO_UPPER) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .STRING_IS_DIGIT) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .STRING_TO_CODE) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .STRING_FROM_CODE) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .STRING_STOI) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .STRING_ITOS) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .STRING_LT) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .STRING_LEQ) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .STRING_TO_REGEXP) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .STRING_IN_REGEXP) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .STRING_REPLACE_RE) (ar := .exact 3) (by rfl) (right_ternary (fun _ => rfl) rfl (fun _ _ _ => rfl) (by simp)),
    fun _ => one (k := .STRING_REPLACE_RE_ALL) (ar := .exact 3) (by rfl) (right_ternary (fun _ => rfl) rfl (fun _ _ _ => rfl) (by simp)),
    fun _ => one (k := .STRING_INDEXOF_RE) (ar := .exact 3) (by rfl) (right_ternary (fun _ => rfl) rfl (fun _ _ _ => rfl) (by simp)),
    fun _ => one (k := .REGEXP_NONE) (ar := .exact 0) (by rfl) (right_constant (fun _ => rfl) rfl rfl (by simp)),
    fun _ => one (k := .REGEXP_ALL) (ar := .exact 0) (by rfl) (right_constant (fun _ => rfl) rfl rfl (by simp)),
    fun _ => one (k := .REGEXP_ALLCHAR) (ar := .exact 0) (by rfl) (right_constant (fun _ => rfl) rfl rfl (by simp)),
    fun _ => one (k := .REGEXP_CONCAT) (ar := .rightAssocNil) (by rfl) (right_plain (fun _ => rfl) (right_nary rfl rfl (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (by simp))),
    fun _ => one (k := .REGEXP_UNION) (ar := .rightAssocNil) (by rfl) (right_plain (fun _ => rfl) (right_nary rfl rfl (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (by simp))),
    fun _ => one (k := .REGEXP_INTER) (ar := .rightAssocNil) (by rfl) (right_plain (fun _ => rfl) (right_nary rfl rfl (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (by simp))),
    fun _ => one (k := .REGEXP_STAR) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .REGEXP_PLUS) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .REGEXP_OPT) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .REGEXP_COMPLEMENT) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .REGEXP_DIFF) (ar := .leftAssoc) (by rfl) (right_left (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .REGEXP_RANGE) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .SEQ_UNIT) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .SEQ_NTH) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .STRING_CONCAT) (ar := .rightAssocNil) (by rfl) (right_plain (fun _ => rfl) (right_nary rfl rfl (fun _ _ => rfl) unit_seq (by simp))),
    fun _ => one (k := .STRING_LENGTH) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .STRING_SUBSTR) (ar := .exact 3) (by rfl) (right_ternary (fun _ => rfl) rfl (fun _ _ _ => rfl) (by simp)),
    fun _ => one (k := .STRING_CHARAT) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .STRING_CONTAINS) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .STRING_PREFIX) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .STRING_SUFFIX) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .STRING_INDEXOF) (ar := .exact 3) (by rfl) (right_ternary (fun _ => rfl) rfl (fun _ _ _ => rfl) (by simp)),
    fun _ => one (k := .STRING_REPLACE) (ar := .exact 3) (by rfl) (right_ternary (fun _ => rfl) rfl (fun _ _ _ => rfl) (by simp)),
    fun _ => one (k := .STRING_REPLACE_ALL) (ar := .exact 3) (by rfl) (right_ternary (fun _ => rfl) rfl (fun _ _ _ => rfl) (by simp)),
    fun _ => one (k := .STRING_UPDATE) (ar := .exact 3) (by rfl) (right_ternary (fun _ => rfl) rfl (fun _ _ _ => rfl) (by simp)),
    fun _ => one (k := .STRING_REV) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .SET_SINGLETON) (ar := .exact 1) (by rfl) (right_unary (fun _ => rfl) rfl (fun _ => rfl) (by simp)),
    fun _ => one (k := .SET_UNION) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .SET_INTER) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .SET_MINUS) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .SET_MEMBER) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .SET_SUBSET) (ar := .exact 2) (by rfl) (right_binary (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .SET_INSERT) (ar := .rightAssoc) (by rfl) (right_right (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)),
    fun _ => one (k := .SET_IS_EMPTY) (ar := .exact 1) (by rfl) (right_set_is_empty),
    fun _ => one (k := .SET_CHOOSE) (ar := .exact 1) (by rfl) (right_set_choose),
    fun _ => one (k := .SET_IS_SINGLETON) (ar := .exact 1) (by rfl) (right_set_is_singleton),
    fun h => absurd rfl h,
    fun _ => one (k := .TUPLE_UNIT) (ar := .exact 0) (by rfl) (right_constant (fun _ => rfl) rfl rfl (by simp)),
    fun _ h => absurd h List.not_mem_nil⟩

theorem mem_of_lookup {β : Type} {x : String} {y : β} : ∀ {l : List (String × β)},
    l.lookup x = some y → (x, y) ∈ l
  | (z, w) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i he
      rw [eq_of_beq he, Option.some.inj h]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem operators_right {x : String} {g : Builder} (h : TelosTheories.builder x = some g)
    (hx : x ≠ "tuple") : Right g (opNode x) := by
  obtain ⟨g', h1, rfl⟩ := Option.map_eq_some_iff.mp h
  exact builders_right (x, g') (mem_of_lookup h1) hx

end Noesis.TelosTable
