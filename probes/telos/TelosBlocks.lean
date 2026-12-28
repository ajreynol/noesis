import TelosNames
import TelosTheories
import ReaderOperators

/-!
# The order of the datatypes in a block

Logos's terms list the datatypes of a block so that each has a value whose fields need only those
after it. Telos finds the order from the names in the file, and Noesis from the sorts that it read.
It is the same order.
-/

namespace Noesis.TelosBlocks

set_option autoImplicit false

open Smtm SmtEval Eo
open LogosTheories (ready inRounds)
open TelosNames
open Telos.Frontend.Elab (productiveOrder)

/-- A constructor with fields of the sorts `Ts`. -/
def fieldsOf (Ts : List SmtType) : SmtDatatypeCons := Ts.foldr .cons .unit

/-- The datatype whose constructors have fields of the sorts `cs`. -/
def dtOf (cs : List (List SmtType)) : SmtDatatype := cs.foldr (fun Ts r => .sum (fieldsOf Ts) r) .null

theorem fieldsReady_eq (placed : List (native_String × SmtDatatype)) : ∀ Ts : List SmtType,
    ready.fieldsReady placed (fieldsOf Ts) =
      Ts.all fun T => match T with | .TypeRef x => placed.any (·.1 = x) | _ => true
  | [] => rfl
  | T :: Ts => by
    rw [List.all_cons, ← fieldsReady_eq placed Ts]
    cases T <;> simp [fieldsOf, ready.fieldsReady]

theorem ready_eq (placed : List (native_String × SmtDatatype)) : ∀ cs : List (List SmtType),
    ready placed (dtOf cs) = cs.any fun Ts => ready.fieldsReady placed (fieldsOf Ts)
  | [] => rfl
  | Ts :: cs => by
    rw [List.any_cons, ← ready_eq placed cs]
    rfl

/-- What Telos and Noesis see of a field: a reference to a datatype of the block, or none. -/
inductive Refers (names : List String) (nm : String → native_String) : Option String → SmtType → Prop
  | ref {x : String} : x ∈ names → Refers names nm (some x) (.TypeRef (nm x))
  | other {T : SmtType} : (∀ x, T ≠ .TypeRef x) → Refers names nm none T

variable {names : List String} {nm : String → native_String}

theorem all_ready {placed : List String} {placed' : List (native_String × SmtDatatype)}
    (h : ∀ x ∈ names, x ∈ placed ↔ ∃ p ∈ placed', p.1 = nm x) {fs : List (Option String)} {Ts : List SmtType}
    (hf : List.Forall₂ (Refers names nm) fs Ts) :
    (fs.filterMap id).all placed.contains = ready.fieldsReady placed' (fieldsOf Ts) := by
  rw [fieldsReady_eq]
  induction hf with
  | nil => rfl
  | cons h1 _ ih =>
    rw [List.all_cons, ← ih]
    cases h1 with
    | @ref x hx =>
      have : placed.contains x = placed'.any (·.1 = nm x) := by
        rw [Bool.eq_iff_iff]
        simpa using h _ hx
      dsimp only
      rw [← this]
      rfl
    | other hT =>
      rename_i T _
      rw [List.filterMap_cons_none rfl]
      split
      · exact absurd rfl (hT _)
      · rfl

theorem any_ready {placed : List String} {placed' : List (native_String × SmtDatatype)}
    (h : ∀ x ∈ names, x ∈ placed ↔ ∃ p ∈ placed', p.1 = nm x) {cs : List (List (Option String))}
    {Tss : List (List SmtType)} (hc : List.Forall₂ (List.Forall₂ (Refers names nm)) cs Tss) :
    productiveOrder.witnessableBy placed (cs.map (·.filterMap id)) = ready placed' (dtOf Tss) := by
  rw [ready_eq]
  unfold productiveOrder.witnessableBy
  induction hc with
  | nil => rfl
  | cons h1 _ ih =>
    rw [List.map_cons, List.any_cons, List.any_cons, ← ih, all_ready h h1]

/-- **Both put the datatypes of a block in the same order.** `row i` is what Noesis has for the
datatype at `i`. -/
theorem go_rounds (hnm : ∀ x ∈ names, ∀ y ∈ names, nm x = nm y → x = y) {row : Nat → native_String × SmtDatatype} :
    ∀ (fuel : Nat) {placed : List String} {rest : List ((String × List (List String)) × Nat)} {order : List Nat},
      (∀ d ∈ rest, d.1.1 ∈ names ∧ (row d.2).1 = nm d.1.1 ∧ ∃ cs Tss, d.1.2 = cs.map (·.filterMap id) ∧
        (row d.2).2 = dtOf Tss ∧ List.Forall₂ (List.Forall₂ (Refers names nm)) cs Tss) →
      (∀ x ∈ names, x ∈ placed ↔ ∃ p ∈ order.map row, p.1 = nm x) →
      (productiveOrder.go fuel placed rest order).map row = inRounds fuel (order.map row) (rest.map (row ·.2))
  | 0, placed, rest, order, _, _ => by
    rw [productiveOrder.go, inRounds, List.map_append, List.map_map]
    rfl
  | fuel + 1, placed, rest, order, hr, hp => by
    have hw : ∀ d ∈ rest, productiveOrder.witnessableBy placed d.1.2 = ready (order.map row) (row d.2).2 := by
      intro d hd
      obtain ⟨-, -, cs, Tss, h1, h2, h3⟩ := hr d hd
      rw [h1, h2, any_ready hp h3]
    have h1 : (rest.map (row ·.2)).filter (fun d => ready (order.map row) d.2) =
        (rest.filter fun d => productiveOrder.witnessableBy placed d.1.2).map (row ·.2) := by
      rw [List.filter_map]
      congr 1
      exact List.filter_congr fun d hd => (hw d hd).symm
    have h2 : (rest.map (row ·.2)).filter (fun d => !ready (order.map row) d.2) =
        (rest.filter fun d => !productiveOrder.witnessableBy placed d.1.2).map (row ·.2) := by
      rw [List.filter_map]
      congr 1
      exact List.filter_congr fun d hd => by simp [hw d hd]
    rw [productiveOrder.go, inRounds, h1, h2, List.partition_eq_filter_filter]
    dsimp only
    have h3 : (rest.filter (not ∘ fun d => productiveOrder.witnessableBy placed d.1.2)) =
        rest.filter fun d => !productiveOrder.witnessableBy placed d.1.2 := rfl
    rw [h3]
    split
    · rename_i he
      have he := List.isEmpty_iff.mp he
      have hrest : rest.filter (fun d => !productiveOrder.witnessableBy placed d.1.2) = rest :=
        List.filter_eq_self.mpr fun d hd => by
          have := List.filter_eq_nil_iff.mp he d hd
          simpa using this
      rw [he, hrest, List.map_nil, List.nil_append]
      -- A round that puts nothing changes nothing, and so do those after it.
      have stop : ∀ n (rs ps : List (native_String × SmtDatatype)), rs.filter (fun d => ready ps d.2) = [] →
          inRounds n ps rs = rs ++ ps := by
        intro n
        induction n with
        | zero => exact fun _ _ _ => rfl
        | succ n ih =>
          intro rs ps h
          have h' : rs.filter (fun d => !ready ps d.2) = rs := List.filter_eq_self.mpr fun d hd => by
            have := List.filter_eq_nil_iff.mp h d hd
            simpa using this
          rw [inRounds, h, h', List.nil_append, ih _ _ h]
      rw [stop _ _ _ (by rw [h1, he, List.map_nil]), List.map_append, List.map_map]
      rfl
    · have key := go_rounds hnm (row := row) fuel
        (placed := placed ++ (rest.filter fun d => productiveOrder.witnessableBy placed d.1.2).map (·.1.1))
        (rest := rest.filter fun d => !productiveOrder.witnessableBy placed d.1.2)
        (order := (rest.filter fun d => productiveOrder.witnessableBy placed d.1.2).map (·.2) ++ order)
        (fun d hd => hr d (List.mem_of_mem_filter hd)) ?_
      · rw [key, List.map_append, List.map_map]
        rfl
      · intro x hx
        rw [List.mem_append, hp x hx, List.map_append]
        constructor
        · rintro (⟨p, h4, h5⟩ | h4)
          · exact ⟨p, List.mem_append_right _ h4, h5⟩
          · obtain ⟨d, h6, rfl⟩ := List.mem_map.mp h4
            exact ⟨row d.2, List.mem_append_left _ (List.mem_map.mpr ⟨d.2, List.mem_map.mpr ⟨d, h6, rfl⟩, rfl⟩),
              (hr d (List.mem_of_mem_filter h6)).2.1⟩
        · rintro ⟨p, h4, h5⟩
          rcases List.mem_append.mp h4 with h4 | h4
          · obtain ⟨i, h8, h9⟩ := List.mem_map.mp h4
            obtain ⟨d, h10, rfl⟩ := List.mem_map.mp h8
            obtain ⟨h6, h7, -⟩ := hr d (List.mem_of_mem_filter h10)
            exact .inr (List.mem_map.mpr ⟨d, h10, hnm _ h6 _ hx (h7.symm.trans (h9 ▸ h5))⟩)
          · exact .inl ⟨p, h4, h5⟩

theorem go_perm : ∀ (fuel : Nat) (placed : List String) (rest : List ((String × List (List String)) × Nat))
    (order : List Nat), (productiveOrder.go fuel placed rest order).Perm (rest.map (·.2) ++ order)
  | 0, _, _, _ => .refl _
  | fuel + 1, placed, rest, order => by
    rw [productiveOrder.go, List.partition_eq_filter_filter]
    dsimp only
    split
    · exact .refl _
    · refine (go_perm fuel _ _ _).trans ?_
      rw [← List.append_assoc, ← List.map_append]
      exact ((List.perm_append_comm.trans (List.filter_append_perm _ rest)).map _).append_right order

/-- What Telos sees of the sort of a field. -/
def refOf (names : List String) : Telos.Sexp → Option String
  | .atom ty => if names.contains ty then some ty else none
  | _ => none

/-- A datatype as Telos keeps it: its constructors, and the selectors of each with their sorts. -/
abbrev Constructors := List (String × List (String × Telos.Sexp))

def refsOf (names : List String) (cs : Constructors) : List (List String) :=
  cs.map fun c => c.2.filterMap fun f => refOf names f.2

/-- The order in which Telos declares the datatypes. -/
def orderOf (names : List String) (ctors : List Constructors) : List Nat :=
  productiveOrder (names.zip (ctors.map (refsOf names)))

theorem order_perm {ctors : List Constructors} (h : names.length = ctors.length) :
    (orderOf names ctors).Perm (List.range names.length) := by
  refine (go_perm _ _ _ _).trans ?_
  rw [List.append_nil, List.zipIdx_map_snd, List.length_zip, List.length_map, ← h, Nat.min_self]
  rw [List.range_eq_range']

/-- What Noesis has for the datatype at `i`. -/
def rowOf (nm : String → native_String) (names : List String) (Tsss : List (List (List SmtType))) (i : Nat) :
    native_String × SmtDatatype := (nm (names.getD i ""), dtOf (Tsss.getD i []))

theorem order_rows (hnm : ∀ x ∈ names, ∀ y ∈ names, nm x = nm y → x = y) {ctors : List Constructors}
    {Tsss : List (List (List SmtType))} (hl : names.length = ctors.length)
    (hf : List.Forall₂ (List.Forall₂ fun (c : String × List (String × Telos.Sexp)) Ts =>
      List.Forall₂ (fun f T => Refers names nm (refOf names f.2) T) c.2 Ts) ctors Tsss) :
    (orderOf names ctors).map (rowOf nm names Tsss) =
      inRounds names.length [] ((List.range names.length).map (rowOf nm names Tsss)) := by
  have hl' := hf.length_eq
  unfold orderOf productiveOrder
  rw [go_rounds hnm (row := rowOf nm names Tsss) _ ?_ (by simp)]
  · have : ((names.zip (ctors.map (refsOf names))).zipIdx.map fun d => rowOf nm names Tsss d.2) =
        ((names.zip (ctors.map (refsOf names))).zipIdx.map (·.2)).map (rowOf nm names Tsss) := by
      rw [List.map_map]; rfl
    rw [this, List.zipIdx_map_snd, List.length_zip, List.length_map, ← hl, Nat.min_self, List.map_nil,
      List.range_eq_range']
  · rintro ⟨⟨x, refs⟩, i⟩ hd
    have hd := List.mk_mem_zipIdx_iff_getElem?.mp hd
    rw [List.getElem?_zip_eq_some, List.getElem?_map] at hd
    obtain ⟨h1, h2⟩ := hd
    obtain ⟨cs, h7, rfl⟩ := Option.map_eq_some_iff.mp h2
    obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.mp h7
    have h5 : i < Tsss.length := hl' ▸ h3
    have h6 := (List.forall₂_iff_get.mp hf).2 i h3 h5
    simp only [List.get_eq_getElem, h4] at h6
    refine ⟨List.mem_of_getElem? h1, ?_, cs.map fun c => c.2.map fun f => refOf names f.2, Tsss[i], ?_, ?_, ?_⟩
    · simp [rowOf, List.getD_eq_getElem?_getD, h1]
    · simp [refsOf, List.filterMap_map, Function.comp_def]
    · simp [rowOf, List.getD_eq_getElem?_getD, h5]
    · rw [List.forall₂_map_left_iff]
      exact h6.imp fun c Ts h => List.forall₂_map_left_iff.mpr h

/-! ## The sorts of the fields -/

open Telos (TypeNode DtDecl Dt DtCons)
open Telos.Frontend.Elab (mkDt)

/-- The CPC term of a field's sort has the field's sort. (Logos has guards there, which Telos's
nodes for sorts do not have.) -/
def Exact (T : TypeNode) : Prop := __eo_to_smt_type T.toEo = T.asTy

theorem wf_component {T : SmtType} (h : native_and (__smtx_inhabited_type T) (__smtx_type_wf_rec T) = true) :
    __smtx_type_wf_rec T = true := by
  simp only [native_and, Bool.and_eq_true] at h
  exact h.2

theorem guard_ok {T U : SmtType} (h : T ≠ .None) : __smtx_typeof_guard T U = U := by
  simp [__smtx_typeof_guard, native_ite, native_Teq, h]

/-- Each field can be the component of a sort. -/
def Components : SmtDatatypeCons → Prop
  | .unit => True
  | .cons T c => __smtx_type_wf_component T = true ∧ Components c

theorem components_ok : ∀ {c : SmtDatatypeCons}, Components c →
    __smtx_dt_cons_inhabited c .nil = true ∧ ∀ D, __smtx_dt_cons_wf_rec D c = true
  | .unit, _ => by simp [__smtx_dt_cons_inhabited, __smtx_dt_cons_wf_rec]
  | .cons T c, ⟨h1, h2⟩ => by
    obtain ⟨h3, h4⟩ := components_ok h2
    have hn : ∀ s, T ≠ .TypeRef s := by
      rintro s rfl
      simp [__smtx_type_wf_component, native_and] at h1
    simp only [__smtx_type_wf_component, native_and, Bool.and_eq_true] at h1
    refine ⟨?_, fun D => ?_⟩
    · rw [__smtx_dt_cons_inhabited.eq_2 _ _ _ hn, h1.1, h3]; rfl
    · rw [__smtx_dt_cons_wf_rec.eq_2 _ _ _ hn, h1.1, h1.2, h4]; rfl

theorem components_wf {c : SmtDatatypeCons} (h : Components c) :
    __smtx_type_wf_component (Telos.Node.tupleSmt c) = true := by
  obtain ⟨h1, h2⟩ := components_ok h
  simp [Telos.Node.tupleSmt, __eo_to_smt_tuple_decl, __smtx_type_wf_component, __smtx_type_wf_rec,
    __smtx_inhabited_type, __smtx_decl_inhabited, __smtx_dt_inhabited, __smtx_dd_has_dt, __smtx_decl_wf_rec,
    __smtx_dt_wf_rec, h1, h2, native_and, native_or, native_not, native_streq, native_ite]

/-- The components of a well-formed tuple. None is a datatype of the block that is being declared. -/
theorem tuple_components {T : TypeNode} (hp : Plain T) : ∀ {D : SmtDatatypeDecl},
    (∀ s, __smtx_dd_has_dt s D = true → __eo_to_smt_reserved_datatype_name s = true) →
    __smtx_dt_cons_wf_rec D T.tupleFields = true → Components T.tupleFields := by
  induction hp with
  | @tuple a r ha hr h1 ih0 ih =>
    clear ih0
    intro D hD h
    rw [TypeNode.tupleFields] at h ⊢
    have hn : ∀ s, a.asTy ≠ .TypeRef s := by
      intro s hs
      rw [hs, __smtx_dt_cons_wf_rec] at h
      simp only [native_and, Bool.and_eq_true] at h
      have h3 := hD s h.1
      cases ha <;> simp [TypeNode.asTy, Telos.Node.tupleSmt] at hs
      rename_i h4
      rw [← hs, h4] at h3
      contradiction
    rw [__smtx_dt_cons_wf_rec.eq_2 _ _ _ hn] at h
    simp only [native_and, Bool.and_eq_true] at h
    exact ⟨by simpa only [__smtx_type_wf_component, native_and, Bool.and_eq_true] using h.1, ih hD h.2⟩
  | _ => exact fun _ _ => trivial

theorem exact_wf {T : TypeNode} (hp : Plain T) : __smtx_type_wf_rec T.asTy = true → Exact T := by
  unfold Exact
  induction hp with
  | boolean | integer | real | string | regExp | unitTuple | sort => exact fun _ => rfl
  | bitVector h =>
    intro _
    rw [TypeNode.toEo, __eo_to_smt_type, TypeNode.asTy]
    simp [native_ite, native_zleq, h, native_int_to_nat]
  | array hi he ih1 ih2 =>
    intro h
    rw [TypeNode.asTy, __smtx_type_wf_rec] at h
    simp only [native_and, Bool.and_eq_true] at h
    rw [TypeNode.toEo, __eo_to_smt_type, ih1 h.1.2, ih2 h.2.2, TypeNode.asTy]
    rw [guard_ok (TypeNode.asTy_ne _), guard_ok (TypeNode.asTy_ne _)]
  | sequence he ih =>
    intro h
    rw [TypeNode.asTy, __smtx_type_wf_rec] at h
    simp only [native_and, Bool.and_eq_true] at h
    rw [TypeNode.toEo, __eo_to_smt_type, ih h.2, TypeNode.asTy]
    · rw [guard_ok (TypeNode.asTy_ne _)]
  | set he ih =>
    intro h
    rw [TypeNode.asTy, __smtx_type_wf_rec] at h
    simp only [native_and, Bool.and_eq_true] at h
    rw [TypeNode.toEo, __eo_to_smt_type, ih h.2, TypeNode.asTy]
    · rw [guard_ok (TypeNode.asTy_ne _)]
  | function ha hr => intro h; contradiction
  | @tuple a r ha hr h1 ih1 ih2 =>
    intro h
    have h2 : Components (TypeNode.tuple a r).tupleFields := by
      refine tuple_components (.tuple ha hr h1)
        (D := __eo_to_smt_tuple_decl (.sum (TypeNode.tuple a r).tupleFields .null)) (fun s hs => ?_) ?_
      · simp only [__eo_to_smt_tuple_decl, __smtx_dd_has_dt, native_or, native_streq, Bool.or_false, decide_eq_true_eq] at hs
        subst hs
        rfl
      · rw [TypeNode.asTy_tuple (t := .tuple a r) rfl, Telos.Node.tupleSmt, __smtx_type_wf_rec] at h
        simp only [native_and, Bool.and_eq_true, __eo_to_smt_tuple_decl, __smtx_decl_wf_rec, __smtx_dt_wf_rec] at h
        exact h.2.1.1
    have h3 := components_wf h2
    obtain ⟨h4, h5⟩ := h2
    have h6 := components_wf h5
    rw [← TypeNode.asTy_tuple h1] at h6
    have h7 : ∀ {U : SmtType}, __smtx_type_wf_component U = true → __smtx_type_wf_rec U = true := fun h => by
      simp only [__smtx_type_wf_component, native_and, Bool.and_eq_true] at h
      exact h.2
    rw [TypeNode.toEo, __eo_to_smt_type, ih1 (h7 h4), ih2 (h7 h6), TypeNode.asTy_tuple h1, TypeNode.asTy_tuple (t := .tuple a r) rfl]
    have h8 : __eo_to_smt_type_tuple a.asTy (Telos.Node.tupleSmt r.tupleFields) =
        Telos.Node.tupleSmt (TypeNode.tuple a r).tupleFields := by
      simp [Telos.Node.tupleSmt, __eo_to_smt_tuple_decl, __eo_to_smt_type_tuple, native_streq, native_and, native_ite, h4,
        TypeNode.tupleFields]
    have h9 : __smtx_type_wf (Telos.Node.tupleSmt (TypeNode.tuple a r).tupleFields) = true := h3
    rw [h8, h9]
    rfl
  | datatype h _ =>
    intro _
    rw [TypeNode.toEo, __eo_to_smt_type, h, TypeNode.asTy]
    rfl
  | typeRef h =>
    intro _
    rw [TypeNode.toEo, __eo_to_smt_type, h, TypeNode.asTy]
    rfl

/-- **Telos accepts a plain sort that Noesis accepts.** -/
theorem plain_valid {T : TypeNode} (hp : Plain T) (h : __smtx_type_wf T.asTy = true) : T.valid = true := by
  have component : ∀ {U : TypeNode}, Plain U → __smtx_type_wf_component U.asTy = true → U.componentKind = true ∧ U.valid = true := by
    intro U hU hw
    have hw' := hw
    simp only [__smtx_type_wf_component, native_and, Bool.and_eq_true] at hw'
    refine TelosTypes.component_valid U hU.proper ?_
    change __smtx_type_wf_component (__eo_to_smt_type U.toEo) = true
    rw [exact_wf hU hw'.2]
    exact hw
  induction hp with
  | regExp => rfl
  | function ha hr _ ih =>
    simp only [TypeNode.asTy, __smtx_type_wf, native_and, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := component ha h.1
    simp [TypeNode.valid, h1, h2, ih h.2]
  | boolean | integer | real | string | unitTuple | sort => rfl
  | bitVector hw => simpa [TypeNode.valid] using hw
  | array h1 h2 => exact (component (.array h1 h2) (by simpa only [TypeNode.asTy, __smtx_type_wf] using h)).2
  | sequence h1 => exact (component (.sequence h1) (by simpa only [TypeNode.asTy, __smtx_type_wf] using h)).2
  | set h1 => exact (component (.set h1) (by simpa only [TypeNode.asTy, __smtx_type_wf] using h)).2
  | tuple h1 h2 h3 => exact (component (.tuple h1 h2 h3) (by simpa only [TypeNode.asTy, Telos.Node.tupleSmt, __smtx_type_wf] using h)).2
  | datatype h1 h2 => exact (component (.datatype h1 h2) (by simpa only [TypeNode.asTy, __smtx_type_wf] using h)).2
  | typeRef h1 => exact (component (.typeRef h1) (by simpa only [TypeNode.asTy, __smtx_type_wf] using h)).2

theorem asTy_ref {T : TypeNode} {x : native_String} (h : T.asTy = .TypeRef x) : ∃ s, T = .typeRef s := by
  cases T <;> first | exact ⟨_, rfl⟩ | (simp [TypeNode.asTy, Telos.Node.tupleSmt] at h)

theorem exact_ref {s : String} (hp : Plain (.typeRef s)) : Exact (.typeRef s) := by
  cases hp with
  | typeRef h =>
    unfold Exact
    rw [TypeNode.toEo, __eo_to_smt_type, h, TypeNode.asTy]
    rfl

/-- The sorts of the fields of a well-formed datatype. -/
theorem exact_field {D : SmtDatatypeDecl} : ∀ {Fs : List TypeNode}, (∀ F ∈ Fs, Plain F) →
    __smtx_dt_cons_wf_rec D (fieldsOf (Fs.map TypeNode.asTy)) = true → ∀ F ∈ Fs, Exact F
  | F :: Fs, hp, h, G, hG => by
    rw [List.map_cons] at h
    change __smtx_dt_cons_wf_rec D (.cons F.asTy (fieldsOf (Fs.map TypeNode.asTy))) = true at h
    have h' : ((∃ x, F.asTy = .TypeRef x) ∨ __smtx_type_wf_rec F.asTy = true) ∧
        __smtx_dt_cons_wf_rec D (fieldsOf (Fs.map TypeNode.asTy)) = true := by
      unfold __smtx_dt_cons_wf_rec at h
      split at h
      · rename_i heq
        simp only [SmtDatatypeCons.cons.injEq] at heq
        simp only [native_and, Bool.and_eq_true] at h
        exact ⟨.inl ⟨_, heq.1⟩, heq.2 ▸ h.2⟩
      · rename_i heq
        simp only [SmtDatatypeCons.cons.injEq] at heq
        simp only [native_and, Bool.and_eq_true] at h
        exact ⟨.inr (heq.1 ▸ h.1.2), heq.2 ▸ h.2⟩
      · contradiction
    rcases List.mem_cons.mp hG with rfl | hG
    · rcases h'.1 with ⟨x, hx⟩ | hw
      · obtain ⟨s, rfl⟩ := asTy_ref hx
        exact exact_ref (hp _ (.head _))
      · exact exact_wf (hp _ (.head _)) hw
    · exact exact_field (fun F hF => hp F (.tail _ hF)) h'.2 G hG

theorem exact_fields {D : SmtDatatypeDecl} : ∀ {Fss : List (List TypeNode)}, (∀ Fs ∈ Fss, ∀ F ∈ Fs, Plain F) →
    __smtx_dt_wf_rec D (dtOf (Fss.map (·.map TypeNode.asTy))) = true → ∀ Fs ∈ Fss, ∀ F ∈ Fs, Exact F
  | Fs :: Fss, hp, h, Gs, hG => by
    rw [List.map_cons] at h
    change __smtx_dt_wf_rec D (.sum _ (dtOf (Fss.map (·.map TypeNode.asTy)))) = true at h
    rw [__smtx_dt_wf_rec] at h
    simp only [native_and, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hG with rfl | hG
    · exact exact_field (hp _ (.head _)) h.1
    · exact exact_fields (fun F hF => hp F (.tail _ hF)) h.2 Gs hG

theorem fields_smt : ∀ {Fs : List TypeNode}, (∀ F ∈ Fs, Exact F) →
    __eo_to_smt_datatype_cons (DtCons.toEo (Fs.foldr .cons .unit)) = fieldsOf (Fs.map TypeNode.asTy)
  | [], _ => rfl
  | F :: Fs, h => by
    rw [List.foldr_cons, DtCons.toEo, __eo_to_smt_datatype_cons, fields_smt fun G hG => h G (.tail _ hG), h F (.head _)]
    rfl

theorem dt_smt : ∀ {Fss : List (List TypeNode)}, (∀ Fs ∈ Fss, ∀ F ∈ Fs, Exact F) →
    __eo_to_smt_datatype (Dt.toEo (mkDt Fss)) = dtOf (Fss.map (·.map TypeNode.asTy))
  | [], _ => rfl
  | Fs :: Fss, h => by
    change __eo_to_smt_datatype (Dt.toEo (.sum (Fs.foldr .cons .unit) (mkDt Fss))) = _
    rw [Dt.toEo, __eo_to_smt_datatype, dt_smt fun G hG => h G (.tail _ hG), fields_smt (h Fs (.head _))]
    rfl

/-- The declaration of the datatypes `rows`. -/
def declOf (rows : List (native_String × SmtDatatype)) : SmtDatatypeDecl := rows.foldr (fun d => .cons d.1 d.2) .nil

theorem wf_rows {D : SmtDatatypeDecl} : ∀ {rows : List (native_String × SmtDatatype)},
    __smtx_decl_wf_rec D (declOf rows) = true → ∀ r ∈ rows, __smtx_dt_wf_rec D r.2 = true
  | r :: rows, h, q, hq => by
    change __smtx_decl_wf_rec D (.cons r.1 r.2 (declOf rows)) = true at h
    rw [__smtx_decl_wf_rec] at h
    simp only [native_and, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1
    · exact wf_rows h.2.2.1 q hq

/-- The block that Telos keeps. -/
def blockOf (src : String → String) (names : List String) (fields : List (List (List TypeNode))) (order : List Nat) :
    DtDecl :=
  order.foldr (fun i rest => .cons (src (names.getD i "")) (mkDt (fields.getD i [])) rest) .nil

theorem block_proper {src : String → String} {fields : List (List (List TypeNode))} : ∀ {order : List Nat},
    (∀ i ∈ order, __eo_to_smt_reserved_datatype_name (native_string_lit (src (names.getD i ""))) = false) →
    (∀ Fss ∈ fields, ∀ Fs ∈ Fss, ∀ F ∈ Fs, Plain F) → TelosTypes.ProperDecl (blockOf src names fields order)
  | [], _, _ => trivial
  | i :: order, h, hf => by
    have cons : ∀ {Fs : List TypeNode}, (∀ F ∈ Fs, Plain F) → TelosTypes.ProperCons (Fs.foldr .cons .unit) := by
      intro Fs h
      induction Fs with
      | nil => trivial
      | cons F Fs ih => exact ⟨(h F (.head _)).proper, ih fun G hG => h G (.tail _ hG)⟩
    have dt : ∀ {Fss : List (List TypeNode)}, (∀ Fs ∈ Fss, ∀ F ∈ Fs, Plain F) → TelosTypes.ProperDt (mkDt Fss) := by
      intro Fss h
      induction Fss with
      | nil => trivial
      | cons Fs Fss ih => exact ⟨cons (h Fs (.head _)), ih fun G hG => h G (.tail _ hG)⟩
    refine ⟨TelosTypes.user_name (h i (.head _)), dt fun Fs hFs => ?_, block_proper (fun j hj => h j (.tail _ hj)) hf⟩
    rw [List.getD_eq_getElem?_getD] at hFs
    cases h6 : fields[i]? with
    | none => simp [h6] at hFs
    | some Fss =>
      rw [h6] at hFs
      exact hf Fss (List.mem_of_getElem? h6) Fs hFs

theorem block_smt {src : String → String} {fields : List (List (List TypeNode))} :
    ∀ {order : List Nat}, (∀ i ∈ order, ∀ Fs ∈ fields.getD i [], ∀ F ∈ Fs, Exact F) →
    __eo_to_smt_datatype_decl (DtDecl.toEo (blockOf src names fields order)) =
      declOf (order.map (rowOf (fun x => native_string_lit (src x)) names (fields.map (·.map (·.map TypeNode.asTy)))))
  | [], _ => rfl
  | i :: order, h => by
    change __eo_to_smt_datatype_decl (DtDecl.toEo (.cons _ _ (blockOf src names fields order))) = _
    rw [DtDecl.toEo, __eo_to_smt_datatype_decl, block_smt fun j hj => h j (.tail _ hj), dt_smt (h i (.head _))]
    have : (fields.map (·.map (·.map TypeNode.asTy))).getD i [] = (fields.getD i []).map (·.map TypeNode.asTy) := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases fields[i]? <;> rfl
    rw [List.map_cons, rowOf, this]
    rfl

end Noesis.TelosBlocks
