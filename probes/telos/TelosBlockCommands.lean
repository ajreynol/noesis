import TelosSorts

/-!
# Telos reads the right datatypes

After a command that declares datatypes without parameters, Telos and Noesis have the same for every
name: the datatypes, their constructors and selectors, and the testers `(_ is C)`.
-/

namespace Noesis.TelosBlockCommands

set_option autoImplicit false

open Smtm SmtEval
open SmtLib (symbolName testerName updaterName ascribedName)
open SmtLib.Syntax (SortScope SortExpr Datatype)
open ReaderSyntax DatatypeSyntax
open LogosTheories (Read Item build datatypeName constructorItem operatorItem datatypeTerm)
open Telos (Node Op Kind TypeNode DtDecl)
open Telos.Frontend (unquote sexpText)
open Telos.Frontend.Elab (M Entry canon sourceName)
open TelosState TelosNames TelosDatatypes TelosAtoms TelosScopes TelosDeclarations TelosCommands TelosBlocks TelosBinds
open TelosFields TelosSorts

attribute [local instance] TelosTheories.style

variable {E : Env} {scope : SortScope} {items : List (String × Item)} {real : Bool} {n : Nat} {seen taken : List String}
  {B : List RawDatatype}

/-! ## The names in a block -/

/-- The symbols that `d` declares, as the file writes them. -/
def atomsIn (d : RawDatatype) : List String := d.1 :: d.2.flatMap fun c => c.1 :: c.2.map (·.1)

/-- The names that a block declares. -/
def blockNames (B : List RawDatatype) : List String := (B.flatMap atomsIn).map nameOf

/-- What the theorem needs of a block. -/
structure BlockOk (seen : List String) (B : List RawDatatype) : Prop where
  sorts : ∀ d ∈ B, SortName d.1
  fields : FieldsOk B
  nodup : (blockNames B).Nodup
  new : ∀ a ∈ B.flatMap atomsIn, okNew seen a = some (nameOf a)

/-- The name `a` is one for a datatype. -/
def okSortName (a : String) : Bool :=
  !theorySorts.contains (nameOf a) && datatypeName (nameOf a) == native_string_lit (sourceName (unquote a)) &&
    !__eo_to_smt_reserved_datatype_name (native_string_lit (sourceName (unquote a)))

/-- Whether the theorem covers a block, and the names declared after it. -/
def okBlock (seen : List String) (B : List RawDatatype) : Option (List String) :=
  if B.all (fun d => okSortName d.1 && d.2.all fun c => c.2.all fun f => okSort f.2 && okRef f.2) &&
      decide (blockNames B).Nodup && (B.flatMap atomsIn).all (fun a => (okNew seen a).isSome) then
    some (blockNames B ++ seen)
  else none

theorem same_new {a x : String} (h : okNew seen a = some x) : x = nameOf a ∧ Same a := by
  obtain ⟨h1, h2, h3, -⟩ := okNew_ok h
  obtain ⟨y, h4, h5, -⟩ := okBind_ok h1
  obtain rfl := Option.some.inj (h2.symm.trans h4)
  have : nameOf a = x := by simp [nameOf, h2]
  exact ⟨this.symm, by rw [this]; exact h2, by rw [this]; exact h5.name, by rw [this]; exact h3⟩

theorem okBlock_ok {seen' : List String} (h : okBlock seen B = some seen') :
    BlockOk seen B ∧ seen' = blockNames B ++ seen := by
  unfold okBlock at h
  split at h <;> try contradiction
  rename_i hok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨h1, h2⟩, h3⟩ := hok
  have hnew : ∀ a ∈ B.flatMap atomsIn, okNew seen a = some (nameOf a) := by
    intro a ha
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h3 a ha)
    rw [hx, (same_new hx).1]
  refine ⟨⟨fun d hd => ?_, fun d hd c hc f hf => (h1 d hd).2 c hc f hf, h2, hnew⟩, (Option.some.inj h).symm⟩
  have h4 := (h1 d hd).1
  simp only [okSortName, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h4
  have h5 := same_new (hnew d.1 (List.mem_flatMap.mpr ⟨d, hd, .head _⟩))
  exact ⟨h5.2, by simpa using h4.1.1, h4.1.2, h4.2⟩

theorem BlockOk.same (h : BlockOk seen B) : ∀ d ∈ B, ∀ a ∈ atomsIn d, Same a := fun d hd a ha =>
  (same_new (h.new a (List.mem_flatMap.mpr ⟨d, hd, ha⟩))).2

theorem atom_constructor {d : RawDatatype} {j : Nat} {c : RawConstructor} (h : d.2[j]? = some c) : c.1 ∈ atomsIn d :=
  .tail _ (List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? h, .head _⟩)

theorem atom_selector {d : RawDatatype} {j k : Nat} {c : RawConstructor} {f : String × Sexp} (h : d.2[j]? = some c)
    (hf : c.2[k]? = some f) : f.1 ∈ atomsIn d :=
  .tail _ (List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? h, .tail _ (List.mem_map.mpr ⟨f, List.mem_of_getElem? hf, rfl⟩)⟩)

/-! ## What Telos adds -/

/-- The entries of the datatype `d`, by the names of its symbols. -/
def newOf (d : RawDatatype) (T : TypeNode) : List (String × Entry) :=
  (nameOf d.1, .sort T) :: d.2.zipIdx.flatMap fun c =>
    (nameOf c.1.1, .cons T c.2 (.const (.dtCons T c.2))) ::
      c.1.2.zipIdx.map fun s => (nameOf s.1.1, .sel T c.2 s.2 (.const (.dtSel T c.2 s.2)))

theorem flatMap_zipIdx {α β : Type} (g : α → List β) (xs : List α) : xs.zipIdx.flatMap (fun c => g c.1) = xs.flatMap g := by
  conv_rhs => rw [← List.zipIdx_map_fst 0 xs]
  rw [List.flatMap_map]

theorem map_zipIdx {α β : Type} (g : α → β) (xs : List α) : xs.zipIdx.map (fun c => g c.1) = xs.map g := by
  conv_rhs => rw [← List.zipIdx_map_fst 0 xs]
  rw [List.map_map]
  rfl

theorem newOf_names (d : RawDatatype) (T : TypeNode) : (newOf d T).map (·.1) = (atomsIn d).map nameOf := by
  unfold newOf atomsIn
  rw [List.map_cons, List.map_cons, List.map_flatMap, List.map_flatMap,
    ← flatMap_zipIdx (fun c : RawConstructor => (c.1 :: c.2.map (·.1)).map nameOf)]
  refine congrArg (nameOf d.1 :: ·) (List.flatMap_congr fun c _ => ?_)
  rw [List.map_cons, List.map_cons, List.map_map, List.map_map]
  exact congrArg (nameOf c.1.1 :: ·) (map_zipIdx (fun s : String × Sexp => nameOf s.1) c.1.2)

theorem newOf_keyed {d : RawDatatype} (h : ∀ a ∈ atomsIn d, Same a) (T : TypeNode) :
    keyed (newOf d T) = entriesOf (unquote d.1) (toTelos d) T := by
  unfold keyed newOf entriesOf toTelos
  rw [List.map_cons, (h d.1 (.head _)).canon, List.map_flatMap, List.zipIdx_map, List.flatMap_map]
  refine congrArg (_ :: ·) (List.flatMap_congr fun c hc => ?_)
  obtain ⟨c, j⟩ := c
  have hc := List.mk_mem_zipIdx_iff_getElem?.mp hc
  dsimp only [Prod.map]
  rw [List.map_cons, (h c.1 (atom_constructor hc)).canon, List.zipIdx_map, List.map_map, List.map_map]
  refine congrArg (_ :: ·) (List.map_congr_left fun s hs => ?_)
  obtain ⟨s, k⟩ := s
  have hs := List.mk_mem_zipIdx_iff_getElem?.mp hs
  dsimp only [Function.comp, Prod.map]
  rw [(h s.1 (atom_selector hc hs)).canon]
  rfl

theorem mem_newOf {d : RawDatatype} {T : TypeNode} {x : String} {e : Entry} : (x, e) ∈ newOf d T ↔
    (x = nameOf d.1 ∧ e = .sort T) ∨ ∃ j c, d.2[j]? = some c ∧
      ((x = nameOf c.1 ∧ e = .cons T j (.const (.dtCons T j))) ∨
        ∃ k s, c.2[k]? = some s ∧ x = nameOf s.1 ∧ e = .sel T j k (.const (.dtSel T j k))) := by
  unfold newOf
  rw [List.mem_cons, List.mem_flatMap, Prod.mk.injEq]
  refine or_congr .rfl ⟨?_, ?_⟩
  · rintro ⟨⟨c, j⟩, hc, h⟩
    refine ⟨j, c, List.mk_mem_zipIdx_iff_getElem?.mp hc, ?_⟩
    rcases List.mem_cons.mp h with h | h
    · exact .inl (Prod.mk.inj h)
    · obtain ⟨⟨s, k⟩, hs, h⟩ := List.mem_map.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact .inr ⟨k, s, List.mk_mem_zipIdx_iff_getElem?.mp hs, rfl, rfl⟩
  · rintro ⟨j, c, hc, ⟨rfl, rfl⟩ | ⟨k, s, hs, rfl, rfl⟩⟩
    · exact ⟨(c, j), List.mk_mem_zipIdx_iff_getElem?.mpr hc, .head _⟩
    · exact ⟨(c, j), List.mk_mem_zipIdx_iff_getElem?.mpr hc, .tail _ (List.mem_map.mpr ⟨(s, k),
        List.mk_mem_zipIdx_iff_getElem?.mpr hs, rfl⟩)⟩

/-- The order in which Telos declares the datatypes of the block. -/
abbrev orderIn (B : List RawDatatype) : List Nat := orderOf (telosNames B) (B.map toTelos)

/-- The sort of the datatype at `i`, for Telos. -/
abbrev telosSort (B : List RawDatatype) (fields : List (List (List TypeNode))) (i : Nat) : TypeNode :=
  sortAt (telosNames B) fields (orderIn B) i

/-- What Telos adds for a block, by the names of its symbols. -/
def newIn (B : List RawDatatype) (fields : List (List (List TypeNode))) : List (String × Entry) :=
  (orderIn B).flatMap fun i => newOf (B.getD i ("", [])) (telosSort B fields i)

theorem order_mem {i : Nat} : i ∈ orderIn B ↔ i < B.length := by
  rw [(order_perm (by simp)).mem_iff, List.mem_range, List.length_map]

theorem mem_newIn {fields : List (List (List TypeNode))} {x : String} {e : Entry} : (x, e) ∈ newIn B fields ↔
    ∃ i d, B[i]? = some d ∧ (x, e) ∈ newOf d (telosSort B fields i) := by
  unfold newIn
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, h⟩
    have hi := order_mem.mp hi
    rw [getD_get hi] at h
    exact ⟨i, B[i], List.getElem?_eq_getElem hi, h⟩
  · rintro ⟨i, d, hi, h⟩
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
    exact ⟨i, order_mem.mpr hi', by rw [getD_get hi']; exact h⟩

theorem newIn_names (fields : List (List (List TypeNode))) : ((newIn B fields).map (·.1)).Perm (blockNames B) := by
  unfold newIn blockNames
  rw [List.map_flatMap, List.map_flatMap]
  have h1 : (orderIn B).flatMap (fun i => (newOf (B.getD i ("", [])) (telosSort B fields i)).map (·.1)) =
      (orderIn B).flatMap fun i => (atomsIn (B.getD i ("", []))).map nameOf :=
    List.flatMap_congr fun i _ => newOf_names _ _
  rw [h1]
  refine ((order_perm (by simp)).flatMap_right _).trans (List.Perm.of_eq ?_)
  rw [List.length_map]
  have h2 : (List.range B.length).map (fun i => B.getD i ("", [])) = B := by
    refine List.ext_getElem (by simp) fun i h h' => ?_
    rw [List.getElem_map, List.getElem_range, getD_get h']
  conv_rhs => rw [← h2, List.flatMap_map]

theorem newIn_keyed (h : BlockOk seen B) (fields : List (List (List TypeNode))) :
    keyed (newIn B fields) = blockEntries (telosNames B) (B.map toTelos) fields := by
  unfold newIn blockEntries
  have : keyed ((orderIn B).flatMap fun i => newOf (B.getD i ("", [])) (telosSort B fields i)) =
      (orderIn B).flatMap fun i => keyed (newOf (B.getD i ("", [])) (telosSort B fields i)) := List.map_flatMap ..
  rw [this]
  refine List.flatMap_congr fun i hi => ?_
  have hi := order_mem.mp hi
  rw [getD_get hi, newOf_keyed (h.same _ (List.getElem_mem hi)), getD_get (by simpa using hi), getD_get (by simpa using hi),
    List.getElem_map, List.getElem_map]

/-! ## What Noesis brings into scope -/

theorem paramNames_same {ms : SortScope} : ∀ {fs : List (String × Sexp)} {vs : List SmtLib.Syntax.SortedVar},
    List.Forall₂ (IsField ms) fs vs → (∀ f ∈ fs, Same f.1) →
      SmtLib.paramNames vs = some (fs.map fun f => nameOf f.1)
  | _, _, .nil, _ => rfl
  | f :: fs, v :: vs, .cons h1 h2, h => by
    obtain ⟨y, s⟩ := v
    obtain ⟨rfl, -⟩ := h1
    simp only [SmtLib.paramNames, (h f (.head _)).symbol, paramNames_same h2 fun g hg => h g (.tail _ hg),
      Option.bind_eq_bind, Option.bind_some, List.map_cons]

/-- The names of a block, and what they mean for Noesis. -/
structure ItemsOf (B : List RawDatatype) (sorts : List (String × List (List SortExpr))) (new : List (String × Item)) :
    Prop where
  sort : ∀ d ∈ B, ∃ T, LogosTheories.sort (.datatype (nameOf d.1) sorts) = some T
  constructor : ∀ d ∈ B, ∀ j c, d.2[j]? = some c → ∃ T, LogosTheories.sort (.datatype (nameOf d.1) sorts) = some T ∧
    (nameOf c.1, constructorItem (datatypeTerm T) c.2.length j) ∈ new
  selector : ∀ d ∈ B, ∀ j c k s, d.2[j]? = some c → c.2[k]? = some s →
    ∃ T, LogosTheories.sort (.datatype (nameOf d.1) sorts) = some T ∧
      (nameOf s.1, operatorItem (datatypeTerm T) 1 (.selector j k)) ∈ new
  others : ∀ y i, (y, i) ∈ new → ∃ (m : Nat) (d : RawDatatype) (j : Nat) (c : RawConstructor) (T : SmtType), B[m]? = some d ∧ d.2[j]? = some c ∧
    LogosTheories.sort (.datatype (nameOf d.1) sorts) = some T ∧
      (y = nameOf c.1 ∨ (∃ (k : Nat) (s : String × Sexp), c.2[k]? = some s ∧ y = nameOf s.1) ∨ (∃ s, y = updaterName s) ∨
        (∃ w z, y = ascribedName w z) ∨ y = testerName (nameOf c.1) ∧ i = operatorItem (datatypeTerm T) 1 (.tester j))

theorem forall_get' {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) {i : Nat}
    {y : β} (hy : ys[i]? = some y) : ∃ x, xs[i]? = some x ∧ R x y := forall_get h.flip hy

theorem items_block {ms : SortScope} {block : List Datatype} {sorts : List (String × List (List SortExpr))}
    {new : List (String × Item)} (hs : ∀ d ∈ B, ∀ a ∈ atomsIn d, Same a) (h1 : List.Forall₂ (IsDatatype ms) B block)
    (h2 : SmtLib.Syntax.blockSorts block = some sorts) (h3 : LogosTheories.datatypeItems block = some new) :
    ItemsOf B sorts new := by
  obtain ⟨h4, h5, h6⟩ := items_datatypes h2 h3
  have name : ∀ {a : String} {x : String}, Same a → symbolName a = some x → x = nameOf a := fun h h' =>
    Option.some.inj (h'.symm.trans h.symbol)
  -- A constructor with all that belongs to it.
  have whole : ∀ {d : RawDatatype} {d' : Datatype} {j : Nat} {c : RawConstructor} {c' : SmtLib.Syntax.Constructor} {T : SmtType}
      {x : String} {ss : List String}, d ∈ B → IsDatatype ms d d' → d.2[j]? = some c → IsConstructor ms c c' →
        Declares sorts d' c' j T x ss → LogosTheories.sort (.datatype (nameOf d.1) sorts) = some T ∧ x = nameOf c.1 ∧
          ss = c.2.map (fun f => nameOf f.1) ∧ c'.fields.length = c.2.length := by
    intro d d' j c c' T x ss hd hd' hj hc h
    obtain ⟨y, h7, h8⟩ := h.sort
    rw [hd'.1] at h7
    obtain rfl := name (hs d hd _ (.head _)) h7
    have h9 := h.name
    rw [hc.1] at h9
    refine ⟨h8, name (hs d hd _ (atom_constructor hj)) h9, ?_, hc.2.2.length_eq.symm⟩
    refine Option.some.inj (h.selectors.symm.trans (paramNames_same hc.2.2 fun f hf => ?_))
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hf
    exact hs d hd _ (atom_selector hj hk)
  refine ⟨fun d hd => ?_, fun d hd j c hj => ?_, fun d hd j c k s hj hk => ?_, fun y i hy => ?_⟩
  · obtain ⟨m, hm⟩ := List.getElem?_of_mem hd
    obtain ⟨d', hd', h7⟩ := forall_get h1 hm
    obtain ⟨x, T, hx, hT⟩ := h4 d' (List.mem_of_getElem? hd')
    rw [h7.1] at hx
    exact ⟨T, name (hs d hd _ (.head _)) hx ▸ hT⟩
  · obtain ⟨m, hm⟩ := List.getElem?_of_mem hd
    obtain ⟨d', hd', h7⟩ := forall_get h1 hm
    obtain ⟨c', hc', h8⟩ := forall_get h7.2.2 hj
    obtain ⟨T, x, ss, h9, h10, -⟩ := h5 d' (List.mem_of_getElem? hd') c' j hc' h8.2.1
    obtain ⟨h11, rfl, -, h12⟩ := whole hd h7 hj h8 h9
    exact ⟨T, h11, h12 ▸ h10⟩
  · obtain ⟨m, hm⟩ := List.getElem?_of_mem hd
    obtain ⟨d', hd', h7⟩ := forall_get h1 hm
    obtain ⟨c', hc', h8⟩ := forall_get h7.2.2 hj
    obtain ⟨T, x, ss, h9, -, h10⟩ := h5 d' (List.mem_of_getElem? hd') c' j hc' h8.2.1
    obtain ⟨h11, -, rfl, -⟩ := whole hd h7 hj h8 h9
    exact ⟨T, h11, h10 k _ (by rw [List.getElem?_map, hk]; rfl)⟩
  · obtain ⟨d', hd', c', j, T, x, ss, h9, h10⟩ := h6 y i hy
    obtain ⟨m, hm⟩ := List.getElem?_of_mem hd'
    obtain ⟨d, hd, h7⟩ := forall_get' h1 hm
    obtain ⟨c, hj, h8⟩ := forall_get' h7.2.2 h9.constructor
    obtain ⟨h11, rfl, rfl, -⟩ := whole (List.mem_of_getElem? hd) h7 hj h8 h9
    refine ⟨m, d, j, c, T, hd, hj, h11, ?_⟩
    rcases h10 with h | h | h | ⟨z, h⟩ | h
    · exact .inl h
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hs
      exact .inr (.inl ⟨k, s, hk, rfl⟩)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl ⟨_, z, h⟩)))
    · exact .inr (.inr (.inr (.inr h)))

/-! ## Both together -/

/-- An entry of the block is one of its names. -/
theorem newIn_unique {fields : List (List (List TypeNode))} (h : BlockOk seen B) {x : String} {e e' : Entry}
    (h1 : (x, e) ∈ newIn B fields) (h2 : (x, e') ∈ newIn B fields) : e = e' := by
  have hd := (newIn_names (B := B) fields).nodup_iff.mpr h.nodup
  exact Option.some.inj ((lookup_mem hd h1).symm.trans (lookup_mem hd h2))

theorem tester_other {x y : String} (h : testerName x = updaterName y) : False := by
  have := congrArg (·.toList.head?) h
  simp [testerName, updaterName] at this

theorem tester_ascribed {x y z : String} (h : testerName x = ascribedName y z) : False := by
  have := congrArg (·.toList.head?) h
  simp [testerName, ascribedName] at this

theorem tester_inj {x y : String} (h : testerName x = testerName y) : x = y :=
  (String.append_right_inj "is|").mp h

theorem name_updater {x y : String} (hx : Name x) : x ≠ updaterName y := by
  rintro rfl
  exact hx (by simp [updaterName])

theorem name_ascribed {x y z : String} (hx : Name x) : x ≠ ascribedName y z := by
  rintro rfl
  exact hx (by simp [ascribedName])

/-- The scope after a block. -/
abbrev scopeAfter (B : List RawDatatype) (sorts : List (String × List (List SortExpr))) (scope : SortScope) : SortScope :=
  defines (sortNames B) (.datatype · sorts) ++ scope

/-- **What a block declares, Telos and Noesis have the same for.** -/
theorem Top.block (h : Top E real scope n items seen taken) (hB : BlockOk seen B)
    {sorts : List (String × List (List SortExpr))} {new : List (String × Item)} (hi : ItemsOf B sorts new)
    (hd : (new.map (·.1)).Nodup) {fields : List (List (List TypeNode))}
    (hT : ∀ i d, B[i]? = some d → IsSort (telosSort B fields i) (.datatype (nameOf d.1) sorts)) :
    Top (declared E (keyed (newIn B fields)) n (scopeAfter B sorts scope)) real (scopeAfter B sorts scope) n
      (new.reverse ++ items) (blockNames B ++ seen) taken := by
  have hperm := newIn_names (B := B) fields
  have hmem : ∀ y, y ∈ (newIn B fields).map (·.1) ↔ y ∈ blockNames B := fun y => hperm.mem_iff
  -- The sort of a datatype for Telos is the one for Noesis.
  have hsort : ∀ {i d T}, B[i]? = some d → LogosTheories.sort (.datatype (nameOf d.1) sorts) = some T →
      (telosSort B fields i).asTy = T := fun hi h => (hT _ _ hi _ (sort_read h)).1
  have hfresh : ∀ y ∈ blockNames B, Fresh seen y := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    obtain ⟨h1, h2, -, h3⟩ := okNew_ok (hB.new a ha)
    exact okBind_fresh h1 h2 h3
  -- A name that Noesis has an item for is a constructor or a selector.
  have hitem : ∀ {y i}, Name y → (y, i) ∈ new → ∃ e, (y, e) ∈ newIn B fields ∧ e.isSort = false := by
    intro y i hy hm
    obtain ⟨m, d, j, c, T, hd, hc, -, h1⟩ := hi.others y i hm
    rcases h1 with rfl | ⟨k, s, hs, rfl⟩ | ⟨s, rfl⟩ | ⟨w, z, rfl⟩ | ⟨rfl, -⟩
    · exact ⟨_, mem_newIn.mpr ⟨m, d, hd, mem_newOf.mpr (.inr ⟨j, c, hc, .inl ⟨rfl, rfl⟩⟩)⟩, rfl⟩
    · exact ⟨_, mem_newIn.mpr ⟨m, d, hd, mem_newOf.mpr (.inr ⟨j, c, hc, .inr ⟨k, s, hs, rfl, rfl⟩⟩)⟩, rfl⟩
    · exact absurd rfl (name_updater hy)
    · exact absurd rfl (name_ascribed hy)
    · exact absurd rfl (testerName_ne hy)
  have hsortName : ∀ {y}, y ∈ sortNames B → ∃ i d, B[i]? = some d ∧ y = nameOf d.1 ∧
      (y, .sort (telosSort B fields i)) ∈ newIn B fields := by
    intro y hy
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
    exact ⟨i, d, hi, rfl, mem_newIn.mpr ⟨i, d, hi, mem_newOf.mpr (.inl ⟨rfl, rfl⟩)⟩⟩
  have hold : ∀ {y}, y ∈ blockNames B → scope.lookup y = none := by
    intro y hy
    by_contra hc
    exact (hfresh y hy).unseen (h.sorts y hc)
  have hold' : ∀ {y}, y ∈ blockNames B → items.lookup y = none := by
    intro y hy
    by_contra hc
    exact (hfresh y hy).unseen (h.symbols y (hfresh y hy).name hc)
  have hin : ∀ {y e}, (y, e) ∈ newIn B fields → y ∈ blockNames B := fun he => (hmem _).mp (List.mem_map.mpr ⟨_, he, rfl⟩)
  -- What is not a sort has an item, and no sort.
  have hother : ∀ {y e}, (y, e) ∈ newIn B fields → e.isSort = false → (scopeAfter B sorts scope).lookup y = none := by
    intro y e he hs
    rw [lookup_defines, ite_eq_right, hold (hin he)]
    intro hy
    obtain ⟨i, d, -, -, h1⟩ := hsortName hy
    rw [newIn_unique hB he h1] at hs
    contradiction
  refine h.extend n (fun d hd => hfresh _ (hin hd)) (hperm.nodup_iff.mpr hB.nodup) (fun y hy => ?_) (fun y hn hy => ?_)
    (fun ⟨y, e⟩ he => ?_) (fun y hy i hl => ?_) (fun y s hs => ?_) (fun y => ?_)
    fun ⟨y, e⟩ hd u ps re b he => ?_
  · rw [lookup_defines, ite_eq_right]
    intro h1
    obtain ⟨i, d, -, -, h2⟩ := hsortName h1
    exact hy (List.mem_map.mpr ⟨_, h2, rfl⟩)
  · rw [lookup_append, lookup_none]
    · rfl
    · intro h1
      obtain ⟨⟨z, i⟩, h2, rfl⟩ := List.mem_map.mp h1
      obtain ⟨e, h3, -⟩ := hitem hn (List.mem_reverse.mp h2)
      exact hy (List.mem_map.mpr ⟨_, h3, rfl⟩)
  · obtain ⟨m, d, hm, h1⟩ := mem_newIn.mp he
    have hdB : d ∈ B := List.mem_of_getElem? hm
    rcases mem_newOf.mp h1 with ⟨rfl, rfl⟩ | ⟨j, c, hj, ⟨rfl, rfl⟩ | ⟨k, s, hk, rfl, rfl⟩⟩
    · -- The datatype itself.
      refine .inl ⟨_, rfl, ?_, (hB.sorts d hdB).sort, .inr ⟨_, ?_, hT m d hm⟩⟩
      · rw [lookup_append, lookup_none, hold' (hin he)]
        · rfl
        · intro h1
          obtain ⟨⟨z, i⟩, h2, h3⟩ := List.mem_map.mp h1
          dsimp only at h3
          subst h3
          obtain ⟨e, h4, h5⟩ := hitem (hfresh _ (hin he)).name (List.mem_reverse.mp h2)
          rw [← newIn_unique hB he h4] at h5
          contradiction
      · rw [lookup_defines, ite_eq_left (List.mem_map.mpr ⟨d, hdB, rfl⟩)]
    · -- A constructor.
      obtain ⟨T, h2, h3⟩ := hi.constructor d hdB j c hj
      refine .inr ⟨rfl, hother he rfl, _, by rw [lookup_append, lookup_mem_reverse hd h3]; rfl, ?_⟩
      rw [← hsort hm h2]
      unfold constructorItem
      split
      · rename_i q hq
        split at hq <;> try contradiction
        exact .inr ⟨_, _, _, rfl, .constructor _ _, constructor_shows .nil hq⟩
      · exact .inl ⟨_, _, _, rfl, .constructor _ _, fun _ hcs hr => constructor_shows hcs hr⟩
    · -- A selector.
      obtain ⟨T, h2, h3⟩ := hi.selector d hdB j c k s hj hk
      refine .inr ⟨rfl, hother he rfl, _, by rw [lookup_append, lookup_mem_reverse hd h3]; rfl, ?_⟩
      rw [← hsort hm h2]
      exact .inl ⟨_, _, _, rfl, .selector _ _ _, fun _ hcs hr => selector_shows hcs hr⟩
  · -- A tester.
    rw [lookup_append] at hl
    cases h1 : new.reverse.lookup (testerName y) with
    | none =>
      rw [h1] at hl
      exact .inl hl
    | some i' =>
      rw [h1] at hl
      obtain rfl := Option.some.inj hl
      obtain ⟨m, d, j, c, T, hd', hc, hs, h2⟩ := hi.others _ _ (List.mem_reverse.mp (mem_lookup h1))
      have hsame := hB.same d (List.mem_of_getElem? hd')
      rcases h2 with h2 | ⟨k, s, hs', h2⟩ | ⟨s, h2⟩ | ⟨w, z, h2⟩ | ⟨h2, rfl⟩
      · exact absurd h2 (testerName_ne (hsame _ (atom_constructor hc)).name)
      · exact absurd h2 (testerName_ne (hsame _ (atom_selector hc hs')).name)
      · exact (tester_other h2).elim
      · exact (tester_ascribed h2).elim
      · obtain rfl := tester_inj h2
        refine .inr ⟨_, mem_newIn.mpr ⟨m, d, hd', mem_newOf.mpr (.inr ⟨j, c, hc, .inl ⟨rfl, rfl⟩⟩)⟩, ?_⟩
        rw [← hsort hd' hs]
        exact ⟨_, _, _, rfl, rfl, fun _ hcs hr => tester_shows hcs hr⟩
  · rw [lookup_defines] at hs
    split at hs
    · obtain ⟨-, rfl⟩ := SmtLib.Syntax.SortDef.defined.inj (Option.some.inj hs)
      exact ⟨_, _, rfl⟩
    · exact h.closed y s hs
  · rw [List.mem_append, hmem]
  · -- A block defines no functions.
    obtain ⟨m, d, -, h1⟩ := mem_newIn.mp hd
    dsimp only at he
    subst he
    rcases mem_newOf.mp h1 with ⟨-, h2⟩ | ⟨j, c, -, ⟨-, h2⟩ | ⟨k, s, -, -, h2⟩⟩ <;> cases h2

theorem later_block (h : Top E real scope n items seen taken) (hB : BlockOk seen B) (sorts : List (String × List (List SortExpr))) :
    Later scope (scopeAfter B sorts scope) := by
  have hnew : ∀ y ∈ sortNames B, scope.lookup y = none ∧ y ∉ theorySorts := by
    intro y hy
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
    refine ⟨?_, (hB.sorts d hd).sort⟩
    by_contra hc
    obtain ⟨-, -, -, h3⟩ := okNew_ok (hB.new d.1 (List.mem_flatMap.mpr ⟨d, hd, .head _⟩))
    exact h3 (h.sorts _ hc)
  refine ⟨fun y s hy => ?_, fun y hy => ?_⟩
  · rw [lookup_defines, ite_eq_right]
    · exact hy
    · intro h1
      rw [(hnew y h1).1] at hy
      contradiction
  · rw [lookup_defines]
    by_cases h1 : y ∈ sortNames B
    · rw [ite_eq_left h1]
      exact .inr ⟨.inr ⟨_, rfl⟩, (hnew y h1).2⟩
    · rw [ite_eq_right h1]
      exact .inl hy

/-! ## The commands -/

theorem _root_.Noesis.TelosDeclarations.Steps.bind {α β : Type} {T T' : Env → Prop} {x : M α} {f : α → M β}
    {P : α → Prop} {Q : β → Prop} (h : Steps E T x P) (hf : ∀ E' a, T E' → P a → Steps E' T' (f a) Q) :
    Steps E T' (x >>= f) Q := by
  intro s hs
  have h1 := h s hs
  change match EStateM.bind x f s with | .ok a s' => _ | .error .. => _
  unfold EStateM.bind
  split <;> rename_i he
  · split at he <;> rename_i hx <;> rw [hx] at h1
    · obtain ⟨E', h2, h3, h4⟩ := h1
      have := hf _ _ h2 h4 _ h3
      rwa [he] at this
    · cases he
  · trivial

theorem unused_block (h : Top E real scope n items seen taken) (hB : BlockOk seen B) (fields : List (List (List TypeNode))) :
    Unused E (blockEntries (telosNames B) (B.map toTelos) fields) := by
  have hperm := newIn_names (B := B) fields
  have hfresh : ∀ d ∈ newIn B fields, Fresh seen d.1 := by
    intro d hd
    obtain ⟨a, ha, he⟩ := List.mem_map.mp (hperm.mem_iff.mp (List.mem_map.mpr ⟨d, hd, rfl⟩))
    obtain ⟨h1, h2, -, h3⟩ := okNew_ok (hB.new a ha)
    exact he ▸ okBind_fresh h1 h2 h3
  rw [← newIn_keyed hB]
  refine ⟨keyed_nodup (fun d hd => (hfresh d hd).name) (hperm.nodup_iff.mpr hB.nodup), fun d hd => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
  exact h.fresh (hfresh c hc).name (hfresh c hc).unseen

/-- What Noesis reads of a block. -/
structure BlockRead (scope : SortScope) (B : List RawDatatype) (sorts : List (String × List (List SortExpr)))
    (new : List (String × Item)) : Prop where
  items : ItemsOf B sorts new
  nodup : (new.map (·.1)).Nodup
  fields : ∃ Tsss, BlockReads (defines (sortNames B) .member ++ scope) B Tsss ∧
    LogosTheories.readSort.readBlock sorts = some ((sorts.zip Tsss).map fun d => (datatypeName d.1.1, dtOf d.2))
  names : List.Forall₂ (fun (d : RawDatatype) (s : String × List (List SortExpr)) => symbolName d.1 = some s.1) B sorts

/-- **Telos declares a block of datatypes as Noesis does.** -/
theorem steps_datatypes (h : Top E real scope n items seen taken) (hB : BlockOk seen B)
    {sorts : List (String × List (List SortExpr))} {new : List (String × Item)} (hr : BlockRead scope B sorts new) :
    Steps E (fun E' => Top E' real (scopeAfter B sorts scope) n (new.reverse ++ items) (blockNames B ++ seen) taken) (do
        Telos.Frontend.Elab.declareDatatypes ((telosNames B).map (·, 0)) ((B.map toTelos).map bodySexp)
        modify fun st => { st with commands := E.commands + 1 }
        pure (none : Option Node)) (· = none) := by
  obtain ⟨Tsss, h1, h2⟩ := hr.fields
  have hnd : (sortNames B).Nodup := by
    have : (sortNames B).Sublist (blockNames B) := by
      unfold sortNames blockNames
      rw [List.map_flatMap]
      clear h1 h2 hr hB
      induction B with
      | nil => exact .slnil
      | cons d B ih =>
        rw [List.map_cons, List.flatMap_cons]
        exact .cons_cons _ (ih.trans (List.sublist_append_right _ _))
    exact hB.nodup.sublist this
  refine Steps.bind (steps_block h.now (yields_fields h.inside.sorts hB.sorts hnd hB.fields h1) (unused_block h hB)) ?_
  rintro E' - ⟨fields, hf, rfl⟩ -
  have hT : ∀ i d, B[i]? = some d → IsSort (telosSort B fields i) (.datatype (nameOf d.1) sorts) := fun i d hi =>
    sort_same h.inside.sorts h.closed hB.sorts hnd hB.fields h1 hr.names h2 hr.items.sort hf hi
  have key := Top.block h hB hr.items hr.nodup hT
  refine Moves.steps ?_ key
  have := moves_next h (o := none) (es := keyed (newIn B fields)) (m := n) (X := fun _ _ => False) (later_block h hB sorts)
  obtain rfl := h.count
  rw [newIn_keyed hB] at this ⊢
  exact this

theorem declare_datatype (upto : Nat) (x : String) (cs : Constructors) :
    Telos.Frontend.Elab.command.declare (.expr [.atom "declare-datatype", .atom x, bodySexp cs]) upto = (do
      Telos.Frontend.Elab.declareDatatypes [(x, 0)] [bodySexp cs]
      pure none) := by
  cases cs <;> rfl

theorem yields_heads (names : List String) : Yields E ((names.map fun x => Telos.Sexp.expr [.atom x, .atom "0"]).mapM
    (fun s => match s with
      | .expr [.atom n, .atom k] => match k.toNat? with
        | some k => pure (n, k)
        | none => throw s!"bad datatype arity {k}"
      | d => throw s!"bad datatype {sexpText d}" : Telos.Sexp → M (String × Nat))) (· = names.map (·, 0)) := by
  rw [List.mapM_map]
  refine yields_all_same (g := fun x => (x, 0)) fun x _ => ?_
  change Yields E (match "0".toNat? with | some k => pure (x, k) | none => _) _
  rw [show "0".toNat? = some 0 from ReaderSyntax.toNat_digits (ds := ['0']) (by simp) (by simp)]
  exact yields_pure rfl

/-- `(declare-datatype x (…))` -/
theorem moves_datatype (h : Top E real scope n items seen taken) {d : RawDatatype} (hB : BlockOk seen [d])
    {sorts : List (String × List (List SortExpr))} {new : List (String × Item)} (hr : BlockRead scope [d] sorts new) :
    Steps E (fun E' => Top E' real (scopeAfter [d] sorts scope) n (new.reverse ++ items) (blockNames [d] ++ seen) taken)
      (Telos.Frontend.Elab.command (.expr [.atom "declare-datatype", .atom (unquote d.1), bodySexp (toTelos d)]))
        (· = none) := by
  rw [command_eq]
  refine (yields_get (P := fun s => s.commands = E.commands) fun s hs => hs.commands.trans h.now).moves.bindSteps fun s1 h4 => ?_
  dsimp only
  rw [h4, declare_datatype]
  simp only [bind_assoc, pure_bind]
  exact steps_datatypes h hB hr

/-- `(declare-datatypes ((x 0) …) (…))` -/
theorem moves_datatypes (h : Top E real scope n items seen taken) (hB : BlockOk seen B)
    {sorts : List (String × List (List SortExpr))} {new : List (String × Item)} (hr : BlockRead scope B sorts new) :
    Steps E (fun E' => Top E' real (scopeAfter B sorts scope) n (new.reverse ++ items) (blockNames B ++ seen) taken)
      (Telos.Frontend.Elab.command (.expr [.atom "declare-datatypes",
        .expr ((telosNames B).map fun x => .expr [.atom x, .atom "0"]), .expr ((B.map toTelos).map bodySexp)]))
        (· = none) := by
  rw [command_eq]
  refine (yields_get (P := fun s => s.commands = E.commands) fun s hs => hs.commands.trans h.now).moves.bindSteps fun s1 h4 => ?_
  dsimp only
  rw [h4]
  unfold Telos.Frontend.Elab.command.declare
  dsimp only
  simp only [bind_assoc]
  refine (yields_heads (telosNames B)).moves.bindSteps fun heads hh => ?_
  subst hh
  rw [ite_eq_right (by simp)]
  simp only [bind_assoc, pure_bind]
  exact steps_datatypes h hB hr

/-- What Noesis reads of a block, from what it reads of the file. -/
theorem block_read {naming : Nat → String → native_String} {k : Nat} {cs : List SmtLib.Syntax.Command}
    {p : LogosTheories.Problem} {x : Sexp} {c : SmtLib.Syntax.Command} (hB : BlockOk seen B)
    (h1 : rawBlock x = some B) (h2 : SmtLib.Syntax.command x = some c)
    (h : ReadsFrom naming real scope n k items (c :: cs) p) : ∃ sorts new, BlockRead scope B sorts new ∧
      ReadsFrom naming real (scopeAfter B sorts scope) n k (new.reverse ++ items) cs p := by
  obtain ⟨names, block, sorts, new, h3, h4, h5, h6, h7, h8⟩ := reads_datatypes h1 h2 h
  obtain rfl : names = sortNames B := by
    have : List.Forall₂ (fun (d : RawDatatype) x => symbolName d.1 = some x) B names := forall_mapM h3
    clear h1 h3 h4 h8
    have hs := hB.sorts
    clear hB
    induction this with
    | nil => rfl
    | cons h9 _ ih =>
      rw [sortNames, List.map_cons, ih fun d hd => hs d (.tail _ hd)]
      exact congrArg (· :: _) (Option.some.inj (h9.symm.trans (hs _ (.head _)).symbol))
  have hi := items_block hB.same h4 h5 h6
  obtain ⟨rows, hrows⟩ : ∃ rows, LogosTheories.readSort.readBlock sorts = some rows := by
    cases B with
    | nil =>
      cases h4
      obtain rfl := Option.some.inj h5
      exact ⟨[], rfl⟩
    | cons d B =>
      obtain ⟨T, hT⟩ := hi.sort d (.head _)
      obtain ⟨rows, h9, -⟩ := read_datatype (sort_read hT)
      exact ⟨rows, h9⟩
  obtain ⟨Tsss, h9, rfl⟩ := read_block hrows
  obtain ⟨h10, h11⟩ := block_fields h4 h5 h9
  exact ⟨sorts, new, ⟨hi, h7, ⟨Tsss, h10, hrows⟩, h11⟩, h8⟩

end Noesis.TelosBlockCommands
