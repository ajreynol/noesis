import TelosSorts
import TelosConstructors

/-!
# Telos reads the right datatypes

After a command that declares datatypes without parameters, Telos and Noesis have the same for every
name: the datatypes, their constructors and selectors, the testers `(_ is C)` and the updaters `(_ update s)`.
-/

namespace Noesis.TelosBlockCommands

set_option autoImplicit false

open Smtm SmtEval
open SmtLib (symbolName testerName updaterName ascribedName)
open SmtLib.Syntax (SortScope SortExpr Datatype)
open ReaderSyntax DatatypeSyntax
open LogosTheories (Read Item build datatypeName namedItem operatorItem datatypeTerm)
open Telos (Node Op Kind TypeNode DtDecl)
open Telos.Frontend (unquote sexpText)
open Telos.Frontend.Elab (M Entry Globals canon sourceName)
open TelosState TelosNames TelosDatatypes TelosAtoms TelosScopes TelosDeclarations TelosCommands TelosBlocks TelosBinds
open TelosFields TelosSorts TelosTable

attribute [local instance] TelosTheories.style

variable {W : Whole} {E : Env W} {scope : SortScope} {items : List (String × Item)} {real : Bool} {n : Nat} {seen taken : List String}
  {B : List RawDatatype}

/-! ## The names in a block -/

/-- The symbols that `d` declares, as the file writes them. -/
def atomsIn (d : RawDatatype) : List String := d.1 :: d.2.flatMap fun c => c.1 :: c.2.map (·.1)

/-- The names that a block declares. -/
def blockNames (B : List RawDatatype) : List String := (B.flatMap atomsIn).map nameOf

/-- The names of a block are new. -/
structure NamesOk (seen : List String) (B : List RawDatatype) : Prop where
  sorts : ∀ d ∈ B, SortName d.1
  nodup : (blockNames B).Nodup
  new : ∀ a ∈ B.flatMap atomsIn, okFresh seen a = some (nameOf a)

/-- No constructor and no selector has the name of an operator. -/
def Unlike (B : List RawDatatype) : Prop :=
  ∀ d ∈ B, ∀ c ∈ d.2, look (key (nameOf c.1)) = [] ∧ ∀ s ∈ c.2, look (key (nameOf s.1)) = []

/-- What the theorem needs of the names in a block with parameters. -/
structure StrictOk (seen : List String) (B : List RawDatatype) : Prop extends NamesOk seen B where
  unlike : Unlike B

/-- A constructor or a selector may have the name of an operator that takes at least as many arguments. Such a
constructor has no field of the sort `Real`: Noesis casts an integer there, and Telos does not. -/
structure Separate (B : List RawDatatype) : Prop where
  constructor : ∀ d ∈ B, ∀ c ∈ d.2, look (key (nameOf c.1)) = [] ∨
    nameable false (nameOf c.1) c.2.length = true ∧ ∀ f ∈ c.2, notReal f.2 = true
  selector : ∀ d ∈ B, ∀ c ∈ d.2, ∀ s ∈ c.2, nameable false (nameOf s.1) 1 = true

/-- What the theorem needs of a block without parameters. -/
structure BlockOk (seen : List String) (B : List RawDatatype) : Prop extends NamesOk seen B where
  fields : FieldsOk B
  separate : Separate B

/-- The name `a` is one for a datatype. -/
def okSortName (a : String) : Bool :=
  !theorySorts.contains (nameOf a) && datatypeName (nameOf a) == native_string_lit (sourceName (unquote a)) &&
    !__eo_to_smt_reserved_datatype_name (native_string_lit (sourceName (unquote a)))

/-- Whether the names of a block are new. -/
def okNames (seen : List String) (B : List RawDatatype) : Bool :=
  B.all (fun d => okSortName d.1) && decide (blockNames B).Nodup && (B.flatMap atomsIn).all fun a => (okFresh seen a).isSome

/-- Whether they are, and none of a constructor or a selector is that of an operator. -/
def okStrict (seen : List String) (B : List RawDatatype) : Bool :=
  okNames seen B && B.all fun d => d.2.all fun c =>
    (look (key (nameOf c.1))).isEmpty && c.2.all fun s => (look (key (nameOf s.1))).isEmpty

/-- Whether Telos can tell the constructors and selectors from operators with their names. -/
def okSeparate (B : List RawDatatype) : Bool :=
  B.all fun d => d.2.all fun c =>
    ((look (key (nameOf c.1))).isEmpty || nameable false (nameOf c.1) c.2.length && c.2.all fun f => notReal f.2) &&
      c.2.all fun s => nameable false (nameOf s.1) 1

/-- Whether the theorem covers a block, and the names declared after it. -/
def okBlock (seen : List String) (B : List RawDatatype) : Option (List String) :=
  if B.all (fun d => d.2.all fun c => c.2.all fun f => okSort f.2 && okRef f.2) && okNames seen B && okSeparate B then
    some (blockNames B ++ seen)
  else none

theorem same_new {a x : String} (h : okFresh seen a = some x) : x = nameOf a ∧ Same a := by
  obtain ⟨h2, h4, h5, h3⟩ := okFresh_ok h
  have : nameOf a = x := by simp [nameOf, h2]
  exact ⟨this.symm, by rw [this]; exact h2, by rw [this]; exact h5.name, by rw [this]; exact h3⟩

theorem okNames_ok (h : okNames seen B = true) : NamesOk seen B := by
  simp only [okNames, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hnew : ∀ a ∈ B.flatMap atomsIn, okFresh seen a = some (nameOf a) := by
    intro a ha
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h3 a ha)
    rw [hx, (same_new hx).1]
  refine ⟨fun d hd => ?_, h2, hnew⟩
  have h4 := h1 d hd
  simp only [okSortName, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h4
  have h5 := same_new (hnew d.1 (List.mem_flatMap.mpr ⟨d, hd, .head _⟩))
  exact ⟨h5.2, by simpa using h4.1.1, h4.1.2, h4.2⟩

theorem okStrict_ok (h : okStrict seen B = true) : StrictOk seen B := by
  rw [okStrict, Bool.and_eq_true] at h
  refine ⟨okNames_ok h.1, fun d hd c hc => ?_⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp h.2 d hd) c hc
  simpa only [Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] using this

theorem okSeparate_ok (h : okSeparate B = true) : Separate B := by
  have key : ∀ d ∈ B, ∀ c ∈ d.2, _ := fun d hd c hc => List.all_eq_true.mp (List.all_eq_true.mp h d hd) c hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.isEmpty_iff] at key
  exact ⟨fun d hd c hc => (key d hd c hc).1, fun d hd c hc => (key d hd c hc).2⟩

theorem okBlock_ok {seen' : List String} (h : okBlock seen B = some seen') :
    BlockOk seen B ∧ seen' = blockNames B ++ seen := by
  unfold okBlock at h
  split at h <;> try contradiction
  rename_i hok
  simp only [Bool.and_eq_true, List.all_eq_true] at hok
  exact ⟨⟨okNames_ok hok.1.2, fun d hd c hc f hf => hok.1.1 d hd c hc f hf, okSeparate_ok hok.2⟩, (Option.some.inj h).symm⟩

theorem NamesOk.same (h : NamesOk seen B) : ∀ d ∈ B, ∀ a ∈ atomsIn d, Same a := fun d hd a ha =>
  (same_new (h.new a (List.mem_flatMap.mpr ⟨d, hd, ha⟩))).2

theorem atom_constructor {d : RawDatatype} {j : Nat} {c : RawConstructor} (h : d.2[j]? = some c) : c.1 ∈ atomsIn d :=
  .tail _ (List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? h, .head _⟩)

theorem atom_selector {d : RawDatatype} {j k : Nat} {c : RawConstructor} {f : String × Sexp} (h : d.2[j]? = some c)
    (hf : c.2[k]? = some f) : f.1 ∈ atomsIn d :=
  .tail _ (List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? h, .tail _ (List.mem_map.mpr ⟨f, List.mem_of_getElem? hf, rfl⟩)⟩)

/-! ## What Telos adds -/

/-- What Telos has for a datatype, its constructors and its selectors. -/
structure Symbols where
  sort : Entry
  cons : Nat → Entry
  sel : Nat → Nat → Entry

/-- They are those of the sort `T`. -/
def symbolsOf (T : TypeNode) : Symbols where
  sort := .sort T
  cons j := .cons T j (.const (.dtCons T j))
  sel j k := .sel T j k (.const (.dtSel T j k))

/-- The entries of the datatype `d`, by the names of its symbols. -/
def newOf (d : RawDatatype) (S : Symbols) : List (String × Entry) :=
  (nameOf d.1, S.sort) :: d.2.zipIdx.flatMap fun c =>
    (nameOf c.1.1, S.cons c.2) :: c.1.2.zipIdx.map fun s => (nameOf s.1.1, S.sel c.2 s.2)

theorem flatMap_zipIdx {α β : Type} (g : α → List β) (xs : List α) : xs.zipIdx.flatMap (fun c => g c.1) = xs.flatMap g := by
  conv_rhs => rw [← List.zipIdx_map_fst 0 xs]
  rw [List.flatMap_map]

theorem map_zipIdx {α β : Type} (g : α → β) (xs : List α) : xs.zipIdx.map (fun c => g c.1) = xs.map g := by
  conv_rhs => rw [← List.zipIdx_map_fst 0 xs]
  rw [List.map_map]
  rfl

theorem newOf_names (d : RawDatatype) (S : Symbols) : (newOf d S).map (·.1) = (atomsIn d).map nameOf := by
  unfold newOf atomsIn
  rw [List.map_cons, List.map_cons, List.map_flatMap, List.map_flatMap,
    ← flatMap_zipIdx (fun c : RawConstructor => (c.1 :: c.2.map (·.1)).map nameOf)]
  refine congrArg (nameOf d.1 :: ·) (List.flatMap_congr fun c _ => ?_)
  rw [List.map_cons, List.map_cons, List.map_map, List.map_map]
  exact congrArg (nameOf c.1.1 :: ·) (map_zipIdx (fun s : String × Sexp => nameOf s.1) c.1.2)

/-- The entries of the datatype `name`, as Telos makes them. -/
def entriesWith (name : String) (cs : Constructors) (S : Symbols) : List (String × Entry) :=
  (canon name, S.sort) :: cs.zipIdx.flatMap fun c =>
    (canon c.1.1, S.cons c.2) :: c.1.2.zipIdx.map fun s => (canon s.1.1, S.sel c.2 s.2)

theorem newOf_keyed {d : RawDatatype} (h : ∀ a ∈ atomsIn d, Same a) (S : Symbols) :
    keyed (newOf d S) = entriesWith (unquote d.1) (toTelos d) S := by
  unfold keyed newOf entriesWith toTelos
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

theorem mem_newOf {d : RawDatatype} {S : Symbols} {x : String} {e : Entry} : (x, e) ∈ newOf d S ↔
    (x = nameOf d.1 ∧ e = S.sort) ∨ ∃ j c, d.2[j]? = some c ∧
      ((x = nameOf c.1 ∧ e = S.cons j) ∨ ∃ k s, c.2[k]? = some s ∧ x = nameOf s.1 ∧ e = S.sel j k) := by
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

/-- What Telos adds for a block, by the names of its symbols. `S` has the symbols of each datatype. -/
def newIn (B : List RawDatatype) (order : List Nat) (S : Nat → Symbols) : List (String × Entry) :=
  order.flatMap fun i => newOf (B.getD i ("", [])) (S i)

/-- What it adds for a block without parameters. -/
abbrev plainIn (B : List RawDatatype) (fields : List (List (List TypeNode))) : List (String × Entry) :=
  newIn B (orderIn B) fun i => symbolsOf (telosSort B fields i)

theorem order_mem {order : List Nat} (ho : order.Perm (List.range B.length)) {i : Nat} : i ∈ order ↔ i < B.length := by
  rw [ho.mem_iff, List.mem_range]

theorem order_all : (orderIn B).Perm (List.range B.length) := by
  have := order_perm (names := telosNames B) (ctors := B.map toTelos) (by simp)
  rwa [List.length_map] at this

variable {order : List Nat} {S : Nat → Symbols}

theorem mem_newIn (ho : order.Perm (List.range B.length)) {x : String} {e : Entry} : (x, e) ∈ newIn B order S ↔
    ∃ i d, B[i]? = some d ∧ (x, e) ∈ newOf d (S i) := by
  unfold newIn
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, h⟩
    have hi := (order_mem ho).mp hi
    rw [getD_get hi] at h
    exact ⟨i, B[i], List.getElem?_eq_getElem hi, h⟩
  · rintro ⟨i, d, hi, h⟩
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
    exact ⟨i, (order_mem ho).mpr hi', by rw [getD_get hi']; exact h⟩

theorem newIn_names (ho : order.Perm (List.range B.length)) (S : Nat → Symbols) :
    ((newIn B order S).map (·.1)).Perm (blockNames B) := by
  unfold newIn blockNames
  rw [List.map_flatMap, List.map_flatMap]
  have h1 : order.flatMap (fun i => (newOf (B.getD i ("", [])) (S i)).map (·.1)) =
      order.flatMap fun i => (atomsIn (B.getD i ("", []))).map nameOf := List.flatMap_congr fun i _ => newOf_names _ _
  rw [h1]
  refine (ho.flatMap_right _).trans (List.Perm.of_eq ?_)
  have h2 : (List.range B.length).map (fun i => B.getD i ("", [])) = B := by
    refine List.ext_getElem (by simp) fun i h h' => ?_
    rw [List.getElem_map, List.getElem_range, getD_get h']
  conv_rhs => rw [← h2, List.flatMap_map]

theorem keyed_newIn : keyed (newIn B order S) = order.flatMap fun i => keyed (newOf (B.getD i ("", [])) (S i)) :=
  List.map_flatMap ..

theorem newIn_keyed (h : NamesOk seen B) (fields : List (List (List TypeNode))) :
    keyed (plainIn B fields) = blockEntries (telosNames B) (B.map toTelos) fields := by
  rw [keyed_newIn]
  unfold blockEntries
  refine List.flatMap_congr fun i hi => ?_
  have hi := (order_mem order_all).mp hi
  rw [getD_get hi, newOf_keyed (h.same _ (List.getElem_mem hi)), getD_get (by simpa using hi), getD_get (by simpa using hi),
    List.getElem_map, List.getElem_map]
  rfl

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
    (nameOf c.1, namedItem (datatypeTerm T) c.2.length j) ∈ new
  selector : ∀ d ∈ B, ∀ j c k s, d.2[j]? = some c → c.2[k]? = some s →
    ∃ T, LogosTheories.sort (.datatype (nameOf d.1) sorts) = some T ∧
      (nameOf s.1, operatorItem (datatypeTerm T) 1 (.selector j k)) ∈ new
  others : ∀ y i, (y, i) ∈ new → ∃ (m : Nat) (d : RawDatatype) (j : Nat) (c : RawConstructor) (T : SmtType), B[m]? = some d ∧ d.2[j]? = some c ∧
    LogosTheories.sort (.datatype (nameOf d.1) sorts) = some T ∧
      (y = nameOf c.1 ∨ (∃ (k : Nat) (s : String × Sexp), c.2[k]? = some s ∧ y = nameOf s.1) ∨
        (∃ (k : Nat) (s : String × Sexp), c.2[k]? = some s ∧ y = updaterName (nameOf s.1) ∧
          i = operatorItem (datatypeTerm T) 2 (.updater j k)) ∨
        (∃ z, y = ascribedName (nameOf c.1) z ∧ i = LogosTheories.constructorItem (datatypeTerm T) c.2.length j) ∨
        y = testerName (nameOf c.1) ∧ i = operatorItem (datatypeTerm T) 1 (.tester j))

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
    obtain ⟨T, x, ss, h9, -, h10, -⟩ := h5 d' (List.mem_of_getElem? hd') c' j hc' h8.2.1
    obtain ⟨h11, -, rfl, -⟩ := whole hd h7 hj h8 h9
    exact ⟨T, h11, h10 k _ (by rw [List.getElem?_map, hk]; rfl)⟩
  · obtain ⟨d', hd', c', j, T, x, ss, h9, h10⟩ := h6 y i hy
    obtain ⟨m, hm⟩ := List.getElem?_of_mem hd'
    obtain ⟨d, hd, h7⟩ := forall_get' h1 hm
    obtain ⟨c, hj, h8⟩ := forall_get' h7.2.2 h9.constructor
    obtain ⟨h11, rfl, rfl, h12⟩ := whole (List.mem_of_getElem? hd) h7 hj h8 h9
    refine ⟨m, d, j, c, T, hd, hj, h11, ?_⟩
    rcases h10 with h | h | h | ⟨z, h, h13⟩ | h
    · exact .inl h
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hs
      exact .inr (.inl ⟨k, s, hk, rfl⟩)
    · obtain ⟨k, z, hk, rfl, h13⟩ := h
      rw [List.getElem?_map] at hk
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hk
      exact .inr (.inr (.inl ⟨k, s, hs, rfl, h13⟩))
    · exact .inr (.inr (.inr (.inl ⟨z, h, h12 ▸ h13⟩)))
    · exact .inr (.inr (.inr (.inr h)))

/-! ## Both together -/

/-- If the name `x` is that of an operator too, Telos can tell them apart. -/
def Distinct (W : Whole) (x : String) (e : Entry) (i : Item) : Prop := look (key x) = [] ∨ Clash W x e i

/-- Telos and Noesis have the same for the symbols of a block. `mean` says what its datatypes are as sorts, for Noesis. -/
structure Agrees (W : Whole) (B : List RawDatatype) (S : Nat → Symbols) (mean : String → SmtLib.Syntax.SortDef)
    (new : List (String × Item)) : Prop where
  sort : ∀ i d, B[i]? = some d →
    (∃ T s, (S i).sort = .sort T ∧ mean (nameOf d.1) = .defined [] s ∧ IsSort T s ∧ (∃ y block, s = .datatype y block) ∧
      ∃ U, LogosTheories.readSort s = some U) ∨
      ∃ is, W.listed = some is ∧ mean (nameOf d.1) = .instances (is.filter (·.symbol = nameOf d.1)) ∧
        Makes W (nameOf d.1) (S i).sort
  constructor : ∀ i d, B[i]? = some d → ∀ j c, d.2[j]? = some c → isPart ((S i).cons j) = true ∧
    ∃ item, (nameOf c.1, item) ∈ new ∧ Distinct W (nameOf c.1) ((S i).cons j) item ∧ Stands W [(S i).cons j] (some item)
  selector : ∀ i d, B[i]? = some d → ∀ j c k s, d.2[j]? = some c → c.2[k]? = some s → isPart ((S i).sel j k) = true ∧
    ∃ item, (nameOf s.1, item) ∈ new ∧ Distinct W (nameOf s.1) ((S i).sel j k) item ∧ Stands W [(S i).sel j k] (some item)
  others : ∀ y item, (y, item) ∈ new → ∃ i d j c, B[i]? = some d ∧ d.2[j]? = some c ∧
    (y = nameOf c.1 ∨ (∃ (k : Nat) (s : String × Sexp), c.2[k]? = some s ∧ y = nameOf s.1) ∨
      (∃ (k : Nat) (s : String × Sexp), c.2[k]? = some s ∧ y = updaterName (nameOf s.1) ∧
        Serves W .updater [(S i).sel j k] item) ∨
      (∃ z, y = ascribedName (nameOf c.1) z ∧ Ascribes W z [(S i).cons j] item) ∨
        y = testerName (nameOf c.1) ∧ Serves W .tester [(S i).cons j] item)

theorem part_other {e : Entry} (h : isPart e = true) : e.isSort = false ∧ ∀ u ps re b, e ≠ .macro u ps re b := by
  cases e <;> first | contradiction | exact ⟨rfl, fun _ _ _ _ h => by cases h⟩

/-- An entry of the block is one of its names. -/
theorem newIn_unique (ho : order.Perm (List.range B.length)) (h : NamesOk seen B) {x : String} {e e' : Entry}
    (h1 : (x, e) ∈ newIn B order S) (h2 : (x, e') ∈ newIn B order S) : e = e' := by
  have hd := (newIn_names ho S).nodup_iff.mpr h.nodup
  exact Option.some.inj ((lookup_mem hd h1).symm.trans (lookup_mem hd h2))

theorem ascribed_both {x x' y y' : String} (hx : Name x) (hx' : Name x') (h : ascribedName x y = ascribedName x' y') :
    x = x' ∧ y = y' := by
  obtain rfl := ascribed_inj hx hx' h
  exact ⟨rfl, (String.append_right_inj _).mp h⟩

/-- `scope'` is the scope after a block. -/
def After (B : List RawDatatype) (mean : String → SmtLib.Syntax.SortDef) (scope scope' : SortScope) : Prop :=
  ∀ y, scope'.lookup y = if y ∈ sortNames B then some (mean y) else scope.lookup y

variable {mean : String → SmtLib.Syntax.SortDef} {scope' : SortScope}

/-- **What a block declares, Telos and Noesis have the same for.** -/
theorem Top.symbolsIn (h : Top E real scope n items seen taken) (hf : W.flat = false) (hB : NamesOk seen B) (ho : order.Perm (List.range B.length))
    {g : Globals} (hg : Adds E g (newIn B order S)) {new : List (String × Item)} (ha : Agrees W B S mean new)
    (hd : (new.map (·.1)).Nodup) (hs : After B mean scope scope') :
    Top (after E g n scope') real scope' n (new.reverse ++ items) (blockNames B ++ seen) taken := by
  have hperm := newIn_names ho S
  have hmem : ∀ y, y ∈ (newIn B order S).map (·.1) ↔ y ∈ blockNames B := fun y => hperm.mem_iff
  have hfresh : ∀ y ∈ blockNames B, Fresh seen y := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    exact (okFresh_ok (hB.new a ha)).2.2.1
  have allowed : ∀ {y e i}, Distinct W y e i → Allowed W y e i := fun h => ⟨h, fun h => by rw [hf] at h; contradiction⟩
  -- A name that Noesis has an item for is a constructor or a selector.
  have hitem : ∀ {y i}, Name y → (y, i) ∈ new → ∃ e, (y, e) ∈ newIn B order S ∧ e.isSort = false := by
    intro y i hy hm
    obtain ⟨m, d, j, c, hd, hc, h1⟩ := ha.others y i hm
    rcases h1 with rfl | ⟨k, s, hs, rfl⟩ | ⟨k, s, -, rfl, -⟩ | ⟨z, rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨_, (mem_newIn ho).mpr ⟨m, d, hd, mem_newOf.mpr (.inr ⟨j, c, hc, .inl ⟨rfl, rfl⟩⟩)⟩,
        (part_other (ha.constructor m d hd j c hc).1).1⟩
    · exact ⟨_, (mem_newIn ho).mpr ⟨m, d, hd, mem_newOf.mpr (.inr ⟨j, c, hc, .inr ⟨k, s, hs, rfl, rfl⟩⟩)⟩,
        (part_other (ha.selector m d hd j c k s hc hs).1).1⟩
    · exact absurd rfl (name_updater hy)
    · exact absurd rfl (name_ascribed hy)
    · exact absurd rfl (testerName_ne hy)
  have hsortEntry : ∀ {i d}, B[i]? = some d → (S i).sort.isSort = true := by
    intro i d hi
    rcases ha.sort i d hi with ⟨T, s, h1, -⟩ | ⟨is, -, -, h1⟩
    · rw [h1]; rfl
    · exact h1.isSort
  have hsortName : ∀ {y}, y ∈ sortNames B → ∃ i d, B[i]? = some d ∧ y = nameOf d.1 ∧ (y, (S i).sort) ∈ newIn B order S := by
    intro y hy
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
    exact ⟨i, d, hi, rfl, (mem_newIn ho).mpr ⟨i, d, hi, mem_newOf.mpr (.inl ⟨rfl, rfl⟩)⟩⟩
  have hold : ∀ {y}, y ∈ blockNames B → scope.lookup y = none := by
    intro y hy
    by_contra hc
    exact (hfresh y hy).unseen (h.sorts y hc)
  have hold' : ∀ {y}, y ∈ blockNames B → items.lookup y = none := by
    intro y hy
    by_contra hc
    exact (hfresh y hy).unseen (h.symbols y (hfresh y hy).name hc)
  have hin : ∀ {y e}, (y, e) ∈ newIn B order S → y ∈ blockNames B := fun he => (hmem _).mp (List.mem_map.mpr ⟨_, he, rfl⟩)
  -- What is not a sort has an item, and no sort.
  have hother : ∀ {y e}, (y, e) ∈ newIn B order S → e.isSort = false → scope'.lookup y = none := by
    intro y e he hf
    rw [hs, ite_eq_right, hold (hin he)]
    intro hy
    obtain ⟨i, d, hi, -, h1⟩ := hsortName hy
    rw [newIn_unique ho hB he h1, hsortEntry hi] at hf
    contradiction
  have hmeans : ∀ {y s}, y ∈ sortNames B → some (mean y) = some (.defined [] s) → (∃ x block, s = .datatype x block) ∧
      ∃ U, LogosTheories.readSort s = some U := by
    intro y s hy hs'
    obtain ⟨i, d, hi, rfl, -⟩ := hsortName hy
    rcases ha.sort i d hi with ⟨T, s', -, h3, -, h4⟩ | ⟨is, -, h3, -⟩
    · obtain ⟨-, rfl⟩ := SmtLib.Syntax.SortDef.defined.inj (h3.symm.trans (Option.some.inj hs'))
      exact h4
    · cases h3.symm.trans (Option.some.inj hs')
  refine h.extendIn n _ hg (fun d hd => hfresh _ (hin hd)) (fun y hy => ?_) (fun y hn hy => ?_)
    (fun ⟨y, e⟩ he => ?_) (fun u y hy i hl => ?_) (fun y hy z i hl => ?_) (fun y s hs' => ?_) (fun y s hs' => ?_) (fun y => ?_)
    (fun _ h => h) fun ⟨y, e⟩ hd u ps re b he => ?_
  · rw [hs, ite_eq_right]
    intro h1
    obtain ⟨i, d, -, -, h2⟩ := hsortName h1
    exact hy (List.mem_map.mpr ⟨_, h2, rfl⟩)
  · rw [lookup_append, lookup_none]
    · rfl
    · intro h1
      obtain ⟨⟨z, i⟩, h2, rfl⟩ := List.mem_map.mp h1
      obtain ⟨e, h3, -⟩ := hitem hn (List.mem_reverse.mp h2)
      exact hy (List.mem_map.mpr ⟨_, h3, rfl⟩)
  · obtain ⟨m, d, hm, h1⟩ := (mem_newIn ho).mp he
    have hdB : d ∈ B := List.mem_of_getElem? hm
    rcases mem_newOf.mp h1 with ⟨rfl, rfl⟩ | ⟨j, c, hj, ⟨rfl, rfl⟩ | ⟨k, s, hk, rfl, rfl⟩⟩
    · -- The datatype itself.
      have hno : (new.reverse ++ items).lookup (nameOf d.1) = none := by
        rw [lookup_append, lookup_none, hold' (hin he)]
        · rfl
        · intro h1
          obtain ⟨⟨z, i⟩, h2, h3⟩ := List.mem_map.mp h1
          dsimp only at h3
          subst h3
          obtain ⟨e, h4, h5⟩ := hitem (hfresh _ (hin he)).name (List.mem_reverse.mp h2)
          rw [← newIn_unique ho hB he h4, hsortEntry hm] at h5
          contradiction
      have hmean : scope'.lookup (nameOf d.1) = some (mean (nameOf d.1)) := by
        rw [hs, ite_eq_left (List.mem_map.mpr ⟨d, hdB, rfl⟩)]
      rcases ha.sort m d hm with ⟨T, s, h2, h3, h4, -⟩ | ⟨is, h2, h3, h4⟩
      · exact .inl ⟨T, h2, hno, not_atom (hB.sorts d hdB).sort, .inr ⟨hf, s, h3 ▸ hmean, h4⟩⟩
      · exact .inr (.inl ⟨is, h2, h3 ▸ hmean, h4, hno, (hB.sorts d hdB).sort⟩)
    · -- A constructor.
      obtain ⟨h2, i, h3, h5, h4⟩ := ha.constructor m d hm j c hj
      have h2 := (part_other h2).1
      exact .inr (.inr ⟨h2, hother he h2, i, by rw [lookup_append, lookup_mem_reverse hd h3]; rfl, allowed h5, h4⟩)
    · -- A selector.
      obtain ⟨h2, i, h3, h5, h4⟩ := ha.selector m d hm j c k s hj hk
      have h2 := (part_other h2).1
      exact .inr (.inr ⟨h2, hother he h2, i, by rw [lookup_append, lookup_mem_reverse hd h3]; rfl, allowed h5, h4⟩)
  · -- A tester or an updater.
    rw [lookup_append] at hl
    cases h1 : new.reverse.lookup (u.name y) with
    | none =>
      rw [h1] at hl
      exact .inl hl
    | some i' =>
      rw [h1] at hl
      obtain rfl := Option.some.inj hl
      obtain ⟨m, d, j, c, hd', hc, h2⟩ := ha.others _ _ (List.mem_reverse.mp (mem_lookup h1))
      have hsame := hB.same d (List.mem_of_getElem? hd')
      rcases h2 with h2 | ⟨k, s, hs', h2⟩ | ⟨k, s, hs', h2, h3⟩ | ⟨z, h2, -⟩ | ⟨h2, h3⟩
      · exact absurd h2 (use_ne (hsame _ (atom_constructor hc)).name)
      · exact absurd h2 (use_ne (hsame _ (atom_selector hc hs')).name)
      · cases u
        · exact (tester_other h2).elim
        obtain rfl := updater_inj h2
        exact .inr ⟨_, (mem_newIn ho).mpr ⟨m, d, hd', mem_newOf.mpr (.inr ⟨j, c, hc, .inr ⟨k, s, hs', rfl, rfl⟩⟩)⟩,
          (part_other (ha.selector m d hd' j c k s hc hs').1).1, h3⟩
      · exact (use_ascribed h2).elim
      · cases u
        · obtain rfl := tester_inj h2
          exact .inr ⟨_, (mem_newIn ho).mpr ⟨m, d, hd', mem_newOf.mpr (.inr ⟨j, c, hc, .inl ⟨rfl, rfl⟩⟩)⟩,
            (part_other (ha.constructor m d hd' j c hc).1).1, h3⟩
        · exact (tester_other h2.symm).elim
  · -- A constructor with its sort.
    rw [lookup_append] at hl
    cases h1 : new.reverse.lookup (ascribedName y z) with
    | none =>
      rw [h1] at hl
      exact .inl hl
    | some i' =>
      rw [h1] at hl
      obtain rfl := Option.some.inj hl
      obtain ⟨m, d, j, c, hd', hc, h2⟩ := ha.others _ _ (List.mem_reverse.mp (mem_lookup h1))
      have hsame := hB.same d (List.mem_of_getElem? hd')
      rcases h2 with h2 | ⟨k, s, hs', h2⟩ | ⟨k, s, -, h2, -⟩ | ⟨z', h2, h3⟩ | ⟨h2, -⟩
      · exact absurd h2.symm (name_ascribed (hsame _ (atom_constructor hc)).name)
      · exact absurd h2.symm (name_ascribed (hsame _ (atom_selector hc hs')).name)
      · exact (ascribed_updater h2).elim
      · obtain ⟨rfl, rfl⟩ := ascribed_both hy (hsame _ (atom_constructor hc)).name h2
        exact .inr ⟨_, (mem_newIn ho).mpr ⟨m, d, hd', mem_newOf.mpr (.inr ⟨j, c, hc, .inl ⟨rfl, rfl⟩⟩)⟩,
          (part_other (ha.constructor m d hd' j c hc).1).1, h3⟩
      · exact (tester_ascribed h2.symm).elim
  · rw [hs] at hs'
    split at hs'
    · exact (hmeans ‹_› hs').1
    · exact h.closed y s hs'
  · rw [hs] at hs'
    split at hs'
    · exact (hmeans ‹_› hs').2
    · exact h.inside.readable y s hs'
  · rw [List.mem_append, hmem]
  · -- A block defines no functions.
    obtain ⟨m, d, hm, h1⟩ := (mem_newIn ho).mp hd
    dsimp only at he
    subst he
    rcases mem_newOf.mp h1 with ⟨-, h2⟩ | ⟨j, c, hc, ⟨-, h2⟩ | ⟨k, s, hs', -, h2⟩⟩
    · have := hsortEntry hm
      rw [← h2] at this
      contradiction
    · exact absurd h2.symm ((part_other (ha.constructor m d hm j c hc).1).2 _ _ _ _)
    · exact absurd h2.symm ((part_other (ha.selector m d hm j c k s hc hs').1).2 _ _ _ _)

theorem later_symbols (h : Top E real scope n items seen taken) (hB : NamesOk seen B) (hs : After B mean scope scope')
    (hm : ∀ y ∈ sortNames B, (∃ s, mean y = .defined [] s) ∨ ∃ is, W.listed = some is ∧ mean y = .instances (is.filter (·.symbol = y))) :
    Later W scope scope' := by
  have hnew : ∀ y ∈ sortNames B, scope.lookup y = none ∧ y ∉ theorySorts := by
    intro y hy
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
    refine ⟨?_, (hB.sorts d hd).sort⟩
    by_contra hc
    exact (okFresh_ok (hB.new d.1 (List.mem_flatMap.mpr ⟨d, hd, .head _⟩))).2.2.1.unseen (h.sorts _ hc)
  refine ⟨fun y s hy => ?_, fun y hy => ?_⟩
  · rw [hs, ite_eq_right]
    · exact hy
    · intro h1
      rw [(hnew y h1).1] at hy
      contradiction
  · rw [hs]
    by_cases h1 : y ∈ sortNames B
    · rw [ite_eq_left h1]
      rcases hm y h1 with ⟨s, h2⟩ | ⟨is, h2, h3⟩
      · exact .inr (.inl ⟨.inr ⟨s, congrArg some h2⟩, not_atom (hnew y h1).2⟩)
      · exact .inr (.inr ⟨⟨is, h2, congrArg some h3⟩, (hnew y h1).2⟩)
    · rw [ite_eq_right h1]
      exact .inl hy

theorem adds_symbols (hB : NamesOk seen B) (ho : order.Perm (List.range B.length)) :
    Adds E ((keyed (newIn B order S)).foldl (fun g d => g.insert d.1 [(E.commands, [d.2])]) E.globals) (newIn B order S) := by
  have hperm := newIn_names ho S
  refine adds_declared (fun d hd => ?_) (hperm.nodup_iff.mpr hB.nodup)
  obtain ⟨a, ha, he⟩ := List.mem_map.mp (hperm.mem_iff.mp (List.mem_map.mpr ⟨d, hd, rfl⟩))
  exact he ▸ (okFresh_ok (hB.new a ha)).2.2.1.name

theorem unused_symbols (h : Top E real scope n items seen taken) (hB : NamesOk seen B) (ho : order.Perm (List.range B.length)) :
    Unused E (keyed (newIn B order S)) := by
  have hperm := newIn_names ho S
  have hfresh : ∀ d ∈ newIn B order S, Fresh seen d.1 := by
    intro d hd
    obtain ⟨a, ha, he⟩ := List.mem_map.mp (hperm.mem_iff.mp (List.mem_map.mpr ⟨d, hd, rfl⟩))
    exact he ▸ (okFresh_ok (hB.new a ha)).2.2.1
  refine ⟨keyed_nodup (fun d hd => (hfresh d hd).name) (hperm.nodup_iff.mpr hB.nodup), fun d hd => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
  exact h.fresh (hfresh c hc).name (hfresh c hc).unseen

/-! ## Blocks without parameters -/

/-- The scope after a block. -/
abbrev scopeAfter (B : List RawDatatype) (sorts : List (String × List (List SortExpr))) (scope : SortScope) : SortScope :=
  defines (sortNames B) (.datatype · sorts) ++ scope

theorem block_closed (hc : Closed scope) : Closed (defines (sortNames B) .member ++ scope) := by
  intro x s h
  rw [lookup_defines] at h
  split at h
  · exact .inr ⟨x, (SmtLib.Syntax.SortDef.defined.inj (Option.some.inj h)).2.symm⟩
  · exact hc x s h

/-- The names of the block's datatypes are different for Telos. -/
theorem names_apart (hB : ∀ d ∈ B, SortName d.1) (hd : (sortNames B).Nodup) {i : Nat} (hi : i < B.length) :
    ∀ j ∈ orderIn B, sourceName ((telosNames B).getD j "") = sourceName ((telosNames B).getD i "") → j = i := by
  intro j hj h
  have hj := (order_mem order_all).mp hj
  have h1 := nm_inj (congrArg native_string_lit h)
  rw [getD_get (by simpa using hj), getD_get (by simpa using hi), List.getElem_map, List.getElem_map] at h1
  have h2 := hB _ (List.getElem_mem hj)
  have h3 := hB _ (List.getElem_mem hi)
  have h4 : nameOf B[j].1 = nameOf B[i].1 := key_inj h2.name h3.name (h2.canon.symm.trans ((congrArg canon h1).trans h3.canon))
  exact (List.Nodup.getElem_inj_iff hd (hi := by simpa using hj) (hj := by simpa using hi)).mp (by simpa using h4)

/-- The fields of a constructor, for Telos. -/
theorem block_parts (hs : SortsAgree W (sortOf E) scope) (hc : Closed scope) (hB : ∀ d ∈ B, SortName d.1)
    (hd : (sortNames B).Nodup) (hok : FieldsOk B) {Tsss : List (List (List SmtType))}
    (h1 : BlockReads (defines (sortNames B) .member ++ scope) B Tsss) {fields : List (List (List TypeNode))}
    (hf : FieldsRead fields Tsss) {i j : Nat} {d : RawDatatype} {c : RawConstructor} (hi : B[i]? = some d) (hj : d.2[j]? = some c) :
    ∃ xs, (telosSort B fields i).dtFields? j = some xs ∧ xs.length = c.2.length ∧
      ((∀ f ∈ c.2, notReal f.2 = true) → ∀ x ∈ xs, x ≠ .real) := by
  obtain ⟨Tss, h2, h3⟩ := forall_get h1 hi
  obtain ⟨Ts, h4, h5⟩ := forall_get h3 hj
  rw [← hf.sorts, List.getElem?_map] at h2
  obtain ⟨Fss, h6, rfl⟩ := Option.map_eq_some_iff.mp h2
  rw [List.getElem?_map] at h4
  obtain ⟨Fs, h7, rfl⟩ := Option.map_eq_some_iff.mp h4
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨D, h8⟩ := TelosConstructors.block_fields (names := telosNames B) (fields := fields) (order := orderIn B) (i := i) (j := j)
    (Fs := Fs) ((order_mem order_all).mpr hlt) (names_apart hB hd hlt) (by rw [List.getD_eq_getElem?_getD, h6]; exact h7)
  refine ⟨_, h8, by simpa using h5.length_eq.symm, fun hr x hx => ?_⟩
  obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hx
  refine TelosConstructors.resolved_real fun h => ?_
  subst h
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hF
  obtain ⟨f, hf', s, s', h9, h10, h11⟩ := forall_get' h5 (y := .Real) (i := k) (by rw [List.getElem?_map, hk]; rfl)
  have hfc := List.mem_of_getElem? hf'
  exact (sort_shape (agree_block hs hB hd) (block_closed hc) h9 (.inl h10) h11
    (hok d (List.mem_of_getElem? hi) c (List.mem_of_getElem? hj) f hfc).1).2 (hr f hfc) rfl

theorem sort_wf {s : SortExpr} {T : SmtType} (h : LogosTheories.sort s = some T) : __smtx_type_wf T = true := by
  simp only [LogosTheories.sort, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨T', -, h⟩ := h
  split at h <;> try contradiction
  obtain rfl := Option.some.inj h
  assumption

theorem plain_agrees {sorts : List (String × List (List SortExpr))} {new : List (String × Item)} (hw : W.flat = false)
    (hi : ItemsOf B sorts new) (hap : Separate B) {fields : List (List (List TypeNode))}
    (hT : ∀ i d, B[i]? = some d → IsSort (telosSort B fields i) (.datatype (nameOf d.1) sorts))
    (hx : ∀ i d j c, B[i]? = some d → d.2[j]? = some c → ∃ xs, (telosSort B fields i).dtFields? j = some xs ∧
      xs.length = c.2.length ∧ ((∀ f ∈ c.2, notReal f.2 = true) → ∀ x ∈ xs, x ≠ .real)) :
    Agrees W B (fun i => symbolsOf (telosSort B fields i)) (fun x => .defined [] (.datatype x sorts)) new := by
  -- The sort of a datatype for Telos is the one for Noesis.
  have hsort : ∀ {i d T}, B[i]? = some d → LogosTheories.sort (.datatype (nameOf d.1) sorts) = some T →
      (telosSort B fields i).asTy = T := fun hi h => (hT _ _ hi _ (sort_read h)).1
  have hvalid : ∀ {i d}, B[i]? = some d → (telosSort B fields i).valid = true := by
    intro i d hd
    obtain ⟨T, h⟩ := hi.sort d (List.mem_of_getElem? hd)
    obtain ⟨h1, h2⟩ := hT _ _ hd _ (sort_read h)
    exact plain_valid h2 (h1 ▸ sort_wf h)
  refine ⟨fun i d hd => .inl ⟨_, _, rfl, rfl, hT i d hd, ⟨_, _, rfl⟩,
      (hi.sort d (List.mem_of_getElem? hd)).imp fun _ h => sort_read h⟩, fun i d hd j c hc => ⟨rfl, ?_⟩,
    fun i d hd j c k s hc hs => ⟨rfl, ?_⟩, fun y item hy => ?_⟩
  · obtain ⟨T, h2, h3⟩ := hi.constructor d (List.mem_of_getElem? hd) j c hc
    refine ⟨_, h3, ?_⟩
    rw [← hsort hd h2]
    obtain ⟨xs, h4, -, h5⟩ := hx i d j c hd hc
    refine ⟨(hap.constructor d (List.mem_of_getElem? hd) c (List.mem_of_getElem? hc)).elim .inl fun ⟨h6, h7⟩ =>
      (nameable_ok (W := W) (hw ▸ h6)).imp_right fun ⟨h8, h9⟩ => ⟨_, h8, TelosConstructors.ready_constructor (hvalid hd) h4 (h5 h7) _,
        fun h => (h9 h).imp_right fun h10 vs rs r hr => (TelosConstructors.named_size hr).trans_le h10⟩, _, rfl, rfl,
      Part.acts (.constructor _ _) fun _ hcs hr => constructor_shows hcs hr, fun q hq E name =>
      (yields_part (.constructor _ _) name [] true).mono fun _ hm => hm ▸ ?_⟩
    split at hq <;> try contradiction
    exact constructor_shows .nil hq
  · obtain ⟨T, h2, h3⟩ := hi.selector d (List.mem_of_getElem? hd) j c k s hc hs
    refine ⟨_, h3, ?_⟩
    rw [← hsort hd h2]
    obtain ⟨xs, h4, h5, -⟩ := hx i d j c hd hc
    refine ⟨(nameable_ok (W := W) (hw ▸ hap.selector d (List.mem_of_getElem? hd) c (List.mem_of_getElem? hc) s (List.mem_of_getElem? hs))).imp_right
      fun ⟨h8, _⟩ => ⟨1, h8, TelosConstructors.ready_selector (hvalid hd) h4 (h5 ▸ (List.getElem?_eq_some_iff.mp hs).1),
        fun _ => .inr fun vs rs r hr => (TelosConstructors.operator_size hr).le⟩, .inl ⟨_, rfl, rfl, Part.acts (.selector _ _ _) fun _ hcs hr => selector_shows hcs hr⟩⟩
  · obtain ⟨m, d, j, c, T, hd, hc, hs, h2⟩ := hi.others y item hy
    refine ⟨m, d, j, c, hd, hc, ?_⟩
    rcases h2 with h2 | h2 | ⟨k, s, hk, h2, rfl⟩ | ⟨z, h2, rfl⟩ | ⟨h2, rfl⟩
    · exact .inl h2
    · exact .inr (.inl h2)
    · refine .inr (.inr (.inl ⟨k, s, hk, h2, ?_⟩))
      rw [← hsort hd hs]
      exact ⟨_, _, rfl, rfl, fun E _ _ _ _ _ hcs hr => Yields.map ((yields_mkApp _ _).mono fun m hm =>
        ⟨m, rfl, hm ▸ (updater_shows hcs hr :)⟩)⟩
    · refine .inr (.inr (.inr (.inl ⟨z, h2, ?_⟩)))
      rw [← hsort hd hs]
      exact ⟨_, rfl, fun E T block _ _ => constructs_item _ _⟩
    · refine .inr (.inr (.inr (.inr ⟨h2, ?_⟩)))
      rw [← hsort hd hs]
      exact ⟨_, _, rfl, rfl, fun E _ _ _ _ _ hcs hr => Yields.map ((yields_mkApp _ _).mono fun m hm =>
        ⟨m, rfl, hm ▸ (tester_shows hcs hr :)⟩)⟩

/-! ## The commands -/

theorem _root_.Noesis.TelosDeclarations.Steps.bind {α β : Type} {T T' : Env W → Prop} {x : M α} {f : α → M β}
    {P : α → Prop} {Q : β → Prop} (h : Steps E T x P) (hf : ∀ E' a, T E' → P a → Steps E' T' (f a) Q)
    (hk : ∀ a, TelosTables.Keeps (f a) := by keeps) : Steps E T' (x >>= f) Q := by
  intro s hs
  change match EStateM.bind x f s with | .ok a s' => _ | .error .. => _
  split <;> rename_i he
  · intro hb
    obtain ⟨a, s1, h1, h2, hb1⟩ := ran hk he hb
    have := h s hs
    rw [h1] at this
    obtain ⟨E', h3, h4, h5⟩ := this hb1
    have := hf _ _ h3 h5 _ h4
    rw [h2] at this
    exact this hb
  · trivial

/-- What Noesis reads of a block. -/
structure BlockRead (scope : SortScope) (B : List RawDatatype) (sorts : List (String × List (List SortExpr)))
    (new : List (String × Item)) : Prop where
  items : ItemsOf B sorts new
  nodup : (new.map (·.1)).Nodup
  fields : ∃ Tsss, BlockReads (defines (sortNames B) .member ++ scope) B Tsss ∧
    LogosTheories.readSort.readBlock sorts = some ((sorts.zip Tsss).map fun d => (datatypeName d.1.1, dtOf d.2))
  names : List.Forall₂ (fun (d : RawDatatype) (s : String × List (List SortExpr)) => symbolName d.1 = some s.1) B sorts

/-- **Telos declares a block of datatypes as Noesis does.** -/
theorem steps_datatypes (h : Top E real scope n items seen taken) (hflat : W.flat = false) (hB : BlockOk seen B)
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
  refine Steps.bind (steps_block h.now (yields_fields h.inside.sorts hB.sorts hnd hB.fields h1)
    fun fields => newIn_keyed hB.toNamesOk fields ▸ unused_symbols h hB.toNamesOk order_all) ?_
  rintro E' - ⟨fields, hf, rfl⟩ -
  have hT : ∀ i d, B[i]? = some d → IsSort (telosSort B fields i) (.datatype (nameOf d.1) sorts) := fun i d hi =>
    sort_same h.inside.sorts h.closed hB.sorts hnd hB.fields h1 hr.names h2 hr.items.sort hf hi
  have hs : After B (fun x => .defined [] (.datatype x sorts)) scope (scopeAfter B sorts scope) := lookup_defines _ _ _
  have key := Top.symbolsIn h hflat hB.toNamesOk order_all (adds_symbols hB.toNamesOk order_all) (plain_agrees hflat hr.items hB.separate hT fun _ _ _ _ hi hj =>
      block_parts h.inside.sorts h.sorts_closed hB.sorts hnd hB.fields h1 hf hi hj) hr.nodup hs
  refine Moves.steps ?_ key
  have := moves_next h (o := none) (es := keyed (plainIn B fields)) (m := n) (X := fun _ _ => False)
    (later_symbols h hB.toNamesOk hs fun _ _ => .inl ⟨_, rfl⟩)
  obtain rfl := h.count
  rw [newIn_keyed hB.toNamesOk] at this ⊢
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
  refine yields_all_same (g := fun x => (x, 0)) (fun x _ => ?_) fun x => by dsimp only [Function.comp]; keeps
  change Yields E (match "0".toNat? with | some k => pure (x, k) | none => _) _
  rw [show "0".toNat? = some 0 from ReaderSyntax.toNat_digits (ds := ['0']) (by simp) (by simp)]
  exact yields_pure rfl

/-- `(declare-datatype x (…))` -/
theorem moves_datatype (h : Top E real scope n items seen taken) (hflat : W.flat = false) {d : RawDatatype} (hB : BlockOk seen [d])
    {sorts : List (String × List (List SortExpr))} {new : List (String × Item)} (hr : BlockRead scope [d] sorts new) :
    Steps E (fun E' => Top E' real (scopeAfter [d] sorts scope) n (new.reverse ++ items) (blockNames [d] ++ seen) taken)
      (Telos.Frontend.Elab.command (.expr [.atom "declare-datatype", .atom (unquote d.1), bodySexp (toTelos d)]))
        (· = none) := by
  rw [command_eq]
  refine (yields_get (P := fun s => s.commands = E.commands) fun s hs => hs.commands.trans h.now).moves.bindSteps fun s1 h4 => ?_
  dsimp only
  rw [h4, declare_datatype]
  simp only [bind_assoc, pure_bind]
  exact steps_datatypes h hflat hB hr

/-- `(declare-datatypes ((x 0) …) (…))` -/
theorem moves_datatypes (h : Top E real scope n items seen taken) (hflat : W.flat = false) (hB : BlockOk seen B)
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
  exact steps_datatypes h hflat hB hr

theorem names_sorts {names : List String} (hs : ∀ d ∈ B, SortName d.1) (h : B.mapM (fun d => symbolName d.1) = some names) :
    names = sortNames B := by
  have : List.Forall₂ (fun (d : RawDatatype) x => symbolName d.1 = some x) B names := forall_mapM h
  clear h
  induction this with
  | nil => rfl
  | cons h1 _ ih =>
    rw [sortNames, List.map_cons, ih fun d hd => hs d (.tail _ hd)]
    exact congrArg (· :: _) (Option.some.inj (h1.symm.trans (hs _ (.head _)).symbol))

/-- What Noesis reads of a block, from what it reads of the file. -/
theorem block_read {is : List SmtLib.Syntax.Instance} {naming : Nat → String → native_String} {k : Nat} {cs : List SmtLib.Syntax.Command}
    {p : LogosTheories.Problem} {x : Sexp} {c : SmtLib.Syntax.Command} (hB : BlockOk seen B)
    (h1 : rawBlock x = some B) (h2 : SmtLib.Syntax.command x = some c)
    (h : ReadsFrom is naming real scope n k items (c :: cs) p) : ∃ sorts new, BlockRead scope B sorts new ∧
      ReadsFrom is naming real (scopeAfter B sorts scope) n k (new.reverse ++ items) cs p := by
  obtain ⟨names, block, sorts, new, h3, h4, h5, h6, h7, h8⟩ := reads_datatypes h1 h2 h
  obtain rfl := names_sorts hB.sorts h3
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
