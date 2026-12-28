import TelosBlockCommands
import TelosInference

/-!
# Telos reads the right datatypes with parameters

For such a datatype Telos keeps the text, and makes an instance where one is needed. A constructor or a selector
then stands for a choice between all instances. For Noesis it is the same, over the list of instances. The list
fits what Telos has made by the end of the text, so both choose the same one.
-/

namespace Noesis.TelosGenericBlocks

set_option autoImplicit false

open Smtm SmtEval
open SmtLib (symbolName numeralValue testerName updaterName ascribedName)
open SmtLib.Syntax (SortScope)
open ReaderSyntax DatatypeSyntax GenericSyntax
open LogosTheories (Read Item build instanceTerm namedItem operatorItem)
open Telos (Node Op Kind TypeNode)
open Telos.Frontend (unquote sexpText)
open Telos.Frontend.Elab (M Entry Globals canon Member Template)
open TelosState TelosNames TelosDatatypes TelosAtoms TelosScopes TelosDeclarations TelosCommands TelosBlocks TelosBinds
open TelosFields TelosSorts TelosBlockCommands TelosInference
open TelosTables (Keeps)
open TelosInstances (Made)

attribute [local instance] TelosTheories.style

variable {W : Whole} {E : Env W} {scope : SortScope} {items : List (String × Item)} {real : Bool} {n : Nat} {seen taken : List String}
  {B : List RawGeneric}

/-! ## What Telos reads -/

/-- The datatypes without their parameters. -/
abbrev plain (B : List RawGeneric) : List RawDatatype := B.map (·.2)

/-- A declaration of a datatype, as Telos reads it. -/
def genericSexp (d : RawGeneric) : Telos.Sexp :=
  if d.1 = [] then bodySexp (toTelos d.2) else
    .expr [.atom "par", .expr (d.1.map fun p => .atom (unquote p)), bodySexp (toTelos d.2)]

theorem yields_length {α β : Type} {f : α → M β} (hf : ∀ x, Yields E (f x) fun _ => True) (hk : ∀ x, Keeps (f x) := by keeps) :
    ∀ xs : List α, Yields E (xs.mapM f) (·.length = xs.length)
  | [] => yields_pure rfl
  | x :: xs => by
    rw [List.mapM_cons]
    exact (hf x).bind fun _ _ => (yields_length hf hk xs).bind fun ys h => yields_pure (by simp [h])

theorem yields_generic (d : RawGeneric) : Yields E (Telos.Frontend.Elab.constructors (genericSexp d)) fun r =>
    r.1.length = d.1.length ∧ r.2 = toTelos d.2 := by
  unfold genericSexp
  split
  · rename_i h
    exact (yields_constructors _).mono fun r hr => by rw [hr, h]; exact ⟨rfl, rfl⟩
  · unfold Telos.Frontend.Elab.constructors bodySexp
    dsimp only
    simp only [pure_bind]
    refine (yields_length (fun x => ?_) (fun x => by keeps) _).bind fun ps hp => ?_
    · split
      · unfold Telos.Frontend.Elab.symbol
        exact yields_ite (fun _ => yields_throw) fun _ => yields_pure trivial
      · exact yields_throw
    refine yields_ite (fun _ => yields_fail) fun _ => ?_
    refine (yields_list (toTelos d.2)).bind fun a ha => ?_
    exact yields_pure ⟨by rw [hp, List.length_map], ha⟩

/-! ## The order of the datatypes -/

/-- The order in which Telos declares the datatypes. -/
abbrev orderG (B : List RawGeneric) : List Nat := orderIn (plain B)

theorem order_nodup : (orderG B).Nodup := (order_all (B := plain B)).nodup_iff.mpr List.nodup_range

theorem flatMap_index {β : Type} {order : List Nat} (h : order.Nodup) (g : Nat → Nat → List β) :
    order.zipIdx.flatMap (fun p => g p.1 p.2) = order.flatMap fun i => g i (order.idxOf i) := by
  conv_rhs => rw [← List.zipIdx_map_fst 0 order, List.flatMap_map]
  refine List.flatMap_congr fun p hp => ?_
  rw [List.zipIdx_map_fst]
  have h1 := List.mk_mem_zipIdx_iff_getElem?.mp (show (p.1, p.2) ∈ order.zipIdx from hp)
  obtain ⟨h2, h3⟩ := List.getElem?_eq_some_iff.mp h1
  rw [← h3, h.idxOf_getElem]

/-- The datatype at `i`, as Telos keeps it. -/
def memberAt (names : List String) (bodies : List (List String × Constructors)) (i : Nat) : Member :=
  ⟨names.getD i "", (bodies.getD i ([], [])).1, (bodies.getD i ([], [])).2⟩

theorem members_eq {names : List String} {bodies : List (List String × Constructors)} (hl : names.length = bodies.length) :
    ∀ {order : List Nat}, (∀ i ∈ order, i < bodies.length) →
      (order.filterMap fun i => do
        let (params, cs) ← bodies[i]?
        return ({ name := ← names[i]?, params, ctors := cs } : Member)) = order.map (memberAt names bodies)
  | [], _ => rfl
  | i :: order, h => by
    have h1 := h i (.head _)
    have h2 : i < names.length := hl ▸ h1
    rw [List.filterMap_cons_some, List.map_cons, members_eq hl fun j hj => h j (.tail _ hj)]
    unfold memberAt
    rw [getD_get h1, getD_get h2, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
    rfl

/-! ## What Telos adds -/

/-- The sort of the datatype `k` in the block `t`, if it has no parameters. -/
def madeSort (W : Whole) (t k : Nat) : TypeNode := (W.final.instances[(t, k, ([] : List TypeNode))]?).getD (.sort 0)

/-- What Telos has for the datatype `k` of the block `t`, with the parameters `ps`. -/
def genericSymbols (W : Whole) (t k : Nat) (ps : List String) : Symbols :=
  if ps.isEmpty then symbolsOf (madeSort W t k) else ⟨.ptype t k, .pcons t k, .psel t k⟩

/-- The constructors and selectors of a datatype with parameters. -/
theorem binds_family {β : Type} (name : String) (cs : Constructors) (t k : Nat) (r : β) : Binds E (do
    forIn cs.zipIdx PUnit.unit fun c _ => do
      Telos.Frontend.Elab.bind c.1.1 (.pcons t k c.2)
      forIn c.1.2.zipIdx PUnit.unit fun s _ => do
        Telos.Frontend.Elab.bind s.1.1 (.psel t k c.2 s.2)
        pure (.yield PUnit.unit)
      pure (.yield PUnit.unit)
    pure r) (entriesWith name cs ⟨.ptype t k, .pcons t k, .psel t k⟩).tail (· = r) := by
  refine Binds.last ?_
  refine Binds.bind (P := fun _ => True) (binds_forIn ?_) fun _ _ => binds_pure rfl
  rintro ⟨⟨c, sels⟩, i⟩ -
  dsimp only
  refine Binds.bind (es := [_]) (binds_bind _ _) fun _ _ => ?_
  rw [← List.append_nil (List.map _ _), ← List.flatMap_singleton' (List.map _ _), List.flatMap_map]
  refine Binds.bind (P := fun _ => True) (binds_forIn ?_) fun _ _ => binds_pure rfl
  rintro ⟨⟨s, _⟩, j⟩ -
  exact Binds.bind (es := [_]) (es' := []) (binds_bind _ _) fun _ _ => binds_pure rfl

/-- A new block is in the table until the end. -/
theorem steps_template {β : Type} {T : Env W → Prop} {tpl : Template} {f : Nat → M β} {Q : β → Prop}
    (hf : ∀ t, W.final.templates[t]? = some tpl → Steps E T (f t) Q) (hk : ∀ t, Keeps (f t)) :
    Steps E T (do
      let t := (← get).templates.size
      modify fun st => { st with templates := st.templates.push tpl }
      f t) Q := by
  intro s hs
  change match f s.templates.size { s with templates := s.templates.push tpl } with | .ok a s' => _ | .error .. => _
  have hg : Good E { s with templates := s.templates.push tpl } :=
    ⟨hs.globals, hs.commands, hs.real, hs.input, hs.sorts, hs.interned, hs.bvars, hs.expansions⟩
  have hb1 := (hk s.templates.size).below (W := W) (s := { s with templates := s.templates.push tpl })
  split <;> rename_i he
  · intro hb
    rw [he] at hb1
    have h1 := (hb1 hb).templates s.templates.size tpl (by simp)
    have h2 := hf _ h1 _ hg
    rw [he] at h2
    exact h2 hb
  · trivial

/-- What is known of a block after its declaration. -/
structure Declared (W : Whole) (B : List RawGeneric) (t : Nat) : Prop where
  members : ∀ i d, B[i]? = some d → ∃ tpl m, W.final.templates[t]? = some tpl ∧ tpl.members[(orderG B).idxOf i]? = some m ∧
    canon m.name = canon (unquote d.2.1)
  made : ∀ i d, B[i]? = some d → d.1 = [] → ∃ T, W.final.instances[(t, (orderG B).idxOf i, ([] : List TypeNode))]? = some T

/-- The symbols of the datatype at `i`. -/
def symbolsAt (W : Whole) (B : List RawGeneric) (t i : Nat) : Symbols :=
  genericSymbols W t ((orderG B).idxOf i) (B.getD i ([], "", [])).1

theorem symbols_congr {t k : Nat} {ps qs : List String} (h : ps.length = qs.length) :
    genericSymbols W t k ps = genericSymbols W t k qs := by
  unfold genericSymbols
  rw [show ps.isEmpty = qs.isEmpty by cases ps <;> cases qs <;> first | rfl | simp at h]

section

variable {bodies : List (List String × Constructors)}
  (hb : List.Forall₂ (fun (d : RawGeneric) (b : List String × Constructors) => b.1.length = d.1.length ∧ b.2 = toTelos d.2) B bodies)
include hb

theorem member_at {i : Nat} {d : RawGeneric} (hd : B[i]? = some d) : ∃ ps, ps.length = d.1.length ∧
    memberAt (telosNames (plain B)) bodies i = ⟨unquote d.2.1, ps, toTelos d.2⟩ := by
  obtain ⟨b, h1, h2, h3⟩ := DatatypeSyntax.forall_get hb hd
  obtain ⟨h4, rfl⟩ := List.getElem?_eq_some_iff.mp h1
  obtain ⟨h5, rfl⟩ := List.getElem?_eq_some_iff.mp hd
  refine ⟨_, h2, ?_⟩
  unfold memberAt
  rw [getD_get h4, getD_get (by simpa [telosNames] using h5), h3]
  simp [telosNames]

/-- The entries that Telos adds, in its order. -/
theorem entries_same (hs : ∀ d ∈ plain B, ∀ a ∈ atomsIn d, Same a) (t : Nat) :
    (((orderG B).map (memberAt (telosNames (plain B)) bodies)).zipIdx.flatMap fun p =>
      entriesWith p.1.name p.1.ctors (genericSymbols W t p.2 p.1.params)) =
        keyed (newIn (plain B) (orderG B) (symbolsAt W B t)) := by
  rw [List.zipIdx_map, List.flatMap_map, keyed_newIn]
  refine (flatMap_index order_nodup fun i k => entriesWith (memberAt (telosNames (plain B)) bodies i).name
    (memberAt (telosNames (plain B)) bodies i).ctors (genericSymbols W t k (memberAt (telosNames (plain B)) bodies i).params)).trans ?_
  refine List.flatMap_congr fun i hi => ?_
  have hi := (order_mem order_all).mp hi
  have hi' : i < B.length := by simpa using hi
  obtain ⟨ps, h1, h2⟩ := member_at hb (List.getElem?_eq_getElem hi')
  rw [h2, getD_get hi, newOf_keyed (hs _ (List.getElem_mem hi))]
  unfold symbolsAt
  rw [getD_get hi', symbols_congr h1, List.getElem_map]

end

/-- The end of `declareDatatypes`: Telos declares the datatypes of its new block `t`. -/
def bindMembers (t : Nat) (members : List Member) : M PUnit := do
  forIn members.zipIdx PUnit.unit fun x _ => do
    Telos.Frontend.Elab.bind x.1.name (.ptype t x.2)
    pure (.yield PUnit.unit)
  forIn members.zipIdx PUnit.unit fun x _ =>
    if x.1.params.isEmpty then do
      let T ← Telos.Frontend.Elab.instanceOf Telos.Frontend.Elab.maxNesting t x.2 []
      (do
        Telos.Frontend.Elab.bind x.1.name (.sort T)
        forIn x.1.ctors.zipIdx PUnit.unit fun c _ => do
          Telos.Frontend.Elab.bind c.1.1 (.cons T c.2 (← Telos.Frontend.Elab.intern (.const (.dtCons T c.2))))
          forIn c.1.2.zipIdx PUnit.unit fun s _ => do
            Telos.Frontend.Elab.bind s.1.1 (.sel T c.2 s.2 (← Telos.Frontend.Elab.intern (.const (.dtSel T c.2 s.2))))
            pure (.yield PUnit.unit)
          pure (.yield PUnit.unit)
        pure ())
      pure (.yield PUnit.unit)
    else do
      forIn x.1.ctors.zipIdx PUnit.unit fun c _ => do
        Telos.Frontend.Elab.bind c.1.1 (.pcons t x.2 c.2)
        forIn c.1.2.zipIdx PUnit.unit fun s _ => do
          Telos.Frontend.Elab.bind s.1.1 (.psel t x.2 c.2 s.2)
          pure (.yield PUnit.unit)
        pure (.yield PUnit.unit)
      pure (.yield PUnit.unit)
  pure ()

theorem keeps_members (t : Nat) (members : List Member) : Keeps (bindMembers t members) := by unfold bindMembers; keeps

/-- What it adds for the member `p` after the names of all. -/
def partsOf (W : Whole) (t : Nat) (p : Member × Nat) : List (String × Entry) :=
  let es := entriesWith p.1.name p.1.ctors (genericSymbols W t p.2 p.1.params)
  if p.1.params.isEmpty then es else es.tail

/-- First the names of all datatypes, and then what belongs to each. -/
def membersIn (W : Whole) (t : Nat) (members : List Member) : List (String × Entry) :=
  (members.zipIdx.map fun p => (canon p.1.name, Entry.ptype t p.2)) ++ members.zipIdx.flatMap (partsOf W t)

theorem binds_members {is : List SmtLib.Syntax.Instance} (hl : W.listed = some is) (t : Nat) (members : List Member) :
    Binds E (bindMembers t members) (membersIn W t members)
        fun _ => ∀ p ∈ members.zipIdx, p.1.params = [] → ∃ T, W.final.instances[(t, p.2, ([] : List TypeNode))]? = some T := by
  unfold bindMembers membersIn
  rw [← List.flatMap_singleton' (List.map _ _), List.flatMap_map]
  refine Binds.bind (P := fun _ => True) (binds_forIn fun p _ => ?_) fun _ _ => ?_
  · exact Binds.bind (es := [_]) (es' := []) (binds_bind _ _) fun _ _ => binds_pure rfl
  refine Binds.last (Binds.bind (binds_each (C := fun p => p.1.params = [] →
    ∃ T, W.final.instances[(t, p.2, ([] : List TypeNode))]? = some T) ?_) fun _ h => binds_pure h)
  rintro ⟨m, k⟩ -
  dsimp only
  split
  · rename_i h
    refine binds_yields (fun _ => yields_instanceOf hl _ t k []) fun T hT => ?_
    unfold partsOf genericSymbols
    dsimp only
    rw [ite_eq_left h, ite_eq_left h, show madeSort W t k = T by unfold madeSort; rw [hT]; rfl]
    refine Binds.last (Binds.bind (binds_entries m.name m.ctors T) fun _ _ => ?_)
    exact binds_pure ⟨rfl, fun _ => ⟨T, hT⟩⟩
  · rename_i h
    unfold partsOf genericSymbols
    dsimp only
    rw [ite_eq_right h, ite_eq_right h]
    exact (binds_family m.name m.ctors t k _).mono fun _ hr => ⟨hr, fun h' => absurd (by rw [h']; rfl) h⟩

/-! ### The table after it -/

section

variable {ι : Type} {L : List ι} {w : ι → List (String × Entry)} {hd first : ι → String × Entry} {c : ι → Bool}

/-- `new` are the entries of a block. `first` are the names, which come before the rest. Those with `c` get another
entry then. -/
theorem find_family (hw : ∀ p, w p = hd p :: (w p).tail) (hk : ∀ p, (first p).1 = (hd p).1)
    (hc : ∀ p, c p = false → first p = hd p) (hn : ((L.flatMap w).map (·.1)).Nodup) {now : Nat} {g : Globals}
    (hg : ∀ d ∈ L.flatMap w, g.find? d.1 = none) :
    let g' := (L.map first ++ L.flatMap fun p => if c p then w p else (w p).tail).foldl (push now) g
    (∀ d ∈ L.flatMap w, ∃ more ds, g'.find? d.1 = some ((now, d.2 :: more) :: ds) ∧ (∀ e ∈ ds, e.1 = now) ∧
      (more = [] ∨ ∃ p ∈ L, c p = true ∧ d = hd p ∧ more = [(first p).2])) ∧
      ∀ k ∉ (L.flatMap w).map (·.1), g'.find? k = g.find? k := by
  intro g'
  have hperm : ((L.flatMap fun p => if c p then [] else [hd p]) ++ L.flatMap fun p => if c p then w p else (w p).tail).Perm
      (L.flatMap w) := by
    refine (List.flatMap_append_perm L _ _).trans (List.Perm.of_eq (List.flatMap_congr fun p _ => ?_))
    split
    · rfl
    · exact (hw p).symm
  have hmem : ∀ p ∈ L, hd p ∈ L.flatMap w := fun p hp => List.mem_flatMap.mpr ⟨p, hp, by rw [hw]; exact .head _⟩
  have hn' := (hperm.map (·.1)).nodup_iff.mpr hn
  rw [List.map_append, List.nodup_append] at hn'
  obtain ⟨-, h1, h2⟩ := hn'
  have h3 : ((L.map first).map (·.1)).Nodup := by
    have h4 : (L.map first).map (·.1) = (L.map hd).map (·.1) := by simp [hk]
    have h5 : (L.map hd).Sublist (L.flatMap w) := by
      clear hn hg g' hperm hmem h1 h2 h4
      induction L with
      | nil => exact .slnil
      | cons p L ih =>
        rw [List.map_cons, List.flatMap_cons, hw]
        exact .cons_cons _ (ih.trans (List.sublist_append_right _ _))
    rw [h4]
    exact hn.sublist (h5.map _)
  obtain ⟨h4, h5⟩ := find_push (now := now) (L.map first) g h3
  obtain ⟨h6, h7⟩ := find_push (now := now) (L.flatMap fun p => if c p then w p else (w p).tail) ((L.map first).foldl (push now) g) h1
  have hg' : g' = (L.flatMap fun p => if c p then w p else (w p).tail).foldl (push now) ((L.map first).foldl (push now) g) :=
    List.foldl_append ..
  -- An entry is found by its name.
  have huniq : ∀ {d e}, d ∈ L.flatMap w → e ∈ L.flatMap w → d.1 = e.1 → d = e := by
    intro d e hd he h
    exact List.inj_on_of_nodup_map hn hd he h
  refine ⟨fun d hd' => ?_, fun k hk' => ?_⟩
  · rw [hg']
    by_cases hr : d ∈ L.flatMap fun p => if c p then w p else (w p).tail
    · rw [h6 d hr]
      by_cases hf : d.1 ∈ (L.map first).map (·.1)
      · obtain ⟨_, hf, h8⟩ := List.mem_map.mp hf
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
        rw [← h8, h4 _ hf, h8, hg d hd']
        refine ⟨_, _, rfl, by simp, .inr ⟨p, hp, ?_, ?_, rfl⟩⟩
        · by_contra hcp
          refine h2 (hd p).1 (List.mem_map.mpr ⟨hd p, List.mem_flatMap.mpr ⟨p, hp, ?_⟩, rfl⟩) d.1
            (List.mem_map.mpr ⟨d, hr, rfl⟩) ((hk p).symm.trans h8)
          rw [ite_eq_right hcp]
          exact .head _
        · exact huniq hd' (hmem p hp) (h8.symm.trans (hk p))
      · rw [h5 _ hf, hg d hd']
        exact ⟨_, _, rfl, by simp, .inl rfl⟩
    · rcases List.mem_append.mp (hperm.mem_iff.mpr hd') with h8 | h8
      · obtain ⟨p, hp, h9⟩ := List.mem_flatMap.mp h8
        cases hcp : c p with
        | true => simp [hcp] at h9
        | false =>
          simp only [hcp, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h9
          subst h9
          rw [h7, ← hk p, h4 _ (List.mem_map.mpr ⟨p, hp, rfl⟩), hk p, hg _ hd', hc p hcp]
          · exact ⟨_, _, rfl, by simp, .inl rfl⟩
          · exact fun h9 => h2 _ (List.mem_map.mpr ⟨_, h8, rfl⟩) _ h9 rfl
      · exact absurd h8 hr
  · rw [hg', h7, h5]
    · intro h8
      obtain ⟨_, h9, rfl⟩ := List.mem_map.mp h8
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h9
      exact hk' (List.mem_map.mpr ⟨_, hmem p hp, (hk p).symm⟩)
    · intro h8
      refine hk' (((hperm.map (·.1)).mem_iff).mp ?_)
      rw [List.map_append]
      exact List.mem_append_right _ h8

end

theorem adds_members {bodies : List (List String × Constructors)}
    (hb : List.Forall₂ (fun (d : RawGeneric) (b : List String × Constructors) => b.1.length = d.1.length ∧ b.2 = toTelos d.2) B bodies)
    (hc : E.now = E.commands) (hs : ∀ d ∈ plain B, ∀ a ∈ atomsIn d, Same a) {t : Nat}
    (hu : Unused E (keyed (newIn (plain B) (orderG B) (symbolsAt W B t)))) :
    Adds E (pushes E ([] ++ membersIn W t ((orderG B).map (memberAt (telosNames (plain B)) bodies)))).globals
      (newIn (plain B) (orderG B) (symbolsAt W B t)) := by
  have he := entries_same (W := W) hb hs t
  have key := find_family (L := ((orderG B).map (memberAt (telosNames (plain B)) bodies)).zipIdx)
    (w := fun p => entriesWith p.1.name p.1.ctors (genericSymbols W t p.2 p.1.params))
    (hd := fun p => (canon p.1.name, (genericSymbols W t p.2 p.1.params).sort))
    (first := fun p => (canon p.1.name, .ptype t p.2)) (c := fun p => p.1.params.isEmpty) (fun p => rfl) (fun p => rfl)
    (fun p hp => by unfold genericSymbols; rw [ite_eq_right (by rw [hp]; decide)])
    (now := E.commands) (g := E.globals) (by rw [he]; exact hu.1) (by rw [he]; exact hu.2)
  rw [he] at key
  refine ⟨fun d hd => ?_, fun k hk => ?_⟩
  · obtain ⟨more, ds, h1, h2, h3⟩ := key.1 (TelosNames.key d.1, d.2) (List.mem_map.mpr ⟨d, hd, rfl⟩)
    refine ⟨more, ds, ?_, h2, h3.imp_right ?_⟩
    · rw [← h1, ← hc]
      rfl
    · rintro ⟨p, -, h4, h5, rfl⟩
      refine ⟨⟨madeSort W t p.2, ?_⟩, by simp [Entry.isSort]⟩
      rw [(Prod.mk.inj h5).2]
      unfold genericSymbols
      rw [ite_eq_left h4]
      rfl
  · rw [← key.2 k hk, ← hc]
    rfl

/-- **What Telos does with a block of datatypes** that have parameters. -/
theorem steps_family {is : List SmtLib.Syntax.Instance} (hl : W.listed = some is) (hc : E.now = E.commands) (hg : ∃ d ∈ B, d.1 ≠ [])
    (hs : ∀ d ∈ plain B, ∀ a ∈ atomsIn d, Same a) (hu : ∀ t, Unused E (keyed (newIn (plain B) (orderG B) (symbolsAt W B t)))) :
    Steps E (fun E' => ∃ t g, Declared W B t ∧ Adds E g (newIn (plain B) (orderG B) (symbolsAt W B t)) ∧ E' = { E with globals := g })
      (Telos.Frontend.Elab.declareDatatypes (B.map fun d => (unquote d.2.1, d.1.length)) (B.map genericSexp)) fun _ => True := by
  have hn : (B.map fun d => (unquote d.2.1, d.1.length)).map (·.1) = telosNames (plain B) := by simp [telosNames]
  unfold Telos.Frontend.Elab.declareDatatypes
  dsimp only
  rw [hn]
  refine (yields_get (P := fun s => s.commands = E.commands) fun s hs => hs.commands.trans hc).moves.bindSteps fun s h1 => ?_
  rw [h1]
  refine (Yields.moves (P := fun r => List.Forall₂ (fun (d : RawGeneric) (b : List String × Constructors) =>
    b.1.length = d.1.length ∧ b.2 = toTelos d.2) B r) ?_).bindSteps fun bodies hb => ?_
  · rw [List.mapM_map]
    exact yields_mapM (fun d _ => yields_generic d) fun d => TelosTables.keeps_constructors _
  have hlen : B.length = bodies.length := hb.length_eq
  have hctors : bodies.map (·.2) = (plain B).map toTelos := by
    clear hu hg hs hlen hn
    induction hb with
    | nil => rfl
    | cons h1 _ ih => rw [List.map_cons, ih, h1.2]; rfl
  refine (Yields.moves (P := fun _ => True) (yields_quiet hl (by keeps))).bindSteps fun _ _ => ?_
  rw [hctors, order_eq (telosNames (plain B)) _ _ fun cs => ?_]
  · rw [ite_eq_right]
    · refine (Yields.moves (P := fun _ => True) (yields_quiet hl (by keeps [TelosTables.quiet_instantiate _ _ _]))).bindSteps fun _ _ => ?_
      -- Its members, in the order that Telos found.
      rw [members_eq (by simpa [telosNames] using hlen) fun i hi => hlen ▸ (by simpa using (order_mem order_all).mp hi)]
      refine steps_template (f := fun t => bindMembers t ((orderG B).map (memberAt (telosNames (plain B)) bodies))) (fun t ht => ?_)
        fun t => keeps_members _ _
      have hrun := binds_members (E := E) hl t ((orderG B).map (memberAt (telosNames (plain B)) bodies))
      intro s hs'
      have := hrun [] s hs'
      split <;> rename_i he
      · intro hbelow
        rw [he] at this
        obtain ⟨h1, h2⟩ := this hbelow
        have at_ : ∀ {i d}, B[i]? = some d → (orderG B)[(orderG B).idxOf i]? = some i := by
          intro i d hi
          have : i ∈ orderG B := (order_mem order_all).mpr (by simpa using (List.getElem?_eq_some_iff.mp hi).1)
          exact List.getElem?_idxOf this
        refine ⟨_, ⟨t, _, ⟨fun i d hi => ?_, fun i d hi hp => ?_⟩, ?_, rfl⟩, h1, trivial⟩
        · obtain ⟨ps, -, h4⟩ := member_at hb hi
          refine ⟨_, memberAt (telosNames (plain B)) bodies i, ht, ?_, by rw [h4]⟩
          rw [List.getElem?_toArray, List.getElem?_map, at_ hi]
          rfl
        · obtain ⟨ps, h3, h4⟩ := member_at hb hi
          refine h2 (memberAt (telosNames (plain B)) bodies i, (orderG B).idxOf i) ?_ ?_
          · rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_map, at_ hi]
            rfl
          · rw [h4]
            exact List.length_eq_zero_iff.mp (by rw [h3, hp]; rfl)
        · exact adds_members hb hc hs (hu t)
      · trivial
    · obtain ⟨d, hd, h1⟩ := hg
      intro h2
      have := List.all_eq_true.mp h2 _ (List.mem_map.mpr ⟨d, hd, rfl⟩)
      exact h1 (List.length_eq_zero_iff.mp (by simpa using this))
  · unfold refsOf
    refine List.map_congr_left fun c _ => List.filterMap_congr fun f _ => ?_
    obtain ⟨s, ty⟩ := f
    cases ty <;> rfl

/-! ## Both together -/

section

variable {is : List SmtLib.Syntax.Instance} {x : String} {t k : Nat} {Ts : List SmtType} {ps : List String}

/-- The datatype has no parameters, and it is one of the instances. -/
theorem made_member (h : Family W x t k Ts) (hm : ∃ T, W.final.instances[(t, k, ([] : List TypeNode))]? = some T) :
    ∃ s ds, madeSort W t k = .datatype s ds ∧ (TypeNode.datatype s ds).asTy ∈ Ts := by
  obtain ⟨T, hT⟩ := hm
  obtain ⟨is, hl, -⟩ := h.listed
  obtain ⟨s, ds, rfl⟩ := (W.fits is hl).datatypes _ _ hT
  exact ⟨s, ds, by unfold madeSort; rw [hT]; rfl, h.mem hT⟩

theorem part_symbols (ps : List String) (i j : Nat) :
    isPart ((genericSymbols W t k ps).cons i) = true ∧ isSelector ((genericSymbols W t k ps).sel i j) = true := by
  unfold genericSymbols
  split <;> exact ⟨rfl, rfl⟩

theorem stands_constructor (h : Family W x t k Ts) {d : RawGeneric} {c : RawConstructor} {j : Nat} {i : Item} (hp : Plain d c j Ts i)
    (hm : d.1 = [] → ∃ T, W.final.instances[(t, k, ([] : List TypeNode))]? = some T) :
    Stands W [(genericSymbols W t k d.1).cons j] (some i) := by
  rcases hp with ⟨rfl, hp⟩ | rfl
  · by_cases h0 : d.1 = []
    · obtain ⟨s, ds, h1, h2⟩ := made_member h (hm h0)
      unfold genericSymbols
      rw [h0, h1]
      refine ⟨_, rfl, rfl, Part.acts (.constructor _ _) fun _ hcs hr => constructors_show h2 hcs hr, fun q hq E name =>
        (yields_part (.constructor _ _) name [] true).mono fun _ hm => hm ▸ ?_⟩
      split at hq <;> try contradiction
      exact constructors_show h2 .nil hq
    · unfold genericSymbols
      rw [ite_eq_right (by simpa using h0)]
      refine ⟨_, rfl, rfl, acts_constructor h j _, fun q hq => ?_⟩
      rw [ite_eq_right fun h1 => (hp.resolve_left h0) (List.length_eq_zero_iff.mp h1)] at hq
      contradiction
  · exact ⟨_, rfl, (part_symbols _ _ 0).1, fun _ _ _ _ _ _ _ _ hr => by contradiction, fun _ hr => by contradiction⟩

theorem stands_selector (h : Family W x t k Ts) (i j : Nat)
    (hm : ps = [] → ∃ T, W.final.instances[(t, k, ([] : List TypeNode))]? = some T) :
    Stands W [(genericSymbols W t k ps).sel i j] (some (operatorItem (instanceTerm Ts) 1 (.selector i j))) := by
  refine .inl ⟨_, rfl, (part_symbols _ _ _).2, ?_⟩
  by_cases h0 : ps = []
  · obtain ⟨s, ds, h1, h2⟩ := made_member h (hm h0)
    unfold genericSymbols
    rw [h0, h1]
    exact Part.acts (.selector _ _ _) fun _ hcs hr => selectors_show h2 hcs hr
  · unfold genericSymbols
    rw [ite_eq_right (by simpa using h0)]
    exact acts_selector h i j

theorem tests_symbol (h : Family W x t k Ts) (i : Nat)
    (hm : ps = [] → ∃ T, W.final.instances[(t, k, ([] : List TypeNode))]? = some T) :
    Serves W .tester [(genericSymbols W t k ps).cons i] (operatorItem (instanceTerm Ts) 1 (.tester i)) := by
  by_cases h0 : ps = []
  · obtain ⟨s, ds, h1, h2⟩ := made_member h (hm h0)
    unfold genericSymbols
    rw [h0, h1]
    exact ⟨_, _, rfl, rfl, fun E _ _ _ _ _ hcs hr => Yields.map ((yields_mkApp _ _).mono fun m hm =>
      ⟨m, rfl, hm ▸ (testers_show h2 hcs hr :)⟩)⟩
  · unfold genericSymbols
    rw [ite_eq_right (by simpa using h0)]
    exact tests_constructor h i

theorem updates_symbol (h : Family W x t k Ts) (i j : Nat)
    (hm : ps = [] → ∃ T, W.final.instances[(t, k, ([] : List TypeNode))]? = some T) :
    Serves W .updater [(genericSymbols W t k ps).sel i j] (operatorItem (instanceTerm Ts) 2 (.updater i j)) := by
  by_cases h0 : ps = []
  · obtain ⟨s, ds, h1, h2⟩ := made_member h (hm h0)
    unfold genericSymbols
    rw [h0, h1]
    exact ⟨_, _, rfl, rfl, fun E _ _ _ _ _ hcs hr => Yields.map ((yields_mkApp _ _).mono fun m hm =>
      ⟨m, rfl, hm ▸ (updaters_show h2 hcs hr :)⟩)⟩
  · unfold genericSymbols
    rw [ite_eq_right (by simpa using h0)]
    exact updates_selector h i j

theorem ascribes_symbol (h : Family W x t k Ts) (hl : W.listed = some is) {u : SmtLib.Syntax.Instance} (hu : u ∈ is) {T : SmtType}
    (h1 : LogosTheories.readSort u.sort = some T) (n i : Nat)
    (hm : ps = [] → ∃ T, W.final.instances[(t, k, ([] : List TypeNode))]? = some T) :
    Ascribes W u.name [(genericSymbols W t k ps).cons i] (LogosTheories.constructorItem (LogosTheories.datatypeTerm T) n i) := by
  by_cases h0 : ps = []
  · obtain ⟨s, ds, h2, h3⟩ := made_member h (hm h0)
    obtain ⟨is', hl', h4⟩ := h.listed
    obtain rfl := Option.some.inj (hl.symm.trans hl')
    obtain ⟨v, hv, -, h5⟩ := h4.get h3
    unfold genericSymbols
    rw [h0, h2]
    refine ⟨_, rfl, fun E T' block h6 h7 => ?_⟩
    subst h7
    exact constructs_instance hl hu hv h1 h5 h6 n i
  · unfold genericSymbols
    rw [ite_eq_right (by simpa using h0)]
    exact ascribes_constructor hl hu h1 t k n i

/-- What Noesis has for a block with parameters is what Telos has at the end. -/
theorem generic_agrees (hl : W.listed = some is) (hB : StrictOk seen (plain B)) (hd : Declared W B t) {new : List (String × Item)}
    (hi : InstanceItems is B new) :
    Agrees W (plain B) (symbolsAt W B t) (fun x => .instances (is.filter (·.symbol = x))) new := by
  have name : ∀ {a x : String}, Same a → symbolName a = some x → x = nameOf a := fun h h' =>
    Option.some.inj (h'.symm.trans h.symbol)
  have get : ∀ {i d}, (plain B)[i]? = some d → ∃ ps, B[i]? = some (ps, d) ∧
      symbolsAt W B t i = genericSymbols W t ((orderG B).idxOf i) ps := by
    intro i d h
    rw [List.getElem?_map] at h
    obtain ⟨⟨ps, d⟩, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨ps, h1, ?_⟩
    unfold symbolsAt
    rw [List.getD_eq_getElem?_getD, h1]
    rfl
  have same : ∀ {i ps d}, B[i]? = some (ps, d) → ∀ a ∈ atomsIn d, Same a := fun h =>
    hB.toNamesOk.same _ (List.mem_map.mpr ⟨_, List.mem_of_getElem? h, rfl⟩)
  have family : ∀ {i ps d x Ts}, B[i]? = some (ps, d) → symbolName d.1 = some x → SortsOf is x Ts →
      Family W x t ((orderG B).idxOf i) Ts := by
    intro i ps d x Ts h h1 h2
    have hs := same h d.1 (.head _)
    obtain rfl := name hs h1
    obtain ⟨tpl, m, h3, h4, h5⟩ := hd.members i _ h
    exact ⟨hs.name, ⟨is, hl, h2⟩, tpl, m, h3, h4, h5.trans hs.canon⟩
  refine ⟨fun i d hd' => .inr ⟨is, hl, rfl, ?_⟩, fun i d hd' j c hc => ?_, fun i d hd' j c k s hc hs => ?_, fun y item hy => ?_⟩
  · obtain ⟨ps, h1, h2⟩ := get hd'
    obtain ⟨tpl, m, h3, h4, h5⟩ := hd.members i _ h1
    have h5 := h5.trans (same h1 d.1 (.head _)).canon
    rw [h2]
    unfold genericSymbols
    by_cases h0 : ps = []
    · obtain ⟨T, hT⟩ := hd.made i _ h1 h0
      rw [h0]
      refine .sort (.datatype (t := t) (k := (orderG B).idxOf i) ?_ h3 h4 h5)
      unfold madeSort
      rw [hT]
      rfl
    · rw [ite_eq_right (by simpa using h0)]
      exact .datatype h3 h4 h5
  · obtain ⟨ps, h1, h2⟩ := get hd'
    obtain ⟨x, Ts, y, ss, h3, ⟨item, h4, h5⟩, -⟩ := hi.constructors _ (List.mem_of_getElem? h1) c j hc
    obtain rfl := name (same h1 c.1 (atom_constructor hc)) h3.name
    rw [h2]
    exact ⟨(part_symbols ps j 0).1, item, h4, .inl (hB.unlike d (List.mem_of_getElem? hd') c (List.mem_of_getElem? hc)).1, stands_constructor (family h1 h3.symbol h3.sorts) h5 (hd.made i _ h1)⟩
  · obtain ⟨ps, h1, h2⟩ := get hd'
    obtain ⟨x, Ts, y, ss, h3, -, h4⟩ := hi.constructors _ (List.mem_of_getElem? h1) c j hc
    obtain ⟨z, h5, h6⟩ := DatatypeSyntax.forall_get (forall_mapM h3.selectors) (i := k) (by rw [List.getElem?_map, hs]; rfl)
    obtain rfl := name (same h1 s.1 (atom_selector hc hs)) h6
    rw [h2]
    exact ⟨selector_part (part_symbols ps j k).2, _, h4 k _ h5,
      .inl ((hB.unlike d (List.mem_of_getElem? hd') c (List.mem_of_getElem? hc)).2 s (List.mem_of_getElem? hs)), stands_selector (family h1 h3.symbol h3.sorts) j k (hd.made i _ h1)⟩
  · obtain ⟨⟨ps, d⟩, hdB, c, j, x, Ts, y', ss, h3, h4⟩ := hi.others y item hy
    obtain ⟨i, h1⟩ := List.getElem?_of_mem hdB
    have hc : d.2[j]? = some c := h3.constructor
    have hd' : (plain B)[i]? = some d := by rw [List.getElem?_map, h1]; rfl
    obtain rfl := name (same h1 c.1 (atom_constructor hc)) h3.name
    refine ⟨i, d, j, c, hd', hc, ?_⟩
    have hsel : ∀ {k : Nat} {z : String}, ss[k]? = some z → ∃ s : String × Sexp, c.2[k]? = some s ∧ z = nameOf s.1 := by
      intro k z hk
      obtain ⟨a, h5, h6⟩ := DatatypeSyntax.forall_get (List.Forall₂.flip (forall_mapM h3.selectors)) hk
      rw [List.getElem?_map] at h5
      obtain ⟨s, h7, rfl⟩ := Option.map_eq_some_iff.mp h5
      exact ⟨s, h7, name (same h1 s.1 (atom_selector hc h7)) h6⟩
    rcases h4 with h4 | h4 | ⟨k, z, hk, h4, rfl⟩ | ⟨u, hu, -, T, hT, h4, rfl⟩ | ⟨h4, rfl⟩
    · exact .inl h4
    · obtain ⟨k, hk⟩ := List.getElem?_of_mem h4
      exact .inr (.inl ⟨k, (hsel hk).imp fun _ h => h⟩)
    · obtain ⟨s, h7, rfl⟩ := hsel hk
      refine .inr (.inr (.inl ⟨k, s, h7, h4, ?_⟩))
      obtain ⟨ps', h5, h6⟩ := get hd'
      obtain rfl : ps' = ps := by rw [h1] at h5; exact (Prod.mk.inj (Option.some.inj h5)).1.symm
      rw [h6]
      exact updates_symbol (family h1 h3.symbol h3.sorts) j k (hd.made i _ h1)
    · refine .inr (.inr (.inr (.inl ⟨u.name, h4, ?_⟩)))
      obtain ⟨ps', h5, h6⟩ := get hd'
      obtain rfl : ps' = ps := by rw [h1] at h5; exact (Prod.mk.inj (Option.some.inj h5)).1.symm
      rw [h6]
      exact ascribes_symbol (family h1 h3.symbol h3.sorts) hl hu (sort_read hT) _ j (hd.made i _ h1)
    · refine .inr (.inr (.inr (.inr ⟨h4, ?_⟩)))
      obtain ⟨ps', h5, h6⟩ := get hd'
      obtain rfl : ps' = ps := by rw [h1] at h5; exact (Prod.mk.inj (Option.some.inj h5)).1.symm
      rw [h6]
      exact tests_symbol (family h1 h3.symbol h3.sorts) j (hd.made i _ h1)

end

/-! ## The commands -/

variable {is : List SmtLib.Syntax.Instance} {new : List (String × Item)}

/-- The scope after a block. -/
abbrev scopeWith (is : List SmtLib.Syntax.Instance) (B : List RawGeneric) (scope : SortScope) : SortScope :=
  families is (sortNames (plain B)) ++ scope

/-- **Telos declares a block of datatypes with parameters as Noesis does.** -/
theorem listed_flat (hl : W.listed = some is) : W.flat = false := by
  cases hf : W.flat with
  | false => rfl
  | true => rw [W.apart hf] at hl; contradiction

theorem steps_generics (h : Top E real scope n items seen taken) (hl : W.listed = some is) (hB : StrictOk seen (plain B))
    (hg : ∃ d ∈ B, d.1 ≠ []) (hi : InstanceItems is B new) (hd : (new.map (·.1)).Nodup) :
    Steps E (fun E' => Top E' real (scopeWith is B scope) n (new.reverse ++ items) (blockNames (plain B) ++ seen) taken) (do
        Telos.Frontend.Elab.declareDatatypes (B.map fun d => (unquote d.2.1, d.1.length)) (B.map genericSexp)
        modify fun st => { st with commands := E.commands + 1 }
        pure (none : Option Node)) (· = none) := by
  refine Steps.bind (steps_family hl h.now hg hB.toNamesOk.same fun t => unused_symbols h hB.toNamesOk order_all) ?_
  rintro E' - ⟨t, g, ht, hadd, rfl⟩ -
  have hs : After (plain B) (fun x => .instances (is.filter (·.symbol = x))) scope (scopeWith is B scope) := lookup_families _ _
  have key := Top.symbolsIn h (listed_flat hl) hB.toNamesOk order_all hadd (generic_agrees hl hB ht hi) hd hs
  refine Moves.steps ?_ key
  have := moves_nextIn h (o := none) (g := g) (m := n) (X := fun _ _ => False)
    (later_symbols h hB.toNamesOk hs fun y _ => .inr ⟨is, hl, rfl⟩)
  obtain rfl := h.count
  exact this

/-- `(declare-datatype x (par (X …) (…)))` -/
theorem moves_generic (h : Top E real scope n items seen taken) (hl : W.listed = some is) {d : RawGeneric} (hB : StrictOk seen (plain [d]))
    (hg : d.1 ≠ []) (hi : InstanceItems is [d] new) (hd : (new.map (·.1)).Nodup) :
    Steps E (fun E' => Top E' real (scopeWith is [d] scope) n (new.reverse ++ items) (blockNames (plain [d]) ++ seen) taken)
      (Telos.Frontend.Elab.command (.expr [.atom "declare-datatype", .atom (unquote d.2.1), genericSexp d])) (· = none) := by
  rw [command_eq]
  refine (yields_get (P := fun s => s.commands = E.commands) fun s hs => hs.commands.trans h.now).moves.bindSteps fun s1 h4 => ?_
  have hc : ∀ upto, Telos.Frontend.Elab.command.declare (.expr [.atom "declare-datatype", .atom (unquote d.2.1), genericSexp d]) upto = (do
      Telos.Frontend.Elab.declareDatatypes [(unquote d.2.1, d.1.length)] [genericSexp d]
      pure none) := by
    intro upto
    unfold genericSexp
    rw [ite_eq_right hg]
    rw [← List.length_map (as := d.1) (f := fun p => Telos.Sexp.atom (unquote p))]
    rfl
  dsimp only
  rw [h4, hc]
  simp only [bind_assoc, pure_bind]
  exact steps_generics h hl hB ⟨d, .head _, hg⟩ hi hd

/-- How many parameters `d` has, as a file writes it. -/
def arityText (d : RawGeneric) : String := toString d.1.length

theorem arity_text (d : RawGeneric) : (arityText d).toNat? = some d.1.length := Nat.toNat?_repr _

attribute [irreducible] arityText

/-- The names in `declare-datatypes`, with how many parameters each has. -/
def headSexp (d : RawGeneric) : Telos.Sexp := .expr [.atom (unquote d.2.1), .atom (arityText d)]

/-- How Telos reads one. -/
def readHead (s : Telos.Sexp) : M (String × Nat) := match s with
  | .expr [.atom n, .atom k] => match k.toNat? with
    | some k => pure (n, k)
    | none => throw s!"bad datatype arity {k}"
  | d => throw s!"bad datatype {sexpText d}"

theorem keeps_head (s : Telos.Sexp) : Keeps (readHead s) := by unfold readHead; keeps

theorem yields_head (d : RawGeneric) : Yields E (readHead (headSexp d)) (· = (unquote d.2.1, d.1.length)) := by
  unfold readHead headSexp
  dsimp only
  rw [arity_text]
  exact yields_pure rfl

theorem yields_heads (B : List RawGeneric) :
    Yields E ((B.map headSexp).mapM readHead) (· = B.map fun d => (unquote d.2.1, d.1.length)) := by
  induction B with
  | nil => exact yields_pure rfl
  | cons d B ih =>
    rw [List.map_cons, List.mapM_cons]
    refine (yields_head d).bind (fun y hy => ih.bind (fun ys hys => ?_) fun _ => by keeps) fun _ => ?_
    · subst hy hys
      exact yields_pure rfl
    · exact TelosTables.Holds.bind (TelosTables.holds_mapM fun x _ => keeps_head x) fun _ => TelosTables.holds_pure _

/-- `(declare-datatypes ((x k) …) (…))` -/
theorem moves_generics (h : Top E real scope n items seen taken) (hl : W.listed = some is) (hB : StrictOk seen (plain B))
    (hg : ∃ d ∈ B, d.1 ≠ []) (hi : InstanceItems is B new) (hd : (new.map (·.1)).Nodup) :
    Steps E (fun E' => Top E' real (scopeWith is B scope) n (new.reverse ++ items) (blockNames (plain B) ++ seen) taken)
      (Telos.Frontend.Elab.command (.expr [.atom "declare-datatypes", .expr (B.map headSexp), .expr (B.map genericSexp)]))
        (· = none) := by
  rw [command_eq]
  refine (yields_get (P := fun s => s.commands = E.commands) fun s hs => hs.commands.trans h.now).moves.bindSteps fun s1 h4 => ?_
  dsimp only
  rw [h4]
  unfold Telos.Frontend.Elab.command.declare
  dsimp only
  simp only [bind_assoc]
  refine (yields_heads B).moves.bindSteps fun heads hh => ?_
  subst hh
  rw [ite_eq_right (by simp)]
  simp only [bind_assoc, pure_bind]
  exact steps_generics h hl hB hg hi hd

/-- What Noesis reads of a block, from what it reads of the file. -/
theorem generics_read {naming : Nat → String → native_String} {k : Nat} {cs : List SmtLib.Syntax.Command}
    {p : LogosTheories.Problem} {x : Sexp} {c : SmtLib.Syntax.Command} (hB : StrictOk seen (plain B))
    (h1 : rawGenerics x = some B) (h2 : SmtLib.Syntax.command x = some c) (hg : ∃ d ∈ B, d.1 ≠ [])
    (h : ReadsFrom is naming real scope n k items (c :: cs) p) : ∃ new, InstanceItems is B new ∧ (new.map (·.1)).Nodup ∧
      ReadsFrom is naming real (scopeWith is B scope) n k (new.reverse ++ items) cs p := by
  obtain ⟨names, new, h3, h4, h5, h6⟩ := reads_generics h1 h2 hg h
  obtain rfl : names = sortNames (plain B) := by
    refine names_sorts hB.sorts ?_
    rw [List.mapM_map]
    exact h3
  exact ⟨new, h4, h5, h6⟩

end Noesis.TelosGenericBlocks
