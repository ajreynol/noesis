import DatatypeSyntax

/-!
# What a declaration of datatypes with parameters is for Noesis

Noesis gets a list of the instances of these datatypes. A symbol `List` then stands for a choice between all
instances of `List`, and so do its constructors, selectors and testers. `resolve` has checked that the list fits
the declaration. So these lemmas only say which names there are, and what each means.
-/

namespace Noesis.GenericSyntax

set_option autoImplicit false
-- `Dialect` is an instance with no parameters.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

open Smtm SmtEval
open SmtLib (symbolName numeralValue)
open SmtLib.Syntax (SortExpr SortScope SortedVar Command Constructor Datatype Instance expandCommands readNumerals)
open LogosTheories ReaderSyntax DatatypeSyntax

variable [Dialect]

/-! ## The text -/

/-- A datatype in a file: its parameters, its name and its constructors. -/
abbrev RawGeneric := List String × RawDatatype

def rawParams : List Sexp → Option (List String)
  | [] => some []
  | .atom p :: ps => (rawParams ps).map (p :: ·)
  | _ => none

/-- What the datatype `x` is declared to be. -/
def rawBody (x : String) : Sexp → Option RawGeneric
  | .expr [.atom "par", .expr (p :: ps), .expr cs] =>
    (rawParams (p :: ps)).bind fun ps => (rawConstructors cs).map fun cs => (ps, x, cs)
  | .expr cs => (rawConstructors cs).map fun cs => ([], x, cs)
  | _ => none

theorem body_name {x : String} {b : Sexp} {d : RawGeneric} (h : rawBody x b = some d) : d.2.1 = x := by
  unfold rawBody at h
  split at h
  · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  · contradiction

def rawFamily : List Sexp → List Sexp → Option (List RawGeneric)
  | [], [] => some []
  | .expr [.atom x, .atom k] :: ds, b :: bodies =>
    (rawBody x b).bind fun d => if numeralValue k = some d.1.length then (rawFamily ds bodies).map (d :: ·) else none
  | _, _ => none

/-- The block that a command declares, if it declares datatypes. -/
def rawGenerics : Sexp → Option (List RawGeneric)
  | .expr [.atom "declare-datatype", .atom x, b] => (rawBody x b).map ([·])
  | .expr [.atom "declare-datatypes", .expr ds, .expr bodies] => rawFamily ds bodies
  | _ => none

def NamesConstructor (c : RawConstructor) (c' : Constructor) : Prop :=
  c'.name = c.1 ∧ c'.fields.map (·.1) = c.2.map (·.1)

def NamesDatatype (d : RawGeneric) (d' : Datatype) : Prop :=
  d'.name = d.2.1 ∧ d'.params = d.1 ∧ List.Forall₂ NamesConstructor d.2.2 d'.constructors

theorem names_fields {fs : List (String × Sexp)} {vs : List SortedVar} (h : List.Forall₂ SaysField fs vs) :
    vs.map (·.1) = fs.map (·.1) := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => rw [List.map_cons, List.map_cons, ih, h1.1]

theorem names_constructors {cs : List RawConstructor} {ds : List Constructor} (h : List.Forall₂ SaysConstructor cs ds) :
    List.Forall₂ NamesConstructor cs ds := h.imp fun _ _ h => ⟨h.1, names_fields h.2.2⟩

theorem names_params : ∀ {ps : List Sexp} {rs qs : List String}, rawParams ps = some rs →
    (ps.mapM fun | .atom p => SmtLib.Syntax.symbol p | _ => none) = some qs → qs = rs
  | [], rs, qs, h1, h2 => by
    obtain rfl := Option.some.inj h1
    obtain rfl := Option.some.inj h2
    rfl
  | p :: ps, rs, qs, h1, h2 => by
    unfold rawParams at h1
    split at h1
    · contradiction
    · rename_i p ps' heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      obtain ⟨rs, h1', rfl⟩ := Option.map_eq_some_iff.mp h1
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h2
      obtain ⟨q, h3, qs, h4, rfl⟩ := h2
      rw [(symbol_ok h3).1, names_params h1' h4]
    · contradiction

theorem names_body {x : String} {b : Sexp} {n : Nat} {d : RawGeneric} {d' : Datatype} (h1 : rawBody x b = some d)
    (h2 : SmtLib.Syntax.datatype x n b = some d') : NamesDatatype d d' := by
  unfold rawBody at h1
  split at h1
  · rename_i p ps cs
    obtain ⟨qs, h3, h1⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨cs', h4, rfl⟩ := Option.map_eq_some_iff.mp h1
    unfold SmtLib.Syntax.datatype at h2
    split at h2
    · rename_i heq
      simp only [Sexp.expr.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h2
      obtain ⟨rs, h5, h2⟩ := h2
      split at h2 <;> try contradiction
      simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h2
      obtain ⟨y, h6, ds, h7, rfl⟩ := h2
      exact ⟨(symbol_ok h6).1, names_params h3 h5, names_constructors (says_constructors h4 h7)⟩
    · rename_i heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj (Sexp.expr.inj heq)
      split at h2 <;> try contradiction
      simp [List.mapM_cons, SmtLib.Syntax.constructor] at h2
    · contradiction
  · rename_i cs _
    obtain ⟨cs', h4, rfl⟩ := Option.map_eq_some_iff.mp h1
    unfold SmtLib.Syntax.datatype at h2
    split at h2
    · rename_i heq
      obtain rfl := Sexp.expr.inj heq
      contradiction
    · rename_i heq
      obtain rfl := Sexp.expr.inj heq
      split at h2 <;> try contradiction
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h2
      obtain ⟨y, h3, ds, h5, rfl⟩ := h2
      exact ⟨(symbol_ok h3).1, rfl, names_constructors (says_constructors h4 h5)⟩
    · contradiction
  · contradiction

theorem names_family : ∀ {ds bodies : List Sexp} {rs : List RawGeneric} {block : List Datatype},
    rawFamily ds bodies = some rs → ((ds.zip bodies).mapM fun
      | (.expr [.atom x, .atom n], body) => do SmtLib.Syntax.datatype x (← numeralValue n) body
      | _ => none) = some block → List.Forall₂ NamesDatatype rs block := by
  intro ds
  induction ds with
  | nil =>
    intro bodies rs block h1 h2
    cases bodies with
    | nil =>
      obtain rfl := Option.some.inj h1
      obtain rfl := Option.some.inj h2
      exact .nil
    | cons => contradiction
  | cons d ds ih =>
    intro bodies rs block h1 h2
    unfold rawFamily at h1
    split at h1
    · contradiction
    · rename_i x k ds' b bodies' heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      obtain ⟨d, h3, h1⟩ := Option.bind_eq_some_iff.mp h1
      split at h1 <;> try contradiction
      obtain ⟨rs, h1', rfl⟩ := Option.map_eq_some_iff.mp h1
      rw [List.zip_cons_cons] at h2
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h2
      obtain ⟨d', ⟨n, -, h4⟩, block, h5, rfl⟩ := h2
      exact .cons (names_body h3 h4) (ih h1' h5)
    · contradiction

/-- What Noesis reads a declaration as. -/
theorem names_block {x : Sexp} {rs : List RawGeneric} {c : Command} (h1 : rawGenerics x = some rs)
    (h2 : SmtLib.Syntax.command x = some c) : ∃ block, c = .declareDatatypes block ∧ List.Forall₂ NamesDatatype rs block := by
  unfold rawGenerics at h1
  split at h1
  · rename_i x b
    obtain ⟨d, h3, rfl⟩ := Option.map_eq_some_iff.mp h1
    simp only [SmtLib.Syntax.command, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h2
    obtain ⟨d', h2, rfl⟩ := h2
    exact ⟨_, rfl, .cons (names_body h3 h2) .nil⟩
  · rename_i ds bodies
    unfold SmtLib.Syntax.command at h2
    split at h2 <;> rename_i heq <;> simp only [Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq] at heq
    all_goals try (simp at heq; done)
    · obtain ⟨-, rfl, rfl, -⟩ := heq
      split at h2
      · obtain ⟨block, h2', rfl⟩ := Option.map_eq_some_iff.mp h2
        exact ⟨block, rfl, names_family h1 h2'⟩
      · contradiction
    · contradiction
  · contradiction

/-! ## The instances -/

/-- `Ts` are the sorts of the instances of the symbol `x`. -/
def SortsOf (is : List Instance) (x : String) (Ts : List SmtType) : Prop :=
  ((is.filter (·.symbol = x)).map (·.sort)).mapM LogosTheories.sort = some Ts

variable {is : List Instance}

theorem SortsOf.mem {x : String} {Ts : List SmtType} (h : SortsOf is x Ts) {i : Instance} (hi : i ∈ is)
    (hs : i.symbol = x) {T : SmtType} (hT : LogosTheories.readSort i.sort = some T) : T ∈ Ts := by
  obtain ⟨T', h1, h2⟩ := (mem_of_mapM h).2 i.sort (List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨hi, by simpa using hs⟩, rfl⟩)
  exact Option.some.inj (hT.symm.trans (sort_read h2)) ▸ h1

theorem SortsOf.get {x : String} {Ts : List SmtType} (h : SortsOf is x Ts) {T : SmtType} (hT : T ∈ Ts) :
    ∃ i ∈ is, i.symbol = x ∧ LogosTheories.readSort i.sort = some T := by
  obtain ⟨s, h1, h2⟩ := (mem_of_mapM h).1 T hT
  obtain ⟨i, h3, rfl⟩ := List.mem_map.mp h1
  obtain ⟨h4, h5⟩ := List.mem_filter.mp h3
  exact ⟨i, h4, by simpa using h5, sort_read h2⟩

/-- The constructor `c`, which is number `j` of the datatype `d`, with its names and the sorts `Ts` of the instances
of `d`. -/
structure Instantiates (is : List Instance) (d : RawGeneric) (c : RawConstructor) (j : Nat) (x : String)
    (Ts : List SmtType) (name : String) (selectors : List String) : Prop where
  constructor : d.2.2[j]? = some c
  symbol : symbolName d.2.1 = some x
  sorts : SortsOf is x Ts
  name : symbolName c.1 = some name
  selectors : (c.2.map (·.1)).mapM symbolName = some selectors

/-- What a constructor means without `as`. It means nothing if the arguments do not say of which instance it is. -/
def Plain (d : RawGeneric) (c : RawConstructor) (j : Nat) (Ts : List SmtType) (i : Item) : Prop :=
  (i = namedItem (instanceTerm Ts) c.2.length j ∧ (d.1 = [] ∨ c.2 ≠ [])) ∨ i = .constructor none c.2.length fun _ _ => none

/-- The names of a block, and what they mean for Noesis. -/
structure InstanceItems (is : List Instance) (rs : List RawGeneric) (new : List (String × Item)) : Prop where
  sorts : ∀ d ∈ rs, ∃ x Ts, symbolName d.2.1 = some x ∧ SortsOf is x Ts
  constructors : ∀ d ∈ rs, ∀ c j, d.2.2[j]? = some c → ∃ x Ts name selectors, Instantiates is d c j x Ts name selectors ∧
    (∃ i, (name, i) ∈ new ∧ Plain d c j Ts i) ∧
    ∀ k s, selectors[k]? = some s → (s, operatorItem (instanceTerm Ts) 1 (.selector j k)) ∈ new
  others : ∀ y i, (y, i) ∈ new → ∃ d ∈ rs, ∃ c j x Ts name selectors, Instantiates is d c j x Ts name selectors ∧
    (y = name ∨ y ∈ selectors ∨
      (∃ k s, selectors[k]? = some s ∧ y = SmtLib.updaterName s ∧ i = operatorItem (instanceTerm Ts) 2 (.updater j k)) ∨
      (∃ u ∈ is, u.symbol = x ∧ ∃ T, LogosTheories.sort u.sort = some T ∧ y = SmtLib.ascribedName name u.name ∧
        i = constructorItem (datatypeTerm T) c.2.length j) ∨
      y = SmtLib.testerName name ∧ i = operatorItem (instanceTerm Ts) 1 (.tester j))

theorem paramNames_map : ∀ vs : List SortedVar, SmtLib.paramNames vs = (vs.map (·.1)).mapM symbolName
  | [] => rfl
  | (x, s) :: vs => by
    rw [List.map_cons, List.mapM_cons, ← paramNames_map vs]
    rfl

/-- A datatype of the block with its instances. -/
structure IsGeneric (is : List Instance) (d : RawGeneric) (e : Datatype × List Instance) : Prop where
  names : NamesDatatype d e.1
  nullary : ∀ c ∈ e.1.constructors, c.fields = [] → c.inferred = true → d.1 = []
  instances : ∃ x, symbolName d.2.1 = some x ∧ e.2 = is.filter (·.symbol = x)

/-- What Noesis has for the constructor number `j` of a datatype with its instances. -/
theorem instance_constructor {d : RawGeneric} {e : Datatype × List Instance} (h : IsGeneric is d e) {Ts : List SmtType}
    (hT : (e.2.map (·.sort)).mapM LogosTheories.sort = some Ts) {c : RawConstructor} {c' : Constructor} {j : Nat}
    (hc : d.2.2[j]? = some c) (hc' : e.1.constructors[j]? = some c') (hn : NamesConstructor c c')
    {items : List (String × Item)} (hi : constructorItems (instanceTerm Ts) ((e.2.map (·.name)).zip Ts) c' j = some items) :
    ∃ x name selectors, Instantiates is d c j x Ts name selectors ∧ (∃ i, (name, i) ∈ items ∧ Plain d c j Ts i) ∧
      (∀ k s, selectors[k]? = some s → (s, operatorItem (instanceTerm Ts) 1 (.selector j k)) ∈ items) ∧
      ∀ y i, (y, i) ∈ items → y = name ∨ y ∈ selectors ∨
        (∃ k s, selectors[k]? = some s ∧ y = SmtLib.updaterName s ∧ i = operatorItem (instanceTerm Ts) 2 (.updater j k)) ∨
        (∃ u ∈ is, u.symbol = x ∧ ∃ T, LogosTheories.sort u.sort = some T ∧ y = SmtLib.ascribedName name u.name ∧
          i = constructorItem (datatypeTerm T) c.2.length j) ∨
        y = SmtLib.testerName name ∧ i = operatorItem (instanceTerm Ts) 1 (.tester j) := by
  obtain ⟨x, hx, he⟩ := h.instances
  have hlen : c'.fields.length = c.2.length := by simpa using congrArg List.length hn.2
  have hempty : c'.fields = [] ↔ c.2 = [] := by rw [← List.length_eq_zero_iff, hlen, List.length_eq_zero_iff]
  simp only [constructorItems, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hi
  obtain ⟨name, hname, ss, hss, rfl⟩ := hi
  rw [paramNames_map, hn.2] at hss
  rw [hn.1] at hname
  refine ⟨x, name, ss, ⟨hc, hx, by unfold SortsOf; rw [← he]; exact hT, hname, hss⟩, ⟨_, .head _, ?_⟩, fun k s hk => ?_, fun y i hy => ?_⟩
  · rw [hlen]
    cases hinf : c'.inferred with
    | false => exact .inr rfl
    | true =>
      refine .inl ⟨rfl, ?_⟩
      by_cases h0 : c.2 = []
      · exact .inl (h.nullary c' (List.mem_of_getElem? hc') (hempty.mpr h0) hinf)
      · exact .inr h0
  · refine .tail _ (List.mem_append_right _ (.tail _ (List.mem_flatMap.mpr ⟨(s, k), ?_, .head _⟩)))
    exact List.mk_mem_zipIdx_iff_getElem?.mpr hk
  · simp only [List.cons_append, List.mem_cons, List.mem_append, Prod.mk.injEq, List.mem_flatMap, List.mem_map] at hy
    rcases hy with ⟨h1, -⟩ | ⟨⟨z, T⟩, hz, h1, h2⟩ | ⟨h1, h2⟩ | ⟨⟨s, k⟩, hs, h1⟩
    · exact .inl h1
    · refine .inr (.inr (.inr (.inl ?_)))
      obtain ⟨m, hm⟩ := List.getElem?_of_mem hz
      obtain ⟨h3, h4⟩ := List.getElem?_zip_eq_some.mp hm
      obtain ⟨u, h5, rfl⟩ := List.getElem?_map .. ▸ h3 |> Option.map_eq_some_iff.mp
      obtain ⟨T', h6, h7⟩ := forall_get (forall_mapM hT) (i := m) (by rw [List.getElem?_map, h5]; rfl)
      obtain rfl := Option.some.inj (h4.symm.trans h6)
      have hu := List.mem_of_getElem? h5
      rw [he] at hu
      obtain ⟨h8, h9⟩ := List.mem_filter.mp hu
      exact ⟨u, h8, by simpa using h9, T, h7, h1.symm, hlen ▸ h2.symm⟩
    · exact .inr (.inr (.inr (.inr ⟨h1, h2⟩)))
    · simp only [List.not_mem_nil, or_false] at h1
      have hs := List.mk_mem_zipIdx_iff_getElem?.mp hs
      rcases h1 with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact .inr (.inl (h1 ▸ List.mem_of_getElem? hs))
      · exact .inr (.inr (.inl ⟨k, s, hs, h1, h2⟩))

theorem items_instances {rs : List RawGeneric} {block : List (Datatype × List Instance)} (h : List.Forall₂ (IsGeneric is) rs block)
    {new : List (String × Item)} (hn : instanceItems block = some new) : InstanceItems is rs new := by
  simp only [instanceItems, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hn
  obtain ⟨itemss, hn, rfl⟩ := hn
  obtain ⟨h1, h2⟩ := mem_of_mapM hn
  refine ⟨fun d hd => ?_, fun d hd c j hc => ?_, fun y i hy => ?_⟩
  · obtain ⟨m, hm⟩ := List.getElem?_of_mem hd
    obtain ⟨e, he, h3⟩ := forall_get h hm
    obtain ⟨items, -, h4⟩ := h2 e (List.mem_of_getElem? he)
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h4
    obtain ⟨Ts, hT, -⟩ := h4
    obtain ⟨x, hx, h5⟩ := h3.instances
    exact ⟨x, Ts, hx, by unfold SortsOf; rw [← h5]; exact hT⟩
  · obtain ⟨m, hm⟩ := List.getElem?_of_mem hd
    obtain ⟨e, he, h3⟩ := forall_get h hm
    obtain ⟨items, hi, h4⟩ := h2 e (List.mem_of_getElem? he)
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h4
    obtain ⟨Ts, hT, css, h4, rfl⟩ := h4
    obtain ⟨c', hc', h5⟩ := forall_get h3.names.2.2 hc
    obtain ⟨cs, h6, h7⟩ := (mem_of_mapM h4).2 (c', j) (List.mk_mem_zipIdx_iff_getElem?.mpr hc')
    obtain ⟨x, name, ss, h8, ⟨i, h9, h10⟩, h11, -⟩ := instance_constructor h3 hT hc hc' h5 h7
    have hin : ∀ z ∈ cs, z ∈ itemss.flatten := fun z hz =>
      List.mem_flatten.mpr ⟨_, hi, List.mem_flatten.mpr ⟨_, h6, hz⟩⟩
    exact ⟨x, Ts, name, ss, h8, ⟨i, hin _ h9, h10⟩, fun k s hk => hin _ (h11 k s hk)⟩
  · obtain ⟨items, h3, h4⟩ := List.mem_flatten.mp hy
    obtain ⟨e, he, h5⟩ := h1 items h3
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h5
    obtain ⟨Ts, hT, css, h5, rfl⟩ := h5
    obtain ⟨cs, h6, h7⟩ := List.mem_flatten.mp h4
    obtain ⟨⟨c', j⟩, hc', h8⟩ := (mem_of_mapM h5).1 cs h6
    have hc' := List.mk_mem_zipIdx_iff_getElem?.mp hc'
    obtain ⟨m, hm⟩ := List.getElem?_of_mem he
    obtain ⟨d, hd, h9⟩ := forall_get (List.Forall₂.flip h) hm
    obtain ⟨c, hc, h10⟩ := forall_get (List.Forall₂.flip h9.names.2.2) hc'
    obtain ⟨x, name, ss, h11, -, -, h12⟩ := instance_constructor h9 hT hc hc' h10 h8
    exact ⟨d, List.mem_of_getElem? hd, c, j, x, Ts, name, ss, h11, h12 y i h7⟩

/-- The sort symbols of a block, with their instances. -/
def families (is : List Instance) (names : List String) : SortScope :=
  names.map fun x => (x, .instances (is.filter (·.symbol = x)))

theorem lookup_families (names : List String) (scope : SortScope) (x : String) : (families is names ++ scope).lookup x =
    if x ∈ names then some (.instances (is.filter (·.symbol = x))) else scope.lookup x := by
  induction names with
  | nil => rfl
  | cons y names ih =>
    rw [families, List.map_cons, List.cons_append, List.lookup_cons]
    by_cases h : x = y
    · subst h
      simp
    · rw [beq_eq_false_iff_ne.mpr h]
      exact ih.trans (by simp [h])

theorem is_generic {scope : SortScope} {rs : List RawGeneric} {block : List Datatype} (h : List.Forall₂ NamesDatatype rs block) :
    ∀ {names : List String}, List.Forall₂ (fun (d : Datatype) x => symbolName d.name = some x) block names →
      List.Forall₂ (IsGeneric is) rs ((block.map (·.markInferred scope)).zip (names.map fun x => is.filter (·.symbol = x))) ∧
        List.Forall₂ (fun (d : RawGeneric) x => symbolName d.2.1 = some x) rs names := by
  induction h with
  | nil => intro names h; cases h; exact ⟨.nil, .nil⟩
  | @cons d d' rs block h1 _ ih =>
    intro names h
    cases h with
    | @cons _ x _ names h2 h3 =>
      obtain ⟨h4, h5⟩ := ih h3
      refine ⟨.cons ⟨⟨h1.1, h1.2.1, ?_⟩, ?_, x, h1.1 ▸ h2, rfl⟩ h4, .cons (h1.1 ▸ h2) h5⟩
      · have := h1.2.2
        unfold SmtLib.Syntax.Datatype.markInferred
        dsimp only
        generalize d'.constructors = cs at this
        generalize d.2.2 = rs at this ⊢
        induction this with
        | nil => exact .nil
        | cons h6 _ ih => exact .cons h6 ih
      · intro c hc h6 h7
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc
        dsimp only at h6 h7
        rw [h6] at h7
        rw [← h1.2.1]
        cases hp : d'.params with
        | nil => rfl
        | cons p ps => rw [hp] at h7; simp at h7

/-- What a declaration of datatypes is, if one of them has parameters. -/
theorem reads_generics {naming : Nat → String → native_String} {real : Bool} {scope : SortScope} {n k : Nat}
    {items : List (String × Item)} {cs : List Command} {p : Problem} {x : Sexp} {rs : List RawGeneric} {c : Command}
    (h1 : rawGenerics x = some rs) (h2 : SmtLib.Syntax.command x = some c) (hg : ∃ d ∈ rs, d.1 ≠ [])
    (h : ReadsFrom is naming real scope n k items (c :: cs) p) :
    ∃ names new, rs.mapM (fun d => symbolName d.2.1) = some names ∧ InstanceItems is rs new ∧ (new.map (·.1)).Nodup ∧
      ReadsFrom is naming real (families is names ++ scope) n k (new.reverse ++ items) cs p := by
  obtain ⟨block, rfl, hs⟩ := names_block h1 h2
  obtain ⟨cs', hcs, hp⟩ := h
  rcases hcs with h | ⟨-, h1, -⟩
  · simp only [readNumerals, expandCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨names, hn, h⟩ := h
    split at h
    · contradiction
    rw [ite_eq_right] at h
    · split at h <;> try contradiction
      simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨rest, hrest, rfl⟩ := h
      simp only [readCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
      obtain ⟨new, hnew, hp⟩ := hp
      split at hp
      · contradiction
      rename_i hd
      rw [not_or, not_not] at hd
      have hfold : new.foldl (fun items i => i :: items) items = new.reverse ++ items := by
        rw [List.foldl_flip_cons_eq_append']
      rw [hfold] at hp
      obtain ⟨h3, h4⟩ := is_generic (is := is) hs (forall_mapM hn)
      exact ⟨names, new, mapM_forall h4, items_instances h3 hnew, hd.2, rest, .inl hrest, hp⟩
    · intro hall
      obtain ⟨d, hd, h3⟩ := hg
      obtain ⟨m, hm⟩ := List.getElem?_of_mem hd
      obtain ⟨d', hd', h4⟩ := forall_get hs hm
      exact h3 (h4.2.1.symm.trans (hall d' (List.mem_of_getElem? hd')))
  · simp [readNumerals, Command.bindsSort] at h1

end Noesis.GenericSyntax
