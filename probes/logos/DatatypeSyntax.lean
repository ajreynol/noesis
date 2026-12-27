import ReaderSyntax

/-!
# What a declaration of datatypes is for Noesis

These lemmas are for datatypes without parameters. They say which names a declaration brings into
scope, and what each means.
-/

namespace Noesis.DatatypeSyntax

set_option autoImplicit false
-- `Dialect` is an instance with no parameters.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

open Smtm SmtEval
open SmtLib (symbolName)
open SmtLib.Syntax (SortExpr SortScope SortedVar Command Constructor Datatype expandCommands readNumerals)
open LogosTheories ReaderSyntax

variable [Dialect]

/-! ## The text -/

/-- A constructor in a file: its name, and its selectors with their sorts. -/
abbrev RawConstructor := String × List (String × Sexp)

/-- A datatype in a file: its name and its constructors. -/
abbrev RawDatatype := String × List RawConstructor

def rawFields : List Sexp → Option (List (String × Sexp))
  | [] => some []
  | .expr [.atom s, y] :: fs => (rawFields fs).map ((s, y) :: ·)
  | _ => none

def rawConstructors : List Sexp → Option (List RawConstructor)
  | [] => some []
  | .expr (.atom c :: fs) :: cs => (rawFields fs).bind fun fs => (rawConstructors cs).map ((c, fs) :: ·)
  | _ => none

def rawBodies : List Sexp → List Sexp → Option (List RawDatatype)
  | [], [] => some []
  | .expr [.atom x, .atom "0"] :: ds, .expr cs :: bodies =>
    (rawConstructors cs).bind fun cs => (rawBodies ds bodies).map ((x, cs) :: ·)
  | _, _ => none

/-- The block that a command declares, if it declares datatypes without parameters. -/
def rawBlock : Sexp → Option (List RawDatatype)
  | .expr [.atom "declare-datatype", .atom x, .expr cs] => (rawConstructors cs).map fun cs => [(x, cs)]
  | .expr [.atom "declare-datatypes", .expr ds, .expr bodies] => rawBodies ds bodies
  | _ => none

/-- `f'` is the selector `f` with its sort. -/
def IsField (scope : SortScope) (f : String × Sexp) (f' : SortedVar) : Prop :=
  f'.1 = f.1 ∧ ∃ s, SmtLib.Syntax.sort f.2 = some s ∧ s.expand scope = some f'.2

def IsConstructor (scope : SortScope) (c : RawConstructor) (c' : Constructor) : Prop :=
  c'.name = c.1 ∧ c'.inferred = true ∧ List.Forall₂ (IsField scope) c.2 c'.fields

def IsDatatype (scope : SortScope) (d : RawDatatype) (d' : Datatype) : Prop :=
  d'.name = d.1 ∧ d'.params = [] ∧ List.Forall₂ (IsConstructor scope) d.2 d'.constructors

theorem forall_mapM {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
    List.Forall₂ (fun x y => f x = some y) xs ys
  | [], ys, h => by
    obtain rfl := Option.some.inj h
    exact .nil
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, h1, ys, h2, rfl⟩ := h
    exact .cons h1 (forall_mapM h2)

theorem mapM_forall {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : List.Forall₂ (fun x y => f x = some y) xs ys) : xs.mapM f = some ys := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => rw [List.mapM_cons, h1, ih]; rfl

/-- What the text says of a field, before the names of sorts are replaced. -/
def SaysField (f : String × Sexp) (f' : SortedVar) : Prop := f'.1 = f.1 ∧ SmtLib.Syntax.sort f.2 = some f'.2

def SaysConstructor (c : RawConstructor) (c' : Constructor) : Prop :=
  c'.name = c.1 ∧ c'.inferred = true ∧ List.Forall₂ SaysField c.2 c'.fields

def SaysDatatype (d : RawDatatype) (d' : Datatype) : Prop :=
  d'.name = d.1 ∧ d'.params = [] ∧ List.Forall₂ SaysConstructor d.2 d'.constructors

theorem says_fields : ∀ {fs : List Sexp} {rs : List (String × Sexp)} {vs : List SortedVar}, rawFields fs = some rs →
    fs.mapM SmtLib.Syntax.sortedVar = some vs → List.Forall₂ SaysField rs vs := by
  intro fs
  induction fs with
  | nil =>
    intro rs vs h1 h2
    obtain rfl := Option.some.inj h1
    obtain rfl := Option.some.inj h2
    exact .nil
  | cons f fs ih =>
    intro rs vs h1 h2
    unfold rawFields at h1
    split at h1
    · contradiction
    · rename_i s y fs' heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      obtain ⟨rs, h1', rfl⟩ := Option.map_eq_some_iff.mp h1
      simp only [List.mapM_cons, SmtLib.Syntax.sortedVar, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h2
      obtain ⟨v, ⟨x, h3, t, h4, rfl⟩, vs, h5, rfl⟩ := h2
      exact .cons ⟨(symbol_ok h3).1, h4⟩ (ih h1' h5)
    · contradiction

theorem says_constructors : ∀ {cs : List Sexp} {rs : List RawConstructor} {ds : List Constructor},
    rawConstructors cs = some rs → cs.mapM SmtLib.Syntax.constructor = some ds → List.Forall₂ SaysConstructor rs ds := by
  intro cs
  induction cs with
  | nil =>
    intro rs ds h1 h2
    obtain rfl := Option.some.inj h1
    obtain rfl := Option.some.inj h2
    exact .nil
  | cons c cs ih =>
    intro rs ds h1 h2
    unfold rawConstructors at h1
    split at h1
    · contradiction
    · rename_i a fs cs' heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      obtain ⟨fs', h3, h1⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨rs, h1', rfl⟩ := Option.map_eq_some_iff.mp h1
      simp only [List.mapM_cons, SmtLib.Syntax.constructor, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h2
      obtain ⟨d, ⟨x, h4, vs, h5, rfl⟩, ds, h6, rfl⟩ := h2
      exact .cons ⟨(symbol_ok h4).1, rfl, says_fields h3 h5⟩ (ih h1' h6)
    · contradiction

theorem says_datatype {x : String} {cs : List Sexp} {rs : List RawConstructor} {d : Datatype}
    (h1 : rawConstructors cs = some rs) (h2 : SmtLib.Syntax.datatype x 0 (.expr cs) = some d) :
    SaysDatatype (x, rs) d := by
  unfold SmtLib.Syntax.datatype at h2
  split at h2
  · rename_i heq
    obtain rfl := Sexp.expr.inj heq
    contradiction
  · rename_i heq
    obtain rfl := Sexp.expr.inj heq
    simp only [ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h2
    obtain ⟨y, h3, ds, h4, rfl⟩ := h2
    exact ⟨(symbol_ok h3).1, rfl, says_constructors h1 h4⟩
  · contradiction

theorem says_bodies : ∀ {ds bodies : List Sexp} {rs : List RawDatatype} {block : List Datatype},
    rawBodies ds bodies = some rs → ((ds.zip bodies).mapM fun
      | (.expr [.atom x, .atom n], body) => do SmtLib.Syntax.datatype x (← SmtLib.numeralValue n) body
      | _ => none) = some block → List.Forall₂ SaysDatatype rs block := by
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
    unfold rawBodies at h1
    split at h1
    · contradiction
    · rename_i x ds' cs bodies' heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      obtain ⟨cs', h3, h1⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨rs, h1', rfl⟩ := Option.map_eq_some_iff.mp h1
      rw [List.zip_cons_cons] at h2
      have hz : SmtLib.numeralValue "0" = some 0 := by decide +kernel
      simp only [List.mapM_cons, hz, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h2
      obtain ⟨d, h4, block, h5, rfl⟩ := h2
      exact .cons (says_datatype h3 h4) (ih h1' h5)
    · contradiction

/-- What Noesis reads a declaration as. -/
theorem says_block {x : Sexp} {rs : List RawDatatype} {c : Command} (h1 : rawBlock x = some rs)
    (h2 : SmtLib.Syntax.command x = some c) : ∃ block, c = .declareDatatypes block ∧ List.Forall₂ SaysDatatype rs block := by
  unfold rawBlock at h1
  split at h1
  · rename_i x cs
    obtain ⟨cs', h3, rfl⟩ := Option.map_eq_some_iff.mp h1
    simp only [SmtLib.Syntax.command, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h2
    obtain ⟨d, h2, rfl⟩ := h2
    refine ⟨_, rfl, .cons (says_datatype h3 ?_) .nil⟩
    split at h2
    · rename_i heq
      obtain rfl := Sexp.expr.inj heq
      contradiction
    · exact h2
  · rename_i ds bodies
    unfold SmtLib.Syntax.command at h2
    split at h2 <;> rename_i heq <;> simp only [Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq] at heq
    all_goals try (simp at heq; done)
    · obtain ⟨-, rfl, rfl, -⟩ := heq
      split at h2
      · obtain ⟨block, h2', rfl⟩ := Option.map_eq_some_iff.mp h2
        exact ⟨block, rfl, says_bodies h1 h2'⟩
      · contradiction
    · contradiction
  · contradiction

/-! ## The names of sorts -/

/-- The sort names of a block, where the sort of `x` is `sort x`. -/
def defines (names : List String) (sort : String → SortExpr) : SortScope := names.map fun x => (x, .defined [] (sort x))

theorem expands_datatypes {scope : SortScope} {rs : List RawDatatype} {block block' : List Datatype}
    (h1 : List.Forall₂ SaysDatatype rs block) (h2 : SmtLib.Syntax.expandDatatypes scope block = some block') :
    List.Forall₂ (IsDatatype scope) rs block' := by
  have fields : ∀ {fs : List (String × Sexp)} {vs vs' : List SortedVar}, List.Forall₂ SaysField fs vs →
      SmtLib.Syntax.expandVars scope vs = some vs' → List.Forall₂ (IsField scope) fs vs' := by
    intro fs vs vs' h1
    induction h1 generalizing vs' with
    | nil => intro h2; obtain rfl := Option.some.inj h2; exact .nil
    | cons h3 _ ih =>
      intro h2
      simp only [SmtLib.Syntax.expandVars, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h2
      obtain ⟨_, ⟨s, h4, rfl⟩, vs', h5, rfl⟩ := h2
      exact .cons ⟨h3.1, _, h3.2, h4⟩ (ih h5)
  have constructors : ∀ {cs : List RawConstructor} {ds ds' : List Constructor}, List.Forall₂ SaysConstructor cs ds →
      (ds.mapM fun c => do return { c with fields := ← SmtLib.Syntax.expandVars scope c.fields }) = some ds' →
        List.Forall₂ (IsConstructor scope) cs ds' := by
    intro cs ds ds' h1
    induction h1 generalizing ds' with
    | nil => intro h2; obtain rfl := Option.some.inj h2; exact .nil
    | cons h3 _ ih =>
      intro h2
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h2
      obtain ⟨_, ⟨vs, h4, rfl⟩, ds', h5, rfl⟩ := h2
      exact .cons ⟨h3.1, h3.2.1, fields h3.2.2 h4⟩ (ih h5)
  induction h1 generalizing block' with
  | nil => obtain rfl := Option.some.inj h2; exact .nil
  | cons h3 _ ih =>
    simp only [SmtLib.Syntax.expandDatatypes, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h2
    obtain ⟨_, ⟨ds, h4, rfl⟩, block', h5, rfl⟩ := h2
    exact .cons ⟨h3.1, h3.2.1, constructors h3.2.2 h4⟩ (ih h5)

theorem names_same {rs : List RawDatatype} {block : List Datatype} (h : List.Forall₂ SaysDatatype rs block) :
    ∀ {names : List String}, List.Forall₂ (fun d x => symbolName d.name = some x) block names →
      List.Forall₂ (fun d x => symbolName d.1 = some x) rs names := by
  induction h with
  | nil => intro names h; cases h; exact .nil
  | cons h1 _ ih =>
    intro names h
    cases h with
    | cons h2 h3 => exact .cons (h1.1 ▸ h2) (ih h3)

/-- What a declaration of datatypes is. -/
theorem reads_datatypes {is : List SmtLib.Syntax.Instance} {naming : Nat → String → native_String} {real : Bool} {scope : SortScope} {n k : Nat}
    {items : List (String × Item)} {cs : List Command} {p : Problem} {x : Sexp} {rs : List RawDatatype} {c : Command}
    (h1 : rawBlock x = some rs) (h2 : SmtLib.Syntax.command x = some c)
    (h : ReadsFrom is naming real scope n k items (c :: cs) p) :
    ∃ names block sorts new, rs.mapM (fun d => symbolName d.1) = some names ∧
      List.Forall₂ (IsDatatype (defines names .member ++ scope)) rs block ∧
      SmtLib.Syntax.blockSorts block = some sorts ∧ datatypeItems block = some new ∧ (new.map (·.1)).Nodup ∧
      ReadsFrom is naming real (defines names (.datatype · sorts) ++ scope) n k (new.reverse ++ items) cs p := by
  obtain ⟨block, rfl, hs⟩ := says_block h1 h2
  obtain ⟨cs', hcs, hp⟩ := h
  rcases hcs with h | ⟨-, h1, -⟩
  · simp only [readNumerals, expandCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨names, hn, h⟩ := h
    split at h
    · contradiction
    have hparams : ∀ d ∈ block, d.params = [] := by
      clear hn h h1 h2
      induction hs with
      | nil => exact fun _ h => absurd h (by simp)
      | cons h3 _ ih =>
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact h3.2.1
        · exact ih d hd
    rw [ite_eq_left hparams] at h
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨block', hb, sorts, hsorts, rest, hrest, rfl⟩ := h
    simp only [readCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
    obtain ⟨new, hnew, hp⟩ := hp
    split at hp
    · contradiction
    rename_i hd
    rw [not_or, not_not] at hd
    have hfold : new.foldl (fun items i => i :: items) items = new.reverse ++ items := by
      rw [List.foldl_flip_cons_eq_append']
    rw [hfold] at hp
    refine ⟨names, block', sorts, new, ?_, expands_datatypes hs hb, hsorts, hnew, hd.2, rest, .inl hrest, hp⟩
    exact mapM_forall (names_same hs (forall_mapM hn))
  · simp [readNumerals, Command.bindsSort] at h1

/-! ## The names that a declaration brings into scope -/

theorem mem_of_mapM {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
    (∀ y ∈ ys, ∃ x ∈ xs, f x = some y) ∧ ∀ x ∈ xs, ∃ y ∈ ys, f x = some y
  | [], ys, h => by
    obtain rfl := Option.some.inj h
    exact ⟨fun _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, h1, ys, h2, rfl⟩ := h
    obtain ⟨h3, h4⟩ := mem_of_mapM h2
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨x, .head _, h1⟩
      · obtain ⟨w, hw, h5⟩ := h3 z hz
        exact ⟨w, .tail _ hw, h5⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨y, .head _, h1⟩
      · obtain ⟨w, hw, h5⟩ := h4 z hz
        exact ⟨w, .tail _ hw, h5⟩

/-- The constructor `c`, which is number `j` of the datatype `d`, with its names and the sort `T` of `d`. -/
structure Declares (sorts : List (String × List (List SortExpr))) (d : Datatype) (c : Constructor) (j : Nat)
    (T : SmtType) (name : String) (selectors : List String) : Prop where
  constructor : d.constructors[j]? = some c
  sort : ∃ x, symbolName d.name = some x ∧ LogosTheories.sort (.datatype x sorts) = some T
  name : symbolName c.name = some name
  selectors : SmtLib.paramNames c.fields = some selectors

/-- What each constructor and selector of a block means, and which other names there are. -/
theorem items_datatypes {block : List Datatype} {sorts : List (String × List (List SortExpr))}
    {new : List (String × Item)} (hs : SmtLib.Syntax.blockSorts block = some sorts) (h : datatypeItems block = some new) :
    (∀ d ∈ block, ∃ x T, symbolName d.name = some x ∧ LogosTheories.sort (.datatype x sorts) = some T) ∧
    (∀ d ∈ block, ∀ c j, d.constructors[j]? = some c → c.inferred = true → ∃ T name selectors,
      Declares sorts d c j T name selectors ∧
      (name, namedItem (datatypeTerm T) c.fields.length j) ∈ new ∧
      (∀ k s, selectors[k]? = some s → (s, operatorItem (datatypeTerm T) 1 (.selector j k)) ∈ new) ∧
      (SmtLib.testerName name, operatorItem (datatypeTerm T) 1 (.tester j)) ∈ new) ∧
    ∀ y i, (y, i) ∈ new → ∃ d ∈ block, ∃ c j T name selectors, Declares sorts d c j T name selectors ∧
      (y = name ∨ y ∈ selectors ∨
        (∃ k s, selectors[k]? = some s ∧ y = SmtLib.updaterName s ∧ i = operatorItem (datatypeTerm T) 2 (.updater j k)) ∨
        (∃ z, y = SmtLib.ascribedName name z ∧ i = constructorItem (datatypeTerm T) c.fields.length j) ∨
        y = SmtLib.testerName name ∧ i = operatorItem (datatypeTerm T) 1 (.tester j)) := by
  simp only [datatypeItems, hs, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨itemss, h, rfl⟩ := h
  obtain ⟨h1, h2⟩ := mem_of_mapM h
  refine ⟨fun d hd => ?_, fun d hd c j hc hi => ?_, fun y i hy => ?_⟩
  · obtain ⟨items, h3, h4⟩ := h2 d hd
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h4
    obtain ⟨x, hx, T, hT, -⟩ := h4
    exact ⟨x, T, hx, hT⟩
  · obtain ⟨items, h3, h4⟩ := h2 d hd
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h4
    obtain ⟨x, hx, T, hT, css, h4, rfl⟩ := h4
    obtain ⟨is, h5, h6⟩ := (mem_of_mapM h4).2 (c, j) (List.mk_mem_zipIdx_iff_getElem?.mpr hc)
    simp only [constructorItems, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h6
    obtain ⟨name, hname, ss, hss, rfl⟩ := h6
    refine ⟨T, name, ss, ⟨hc, ⟨x, hx, hT⟩, hname, hss⟩, ?_, fun k s hk => ?_, ?_⟩
    · refine List.mem_flatten.mpr ⟨_, h3, List.mem_flatten.mpr ⟨_, h5, ?_⟩⟩
      rw [hi]
      exact .head _
    · refine List.mem_flatten.mpr ⟨_, h3, List.mem_flatten.mpr ⟨_, h5, ?_⟩⟩
      refine .tail _ (List.mem_append_right _ (.tail _ (List.mem_flatMap.mpr ⟨(s, k), ?_, .head _⟩)))
      exact List.mk_mem_zipIdx_iff_getElem?.mpr hk
    · exact List.mem_flatten.mpr ⟨_, h3, List.mem_flatten.mpr ⟨_, h5, .tail _ (List.mem_append_right _ (.head _))⟩⟩
  · obtain ⟨items, h3, h4⟩ := List.mem_flatten.mp hy
    obtain ⟨d, hd, h5⟩ := h1 items h3
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h5
    obtain ⟨x, hx, T, hT, css, h5, rfl⟩ := h5
    obtain ⟨is, h6, h7⟩ := List.mem_flatten.mp h4
    obtain ⟨⟨c, j⟩, hc, h8⟩ := (mem_of_mapM h5).1 is h6
    simp only [constructorItems, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h8
    obtain ⟨name, hname, ss, hss, rfl⟩ := h8
    refine ⟨d, hd, c, j, T, name, ss, ⟨List.mk_mem_zipIdx_iff_getElem?.mp hc, ⟨x, hx, hT⟩, hname, hss⟩, ?_⟩
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq,
      List.mem_flatMap] at h7
    rcases h7 with ⟨h7, -⟩ | ⟨h7, h8⟩ | ⟨h7, h8⟩ | ⟨⟨s, k⟩, hs, h7⟩
    · exact .inl h7
    · exact .inr (.inr (.inr (.inl ⟨x, h7, h8⟩)))
    · exact .inr (.inr (.inr (.inr ⟨h7, h8⟩)))
    · simp only [List.not_mem_nil, or_false] at h7
      have hs := List.mk_mem_zipIdx_iff_getElem?.mp hs
      rcases h7 with ⟨h7, -⟩ | ⟨h7, h8⟩
      · exact .inr (.inl (h7 ▸ List.mem_of_getElem? hs))
      · exact .inr (.inr (.inl ⟨k, s, hs, h7, h8⟩))

/-- A name that is declared once has its item. -/
theorem lookup_mem {γ : Type} {x : String} {c : γ} : ∀ {cs : List (String × γ)}, (cs.map (·.1)).Nodup → (x, c) ∈ cs →
    cs.lookup x = some c
  | d :: cs, hd, h => by
    rw [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.mp h with rfl | h
    · rw [List.lookup_cons, beq_self_eq_true]
    · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr]
      · exact lookup_mem hd.2 h
      · rintro rfl
        exact hd.1 (List.mem_map.mpr ⟨_, h, rfl⟩)

theorem mem_lookup {γ : Type} {x : String} {c : γ} : ∀ {cs : List (String × γ)}, cs.lookup x = some c → (x, c) ∈ cs
  | d :: cs, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i he
      obtain rfl := Option.some.inj h
      obtain rfl := eq_of_beq he
      exact .head _
    · exact .tail _ (mem_lookup h)

theorem lookup_mem_reverse {γ : Type} {x : String} {c : γ} {cs : List (String × γ)} (h : (cs.map (·.1)).Nodup)
    (hm : (x, c) ∈ cs) : cs.reverse.lookup x = some c :=
  lookup_mem (by rw [List.map_reverse]; exact List.nodup_reverse.mpr h) (List.mem_reverse.mpr hm)

theorem lookup_none {γ : Type} {x : String} {cs : List (String × γ)} (h : x ∉ cs.map (·.1)) : cs.lookup x = none := by
  cases hl : cs.lookup x with
  | none => rfl
  | some c => exact absurd (List.mem_map.mpr ⟨_, mem_lookup hl, rfl⟩) h

theorem lookup_append {γ : Type} {x : String} : ∀ {cs ds : List (String × γ)},
    (cs ++ ds).lookup x = (cs.lookup x).or (ds.lookup x)
  | [], ds => by simp
  | c :: cs, ds => by
    rw [List.cons_append, List.lookup_cons, List.lookup_cons, lookup_append]
    split <;> rfl

/-! ## The sorts of the fields -/

/-- The sorts of a block's fields. -/
theorem read_block {block : List (String × List (List SortExpr))} {rows : List (native_String × SmtDatatype)}
    (h : readSort.readBlock block = some rows) : ∃ Tsss : List (List (List SmtType)),
      List.Forall₂ (fun d Tss => List.Forall₂ (List.Forall₂ fun s T => readSort s = some T) d.2 Tss) block Tsss ∧
      rows = (block.zip Tsss).map fun d => (datatypeName d.1.1,
        d.2.foldr (fun Ts r => .sum (Ts.foldr .cons .unit) r) .null) := by
  have sorts : ∀ {ss : List SortExpr} {Ts : List SmtType}, readSort.readSorts ss = some Ts →
      List.Forall₂ (fun s T => readSort s = some T) ss Ts := by
    intro ss
    induction ss with
    | nil => intro Ts h; obtain rfl := Option.some.inj h; exact .nil
    | cons s ss ih =>
      intro Ts h
      simp only [readSort.readSorts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨T, h1, Ts, h2, rfl⟩ := h
      exact .cons h1 (ih h2)
  have constructors : ∀ {cs : List (List SortExpr)} {D : SmtDatatype}, readSort.readConstructors cs = some D →
      ∃ Tss, List.Forall₂ (List.Forall₂ fun s T => readSort s = some T) cs Tss ∧
        D = Tss.foldr (fun Ts r => .sum (Ts.foldr .cons .unit) r) .null := by
    intro cs
    induction cs with
    | nil => intro D h; obtain rfl := Option.some.inj h; exact ⟨[], .nil, rfl⟩
    | cons c cs ih =>
      intro D h
      simp only [readSort.readConstructors, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨Ts, h1, D', h2, rfl⟩ := h
      obtain ⟨Tss, h3, rfl⟩ := ih h2
      exact ⟨Ts :: Tss, .cons (sorts h1) h3, rfl⟩
  induction block generalizing rows with
  | nil => obtain rfl := Option.some.inj h; exact ⟨[], .nil, rfl⟩
  | cons d block ih =>
    obtain ⟨x, cs⟩ := d
    simp only [readSort.readBlock, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨D, h1, rows, h2, rfl⟩ := h
    obtain ⟨Tss, h3, rfl⟩ := constructors h1
    obtain ⟨Tsss, h4, rfl⟩ := ih h2
    exact ⟨Tss :: Tsss, .cons h3 h4, rfl⟩

theorem forall_get {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) {i : Nat}
    {x : α} (hx : xs[i]? = some x) : ∃ y, ys[i]? = some y ∧ R x y := by
  induction h generalizing i with
  | nil => simp at hx
  | cons h1 _ ih =>
    cases i with
    | zero => obtain rfl := Option.some.inj hx; exact ⟨_, rfl, h1⟩
    | succ i => exact ih hx

theorem forall_trans {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} {Q : α → γ → Prop}
    (hq : ∀ x y z, R x y → S y z → Q x z) {xs : List α} {ys : List β} {zs : List γ} (h1 : List.Forall₂ R xs ys)
    (h2 : List.Forall₂ S ys zs) : List.Forall₂ Q xs zs := by
  induction h1 generalizing zs with
  | nil => cases h2; exact .nil
  | cons h3 _ ih =>
    cases h2 with
    | cons h4 h5 => exact .cons (hq _ _ _ h3 h4) (ih h5)

/-- Noesis reads the sort `T` for the field `f`. -/
def FieldReads (scope : SortScope) (f : String × Sexp) (T : SmtType) : Prop :=
  ∃ s s', SmtLib.Syntax.sort f.2 = some s ∧ s.expand scope = some s' ∧ readSort s' = some T

theorem block_fields {scope : SortScope} {rs : List RawDatatype} {block : List Datatype}
    {sorts : List (String × List (List SortExpr))} {Tsss : List (List (List SmtType))}
    (h1 : List.Forall₂ (IsDatatype scope) rs block) (h2 : SmtLib.Syntax.blockSorts block = some sorts)
    (h3 : List.Forall₂ (fun d Tss => List.Forall₂ (List.Forall₂ fun s T => readSort s = some T) d.2 Tss) sorts Tsss) :
    List.Forall₂ (fun d Tss => List.Forall₂ (fun (c : RawConstructor) Ts => List.Forall₂ (FieldReads scope) c.2 Ts) d.2 Tss) rs Tsss ∧
      List.Forall₂ (fun d s => symbolName d.1 = some s.1) rs sorts := by
  have h2 := forall_mapM h2
  have h4 : List.Forall₂ (fun (d : RawDatatype) (s : String × List (List SortExpr)) => symbolName d.1 = some s.1 ∧
      List.Forall₂ (fun (c : RawConstructor) ss => List.Forall₂ (fun f s' => ∃ s, SmtLib.Syntax.sort f.2 = some s ∧
        s.expand scope = some s') c.2 ss) d.2 s.2) rs sorts := by
    refine forall_trans (fun d d' s hd hs => ?_) h1 h2
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hs
    obtain ⟨x, hx, rfl⟩ := hs
    refine ⟨hd.1 ▸ hx, List.forall₂_map_right_iff.mpr (hd.2.2.imp fun c c' hc => ?_)⟩
    exact List.forall₂_map_right_iff.mpr (hc.2.2.imp fun f f' hf => hf.2)
  refine ⟨forall_trans (fun d s Tss hd hs => ?_) h4 h3, h4.imp fun _ _ h => h.1⟩
  refine forall_trans (fun c ss Ts hc hs => ?_) hd.2 hs
  refine forall_trans (fun f s' T hf hs => ?_) hc hs
  obtain ⟨s, h5, h6⟩ := hf
  exact ⟨s, s', h5, h6, hs⟩

/-- The sort of a datatype. -/
theorem read_datatype {x : String} {sorts : List (String × List (List SortExpr))} {T : SmtType}
    (h : readSort (.datatype x sorts) = some T) : ∃ rows, readSort.readBlock sorts = some rows ∧
      T = .Datatype (datatypeName x) ((BlockOrder.order rows).foldr (fun d => .cons d.1 d.2) .nil) := by
  unfold readSort at h
  split at h
  · contradiction
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨rows, h1, rfl⟩ := h
    exact ⟨rows, h1, rfl⟩

/-! ## Terms -/

theorem castTerm_self (T : SmtType) (t : SmtTerm) : castTerm T T t = t := by
  unfold castTerm toRealTerm
  split
  · rename_i h; subst h; rfl
  · rfl

/-- Arguments that have the sorts of the fields are not cast. -/
theorem castAll_self : ∀ {Fs : List SmtType} {ts : List SmtTerm}, ts.length = Fs.length → castAll Fs Fs ts = ts
  | [], [], _ => rfl
  | F :: Fs, t :: ts, h => by rw [castAll, castAll_self (by simpa using h), castTerm_self]

theorem datatype_builds (T : SmtType) (o : SmtLib.DatatypeOp) (M : SmtModel) : ∃ m, Builds M m (datatypeTerm T o) :=
  ⟨_, datatype_agrees M T o⟩

end Noesis.DatatypeSyntax
