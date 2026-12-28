import ReaderSyntax
import TelosCommandTables
import TelosProofs.Core.Node.CheckedTypeSound

/-!
# The list of instances and Telos's tables

If a text has sorts that take sorts, then Noesis reads it with a list of what they make of others
(`SmtLib.Syntax.Instance`). Telos makes such sorts as it reads the text. Here we say when the list fits the
tables that Telos has at the end (`Fit`). As the tables only grow, the list then has every sort that Telos made
on the way, and nothing need be proved of how Telos makes them: `readProblem` checks the list.
-/

namespace Noesis.TelosInstances

set_option autoImplicit false

open Smtm SmtEval Eo
open ReaderSyntax
open LogosTheories (readSort)
open SmtLib.Syntax (Instance)
open Telos (Node TypeNode)
open Telos.Frontend (unquote)
open Telos.Frontend.Elab (State canon)

/-- At the end of a text, `T` is what the sort symbol with Telos's spelling `a` makes of the sorts `As`. With
none, it can also be what a `declare-sort` declares. -/
inductive Made (f : State) (a : String) : List TypeNode → TypeNode → Prop
  | datatype {t k : Nat} {As : List TypeNode} {T : TypeNode} {tpl : Telos.Frontend.Elab.Template}
      {m : Telos.Frontend.Elab.Member} (h : f.instances[(t, k, As)]? = some T) (ht : f.templates[t]? = some tpl)
      (hm : tpl.members[k]? = some m) (ha : canon m.name = a) : Made f a As T
  | applied {id : Nat} {As : List TypeNode} {T : TypeNode} {d : String × List TypeNode}
      (h : f.sortInsts[(id, As)]? = some T) (hd : f.sorts[id - 1]? = some d) (ha : canon d.1 = a) : Made f a As T
  | declared {j n : Nat} {x : String} (h : f.declaredSorts[j]? = some (x, n)) (ha : canon x = a) :
      Made f a [] (.sort n)

/-- A declared sort, or a datatype with a name that Logos does not keep for tuples. -/
def Proper : TypeNode → Prop
  | .sort _ => True
  | .datatype s _ => __eo_to_smt_reserved_datatype_name (native_string_lit s) = false
  | _ => False

instance (T : TypeNode) : Decidable (Proper T) := by unfold Proper; split <;> infer_instance

/-- The constructor `i` of `T`, or its selector `j` for `j + 1`. -/
def operator (T : TypeNode) (i : Nat) : Nat → Telos.Const
  | 0 => .dtCons T i
  | j + 1 => .dtSel T i j

/-- The instances `is` are what Telos has made by the end. -/
structure Fit (is : List Instance) (f : State) : Prop where
  listed : ∀ a As T, Made f a As T → (Proper T ∧ T.valid = true) ∧ ∃ i ∈ is, Name i.symbol ∧ a = canon (unquote ("|" ++ i.symbol ++ "|")) ∧
    i.args.mapM readSort = some (As.map TypeNode.asTy) ∧ readSort i.sort = some T.asTy
  reads : ∀ i ∈ is, (∃ Us, i.args.mapM readSort = some Us) ∧ ∃ U, readSort i.sort = some U
  datatypes : ∀ (k : Nat × Nat × List TypeNode) T, f.instances[k]? = some T → ∃ s ds, T = .datatype s ds
  /-- One symbol makes one sort of the same sorts. -/
  once : ∀ i ∈ is, ∀ j ∈ is, i.symbol = j.symbol → i.args.mapM readSort = j.args.mapM readSort → i = j
  operators : ∀ s i j n, f.dtOps[(s, i, j)]? = some n → ∃ ds, n = Node.const (operator (.datatype s ds) i j) ∧
    ∃ u ∈ is, readSort u.sort = some (TypeNode.datatype s ds).asTy
  /-- The instances have different names. -/
  names : ∀ i ∈ is, ∀ j ∈ is, ∀ x d d', readSort i.sort = some (.Datatype x d) → readSort j.sort = some (.Datatype x d') →
    d = d'

/-! ## Checking it -/

/-- `T.asTy`, but it can be computed. -/
def smtSort (T : TypeNode) : Option SmtType := if T.valid then some (__eo_to_smt_type T.toEo) else none

theorem smtSort_valid {T : TypeNode} {U : SmtType} (h : smtSort T = some U) : T.valid = true := by
  unfold smtSort at h
  split at h
  · assumption
  · contradiction

theorem smtSort_eq {T : TypeNode} {U : SmtType} (h : smtSort T = some U) : T.asTy = U := by
  unfold smtSort at h
  split at h
  · rw [← (TypeNode.valid_sound T ‹_›).translation]
    exact Option.some.inj h
  · contradiction

theorem smtSorts_eq : ∀ {As : List TypeNode} {Us : List SmtType}, As.mapM smtSort = some Us → As.map TypeNode.asTy = Us
  | [], Us, h => by simpa using h
  | A :: As, Us, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨U, h1, Us', h2, rfl⟩ := h
    rw [List.map_cons, smtSort_eq h1, smtSorts_eq h2]

/-- An instance, with its sorts read. -/
structure Entry where
  symbol : String
  args : List SmtType
  sort : SmtType

def entry (i : Instance) : Option Entry := do
  return ⟨i.symbol, ← i.args.mapM readSort, ← readSort i.sort⟩

/-- Whether `is` has what the symbol `a` makes of `As`. -/
def has (es : List Entry) (a : String) (As : List TypeNode) (T : TypeNode) : Bool :=
  decide (Proper T) && match As.mapM smtSort, smtSort T with
    | some Us, some U => es.any fun e => decide (Name e.symbol) && a == canon (unquote ("|" ++ e.symbol ++ "|")) &&
        e.args = Us && e.sort = U
    | _, _ => false

/-- Whether `n` is the operator that Telos keeps as `(s, i, j)`. -/
def keeps (es : List Entry) (s : String) (i j : Nat) (n : Node) : Bool :=
  let sorted (ds : Telos.DtDecl) : Bool := match smtSort (.datatype s ds) with
    | some U => es.any (·.sort = U)
    | none => false
  match j, n with
  | 0, .const (.dtCons (.datatype s' ds) i') => s' == s && i' == i && sorted ds
  | j + 1, .const (.dtSel (.datatype s' ds) i' j') => s' == s && i' == i && j' == j && sorted ds
  | _, _ => false

/-- Whether two sorts are datatypes with one name. -/
def clash : SmtType → SmtType → Bool
  | .Datatype x d, .Datatype y d' => x = y && d ≠ d'
  | _, _ => false

/-- Whether the instances `is` are what Telos has made by the end. -/
def fits (is : List Instance) (f : State) : Bool :=
  match is.mapM entry with
  | none => false
  | some es =>
    f.instances.toList.all (fun ((t, k, As), T) => match (f.templates[t]?).bind (·.members[k]?) with
      | some m => has es (canon m.name) As T
      | none => true) &&
    f.instances.toList.all (fun (_, T) => T matches .datatype ..) &&
    f.sortInsts.toList.all (fun ((id, As), T) => match f.sorts[id - 1]? with
      | some d => has es (canon d.1) As T
      | none => true) &&
    f.declaredSorts.toList.all (fun (x, n) => has es (canon x) [] (.sort n)) &&
    decide (is.map fun i => (i.symbol, i.args.mapM readSort)).Nodup &&
    f.dtOps.toList.all (fun ((s, i, j), n) => keeps es s i j n) &&
    es.all fun e => es.all fun e' => !clash e.sort e'.sort

theorem entries_mem : ∀ {is : List Instance} {es : List Entry}, is.mapM entry = some es →
    (∀ e ∈ es, ∃ i ∈ is, entry i = some e) ∧ ∀ i ∈ is, ∃ e ∈ es, entry i = some e
  | [], es, h => by
    obtain rfl : es = [] := by simpa using h
    exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  | i :: is, es, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨e, h1, es', h2, rfl⟩ := h
    obtain ⟨h3, h4⟩ := entries_mem h2
    refine ⟨fun e' he => ?_, fun i' hi => ?_⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact ⟨i, .head _, h1⟩
      · obtain ⟨i', h5, h6⟩ := h3 e' he
        exact ⟨i', .tail _ h5, h6⟩
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact ⟨e, .head _, h1⟩
      · obtain ⟨e', h5, h6⟩ := h4 i' hi
        exact ⟨e', .tail _ h5, h6⟩

theorem entry_reads {i : Instance} {e : Entry} (h : entry i = some e) :
    i.symbol = e.symbol ∧ i.args.mapM readSort = some e.args ∧ readSort i.sort = some e.sort := by
  simp only [entry, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨Us, h1, U, h2, rfl⟩ := h
  exact ⟨rfl, h1, h2⟩

theorem has_ok {is : List Instance} {es : List Entry} (he : is.mapM entry = some es) {a : String} {As : List TypeNode}
    {T : TypeNode} (h : has es a As T = true) : (Proper T ∧ T.valid = true) ∧ ∃ i ∈ is, Name i.symbol ∧
      a = canon (unquote ("|" ++ i.symbol ++ "|")) ∧ i.args.mapM readSort = some (As.map TypeNode.asTy) ∧
      readSort i.sort = some T.asTy := by
  unfold has at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h⟩ := h
  split at h <;> try contradiction
  rename_i Us U h2 h3
  obtain ⟨e, h4, h5⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h5
  obtain ⟨⟨⟨h6, h7⟩, h8⟩, h9⟩ := h5
  obtain ⟨i, h10, h11⟩ := (entries_mem he).1 e h4
  obtain ⟨h12, h13, h14⟩ := entry_reads h11
  rw [smtSort_eq h3, smtSorts_eq h2, ← h9, ← h8]
  exact ⟨⟨h1, smtSort_valid h3⟩, i, h10, h12 ▸ h6, h12 ▸ h7, h13, h14⟩

theorem keeps_ok {is : List Instance} {es : List Entry} (he : is.mapM entry = some es) {s : String} {i j : Nat} {n : Node}
    (h : keeps es s i j n = true) : ∃ ds, n = .const (operator (.datatype s ds) i j) ∧
      ∃ u ∈ is, readSort u.sort = some (TypeNode.datatype s ds).asTy := by
  have sorted : ∀ {ds}, (match smtSort (.datatype s ds) with
      | some U => es.any (·.sort = U)
      | none => false) = true → ∃ u ∈ is, readSort u.sort = some (TypeNode.datatype s ds).asTy := by
    intro ds h
    split at h <;> try contradiction
    rename_i U h1
    obtain ⟨e, h2, h3⟩ := List.any_eq_true.mp h
    obtain ⟨u, h4, h5⟩ := (entries_mem he).1 e h2
    rw [smtSort_eq h1, ← of_decide_eq_true h3]
    exact ⟨u, h4, (entry_reads h5).2.2⟩
  unfold keeps at h
  dsimp only at h
  split at h <;> try contradiction
  all_goals
    simp only [Bool.and_eq_true, beq_iff_eq] at h
  · obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    exact ⟨_, rfl, sorted h⟩
  · obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h
    exact ⟨_, rfl, sorted h⟩

theorem fits_ok {is : List Instance} {f : State} (h : fits is f = true) : Fit is f := by
  unfold fits at h
  split at h <;> try contradiction
  rename_i es he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h2, h0⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨fun a As T hm => ?_, fun i hi => ?_, fun k T hT => ?_, fun i hi j hj h8 h9 => ?_, fun s i j n hn => ?_, fun i hi j hj x d d' h8 h9 => ?_⟩
  · cases hm with
    | datatype hT ht hk ha =>
      have := List.all_eq_true.mp h2 _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hT)
      dsimp only at this
      rw [ht, Option.bind_some, hk] at this
      subst ha
      exact has_ok he this
    | applied hT hd ha =>
      have := List.all_eq_true.mp h3 _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hT)
      dsimp only at this
      rw [hd] at this
      subst ha
      exact has_ok he this
    | declared hj ha =>
      have := List.all_eq_true.mp h4 _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hj))
      dsimp only at this
      subst ha
      exact has_ok he this
  · obtain ⟨e, -, h8⟩ := (entries_mem he).2 i hi
    exact ⟨⟨_, (entry_reads h8).2.1⟩, _, (entry_reads h8).2.2⟩
  · have := List.all_eq_true.mp h0 _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hT)
    dsimp only at this
    split at this <;> first | contradiction | exact ⟨_, _, rfl⟩
  · exact List.inj_on_of_nodup_map h5 hi hj (by rw [h8, h9])
  · exact keeps_ok he (List.all_eq_true.mp h6 _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hn))
  · obtain ⟨e, h10, h11⟩ := (entries_mem he).2 i hi
    obtain ⟨e', h12, h13⟩ := (entries_mem he).2 j hj
    have := List.all_eq_true.mp (List.all_eq_true.mp h7 e h10) e' h12
    rw [Option.some.inj ((entry_reads h11).2.2.symm.trans h8), Option.some.inj ((entry_reads h13).2.2.symm.trans h9)] at this
    simpa [clash] using this

end Noesis.TelosInstances
