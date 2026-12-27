import TelosAtoms
import GenericSyntax

/-!
# The constructors and selectors of datatypes with parameters

Telos works out which instance is meant from the arguments, or from the sort in `(as C S)`. Nothing is proved of how
it does so. The instance is in its table, so it is one of the list, and the operator that it makes is one of an
instance of the list too. If the term has a type, then this is the instance that Noesis finds.
-/

namespace Noesis.TelosTables

set_option autoImplicit false

open Telos (Node TypeNode)
open Telos.Frontend.Elab

variable {R : State → State → Prop} [Steps R]

theorem quiet_readSort (upto : Nat) (l : Scope) (s : Telos.Sexp) : Quiet (readSort upto l s) :=
  (quiet_nested maxNesting).1 _ _ _

theorem holds_matchApp (hr : ∀ upto l s, Holds R (readSort upto l s)) (t : Nat) (params : List String) {xs : List Telos.Sexp}
    (h : ∀ x ∈ xs, ∀ σ A, Holds R (matchSort t params σ x A)) (σ : Array (Option TypeNode)) (A : TypeNode) :
    Holds R (matchSort t params σ (.expr xs) A) := by
  unfold matchSort
  refine holds_get.bind fun s => ?_
  split
  · dsimp only
    split
    · rename_i he
      cases he
    · rename_i f as he
      obtain rfl := Telos.Sexp.expr.inj he
      keeps [h _ (List.mem_cons_of_mem _ (by exact Subtype.property _)) _ _, hr _ _ _]
    · keeps [hr _ _ _]
  · exact holds_throw _

theorem holds_matchAtom (hr : ∀ upto l s, Holds R (readSort upto l s)) (t : Nat) (params : List String) (a : String)
    (σ : Array (Option TypeNode)) (A : TypeNode) : Holds R (matchSort t params σ (.atom a) A) := by
  rw [matchSort.eq_def]
  refine holds_get.bind fun s => ?_
  dsimp only
  cases s.templates[t]? with
  | none => exact holds_throw _
  | some tpl =>
    dsimp only
    cases List.findIdx? (fun x => canon x == canon a) params <;> dsimp only <;> keeps [hr _ _ _]

theorem holds_matchSort (hr : ∀ upto l s, Holds R (readSort upto l s)) (t : Nat) (params : List String) :
    ∀ (s : Telos.Sexp) (σ : Array (Option TypeNode)) (A : TypeNode), Holds R (matchSort t params σ s A)
  | .atom a, σ, A => holds_matchAtom hr t params a σ A
  | .expr xs, σ, A => holds_matchApp hr t params (fun x _ σ A => holds_matchSort hr t params x σ A) σ A

theorem quiet_instantiate (local_ : List String) (upto : Nat) : ∀ s, Quiet (declareDatatypes.instantiate upto local_ s)
  | .atom a => by unfold declareDatatypes.instantiate; exact holds_pure _
  | .expr xs => by
    have h : ∀ x ∈ xs, Quiet (declareDatatypes.instantiate upto local_ x) := fun x _ => quiet_instantiate local_ upto x
    unfold declareDatatypes.instantiate
    refine Holds.bind (holds_forIn fun x _ _ => ?_) fun _ => ?_
    · exact (h _ x.2).bind fun _ => holds_pure _
    · keeps [quiet_readSort _ _ _]

end Noesis.TelosTables

namespace Noesis.TelosInference

set_option autoImplicit false

open Smtm SmtEval
open Telos (Node Op Kind TypeNode)
open Telos.Frontend
open Telos.Frontend.Elab (M Entry canon)
open LogosTheories (Read Item build instanceTerm usable copies)
open TelosState TelosNodes TelosFunctions TelosDatatypes TelosNames TelosAtoms
open TelosTables (Keeps Quiet)
open TelosInstances (Made operator)
open ReaderSyntax (Name)
open GenericSyntax (SortsOf)

attribute [local instance] TelosTheories.style

variable {W : Whole} {E : Env W} {is : List SmtLib.Syntax.Instance}

theorem yields_quiet {α : Type} (hl : W.listed = some is) {x : M α} (hq : Quiet x) : Yields E x fun _ => True := by
  intro s hs
  have := good_quiet hl hq hs
  split <;> rename_i he <;> rw [he] at this
  · exact fun _ => ⟨this, trivial⟩
  · exact fun _ => this

/-- The instance that Telos infers is in its table. -/
theorem yields_inferInstance (hl : W.listed = some is) (t k i : Nat) (args : Array Node) :
    Yields E (Telos.Frontend.Elab.inferInstance t k i args) fun T => ∃ As : List TypeNode, W.final.instances[(t, k, As)]? = some T := by
  unfold Telos.Frontend.Elab.inferInstance
  refine (yields_get (P := fun _ => True) fun _ _ => trivial).bind fun s _ => ?_
  split
  · dsimp only
    split
    · refine yields_ite (fun _ => yields_fail) fun _ => ?_
      refine (yields_quiet hl ?_).bind fun σ _ => ?_
      · keeps [TelosTables.holds_matchSort TelosTables.quiet_readSort _ _ _ _ _]
      · split
        · exact (yields_instanceOf hl _ t k _).mono fun T hT => ⟨_, hT⟩
        · exact yields_throw
    · exact yields_throw
  · exact yields_throw

theorem intern_state (c : Node) (s : Telos.Frontend.Elab.State) : ∃ m I,
    Telos.Frontend.Elab.intern c s = .ok m { s with interned := I } ∧
      ∀ f : Node → M Node, (Telos.Frontend.Elab.intern c >>= f) s = f m { s with interned := I } :=
  ⟨_, _, rfl, fun _ => rfl⟩

theorem good_instOp {T : TypeNode} {i : Nat} {j : Option Nat} {s : Telos.Frontend.Elab.State} (hs : Good E s) :
    match Telos.Frontend.Elab.instOp T i j s with
    | .ok (_ : Node) s' | .error (_ : String) s' => Below W s' → Good E s' := by
  cases T with
  | datatype nm ds =>
    have he : Telos.Frontend.Elab.instOp (.datatype nm ds) i j s = (match s.dtOps[(nm, i, j.elim 0 (· + 1))]? with
      | some n => pure n
      | _ => do
        let n ← Telos.Frontend.Elab.intern (.const (match j with
          | none => .dtCons (.datatype nm ds) i
          | some j => .dtSel (.datatype nm ds) i j))
        modify fun st => { st with dtOps := st.dtOps.insert (nm, i, j.elim 0 (· + 1)) n }
        return n : M Node) s := by unfold Telos.Frontend.Elab.instOp; rfl
    have hk := (TelosTables.keeps_instOp (.datatype nm ds) i j).run s
    rw [he] at hk ⊢
    cases hd : s.dtOps[(nm, i, j.elim 0 (· + 1))]? with
    | some n => exact fun _ => hs
    | none =>
      rw [hd] at hk
      dsimp only at hk ⊢
      generalize Node.const _ = c at hk ⊢
      obtain ⟨m, I, h1, h2⟩ := intern_state c s
      rw [h2] at hk ⊢
      have h := yields_intern (E := E) c s hs
      rw [h1] at h
      intro hb
      have hg := (h ((TelosTables.Grows.other ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :
        TelosTables.Grows { s with interned := I } s).trans (hk.trans hb))).1
      exact ⟨hg.globals, hg.commands, hg.real, hg.input, hg.sorts, hg.interned, hg.bvars, hg.expansions⟩
  | _ => exact fun _ => hs

/-- The operator that Telos keeps is one of an instance in the list, which has the name of `T`. -/
theorem yields_instOp (hl : W.listed = some is) (T : TypeNode) (i : Nat) (j : Option Nat) :
    Yields E (Telos.Frontend.Elab.instOp T i j) fun n => ∃ s ds ds', T = .datatype s ds ∧
      n = Node.const (operator (.datatype s ds') i (j.elim 0 (· + 1))) ∧
        ∃ u ∈ is, LogosTheories.readSort u.sort = some (TypeNode.datatype s ds').asTy := by
  intro s hs
  have h1 := good_instOp (T := T) (i := i) (j := j) hs
  have h2 := TelosTables.instOp_run T i j s
  split <;> rename_i he <;> rw [he] at h1 h2
  · intro hb
    obtain ⟨-, nm, ds, rfl, h3⟩ := h2
    obtain ⟨ds', h4, h5⟩ := (W.fits is hl).operators _ _ _ _ (hb.operators _ _ h3)
    exact ⟨h1 hb, nm, ds, ds', rfl, h4, h5⟩
  · exact h1

/-- What `(as C S)` and an argument of the sort `S` tell. -/
theorem yields_instanceOfArg (t k : Nat) (a : Node) :
    Yields E (Telos.Frontend.Elab.instanceOfArg t k a) fun T => a.checkedType = some T := by
  unfold Telos.Frontend.Elab.instanceOfArg
  split
  · rename_i T s ds h
    refine (yields_get (P := fun _ => True) fun _ _ => trivial).bind fun s _ => ?_
    split
    · exact yields_ite (fun _ => yields_pure h) fun _ => yields_throw
    · exact yields_throw
  · exact yields_throw

/-! ## Constructors, selectors, testers and updaters -/

/-- Instances with one name are the same. -/
theorem same_instance (hl : W.listed = some is) {s : String} {ds ds' : Telos.DtDecl} {i j : SmtLib.Syntax.Instance} (hi : i ∈ is)
    (hj : j ∈ is) (h1 : LogosTheories.readSort i.sort = some (TypeNode.datatype s ds).asTy)
    (h2 : LogosTheories.readSort j.sort = some (TypeNode.datatype s ds').asTy) :
    (TypeNode.datatype s ds).asTy = (TypeNode.datatype s ds').asTy := by
  rw [datatype_asTy] at h1 h2 ⊢
  rw [datatype_asTy, (W.fits is hl).names i hi j hj _ _ _ h1 h2]

/-- The instances of the symbol `x` are what Telos makes of the datatype `k` in its block `t`. -/
structure Family (W : Whole) (x : String) (t k : Nat) (Ts : List SmtType) : Prop where
  name : Name x
  listed : ∃ is, W.listed = some is ∧ SortsOf is x Ts
  template : ∃ tpl m, W.final.templates[t]? = some tpl ∧ tpl.members[k]? = some m ∧ canon m.name = key x

variable {x : String} {t k : Nat} {Ts : List SmtType}

/-- What Telos makes of the datatype is among the instances of its symbol. -/
theorem Family.mem (h : Family W x t k Ts) {As : List TypeNode} {T : TypeNode} (hT : W.final.instances[(t, k, As)]? = some T) :
    T.asTy ∈ Ts := by
  obtain ⟨is, hl, h1⟩ := h.listed
  obtain ⟨tpl, m, h2, h3, h4⟩ := h.template
  obtain ⟨-, i, hi, h5, h6, -, h7⟩ := (W.fits is hl).listed _ _ _ (.datatype hT h2 h3 h4)
  exact h1.mem hi (key_inj h.name h5 h6).symm h7

theorem build_read {g : LogosTheories.Builder} {rs : List Read} {n : Nat} {r : Read} (h : build g rs n = some r) :
    ∃ t, g (rs.map (·.sort)) (rs.map (·.term)) = some t := by
  simp only [build, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨t, h, -⟩ := h
  exact ⟨t, h⟩

theorem acts_constructor (h : Family W x t k Ts) (i n : Nat) : Acts W (.pcons t k i) n fun _ args =>
    build (instanceTerm Ts (.constructor i)) args (copies (.constructor i) args) := by
  intro E name vs cs rs r hlen hcs hr
  obtain ⟨is, hl, h1⟩ := h.listed
  unfold Telos.Frontend.Elab.applyEntry
  dsimp only
  refine (yields_inferInstance hl t k i _).bind fun T hT => (yields_instOp hl T i none).bind fun n hn => ?_
  obtain ⟨As, hT⟩ := hT
  obtain ⟨s, ds, ds', rfl, rfl, u, hu, h2⟩ := hn
  refine (yields_mkApp _ _).mono fun m hm => hm ▸ ?_
  have h3 := h.mem hT
  obtain ⟨i', h4, -, h5⟩ := h1.get h3
  rw [same_instance hl h4 hu h5 h2] at h3
  exact constructors_show h3 hcs hr

/-- An operator other than a constructor, of the instance that the first argument is of. -/
theorem first_argument (h : Family W x t k Ts) {op : SmtLib.DatatypeOp} (hop : ∀ i, op ≠ .constructor i) {a : Node} {q r : Read}
    (ha : Shows a q) {qs : List Read} {n : Nat} (hr : build (instanceTerm Ts op) (q :: qs) n = some r) {s : String} {ds ds' : Telos.DtDecl}
    (hT : a.checkedType = some (.datatype s ds)) {is : List SmtLib.Syntax.Instance} (hl : W.listed = some is)
    {u : SmtLib.Syntax.Instance} (hu : u ∈ is) (h2 : LogosTheories.readSort u.sort = some (TypeNode.datatype s ds').asTy) :
    (TypeNode.datatype s ds').asTy ∈ Ts := by
  obtain ⟨is', hl', h1⟩ := h.listed
  obtain rfl := Option.some.inj (hl.symm.trans hl')
  obtain ⟨t', h3⟩ := build_read hr
  unfold instanceTerm at h3
  split at h3 <;> try contradiction
  rename_i T he
  obtain ⟨h4, h5⟩ := List.mem_filter.mp (show T ∈ Ts.filter _ by rw [he]; exact .head _)
  have h6 : q.sort = T := by
    unfold usable at h5
    split at h5
    · exact absurd rfl (hop _)
    · simpa using h5
  have h7 : (TypeNode.datatype s ds).asTy = T := (ha _ hT).2.trans h6
  subst h7
  obtain ⟨i', h8, -, h9⟩ := h1.get h4
  rwa [same_instance hl h8 hu h9 h2] at h4

/-- If an instance has the name of what Telos has read, then its constructors are those of Telos. -/
theorem constructs_instance (hl : W.listed = some is) {u v : SmtLib.Syntax.Instance} (hu : u ∈ is) (hv : v ∈ is) {T : SmtType}
    (h1 : LogosTheories.readSort u.sort = some T) {s : String} {ds ds' : Telos.DtDecl}
    (h2 : LogosTheories.readSort v.sort = some (TypeNode.datatype s ds).asTy)
    {block : List (String × List (List SmtLib.Syntax.SortExpr))}
    (h3 : LogosTheories.readSort (.datatype u.name block) = some (TypeNode.datatype s ds').asTy) (n j : Nat) :
    Constructs (.const (.dtCons (.datatype s ds) j)) (LogosTheories.constructorItem (LogosTheories.datatypeTerm T) n j) := by
  unfold SmtLib.Syntax.Instance.sort at h1
  split at h1
  · obtain rfl := Option.some.inj h1
    exact constructs_build fun _ hr => by contradiction
  · rename_i hb
    obtain ⟨rows, -, h4⟩ := DatatypeSyntax.read_datatype h3
    obtain ⟨rows', -, h5⟩ := DatatypeSyntax.read_datatype h1
    rw [datatype_asTy] at h4
    obtain ⟨h6, -⟩ := SmtType.Datatype.inj h4
    have h7 : LogosTheories.readSort u.sort = some T := by
      unfold SmtLib.Syntax.Instance.sort
      rw [ite_eq_right hb]
      exact h1
    rw [h5, ← h6] at h7
    rw [datatype_asTy] at h2
    have h8 := (W.fits is hl).names u hu v hv _ _ _ h7 h2
    have h9 : T = (TypeNode.datatype s ds).asTy := by rw [h5, ← h6, h8, datatype_asTy]
    rw [h9]
    exact constructs_item n j

theorem ascribes_constructor (hl : W.listed = some is) {u : SmtLib.Syntax.Instance} (hu : u ∈ is) {T : SmtType}
    (h1 : LogosTheories.readSort u.sort = some T) (t k n j : Nat) :
    Ascribes W u.name [.pcons t k j] (LogosTheories.constructorItem (LogosTheories.datatypeTerm T) n j) := by
  refine ⟨_, rfl, fun E T' block h2 => (yields_instOp hl T' j none).mono fun op hop => ?_⟩
  obtain ⟨s, ds, ds', rfl, rfl, v, hv, h3⟩ := hop
  exact constructs_instance hl hu hv h1 h3 h2 n j

theorem acts_selector (h : Family W x t k Ts) (i j : Nat) : Acts W (.psel t k i j) 1 fun _ args =>
    build (instanceTerm Ts (.selector i j)) args (copies (.selector i j) args) := by
  intro E name vs cs rs r hlen hcs hr
  obtain ⟨is, hl, h1⟩ := h.listed
  obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp hlen
  obtain _ | ⟨ha, hn⟩ := hcs
  cases hn
  unfold Telos.Frontend.Elab.applyEntry
  dsimp only
  refine (yields_instanceOfArg t k _).bind fun T hT => (yields_instOp hl T i (some j)).bind fun n hn => ?_
  obtain ⟨s, ds, ds', rfl, rfl, u, hu, h2⟩ := hn
  refine (yields_mkApp _ _).mono fun m hm => hm ▸ ?_
  exact selectors_show (first_argument h (by simp) ha hr hT hl hu h2) (.cons ha .nil) hr

theorem tests_constructor (h : Family W x t k Ts) (i : Nat) : Serves W .tester [.pcons t k i] (.function 1 fun _ args =>
    build (instanceTerm Ts (.tester i)) args (copies (.tester i) args)) := by
  refine ⟨_, _, rfl, rfl, fun E vs cs rs r hlen hcs hr => ?_⟩
  obtain ⟨is, hl, h1⟩ := h.listed
  obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp hlen
  obtain _ | ⟨ha, hn⟩ := hcs
  cases hn
  unfold Use.entry testEntry
  dsimp only
  refine (yields_instanceOfArg t k _).bind fun T hT => (yields_instOp hl T i none).bind fun n hn => ?_
  obtain ⟨s, ds, ds', rfl, rfl, u, hu, h2⟩ := hn
  refine Yields.map ((yields_mkApp _ _).mono fun m hm => ⟨m, rfl, hm ▸ ?_⟩)
  exact testers_show (first_argument h (by simp) ha hr hT hl hu h2) (.cons ha .nil) hr

theorem updates_selector (h : Family W x t k Ts) (i j : Nat) : Serves W .updater [.psel t k i j] (.function 2 fun _ args =>
    build (instanceTerm Ts (.updater i j)) args (copies (.updater i j) args)) := by
  refine ⟨_, _, rfl, rfl, fun E vs cs rs r hlen hcs hr => ?_⟩
  obtain ⟨is, hl, h1⟩ := h.listed
  obtain ⟨q, q', rfl⟩ := List.length_eq_two.mp hlen
  obtain _ | ⟨ha, hn⟩ := hcs
  unfold Use.entry updateEntry
  dsimp only
  refine (yields_instanceOfArg t k _).bind fun T hT => (yields_instOp hl T i (some j)).bind fun n hn' => ?_
  obtain ⟨s, ds, ds', rfl, rfl, u, hu, h2⟩ := hn'
  refine Yields.map ((yields_mkApp _ _).mono fun m hm => ⟨m, rfl, hm ▸ ?_⟩)
  exact updaters_show (first_argument h (by simp) ha hr hT hl hu h2) (.cons ha hn) hr

end Noesis.TelosInference
