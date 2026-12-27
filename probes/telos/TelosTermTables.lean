import TelosReaderTables

/-!
# Reading a term keeps the instances
-/

namespace Noesis.TelosTables

set_option autoImplicit false

open Telos (Node Op Kind TypeNode)
open Telos.Frontend.Elab

variable {α β γ : Type}

/-! ## Terms -/

theorem keeps_numeralIdx (s : Telos.Sexp) : Keeps (numeralIdx s) := by unfold numeralIdx; keeps
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_numeralIdx _)

theorem keeps_assemble (name : String) (ar : Telos.Frontend.SmtOps.Arity) (k : Kind) (args : Array Node) :
    Keeps (assemble name ar k args) := by unfold assemble; keeps
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_assemble _ _ _ _)

theorem keeps_skolemApp (id : Telos.SkolemId) (args : Array Node) : Keeps (skolemApp id args) := by unfold skolemApp; keeps
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_skolemApp _ _)

theorem intern_bind (c : Node) (f : Node → M Node) (s : State) :
    ∃ m I, (intern c >>= f) s = f m { s with interned := I } := ⟨_, _, rfl⟩

/-- The operator that Telos gives is in its table. -/
theorem instOp_run (T : TypeNode) (i : Nat) (j : Option Nat) (s : State) : match instOp T i j s with
    | .ok n s' => Grows 0 0 s s' ∧ ∃ nm ds, T = .datatype nm ds ∧ s'.dtOps[(nm, i, j.elim 0 (· + 1))]? = some n
    | .error _ s' => s' = s := by
  cases T with
  | datatype nm ds =>
    unfold instOp
    change match (match s.dtOps[(nm, i, j.elim 0 (· + 1))]? with
      | some n => pure n
      | _ => do
        let n ← intern (.const (match j with
          | none => .dtCons (.datatype nm ds) i
          | some j => .dtSel (.datatype nm ds) i j))
        modify fun st => { st with dtOps := st.dtOps.insert (nm, i, j.elim 0 (· + 1)) n }
        return n : M Node) s with | .ok n s' => _ | .error _ s' => _
    cases h : s.dtOps[(nm, i, j.elim 0 (· + 1))]? with
    | some n => exact ⟨Grows.refl 0 s, nm, ds, rfl, h⟩
    | none =>
      dsimp only
      generalize Node.const _ = c
      obtain ⟨m, I, hr⟩ := intern_bind c (fun n => do
        modify fun st => { st with dtOps := st.dtOps.insert (nm, i, j.elim 0 (· + 1)) n }
        return n) s
      rw [hr]
      refine ⟨⟨Nat.le_refl _, fun _ _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
        fun k n hk => ?_⟩, nm, ds, rfl, ?_⟩
      · change (s.dtOps.insert (nm, i, j.elim 0 (· + 1)) m)[k]? = _
        rw [Std.HashMap.getElem?_insert]
        split
        · rename_i he
          obtain rfl := eq_of_beq he
          rw [h] at hk
          cases hk
        · exact hk
      · change (s.dtOps.insert (nm, i, j.elim 0 (· + 1)) m)[_]? = _
        simp
  | _ => exact rfl

theorem keeps_instOp (T : TypeNode) (i : Nat) (j : Option Nat) : Keeps (instOp T i j) := by
  refine ⟨fun s => ?_⟩
  have := instOp_run T i j s
  split <;> rename_i he <;> rw [he] at this
  · exact this.1
  · dsimp only at this
    rw [this]
    exact Grows.refl 0 s
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_instOp _ _ _)

theorem keeps_instanceOfArg (t k : Nat) (a : Node) : Keeps (instanceOfArg t k a) := by unfold instanceOfArg; keeps
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_instanceOfArg _ _ _)

theorem keeps_matchApp (t : Nat) (params : List String) {xs : List Telos.Sexp}
    (h : ∀ x ∈ xs, ∀ σ A, Keeps (matchSort t params σ x A)) (σ : Array (Option TypeNode)) (A : TypeNode) :
    Keeps (matchSort t params σ (.expr xs) A) := by
  unfold matchSort
  refine holds_get.bind fun s => ?_
  split
  · dsimp only
    split
    · rename_i he
      cases he
    · rename_i f as he
      obtain rfl := Telos.Sexp.expr.inj he
      keeps [h _ (List.mem_cons_of_mem _ (by exact Subtype.property _)) _ _]
    · keeps
  · exact holds_throw _

theorem keeps_matchAtom (t : Nat) (params : List String) (a : String) (σ : Array (Option TypeNode)) (A : TypeNode) :
    Keeps (matchSort t params σ (.atom a) A) := by
  rw [matchSort.eq_def]
  refine holds_get.bind fun s => ?_
  dsimp only
  cases s.templates[t]? with
  | none => exact holds_throw _
  | some tpl =>
    dsimp only
    cases List.findIdx? (fun x => canon x == canon a) params <;> dsimp only <;> keeps

theorem keeps_matchSort (t : Nat) (params : List String) : ∀ (s : Telos.Sexp) (σ : Array (Option TypeNode)) (A : TypeNode),
    Keeps (matchSort t params σ s A)
  | .atom a, σ, A => keeps_matchAtom t params a σ A
  | .expr xs, σ, A => keeps_matchApp t params (fun x _ σ A => keeps_matchSort t params x σ A) σ A
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_matchSort _ _ _ _ _)

theorem keeps_inferInstance (t k i : Nat) (args : Array Node) : Keeps (Telos.Frontend.Elab.inferInstance t k i args) := by
  unfold Telos.Frontend.Elab.inferInstance; keeps
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_inferInstance _ _ _ _)

theorem keeps_applyEntry (name : String) (e : Entry) (args : Array Node) (cast : Bool) :
    Keeps (applyEntry name e args cast) := by
  unfold applyEntry
  keeps
  obtain ⟨l⟩ := args
  rcases l with _ | ⟨a, _ | _⟩ <;> first | exact holds_throw _ | (change Keeps (_ >>= _); keeps)
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_applyEntry _ _ _ _)

theorem keeps_ascribeCons (upto : Nat) (l : Scope) (name : String) (ty : Telos.Sexp) :
    Keeps (ascribeCons upto l name ty) := by unfold ascribeCons; keeps
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_ascribeCons _ _ _ _)

theorem keeps_ascribe (upto : Nat) (l : Scope) (name : String) (ty : Telos.Sexp) : Keeps (ascribe upto l name ty) := by
  unfold ascribe; keeps
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_ascribe _ _ _ _)

theorem keeps_opApp (upto : Nat) (name : String) (d : Telos.Frontend.SmtOps.Decl) (idxs : Array Telos.Sexp) {idxTerms : M (List Node)}
    (h : Keeps idxTerms) (args : Array Node) : Keeps (opApp upto name d idxs idxTerms args) := by
  unfold opApp
  keeps
  all_goals
    obtain ⟨l⟩ := idxs
    rcases l with _ | ⟨x, _ | _⟩ <;> first
    | exact holds_throw _
    | exact keeps_ascribe _ _ _ _
    | cases x <;> first
      | exact holds_throw _
      | change Keeps (_ >>= _)
        keeps
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible refine keeps_opApp _ _ _ _ ?_ _)

theorem keeps_atom (upto : Nat) (l : Scope) (a : String) : Keeps (atom upto l a) := by
  unfold atom
  refine (holds_lookup _ _ _).bind fun es => ?_
  dsimp only
  split
  · exact holds_throwBind _ _
  · refine (holds_filterMapM fun e => ?_).bind fun bound => ?_
    · cases e <;> first | exact holds_pure _ | exact (keeps_applyEntry _ _ _ _).map
    · split
      · exact holds_throwBind _ _
      · refine Holds.bind (Holds.tryCatch ?_ fun e => ?_) fun op => ?_
        · cases opTable[canon a]? with
          | none => exact holds_pure _
          | some ds =>
            dsimp only
            generalize (_ <|> _ : Option Telos.Frontend.SmtOps.Decl) = d
            cases d with
            | none => exact holds_pure _
            | some d => exact (keeps_opApp _ _ _ _ (holds_pure _) _).map
        · cases bound <;> first | exact holds_throw _ | exact holds_pure _
        · cases resolve (bound ++ op.toList) with
          | some n => exact holds_pure _
          | none =>
            cases Telos.Frontend.Elab.literal a with
            | none => exact holds_throw _
            | some n => keeps
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_atom _ _ _)

theorem keeps_readArgs (ts : List Telos.Sexp) {read : (t : Telos.Sexp) → t ∈ ts → M Node} (h : ∀ t ht, Keeps (read t ht)) :
    Keeps (readArgs ts read) := by
  unfold readArgs
  keeps [h _ _]
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible refine keeps_readArgs _ fun _ _ => ?_)

private theorem annotation_size : ∀ (n : Nat) (attrs : List Telos.Sexp), sizeOf attrs = n →
    ∀ {read : (t : Telos.Sexp) → sizeOf t < sizeOf attrs → M Node},
    (∀ t ht, Keeps (read t ht)) → Keeps (annotation attrs read) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro attrs hn read h
    subst hn
    rw [annotation.eq_def]
    split
    · exact holds_pure _
    · exact ih _ (by simp; omega) _ rfl fun t _ => h _ _
    · refine (holds_mapM fun t _ => h _ _).bind fun ts => (keeps_mkApp _ _).bind fun p =>
        (ih _ (by simp; omega) _ rfl fun t _ => h _ _).bind fun _ => holds_pure _
    · refine (h _ _).bind fun ts => (keeps_mkApp _ _).bind fun p =>
        (ih _ (by simp; omega) _ rfl fun t _ => h _ _).bind fun _ => holds_pure _
    · refine (keeps_intern _).bind fun _ => (keeps_intern _).bind fun _ => (keeps_mkApp _ _).bind fun p =>
        (ih _ (by simp; omega) _ rfl fun t _ => h _ _).bind fun _ => holds_pure _
    · exact ih _ (by simp; omega) _ rfl fun t _ => h _ _
    · exact ih _ (by simp; omega) _ rfl fun t _ => h _ _
    · exact ih _ (by simp; omega) _ rfl fun t _ => h _ _
    · exact holds_throw _

theorem keeps_annotation (attrs : List Telos.Sexp) {read : (t : Telos.Sexp) → sizeOf t < sizeOf attrs → M Node}
    (h : ∀ t ht, Keeps (read t ht)) : Keeps (annotation attrs read) := annotation_size _ attrs rfl h
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible refine keeps_annotation _ fun _ _ => ?_)

theorem keeps_quant (upto : Nat) (l : Scope) (k : Kind) (vs : List Telos.Sexp) (body : Telos.Sexp)
    {read : Scope → (t : Telos.Sexp) → sizeOf t ≤ sizeOf body → M Node} (h : ∀ l t ht, Keeps (read l t ht)) :
    Keeps (quant upto l k vs body read) := by
  unfold quant
  refine Holds.bind ?_ fun r => ?_
  · keeps
  · keeps [h _ _ _, keeps_annotation _ fun _ _ => h _ _ _]
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible refine keeps_quant _ _ _ _ _ fun _ _ _ => ?_)

theorem keeps_app (upto : Nat) (l : Scope) (f : Telos.Sexp) (argsS : List Telos.Sexp)
    {read : Scope → (t : Telos.Sexp) → sizeOf t < sizeOf (Telos.Sexp.expr (f :: argsS)) → M Node}
    {expand : (upto' : Nat) → upto' < upto → Scope → Telos.Sexp → M Node}
    (h : ∀ l t ht, Keeps (read l t ht)) (he : ∀ u hu l t, Keeps (expand u hu l t)) :
    Keeps (app upto l f argsS read expand) := by
  unfold app
  have h1 : Keeps (readArgs argsS fun t ht => read l t (by reader_decreasing)) := keeps_readArgs _ fun _ _ => h _ _ _
  dsimp only
  split
  · refine (holds_lookup _ _ _).bind fun es => ?_
    split
    · keeps [h1, he _ _ _ _]
    · refine h1.bind fun args => ?_
      have declared : ∀ (name : String) (cast : Bool) (e : Entry), Keeps (tryCatch (some <$> applyEntry name e args cast) fun err =>
          if (es.length == 1) = true then throw err else pure none) := fun name cast e =>
        Holds.tryCatch (keeps_applyEntry _ _ _ _).map fun _ => by
          split
          · exact holds_throw _
          · exact holds_pure _
      refine (holds_filterMapM fun e => ?_).bind fun bound => ?_
      · cases e <;> first | exact holds_pure _ | exact declared _ _ _
      · refine Holds.bind (Holds.tryCatch ?_ fun e => ?_) fun op => ?_
        · split
          · exact holds_pure _
          · split
            · exact (keeps_opApp _ _ _ _ (holds_pure _) _).map
            · split
              · exact (keeps_opApp _ _ _ _ (holds_mapM fun _ _ => h _ _ _) _).map
              · exact holds_throw _
        · split
          · exact holds_throw _
          · exact holds_pure _
        · split
          · refine (holds_filterMapM fun e => ?_).bind fun bound => ?_
            · cases e <;> first | exact holds_pure _ | exact declared _ _ _
            · split
              · exact holds_pure _
              · exact holds_throw _
          · refine (holds_pure _).bind fun bound => ?_
            split
            · exact holds_pure _
            · exact holds_throw _
  · split
    · split
      · exact h _ _ _
      · refine h1.bind fun args => ?_
        split
        · exact keeps_opApp _ _ _ _ (holds_mapM fun _ _ => h _ _ _) _
        · exact holds_throw _
    · exact holds_unsupported _
  · keeps [h1]
  · exact holds_throw _
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible refine keeps_app _ _ _ _ (fun _ _ _ => ?_) fun _ _ _ _ => ?_)

private theorem readTerm_size : ∀ (upto m : Nat) (s : Telos.Sexp), sizeOf s = m → ∀ l, Keeps (readTerm upto l s) := by
  intro upto
  induction upto using Nat.strong_induction_on with
  | _ upto ihu =>
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
      intro s hs l
      subst hs
      have hr : ∀ (t : Telos.Sexp), sizeOf t < sizeOf s → ∀ l, Keeps (readTerm upto l t) := fun t ht l => ihm _ ht t rfl l
      have he : ∀ u, u < upto → ∀ l t, Keeps (readTerm u l t) := fun u hu l t => ihu u hu _ t rfl l
      rw [readTerm.eq_def]
      dsimp only
      split
      · exact keeps_atom _ _ _
      · exact holds_throw _
      · rename_i h args
        have generic : Keeps (app upto l (.atom h) args (fun l t _ => readTerm upto l t) fun u _ l t => readTerm u l t) :=
          keeps_app _ _ _ _ (fun l t ht => hr t ht l) fun u hu l t => he u hu l t
        split
        · split
          · split
            · exact keeps_intern _
            · exact generic
            · exact holds_throw _
          · exact generic
        · split
          · split
            · exact keeps_ascribe _ _ _ _
            · exact generic
          · split
            · split
              · rename_i bs body
                refine Holds.bind (holds_forIn' fun b hb r => ?_) fun r => hr _ (by simp; omega) _
                split
                · rename_i x t hb
                  have ht : sizeOf t < sizeOf (Telos.Sexp.expr [Telos.Sexp.atom h, .expr bs, body]) := by
                    have := List.sizeOf_lt_of_mem hb
                    simp at this ⊢
                    omega
                  keeps [hr _ ht _]
                · exact holds_throw _
              · exact generic
            · split
              · split
                · refine (holds_lookup _ _ _).bind fun es => ?_
                  split
                  · exact generic
                  · exact keeps_quant _ _ _ _ _ fun l t ht => hr t (by simp; omega) l
                · exact generic
              · split
                · split
                  · exact holds_unsupported _
                  · exact generic
                · split
                  · split
                    · split
                      · exact hr _ (by simp; omega) _
                      · exact holds_throw _
                    · exact holds_throw _
                  · exact generic
      · exact keeps_app _ _ _ _ (fun l t ht => hr t ht l) fun u hu l t => he u hu l t

theorem keeps_readTerm (upto : Nat) (l : Scope) (s : Telos.Sexp) : Keeps (readTerm upto l s) := readTerm_size upto _ s rfl l
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_readTerm _ _ _)

end Noesis.TelosTables
