import TelosTermTables

/-!
# Reading a text keeps the instances

This goes through the commands, up to the function that reads a whole text.
-/

namespace Noesis.TelosTables

set_option autoImplicit false

open Telos (Node Op Kind TypeNode)
open Telos.Frontend.Elab

/-! ## Commands -/

theorem keeps_bind (name : String) (e : Entry) : Keeps (Telos.Frontend.Elab.bind name e) := by
  unfold Telos.Frontend.Elab.bind; keeps
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_bind _ _)

theorem keeps_bindNew (name : String) (e : Entry) : Keeps (bindNew name e) := by unfold bindNew; keeps
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_bindNew _ _)

theorem keeps_constructors (body : Telos.Sexp) : Keeps (constructors body) := by unfold constructors; keeps
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_constructors _)

theorem keeps_isReal (upto : Nat) (ty : Telos.Sexp) : Keeps (isReal upto ty) := by unfold isReal; keeps
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_isReal _ _)

theorem keeps_instantiate (local_ : List String) (upto : Nat) : ∀ s, Keeps (declareDatatypes.instantiate upto local_ s)
  | .atom a => by unfold declareDatatypes.instantiate; exact holds_pure _
  | .expr xs => by
    have h : ∀ x ∈ xs, Keeps (declareDatatypes.instantiate upto local_ x) := fun x _ => keeps_instantiate local_ upto x
    unfold declareDatatypes.instantiate
    refine Holds.bind (holds_forIn fun x _ _ => ?_) fun _ => ?_
    · exact (h _ x.2).bind fun _ => holds_pure _
    · keeps
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_instantiate _ _ _)

/-- A new block with parameters. -/
theorem keeps_template (t : Template) : Keeps (modify fun st : State => { st with templates := st.templates.push t }) :=
  holds_modify fun _ => ⟨Nat.le_refl _, fun _ _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => get_push h _,
    fun _ _ h => h⟩
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_template _)

theorem keeps_declareDatatypes (heads : List (String × Nat)) (bodies : List Telos.Sexp) :
    Keeps (declareDatatypes heads bodies) := by
  unfold declareDatatypes
  refine holds_get.bind fun s0 => (holds_mapM fun b _ => keeps_constructors b).bind fun bodies => ?_
  dsimp only
  refine Holds.bind ?_ fun _ => ?_
  · keeps
  · split
    · keeps
    · keeps
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_declareDatatypes _ _)

theorem keeps_declareSort (x : String) (i : Nat) (b : Bool) : Keeps (modify fun st : State => { st with
    sorts := st.sorts.push (x, []),
    declaredSorts := if b then st.declaredSorts.push (x, i) else st.declaredSorts }) := by
  refine holds_modify fun s => ⟨Nat.le_refl _, fun _ _ _ h => h, fun _ _ h => h, fun j d hd => ?_, fun _ _ h => get_push h _,
    fun _ _ h => h, fun _ _ h => h⟩
  change (if b then s.declaredSorts.push (x, i) else s.declaredSorts)[j]? = some d
  split
  · exact get_push hd _
  · exact hd

theorem keeps_newSort (x : String) (i : Nat) : Keeps (modify fun st : State => { st with
    sorts := st.sorts.push (x, []), declaredSorts := st.declaredSorts.push (x, i) }) := keeps_declareSort x i true
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_newSort _ _)

theorem keeps_newFamily (x : String) : Keeps (modify fun st : State => { st with
    sorts := st.sorts.push (x, []), declaredSorts := st.declaredSorts }) := keeps_declareSort x 0 false
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_newFamily _)

theorem keeps_declare (s : Telos.Sexp) (upto : Nat) : Keeps (command.declare s upto) := by
  unfold command.declare
  split
  · keeps
  · keeps
  · keeps
  · split
    · refine Holds.bind ?_ fun _ => holds_pure _
      refine holds_get.bind fun s1 => ?_
      exact (keeps_declareSort _ _ _).bind fun _ => keeps_bind _ _
    · exact holds_throw _
  · keeps
  · keeps
  · keeps
  · keeps
  · exact holds_pure _
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_declare _ _)

theorem keeps_command (s : Telos.Sexp) : Keeps (command s) := by
  unfold command
  keeps
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_command _)

end Noesis.TelosTables
