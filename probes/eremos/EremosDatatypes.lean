import EremosTyping
import EremosSteps

/-!
# Constructors, selectors and testers

For an operator of a datatype on arguments of the right sorts, Eremos and Noesis have the same term.
-/

namespace Noesis.EremosNodes

set_option autoImplicit false

open Smtm SmtEval
open Eremos (Op Srt)
open EremosNames (ofDatatype)
open LogosTheories (fieldSorts)

theorem arguments_type {T : SmtType} (hT : ∀ A B, T ≠ .DtcAppType A B) : ∀ ss : List Srt,
    fieldSorts.arguments (Eremos.constructorType T ss) = ss.map (·.toSmt)
  | [] => by
    cases T <;> first | rfl | exact absurd rfl (hT _ _)
  | s :: ss => by
    rw [List.map_cons, ← arguments_type hT ss]
    rfl

/-- The fields have the same sorts for both. -/
theorem fields_same {d : Eremos.Datatype} {c : Nat} {ss : List Srt} (h : d.fields c = some ss) :
    fieldSorts (native_string_lit d.name) d.block.toSmt c = ss.map (·.toSmt) := by
  have h1 := d.typeof_constructor h
  rw [__smtx_typeof_value] at h1
  unfold fieldSorts
  rw [dt_cons_rec, h1]
  exact arguments_type (by simp [Srt.toSmt]) ss

/-- Where `op` can be applied, its term is the one of `o` for Noesis. -/
def SameTerm (d : Eremos.Datatype) (o : SmtLib.DatatypeOp) (op : Op) : Prop :=
  ∀ {xs : List Val} {s : Srt} {t : SmtTerm}, op.sort (xs.map (·.1)) = some s →
    ofDatatype d o (sorts xs) (terms xs) = some t → t = op.toSmt (terms xs)

theorem same_construct (d : Eremos.Datatype) (c : Nat) : SameTerm d (.constructor c) (.construct d c) := by
  intro xs s t hs ht
  simp only [Op.sort, Option.ite_none_right_eq_some] at hs
  have hf := fields_same hs.1
  simp only [ofDatatype, Srt.toSmt, LogosTheories.datatypeTerm, hf] at ht
  split at ht <;> try contradiction
  rename_i hl
  obtain rfl := Option.some.inj ht
  have : sorts xs = (xs.map (·.1)).map (·.toSmt) := by simp [sorts]
  rw [this, DatatypeSyntax.castAll_self hl]
  rfl

theorem same_select (d : Eremos.Datatype) (c k : Nat) : SameTerm d (.selector c k) (.select d c k) := by
  intro xs s t hs ht
  rcases xs with _ | ⟨⟨a, t1⟩, _ | ⟨x, xs⟩⟩
  · contradiction
  · simp only [ofDatatype, Srt.toSmt, LogosTheories.datatypeTerm, LogosTheories.ofSortTerm, sorts, terms,
      List.map_cons, List.map_nil, Option.ite_none_right_eq_some] at ht
    exact (Option.some.inj ht.2).symm
  · contradiction

theorem same_test (d : Eremos.Datatype) (c : Nat) : SameTerm d (.tester c) (.test d c) := by
  intro xs s t hs ht
  rcases xs with _ | ⟨⟨a, t1⟩, _ | ⟨x, xs⟩⟩
  · contradiction
  · simp only [ofDatatype, Srt.toSmt, LogosTheories.datatypeTerm, LogosTheories.ofSortTerm, sorts, terms,
      List.map_cons, List.map_nil, Option.ite_none_right_eq_some] at ht
    exact (Option.some.inj ht.2).symm
  · contradiction

end Noesis.EremosNodes
