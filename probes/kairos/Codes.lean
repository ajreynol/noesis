import Cpc.SmtModel
import Mathlib.Analysis.Real.Cardinality

/-!
# A real number for each list of values

Logos identifies the functions of a model by real numbers. A function of two arguments gives a
function for each first argument, so it needs a number for each value. There are enough: a
value is a tree with real numbers at its leaves.
-/

namespace Noesis.LogosTheories.Codes

set_option autoImplicit false

open Smtm SmtEval

inductive Tree where
  | leaf (tag : ℕ) (x : ℝ)
  | node (a b : Tree)

namespace Tree

/-- The leaves in order, with a mark before each pair of trees. -/
def flat : Tree → List (Option (ℕ × ℝ))
  | leaf tag x => [some (tag, x)]
  | node a b => none :: a.flat ++ b.flat

theorem flat_inj : ∀ {a b : Tree} {s t : List (Option (ℕ × ℝ))},
    a.flat ++ s = b.flat ++ t → a = b ∧ s = t
  | leaf .., leaf .., _, _, h => by simp_all [flat]
  | leaf .., node .., _, _, h | node .., leaf .., _, _, h => by simp [flat] at h
  | node a b, node c d, s, t, h => by
    simp only [flat, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
    have hac := flat_inj h
    have hbd := flat_inj hac.2
    exact ⟨by rw [hac.1, hbd.1], hbd.2⟩

def list {α : Type} (f : α → Tree) : List α → Tree
  | [] => leaf 0 0
  | a :: as => node (f a) (list f as)

theorem list_inj {α : Type} {f : α → Tree} (hf : Function.Injective f) :
    Function.Injective (list f) := by
  intro as
  induction as with
  | nil => intro bs h; cases bs <;> simp [list] at h ⊢
  | cons a as ih =>
    intro bs h
    cases bs with
    | nil => simp [list] at h
    | cons b bs =>
      simp only [list, node.injEq] at h
      rw [hf h.1, ih h.2]

end Tree

open Codes.Tree

private def string (s : native_String) : Tree := list (fun c : ℕ => leaf 0 c) s

private theorem string_inj {s t : native_String} : string s = string t ↔ s = t :=
  ⟨fun h => list_inj (fun a b h => by simpa using h) h, fun h => h ▸ rfl⟩

mutual

private def type : SmtType → Tree
  | .None => leaf 0 0
  | .Bool => leaf 1 0
  | .Int => leaf 2 0
  | .Real => leaf 3 0
  | .RegLan => leaf 4 0
  | .BitVec n => leaf 5 n
  | .Map A B => node (leaf 0 0) (node (type A) (type B))
  | .Set A => node (leaf 1 0) (type A)
  | .Seq A => node (leaf 2 0) (type A)
  | .Char => leaf 6 0
  | .Datatype s d => node (leaf 3 0) (node (string s) (declaration d))
  | .TypeRef s => node (leaf 4 0) (string s)
  | .USort n => leaf 7 n
  | .FunType A B => node (leaf 5 0) (node (type A) (type B))
  | .DtcAppType A B => node (leaf 6 0) (node (type A) (type B))

private def fields : SmtDatatypeCons → Tree
  | .unit => leaf 0 0
  | .cons A c => node (type A) (fields c)

private def datatype : SmtDatatype → Tree
  | .null => leaf 0 0
  | .sum c d => node (fields c) (datatype d)

private def declaration : SmtDatatypeDecl → Tree
  | .nil => leaf 0 0
  | .cons s d ds => node (string s) (node (datatype d) (declaration ds))

end

mutual

private theorem type_inj : ∀ {A B : SmtType}, type A = type B → A = B
  | A, B, h => by
    cases A <;> cases B <;> simp [type, string_inj] at h ⊢
    all_goals first
      | exact h
      | exact type_inj h
      | exact ⟨h.1, declaration_inj h.2⟩
      | exact ⟨type_inj h.1, type_inj h.2⟩

private theorem fields_inj : ∀ {A B : SmtDatatypeCons}, fields A = fields B → A = B
  | A, B, h => by
    cases A <;> cases B <;> simp [fields] at h ⊢
    exact ⟨type_inj h.1, fields_inj h.2⟩

private theorem datatype_inj : ∀ {A B : SmtDatatype}, datatype A = datatype B → A = B
  | A, B, h => by
    cases A <;> cases B <;> simp [datatype] at h ⊢
    exact ⟨fields_inj h.1, datatype_inj h.2⟩

private theorem declaration_inj : ∀ {A B : SmtDatatypeDecl}, declaration A = declaration B → A = B
  | A, B, h => by
    cases A <;> cases B <;> simp [declaration, string_inj] at h ⊢
    exact ⟨h.1, datatype_inj h.2.1, declaration_inj h.2.2⟩

end

mutual

private def value : SmtValue → Tree
  | .NotValue => leaf 0 0
  | .Boolean b => leaf 1 (if b then 1 else 0)
  | .Numeral n => leaf 2 n
  | .Real r => leaf 3 r
  | .Binary w n => node (leaf 4 w) (leaf 0 n)
  | .Map m => node (leaf 5 0) (map m)
  | .Fun e A B => node (leaf 6 e) (node (type A) (type B))
  | .Set m => node (leaf 7 0) (map m)
  | .Seq s => node (leaf 8 0) (seq s)
  | .Char c => leaf 9 (c : ℕ)
  | .UValue n e => node (leaf 10 n) (leaf 0 e)
  | .RegLan r => node (leaf 11 0) (language r)
  | .DtCons s d i => node (leaf 12 i) (node (string s) (declaration d))
  | .Apply f a => node (leaf 13 0) (node (value f) (value a))

private def map : SmtMap → Tree
  | .cons i e m => node (leaf 0 0) (node (value i) (node (value e) (map m)))
  | .default T e => node (leaf 1 0) (node (type T) (value e))

private def seq : SmtSeq → Tree
  | .cons v s => node (leaf 0 0) (node (value v) (seq s))
  | .empty T => node (leaf 1 0) (type T)

private def language : SmtRegLan → Tree
  | .empty => leaf 0 0
  | .epsilon => leaf 1 0
  | .char c => node (leaf 2 0) (value c)
  | .range a b => node (leaf 3 0) (node (value a) (value b))
  | .allchar => leaf 4 0
  | .concat r s => node (leaf 5 0) (node (language r) (language s))
  | .union r s => node (leaf 6 0) (node (language r) (language s))
  | .inter r s => node (leaf 7 0) (node (language r) (language s))
  | .star r => node (leaf 8 0) (language r)
  | .comp r => node (leaf 9 0) (language r)

end

mutual

private theorem value_inj : ∀ {a b : SmtValue}, value a = value b → a = b
  | a, b, h => by
    cases a <;> cases b <;> simp [value, string_inj] at h ⊢
    case Boolean.Boolean a b => cases a <;> cases b <;> simp at h ⊢
    all_goals first
      | exact h
      | exact map_inj h
      | exact seq_inj h
      | exact language_inj h
      | exact ⟨h.1, type_inj h.2.1, type_inj h.2.2⟩
      | exact ⟨h.2.1, declaration_inj h.2.2, h.1⟩
      | exact ⟨value_inj h.1, value_inj h.2⟩

private theorem map_inj : ∀ {a b : SmtMap}, map a = map b → a = b
  | a, b, h => by
    cases a <;> cases b <;> simp [map] at h ⊢
    · exact ⟨value_inj h.1, value_inj h.2.1, map_inj h.2.2⟩
    · exact ⟨type_inj h.1, value_inj h.2⟩

private theorem seq_inj : ∀ {a b : SmtSeq}, seq a = seq b → a = b
  | a, b, h => by
    cases a <;> cases b <;> simp [seq] at h ⊢
    · exact ⟨value_inj h.1, seq_inj h.2⟩
    · exact type_inj h

private theorem language_inj : ∀ {a b : SmtRegLan}, language a = language b → a = b
  | a, b, h => by
    cases a <;> cases b <;> simp [language] at h ⊢
    all_goals first
      | exact value_inj h
      | exact ⟨value_inj h.1, value_inj h.2⟩
      | exact language_inj h
      | exact ⟨language_inj h.1, language_inj h.2⟩

end

open Cardinal in
/-- There are as many real numbers as there are of these, and we can keep 0. -/
theorem exists_code : ∃ code : ℝ ⊕ native_String × List SmtValue ≃ ℝ, code (.inl 0) = 0 := by
  let tree : ℝ ⊕ native_String × List SmtValue → Tree
    | .inl r => leaf 0 r
    | .inr (s, vs) => node (string s) (list value vs)
  have hinj : Function.Injective fun x => (tree x).flat := by
    intro x y h
    have h := (flat_inj (s := []) (t := []) (by simpa using h)).1
    rcases x with r | ⟨s, vs⟩ <;> rcases y with r' | ⟨s', vs'⟩ <;>
      simp only [tree, leaf.injEq, node.injEq, string_inj, true_and, reduceCtorEq] at h
    · rw [h]
    · rw [h.1, list_inj (fun _ _ => value_inj) h.2]
  have hle : #(ℝ ⊕ native_String × List SmtValue) ≤ #ℝ := by
    refine (mk_le_of_injective hinj).trans ?_
    rw [mk_list_eq_mk]
    simp [mk_real, Cardinal.add_one_eq Cardinal.aleph0_le_continuum]
  obtain ⟨e⟩ := Cardinal.eq.mp (hle.antisymm (mk_le_of_injective Sum.inl_injective))
  exact ⟨e.trans (Equiv.swap (e (.inl 0)) 0), by simp⟩

end Noesis.LogosTheories.Codes
