import Noesis.Cvc5
import Noesis.ProblemAgrees

/-!
# Lowering the typed cvc5 trees to CPC

The operators of the typed tree are interpreted in terms of Boolean connectives,
arithmetic and equality in the target model. The variadic operations have their
own equations. In particular, distinct compares every unordered pair.
-/

namespace Noesis.Cvc5

open Eunoia

/-- Constants, integer literals and fully applied primitive operators. -/
structure Algebra (α : Type) where
  atom : String → α
  numeral : Nat → α
  apply : String → List α → α

def boolName (b : Bool) : String := if b then "true" else "false"

private def bin (A : Algebra α) (op : String) (x y : α) : α :=
  A.apply op [x, y]

/-- The pairs of positions i < j, in the order in which they occur. -/
def pairs : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (x, ·) ++ pairs xs

theorem mem_pairs {a b : α} {xs : List α} :
    (a, b) ∈ pairs xs ↔ ∃ l m r, xs = l ++ a :: m ++ b :: r := by
  induction xs with
  | nil =>
    constructor
    · simp [pairs]
    · rintro ⟨l, m, r, h⟩
      cases l <;> cases h
  | cons x xs ih =>
    rw [pairs, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨l, m, r, h⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        obtain ⟨m, r, rfl⟩ := List.mem_iff_append.mp hy
        exact ⟨[], m, r, rfl⟩
      · exact ⟨x :: l, m, r, congrArg (x :: ·) h⟩
    · rintro ⟨l, m, r, h⟩
      cases l with
      | nil =>
        simp only [List.nil_append] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inl ⟨b, List.mem_append_cons_self, rfl⟩
      | cons y l =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact Or.inr ⟨l, m, r, h.2⟩

def interpretKind (A : Algebra α) : Kind → List α → α
  | .and, xs => xs.foldr (bin A "and") (A.atom "true")
  | .or, xs => xs.foldr (bin A "or") (A.atom "false")
  | .add, xs => xs.foldr (bin A "+") (A.numeral 0)
  | .mult, xs => xs.foldr (bin A "*") (A.numeral 1)
  | .distinct, xs =>
    let diseq := (pairs xs).map fun (x, y) => A.apply "not" [bin A "=" x y]
    diseq.foldr (bin A "and") (A.atom "true")
  -- CPC declares binary subtraction first and unary negation second.
  | .neg, xs => A.apply "-|2" xs
  | k, xs => A.apply k.symbol xs

mutual

def interpret (A : Algebra α) : Expr → α
  | .bool b => A.atom (boolName b)
  | .numeral n => A.numeral n
  | .constant d => A.atom d.name
  | .call d args => A.apply d.name (interpretArgs A args)
  | .app k args => interpretKind A k (interpretArgs A args)

def interpretArgs (A : Algebra α) : List Expr → List α
  | [] => []
  | t :: ts => interpret A t :: interpretArgs A ts

end

structure Hom (A : Algebra α) (B : Algebra β) (f : α → β) : Prop where
  atom : ∀ c, f (A.atom c) = B.atom c
  numeral : ∀ n, f (A.numeral n) = B.numeral n
  apply : ∀ c xs, f (A.apply c xs) = B.apply c (xs.map f)

theorem Hom.binary {A : Algebra α} {B : Algebra β} {f : α → β} (H : Hom A B f)
    (c : String) (x y : α) :
    f (bin A c x y) = bin B c (f x) (f y) :=
  H.apply c [x, y]

private theorem pairs_map (f : α → β) : ∀ xs : List α,
    pairs (xs.map f) = (pairs xs).map (fun (x, y) => (f x, f y))
  | [] => rfl
  | x :: xs => by simp [pairs, pairs_map f xs, List.map_map, Function.comp_def]

theorem Hom.kind {A : Algebra α} {B : Algebra β} {f : α → β}
    (H : Hom A B f) (k : Kind) (xs : List α) :
    f (interpretKind A k xs) = interpretKind B k (xs.map f) := by
  have fold (c : String) (xs : List α) (z : α) :
      f (xs.foldr (bin A c) z) = (xs.map f).foldr (bin B c) (f z) :=
    (List.foldr_map_hom (fun x y => (H.binary c x y).symm)).symm
  cases k <;> simp only [interpretKind, H.apply, fold, H.atom, H.numeral]
  rw [pairs_map]
  simp [List.map_map, Function.comp_def, H.apply, H.binary]

mutual

theorem Hom.expr {A : Algebra α} {B : Algebra β} {f : α → β} (H : Hom A B f) :
    ∀ t, f (interpret A t) = interpret B t
  | .bool b => H.atom (boolName b)
  | .numeral n => H.numeral n
  | .constant d => H.atom d.name
  | .call d args => by rw [interpret, H.apply, H.args, interpret]
  | .app k args => by rw [interpret, H.kind, H.args, interpret]

theorem Hom.args {A : Algebra α} {B : Algebra β} {f : α → β} (H : Hom A B f) :
    ∀ ts, (interpretArgs A ts).map f = interpretArgs B ts
  | [] => rfl
  | t :: ts => by rw [interpretArgs, List.map_cons, H.expr, H.args, interpretArgs]

end

/-- A CPC head that can be applied one argument at a time. -/
def ordinaryHead (sig : Scope) (name : String) : Bool :=
  (Cpc.binderShape sig name).isNone && name != "eo::var"

private theorem ordinaryHead_spine {sig : Scope} {name : String}
    (h : ordinaryHead sig name = true) : Problem.Spine sig (.const name) := by
  simpa [ordinaryHead, Problem.Spine, Option.isNone_iff_eq_none] using h

/-- Eunoia syntax for the primitive operations. Nil terminators are the
    Boolean identities or the integer instances of the CPC arithmetic nils. -/
def termAlgebra (sig : Scope) : Algebra (Option Term) where
  atom := fun c => some (.const c)
  numeral := fun n => some (.numeral n)
  apply := fun c xs =>
    if ordinaryHead sig c then
      (Problem.allSome xs).map (applyAll (.const c))
    else none

/-- Meanings of the primitive operations in a model of CPC's operators.
    The quantifier-free fragment only has ordinary applications. -/
def semantics (N : Cpc.Model) (sig : Scope) (I : String → Option N.Val) :
    Algebra (Option N.Val) where
  atom := Cpc.constValue N I
  numeral := fun n => N.numeral n
  apply := fun c xs =>
    if ordinaryHead sig c then Problem.applyAllO N (Cpc.constValue N I c) xs
    else none

theorem eval_hom (N : Cpc.Model) (sig : Scope) (I : String → Option N.Val) :
    Hom (termAlgebra sig) (semantics N sig I) (fun t => t.bind (Cpc.value N sig I .empty)) := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
  intro c xs
  by_cases h : ordinaryHead sig c = true
  · cases hxs : Problem.allSome xs with
    | none =>
      have hn : none ∈ xs.map (fun t => t.bind (Cpc.value N sig I .empty)) := by
        exact List.mem_map_of_mem (Problem.allSome_none hxs)
      simpa [termAlgebra, semantics, h, hxs] using
        (Problem.applyAllO_absorb _ _ _ hn).symm
    | some ts =>
      have hx := Problem.allSome_some hxs
      simp only [termAlgebra, semantics, h, ite_true, hxs, Option.map_some, Option.bind_some]
      rw [hx]
      simpa [List.map_map, Function.comp_def, Cpc.value] using
        (Problem.value_applyAll (N := N) (sig := sig) (I := I)
          (σ := .empty) ts (ordinaryHead_spine h))
  · simp [termAlgebra, semantics, h]

def lowerExpr (sig : Scope) (t : Expr) : Option Term := interpret (termAlgebra sig) t

def eval (N : Cpc.Model) (sig : Scope) (I : String → Option N.Val) (t : Expr) :
    Option N.Val :=
  interpret (semantics N sig I) t

/-- Lowering preserves the value of every successfully lowered typed tree,
    in any interpretation of its declarations and primitive operators. -/
theorem lowerExpr_sound (N : Cpc.Model) (sig : Scope) (I : String → Option N.Val)
    {t : Expr} {lowered : Term} (h : lowerExpr sig t = some lowered) :
    Cpc.value N sig I .empty lowered = eval N sig I t := by
  have he := (eval_hom N sig I).expr t
  change (lowerExpr sig t).bind (Cpc.value N sig I .empty) = eval N sig I t at he
  simpa [h] using he

def BaseSort.cpc (s : BaseSort) : Term := .const s.name

def Decl.cpcType (d : Decl) : Term :=
  d.domain.foldr (fun s acc => app2 "->" s.cpc acc) d.range.cpc

/-- Lower the complete script and check the explicit terms against the CPC
    signature, with the problem's declarations in scope. -/
def lowerScript (sig : Scope) (p : Script) : Option Problem.Problem := do
  if p.declarations.any (fun d => (sig.find d.name).isSome || d.name.startsWith "eo::") then
    none
  else
    let consts := p.declarations.map (fun d => (d.name, d.cpcType))
    let scope := consts.foldl (fun Γ (name, ty) => Γ.declare name (.const none) (some ty)) sig
    let ts ← p.assertions.mapM (lowerExpr sig)
    if ts.all (fun t => scope.typeOf t == some (some (.const "Bool"))) then
      some ⟨consts, ts⟩
    else none

theorem lowerScript_sound (N : Cpc.Model) (sig : Scope) (I : String → Option N.Val)
    {p : Script} {lowered : Problem.Problem} (h : lowerScript sig p = some lowered) :
    lowered.assertions.map (Cpc.value N sig I .empty) = p.assertions.map (eval N sig I) := by
  unfold lowerScript at h
  split at h
  · contradiction
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ts, ht, h⟩ := h
    have hassert : lowered.assertions = ts := by
      split at h
      · exact congrArg Problem.Problem.assertions (Option.some.inj h).symm
      · contradiction
    rw [hassert]
    have map_sound : ∀ es cs, List.mapM (lowerExpr sig) es = some cs →
        cs.map (Cpc.value N sig I .empty) = es.map (eval N sig I) := by
      intro es
      induction es with
      | nil =>
        intro cs hc
        have he : cs = [] := (Option.some.inj hc).symm
        subst cs
        rfl
      | cons e es ih =>
        intro cs hc
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
          pure, Option.some.injEq] at hc
        obtain ⟨c, hce, cs', hcs, rfl⟩ := hc
        simp [lowerExpr_sound N sig I hce, ih cs' hcs]
    exact map_sound p.assertions ts ht

end Noesis.Cvc5
