import Noesis.SmtLib.BoolInt
import Noesis.Proof.Cvc5Lowering

/-!
# Interpreting the typed parser's supported operations

The target algebra may contain intermediate values such as curried functions.
Only applications to encoded Booleans and integers need to agree with the
source operations. No hypothesis about membership in function sorts is needed.
-/

namespace Noesis.Cvc5.Reference

open SmtLib.BoolInt

def base : Value → BaseSort
  | .bool _ => .bool
  | .int _ => .int

def arity (k : Kind) (n : Nat) : Bool :=
  match k with
  | .and | .or | .add | .mult => n ≥ 2
  | .not => n == 1
  | .sub => n == 1 || n == 2
  | .neg | .distinct => false
  | _ => n == 2

/-- The primitive equations needed after CPC lowering. -/
structure Operations (A : Algebra α) (e : Value → α) : Prop where
  truth : A.atom "true" = e (.bool true)
  falsity : A.atom "false" = e (.bool false)
  num : ∀ n : Nat, A.numeral n = e (.int n)
  neg : ∀ x, A.apply "not" [e (.bool x)] = e (.bool (!x))
  conj : ∀ x y, A.apply "and" [e (.bool x), e (.bool y)] = e (.bool (x && y))
  disj : ∀ x y, A.apply "or" [e (.bool x), e (.bool y)] = e (.bool (x || y))
  imp : ∀ x y, A.apply "=>" [e (.bool x), e (.bool y)] = e (.bool (!x || y))
  plus : ∀ x y, A.apply "+" [e (.int x), e (.int y)] = e (.int (x + y))
  times : ∀ x y, A.apply "*" [e (.int x), e (.int y)] = e (.int (x * y))
  minus : ∀ x y, A.apply "-" [e (.int x), e (.int y)] = e (.int (x - y))
  opposite : ∀ x, A.apply "-|2" [e (.int x)] = e (.int (-x))
  eqBool : ∀ x y, A.apply "=" [e (.bool x), e (.bool y)] = e (.bool (decide (x = y)))
  eqInt : ∀ x y, A.apply "=" [e (.int x), e (.int y)] = e (.bool (decide (x = y)))
  lt : ∀ x y, A.apply "<" [e (.int x), e (.int y)] = e (.bool (decide (x < y)))
  le : ∀ x y, A.apply "<=" [e (.int x), e (.int y)] = e (.bool (decide (x ≤ y)))
  gt : ∀ x y, A.apply ">" [e (.int x), e (.int y)] = e (.bool (decide (x > y)))
  ge : ∀ x y, A.apply ">=" [e (.int x), e (.int y)] = e (.bool (decide (x ≥ y)))

variable {A : Algebra α} {e : Value → α}

def Represents (A : Algebra α) (e : Value → α) (t : Expr) (v : Value) : Prop :=
  t.sort = base v ∧ interpret A t = e v

@[simp] private theorem bool_int : (BaseSort.bool == BaseSort.int) = false := rfl
@[simp] private theorem int_bool : (BaseSort.int == BaseSort.bool) = false := rfl

private theorem bool_fold (f : Bool → Bool → Bool) (b : Bool) (op : String)
    (h : ∀ x y, A.apply op [e (.bool x), e (.bool y)] = e (.bool (f x y)))
    (vs : List Value) (hv : (vs.map base).all (· == .bool)) :
    ∃ r, booleans f b vs = some (.bool r) ∧
      (vs.map e).foldr (fun x y => A.apply op [x,y]) (e (.bool b)) = e (.bool r) := by
  induction vs with
  | nil => exact ⟨b, rfl, rfl⟩
  | cons x xs ih =>
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hv
    obtain ⟨r, hr, he⟩ := ih hv.2
    cases x with
    | int => simp [base] at hv
    | bool x => exact ⟨f x r, by simp [booleans, hr], by simp only [List.map_cons,
        List.foldr_cons, he, h]⟩

private theorem int_fold (f : Int → Int → Int) (b : Int) (op : String)
    (h : ∀ x y, A.apply op [e (.int x), e (.int y)] = e (.int (f x y)))
    (vs : List Value) (hv : (vs.map base).all (· == .int)) :
    ∃ r, integers f b vs = some (.int r) ∧
      (vs.map e).foldr (fun x y => A.apply op [x,y]) (e (.int b)) = e (.int r) := by
  induction vs with
  | nil => exact ⟨b, rfl, rfl⟩
  | cons x xs ih =>
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hv
    obtain ⟨r, hr, he⟩ := ih hv.2
    cases x with
    | bool => simp [base] at hv
    | int x => exact ⟨f x r, by simp [integers, hr], by simp only [List.map_cons,
        List.foldr_cons, he, h]⟩

theorem interpretArgs_map (A : Algebra α) :
    ∀ ts, interpretArgs A ts = ts.map (interpret A)
  | [] => rfl
  | t :: ts => by rw [interpretArgs, List.map_cons, interpretArgs_map A]

theorem ofSymbol_eq {x k} (h : Kind.ofSymbol x = some k) : x = k.symbol := by
  unfold Kind.ofSymbol at h
  split at h <;> cases h <;> rfl

private theorem binary_shape (k : Kind) (a b : Expr) : shape k [a,b] = .app k [a,b] := by
  cases k <;> rfl

theorem operation (H : Operations A e) (k : Kind) (ts : List Expr) (vs : List Value)
    (hs : ts.map Expr.sort = vs.map base)
    (hi : ts.map (interpret A) = vs.map e)
    (har : arity k ts.length) (hc : checkArguments k (ts.map Expr.sort)) :
    ∃ v, (op k.symbol).bind (· vs) = some v ∧ Represents A e (shape k ts) v := by
  have hlen : ts.length = vs.length := by simpa using congrArg List.length hs
  rw [hs] at hc
  match ts, vs with
  | [], _ => cases k <;> simp [arity] at har
  | _ :: _, [] => simp at hlen
  | [t], [v] =>
    cases k <;> cases v <;>
      simp_all [arity, checkArguments, base, shape, shapeWith, Kind.symbol, op, Represents,
        Expr.sort, interpret, interpretArgs, interpretKind, Kind.sort, H.neg, H.opposite]
  | a :: b :: ts, x :: y :: vs =>
    have hbool (k : Kind) (f : Bool → Bool → Bool) (unit : Bool)
        (hop : op k.symbol = some (booleans f unit))
        (hshape : shape k (a :: b :: ts) = .app k (a :: b :: ts))
        (ht : k.sort = .bool)
        (hsem : ∀ zs, interpretKind A k zs =
          zs.foldr (fun x y => A.apply k.symbol [x,y]) (e (.bool unit)))
        (hf : ∀ x y, A.apply k.symbol [e (.bool x), e (.bool y)] = e (.bool (f x y)))
        (hall : ((x :: y :: vs).map base).all (· == .bool)) :
        ∃ v, (op k.symbol).bind (· (x :: y :: vs)) = some v ∧
          Represents A e (shape k (a :: b :: ts)) v := by
      obtain ⟨v, hv, he⟩ := bool_fold f unit _ hf _ hall
      exact ⟨.bool v, by rw [hop]; exact hv, by rw [hshape]; exact ht,
        by rw [hshape, interpret, interpretArgs_map, hi, hsem]; exact he⟩
    have hint (k : Kind) (f : Int → Int → Int) (unit : Int)
        (hop : op k.symbol = some (integers f unit))
        (ht : k.sort = .int)
        (hsem : ∀ zs, interpretKind A k zs =
          zs.foldr (fun x y => A.apply k.symbol [x,y]) (e (.int unit)))
        (hf : ∀ x y, A.apply k.symbol [e (.int x), e (.int y)] = e (.int (f x y)))
        (hall : ((x :: y :: vs).map base).all (· == .int))
        (hshape : shape k (a :: b :: ts) = .app k (a :: b :: ts)) :
        ∃ v, (op k.symbol).bind (· (x :: y :: vs)) = some v ∧
          Represents A e (shape k (a :: b :: ts)) v := by
      obtain ⟨v, hv, he⟩ := int_fold f unit _ hf _ hall
      exact ⟨.int v, by rw [hop]; exact hv, by rw [hshape]; exact ht,
        by rw [hshape, interpret, interpretArgs_map, hi, hsem]; exact he⟩
    cases k
    case and =>
      exact hbool .and (· && ·) true rfl rfl rfl
        (fun _ => by rw [interpretKind, H.truth]; rfl) H.conj hc
    case or =>
      exact hbool .or (· || ·) false rfl rfl rfl
        (fun _ => by rw [interpretKind, H.falsity]; rfl) H.disj hc
    case add =>
      exact hint .add (· + ·) 0 rfl rfl
        (fun _ => by rw [interpretKind, H.num]; rfl) H.plus hc rfl
    case mult =>
      exact hint .mult (· * ·) 1 rfl rfl
        (fun _ => by rw [interpretKind, H.num]; rfl) H.times hc rfl
    all_goals
      clear hbool hint
      cases ts <;> cases vs <;> simp [arity] at har hlen
      all_goals
        cases x <;> cases y <;>
          simp_all [checkArguments, base, binary_shape, Kind.symbol, op, Represents,
            Expr.sort, interpret, interpretArgs, interpretKind, Kind.sort, H.imp, H.minus,
            H.eqBool, H.eqInt, H.le, H.lt, H.ge, H.gt]
  | [_], _ :: _ :: _ | _ :: _ :: _, [_] => simp at hlen

end Noesis.Cvc5.Reference
