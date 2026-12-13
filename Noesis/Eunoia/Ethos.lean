import Noesis.Eunoia

/-!
# Ethos native operators

The native reductions used when reading CPC's signature. Signature-defined
`program`s are elaborated and evaluated by `Noesis.Eunoia`.
-/

namespace Noesis.Eunoia

/-- The value of bits, the most significant first. -/
private def bitsValue (bits : List Bool) : Nat := bits.foldl (fun n b => 2 * n + if b then 1 else 0) 0

/-- `n` modulo `2 ^ w` as `w` bits, the most significant first, as ethos makes a bit-vector. -/
private def toBits (w : Nat) (n : Int) : List Bool :=
  let m := (n % ((2 ^ w : Nat) : Int)).toNat
  (List.range w).reverse.map m.testBit

/-- The Boolean `b`. -/
private def boolTerm (b : Bool) : Term := .const (if b then "true" else "false")

/-- `x` and `y` combined bit-wise by `op`, if they have the same width. -/
private def sameWidth (x y : List Bool) (op : Nat → Nat → Int) : Option Term :=
  if x.length = y.length then some (.binary (toBits x.length (op (bitsValue x) (bitsValue y))))
  else none

/--
What the operator `op` gives the values `args`, as ethos's `Literal::evaluate`
computes it. Nothing means the application is stuck.
-/
private def valueOp : String → List Term → Option Term
  | "eo::not", [.const c] =>
    if c = "true" then some (boolTerm false) else if c = "false" then some (boolTerm true) else none
  | "eo::not", [.binary bs] => some (.binary (bs.map (!·)))
  | "eo::neg", [.numeral n] => some (.numeral (-n))
  | "eo::neg", [.rational n d] => some (.rational (-n) d)
  | "eo::neg", [.binary bs] => some (.binary (toBits bs.length (-(bitsValue bs : Int))))
  | "eo::add", [.numeral a, .numeral b] => some (.numeral (a + b))
  | "eo::add", [.rational a b, .rational c d] => mkRational (a * d + c * b) (b * d)
  | "eo::add", [.binary x, .binary y] => sameWidth x y fun a b => a + b
  | "eo::mul", [.numeral a, .numeral b] => some (.numeral (a * b))
  | "eo::mul", [.rational a b, .rational c d] => mkRational (a * c) (b * d)
  | "eo::mul", [.binary x, .binary y] => sameWidth x y fun a b => a * b
  | "eo::len", [.binary bs] => some (.numeral bs.length)
  | "eo::gt", [.numeral a, .numeral b] => some (boolTerm (decide (a > b)))
  | "eo::gt", [.rational a b, .rational c d] => some (boolTerm (decide (a * d > c * b)))
  | "eo::gt", [.binary x, .binary y] =>
    if x.length = y.length then some (boolTerm (decide (bitsValue x > bitsValue y))) else none
  | "eo::to_bin", [.numeral w, .numeral n] =>
    if 0 ≤ w ∧ w < 2 ^ 32 then some (.binary (toBits w.toNat n)) else none
  | "eo::to_bin", [.numeral w, .binary bs] =>
    if 0 ≤ w ∧ w < 2 ^ 32 then some (.binary (toBits w.toNat (bitsValue bs))) else none
  | _, _ => none

/-- The result of an Ethos primitive on evaluated arguments. String length is
    outside the supported fragment because it depends on Ethos's escape handling. -/
private def reduce : String → (Term → Bool) → List Term → NativeReduction
  | "eo::requires", ready, [t, s, r] =>
    if ready t && ready s && t == s then .reduced r else .stuck
  | "eo::len", _, [.string _] => .unsupported
  | name, _, args =>
    match valueOp name args with
    | some value => .reduced value
    | none => .stuck

private def arity : String → Option Nat
  | "eo::requires" => some 3
  | "eo::not" | "eo::len" | "eo::neg" => some 1
  | "eo::to_bin" | "eo::add" | "eo::mul" | "eo::gt" => some 2
  | _ => none

/-- The initial scope with the Ethos primitives used by the CPC reader. -/
def Scope.builtin : Scope :=
  { Scope.initial with
    find := fun name =>
      if (arity name).isSome then
        some (.const (if name = "eo::add" || name = "eo::mul" then some .leftAssoc else none))
      else Scope.initial.find name
    nativeOperator := fun name => (arity name).map fun n => ⟨n, reduce name⟩ }

end Noesis.Eunoia
