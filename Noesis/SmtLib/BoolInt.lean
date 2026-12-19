import Noesis.SmtLib

/-!
# The Boolean and integer structure for reference checking

The values are Lean Booleans and mathematical integers. An interpretation
assigns these values to the declared constants. There are no function values.
The reference reader checks the supported arities before using this structure.
-/

namespace Noesis.SmtLib.BoolInt

inductive Ty where
  | bool | int
  deriving DecidableEq

inductive Value where
  | bool (b : Bool)
  | int (n : Int)
  deriving DecidableEq

def Value.ty : Value → Ty
  | .bool _ => .bool
  | .int _ => .int

def sort : Syntax.SortExpr → Option Ty
  | .name "Bool" | .name "|Bool|" => some .bool
  | .name "Int" | .name "|Int|" => some .int
  | _ => none

def booleans (f : Bool → Bool → Bool) (unit : Bool) : List Value → Option Value
  | [] => some (.bool unit)
  | .bool x :: xs => do
    let .bool y ← booleans f unit xs | none
    return .bool (f x y)
  | _ => none

def integers (f : Int → Int → Int) (unit : Int) : List Value → Option Value
  | [] => some (.int unit)
  | .int x :: xs => do
    let .int y ← integers f unit xs | none
    return .int (f x y)
  | _ => none

def op : String → Option (List Value → Option Value)
  | "true" => some fun | [] => some (.bool true) | _ => none
  | "false" => some fun | [] => some (.bool false) | _ => none
  | "not" => some fun | [.bool b] => some (.bool (!b)) | _ => none
  | "and" => some (booleans (· && ·) true)
  | "or" => some (booleans (· || ·) false)
  | "=>" => some fun | [.bool x, .bool y] => some (.bool (!x || y)) | _ => none
  | "+" => some (integers (· + ·) 0)
  | "*" => some (integers (· * ·) 1)
  | "-" => some fun
    | [.int x] => some (.int (-x))
    | [.int x, .int y] => some (.int (x - y))
    | _ => none
  | "=" => some fun
    | [.bool x, .bool y] => some (.bool (decide (x = y)))
    | [.int x, .int y] => some (.bool (decide (x = y)))
    | _ => none
  | "<" => some fun | [.int x, .int y] => some (.bool (decide (x < y))) | _ => none
  | "<=" => some fun | [.int x, .int y] => some (.bool (decide (x ≤ y))) | _ => none
  | ">" => some fun | [.int x, .int y] => some (.bool (decide (x > y))) | _ => none
  | ">=" => some fun | [.int x, .int y] => some (.bool (decide (x ≥ y))) | _ => none
  | _ => none

noncomputable def smt : Structure where
  Val := Value
  Ty := Ty
  sort := sort
  inSort t v := v.ty = t
  bool p := .bool (@decide p (Classical.propDecidable p))
  numeral n := some (.int n)
  op := op
  apply _ _ := none

end Noesis.SmtLib.BoolInt
