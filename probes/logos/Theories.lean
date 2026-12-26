import Noesis.SmtLib
import Cpc.SmtModel

/-!
# The SMT-LIB theories, as Logos defines them

An SMT-LIB structure for each Logos model. Its values, its sorts and its
operators are Logos's: `bvadd` is `__smtx_model_eval_bvadd`. What Noesis still
says itself is how a file is read: its characters, names, scopes, binders,
numbers of arguments, literals and sort declarations.

`SmtLib.BoolInt.smt` defines the Booleans and integers without Logos. This
structure covers more theories, and trusts Logos's definitions of them.

A problem is satisfiable when some well-formed Logos model satisfies it. The model
fixes the elements of each declared sort, the functions there are, and what
`(div x 0)`, `(/ x 0)` and an out-of-bounds `seq.nth` are. Every choice of those is
some model, as SMT-LIB asks.

**Numerals in real positions.** In a logic with no integers, SMT-LIB writes `1` for
the real, and `Syntax.resolve` has put `1.0` for it. With integers, `(< x 1)` for a real `x`
is not well sorted, but solvers accept it. Here an integer is read as a real where a real is
needed: with a real argument of the same arithmetic operator, `=`, `distinct` or `ite`; in
`/`; as an argument of a function, or an index or element of an array, of reals; and as the
result of a `define-fun` of sort `Real`.

**Datatypes.** What a selector gives for a value of another constructor is also the
model's choice. Logos's terms have the datatypes of a block in an order, which has no meaning.
So a problem is satisfiable, or not, with *some* order that Logos calls well formed
(`BlockOrder`).

**Instances.** Logos has no datatypes with parameters: `(List Int)` is a datatype of its own,
with a numbered name. A declared sort of a sort has a number too. No answer depends on the
numbers, so a problem is satisfiable, or not, with *some* list of instances that fits the file's
declarations (`Syntax.Instance`). An instance missing from the list leaves the terms that need
it with no value, and then the problem has no answer: a quantifier here has no value if its
body has none.

**Tuples.** `(Tuple Int Bool)`, which cvc5 adds to SMT-LIB, is a datatype with one constructor.

Not covered: `lambda` and constant arrays.
-/

namespace Noesis.LogosTheories

-- `BlockOrder` is an instance with no parameters, so it is given wherever it is needed.
set_option linter.concreteInstances false

open Smtm SmtEval
open SmtLib (Literal Structure symbolName numeralValue literalValue)
open SmtLib.Syntax (SortExpr)

/-! ## Sorts -/

/-- The symbol named `x`, as a file writes it: with bars, if it needs them. -/
def quoted (x : String) : String :=
  let plain (c : Char) := c.isAlphanum || "~!@$%^&*_-+=<>.?/".contains c
  if x.toList.all plain && symbolName x = some x then x else s!"|{x}|"

/-- The name of a datatype in Logos's terms. Those of instances (`Syntax.Instance.name`) begin
with a dot. Another dot goes before a dot that a symbol begins with. -/
def datatypeName (x : String) : native_String :=
  match x.splitOn "|" with
  | [number, x] => native_string_lit s!".par_{number}_{quoted x}"
  | _ => native_string_lit (if x.startsWith "." then "." ++ quoted x else quoted x)

/-- The name that Logos gives the datatypes of tuples. A symbol that begins with `@` is
reserved, so a file declares none. -/
def tupleName : native_String := native_string_lit "@Tuple"

/-- The declaration of the tuples with components of the sorts `Ts`. -/
def tupleBlock (Ts : List SmtType) : SmtDatatypeDecl :=
  .cons tupleName (.sum (Ts.foldr .cons .unit) .null) .nil

/-- How Logos's terms list the datatypes of a block, given in the order of the file. Each must
have a value whose fields need only the ones after it. Often several orders do, and checkers
choose different ones. `sort` below refuses an order that does not. -/
class BlockOrder where
  order : List (native_String × SmtDatatype) → List (native_String × SmtDatatype)
  perm : ∀ block, (order block).Perm block

section

variable [BlockOrder]

/-- A sort expression's sort. `sort` below adds that Logos calls it well formed. -/
def readSort : SortExpr → Option SmtType
  | .app "->" args => do functionSort (← readSorts args)
  | .name x => do
    match ← symbolName x with
    | "Bool" => some .Bool
    | "Int" => some .Int
    | "Real" => some .Real
    | "String" => some (.Seq .Char)
    | "RegLan" => some .RegLan
    | "UnitTuple" => some (.Datatype tupleName (tupleBlock []))
    | _ => none
  | .indexed "BitVec" [w] => do
    let w ← numeralValue w
    if w = 0 then none else some (.BitVec w)
  | .app "Array" [i, e] => do return .Map (← readSort i) (← readSort e)
  | .app "Seq" [e] => do return .Seq (← readSort e)
  | .app "Set" [e] => do return .Set (← readSort e)
  | .app "Tuple" args => do return .Datatype tupleName (tupleBlock (← readSorts args))
  | .declared n => some (.USort (n + 1))
  | .datatype x block => do
    if x.startsWith "@" then none else
    let block := BlockOrder.order (← readBlock block)
    return .Datatype (datatypeName x) (block.foldr (fun d => .cons d.1 d.2) .nil)
  | .member x => some (.TypeRef (datatypeName x))
  | _ => none
where
  readBlock : List (String × List (List SortExpr)) → Option (List (native_String × SmtDatatype))
    | [] => some []
    | (x, cs) :: rest => do
      return (datatypeName x, ← readConstructors cs) :: (← readBlock rest)
  readConstructors : List (List SortExpr) → Option SmtDatatype
    | [] => some .null
    | c :: cs => do return .sum ((← readSorts c).foldr .cons .unit) (← readConstructors cs)
  readSorts : List SortExpr → Option (List SmtType)
    | [] => some []
    | s :: ss => do return (← readSort s) :: (← readSorts ss)
  /-- `(-> A B C)` is the sort of functions from `A` to `(-> B C)`. -/
  functionSort : List SmtType → Option SmtType
    | [A, B] => some (.FunType A B)
    | A :: B :: C :: rest => (functionSort (B :: C :: rest)).map (.FunType A)
    | _ => none

def sort (s : SortExpr) : Option SmtType := do
  let T ← readSort s
  if __smtx_type_wf T then some T else none

end

/-- The values of a sort in a model. Logos has one canonical value for each
array, set, and element of a declared sort. -/
def InSort (M : SmtModel) (T : SmtType) (v : SmtValue) : Prop :=
  __smtx_typeof_value v = T ∧ __smtx_value_canonical M.usortDom v = true

/-! ## Operators -/

/-- What an operator means: its value, given the model and its arguments' values.
It has none if there are too many or too few arguments. -/
abbrev Meaning := SmtModel → List SmtValue → Option SmtValue

/-- `v`, if it has a sort. Logos gives an operator used outside its sorts a value with none. -/
def value? (v : SmtValue) : Option SmtValue :=
  if __smtx_typeof_value v = .None then none else some v

/-- Combine arguments two at a time: `(((a - b) - c) - d)`. -/
def leftAssoc (f : α → α → α) : List α → Option α
  | a :: b :: rest => some (rest.foldl f (f a b))
  | _ => none

/-- `(a => (b => (c => d)))` -/
def rightAssoc (f : α → α → α) : List α → Option α
  | [a, b] => some (f a b)
  | a :: b :: c :: rest => (rightAssoc f (b :: c :: rest)).map (f a)
  | _ => none

/-- `(and (= a b) (and (= b c) true))`, but just `(= a b)` for two arguments. -/
def chainable (f and : α → α → α) (yes : α) : List α → Option α
  | [a, b] => some (f a b)
  | a :: b :: c :: rest => some (links (a :: b :: c :: rest))
  | _ => none
where
  links : List α → α
    | a :: b :: rest => and (f a b) (links (b :: rest))
    | _ => yes

/-- Every two arguments are related by `f`, for `distinct`. -/
def pairwise (f and : α → α → α) (yes : α) : List α → Option α
  | a :: b :: rest => some (all (a :: b :: rest))
  | _ => none
where
  all : List α → α
    | a :: rest => and (rest.foldr (fun b acc => and (f a b) acc) yes) (all rest)
    | [] => yes

/-- `(a + (b + (c + 0)))`: two or more arguments and the operator's unit, which
may depend on the sort of the first. -/
def withUnit (f : α → α → α) (unit : α → α) : List α → Option α
  | a :: b :: rest => some ((a :: b :: rest).foldr f (unit a))
  | _ => none

def constant (v : SmtValue) : Meaning := fun _ => fun | [] => some v | _ => none

/-- An operator whose meaning depends on the model. -/
def unaryIn (f : SmtModel → SmtValue → SmtValue) : Meaning :=
  fun M => fun | [a] => some (f M a) | _ => none

def binaryIn (f : SmtModel → SmtValue → SmtValue → SmtValue) : Meaning :=
  fun M => fun | [a, b] => some (f M a b) | _ => none

abbrev unary (f : SmtValue → SmtValue) : Meaning := unaryIn fun _ => f

def binary (f : SmtValue → SmtValue → SmtValue) : Meaning := binaryIn fun _ => f

def ternary (f : SmtValue → SmtValue → SmtValue → SmtValue) : Meaning :=
  fun _ => fun | [a, b, c] => some (f a b c) | _ => none

def left (f : SmtValue → SmtValue → SmtValue) : Meaning := fun _ => leftAssoc f

def right (f : SmtValue → SmtValue → SmtValue) : Meaning := fun _ => rightAssoc f

def chain (f : SmtValue → SmtValue → SmtValue) : Meaning :=
  fun _ => chainable f __smtx_model_eval_and (.Boolean true)

/-- `unit T` is the operator's unit when its first argument is of sort `T`. -/
def nary (f : SmtValue → SmtValue → SmtValue) (unit : SmtType → SmtValue) : Meaning :=
  fun _ => withUnit f fun v => unit (__smtx_typeof_value v)

/-- Solvers read `(and a)` as `a`, though SMT-LIB asks for two arguments. This is for the
operators where they do, and `T` is a sort of their arguments. -/
def orOne (T : SmtType → Bool) (f : Meaning) : Meaning := fun M => fun
  | [a] => if T (__smtx_typeof_value a) then some a else none
  | vs => f M vs

def isBool : SmtType → Bool | .Bool => true | _ => false

def isNumber : SmtType → Bool | .Int | .Real => true | _ => false

/-! ### Mixed arithmetic -/

def isReal (v : SmtValue) : Bool := __smtx_typeof_value v = .Real

/-- An integer read as a real. -/
noncomputable def toReal : SmtValue → SmtValue
  | .Numeral n => .Real (native_int_to_real n)
  | v => v

/-- An operator whose integer arguments are read as reals if any argument is real. -/
noncomputable def arith (f : Meaning) : Meaning := fun M vs =>
  f M (if vs.any isReal then vs.map toReal else vs)

/-- A value where one of sort `T` is needed. -/
noncomputable def cast (T : SmtType) (v : SmtValue) : SmtValue := if T = .Real then toReal v else v

/-! ### Operators that Logos's evaluator writes out, or that CPC defines -/

noncomputable section

def div (M : SmtModel) (a b : SmtValue) : SmtValue :=
  __smtx_model_eval_ite (__smtx_model_eval_eq b (.Numeral 0))
    (__smtx_model_eval_apply M (native_model_lookup M native_div_by_zero_id (.FunType .Int .Int)) a)
    (__smtx_model_eval_div_total a b)

def mod (M : SmtModel) (a b : SmtValue) : SmtValue :=
  __smtx_model_eval_ite (__smtx_model_eval_eq b (.Numeral 0))
    (__smtx_model_eval_apply M (native_model_lookup M native_mod_by_zero_id (.FunType .Int .Int)) a)
    (__smtx_model_eval_mod_total a b)

/-- Division of reals. -/
def divide (M : SmtModel) (a b : SmtValue) : SmtValue :=
  let a := __smtx_to_real_coerce a
  let b := __smtx_to_real_coerce b
  __smtx_model_eval_ite (__smtx_model_eval_eq b (.Real (native_mk_real 0 1)))
    (__smtx_model_eval_apply M
      (native_model_lookup M native_qdiv_by_zero_id (.FunType .Real .Real)) a)
    (__smtx_model_eval_qdiv_total a b)

/-- `ite`, where one branch may be an integer and the other a real. -/
def ite : Meaning := fun M => fun
  | c :: branches => arith (binary (__smtx_model_eval_ite c)) M branches
  | _ => none

/-- `(- a)` and `(- a b ...)` -/
def minus : Meaning := fun _ => fun
  | [a] => some (__smtx_model_eval_uneg a)
  | vs => leftAssoc __smtx_model_eval__ vs

def select (a i : SmtValue) : SmtValue :=
  match __smtx_typeof_value a with
  | .Map T _ => __smtx_model_eval_select a (cast T i)
  | _ => .NotValue

def store (a i e : SmtValue) : SmtValue :=
  match __smtx_typeof_value a with
  | .Map T U => __smtx_model_eval_store a (cast T i) (cast U e)
  | _ => .NotValue

/-- Apply a function to one argument. -/
def applyOne (M : SmtModel) (f v : SmtValue) : Option SmtValue :=
  match __smtx_typeof_value f with
  | .FunType T _ => value? (__smtx_model_eval_apply M f (cast T v))
  | _ => none

def isPow2 (a : SmtValue) : SmtValue :=
  __smtx_model_eval_and (__smtx_model_eval_geq a (.Numeral 0))
    (__smtx_model_eval_eq a (__smtx_model_eval_int_pow2 (__smtx_model_eval_int_log2 a)))

def differ (a b : SmtValue) : SmtValue := __smtx_model_eval_not (__smtx_model_eval_eq a b)

/-- The value `n w` of the bit-vectors of width `w`. -/
def bits (n : Nat → Int) : SmtType → SmtValue
  | .BitVec w => .Binary w (n w)
  | _ => .NotValue

/-- The number `n` of an arithmetic sort. -/
def number (n : Int) : SmtType → SmtValue
  | .Int => .Numeral n
  | .Real => .Real (native_rat_to_real n)
  | _ => .NotValue

def emptySeq : SmtType → SmtValue
  | .Seq T => .Seq (.empty T)
  | _ => .NotValue

def emptySet : SmtType → SmtValue
  | .Set T => .Set (.default T (.Boolean false))
  | _ => .NotValue

def seqUnit (a : SmtValue) : SmtValue := .Seq (.cons a (.empty (__smtx_typeof_value a)))

/-- Whether every bit is 1, as one bit. -/
def reduceAnd (a : SmtValue) : SmtValue :=
  __smtx_model_eval_bvcomp a (__smtx_model_eval_bvnot (bits (fun _ => 0) (__smtx_typeof_value a)))

/-- Whether some bit is 1, as one bit. -/
def reduceOr (a : SmtValue) : SmtValue :=
  __smtx_model_eval_bvnot (__smtx_model_eval_bvcomp a (bits (fun _ => 0) (__smtx_typeof_value a)))

/-- A truth value as one bit. -/
def asBit (a : SmtValue) : SmtValue := __smtx_model_eval_ite a (.Binary 1 1) (.Binary 1 0)

/-- Some element of a set. Which one, and what it is for an empty set, is Logos's choice. -/
def choose (M : SmtModel) (s : SmtValue) : SmtValue :=
  __smtx_map_diff M s (emptySet (__smtx_typeof_value s))

/-! ### Datatypes -/

/-- The sorts of the fields of constructor `i`. -/
def fieldSorts (x : native_String) (block : SmtDatatypeDecl) (i : Nat) : List SmtType :=
  arguments (__smtx_typeof_dt_cons_rec (.Datatype x block)
    (__smtx_dt_resolve (__smtx_dd_lookup x block) block) i)
where
  arguments : SmtType → List SmtType
    | .DtcAppType A B => A :: arguments B
    | _ => []

/-- An operator on values of the sort `T`. -/
def ofSort (T : SmtType) (f : SmtValue → SmtValue) (v : SmtValue) : SmtValue :=
  if __smtx_typeof_value v = T then f v else .NotValue

/-- `v` with the value `u` for field `j`, if constructor `i` made it. -/
def update (M : SmtModel) (x : native_String) (block : SmtDatatypeDecl) (i j : Nat)
    (v u : SmtValue) : SmtValue :=
  let sorts := fieldSorts x block i
  let fields := (List.range sorts.length).map fun k =>
    if k = j then u else __smtx_model_eval_dt_sel M x block i k v
  if __smtx_typeof_value v = .Datatype x block ∧ sorts[j]? = some (__smtx_typeof_value u) then
    __smtx_model_eval_ite (__smtx_model_eval_dt_tester x block i v)
      (fields.foldl (__smtx_model_eval_apply M) (.DtCons x block i)) v
  else .NotValue

def datatypeOp : SmtType → SmtLib.DatatypeOp → Meaning
  | .Datatype x block, .constructor i => fun M vs =>
    let sorts := fieldSorts x block i
    if vs.length = sorts.length then
      some ((List.zipWith cast sorts vs).foldl (__smtx_model_eval_apply M) (.DtCons x block i))
    else none
  | .Datatype x block, .tester i =>
    unary (ofSort (.Datatype x block) (__smtx_model_eval_dt_tester x block i))
  | .Datatype x block, .selector i j =>
    unaryIn fun M => ofSort (.Datatype x block) (__smtx_model_eval_dt_sel M x block i j)
  | .Datatype x block, .updater i j => binaryIn fun M => update M x block i j
  | _, _ => fun _ _ => none

/-- Whether the datatype `T` is an instance that an operator can be used for, given the sorts of
the arguments: a constructor needs those of its fields, and the others one of `T`. -/
def usable (op : SmtLib.DatatypeOp) (Us : List SmtType) (T : SmtType) : Bool :=
  match T, op with
  | .Datatype x block, .constructor i => fieldSorts x block i = Us
  | _, _ => Us.head? = some T

/-- An operator of a datatype with parameters, whose instances are `Ts`. SMT-LIB asks for
`(as nil (List Int))` if the arguments do not say which instance it is. -/
def instanceOp (Ts : List SmtType) (op : SmtLib.DatatypeOp) : Meaning := fun M vs =>
  match Ts.filter (usable op (vs.map __smtx_typeof_value)) with
  | [T] => datatypeOp T op M vs
  | _ => none

/-- `(tuple a b)` -/
def tuple : Meaning := fun M vs =>
  if vs.isEmpty then none else
    some (vs.foldl (__smtx_model_eval_apply M)
      (.DtCons tupleName (tupleBlock (vs.map __smtx_typeof_value)) 0))

/-- An operator on component `i` of a tuple. -/
def ofTuple (i : Nat) (op : SmtLib.DatatypeOp) : Meaning := fun M vs =>
  match vs.head?.map __smtx_typeof_value with
  | some (.Datatype x block) =>
    if x = tupleName ∧ i < (fieldSorts x block 0).length then
      datatypeOp (.Datatype x block) op M vs
    else none
  | _ => none

/-- The operators that are symbols. -/
def operators : List (String × Meaning) := [
  -- Core
  ("true", constant (.Boolean true)),
  ("false", constant (.Boolean false)),
  ("not", unary __smtx_model_eval_not),
  ("and", orOne isBool (nary __smtx_model_eval_and fun _ => .Boolean true)),
  ("or", orOne isBool (nary __smtx_model_eval_or fun _ => .Boolean false)),
  ("=>", right __smtx_model_eval_imp),
  ("xor", left __smtx_model_eval_xor),
  ("=", arith (chain __smtx_model_eval_eq)),
  ("distinct", arith fun _ => pairwise differ __smtx_model_eval_and (.Boolean true)),
  ("ite", ite),
  -- Integers and reals
  ("+", orOne isNumber (arith (nary __smtx_model_eval_plus (number 0)))),
  ("*", orOne isNumber (arith (nary __smtx_model_eval_mult (number 1)))),
  ("-", arith minus),
  ("<", arith (chain __smtx_model_eval_lt)),
  ("<=", arith (chain __smtx_model_eval_leq)),
  (">", arith (chain __smtx_model_eval_gt)),
  (">=", arith (chain __smtx_model_eval_geq)),
  ("/", fun M vs => leftAssoc (divide M) (vs.map toReal)),
  ("div", fun M => leftAssoc (div M)),
  ("mod", binaryIn mod),
  ("div_total", binary __smtx_model_eval_div_total),
  ("mod_total", binary __smtx_model_eval_mod_total),
  ("/_total", binary __smtx_model_eval_qdiv_total),
  ("abs", unary __smtx_model_eval_abs),
  ("to_real", unary __smtx_to_real_coerce),
  ("to_int", unary __smtx_model_eval_to_int),
  ("is_int", unary __smtx_model_eval_is_int),
  ("int.pow2", unary __smtx_model_eval_int_pow2),
  ("int.log2", unary __smtx_model_eval_int_log2),
  ("int.ispow2", unary isPow2),
  -- Arrays
  ("select", binary select),
  ("store", ternary store),
  -- Bit-vectors
  ("concat", nary __smtx_model_eval_concat fun _ => .Binary 0 0),
  ("bvnot", unary __smtx_model_eval_bvnot),
  ("bvneg", unary __smtx_model_eval_bvneg),
  ("bvand", nary __smtx_model_eval_bvand (bits fun w => 2 ^ w - 1)),
  ("bvor", nary __smtx_model_eval_bvor (bits fun _ => 0)),
  ("bvxor", nary __smtx_model_eval_bvxor (bits fun _ => 0)),
  ("bvadd", nary __smtx_model_eval_bvadd (bits fun _ => 0)),
  ("bvmul", nary __smtx_model_eval_bvmul (bits fun w => 1 % 2 ^ w)),
  ("bvnand", binary __smtx_model_eval_bvnand),
  ("bvnor", binary __smtx_model_eval_bvnor),
  ("bvxnor", binary __smtx_model_eval_bvxnor),
  ("bvcomp", binary __smtx_model_eval_bvcomp),
  ("bvsub", binary __smtx_model_eval_bvsub),
  ("bvudiv", binary __smtx_model_eval_bvudiv),
  ("bvurem", binary __smtx_model_eval_bvurem),
  ("bvsdiv", binary __smtx_model_eval_bvsdiv),
  ("bvsrem", binary __smtx_model_eval_bvsrem),
  ("bvsmod", binary __smtx_model_eval_bvsmod),
  ("bvshl", binary __smtx_model_eval_bvshl),
  ("bvlshr", binary __smtx_model_eval_bvlshr),
  ("bvashr", binary __smtx_model_eval_bvashr),
  ("bvule", binary __smtx_model_eval_bvule),
  ("bvugt", binary __smtx_model_eval_bvugt),
  ("bvuge", binary __smtx_model_eval_bvuge),
  ("bvslt", binary __smtx_model_eval_bvslt),
  ("bvsle", binary __smtx_model_eval_bvsle),
  ("bvsgt", binary __smtx_model_eval_bvsgt),
  ("bvsge", binary __smtx_model_eval_bvsge),
  ("bvuaddo", binary __smtx_model_eval_bvuaddo),
  ("bvsaddo", binary __smtx_model_eval_bvsaddo),
  ("bvumulo", binary __smtx_model_eval_bvumulo),
  ("bvsmulo", binary __smtx_model_eval_bvsmulo),
  ("bvusubo", binary __smtx_model_eval_bvusubo),
  ("bvssubo", binary __smtx_model_eval_bvssubo),
  ("bvsdivo", binary __smtx_model_eval_bvsdivo),
  ("bvult", chain __smtx_model_eval_bvult),
  ("bvnego", unary __smtx_model_eval_bvnego),
  ("bvultbv", binary fun a b => asBit (__smtx_model_eval_bvult a b)),
  ("bvsltbv", binary fun a b => asBit (__smtx_model_eval_bvslt a b)),
  ("bvite", ternary fun c => __smtx_model_eval_ite (__smtx_model_eval_eq c (.Binary 1 1))),
  ("bvredand", unary reduceAnd),
  ("bvredor", unary reduceOr),
  ("ubv_to_int", unary __smtx_model_eval_ubv_to_int),
  ("bv2nat", unary __smtx_model_eval_ubv_to_int),
  ("sbv_to_int", unary __smtx_model_eval_sbv_to_int),
  -- Strings
  ("str.++", nary __smtx_model_eval_str_concat emptySeq),
  ("str.len", unary __smtx_model_eval_str_len),
  ("str.substr", ternary __smtx_model_eval_str_substr),
  ("str.at", binary __smtx_model_eval_str_at),
  ("str.contains", binary __smtx_model_eval_str_contains),
  ("str.prefixof", binary __smtx_model_eval_str_prefixof),
  ("str.suffixof", binary __smtx_model_eval_str_suffixof),
  ("str.indexof", ternary __smtx_model_eval_str_indexof),
  ("str.replace", ternary __smtx_model_eval_str_replace),
  ("str.replace_all", ternary __smtx_model_eval_str_replace_all),
  ("str.update", ternary __smtx_model_eval_str_update),
  ("str.rev", unary __smtx_model_eval_str_rev),
  ("str.to_lower", unary __smtx_model_eval_str_to_lower),
  ("str.to_upper", unary __smtx_model_eval_str_to_upper),
  ("str.is_digit", unary __smtx_model_eval_str_is_digit),
  ("str.to_code", unary __smtx_model_eval_str_to_code),
  ("str.from_code", unary __smtx_model_eval_str_from_code),
  ("str.to_int", unary __smtx_model_eval_str_to_int),
  ("str.from_int", unary __smtx_model_eval_str_from_int),
  ("str.<", binary __smtx_model_eval_str_lt),
  ("str.<=", binary __smtx_model_eval_str_leq),
  -- Regular expressions
  ("str.to_re", unary __smtx_model_eval_str_to_re),
  ("str.in_re", binary __smtx_model_eval_str_in_re),
  ("str.replace_re", ternary __smtx_model_eval_str_replace_re),
  ("str.replace_re_all", ternary __smtx_model_eval_str_replace_re_all),
  ("str.indexof_re", ternary __smtx_model_eval_str_indexof_re),
  ("re.none", constant (.RegLan native_re_none)),
  ("re.all", constant (.RegLan native_re_all)),
  ("re.allchar", constant (.RegLan native_re_allchar)),
  ("re.++", nary __smtx_model_eval_re_concat
    fun _ => __smtx_model_eval_str_to_re (emptySeq (.Seq .Char))),
  ("re.union", nary __smtx_model_eval_re_union fun _ => .RegLan native_re_none),
  ("re.inter", nary __smtx_model_eval_re_inter fun _ => .RegLan native_re_all),
  ("re.*", unary __smtx_model_eval_re_mult),
  ("re.+", unary __smtx_model_eval_re_plus),
  ("re.opt", unary __smtx_model_eval_re_opt),
  ("re.comp", unary __smtx_model_eval_re_comp),
  ("re.diff", left __smtx_model_eval_re_diff),
  ("re.range", binary __smtx_model_eval_re_range),
  -- Sequences
  ("seq.unit", unary seqUnit),
  ("seq.nth", binaryIn __smtx_seq_nth),
  ("seq.++", nary __smtx_model_eval_str_concat emptySeq),
  ("seq.len", unary __smtx_model_eval_str_len),
  ("seq.extract", ternary __smtx_model_eval_str_substr),
  ("seq.at", binary __smtx_model_eval_str_at),
  ("seq.contains", binary __smtx_model_eval_str_contains),
  ("seq.prefixof", binary __smtx_model_eval_str_prefixof),
  ("seq.suffixof", binary __smtx_model_eval_str_suffixof),
  ("seq.indexof", ternary __smtx_model_eval_str_indexof),
  ("seq.replace", ternary __smtx_model_eval_str_replace),
  ("seq.replace_all", ternary __smtx_model_eval_str_replace_all),
  ("seq.update", ternary __smtx_model_eval_str_update),
  ("seq.rev", unary __smtx_model_eval_str_rev),
  -- Sets
  ("set.singleton", unary __smtx_model_eval_set_singleton),
  ("set.union", binary __smtx_model_eval_set_union),
  ("set.inter", binary __smtx_model_eval_set_inter),
  ("set.minus", binary __smtx_model_eval_set_minus),
  ("set.member", binary __smtx_model_eval_set_member),
  ("set.subset", binary __smtx_model_eval_set_subset),
  ("set.insert", right
    fun a => __smtx_model_eval_set_union (__smtx_model_eval_set_singleton a)),
  ("set.is_empty", unary
    fun s => __smtx_model_eval_eq s (emptySet (__smtx_typeof_value s))),
  ("set.choose", unaryIn choose),
  ("set.is_singleton", unaryIn
    fun M s => __smtx_model_eval_eq s (__smtx_model_eval_set_singleton (choose M s))),
  -- Tuples
  ("tuple", tuple),
  ("tuple.unit", constant (.DtCons tupleName (tupleBlock []) 0))]

end

/-- An indexed operator takes its indices as numerals. -/
def numerals (indices : List String) : Option (List Int) :=
  indices.mapM fun i => (numeralValue i).map Int.ofNat

/-- The width and value of the constant `(_ bvN w)`. -/
def bvConstant (x : String) (indices : List String) : Option (Nat × Nat) := do
  let [w] := indices | none
  if ¬ x.startsWith "bv" then none else
  let n ← numeralValue (String.ofList (x.toList.drop 2))
  let w ← numeralValue w
  if 0 < w ∧ n < 2 ^ w then some (w, n) else none

/-- The code point of the character `(_ char #x41)`. -/
def charConstant (indices : List String) : Option Nat := do
  let [c] := indices | none
  let .bits _ n ← literalValue c | none
  if n < 0x30000 then some n else none

/-- The operators `(_ f i ...)`. -/
noncomputable def indexed (f : String) (indices : List String) : Option Meaning := do
  match ← symbolName f, numerals indices with
  | "extract", some [i, j] =>
    some (unary (__smtx_model_eval_extract (.Numeral i) (.Numeral j)))
  | "repeat", some [i] => some (unary (__smtx_model_eval_repeat (.Numeral i)))
  | "zero_extend", some [i] => some (unary (__smtx_model_eval_zero_extend (.Numeral i)))
  | "sign_extend", some [i] => some (unary (__smtx_model_eval_sign_extend (.Numeral i)))
  | "rotate_left", some [i] => some (unary (__smtx_model_eval_rotate_left (.Numeral i)))
  | "rotate_right", some [i] => some (unary (__smtx_model_eval_rotate_right (.Numeral i)))
  | "int_to_bv", some [i] => some (unary (__smtx_model_eval_int_to_bv (.Numeral i)))
  | "int2bv", some [i] => some (unary (__smtx_model_eval_int_to_bv (.Numeral i)))
  | "divisible", some [i] =>
    if i = 0 then none else some (unary (__smtx_model_eval_divisible (.Numeral i)))
  | "re.^", some [i] => some (unary (__smtx_model_eval_re_exp (.Numeral i)))
  | "re.loop", some [i, j] =>
    some (unary (__smtx_model_eval_re_loop (.Numeral i) (.Numeral j)))
  | "tuple.select", some [i] => some (ofTuple i.toNat (.selector 0 i.toNat))
  | "tuple.update", some [i] => some (ofTuple i.toNat (.updater 0 i.toNat))
  | "char", _ => (charConstant indices).map fun n => constant (.Seq (native_pack_string [n]))
  | x, _ => (bvConstant x indices).map fun (w, n) => constant (.Binary w n)

/-- The operators `(as f S)`: the empty sequence and the empty set of a sort. -/
def qualified (f : String) (T : SmtType) : Option Meaning := do
  match ← symbolName f, T with
  | "seq.empty", .Seq _ => some (constant (emptySeq T))
  | "set.empty", .Set _ => some (constant (emptySet T))
  | _, _ => none

noncomputable def literal : Literal → Option SmtValue
  | .decimal digits places => some (.Real (native_rat_to_real (mkRat digits (10 ^ places))))
  | .bits w n => some (.Binary w n)
  | .string codes =>
    if native_string_valid codes then some (.Seq (native_pack_string codes)) else none

/-! ## The structure -/

/-- An operator in a model, with no value where Logos gives none. -/
def Meaning.inModel (f : Meaning) (M : SmtModel) (vs : List SmtValue) : Option SmtValue :=
  (f M vs).bind value?

/-- The SMT-LIB structure of a Logos model. -/
noncomputable def smt [BlockOrder] (M : SmtModel) : Structure where
  Val := SmtValue
  Ty := SmtType
  sort := sort
  inSort := InSort M
  bool p := .Boolean (@decide p (Classical.propDecidable p))
  numeral n := some (.Numeral n)
  op f := (operators.lookup f).map (·.inModel M)
  apply f vs := vs.foldlM (applyOne M) f
  literal l := (literal l).bind value?
  indexed f indices := (indexed f indices).map (·.inModel M)
  qualified f T := (qualified f T).map (·.inModel M)
  cast := cast
  datatypeOp T op := (datatypeOp T op).inModel M
  instanceOp Ts op := (instanceOp Ts op).inModel M
  requires p := @decide p (Classical.propDecidable p)
  isFunction args result := InSort M (args.foldr .FunType result)

/-- Some model satisfies the first query of this text. -/
def SatisfiableText (text : String) : Prop :=
  ∃ (_ : BlockOrder) (xs : _) (instances : _), Lexer.Reads .problem text.toList xs ∧
    ∃ M, model_wf M ∧ SmtLib.Satisfiable (smt M) xs instances

/-- The first query of this text has a meaning in every model, and none satisfies it. -/
def UnsatisfiableText (text : String) : Prop :=
  ∃ (_ : BlockOrder) (xs : _) (instances : _), Lexer.Reads .problem text.toList xs ∧
    ∀ M, model_wf M → SmtLib.Unsatisfiable (smt M) xs instances

end Noesis.LogosTheories
