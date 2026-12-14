import Noesis.Eunoia.Ethos
import Noesis.Proof.Problem
import Noesis.Proof.ProofReader

/-!
# The Eunoia definition against ethos

Each theorem below says which term the definition gives an expression, and the
term is the one ethos `e13c7a42` builds for it. Ethos's terms were read on
2026-12-11 in two ways. The binding probes are the proofs in
`probes/binding/`, where a rule checks that two terms are the same. The
desugaring cases were read out of the type error that a `define` with a wrong
`:type` provokes, as anoieu's `tests/oracle_desugar.py` does.

The signature is the one those runs used: the part of CPC that the probes need,
with `forall` bound to `eo::List::cons` as `@list` is in CPC, and a binder `all`
whose list has a constructor of its own.
-/

namespace Noesis.Probes

open Noesis.Eunoia

/-! ## Writing it down -/

abbrev a : String → Sexp := .atom
abbrev e : List Sexp → Sexp := .expr

/-- A signature program can call a native operator supplied by its initial scope. -/
theorem program_with_native_operator :
    (do
      let op : NativeOperator := ⟨1, fun _ args => match args with
        | [.const "true"] => .reduced (.const "false")
        | _ => .stuck⟩
      let base := { Scope.initial.declare "eo::flip" (.const none) none with
        nativeOperator := fun name => if name = "eo::flip" then some op else none }
      let scope ← elabSignature base
        [e [a "program", a "flip", e [e [a "x", a "Bool"]], a ":signature",
          e [a "Bool"], a "Bool", e [e [e [a "flip", a "x"], e [a "eo::flip", a "x"]]]]]
      readTerm scope (e [a "flip", a "true"])) = some (.const "false") := by
  decide +kernel

/--
```
(declare-const Int Type)
(declare-consts <numeral> Int)
(declare-const String Type)
(declare-consts <string> String)
(define @List () eo::List)
(define @list.nil () eo::List::nil)
(define @list () eo::List::cons)
(declare-const not (-> Bool Bool))
(declare-const or (-> Bool Bool Bool) :right-assoc-nil false)
(declare-const and (-> Bool Bool Bool) :right-assoc-nil true)
(declare-const => (-> Bool Bool Bool) :right-assoc)
(declare-const xor (-> Bool Bool Bool) :left-assoc)
(declare-parameterized-const = ((A Type :implicit)) (-> A A Bool) :chainable and)
(declare-const forall (-> @List Bool Bool) :binder @list)
(declare-const forallE (-> @List Bool Bool) :binder eo::List::cons)
(define @var ((s String) (T Type)) (eo::var s T))
(declare-const Vars Type)
(declare-const none Vars)
(declare-const bind (-> Int Vars Vars) :right-assoc-nil none)
(declare-const all (-> Vars Bool Bool) :binder bind)
(declare-const P (-> Int Bool))
(declare-const a Bool)
(declare-const b Bool)
(declare-const c Bool)
(declare-const k Int)
```
-/
def signature : List Sexp :=
  [e [a "declare-const", a "Int", a "Type"],
   e [a "declare-consts", a "<numeral>", a "Int"],
   e [a "declare-const", a "String", a "Type"],
   e [a "declare-consts", a "<string>", a "String"],
   e [a "define", a "@List", e [], a "eo::List"],
   e [a "define", a "@list.nil", e [], a "eo::List::nil"],
   e [a "define", a "@list", e [], a "eo::List::cons"],
   e [a "declare-const", a "not", e [a "->", a "Bool", a "Bool"]],
   e [a "declare-const", a "or", e [a "->", a "Bool", a "Bool", a "Bool"],
     a ":right-assoc-nil", a "false"],
   e [a "declare-const", a "and", e [a "->", a "Bool", a "Bool", a "Bool"],
     a ":right-assoc-nil", a "true"],
   e [a "declare-const", a "=>", e [a "->", a "Bool", a "Bool", a "Bool"], a ":right-assoc"],
   e [a "declare-const", a "xor", e [a "->", a "Bool", a "Bool", a "Bool"], a ":left-assoc"],
   e [a "declare-parameterized-const", a "=", e [e [a "A", a "Type", a ":implicit"]],
     e [a "->", a "A", a "A", a "Bool"], a ":chainable", a "and"],
   e [a "declare-const", a "forall", e [a "->", a "@List", a "Bool", a "Bool"],
     a ":binder", a "@list"],
   e [a "declare-const", a "forallE", e [a "->", a "@List", a "Bool", a "Bool"],
     a ":binder", a "eo::List::cons"],
   e [a "define", a "@var", e [e [a "s", a "String"], e [a "T", a "Type"]],
     e [a "eo::var", a "s", a "T"]],
   e [a "declare-const", a "Vars", a "Type"],
   e [a "declare-const", a "none", a "Vars"],
   e [a "declare-const", a "bind", e [a "->", a "Int", a "Vars", a "Vars"],
     a ":right-assoc-nil", a "none"],
   e [a "declare-const", a "all", e [a "->", a "Vars", a "Bool", a "Bool"],
     a ":binder", a "bind"],
   e [a "declare-const", a "P", e [a "->", a "Int", a "Bool"]],
   e [a "declare-const", a "a", a "Bool"],
   e [a "declare-const", a "b", a "Bool"],
   e [a "declare-const", a "c", a "Bool"],
   e [a "declare-const", a "k", a "Int"]]

/-- The terms a proof over `signature` assumes, if it has a meaning. -/
def assumed (proof : List Sexp) : Option (List Term) := do
  let Γ ← elabSignature Scope.builtin signature
  let p ← Proof.elaborate Γ proof
  some p.formulas

/-- `(assume @p F)`, for each `F`. -/
def assuming (pre : List Sexp) (fs : List Sexp) : List Sexp :=
  pre ++ fs.map fun f => e [a "assume", a "@p", f]

/--
`(declare-const x Int)`, as in the probe files, so that `x` is also a constant.
The probe files' integer `c` is the signature's `k` here.
-/
def declX : List Sexp := [e [a "declare-const", a "x", a "Int"]]

/-! The terms, as ethos prints them. -/

def const : String → Term := .const
def int : Term := const "Int"
/-- `(eo::var "x" Int)` -/
def vx : Term := .var "x" int
/-- `(_ f t u)` -/
def ap2 (f : String) (t u : Term) : Term := .app (.app (const f) t) u
/-- `(eo::List::cons v1 … vn)`, nil-terminated. -/
def list (vs : List Term) : Term := vs.foldr (ap2 "eo::List::cons") (const "eo::List::nil")
/-- `(_ (_ forall L) body)` -/
def forallT (vs : List Term) (body : Term) : Term := ap2 "forall" (list vs) body
/-- `(P t)` -/
def P (t : Term) : Term := .app (const "P") t

/-! ## Binding: the probes of `probes/binding/` -/

/-- Probe 1. `(forall ((|x| Int)) (P x))` is `(forall ((x Int)) (P x))`. -/
theorem quoted_binder :
    assumed (assuming declX
      [e [a "forall", e [e [a "|x|", a "Int"]], e [a "P", a "x"]],
       e [a "forall", e [e [a "x", a "Int"]], e [a "P", a "x"]]]) =
    some [forallT [vx] (P vx), forallT [vx] (P vx)] := by decide +kernel

/--
Probe 2. A `define`'s free symbol means what it meant where the `define` is
written: the declared `x`, not the variable `x` of a binder it is used under.
```
(define f ((y Int)) (P x))
(define g () (P x))
(forall ((x Int)) (f k))  ≡  (forall ((x Int)) g)
```
-/
theorem define_free_symbol :
    assumed (assuming (declX ++
      [e [a "define", a "f", e [e [a "y", a "Int"]], e [a "P", a "x"]],
       e [a "define", a "g", e [], e [a "P", a "x"]]])
      [e [a "forall", e [e [a "x", a "Int"]], e [a "f", a "k"]],
       e [a "forall", e [e [a "x", a "Int"]], a "g"]]) =
    some [forallT [vx] (P (const "x")), forallT [vx] (P (const "x"))] := by decide +kernel

/--
Probes 3 and 4. A binder in a `define`'s body captures a variable of its argument.
```
(define f ((y Int)) (forall ((x Int)) (P y)))
(forall ((x Int)) (f x))  ≡  (forall ((x Int)) (forall ((x Int)) (P x)))
```
-/
theorem define_captures :
    assumed (assuming (declX ++
      [e [a "define", a "f", e [e [a "y", a "Int"]],
        e [a "forall", e [e [a "x", a "Int"]], e [a "P", a "y"]]]])
      [e [a "forall", e [e [a "x", a "Int"]], e [a "f", a "x"]]]) =
    some [forallT [vx] (forallT [vx] (P vx))] := by decide +kernel

/-- Probe 4, the control: the reading without capture is another term. -/
theorem define_no_capture_differs :
    forallT [vx] (forallT [vx] (P vx)) ≠
      forallT [vx] (forallT [.var "z" int] (P vx)) := by decide +kernel

/--
Probe 5. How cvc5 shares a subterm: `t` names a term with a variable in it, and
a binder of that variable binds it where `t` is used.
```
(define t () (P (@var "x" Int)))
(forall ((x Int)) t)  ≡  (forall ((x Int)) (P x))
```
-/
theorem shared_variable :
    assumed (assuming (declX ++
      [e [a "define", a "t", e [], e [a "P", e [a "@var", a "\"x\"", a "Int"]]]])
      [e [a "forall", e [e [a "x", a "Int"]], a "t"],
       e [a "forall", e [e [a "x", a "Int"]], e [a "P", a "x"]]]) =
    some [forallT [vx] (P vx), forallT [vx] (P vx)] := by decide +kernel

/-- Probe 6. A proof has no `let`. -/
theorem let_in_proof :
    assumed (assuming declX
      [e [a "let", e [e [a "z", a "k"]], e [a "P", a "z"]]]) = none := by decide +kernel

/--
A binder declared `:binder eo::List::cons`, as `probes/binding/sig.eo` declares
`forall`, can be used in a proof. The proof does not name `eo::List::cons`: the
signature does.
-/
theorem binder_cons_named_in_signature :
    assumed (assuming [] [e [a "forallE", e [e [a "x", a "Int"]], e [a "P", a "x"]]]) =
    some [ap2 "forallE" (list [vx]) (P vx)] := by decide +kernel

/-- A proof cannot name an `eo::` operator, though a signature's `define` may. -/
theorem eo_in_proof :
    assumed (assuming declX
      [e [a "forall", e [e [a "x", a "Int"]], e [a "P", e [a "eo::var", a "\"x\"", a "Int"]]]]) =
    none := by decide +kernel

/--
A `define`'s parameter is not a variable, so a binder of the same name in its
body hides it, and nothing is put in its place.
```
(define f ((x Int)) (forall ((x Int)) (P x)))
(f k)  ≡  (forall ((x Int)) (P x))
```
-/
theorem parameter_is_not_variable :
    assumed (assuming
      [e [a "define", a "f", e [e [a "x", a "Int"]],
        e [a "forall", e [e [a "x", a "Int"]], e [a "P", a "x"]]]]
      [e [a "f", a "k"]]) =
    some [forallT [vx] (P vx)] := by decide +kernel

/-! ## Sugar -/

/-- `(or a b c)` is `(_ (_ or a) (_ (_ or b) (_ (_ or c) false)))`. -/
theorem or_three :
    assumed (assuming [] [e [a "or", a "a", a "b", a "c"]]) =
    some [ap2 "or" (const "a") (ap2 "or" (const "b") (ap2 "or" (const "c") (const "false")))] := by
  decide +kernel

/-- `(or a)` is `(_ (_ or a) false)`. -/
theorem or_one :
    assumed (assuming [] [e [a "or", a "a"]]) =
    some [ap2 "or" (const "a") (const "false")] := by decide +kernel

/-- `(=> a b c)` is `(_ (_ => a) (_ (_ => b) c))`. -/
theorem implies_three :
    assumed (assuming [] [e [a "=>", a "a", a "b", a "c"]]) =
    some [ap2 "=>" (const "a") (ap2 "=>" (const "b") (const "c"))] := by decide +kernel

/-- `(xor a b c)` is `(_ (_ xor (_ (_ xor a) b)) c)`. -/
theorem xor_three :
    assumed (assuming [] [e [a "xor", a "a", a "b", a "c"]]) =
    some [ap2 "xor" (ap2 "xor" (const "a") (const "b")) (const "c")] := by decide +kernel

/--
`(= k k k)` is `(_ (_ and (_ (_ = k) k)) (_ (_ and (_ (_ = k) k)) true))`: the
chain is combined with `and`, which is applied with its own attribute.
-/
theorem eq_chain :
    assumed (assuming [] [e [a "=", a "k", a "k", a "k"]]) =
    some [ap2 "and" (ap2 "=" (const "k") (const "k"))
      (ap2 "and" (ap2 "=" (const "k") (const "k")) (const "true"))] := by decide +kernel

/-- `(= k k)` is `(_ (_ = k) k)`. -/
theorem eq_two :
    assumed (assuming [] [e [a "=", a "k", a "k"]]) =
    some [ap2 "=" (const "k") (const "k")] := by decide +kernel

/-- `(forall ((x Int) (y Int)) (P x))` binds both, in one list. -/
theorem forall_two :
    assumed (assuming [] [e [a "forall", e [e [a "x", a "Int"], e [a "y", a "Int"]], e [a "P", a "x"]]]) =
    some [forallT [vx, .var "y" int] (P vx)] := by decide +kernel

/--
`(forall (@list (@var "x" Int)) (P (@var "x" Int)))`, as cvc5 writes it, is
`(forall ((x Int)) (P x))`. `@list` is a `define` of `eo::List::cons`, and keeps
its attribute.
-/
theorem forall_explicit_list :
    assumed (assuming []
      [e [a "forall", e [a "@list", e [a "@var", a "\"x\"", a "Int"]],
        e [a "P", e [a "@var", a "\"x\"", a "Int"]]]]) =
    some [forallT [vx] (P vx)] := by decide +kernel

/--
Probe 7: a binder's variables are listed with the constructor its declaration
names. `all` is declared `:binder bind`, so `(all ((x Int)) (P x))` is
`(all (bind x none) (P x))`, the term the explicit list writes.
-/
theorem binder_own_list :
    assumed (assuming [] [e [a "all", e [e [a "x", a "Int"]], e [a "P", a "x"]]]) =
    some [.app (.app (const "all") (ap2 "bind" vx (const "none"))) (P vx)] := by decide +kernel

theorem binder_own_list_explicit :
    assumed (assuming []
      [e [a "all", e [a "bind", e [a "@var", a "\"x\"", a "Int"]],
        e [a "P", e [a "@var", a "\"x\"", a "Int"]]]]) =
    some [.app (.app (const "all") (ap2 "bind" vx (const "none"))) (P vx)] := by decide +kernel

/-- Probe 8, the control: a list of another variable is another term. -/
theorem binder_own_list_control :
    assumed (assuming []
      [e [a "all", e [a "bind", e [a "@var", a "\"y\"", a "Int"]],
        e [a "P", e [a "@var", a "\"y\"", a "Int"]]]]) ≠
    some [.app (.app (const "all") (ap2 "bind" vx (const "none"))) (P vx)] := by decide +kernel

/-- `(_ or a b)` is the plain application `(_ (_ or a) b)`, with no nil. -/
theorem explicit_application :
    assumed (assuming [] [e [a "_", a "or", a "a", a "b"]]) =
    some [ap2 "or" (const "a") (const "b")] := by decide +kernel

/-! ## Declarations

These read proofs over `signature` and a few declarations shaped as CPC's are.
Ethos built the same terms for `probes/terms/literals.cpc` and
`probes/terms/parameters.cpc` over CPC's own signature on 2026-12-11.
-/

/-- The terms a proof over `signature` and `extra` assumes, if it has a meaning. -/
def assumedOver (extra : List Sexp) (proof : List Sexp) : Option (List Term) := do
  let Γ ← elabSignature Scope.builtin (signature ++ extra)
  let p ← Proof.elaborate Γ proof
  some p.formulas

/--
A type this fragment cannot read leaves the constant in the fragment: only an
overload or a nil terminator with parameters needs it. CPC's `<` has a type
that calls a program, here undeclared, and `(< k k k)` is still chained with
`and`.
-/
theorem unread_type :
    assumedOver
      [e [a "declare-parameterized-const", a "<", e [e [a "T", a "Type", a ":implicit"]],
        e [a "->", a "T", a "T", e [a "eo::requires", e [a "$is_arith_type", a "T"], a "true",
          a "Bool"]], a ":chainable", a "and"]]
      (assuming [] [e [a "<", a "k", a "k", a "k"]]) =
    some [ap2 "and" (ap2 "<" (const "k") (const "k"))
      (ap2 "and" (ap2 "<" (const "k") (const "k")) (const "true"))] := by decide +kernel

/-- A parameter that is not `:implicit` is written as an argument: `(extract 1 0 k)`. -/
theorem written_parameters :
    assumedOver
      [e [a "declare-parameterized-const", a "extract",
        e [e [a "m", a "Int", a ":implicit"], e [a "h", a "Int"], e [a "l", a "Int"]],
        e [a "->", a "Int", a "Int"]]]
      (assuming [] [e [a "extract", a "1", a "0", a "k"]]) =
    some [.app (.app (.app (const "extract") (.numeral 1)) (.numeral 0)) (const "k")] := by
  decide +kernel

/-! ## Types

These follow `probes/terms/typing.cpc`, whose terms ethos `e13c7a42` built over
CPC's signature on 2026-12-12: the declarations below are CPC's, cut down.
-/

/--
```
(declare-const Real Type)
(declare-consts <rational> Real)
(program $is_arith_type () :signature (Type) Bool
  ((($is_arith_type Int) true) (($is_arith_type Real) true)))
(program $arith_mk_zero ((T Type)) :signature (Type) T
  ((($arith_mk_zero Int) 0) (($arith_mk_zero Real) 0/1)))
(declare-parameterized-const + ((T Type :implicit))
  (-> T T (eo::requires ($is_arith_type T) true T)) :right-assoc-nil ($arith_mk_zero T))
(declare-parameterized-const - ((T Type :implicit))
  (-> T T (eo::requires ($is_arith_type T) true T)) :left-assoc)
(declare-parameterized-const - ((T Type :implicit))
  (-> T (eo::requires ($is_arith_type T) true T)))
(declare-parameterized-const @purify ((A Type :implicit) (t A)) A)
(declare-const q Real)
```
-/
def arith : List Sexp :=
  let arithT (args : List Sexp) : Sexp :=
    e ([a "->"] ++ args ++ [e [a "eo::requires", e [a "$is_arith_type", a "T"], a "true", a "T"]])
  let implicitT : Sexp := e [e [a "T", a "Type", a ":implicit"]]
  [e [a "declare-const", a "Real", a "Type"],
   e [a "declare-consts", a "<rational>", a "Real"],
   e [a "program", a "$is_arith_type", e [], a ":signature", e [a "Type"], a "Bool",
     e [e [e [a "$is_arith_type", a "Int"], a "true"],
        e [e [a "$is_arith_type", a "Real"], a "true"]]],
   e [a "program", a "$arith_mk_zero", e [e [a "T", a "Type"]], a ":signature", e [a "Type"],
     a "T",
     e [e [e [a "$arith_mk_zero", a "Int"], a "0"], e [e [a "$arith_mk_zero", a "Real"], a "0/1"]]],
   e [a "declare-parameterized-const", a "+", implicitT, arithT [a "T", a "T"],
     a ":right-assoc-nil", e [a "$arith_mk_zero", a "T"]],
   e [a "declare-parameterized-const", a "-", implicitT, arithT [a "T", a "T"], a ":left-assoc"],
   e [a "declare-parameterized-const", a "-", implicitT, arithT [a "T"]],
   e [a "declare-parameterized-const", a "@purify",
     e [e [a "A", a "Type", a ":implicit"], e [a "t", a "A"]], a "A"],
   e [a "declare-const", a "q", a "Real"]]

/--
A nil terminator with a parameter is inferred from the first argument's type:
`+` applied to integers ends in `0`, and applied to reals in `0/1`.
-/
theorem parametric_nil :
    assumedOver arith (assuming [] [e [a "=", e [a "+", a "k", a "k"], e [a "+", a "q"]]]) =
    some [ap2 "=" (ap2 "+" (const "k") (ap2 "+" (const "k") (.numeral 0)))
      (ap2 "+" (const "q") (.rational 0 1))] := by decide +kernel

/--
An overloaded name stands for its most recent declaration whose application has
a type. `-` was declared twice, so its second declaration is the constant
`-|2`, which ethos prints as `-`. `(- k)` is that one, and `(- k k k)` the first,
whose `:left-assoc` nests it. If neither has a type, as for `(- true)`, the
definition gives nothing.
-/
theorem overload_by_type :
    assumedOver arith
      (assuming [] [e [a "=", e [a "-", a "k"], e [a "-", a "k", a "k", a "k"]]]) =
    some [ap2 "=" (.app (const "-|2") (const "k"))
      (ap2 "-" (ap2 "-" (const "k") (const "k")) (const "k"))] ∧
    assumedOver arith (assuming [] [e [a "-", a "true"]]) = none := by decide +kernel

/--
A parameter written as an argument is an argument of the constant's type:
`@purify`'s type is `(-> A A)`. So `(- k (@purify k))` has a type with the first
`-` and not the second.
-/
theorem written_parameter_type :
    assumedOver arith (assuming [] [e [a "-", a "k", e [a "@purify", a "k"]]]) =
    some [ap2 "-" (const "k") (.app (const "@purify") (const "k"))] := by decide +kernel

/--
```
(declare-const BitVec (-> Int Type))
(declare-consts <binary> (BitVec (eo::len eo::self)))
(declare-parameterized-const bvand ((m Int :implicit))
  (-> (BitVec m) (BitVec m) (BitVec m)) :right-assoc-nil (eo::not (eo::to_bin m 0)))
(declare-parameterized-const concat ((n Int :implicit) (m Int :implicit))
  (-> (BitVec n) (BitVec m) (BitVec (eo::add n m))) :right-assoc-nil (eo::to_bin 0 0))
(declare-parameterized-const zero_extend ((m Int :implicit) (i Int :opaque))
  (-> (BitVec m) (BitVec (eo::add m i))))
(declare-parameterized-const extract ((n Int :implicit) (h Int :opaque) (l Int :opaque))
  (-> (BitVec n) (BitVec (eo::define ((r (eo::add h (eo::neg l) 1)))
    (eo::requires (eo::gt r 0) true r)))))
(declare-const v (BitVec 4))
```
-/
def bitvectors : List Sexp :=
  let bv (w : Sexp) : Sexp := e [a "BitVec", w]
  [e [a "declare-const", a "BitVec", e [a "->", a "Int", a "Type"]],
   e [a "declare-consts", a "<binary>", bv (e [a "eo::len", a "eo::self"])],
   e [a "declare-parameterized-const", a "bvand", e [e [a "m", a "Int", a ":implicit"]],
     e [a "->", bv (a "m"), bv (a "m"), bv (a "m")],
     a ":right-assoc-nil", e [a "eo::not", e [a "eo::to_bin", a "m", a "0"]]],
   e [a "declare-parameterized-const", a "concat",
     e [e [a "n", a "Int", a ":implicit"], e [a "m", a "Int", a ":implicit"]],
     e [a "->", bv (a "n"), bv (a "m"), bv (e [a "eo::add", a "n", a "m"])],
     a ":right-assoc-nil", e [a "eo::to_bin", a "0", a "0"]],
   e [a "declare-parameterized-const", a "zero_extend",
     e [e [a "m", a "Int", a ":implicit"], e [a "i", a "Int", a ":opaque"]],
     e [a "->", bv (a "m"), bv (e [a "eo::add", a "m", a "i"])]],
   e [a "declare-parameterized-const", a "extract",
     e [e [a "n", a "Int", a ":implicit"], e [a "h", a "Int", a ":opaque"],
       e [a "l", a "Int", a ":opaque"]],
     e [a "->", bv (a "n"), bv (e [a "eo::define",
       e [e [a "r", e [a "eo::add", a "h", e [a "eo::neg", a "l"], a "1"]]],
       e [a "eo::requires", e [a "eo::gt", a "r", a "0"], a "true", a "r"]])]],
   e [a "declare-const", a "v", bv (a "4")]]

/--
Evaluation: `#b0101` has the type `(BitVec 4)`, because `(eo::len #b0101)` is
`4`, so `bvand` applied to it ends in `(eo::not (eo::to_bin 4 0))`, which is
`#b1111`. `concat`'s nil terminator is the binary of width 0, evaluated where
the signature declares it.
-/
theorem evaluated_nil :
    assumedOver bitvectors
      (assuming [] [e [a "=", e [a "bvand", a "#b0101", a "v"], e [a "concat", a "v"]]]) =
    some [ap2 "=" (ap2 "bvand" (.binary [false, true, false, true]) (ap2 "bvand" (const "v")
        (.binary [true, true, true, true])))
      (ap2 "concat" (const "v") (.binary []))] := by decide +kernel

/--
```
(declare-const Seq (-> Type Type))
(declare-const Char Type)
(program $seq_empty ((T Type)) :signature (Type) T
  ((($seq_empty (Seq Char)) "") (($seq_empty T) (as seq.empty T))))
(declare-parameterized-const str.++ ((T Type :implicit))
  (-> (Seq T) (Seq T) (Seq T)) :right-assoc-nil ($seq_empty (Seq T)))
(declare-parameterized-const @@TypedList ((T Type)) Type)
(declare-parameterized-const @@TypedList.nil ((T Type)) (@@TypedList T))
(declare-parameterized-const @@TypedList.cons ((T Type :implicit))
  (-> T (@@TypedList T) (@@TypedList T)) :right-assoc-nil (@@TypedList.nil T))
(define @tlist () @@TypedList.cons)
(declare-parameterized-const distinct ((T Type :implicit)) (-> (@@TypedList T) Bool)
  :arg-list @tlist)
(declare-const s (Seq Char))
(declare-const u (Seq Int))
```
-/
def lists : List Sexp :=
  let seq (t : Sexp) : Sexp := e [a "Seq", t]
  let tl (t : Sexp) : Sexp := e [a "@@TypedList", t]
  [e [a "declare-const", a "Seq", e [a "->", a "Type", a "Type"]],
   e [a "declare-const", a "Char", a "Type"],
   e [a "program", a "$seq_empty", e [e [a "T", a "Type"]], a ":signature", e [a "Type"], a "T",
     e [e [e [a "$seq_empty", seq (a "Char")], a "\"\""],
        e [e [a "$seq_empty", a "T"], e [a "as", a "seq.empty", a "T"]]]],
   e [a "declare-parameterized-const", a "str.++", e [e [a "T", a "Type", a ":implicit"]],
     e [a "->", seq (a "T"), seq (a "T"), seq (a "T")],
     a ":right-assoc-nil", e [a "$seq_empty", seq (a "T")]],
   e [a "declare-parameterized-const", a "@@TypedList", e [e [a "T", a "Type"]], a "Type"],
   e [a "declare-parameterized-const", a "@@TypedList.nil", e [e [a "T", a "Type"]], tl (a "T")],
   e [a "declare-parameterized-const", a "@@TypedList.cons", e [e [a "T", a "Type", a ":implicit"]],
     e [a "->", a "T", tl (a "T"), tl (a "T")],
     a ":right-assoc-nil", e [a "@@TypedList.nil", a "T"]],
   e [a "define", a "@tlist", e [], a "@@TypedList.cons"],
   e [a "declare-parameterized-const", a "distinct", e [e [a "T", a "Type", a ":implicit"]],
     e [a "->", tl (a "T"), a "Bool"], a ":arg-list", a "@tlist"],
   e [a "declare-const", a "s", seq (a "Char")],
   e [a "declare-const", a "u", seq (a "Int")]]

/--
A program's cases are tried in order. `str.++` on characters ends in `""`,
from `$seq_empty`'s first case. On integers that case does not match, and the
next uses `as`, which this fragment does not read, so the definition gives
nothing where ethos would build `(as seq.empty (Seq Int))`.
-/
theorem unread_case :
    assumedOver lists (assuming [] [e [a "str.++", a "s", a "s"]]) =
      some [ap2 "str.++" (const "s") (ap2 "str.++" (const "s") (.string ""))] ∧
    assumedOver lists (assuming [] [e [a "str.++", a "u", a "u"]]) = none := by decide +kernel

/--
`:arg-list` builds its list with the list constructor's own nil terminator,
inferred here from the first element: `(distinct k k)` is CPC's typed list of
integers.
-/
theorem arg_list_nil :
    assumedOver lists (assuming [] [e [a "distinct", a "k", a "k"]]) =
    some [.app (const "distinct") (ap2 "@@TypedList.cons" (const "k")
      (ap2 "@@TypedList.cons" (const "k") (.app (const "@@TypedList.nil") int)))] := by
  decide +kernel

/--
A written parameter that the type mentions is quoted: the argument itself is put
in its place. `(zero_extend 2 v)` has the type `(BitVec (eo::add 4 2))`, which
is `(BitVec 6)`, so `bvand` applied to it ends in `#b111111`.
-/
theorem quoted_parameter :
    assumedOver bitvectors
      (assuming [] [e [a "bvand", e [a "zero_extend", a "2", a "v"], e [a "zero_extend", a "2", a "v"]]]) =
    some [ap2 "bvand" (ap2 "zero_extend" (.numeral 2) (const "v"))
      (ap2 "bvand" (ap2 "zero_extend" (.numeral 2) (const "v"))
        (.binary (List.replicate 6 true)))] := by decide +kernel

/--
`eo::define` in a type: `(extract 2 1 v)` has the type `(BitVec 2)`, so `bvand`
applied to it ends in `#b11`.
-/
theorem defined_in_type :
    assumedOver bitvectors
      (assuming [] [e [a "bvand", e [a "extract", a "2", a "1", a "v"],
        e [a "extract", a "2", a "1", a "v"]]]) =
    some [ap2 "bvand" (.app (ap2 "extract" (.numeral 2) (.numeral 1)) (const "v"))
      (ap2 "bvand" (.app (ap2 "extract" (.numeral 2) (.numeral 1)) (const "v"))
        (.binary [true, true]))] := by decide +kernel

/-! ## Literals -/

/--
Literals as ethos reads them in a proof: a rational in lowest terms, a decimal
as a rational, a hexadecimal as a binary, and `-0` as `0`. Ethos `e13c7a42`
built these terms for `probes/terms/literals.cpc` on 2026-12-11. A signature
does not normalize, and the fragment does not read decimals or hexadecimals
there.
-/
theorem literals :
    literalOf true "2/4" = some ("<rational>", .rational 1 2) ∧
    literalOf true "0.50" = some ("<rational>", .rational 1 2) ∧
    literalOf true "-10.5" = some ("<rational>", .rational (-21) 2) ∧
    literalOf true "0/5" = some ("<rational>", .rational 0 1) ∧
    literalOf true "-0" = some ("<numeral>", .numeral 0) ∧
    literalOf true "-7" = some ("<numeral>", .numeral (-7)) ∧
    literalOf true "#xA" = some ("<binary>", .binary [true, false, true, false]) ∧
    literalOf true "#b0011" = some ("<binary>", .binary [false, false, true, true]) ∧
    literalOf false "0.5" = none ∧ literalOf false "#xA" = none := by decide +kernel

/-! ## Problems -/

/-- What the problem reader makes of an SMT-LIB problem over `signature`. -/
def readOver (problem : List Sexp) : Option Query := do
  let Γ ← elabSignature Scope.builtin signature
  Problem.readProblem Γ problem

/--
The problem reader builds the terms a proof writes: `(or a b a)` nested and
closed with `false`, `(= x 1 2)` chained with `and`, and a quantifier's
variables listed as `forall`'s `:binder` says.
-/
theorem problem_terms :
    readOver [e [a "declare-const", a "x", a "Int"],
      e [a "assert", e [a "or", a "a", a "b", a "a"]],
      e [a "assert", e [a "=", a "x", a "1", a "2"]],
      e [a "assert", e [a "forall", e [e [a "y", a "Int"]], e [a "P", a "y"]]],
      e [a "check-sat"]] =
    some ⟨[("x", int)],
      [ap2 "or" (const "a") (ap2 "or" (const "b") (ap2 "or" (const "a") (const "false"))),
       ap2 "and" (ap2 "=" (const "x") (.numeral 1))
         (ap2 "and" (ap2 "=" (.numeral 1) (.numeral 2)) (const "true")),
       forallT [.var "y" int] (.app (const "P") (.var "y" int))]⟩ := by
  decide +kernel

/--
The problem reader refuses `(= a)`, which SMT-LIB does not allow, and a
declaration of a name the signature has.
-/
theorem problem_refused :
    readOver [e [a "assert", e [a "=", a "a"]], e [a "check-sat"]] = none ∧
    readOver [e [a "declare-const", a "a", a "Bool"], e [a "check-sat"]] = none := by
  decide +kernel

/-- `(forall ((x Int)) (let ((y x)) (forall ((x T)) body)))`, asserted. -/
def captureWith (ty : String) (body : Sexp) : List Sexp :=
  [e [a "assert", e [a "forall", e [e [a "x", a "Int"]],
    e [a "let", e [e [a "y", a "x"]],
      e [a "forall", e [e [a "x", a ty]], body]]]],
   e [a "check-sat"]]

/--
The capture witness of logos #552, with `forall` for `exists`: `y` stands for
the outer `x`, and putting its term in place under the inner binder would make
it the inner one. The reader refuses it. If `y` is not used, or the inner `x`
has another type, and so is another variable, nothing is captured, and the
reader substitutes.
-/
theorem problem_capture :
    readOver (captureWith "Int" (e [a "not", e [a "=", a "y", a "x"]])) = none ∧
    readOver (captureWith "Int" (e [a "P", a "x"])) =
      some ⟨[], [forallT [.var "x" int] (forallT [.var "x" int] (.app (const "P") (.var "x" int)))]⟩ ∧
    readOver (captureWith "Bool" (e [a "P", a "y"])) =
      some ⟨[], [forallT [.var "x" int]
        (forallT [.var "x" (const "Bool")] (.app (const "P") (.var "x" int)))]⟩ := by
  decide +kernel

/--
The quoting witness of logos #552: `|x|` and `x` are one symbol, so the `x` of
`(= x 6)` is the bound one, not the declared one.
-/
theorem problem_quoting :
    readOver [e [a "declare-const", a "x", a "Int"],
      e [a "assert", e [a "forall", e [e [a "|x|", a "Int"]], e [a "=", a "x", a "6"]]],
      e [a "check-sat"]] =
    some ⟨[("x", int)], [forallT [.var "x" int] (ap2 "=" (.var "x" int) (.numeral 6))]⟩ := by
  decide +kernel

/--
A `let` is parallel: each expression is read where the `let` is written, so the
`y` bound to `k` is not the `x` beside it.
-/
theorem problem_let :
    readOver [e [a "declare-const", a "y", a "Int"],
      e [a "assert", e [a "let", e [e [a "y", a "k"], e [a "z", a "y"]], e [a "=", a "y", a "z"]]],
      e [a "check-sat"]] =
    some ⟨[("y", int)], [ap2 "=" (const "k") (const "y")]⟩ := by
  decide +kernel

/--
`(declare-fun f (Int Int) Bool)` gives `f` the type a proof gives it with
`(declare-const f (-> Int Int Bool))`, as cvc5 writes it.
-/
theorem problem_function :
    readOver [e [a "declare-fun", a "f", e [a "Int", a "Int"], a "Bool"],
      e [a "assert", e [a "f", a "1", a "k"]], e [a "check-sat"]] =
    some ⟨[("f", ap2 "->" int (ap2 "->" int (const "Bool")))],
      [.app (.app (const "f") (.numeral 1)) (const "k")]⟩ ∧
    (do
      let Γ ← elabSignature Scope.builtin signature
      let p ← Proof.elaborate Γ [e [a "declare-const", a "f", e [a "->", a "Int", a "Int", a "Bool"]]]
      some p.consts) = some [("f", ap2 "->" int (ap2 "->" int (const "Bool")))] := by
  decide +kernel

end Noesis.Probes
