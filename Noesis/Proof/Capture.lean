import Noesis.Proof.Examples
import Noesis.Proof.ProofReader
import Noesis.Proof.Probes

/-!
# What capture changes

One text, read as a CPC proof and as an SMT-LIB problem:

```
(define f ((y Int)) (exists ((x Int)) (not (= y x))))
(assume @p (exists ((x Int)) (f x)))
```

In the proof, `f`'s binder captures the `x` of its argument, as Eunoia says, so
the assumption is `∃x. ∃x. ¬(x = x)`, and the proof is refuted. In the problem,
with `define-fun` for `define` and `assert` for `assume`, nothing captures, so
the assertion is `∃x. ∃x'. ¬(x = x')`, which holds. So the binding rules decide
the verdict, and a checker has to read each file by its own language's rules.
-/

namespace Noesis.Capture

open Noesis.Probes (a e)

/-! ## As a CPC proof -/

section Proof

open Noesis.Eunoia Noesis.Proof

/-- Booleans, integers, and partial applications of the signature's operators. -/
inductive Val where
  | prop (p : Prop)
  | int (n : Int)
  | pap (f : String) (args : List Val)

inductive Ty where
  | bool
  | int

/-- How many arguments each operator takes. -/
def arity : String → Nat
  | "not" => 1
  | "=" => 2
  | _ => 0

/-- An operator applied to all of its arguments. -/
def evalOp : String → List Val → Option Val
  | "not", [.prop p] => some (.prop (¬p))
  | "=", [.int m, .int n] => some (.prop (m = n))
  | "=", [.prop p, .prop q] => some (.prop (p = q))
  | _, _ => none

/-- Apply a value to one more argument. -/
def apply : Val → Val → Option Val
  | .pap f args, v =>
    if args.length + 1 = arity f then evalOp f (args ++ [v]) else some (.pap f (args ++ [v]))
  | _, _ => none

def toySort : Term → Option Ty
  | .const "Int" => some .int
  | .const "Bool" => some .bool
  | _ => none

def toyInSort : Ty → Val → Prop
  | .bool, .prop _ => True
  | .int, .int _ => True
  | _, _ => False

def toyConst : String → Option Val
  | "true" => some (.prop True)
  | "false" => some (.prop False)
  | "not" => some (.pap "not" [])
  | "=" => some (.pap "=" [])
  | _ => none

def toyQuantifier : String → Option Bool
  | "forall" => some true
  | "exists" => some false
  | _ => none

/-- A model of the part of CPC the example uses. -/
abbrev Toy : Model where
  Val := Val
  Ty := Ty
  sort := toySort
  inSort := toyInSort
  bool := .prop
  const := toyConst
  numeral n := some (.int n)
  rational _ _ := none
  binary _ := none
  string _ := none
  apply := apply
  quantifier := toyQuantifier

/-- The probes' signature, with `exists` as well. -/
def signature : Scope :=
  (elabSignature Scope.builtin (Probes.signature ++
    [e [a "declare-const", a "exists", e [a "->", a "@List", a "Bool", a "Bool"],
      a ":binder", a "@list"]])).getD Scope.builtin

/-- The text, as a proof. -/
def proof : List Sexp :=
  [e [a "define", a "f", e [e [a "y", a "Int"]],
     e [a "exists", e [e [a "x", a "Int"]], e [a "not", e [a "=", a "y", a "x"]]]],
   e [a "assume", a "@p", e [a "exists", e [e [a "x", a "Int"]], e [a "f", a "x"]]]]

/-- `(eo::var "x" Int)` -/
def vx : Term := .var "x" (.const "Int")

/-- `(exists ((x Int)) body)`, as a term. -/
def existsX (body : Term) : Term :=
  .app (.app (.const "exists") (Probes.list [vx])) body

/-- The assumption is `(exists ((x Int)) (exists ((x Int)) (not (= x x))))`. -/
theorem proof_reads :
    elaborate signature proof =
    some ⟨[], [existsX (existsX (.app (.const "not") (Probes.ap2 "=" vx vx)))]⟩ := by
  decide +kernel

/-- `exists` writes its variables as `@list` does: with `eo::List::cons`, ended by `eo::List::nil`. -/
theorem exists_shape :
    binderShape signature "exists" = some ("eo::List::cons", .const "eo::List::nil") := by
  decide +kernel

/-- No integer differs from itself, so the proof is refuted. -/
theorem proof_refuted : Refuted Toy signature proof := by
  refine ⟨_, proof_reads, by simp, ?_, ?_⟩
  · intro J _ t ht
    simp only [List.mem_singleton] at ht
    subst ht
    simp [existsX, vx, Model.value, exists_shape, binderList, Model.quantify, Probes.list, Probes.ap2, Probes.const,
      toySort, toyQuantifier, Model.constValue, Model.interp, toyConst, apply, arity, evalOp]
  · rintro ⟨J, -, hall⟩
    have h := hall _ (List.mem_singleton_self _)
    simp [existsX, vx, Model.value, exists_shape, binderList, Model.quantify, Probes.list, Probes.ap2, Probes.const,
      toySort, toyQuantifier, Model.Assignment.bind, Model.constValue, Model.interp, toyConst,
      apply, arity,
      evalOp, Model.true, eq_iff_iff] at h
    -- The outer `x` is not used: the inner binder captured it.
    obtain ⟨_, w, hw, h⟩ := h
    cases w with
    | int n => simp [Val.prop.injEq] at h
    | prop => simp [toyInSort] at hw
    | pap => simp [toyInSort] at hw

/-- The same witness as standalone CPC text, with a quoted binder name. -/
def proofText : String :=
  "(define f ((y Int)) (exists ((|x| Int)) (not (= y x))))\n\
   (assume @p (exists ((x Int)) (f x)))\n"

theorem proof_text_reads : readText signature proofText = elaborate signature proof := by
  decide +kernel

theorem proof_text_refuted : RefutedText Toy signature proofText := by
  obtain ⟨p, hp, hrefuted⟩ := proof_refuted
  exact (refutedText_iff Toy).mpr ⟨p, proof_text_reads.trans hp, hrefuted⟩

/- A successful first assumption cannot hide a later unreadable assumption,
and standalone reading needs the signature supplied by the caller. -/
example : readText signature (proofText ++ "(assume @q undeclared)") = none := by
  decide +kernel

example : readText signature ("(include \"other.eo\")\n" ++ proofText) = none := by
  decide +kernel

example : readText signature ("(reference \"problem.smt2\")\n" ++ proofText) = none := by
  decide +kernel

end Proof

/-! ## As an SMT-LIB problem -/

section SmtLib

open Noesis.SmtLib Noesis.Examples

/-- The text, as a problem. -/
def problem : List Sexp :=
  [e [a "define-fun", a "f", e [e [a "y", a "Int"]], a "Bool",
     e [a "exists", e [e [a "x", a "Int"]], e [a "not", e [a "=", a "y", a "x"]]]],
   e [a "assert", e [a "exists", e [e [a "x", a "Int"]], e [a "f", a "x"]]],
   e [a "check-sat"]]

/-- 0 and 1 differ, so the problem is satisfiable. -/
theorem problem_satisfiable : SmtLib.Satisfiable Examples.Toy problem := by
  refine ⟨fun _ => .int 0, ?_⟩
  meaning_simp [problem]
  exact ⟨Examples.Val.int 0, trivial, Examples.Val.int 1, trivial, by simp⟩

end SmtLib

end Noesis.Capture
