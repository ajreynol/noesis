/-!
# S-expressions

The text of a file once its characters are split into tokens and its
parentheses are matched. The shape is logos's own (`Logos.Sexp`), so relating
the two is a renaming. Reading characters into this type is not defined here
yet.

An atom is kept as written, bars included. Whether `|x|` and `x` are the same
symbol is a question of meaning, which each language answers: `Noesis.SmtLib`
and `Noesis.Eunoia`.
-/

namespace Noesis

inductive Sexp where
  | atom : String → Sexp
  | expr : List Sexp → Sexp
  deriving Repr, Inhabited

end Noesis
