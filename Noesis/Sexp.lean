/-!
# S-expressions

The text of a file once its characters are split into tokens and its
parentheses are matched. The shape is logos's own (`Logos.Sexp`), so relating
the two is a renaming. `Noesis.Lexer` reads characters into this type.

An atom is kept as written, bars included. Whether `|x|` and `x` are the same
symbol is a question of meaning, which each language answers: `Noesis.SmtLib`
and `Noesis.Eunoia`.
-/

namespace Noesis

inductive Sexp where
  | atom : String → Sexp
  | expr : List Sexp → Sexp
  deriving Repr, Inhabited

mutual

def Sexp.decEq : (a b : Sexp) → Decidable (a = b)
  | .atom x, .atom y =>
    if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
  | .atom _, .expr _ => isFalse (fun e => by cases e)
  | .expr _, .atom _ => isFalse (fun e => by cases e)
  | .expr xs, .expr ys =>
    match Sexp.decEqList xs ys with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => by cases e; exact h rfl)

def Sexp.decEqList : (a b : List Sexp) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun e => by cases e)
  | _ :: _, [] => isFalse (fun e => by cases e)
  | x :: xs, y :: ys =>
    match Sexp.decEq x y, Sexp.decEqList xs ys with
    | isTrue h1, isTrue h2 => isTrue (h1 ▸ h2 ▸ rfl)
    | isFalse h, _ => isFalse (fun e => by cases e; exact h rfl)
    | _, isFalse h => isFalse (fun e => by cases e; exact h rfl)

end

instance : DecidableEq Sexp := Sexp.decEq

end Noesis
