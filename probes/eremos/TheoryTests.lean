import EremosAnswers

open Noesis Noesis.LogosTheories Noesis.EremosTheories

run_cmd Lean.Elab.Command.liftCoreM do
  for thm in #[``solve_unsat_correct, ``solve_sat_correct, ``readProblem?_ok] do
    let axioms ← Lean.collectAxioms thm
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on unexpected axiom {ax}"
    IO.println s!"{thm} axioms: {axioms}"

private def nine := "1 2 3 4 5 6 7 8 9"
private def ten := "a b c d e f g h i j"
private def tenConstants := "(declare-sort U 0)" ++
  String.join ((ten.splitOn " ").map fun x => s!" (declare-const {x} U)")

private def list := "(declare-datatype L ((nil) (cons (hd Int) (tl L)))) (declare-const x L) "

private def unsatCases : List (String × String) := [
  ("assumptions", "(declare-const x Int) (assert (< x 5)) (check-sat-assuming ((> x 3) (distinct x 4)))"),
  ("an assumption that `solve` has to compare", "(declare-const x Int) (check-sat-assuming ((distinct x 1 1)))"),
  ("connectives", "(declare-const p Bool) (declare-const q Bool) (declare-const r Bool)
    (assert (=> p q r)) (assert (and p q (not r)))"),
  ("one argument", "(declare-const p Bool) (assert (and p)) (assert (or (not p)))"),
  ("xor", "(declare-const p Bool) (declare-const q Bool) (assert (xor p q true)) (assert p)
    (assert (not q))"),
  ("chains", "(declare-const x Int) (declare-const y Int) (assert (< 0 x y 2))"),
  ("other chains", "(declare-const x Int) (declare-const y Int) (assert (> 2 x y 0))
    (assert (>= x y x))"),
  ("sums", "(declare-const x Int) (declare-const y Int) (assert (= (+ x y 1) (- x (- y) 1)))"),
  ("products", "(declare-const x Int) (assert (= (* 2 x 3) 7))"),
  ("negative numbers", "(declare-const x Int) (assert (= (- x) (- 3))) (assert (distinct x 3))"),
  ("division", "(declare-const x Int) (assert (= x (- 7))) (assert (or (distinct (div x 2) (- 4))
    (distinct (mod x 2) 1)))"),
  ("absolute value", "(declare-const x Int) (assert (= x (- 5))) (assert (distinct (abs x) 5))"),
  ("divisible", "(declare-const x Int) (assert ((_ divisible 3) x)) (assert (= (mod x 3) 1))"),
  ("if-then-else", "(declare-const p Bool) (assert (= (ite p 1 2) 3))"),
  ("distinct", "(declare-const x Int) (assert (distinct x 1 2)) (assert (<= 1 x 2))"),
  ("distinct inside", "(declare-const x Int) (assert (and (distinct x 1 2) (<= 1 x 2)))"),
  ("declared sort", "(declare-sort U 0) (declare-sort V 0) (declare-fun f (U) V)
    (declare-const a U) (declare-const b U) (assert (= a b)) (assert (distinct (f a) (f b)))"),
  ("distinct in a declared sort", "(declare-sort U 0) (declare-const a U) (declare-const b U)
    (declare-const c U) (assert (distinct a b c)) (assert (= a c))"),
  ("distinct in a declared sort, inside", "(declare-sort U 0) (declare-const a U)
    (declare-const b U) (declare-const c U) (assert (and (distinct a b c) (= a c)))"),
  -- Eremos has one term for ten or more, except below a quantifier.
  ("ten distinct numbers", s!"(declare-const x Int) (assert (distinct {nine} x)) (assert (= x 4))"),
  ("ten distinct numbers, inside", s!"(declare-const x Int)
    (assert (let ((y x)) (and (distinct {nine} y) (= x 4))))"),
  ("ten distinct integers and reals", s!"(declare-const x Real) (declare-const p Bool)
    (assert (=> p (distinct {nine} x))) (assert (= x 4)) (assert p)"),
  ("ten distinct numbers below a quantifier and not", s!"(define-fun f ((x Int)) Bool (distinct {nine} x))
    (assert (forall ((x Int)) (f x))) (assert (f 4))"),
  ("ten distinct terms of a declared sort", s!"{tenConstants} (assert (distinct {ten})) (assert (= a j))"),
  ("ten distinct terms of a declared sort, inside",
    s!"{tenConstants} (assert (and (distinct {ten}) (= a j)))"),
  ("ten distinct terms with annotations",
    s!"{tenConstants} (assert (! (distinct {ten}) :weight 3)) (assert (= a j))"),
  ("two arguments", "(declare-fun f (Int Bool) Int) (assert (distinct (f 1 true) (f 1 (not false))))"),
  ("let", "(declare-const x Int) (assert (let ((y (+ x 1))) (let ((x y)) (= x (+ y 1)))))"),
  ("strings", "(assert (= \"a\" \"b\"))"),
  ("a quote in a string", "(declare-const s String) (assert (= s \"a\"\"b\")) (assert (= s \"ab\"))"),
  ("comments", "; (assert true)\r\n(assert ; true)\n false) ; \"\r\n"),
  ("defined function", "(define-fun twice ((x Int)) Int (* 2 x)) (assert (= (twice 3) 7))"),
  ("defined constant", "(declare-const x Int) (define-fun y () Int (+ x 1)) (assert (= x y))"),
  ("calls below different quantifiers", "(define-fun f ((x Int)) Bool (forall ((z Int)) (distinct z x)))
    (assert (exists ((a Int)) (f a))) (assert (exists ((b Int)) (and (> b 0) (f b))))"),
  ("a function that uses another, and a name that is bound where it is called",
    "(define-fun g ((x Int)) Int (+ x 1)) (define-fun f ((y Int)) Int (g (g y)))
    (assert (exists ((x Int) (y Int)) (and (= x y) (distinct (f x) (+ y 2)))))"),
  ("define-const", "(declare-const x Int) (define-const y Int (+ x 1)) (assert (= x y))"),
  ("defined sort", "(define-sort N () Int) (declare-const x N) (assert (distinct x x))"),
  ("forall", "(declare-fun p (Int) Bool) (assert (forall ((x Int)) (p x))) (assert (not (p 3)))"),
  ("exists", "(declare-fun p (Int) Bool) (assert (not (exists ((x Int) (y Int)) (p x))))
    (assert (p 3))"),
  ("nested quantifiers", "(declare-sort U 0) (declare-fun r (U U) Bool) (declare-const a U)
    (assert (forall ((x U) (y U)) (r x y))) (assert (exists ((x U)) (not (r x a))))"),
  ("capture", "(declare-fun r (Int Int) Bool) (assert (forall ((x Int))
    (let ((z x)) (forall ((x Int)) (r z x))))) (assert (not (r 1 2)))"),
  ("a function with a quantifier, below a quantifier and not",
    "(define-fun f ((y Int)) Bool (forall ((z Int)) (distinct z y))) (assert (f 1))
    (assert (forall ((x Int)) (or (f 1) (= x 0))))"),
  ("reals", "(declare-const x Real) (assert (< x 0.5)) (assert (> (* 2 x) 1))"),
  ("numerals in a logic of reals", "(set-logic QF_LRA) (declare-const x Real) (assert (< x 1))
    (assert (> (* 2 x) 2))"),
  ("only numerals in a logic of reals", "(set-logic QF_LRA) (declare-const x Real)
    (define-fun half ((y Real)) Real (/ y 2)) (assert (= (+ 1 2) (- 3) (half 1)))"),
  ("division of reals", "(declare-const x Real) (assert (= (/ x 2) (/ 1 3)))
    (assert (distinct x (/ 2 3)))"),
  ("integers and reals", "(declare-const n Int) (declare-const x Real) (assert (= x n))
    (assert (= x 1.5))"),
  ("rounding", "(declare-const x Real) (assert (= x 1.5)) (assert (or (is_int x)
    (distinct (to_int x) 1) (distinct (to_real 1) 1.0)))"),
  ("bits", "(assert (or (distinct (bvnot #b0101) #b1010) (distinct (bvand #xe #x7 #xc) #x4)
    (distinct (bvor #x1 #x2 #x8) #xb) (distinct (bvxor #xf #x3 #x1) #xd)
    (distinct (bvnand #xc #xa) #x7) (distinct (bvnor #xc #xa) #x1) (distinct (bvxnor #xc #xa) #x9)
    (distinct (bvcomp #xc #xc) #b1) (distinct (bvcomp #xc #xa) #b0)))"),
  ("bit-vector arithmetic", "(assert (or (distinct (bvneg #x3) #xd) (distinct (bvadd #x9 #x9 #x1) #x3)
    (distinct (bvmul #x3 #x3 #x3) #xb) (distinct (bvsub #x2 #x5) #xd) (distinct (bvudiv #xd #x4) #x3)
    (distinct (bvurem #xd #x4) #x1) (distinct (bvudiv #xd #x0) #xf) (distinct (bvurem #xd #x0) #xd)))"),
  ("signed division", "(assert (or (distinct (bvsdiv #x9 #x2) #xd) (distinct (bvsdiv #x7 #xe) #xd)
    (distinct (bvsdiv #x9 #xe) #x3) (distinct (bvsrem #x9 #x2) #xf) (distinct (bvsrem #x7 #xe) #x1)
    (distinct (bvsmod #x9 #x2) #x1) (distinct (bvsmod #x7 #xe) #xf) (distinct (bvsmod #x9 #xe) #xf)
    (distinct (bvsmod #x8 #x2) #x0)))"),
  ("shifts", "(assert (or (distinct (bvshl #x3 #x2) #xc) (distinct (bvlshr #x9 #x1) #x4)
    (distinct (bvashr #x9 #x1) #xc) (distinct (bvashr #x7 #x1) #x3) (distinct (bvashr #x8 #x9) #xf)))"),
  ("bit-vector comparisons", "(assert (not (and (bvult #x7 #x8) (bvule #x8 #x8) (bvugt #x8 #x7)
    (bvuge #x8 #x8) (bvslt #x8 #x7) (bvsle #x8 #x8) (bvsgt #x7 #x8) (bvsge #x7 #x7)
    (bvslt #x1 #x2) (bvslt #xe #xf))))"),
  ("parts of bit-vectors", "(assert (or (distinct (concat #b1 #b01 #b0) #xa)
    (distinct ((_ extract 2 1) #b0100) #b10) (distinct ((_ repeat 3) #b10) #b101010)
    (distinct ((_ repeat 1) #b10) #b10) (distinct ((_ zero_extend 2) #b10) #b0010)
    (distinct ((_ sign_extend 2) #b10) #b1110)))"),
  ("rotation", "(assert (or (distinct ((_ rotate_left 1) #b0011) #b0110)
    (distinct ((_ rotate_right 1) #b0011) #b1001) (distinct ((_ rotate_left 7) #b0011) #b1001)
    (distinct ((_ rotate_right 6) #b0010) #b1000) (distinct ((_ rotate_left 4) #b0010) #b0010)
    (distinct ((_ rotate_left 3) #b1) #b1)))"),
  ("bit-vectors and integers", "(assert (or (distinct (ubv_to_int #x9) 9)
    (distinct (sbv_to_int #x9) (- 7)) (distinct (sbv_to_int #x7) 7)
    (distinct ((_ int_to_bv 4) 18) (_ bv2 4)) (distinct ((_ int2bv 4) (- 1)) #xf)))"),
  ("unknown bit-vectors", "(declare-const x (_ BitVec 4)) (declare-const y (_ BitVec 4))
    (assert (bvslt x y)) (assert (bvsge x y))"),
  ("arrays", "(declare-const a (Array Int Int)) (declare-const i Int) (declare-const j Int)
    (assert (or (distinct (select (store a i 7) i) 7)
      (and (distinct i j) (distinct (select (store a i 7) j) (select a j)))))"),
  ("equal arrays", "(define-sort A () (Array Bool Int)) (declare-const a A) (declare-const b A)
    (assert (= (select a true) (select b true))) (assert (= (select a false) (select b false)))
    (assert (distinct a b))"),
  ("arrays of arrays", "(declare-const a (Array Int (Array Int Real))) (assert (distinct a
    (store a 1 (store (select a 1) 2 (select (select a 1) 2)))))"),
  ("a symbol is declared after a function that uses the operator",
    "(define-fun f ((x Real)) Int (to_int x)) (declare-fun to_int (Real) Int)
    (assert (distinct (f 1.5) 1))"),
  ("select is declared after a function that uses it", "(declare-const a (Array Int Int))
    (define-fun f ((i Int)) Int (select (store a i 1) i)) (declare-fun select (Int) Int)
    (assert (or (distinct (f 5) 1) (distinct (select 1) (select 1))))"),
  ("datatypes that are all ready", "(declare-datatypes ((A 0) (B 0) (C 0)) (((a) (toB (b1 B)))
    ((b) (toA (a1 A))) ((c (a2 A) (b2 B))))) (declare-const x C)
    (assert (or (distinct (a2 (c a b)) a) (distinct (c (a2 x) (b2 x)) x)))"),
  ("datatypes that need the one before", "(declare-datatypes ((A 0) (B 0) (C 0))
    (((a (b1 B))) ((b (c1 C))) ((c) (d (a1 A))))) (declare-const x A)
    (assert (not (= x (a (b (c1 (b1 x)))))))"),
  ("datatypes that need the one after", "(declare-datatypes ((A 0) (B 0) (C 0))
    (((a)) ((b (a1 A))) ((c (b1 B) (a2 A))))) (declare-const x C)
    (assert (distinct (a1 (b1 x)) (a2 x)))"),
  ("a local variable with the name of a constructor, after `as`", list ++
    "(assert (let ((nil x)) (distinct (as nil L) x)))"),
  ("a quantified variable with the name of a constructor, after `as`", list ++
    "(assert (exists ((nil L)) (distinct (as nil L) nil)))"),
  ("a parameter with the name of a constructor, after `as`", list ++
    "(define-fun f ((nil L)) L (as nil L)) (assert (distinct (f x) x))"),
  ("a constructor after `as`", list ++ "(assert (let ((y x)) (distinct (as nil L) nil)))"),
  ("a declared name after `as`", "(declare-const x Int) (assert (distinct (as x Int) x))"),
  ("a declared name of an operator after `as`",
    "(declare-const seq.empty String) (assert (distinct (as seq.empty String) \"a\"))
    (assert (distinct seq.empty \"a\")) (assert (= (as seq.empty String) \"a\"))"),
  ("a defined name after `as`", "(define-fun c () Int 3) (assert (distinct (as c Int) 3))"),
  ("operators on strings that are known",
    "(assert (or (distinct (str.++ \"a\" \"\" \"bc\") \"abc\") (distinct (str.len \"abc\") 3) (distinct (str.at \"abc\" 1) \"b\")
      (distinct (str.substr \"abcd\" 1 2) \"bc\") (not (str.prefixof \"a\" \"ab\")) (not (str.suffixof \"b\" \"ab\"))
      (not (str.contains \"abc\" \"bc\")) (distinct (str.indexof \"abcb\" \"b\" 2) 3)
      (distinct (str.replace \"aab\" \"a\" \"c\") \"cab\") (distinct (str.replace_all \"aab\" \"a\" \"c\") \"ccb\")))"),
  ("strings and numbers",
    "(assert (or (distinct (str.to_code \"a\") 97) (distinct (str.from_code 98) \"b\") (distinct (str.to_int \"12\") 12)
      (distinct (str.from_int 7) \"7\") (str.is_digit \"a\") (not (str.is_digit \"5\")) (distinct (_ char #x61) \"a\")))"),
  ("the order of strings",
    "(assert (or (not (str.< \"a\" \"ab\")) (str.< \"a\" \"a\") (not (str.<= \"a\" \"a\")) (str.<= \"b\" \"ab\")))"),
  ("a string that is not known",
    "(declare-const x String) (declare-const y String) (assert (= (str.++ x \"a\" y) \"ba\")) (assert (distinct x \"b\"))"),
  ("operators on a string that is not known",
    "(declare-const x String) (assert (= x \"ab\")) (assert (or (distinct (str.at x 1) \"b\") (not (str.prefixof \"a\" x)) (not (str.suffixof \"b\" x)) (str.is_digit x) (str.<= x \"aa\")))"),
  ("a function on strings",
    "(define-fun f ((x String)) String (str.++ x \"a\")) (assert (= (f \"b\") (f \"c\")))"),
  ("all strings",
    "(assert (forall ((x String)) (= (str.len x) 0)))"),
  ("regular expressions",
    "(assert (or (not (str.in_re \"aab\" (re.++ (re.* (str.to_re \"a\")) (re.range \"b\" \"c\")))) (str.in_re \"\" (re.+ re.allchar))
      (not (str.in_re \"\" (re.opt re.none))) (str.in_re \"a\" (re.comp re.all)) (str.in_re \"a\" (re.diff re.all (str.to_re \"a\")))
      (not (str.in_re \"a\" (re.inter re.all (re.union re.none (str.to_re \"a\")))))))"),
  ("a regular expression in a string",
    "(assert (or (distinct (str.indexof_re \"aab\" (str.to_re \"b\") 0) 2) (distinct (str.replace_re \"aab\" (re.+ (str.to_re \"a\")) \"c\") \"cab\")
      (distinct (str.replace_re_all \"aab\" (str.to_re \"a\") \"c\") \"ccb\")))"),
  ("repeated regular expressions",
    "(assert (or (not (str.in_re \"aa\" ((_ re.^ 2) (str.to_re \"a\")))) (str.in_re \"aaa\" ((_ re.loop 1 2) (str.to_re \"a\")))))"),
  ("names of regular expressions",
    "(define-fun r () RegLan (re.* (str.to_re \"ab\"))) (declare-const x String) (assert (let ((s (re.++ r r))) (str.in_re x s))) (assert (= x \"aba\"))"),
  ("equal regular expressions",
    "(define-fun r () RegLan (re.++ (str.to_re \"a\") re.allchar)) (assert (not (= r r (re.++ (str.to_re \"a\") re.allchar))))"),
  ("a pattern that the body does not have",
    "(declare-fun p (Int) Bool) (declare-fun q (Int) Bool) (assert (forall ((x Int)) (! (p x) :pattern ((q x))))) (assert (not (p 1)))"),
  ("the same regular expression",
    "(assert (distinct re.allchar re.allchar))")]

private def satCases : List (String × String) := [
  ("no assumptions", "(check-sat-assuming ()) (assert false)"),
  ("only the first query matters", "(declare-const p Bool) (check-sat-assuming (p)) (check-sat-assuming ((not p) p))"),
  ("no assertions", ""),
  ("integers", "(declare-const x Int) (assert (< 3 (* 2 x) 5))"),
  ("division by 0", "(declare-const x Int) (assert (distinct (div x 0) (div (+ x 1) 0)))"),
  ("functions", "(declare-sort U 0) (declare-fun f (U) U) (declare-const a U)
    (assert (distinct a (f a) (f (f a))))"),
  ("an assertion that is a `distinct` with annotations",
    "(declare-sort U 0) (declare-const a U) (declare-const b U) (declare-const c U)
    (assert (! (distinct a b c) :weight 3))"),
  ("quoted symbol", "(declare-const |a b| Int) (assert (= |a b| 1))"),
  ("reals", "(declare-const x Real) (assert (< 0 x (/ 1 1000)))"),
  ("numerals in a logic of reals", "(set-logic QF_LRA) (declare-const x Real)
    (assert (= (* 2 x) (- 3) (- 3.0)))"),
  ("bit-vectors", "(declare-const x (_ BitVec 4)) (assert (= (bvmul x #x3) #x1))"),
  ("overflow", "(declare-const x (_ BitVec 4)) (assert (bvslt (bvadd x #x1) x))"),
  ("different arrays", "(declare-const a (Array Int Int)) (declare-const b (Array Int Int))
    (assert (distinct a b)) (assert (= (select a 0) (select b 0)))"),
  ("strings",
    "(declare-const x String) (assert (= (str.len x) 2)) (assert (str.contains x \"b\"))"),
  ("a regular expression",
    "(declare-const x String) (assert (str.in_re x (re.+ (re.range \"a\" \"c\")))) (assert (distinct x \"a\" \"b\" \"c\"))"),
  ("parts of a string",
    "(declare-const x String) (declare-const y String) (assert (= (str.++ x y) \"ab\")) (assert (distinct x \"\" \"ab\"))")]

/-- `(or (or ... p))`, which Eremos reads as a term of size 2 ^ n. -/
private def nested (n : Nat) : String :=
  "(declare-const p Bool) (assert " ++ (List.range n).foldl (fun s _ => s!"(or {s})") "p" ++ ")"

/-- The theorem covers these texts, so their size does not matter. -/
private def large : List (String × String) := [
  ("terms that are repeated", nested 40),
  ("terms that are repeated, with a definition", "(define-fun f ((q Bool)) Bool (or q q)) (assert (f true)) " ++ nested 40)]

/-- Eremos's answer must not be given for these texts. -/
private def refused : List (String × String × String) := [
  ("differently", "Eremos drops the bars of a datatype's name",
    "(declare-datatype |a b| ((c) (d))) (declare-const x |a b|) (assert (distinct x x))"),
  ("Eremos cannot", "a pattern with a wrong sort",
    "(declare-fun p (Int) Bool) (assert (forall ((x Int)) (! (p x) :pattern ((p true)))))"),
  ("differently", "Eremos does not know that this logic has no integers",
    "(set-logic QF_NRAT) (assert (= (+ 1 2) 4))"),
  ("cannot", "an operator on integers in a logic of reals",
    "(set-logic QF_LRA) (assert (= (div 7 2) 4))"),
  ("Noesis cannot", "a reserved name", "(declare-const @x Int) (assert (distinct @x @x))"),
  ("cannot", "a declared name with a wrong sort after `as`",
    "(declare-const x Int) (assert (distinct (as x Bool) x))"),
  ("cannot", "a local variable with the name of a constructor and another sort, after `as`",
    list ++ "(assert (let ((nil 1)) (distinct (as nil L) x)))"),
  ("Noesis cannot", "use of a name from :named",
    "(declare-const p Bool) (assert (! p :named n)) (assert (not n))"),
  -- The theorem about Eremos's reader does not cover a logic after a definition, so `solve` compares.
  ("too large", "terms that are repeated", "(define-fun f ((x Bool)) Bool x) (set-logic QF_LRA) " ++ nested 40),
  ("differently", "the logic is set after a function is defined",
    "(define-fun f ((x Bool)) Bool (or x (= 1 2))) (set-logic QF_LRA) (assert (f false))"),
  ("Eremos cannot", "a function uses a symbol that is declared after it",
    "(define-fun f ((x Int)) Int (+ x y)) (declare-const y Int) (assert (= (f 1) y))"),
  ("Eremos cannot", "a function that is not used has a wrong sort",
    "(define-fun f ((x Int)) Bool x) (assert false)"),
  ("Eremos cannot", "a regular expression that depends on a term",
    "(declare-const x String) (assert (str.in_re \"a\" (str.to_re x)))"),
  ("Eremos cannot", "`distinct` with three regular expressions", "(assert (distinct re.none re.all re.allchar))"),
  -- Eremos reads the name `re.none` as the assertion that has it.
  ("differently", "`:named` hides a regular expression",
    "(assert (! (= 1 2) :named re.none)) (assert (= re.none re.none))"),
  ("Eremos cannot", "a quoted command", "(|assert| false)"),
  ("Eremos cannot", "a numeral with an underscore", "(assert (= (_ bv1_0 8) #x0a))"),
  ("Eremos cannot", "a sequence", "(declare-const x (Seq Int)) (assert (distinct x x))"),
  ("Noesis cannot", "a carriage return in a comment", "; c\r(assert false)\n"),
  ("Noesis cannot", "two tokens that touch", "(set-info :c #b012) (assert false)"),
  ("Eremos cannot", "a wrong sort", "(assert (+ 1 true))"),
  ("cannot", "an assumption that is not a formula", "(check-sat-assuming (1))"),
  ("Eremos cannot", "an assumption without a list", "(declare-const p Bool) (check-sat-assuming p)"),
  ("no query", "it exits", "(exit)")]

private def name : Eremos.Result → String
  | .sat _ => "sat" | .unsat => "unsat" | .unknown reason => s!"unknown ({reason})"

/-- The solver is interpreted here, so it is slow. It needs few steps for these. -/
private def answer (text : String) : Except String Eremos.Result :=
  solve (text ++ "\n(check-sat)") { steps := 1000 }

private def expect (expected : String) (cases : List (String × String)) : IO Unit := do
  for (what, text) in cases do
    match answer text with
    | .ok a => unless name a == expected do throw (IO.userError s!"{what}: {name a}")
    | .error msg => throw (IO.userError s!"{what}: {msg}")
  IO.println s!"{cases.length} {expected} cases pass"

def main : IO Unit := do
  expect "unsat" unsatCases
  expect "sat" satCases
  expect "sat" large
  for (reason, what, text) in refused do
    match answer text with
    | .ok a => throw (IO.userError s!"{what}: {name a}")
    | .error msg =>
      unless (msg.splitOn reason).length > 1 do throw (IO.userError s!"{what}: {msg}")
  IO.println s!"{refused.length} other texts are refused"
