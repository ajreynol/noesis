import KairosTheories

/-! Problems in several theories, with proofs from cvc5 a307c0f79e in safe mode with
proof-print-reference. -/

open Noesis Noesis.LogosTheories Noesis.KairosTheories

run_cmd Lean.Elab.Command.liftCoreM do
  let axioms ← Lean.collectAxioms ``check_correct
  for ax in axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "check_correct depends on unexpected axiom {ax}"
  IO.println s!"check_correct axioms: {axioms}"

private def positive : List (String × String × String) := [
  ("functions",
   "(set-logic ALL)
(declare-sort U 0) (declare-fun f (U) U) (declare-const a U)
(assert (= (f a) a)) (assert (distinct (f (f a)) a))
(check-sat)",
   "(define @t1 () (f a))
(define @t2 () (f @t1))
(define @t3 () (distinct @t2 a))
(define @t4 () (not (= @t2 a)))
(define @t5 () (= a @t1))
(define @t6 () (= a @t2))
(assume @p1 (= @t1 a))
(assume @p2 @t3)
(step @p3 :rule eq-symm :args (@t2 a))
(step @p4 :rule cong :premises (@p3) :args (@t4))
(step @p5 :rule distinct-elim :args ((= @t3 @t4)))
(step @p6 :rule trans :premises (@p5 @p4))
(step @p7 :rule eq_resolve :premises (@p2 @p6))
(step @p8 :rule symm :premises (@p1))
(step @p9 :rule cong :premises (@p8) :args (@t1))
(step @p10 :rule trans :premises (@p8 @p9))
(assume-push @p17 @t5)
(step-pop @p18 :rule scope :premises (@p10))
(step @p12 :rule process_scope :premises (@p18) :args (@t6))
(step @p14 :rule implies_elim :premises (@p12))
(step @p15 :rule reordering :premises (@p14) :args ((or @t6 (not @t5))))
(step @p16 false :rule chain_m_resolution :premises (@p15 @p8 @p7) :args (false (@list false true) (@list @t5 @t6)))"),
  ("bit-vectors",
   "(set-logic ALL)
(declare-const x (_ BitVec 4))
(assert (= x #b0001)) (assert (bvult x #b0000))
(check-sat)",
   "(define @t1 () (bvult x #b0000))
(assume @p1 (= x #b0001))
(assume @p2 @t1)
(step @p3 :rule refl :args (false))
(step @p4 :rule evaluate :args ((@bv 0 4)))
(step @p5 :rule symm :premises (@p4))
(step @p6 :rule cong :premises (@p5) :args (@t1))
(step @p7 :rule cong :premises (@p6 @p3) :args ((= @t1 false)))
(step @p8 :rule symm :premises (@p7))
(step @p9 :rule bv-ult-zero-2 :args (x 4))
(step @p10 :rule eq_resolve :premises (@p9 @p8))
(step @p11 false :rule eq_resolve :premises (@p2 @p10))"),
  ("arrays",
   "(set-logic ALL)
(declare-const a (Array Int Int)) (declare-const i Int)
(assert (not (= (select (store a i 5) i) 5)))
(check-sat)",
   "(define @t1 () (= (select (store a i 5) i) 5))
(define @t2 () (not @t1))
(assume @p1 @t2)
(step @p2 :rule evaluate :args ((not true)))
(step @p3 :rule evaluate :args ((= 5 5)))
(step @p4 :rule refl :args (5))
(step @p5 :rule array-read-over-write :args (a i 5))
(step @p6 :rule cong :premises (@p5 @p4) :args (@t1))
(step @p7 :rule trans :premises (@p6 @p3))
(step @p8 :rule cong :premises (@p7) :args (@t2))
(step @p9 :rule trans :premises (@p8 @p2))
(step @p10 false :rule eq_resolve :premises (@p1 @p9))"),
  ("strings",
   "(set-logic ALL)
(declare-const s String)
(assert (= s \"ab\")) (assert (= (str.len s) 3))
(check-sat)",
   "(define @t1 () (str.len s))
(define @t2 () (= @t1 3))
(define @t3 () (str.len \"ab\"))
(assume @p1 (= s \"ab\"))
(assume @p2 @t2)
(step @p3 :rule evaluate :args ((= 2 3)))
(step @p4 :rule refl :args (3))
(step @p5 :rule evaluate :args (@t3))
(step @p6 :rule cong :premises (@p5 @p4) :args ((= @t3 3)))
(step @p7 :rule trans :premises (@p6 @p3))
(step @p8 :rule cong :premises (@p1) :args (@t1))
(step @p9 :rule cong :premises (@p8 @p4) :args (@t2))
(step @p10 :rule trans :premises (@p9 @p7))
(step @p11 false :rule eq_resolve :premises (@p2 @p10))"),
  ("sets",
   "(set-logic ALL)
(declare-const s (Set Int))
(assert (= s (as set.empty (Set Int)))) (assert (set.member 3 s))
(check-sat)",
   "(define @t1 () (set.member 3 s))
(assume @p1 (= s (as set.empty (Set Int))))
(assume @p2 @t1)
(step @p3 :rule refl :args ((as set.empty (Set Int))))
(step @p4 :rule sets-member-emp :premises (@p3) :args (3 (as set.empty (Set Int)) (Set Int)))
(step @p5 :rule cong :premises (@p1) :args (@t1))
(step @p6 :rule trans :premises (@p5 @p4))
(step @p7 false :rule eq_resolve :premises (@p2 @p6))"),
  ("datatypes",
   "(set-logic ALL)
(declare-datatypes ((Lst 0)) (((nil) (cons (head Int) (tail Lst)))))
(assert (= (cons 1 nil) nil))
(check-sat)",
   "(define @t1 () (cons 1 nil))
(assume @p1 (= @t1 nil))
(step @p2 :rule distinct_values :args (@t1 nil))
(step @p3 :rule false_intro :premises (@p2))
(step @p4 false :rule eq_resolve :premises (@p1 @p3))"),
  ("selectors",
   "(set-logic ALL)
(declare-datatypes ((Lst 0)) (((nil) (cons (head Int) (tail Lst)))))
(declare-const x Lst)
(assert (= x (cons 1 nil))) (assert (= (head x) 2))
(check-sat)",
   "(define @t1 () (cons 1 nil))
(define @t2 () (head x))
(define @t3 () (= @t2 2))
(define @t4 () (head @t1))
(assume @p1 (= x @t1))
(assume @p2 @t3)
(step @p3 :rule evaluate :args ((= 1 2)))
(step @p4 :rule refl :args (2))
(step @p5 :rule dt-collapse-selector :args ((= @t4 1)))
(step @p6 :rule cong :premises (@p5 @p4) :args ((= @t4 2)))
(step @p7 :rule trans :premises (@p6 @p3))
(step @p8 :rule cong :premises (@p1) :args (@t2))
(step @p9 :rule cong :premises (@p8 @p4) :args (@t3))
(step @p10 :rule trans :premises (@p9 @p7))
(step @p11 false :rule eq_resolve :premises (@p2 @p10))"),
  ("reals",
   "(set-logic QF_LRA)
(declare-const x Real)
(assert (< x (- 1.5))) (assert (> x (- 1.0)))
(check-sat)",
   "(define @t1 () (- 3/2))
(define @t2 () (- 1/1))
(define @t3 () (* -1/1 -1/1))
(define @t4 () (+ -3/2 @t3))
(define @t5 () (* -1/1 x))
(define @t6 () (+ x @t5))
(define @t7 () (>= @t6 @t4))
(define @t8 () (>= -1/1 x))
(define @t9 () (<= x @t2))
(define @t10 () (>= x @t1))
(assume @p1 (< x @t1))
(assume @p2 (> x @t2))
(step @p3 :rule evaluate :args ((not true)))
(step @p4 :rule evaluate :args ((>= 0/1 -1/2)))
(step @p5 :rule evaluate :args ((+ -3/2 1/1)))
(step @p6 :rule evaluate :args (@t3))
(step @p7 :rule refl :args (-3/2))
(step @p8 :rule nary_cong :premises (@p7 @p6) :args (@t4))
(step @p9 :rule trans :premises (@p8 @p5))
(step @p10 :rule arith_poly_norm :args ((= @t6 0/1)))
(step @p11 :rule cong :premises (@p10 @p9) :args (@t7))
(step @p12 :rule trans :premises (@p11 @p4))
(step @p13 :rule cong :premises (@p12) :args ((not @t7)))
(step @p14 :rule trans :premises (@p13 @p3))
(step @p15 :rule arith-elim-lt :args (@t6 @t4))
(step @p16 :rule trans :premises (@p15 @p14))
(step @p17 :rule arith_mult_neg :args (-1/1 (> x -1/1)))
(step @p18 :rule arith_poly_norm :args ((= (* -1/1 (- -1/1 x)) (* -1/1 (- @t5 1/1)))))
(step @p19 :rule arith_poly_norm_rel :premises (@p18) :args ((= @t8 (>= @t5 1/1))))
(step @p20 :rule arith-elim-leq :args (x -1/1))
(step @p21 :rule trans :premises (@p20 @p19))
(step @p22 :rule cong :premises (@p21) :args ((not (<= x -1/1))))
(step @p23 :rule symm :premises (@p20))
(step @p24 :rule cong :premises (@p23) :args ((not @t8)))
(step @p25 :rule arith-elim-gt :args (x -1/1))
(step @p26 :rule trans :premises (@p25 @p24))
(step @p27 :rule trans :premises (@p26 @p22))
(step @p28 :rule symm :premises (@p27))
(step @p29 :rule evaluate :args (@t2))
(step @p30 :rule cong :premises (@p29) :args (@t9))
(step @p31 :rule trans :premises (@p30 @p21))
(step @p32 :rule cong :premises (@p31) :args ((not @t9)))
(step @p33 :rule arith-elim-leq :args (x @t2))
(step @p34 :rule symm :premises (@p33))
(step @p35 :rule cong :premises (@p34) :args ((not (>= @t2 x))))
(step @p36 :rule arith-elim-gt :args (x @t2))
(step @p37 :rule trans :premises (@p36 @p35))
(step @p38 :rule trans :premises (@p37 @p32))
(step @p39 :rule eq_resolve :premises (@p2 @p38))
(step @p40 :rule eq_resolve :premises (@p39 @p28))
(step @p41 :rule evaluate :args ((< -1/1 0/1)))
(step @p42 :rule true_elim :premises (@p41))
(step @p43 :rule and_intro :premises (@p42 @p40))
(step @p44 :rule modus_ponens :premises (@p43 @p17))
(step @p45 :rule arith-elim-lt :args (x -3/2))
(step @p46 :rule symm :premises (@p45))
(step @p47 :rule evaluate :args (@t1))
(step @p48 :rule cong :premises (@p47) :args (@t10))
(step @p49 :rule cong :premises (@p48) :args ((not @t10)))
(step @p50 :rule arith-elim-lt :args (x @t1))
(step @p51 :rule trans :premises (@p50 @p49))
(step @p52 :rule eq_resolve :premises (@p1 @p51))
(step @p53 :rule eq_resolve :premises (@p52 @p46))
(step @p54 :rule arith_sum_ub :premises (@p53 @p44))
(step @p55 false :rule eq_resolve :premises (@p54 @p16))"),
  ("quantifiers",
   "(set-logic ALL)
(declare-fun p (Int) Bool)
(assert (forall ((x Int)) (p x))) (assert (not (p 3)))
(check-sat)",
   "(define @t1 () (@var \"x\" Int))
(define @t2 () (forall (@list @t1) (p @t1)))
(define @t3 () (p 3))
(assume @p1 @t2)
(assume @p2 (not @t3))
(step @p3 :rule instantiate :premises (@p1) :args ((@list 3)))
(assume-push @p10 @t2)
(step-pop @p11 :rule scope :premises (@p3))
(step @p5 :rule process_scope :premises (@p11) :args (@t3))
(step @p7 :rule implies_elim :premises (@p5))
(step @p8 :rule reordering :premises (@p7) :args ((or @t3 (not @t2))))
(step @p9 false :rule chain_m_resolution :premises (@p8 @p2 @p1) :args (false (@list true false) (@list @t3 @t2)))"),
  ("parameters",
   "(set-logic ALL)
(declare-datatypes ((List 1)) ((par (T) ((nil) (cons (head T) (tail (List T)))))))
(declare-const x (List Int)) (declare-const y (List Bool))
(assert (= x (cons 1 (as nil (List Int))))) (assert (= (head x) 2)) (assert (head y))
(check-sat)",
   "(define @t1 () (as nil (List Int)))
(define @t2 () (cons 1 @t1))
(define @t3 () (= x @t2))
(define @t4 () (head x))
(define @t5 () (= @t4 2))
(define @t6 () (head (cons 1 @t1)))
(assume @p1 @t3)
(assume @p2 @t5)
(assume @p3 (head y))
(step @p4 :rule evaluate :args ((= 1 2)))
(step @p5 :rule refl :args (2))
(step @p6 :rule dt-collapse-selector :args ((= @t6 1)))
(step @p7 :rule cong :premises (@p6 @p5) :args ((= @t6 2)))
(step @p8 :rule trans :premises (@p7 @p4))
(step @p9 :rule refl :args (@t2))
(step @p10 :rule cong :premises (@p9) :args (@t3))
(step @p11 :rule eq_resolve :premises (@p1 @p10))
(step @p12 :rule cong :premises (@p11) :args (@t4))
(step @p13 :rule cong :premises (@p12 @p5) :args (@t5))
(step @p14 :rule trans :premises (@p13 @p8))
(step @p15 false :rule eq_resolve :premises (@p2 @p14))"),
  ("instance that no sort mentions",
   "(set-logic ALL)
(declare-datatypes ((Pair 2)) ((par (X Y) ((pair (fst X) (snd Y))))))
(assert (= (fst (pair 1 true)) 2))
(check-sat)",
   "(define @t1 () (pair 1 true))
(define @t2 () (fst @t1))
(define @t3 () (= @t2 2))
(assume @p1 @t3)
(step @p2 :rule evaluate :args ((= 1 2)))
(step @p3 :rule refl :args (2))
(step @p4 :rule dt-collapse-selector :args ((= (fst (pair 1 true)) 1)))
(step @p5 :rule refl :args (@t1))
(step @p6 :rule cong :premises (@p5) :args (@t2))
(step @p7 :rule trans :premises (@p6 @p4))
(step @p8 :rule cong :premises (@p7 @p3) :args (@t3))
(step @p9 :rule trans :premises (@p8 @p2))
(step @p10 false :rule eq_resolve :premises (@p1 @p9))"),
  ("mutual datatypes with parameters",
   "(set-logic ALL)
(declare-datatypes ((Tree 1) (Forest 1)) ((par (T) ((node (label T) (children (Forest T))))) (par (T) ((none) (more (first (Tree T)) (rest (Forest T)))))))
(declare-const t (Tree Int))
(assert (= t (node 1 (as none (Forest Int))))) (assert (= (label t) 2))
(check-sat)",
   "(define @t1 () (as none (Forest Int)))
(define @t2 () (node 1 @t1))
(define @t3 () (= t @t2))
(define @t4 () (label t))
(define @t5 () (= @t4 2))
(define @t6 () (label (node 1 @t1)))
(assume @p1 @t3)
(assume @p2 @t5)
(step @p3 :rule evaluate :args ((= 1 2)))
(step @p4 :rule refl :args (2))
(step @p5 :rule dt-collapse-selector :args ((= @t6 1)))
(step @p6 :rule cong :premises (@p5 @p4) :args ((= @t6 2)))
(step @p7 :rule trans :premises (@p6 @p3))
(step @p8 :rule refl :args (@t2))
(step @p9 :rule cong :premises (@p8) :args (@t3))
(step @p10 :rule eq_resolve :premises (@p1 @p9))
(step @p11 :rule cong :premises (@p10) :args (@t4))
(step @p12 :rule cong :premises (@p11 @p4) :args (@t5))
(step @p13 :rule trans :premises (@p12 @p7))
(step @p14 false :rule eq_resolve :premises (@p2 @p13))"),
  ("quantifier over an instance",
   "(set-logic ALL)
(declare-datatypes ((Box 1)) ((par (T) ((box (open T))))))
(declare-fun p ((Box Int)) Bool)
(assert (forall ((b (Box Int))) (p b))) (assert (not (p (box 3))))
(check-sat)",
   "(define @t1 () (@var \"b\" (Box Int)))
(define @t2 () (forall (@list @t1) (p @t1)))
(define @t3 () (box 3))
(define @t4 () (p @t3))
(define @t5 () (not @t4))
(define @t6 () (box 3))
(define @t7 () (p @t6))
(assume @p1 @t2)
(assume @p2 @t5)
(step @p3 :rule refl :args (@t3))
(step @p4 :rule cong :premises (@p3) :args (@t4))
(step @p5 :rule cong :premises (@p4) :args (@t5))
(step @p6 :rule eq_resolve :premises (@p2 @p5))
(step @p7 :rule instantiate :premises (@p1) :args ((@list @t6)))
(assume-push @p14 @t2)
(step-pop @p15 :rule scope :premises (@p7))
(step @p9 :rule process_scope :premises (@p15) :args (@t7))
(step @p11 :rule implies_elim :premises (@p9))
(step @p12 :rule reordering :premises (@p11) :args ((or @t7 (not @t2))))
(step @p13 false :rule chain_m_resolution :premises (@p12 @p6 @p1) :args (false (@list true false) (@list @t7 @t2)))"),
  ("declared sort with arguments",
   "(set-logic ALL)
(declare-sort F 2) (declare-sort U 0)
(declare-const a (F Int U)) (declare-const b (F Int U)) (declare-fun f ((F Int U)) Int)
(assert (= a b)) (assert (distinct (f a) (f b)))
(check-sat)",
   "(define @t1 () (f b))
(define @t2 () (f a))
(define @t3 () (distinct @t2 @t1))
(define @t4 () (= @t2 @t1))
(define @t5 () (not @t4))
(assume @p1 (= a b))
(assume @p2 @t3)
(step @p3 :rule evaluate :args ((not true)))
(step @p4 :rule eq-refl :args (@t1))
(step @p5 :rule cong :premises (@p4) :args ((not (= @t1 @t1))))
(step @p6 :rule trans :premises (@p5 @p3))
(step @p7 :rule refl :args (@t1))
(step @p8 :rule cong :premises (@p1) :args (@t2))
(step @p9 :rule cong :premises (@p8 @p7) :args (@t4))
(step @p10 :rule cong :premises (@p9) :args (@t5))
(step @p11 :rule trans :premises (@p10 @p6))
(step @p12 :rule distinct-elim :args ((= @t3 @t5)))
(step @p13 :rule eq_resolve :premises (@p2 @p12))
(step @p14 false :rule eq_resolve :premises (@p13 @p11))"),
  ("tuples",
   "(set-logic ALL)
(declare-const t (Tuple Int Bool))
(assert (= t (tuple 1 true))) (assert (= ((_ tuple.select 0) t) 2))
(check-sat)",
   "(define @t1 () (tuple 1 true))
(define @t2 () (tuple.select 0 t))
(define @t3 () (= @t2 2))
(define @t4 () (tuple.select 0 @t1))
(assume @p1 (= t @t1))
(assume @p2 @t3)
(step @p3 :rule evaluate :args ((= 1 2)))
(step @p4 :rule refl :args (2))
(step @p5 :rule dt-collapse-selector :args ((= @t4 1)))
(step @p6 :rule cong :premises (@p5 @p4) :args ((= @t4 2)))
(step @p7 :rule trans :premises (@p6 @p3))
(step @p8 :rule cong :premises (@p1) :args (@t2))
(step @p9 :rule cong :premises (@p8 @p4) :args (@t3))
(step @p10 :rule trans :premises (@p9 @p7))
(step @p11 false :rule eq_resolve :premises (@p2 @p10))"),
  ("tuple update",
   "(set-logic ALL)
(assert (= ((_ tuple.select 1) ((_ tuple.update 1) (tuple 1 2 3) 5)) 4))
(check-sat)",
   "(define @t1 () (tuple.update 1 (tuple 1 2 3) 5))
(define @t2 () (tuple.select 1 @t1))
(define @t3 () (= @t2 4))
(define @t4 () (tuple 1 5 3))
(assume @p1 @t3)
(step @p2 :rule evaluate :args ((= 5 4)))
(step @p3 :rule refl :args (4))
(step @p4 :rule dt-collapse-selector :args ((= (tuple.select 1 @t4) 5)))
(step @p5 :rule dt-collapse-updater :args ((= @t1 @t4)))
(step @p6 :rule cong :premises (@p5) :args (@t2))
(step @p7 :rule trans :premises (@p6 @p4))
(step @p8 :rule cong :premises (@p7 @p3) :args (@t3))
(step @p9 :rule trans :premises (@p8 @p2))
(step @p10 false :rule eq_resolve :premises (@p1 @p9))")]

private def checkPair (name problem proof : String) (expected : Bool) : IO Unit := do
  match check problem proof with
  | .ok () => unless expected do throw (IO.userError s!"{name}: unexpected success")
  | .error msg => if expected then throw (IO.userError s!"{name}: {msg}")
  IO.println s!"{name} passed"

/-- Give Kairos a valid pair, and Noesis the text of another problem. -/
private def mismatch (name problem : String) (change : String → String) : IO Unit := do
  let some (_, text, proof) := positive.find? (·.1 == problem) | throw (IO.userError "no fixture")
  let other := change text
  if other == text then throw (IO.userError s!"{name}: the text did not change")
  let .ok (some q) := Kairos.Parser.parseProof proof (some text)
    | throw (IO.userError "could not read the valid pair")
  match certify other q with
  | .error "Noesis and Kairos read this problem differently" =>
    IO.println s!"{name}: disagreement detected"
  | .error msg => throw (IO.userError s!"{name}: unexpected error {msg}")
  | .ok _ => throw (IO.userError s!"{name}: accepted another problem")

def main : IO Unit := do
  for (name, problem, proof) in positive do checkPair name problem proof true
  mismatch "other constant" "bit-vectors" (·.replace "#b0001" "#b0000")
  mismatch "other operator" "bit-vectors" (·.replace "bvult" "bvslt")
  mismatch "other string" "strings" (·.replace "\"ab\"" "\"abc\"")
  mismatch "other constructors" "datatypes" (·.replace "((nil) (cons" "((nil) (nil2) (cons")
  mismatch "other instance" "quantifier over an instance"
    fun text => (text.replace "Box Int" "Box Bool").replace "(box 3)" "(box true)"
  mismatch "other component" "tuples" (·.replace "tuple 1 true" "tuple 3 true")
  mismatch "other quantifier" "quantifiers" (·.replace "forall" "exists")
  -- Kairos reads the integer 1 next to a real as it is, which has no meaning.
  let mixed := "(set-logic ALL) (declare-const x Real) (assert (> x 1)) (assert (not (> x 1)))
    (check-sat)"
  checkPair "integer in a real position" mixed "(assume @p1 (> x 1))
(assume @p2 (not (> x 1)))
(step @p3 false :rule contra :premises (@p1 @p2))" false
  checkPair "ill-sorted" "(set-logic ALL) (assert (= #b01 #b001)) (check-sat)"
    "(assume @p1 false)" false
