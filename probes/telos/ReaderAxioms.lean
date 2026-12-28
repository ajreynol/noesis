import TelosAnswers

/-! Which axioms the theorems about Telos's reader use, and some texts that they cover or leave out. -/

open Noesis

run_cmd Lean.Elab.Command.liftCoreM do
  for thm in #[``TelosLexer.readSexps_ok, ``TelosTerms.yields_term, ``TelosDefinitions.moves_macro,
      ``TelosGenericBlocks.moves_generics, ``TelosInputs.reads_inputs, ``SortDefinitions.reads_inline,
      ``TelosScript.prepare_ok, ``TelosScript.readScript_terms, ``TelosScript.readScript_terms_generic] do
    let axioms ← Lean.collectAxioms thm
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on unexpected axiom {ax}"
    IO.println s!"{thm} axioms: {axioms}"

def tree := "(declare-datatypes ((Tree 0) (Forest 0))
  (((leaf) (node (val Int) (red Bool) (kids Forest))) ((nil) (cons (head Tree) (tail Forest)))))"

def list := "(declare-datatypes ((List 1)) ((par (X) ((nil) (cons (hd X) (tl (List X))))))) "

def nested (fields : String) := s!"(declare-datatypes ((P 1) (D 0) (U 0)) ((par (X) ((p (x X)))) ((d {fields})) ((a) (b)))) (declare-const e D) "

def f := "(declare-fun f (Int) Int) "

run_cmd do
  for (text, expected) in [
      ("(declare-const x Int) (assert (> x 0)) (check-sat)", true),
      (tree ++ " (declare-const x Tree) (assert ((_ is node) x)) (assert (red (head (kids x)))) (check-sat)", true),
      ("(declare-datatype E ((a) (b))) (declare-const x E) (assert (= x a)) (check-sat)", true),
      ("(declare-sort Type 0) (declare-const x Type) (assert (= x x)) (check-sat)", true),
      ("(declare-datatype E ((a) (b))) (declare-const x E) (assert (is-a x)) (check-sat)", false),
      ("(declare-datatype E ((a) (a))) (declare-const x E) (assert (= x a)) (check-sat)", false),
      ("(declare-datatype P (par (X) ((p (q X))))) (declare-const x (P Int)) (assert (= x x)) (check-sat)", false),
      ("(define-fun f () Int 1) (assert (= f 1)) (check-sat)", true),
      ("(define-const c Int 1) (assert (= c 1)) (check-sat)", true),
      ("(define-fun f ((x Int) (y Int)) Bool (< x y)) (declare-const a Int) (assert (f a (+ a 1))) (check-sat)", true),
      ("(define-fun f ((x Int)) Bool (exists ((y Int)) (< x y))) (assert (forall ((z Int)) (f z))) (check-sat)", true),
      -- Telos renames the `y` of the definition here.
      ("(define-fun f ((x Int)) Bool (exists ((y Int)) (< x y))) (assert (forall ((y Int)) (f y))) (check-sat)", false),
      ("(define-fun-rec f ((x Int)) Int (f x)) (assert (= (f 1) 1)) (check-sat)", false),
      ("(define-sort I () Int) (define-sort A () (Array I I)) (declare-const a A) (assert (forall ((i I)) (= (select a i) i))) (check-sat)", true),
      ("(declare-const s (Set Int)) (assert (distinct s (as set.empty (Set Int)))) (check-sat)", true),
      ("(define-sort S () (Set Int)) (declare-const s S) (assert (= s (as set.empty S))) (check-sat)", true),
      ("(declare-const s (Seq Int)) (assert (= s (as seq.empty (Seq Int)))) (check-sat)", true),
      ("(declare-datatype E ((a) (b))) (declare-const x E) (assert (= x (as a E))) (check-sat)", true),
      ("(declare-datatype E ((a) (b))) (define-sort F () E) (declare-const x F) (assert (= x (as |a| F))) (check-sat)", true),
      ("(declare-datatype P ((p (q Int)))) (assert (= (q ((as p P) 1)) 1)) (check-sat)", true),
      -- The local `a` hides the constructor.
      ("(declare-datatype E ((a) (b))) (assert (let ((a b)) (= (as a E) b))) (check-sat)", true),
      ("(declare-datatype E ((a) (b))) (assert (forall ((a E)) (= (as a E) a))) (check-sat)", true),
      -- Telos reads this as `x`, and does not look at the sort.
      ("(declare-const x Int) (assert (= (as x Int) 1)) (check-sat)", false),
      ("(assert (as true Bool)) (check-sat)", false),
      ("(define-sort P (X) (Array X X)) (declare-const a (P Int)) (assert (= a a)) (check-sat)", false),
      (f ++ "(assert (forall ((x Int)) (! (> (f x) 0) :pattern ((f x))))) (check-sat)", true),
      (f ++ "(assert (exists ((x Int)) (! (> (f x) x) :qid q :pattern ((f x) x) :pattern ((> (f x) x))))) (check-sat)", true),
      (f ++ "(assert (forall ((x Int)) (! (> (f x) 0) :no-pattern (f x) :weight 3 :skolemid s))) (check-sat)", true),
      (f ++ "(define-sort I () Int) (assert (forall ((x I)) (! (> (f x) 0) :pattern ((f x))))) (check-sat)", true),
      (f ++ "(define-fun p () Bool (forall ((x Int)) (! (> (f x) 0) :pattern ((f x))))) (assert p) (check-sat)", true),
      -- The body does not have all of these terms.
      (f ++ "(assert (forall ((x Int)) (! (> (f x) 0) :pattern ((f (f x)) (>= x 5)) :no-pattern (+ x 1)))) (check-sat)", true),
      (f ++ "(assert (forall ((x Int)) (! (> x 0) :pattern ((let ((y x)) (f y)) (exists ((z Int)) (= (f z) x)))))) (check-sat)", true),
      (f ++ "(define-fun p ((y Int)) Bool (forall ((x Int)) (! (> x y) :pattern ((f y) (f x))))) (assert (p 1)) (check-sat)", true),
      ("(declare-datatype L ((nil) (cons (hd Int) (tl L)))) (assert (forall ((x L)) (! (= x x) :pattern ((cons 1 (as nil L)))))) (check-sat)", true),
      (f ++ "(assert (forall ((x Int)) (! (> (f x) 0) :named n))) (check-sat)", false),
      (f ++ "(assert (! (> (f 1) 0) :pattern ((f 1)))) (check-sat)", false),
      ("(declare-const t (Tuple Int Bool)) (assert (= t (tuple 1 true))) (assert (= ((_ tuple.select 0) t) 2)) (check-sat)", true),
      ("(assert (= ((_ tuple.select 1) ((_ tuple.update 1) (tuple 1 2 3) 5)) 4)) (check-sat)", true),
      ("(declare-const t UnitTuple) (assert (distinct t tuple.unit)) (check-sat)", true),
      ("(declare-datatype D ((c (s (Tuple Int (Tuple Bool)))))) (declare-const x D) (assert (= (s x) (tuple 1 (tuple true)))) (check-sat)", true),
      ("(define-sort P () (Tuple Int Int)) (declare-fun f (P) (Set P)) (assert (exists ((x P)) (set.member x (f x)))) (check-sat)", true),
      ("(declare-const x Int) (assert (= ((_ tuple.project 0) (tuple x 1)) (tuple 1))) (check-sat)", false),
      -- A quantifier may use the name of an enclosing one where no name stands for a term with that variable.
      ("(assert (forall ((x Int)) (or (< x 0) (exists ((y Int) (x Int)) (= x y)) (> x 0)))) (check-sat)", true),
      ("(assert (forall ((x Int)) (exists ((x Bool)) (forall ((x Int)) (= x x))))) (check-sat)", true),
      ("(assert (forall ((x Int)) (let ((y x)) (exists ((x Int)) (= x y))))) (check-sat)", false),
      ("(define-fun f ((x Int)) Bool (exists ((y Int)) (forall ((y Int)) (< x y)))) (assert (f 1)) (check-sat)", false),
      (tree ++ " (declare-const x Tree) (assert (= ((_ update val) x 1) ((_ update kids) x nil))) (check-sat)", true),
      ("(declare-datatype P ((p (|a,| Int)))) (declare-const x P) (assert (= (|a,| ((_ update |a,|) x 3)) 3)) (check-sat)", true),
      ("(declare-datatype P ((p (a Int)))) (declare-const x P) (assert (= ((_ update a b) x 3) x)) (check-sat)", false),
      -- Telos takes the index for an argument, and looks for a function called `divisible` first.
      ("(declare-const x Int) (assert ((_ divisible 3) (+ x 1))) (assert (not ((_ divisible 2) x))) (check-sat)", true),
      ("(set-logic LRA) (declare-const x Int) (assert ((_ divisible 3) x)) (check-sat)", true),
      ("(assert (forall ((x Int)) (let ((y (* 2 x))) ((_ divisible 2) y)))) (check-sat)", true),
      ("(declare-fun divisible (Int Int) Bool) (declare-const x Int) (assert ((_ divisible 3) x)) (check-sat)", false),
      -- A function may have the name of an operator that takes at least as many arguments. With datatypes,
      -- `(is C x)` is a tester.
      ("(declare-fun is (Int Int) Int) (declare-const x Int) (assert (= (is x 1) x)) (check-sat)", true),
      ("(declare-fun is (Int Real) Bool) (assert (is 1 2.0)) (check-sat)", true),
      ("(declare-sort E 0) (declare-fun set.subset (E E) Bool) (declare-const x E) (assert (set.subset x x)) (check-sat)", true),
      ("(declare-const div Int) (assert (= div 1)) (assert (= (div 1 2) 0)) (check-sat)", true),
      ("(declare-fun is (Int Int) Int) (declare-datatype E ((a) (b))) (assert (= (is 1 1) 1)) (check-sat)", false),
      ("(declare-fun is ((Set Int) Int) Int) (declare-const x (Set Int)) (assert (= (is x 1) 1)) (check-sat)", true),
      ("(declare-datatype E ((a) (b))) (declare-fun is (E) Bool) (assert (is a)) (check-sat)", true),
      ("(declare-datatype E ((a) (b))) (declare-fun set.member (E (Set E)) E) (assert (= (set.member a (as set.empty (Set E))) b)) (check-sat)", true),
      ("(declare-fun abs (Int Int) Int) (assert (= (abs 1 1) 1)) (check-sat)", false),
      ("(declare-fun + (Int Int) Int) (assert (= (+ 1 1) 1)) (check-sat)", false),
      ("(define-fun is ((x Int) (y Int)) Int 1) (assert (= (is 1 1) 1)) (check-sat)", false),
      ("(assert (forall ((is Int)) (= is is))) (check-sat)", false),
      -- So may a constructor, a selector and a datatype.
      ("(declare-datatype L ((nil) (set.insert (hd Int) (tl L)))) (assert (= (hd (set.insert 1 nil)) 1)) (check-sat)", true),
      ("(declare-datatype L ((nil) (cons (abs Int) (tl L)))) (assert (= (abs (cons 1 nil)) 1)) (check-sat)", true),
      ("(declare-datatype E ((a) (is (b E)))) (assert ((_ is is) (is a))) (check-sat)", true),
      ("(declare-datatype is ((a) (b))) (declare-const x is) (assert (= x a)) (check-sat)", true),
      ("(declare-datatype E ((a) (is (b E) (c E)))) (assert (= (is a a) a)) (check-sat)", false),
      ("(declare-datatype E ((a) (abs (b E) (c E)))) (assert (= (abs a a) a)) (check-sat)", false),
      -- Noesis reads `(set.insert 1 nil)` as `(set.insert 1.0 nil)`, and Telos refuses it.
      ("(declare-datatype L ((nil) (set.insert (hd Real) (tl L)))) (assert (= (hd (set.insert 1.0 nil)) 1.0)) (check-sat)", false),
      -- A sort without arguments may have the name of one that takes some.
      ("(declare-sort Set 0) (declare-fun set.member (Int Set) Bool) (declare-const s Set) (assert (set.member 1 s)) (check-sat)", true),
      ("(declare-sort RegLan 0) (declare-const s RegLan) (assert (= s s)) (check-sat)", false),
      -- There may be anything after the first `check-sat`, and Noesis reads nothing of it.
      ("(declare-const x Int) (assert (> x 0)) (check-sat) (get-value (x (+ x 1)))", true),
      ("(declare-const x Int) (assert (> x 0)) (check-sat) (get-value ((! x :named y))) (check-sat) (get-info :all-statistics)", true),
      ("(define-sort I () Int) (declare-const x I) (assert (> x 0)) (check-sat) (define-sort P (X) X) (declare-const y (P I))", true),
      ("(declare-const x Int) (get-value (x)) (assert (> x 0)) (check-sat)", false),
      ("(declare-const x Int) (assert (> x 0))", false)] do
    unless TelosTheories.covers text = expected do throwError "covered: {!expected}, expected {expected}: {text}"
  -- Sorts with parameters. Noesis reads these texts with the instances that Telos has made.
  for (text, expected) in [
      ("(declare-sort P 1) (declare-const x (P Int)) (assert (= x x)) (check-sat)", some 1),
      ("(declare-sort U 0) (declare-sort P 2) (declare-const x (P U (P Int U))) (assert (= x x)) (check-sat)", some 3),
      (list ++ "(declare-const x (List Int)) (assert (= (hd (cons 1 x)) 1)) (check-sat)", some 1),
      (list ++ "(declare-sort U 0) (declare-fun f ((List U)) (List Int)) (declare-const x (List U)) (assert ((_ is cons) (f (tl x)))) (check-sat)", some 3),
      (list ++ "(assert (forall ((x (List (List Int)))) (= x (cons (hd x) (tl x))))) (check-sat)", some 2),
      ("(declare-datatypes ((A 1) (B 0)) ((par (X) ((a (x X) (b B)))) ((c) (d (y (A Bool)))))) (declare-const z B) (assert (= z (d (a true c)))) (check-sat)", some 2),
      -- A constructor does not use the parameter.
      ("(declare-datatype E (par (X Y) ((l (x X)) (r (y Y))))) (declare-const e (E Int Bool)) (assert (= (x e) 1)) (check-sat)", some 1),
      -- An instance is the sort of a field and an argument of another instance.
      (nested "(f (P Int)) (g (P (P Int)))" ++ "(assert (= (f e) (x (g e)))) (check-sat)", some 4),
      (nested "(g (P (P Int))) (f (P Int))" ++ "(assert (= (f e) (x (g e)))) (check-sat)", some 4),
      -- So is a datatype without parameters of the same block.
      (nested "(h (P U)) (k U)" ++ "(assert (= (x (h e)) (k e) a)) (check-sat)", some 3),
      (nested "(k U) (h (P U))" ++ "(declare-const z (P D)) (assert (= (k (x z)) (as b U))) (check-sat)", some 4),
      ("(declare-datatypes ((D 0) (P 1)) (((a) (d (f (P D)))) (par (X) ((p (x X)))))) (declare-const e D) (assert (= e a)) (check-sat)", none),
      (list ++ "(declare-const x (Tuple (List Int) (List (Tuple Int Int)))) (assert (= ((_ tuple.select 0) x) (cons 1 nil))) (check-sat)", some 2),
      -- What does not depend on parameters needs no list.
      ("(declare-const x Int) (assert (> x 0)) (check-sat)", some 0),
      (list ++ "(declare-const x (List Int)) (assert (= ((_ update hd) x 1) ((_ update tl) x x))) (check-sat)", some 1),
      (nested "(f (P Int)) (g (P (P Int)))" ++ "(assert (= ((_ update x) (g e) (f e)) (g ((_ update g) e (g e))))) (check-sat)", some 4),
      -- Constructors with their sorts.
      (list ++ "(assert (= (cons 1 (as nil (List Int))) (as nil (List Int)))) (check-sat)", some 1),
      (list ++ "(assert (= ((as cons (List Int)) 1 (as nil (List Int))) (as nil (List Int)))) (check-sat)", some 1),
      (list ++ "(assert (= (cons (as nil (List Int)) (as nil (List (List Int)))) (as nil (List (List Int))))) (check-sat)", some 2),
      (list ++ "(assert (forall ((nil (List Int))) (= (as nil (List Int)) nil))) (check-sat)", some 1),
      ("(declare-datatype E (par (X) ((a) (b (i Int))))) (assert (= (as a (E Bool)) ((as b (E Bool)) 1))) (check-sat)", some 1),
      -- These are not covered.
      (list ++ "(define-sort L () (List Int)) (declare-const x L) (assert (= x x)) (check-sat)", none),
      ("(declare-datatype P (par (X X) ((p (q X))))) (assert true) (check-sat)", none),
      (list ++ "(declare-const x (List Int)) (declare-const cons Int) (assert (= x x)) (check-sat)", none),
      ("(declare-datatype L (par (X) ((nil) (set.insert (hd X) (tl (L X)))))) (assert (= (hd (set.insert 1 (as nil (L Int)))) 1)) (check-sat)", none)] do
    unless (TelosTheories.proved text).map (·.length) = expected do
      throwError "covered with {(TelosTheories.proved text).map (·.length)} instances, expected {expected}: {text}"
  Lean.logInfo "the texts that the theorem covers are as expected"
