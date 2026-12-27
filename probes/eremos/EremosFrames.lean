import EremosNodes

/-!
# Whatever Eremos reads, it only adds nodes

Eremos reads some terms that are no part of an assertion, such as the patterns of a quantifier. So we
need to know that reading them does not change what is there already.
-/

namespace Noesis.EremosNodes

set_option autoImplicit false

open Smtm SmtEval
open Eremos (Node Op Srt Builder ReadM Global Item Locals WordUnary WordBinary TextOp)
open Eremos.Reader

/-! ## Whatever Eremos reads, it only adds nodes -/

/-- What a step of the reader does that only adds nodes. -/
structure After (b b' : Builder) : Prop where
  good : Good b'
  adds : Adds b b'
  names : SameNames b b'

theorem After.refl {b : Builder} (hb : Good b) : After b b := ⟨hb, .refl _, .refl _⟩

theorem After.trans {b b' b'' : Builder} (h : After b b') (h' : After b' b'') : After b b'' :=
  ⟨h'.good, h.adds.trans h'.adds, h.names.trans h'.names⟩

/-- If the nodes `args` exist, then the step only adds nodes, and those in its result exist. -/
structure Keeps {α : Type} (args : List Nat) (P : α → List Nat) (m : ReadM α) : Prop where of ::
  after : ∀ {b b' : Builder} {a : α}, Good b → (∀ i ∈ args, i < b.nodes.size) → m b = .ok (a, b') →
    After b b' ∧ ∀ i ∈ P a, i < b'.nodes.size

/-- The step only adds nodes. -/
@[simp] abbrev noNode {α : Type} (_ : α) : List Nat := []
/-- The result is a node. -/
@[simp] abbrev oneNode (i : Nat) : List Nat := [i]
/-- The result is a list of nodes. -/
@[simp] abbrev allNodes (is : List Nat) : List Nat := is

theorem After.lt {b b' : Builder} (h : After b b') {args : List Nat} (ha : ∀ i ∈ args,
    i < b.nodes.size) :
    ∀ i ∈ args, i < b'.nodes.size := fun i hi => Nat.lt_of_lt_of_le (ha i hi) h.adds.nodes.size

section

variable {α β : Type} {args : List Nat}

theorem Keeps.bind {Q : α → List Nat} {P : β → List Nat} {m : ReadM α} {f : α → ReadM β}
    (hm : Keeps args Q m)
    (hf : ∀ a, Keeps (Q a ++ args) P (f a)) : Keeps args P (m >>= f) := by
  refine ⟨fun {b b' a} hb ha h => ?_⟩
  obtain ⟨x, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨h1, hq⟩ := hm.after hb ha h1
  obtain ⟨h2, hp⟩ := (hf x).after h1.good (List.forall_mem_append.mpr ⟨hq, h1.lt ha⟩) h
  exact ⟨h1.trans h2, hp⟩

theorem Keeps.pure {P : α → List Nat} {a : α} (h : ∀ i ∈ P a, i ∈ args) :
    Keeps args P (pure a) := by
  refine ⟨fun {b b' a} hb ha h => ?_⟩
  obtain ⟨rfl, rfl⟩ := pure_ok.mp h
  exact ⟨.refl hb, fun i hi => ha i (‹∀ i ∈ _, _› i hi)⟩

theorem Keeps.get : Keeps args noNode get := by
  refine ⟨fun {b b' a} hb ha h => ?_⟩
  obtain ⟨rfl, rfl⟩ := get_ok.mp h
  exact ⟨.refl hb, by simp⟩

theorem Keeps.malformed {P : α → List Nat} {m : String} : Keeps args P (malformed m : ReadM α) :=
  ⟨fun _ _ h => (malformed_ok.mp h).elim⟩
theorem Keeps.unsupported {P : α → List Nat} {m : String} : Keeps args P (unsupported m : ReadM α)
    :=
  ⟨fun _ _ h => (unsupported_ok.mp h).elim⟩

theorem Keeps.refuse {P : α → List Nat} {m : String} {f : β → ReadM α} :
    Keeps args P ((Eremos.Reader.malformed m : ReadM β) >>= f) := by
  refine ⟨fun _ _ h => ?_⟩
  obtain ⟨_, _, h, -⟩ := bind_ok.mp h
  exact (malformed_ok.mp h).elim
theorem Keeps.decline {P : α → List Nat} {m : String} {f : β → ReadM α} :
    Keeps args P ((Eremos.Reader.unsupported m : ReadM β) >>= f) := by
  refine ⟨fun _ _ h => ?_⟩
  obtain ⟨_, _, h, -⟩ := bind_ok.mp h
  exact (unsupported_ok.mp h).elim

theorem Keeps.mk {op : Op} {is : List Nat} {name : String} :
    Keeps args oneNode (mk op is name) := by
  refine ⟨fun {b b' a} hb ha h => ?_⟩
  obtain ⟨ss, s, hss, hs, hm⟩ := mk_ok hb h
  exact ⟨⟨hm.good, hm.adds, hm.names⟩, by simpa using hm.good.size ▸ hm.has.lt⟩

theorem Keeps.mapM {f : α → ReadM Nat} (hf : ∀ {args : List Nat} a, Keeps args oneNode (f a)) :
    ∀ {args : List Nat} (xs : List α), Keeps args allNodes (xs.mapM f)
  | _, [] => by rw [List.mapM_nil]; exact .pure (by simp)
  | _, x :: xs => by
    rw [List.mapM_cons]
    exact .bind (hf x) fun _ => .bind (.mapM hf xs) fun _ => .pure (by simp; grind)

theorem Keeps.mapM_none {f : α → ReadM β} (hf : ∀ {args : List Nat} a, Keeps args noNode (f a)) :
    ∀ {args : List Nat} (xs : List α), Keeps args noNode (xs.mapM f)
  | _, [] => by rw [List.mapM_nil]; exact .pure (by simp)
  | _, x :: xs => by
    rw [List.mapM_cons]
    exact .bind (hf x) fun _ => .bind (.mapM_none hf xs) fun _ => .pure (by simp)

theorem Keeps.foldlM {f : Nat → α → ReadM Nat} (hf : ∀ {args : List Nat} a x,
    Keeps args oneNode (f a x)) :
    ∀ {args : List Nat} (xs : List α) {a : Nat}, a ∈ args → Keeps args oneNode (xs.foldlM f a)
  | _, [], _, h => by rw [List.foldlM_nil]; exact .pure (by simpa using h)
  | _, x :: xs, a, _ => by
    rw [List.foldlM_cons]; exact .bind (hf a x) fun _ => .foldlM hf xs (by simp)

theorem Keeps.any {P : α → List Nat} {m : ReadM α} (h : Keeps args P m) : Keeps args noNode m :=
  ⟨fun hb ha h' => ⟨(h.after hb ha h').1, by simp⟩⟩

end

open Lean in
/-- Go through a step, given lemmas on the steps inside it. -/
macro "keeps" "[" ts:term,* "]" : tactic => do
  let mut alts : Array (TSyntax ``Lean.Parser.Tactic.tacticSeq) := #[]
  for t in ts.getElems do alts := alts.push (← `(tacticSeq| with_reducible apply $t))
  for t in [``Keeps.pure, ``Keeps.malformed, ``Keeps.unsupported, ``Keeps.get, ``Keeps.mk,
    ``Keeps.refuse,
      ``Keeps.decline, ``Keeps.bind,
      ``Keeps.mapM, ``Keeps.mapM_none, ``Keeps.foldlM] do
    alts := alts.push (← `(tacticSeq| with_reducible apply $(mkIdent t)))
  `(tactic| repeat' first $[| $alts]* | (simp; done) | (simp; grind) | intro _ | split | dsimp only)

section

variable {args : List Nat} {a b k n : Nat} {name : String} {is : List Nat}

theorem keeps_not : Keeps args oneNode (mkNot a name) := .mk
theorem keeps_int {n : Int} : Keeps args oneNode (mkInt n) := .mk
theorem keeps_real {q : Rat} : Keeps args oneNode (mkReal q) := .mk
theorem keeps_literal : Keeps args noNode (literal? a) := by unfold literal?; keeps []
theorem keeps_realLiteral : Keeps args noNode (realLiteral? a) := by unfold realLiteral?; keeps []
theorem keeps_isReal : Keeps args noNode (isReal a) := by unfold isReal; keeps []

theorem keeps_toReal (h : a ∈ args) : Keeps args oneNode (mkToReal a name) := by
  unfold mkToReal; keeps [keeps_isReal, keeps_literal, keeps_real]

/-- A step for each of some nodes that exist. -/
theorem keeps_each {f : Nat → ReadM Nat} (hf : ∀ {args : List Nat} {a : Nat}, a ∈ args →
    Keeps args oneNode (f a)) :
    ∀ {args : List Nat} {is : List Nat}, (∀ i ∈ is, i ∈ args) → Keeps args allNodes (is.mapM f)
  | _, [], _ => by rw [List.mapM_nil]; exact .pure (by simp)
  | _, i :: is, h => by
    rw [List.mapM_cons]
    exact .bind (hf (h i (by simp))) fun _ => .bind (keeps_each hf (by grind)) fun _ =>
      .pure (by simp; grind)

theorem keeps_reals (h : ∀ i ∈ is, i ∈ args) : Keeps args allNodes (is.mapM (mkToReal · name)) :=
    keeps_each keeps_toReal h

theorem keeps_mixed (h : ∀ i ∈ is, i ∈ args) : Keeps args allNodes (mixed is name) := by
  unfold mixed
  refine .bind .get fun b => ?_
  dsimp only
  split
  · refine keeps_each (fun ha => ?_) (by simpa using h)
    split
    · exact keeps_toReal ha
    · exact .pure (by simpa using ha)
  · exact .pure (by simpa using h)

theorem keeps_numeric {f g : Op} : Keeps args oneNode (mkNumeric f g name a b) :=
    .bind keeps_isReal fun _ => .mk
theorem keeps_add : Keeps args oneNode (mkAdd name a b) := keeps_numeric
theorem keeps_mul : Keeps args oneNode (mkMul name a b) := keeps_numeric
theorem keeps_le : Keeps args oneNode (mkLe name a b) := keeps_numeric

theorem keeps_neg : Keeps args oneNode (mkNeg a) := by
  unfold mkNeg; keeps [keeps_literal, keeps_realLiteral, keeps_int, keeps_real, keeps_isReal,
    keeps_mul]

theorem keeps_sub : Keeps args oneNode (mkSub a b) := .bind keeps_neg fun _ => keeps_add
theorem keeps_lt : Keeps args oneNode (mkLt a b name) := .bind keeps_le fun _ => keeps_not

theorem keeps_ratio : Keeps args oneNode (mkRatio name a b) := by
  unfold mkRatio; keeps [keeps_realLiteral, keeps_real, keeps_mul]

theorem keeps_divMod {f : Int → Op} {g : Op} : Keeps args oneNode (mkDivMod f g name a b) := by
  unfold mkDivMod; keeps [keeps_literal]

theorem keeps_left {f : Nat → Nat → ReadM Nat} (hf : ∀ {args : List Nat} a b,
    Keeps args oneNode (f a b))
    (h : ∀ i ∈ is, i ∈ args) : Keeps args oneNode (leftAssoc f is) := by
  cases is with
  | nil => exact .malformed
  | cons i is => exact .foldlM hf is (h i (by simp))

theorem keeps_and (h : ∀ i ∈ is, i ∈ args) : Keeps args oneNode (conjunction is) := by
  unfold conjunction
  split
  · exact .mk
  · exact keeps_left (fun _ _ => .mk) h

theorem keeps_chain {f : Nat → Nat → ReadM Nat} (hf : ∀ {args : List Nat} a b,
    Keeps args oneNode (f a b)) :
    Keeps args oneNode (chain f is) := by
  unfold chain
  exact .bind (.mapM (fun x => hf x.1 x.2) _) fun _ => keeps_and (by simp; grind)

theorem keeps_width : Keeps args noNode (widthOf a name) := by unfold widthOf; keeps []
theorem keeps_checkWidth : Keeps args noNode (checkWidth k) := by unfold checkWidth; keeps []
theorem keeps_word : Keeps args oneNode (mkWord k n) := .bind keeps_checkWidth fun _ => .mk
theorem keeps_unary {f : WordUnary} : Keeps args oneNode (mkUnary f name a) :=
    .bind keeps_width fun _ => .mk
theorem keeps_binary {f : WordBinary} : Keeps args oneNode (mkBinary f name a b) :=
    .bind keeps_width fun _ => .mk
theorem keeps_wordLe : Keeps args oneNode (mkWordLe name a b) := .bind .mk fun _ => keeps_not
theorem keeps_sign : Keeps args oneNode (mkSign name a) := .bind keeps_width fun _ => .mk
theorem keeps_negative : Keeps args oneNode (mkNegative name a) := by
  unfold mkNegative; keeps [keeps_sign, keeps_word]
theorem keeps_signedLt : Keeps args oneNode (mkSignedLt name a b) := by
  unfold mkSignedLt; keeps [keeps_sign, keeps_word, keeps_negative]
theorem keeps_signedLe : Keeps args oneNode (mkSignedLe name a b) := .bind keeps_signedLt fun _ =>
    keeps_not
theorem keeps_magnitude : Keeps args oneNode (mkMagnitude name a) := by
  unfold mkMagnitude; keeps [keeps_negative, keeps_unary]
theorem keeps_shift : Keeps args oneNode (mkArithmeticShift name a b) := by
  unfold mkArithmeticShift; keeps [keeps_negative, keeps_unary, keeps_binary]
theorem keeps_signedDiv : Keeps args oneNode (mkSignedDiv name a b) := by
  unfold mkSignedDiv; keeps [keeps_negative, keeps_unary, keeps_binary, keeps_magnitude]
theorem keeps_signedRem : Keeps args oneNode (mkSignedRem name a b) := by
  unfold mkSignedRem; keeps [keeps_negative, keeps_unary, keeps_binary, keeps_magnitude]
theorem keeps_signedMod : Keeps args oneNode (mkSignedMod name a b) := by
  unfold mkSignedMod
  keeps [keeps_negative, keeps_unary, keeps_binary, keeps_magnitude, keeps_word, keeps_width]

theorem keeps_repeat (h : a ∈ args) : ∀ n, Keeps args oneNode (mkRepeat name a n)
  | 0 => .pure (by simpa using h)
  | n + 1 => .bind (keeps_repeat h n) fun _ => .bind keeps_width fun _ => .mk

theorem keeps_rotate (h : a ∈ args) : Keeps args oneNode (mkRotate name a k) := by
  unfold mkRotate; keeps [keeps_width]

theorem keeps_indexed (h : a ∈ args) : Keeps args oneNode (applyIndexed name is a) := by
  unfold applyIndexed; keeps [keeps_int, keeps_width, keeps_checkWidth, keeps_repeat, keeps_rotate]

theorem keeps_distinct : Keeps args oneNode (mkDistinct is) := by
  have go : ∀ is {args}, Keeps args allNodes (mkDistinct.go is) := by
    intro is
    induction is with
    | nil => exact .pure (by simp)
    | cons a is ih =>
      intro args
      exact .bind (.mapM (fun _ => .bind .mk fun _ => keeps_not) _) fun _ => .bind ih fun _ =>
        .pure (by simp; grind)
  exact .bind (go is) fun _ => keeps_and (by simp; grind)

theorem keeps_allDistinct : Keeps args oneNode (mkAllDistinct is) := by
  unfold mkAllDistinct; keeps [keeps_distinct]

theorem keeps_mixedDistinct (h : ∀ i ∈ is, i ∈ args) :
    Keeps args oneNode (mixed is name >>= mkAllDistinct) :=
  .bind (keeps_mixed h) fun _ => keeps_allDistinct

theorem keeps_simple : Keeps args noNode (simpleLiteral? a) := by unfold simpleLiteral?; keeps []
theorem keeps_text {t : Eremos.Text} : Keeps args oneNode (mkText t) := by unfold mkText; keeps []
theorem keeps_textOp {f : TextOp} : Keeps args oneNode (mkTextOp f name is) := by
  unfold mkTextOp; keeps [keeps_simple, keeps_text, keeps_int]
theorem keeps_prefix : Keeps args oneNode (mkPrefix name a b) := by
  unfold mkPrefix; keeps [keeps_int, keeps_textOp]
theorem keeps_suffix : Keeps args oneNode (mkSuffix name a b) := by
  unfold mkSuffix; keeps [keeps_sub, keeps_textOp]

end

end Noesis.EremosNodes
