import EremosTyping
import EremosFrames

/-!
# Steps of Eremos's reader that build terms

Each step of the reader that builds a term adds nodes for it. We prove which term it builds, for
literals, equalities, arithmetic and the other steps that the operators are made of.
-/

namespace Noesis.EremosNodes

set_option autoImplicit false

open Smtm SmtEval
open Eremos (Node Op Srt Builder ReadM)
open LogosTheories (asReal arithTerm)

attribute [local instance] EremosWords.style

/-! ## Steps that add nodes -/

/-- The sort and the term of a node. -/
abbrev Val := Srt × SmtTerm

abbrev sorts (xs : List Val) : List SmtType := xs.map (·.1.toSmt)
abbrev terms (xs : List Val) : List SmtTerm := xs.map (·.2)

/-- Node `i` is `x`. -/
def Is (b : Builder) (i : Nat) (x : Val) : Prop := Has b i x.1 x.2

/-- The nodes `is` are `xs`. -/
def Are (b : Builder) (is : List Nat) (xs : List Val) : Prop := List.Forall₂ (Is b) is xs

theorem Is.after {b b' : Builder} {i : Nat} {x : Val} (h : Is b i x) (hb : Good b)
    (ha : After b b') : Is b' i x := Has.adds h hb ha.adds

theorem Are.after {b b' : Builder} {is : List Nat} {xs : List Val} (h : Are b is xs) (hb : Good b)
    (ha : After b b') : Are b' is xs := h.imp fun _ _ h => h.after hb ha

theorem Are.sorts {b : Builder} {is : List Nat} {xs : List Val} (h : Are b is xs) :
    sortsOf b.sorts is = some (xs.map (·.1)) := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [sortsOf_cons, h.sort, ih]; rfl

theorem Are.terms {b : Builder} {is : List Nat} {xs : List Val} (h : Are b is xs) :
    is.map (term b.nodes) = xs.map (·.2) := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, ih, h.term]; rfl

/-- Node `i` of the new builder is `x`. -/
def Gives (b b' : Builder) (i : Nat) (x : Val) : Prop := After b b' ∧ Is b' i x

theorem mk_are {op : Op} {is : List Nat} {xs : List Val} {name : String} {b b' : Builder} {i : Nat}
    (hb : Good b) (hx : Are b is xs) (h : Eremos.Reader.mk op is name b = .ok (i, b')) :
    ∃ s, op.sort (xs.map (·.1)) = some s ∧ Gives b b' i (s, op.toSmt (terms xs)) := by
  obtain ⟨ss, s, hss, hs, hm⟩ := mk_ok hb h
  obtain rfl := Option.some.inj (hss.symm.trans hx.sorts)
  have := hm.has
  rw [hx.terms] at this
  exact ⟨s, hs, ⟨hm.good, hm.adds, hm.names⟩, this⟩

section

variable {b b' : Builder} {i j k l : Nat} {x y z : Val} {op : Op} {name : String}

theorem mk0 (hb : Good b) (h : Eremos.Reader.mk op [] name b = .ok (l, b')) :
    ∃ s, op.sort [] = some s ∧ Gives b b' l (s, op.toSmt []) := mk_are hb .nil h

theorem mk1 (hb : Good b) (hx : Is b i x) (h : Eremos.Reader.mk op [i] name b = .ok (l, b')) :
    ∃ s, op.sort [x.1] = some s ∧ Gives b b' l (s, op.toSmt [x.2]) := mk_are hb (.cons hx .nil) h

theorem mk2 (hb : Good b) (hx : Is b i x) (hy : Is b j y)
    (h : Eremos.Reader.mk op [i, j] name b = .ok (l, b')) :
    ∃ s, op.sort [x.1, y.1] = some s ∧ Gives b b' l (s, op.toSmt [x.2, y.2]) :=
  mk_are hb (.cons hx (.cons hy .nil)) h

theorem mk3 (hb : Good b) (hx : Is b i x) (hy : Is b j y) (hz : Is b k z)
    (h : Eremos.Reader.mk op [i, j, k] name b = .ok (l, b')) :
    ∃ s, op.sort [x.1, y.1, z.1] = some s ∧ Gives b b' l (s, op.toSmt [x.2, y.2, z.2]) :=
  mk_are hb (.cons hx (.cons hy (.cons hz .nil))) h

end

open Lean Elab Tactic Meta in
/-- `later hb ha`, with `ha : After b b'`: what is known of the nodes of `b` holds of `b'`. -/
elab "later " hb:ident ha:ident : tactic => withMainContext do
  let some d := (← getLCtx).findFromUserName? ha.getId | throwError "no such step"
  let type ← instantiateMVars d.type
  let old := type.getArg! 0
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      let t ← instantiateMVars d.type
      let x := mkIdent d.userName
      if t.isAppOf ``Is && t.getArg! 0 == old then
        evalTactic (← `(tactic| replace $x := Is.after $x $hb $ha))
      else if t.isAppOf ``Are && t.getArg! 0 == old || t.isAppOf ``List.Forall₂ && t.getArg! 2 ==
        .app (.const ``Is []) old then
        evalTactic (← `(tactic| replace $x := Are.after $x $hb $ha))
  evalTactic (← `(tactic| replace $hb := After.good $ha))

/-! ## Literals -/

theorem foldl_apply (ts : List SmtTerm) (f : SmtTerm) :
    ts.foldl .Apply f = f ∨ ∃ g a, ts.foldl .Apply f = .Apply g a := by
  induction ts generalizing f with
  | nil => exact .inl rfl
  | cons a ts ih =>
    rcases ih (.Apply f a) with h | h
    · exact .inr ⟨f, a, h⟩
    · exact .inr h

/-- Only the node of a literal has the term of a number. -/
theorem number_op {op : Op} {ss : List Srt} {s : Srt} {ts : List SmtTerm} (h : op.sort ss = some s)
    :
    (∀ n, op.toSmt ts = .Numeral n → op = .int n) ∧
       (∀ q, op.toSmt ts = .Rational q → op = .real q) := by
  cases op with
  | apply f ps s =>
    rcases foldl_apply ts (.UConst (native_string_lit f) (Eremos.functionType ps s)) with h
      | ⟨_, _, h⟩ <;>
      simp [Op.toSmt, h]
  | construct d c =>
    rcases foldl_apply ts (.DtCons (native_string_lit d.name) d.block.toSmt c) with h | ⟨_, _, h⟩
      <;>
      simp [Op.toSmt, h]
  | distinct =>
    rcases ts with _ | ⟨a, _ | ⟨b, ts⟩⟩ <;> simp [Op.toSmt, Eremos.distinctTerm]
  | text f => cases f <;> rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ts⟩⟩⟩⟩ <;> simp [Op.toSmt,
      Eremos.TextOp.toSmt]
  | wordUnary f w =>
    rcases ts with _ | ⟨a, _ | ⟨b, ts⟩⟩ <;> cases f <;> cases w <;>
      simp [Op.toSmt, Eremos.WordUnary.toSmt, Eremos.lowestTerm, Eremos.highestTerm]
  | wordBinary f w =>
    rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, ts⟩⟩⟩ <;> cases f <;>
      simp [Op.toSmt, Eremos.WordBinary.toSmt]
  | _ => rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ts⟩⟩⟩⟩ <;> simp [Op.toSmt]

theorem Is.node {b : Builder} {i : Nat} {x : Val} (h : Is b i x) (hb : Good b) :
    ∃ n ss, b.nodes[i]? = some n ∧ n.op.sort ss = some x.1 ∧
      x.2 = n.op.toSmt (n.args.map (term b.nodes)) ∧ sortsOf b.sorts n.args = some ss := by
  have hi := hb.size ▸ (Array.getElem?_eq_some_iff.mp h.sort).1
  have hn := Array.getElem?_eq_getElem hi
  have hs := hb.sorts _ _ hn
  rw [h.sort] at hs
  obtain ⟨ss, hss, hs⟩ := Option.bind_eq_some_iff.mp hs
  exact ⟨_, ss, hn, hs, by rw [← h.term, term_eq hn (hb.ordered _ _ hn)], hss⟩

theorem literal_ok {b b' : Builder} {i : Nat} {x : Val} {o : Option Int} (hb : Good b)
    (hx : Is b i x)
    (h : Eremos.Reader.literal? i b = .ok (o, b')) :
    b = b' ∧ (match o with | some n => x = (.int, .Numeral n) | none => ∀ n, x.2 ≠ .Numeral n) := by
  obtain ⟨n, ss, hn, hs, ht, hss⟩ := hx.node hb
  simp only [Eremos.Reader.literal?, bind_ok, get_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h
  rw [hn] at h
  obtain ⟨op, args⟩ := n
  cases op with
  | int k =>
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    refine ⟨rfl, ?_⟩
    cases ss with
    | nil =>
      cases args with
      | nil => exact Prod.ext (Option.some.inj hs).symm ht
      | cons a args => rw [sortsOf_cons] at hss; simp [Option.bind_eq_some_iff] at hss
    | cons => simp [Op.sort] at hs
  | _ =>
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨rfl, fun k hk => nomatch (number_op hs).1 k (ht ▸ hk)⟩

theorem realLiteral_ok {b b' : Builder} {i : Nat} {x : Val} {o : Option Rat} (hb : Good b)
    (hx : Is b i x)
    (h : Eremos.Reader.realLiteral? i b = .ok (o, b')) :
    b = b' ∧ (match o with
      | some q => x = (.real, .Rational q)
      | none => ∀ q, x.2 ≠ .Rational q) := by
  obtain ⟨n, ss, hn, hs, ht, hss⟩ := hx.node hb
  simp only [Eremos.Reader.realLiteral?, bind_ok, get_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h
  rw [hn] at h
  obtain ⟨op, args⟩ := n
  cases op with
  | real k =>
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    refine ⟨rfl, ?_⟩
    cases ss with
    | nil =>
      cases args with
      | nil => exact Prod.ext (Option.some.inj hs).symm ht
      | cons a args => rw [sortsOf_cons] at hss; simp [Option.bind_eq_some_iff] at hss
    | cons => simp [Op.sort] at hs
  | _ =>
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨rfl, fun k hk => nomatch (number_op hs).2 k (ht ▸ hk)⟩

theorem isReal_ok {b b' : Builder} {i : Nat} {x : Val} {r : Bool} (hx : Is b i x)
    (h : Eremos.Reader.isReal i b = .ok (r, b')) : b = b' ∧ r = decide (x.1 = .real) := by
  simp only [Eremos.Reader.isReal, bind_ok, get_ok, pure_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, h, rfl⟩ := h
  refine ⟨rfl, ?_⟩
  rw [← h, hx.sort]
  by_cases h : x.1 = .real <;> simp [h]

/-! ## Many arguments -/

/-- `f` applied to `x` and `y` needs `P x y`, and gives `F x y`. -/
def Step (f : Nat → Nat → ReadM Nat) (P : Val → Val → Prop) (F : Val → Val → Val) : Prop :=
  ∀ {b b' : Builder} {i j k : Nat} {x y : Val}, Good b → Is b i x → Is b j y →
    f i j b = .ok (k, b') → P x y ∧ Gives b b' k (F x y)

/-- What `P` says of each step of `(F (F x y) z)`. -/
def Along (P : Val → Val → Prop) (F : Val → Val → Val) : Val → List Val → Prop
  | _, [] => True
  | x, y :: ys => P x y ∧ Along P F (F x y) ys

theorem foldlM_ok {f : Nat → Nat → ReadM Nat} {P : Val → Val → Prop} {F : Val → Val → Val}
    (hf : Step f P F) : ∀ {is : List Nat} {xs : List Val} {b b' : Builder} {i k : Nat} {x : Val},
    Good b → Is b i x → Are b is xs → is.foldlM f i b = .ok (k, b') →
      Along P F x xs ∧ Gives b b' k (xs.foldl F x)
  | [], _, b, b', i, k, x, hb, hx, .nil, h => by
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨trivial, .refl hb, hx⟩
  | j :: is, _ :: xs, b, b', i, k, x, hb, hx, .cons hy hxs, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨l, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨hp, ha, hl⟩ := hf hb hx hy h1
    later hb ha
    obtain ⟨hr, ha', hk⟩ := foldlM_ok hf hb hl hxs h
    exact ⟨⟨hp, hr⟩, ha.trans ha', hk⟩

theorem mapM_ok {α β : Type} {R : Builder → α → β → Prop} {f : α → ReadM Nat} {P : β → Prop}
    {F : β → Val} (mono : ∀ {b b' a y}, R b a y → Good b → After b b' → R b' a y)
    (hf : ∀ {b b' a y k}, Good b → R b a y → f a b = .ok (k, b') → P y ∧ Gives b b' k (F y)) :
    ∀ {as : List α} {ys : List β} {b b' : Builder} {ks : List Nat}, Good b →
      List.Forall₂ (R b) as ys → as.mapM f b = .ok (ks, b') →
        (∀ y ∈ ys, P y) ∧ After b b' ∧ Are b' ks (ys.map F)
  | [], _, b, b', ks, hb, .nil, h => by
    obtain ⟨rfl, rfl⟩ := pure_ok.mp (List.mapM_nil (m := ReadM) (f := f) ▸ h)
    exact ⟨by simp, .refl hb, .nil⟩
  | a :: as, y :: ys, b, b', ks, hb, .cons hy hys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨k, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨ks', b2, h2, h⟩ := bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    obtain ⟨hp, ha, hk⟩ := hf hb hy h1
    have hys := hys.imp fun _ _ h => mono h hb ha
    replace hb := ha.good
    obtain ⟨hr, ha', hks⟩ := mapM_ok (f := f) (R := R) (P := P) (F := F) mono hf hb hys h2
    later hb ha'
    exact ⟨by simpa using ⟨hp, hr⟩, ha.trans ha', .cons hk hks⟩

theorem and_step {name : String} : Step (fun i j => Eremos.Reader.mk .and [i, j] name)
    (fun x y => x.1 = .bool ∧ y.1 = .bool) fun x y => (.bool, .and x.2 y.2) := by
  intro b b' i j k x y hb hx hy h
  obtain ⟨s, hs, h⟩ := mk2 hb hx hy h
  obtain ⟨sx, x⟩ := x
  obtain ⟨sy, y⟩ := y
  cases sx <;> cases sy <;> simp [Op.sort] at hs
  subst hs
  exact ⟨⟨rfl, rfl⟩, h⟩

/-- What is known of a conjunction. -/
theorem conjunction_ok {is : List Nat} {xs : List Val} {b b' : Builder} {k : Nat} (hb : Good b)
    (hx : Are b is xs) (hs : ∀ x ∈ xs, x.1 = .bool) (h0 : xs ≠ [])
    (h : Eremos.Reader.conjunction is b = .ok (k, b')) :
    ∃ t, EremosTerms.conjunction (terms xs) = some t ∧ Gives b b' k (.bool, t) := by
  cases hx with
  | nil => contradiction
  | @cons i x is xs hx hxs =>
    obtain ⟨-, h⟩ := foldlM_ok (and_step (name := "and")) hb hx hxs h
    refine ⟨_, rfl, ?_⟩
    have : ∀ (xs : List Val) (x : Val), x.1 = .bool →
        xs.foldl (fun x y => ((.bool, .and x.2 y.2) : Val)) x =
          (.bool, (terms xs).foldl .and x.2) := by
      intro xs
      induction xs with
      | nil => intro x hx; exact Prod.ext hx rfl
      | cons y xs ih => intro x _; exact ih _ rfl
    rwa [this xs x (hs x (List.mem_cons_self ..))] at h

theorem links_map {α β : Type} (f : α → β) {g : α → α → α} {g' : β → β → β}
    (h : ∀ a b, f (g a b) = g' (f a) (f b)) (as : List α) :
    (EremosTerms.links g as).map f = EremosTerms.links g' (as.map f) := by
  rw [EremosTerms.links, EremosTerms.links, ← List.map_tail, List.map_zipWith, List.zipWith_map]
  simp only [h]

theorem chain_ok {f : Nat → Nat → ReadM Nat} {P : Val → Val → Prop} {g : SmtTerm → SmtTerm →
    SmtTerm}
    (hf : Step f P fun x y => (.bool, g x.2 y.2)) {is : List Nat} {xs : List Val} {b b' : Builder}
       {k : Nat}
    (hb : Good b) (hx : Are b is xs) (h2 : 2 ≤ is.length)
    (h : Eremos.Reader.chain f is b = .ok (k, b')) :
    (∀ p ∈ xs.zip xs.tail, P p.1 p.2) ∧
    ∃ t, EremosTerms.conjunction (EremosTerms.links g (terms xs)) = some t ∧
      Gives b b' k (.bool, t) := by
  obtain ⟨ks, b1, h1, h⟩ := bind_ok.mp h
  have hzip : ∀ {is js : List Nat} {xs ys : List Val}, Are b is xs → Are b js ys →
      List.Forall₂ (fun (p : Nat × Nat) (q : Val × Val) => Is b p.1 q.1 ∧ Is b p.2 q.2)
        (is.zip js) (xs.zip ys) := by
    intro is js xs ys h
    induction h generalizing js ys with
    | nil => intro _; exact .nil
    | cons h _ ih =>
      intro h'
      cases h' with
      | nil => exact .nil
      | cons h' hr => exact .cons ⟨h, h'⟩ (ih hr)
  have htail : Are b is.tail xs.tail := by cases hx with | nil => exact .nil | cons _ hr => exact hr
  obtain ⟨hp, ha, hks⟩ := mapM_ok (R := fun b (p : Nat × Nat) (q : Val × Val) => Is b p.1 q.1 ∧
    Is b p.2 q.2)
    (P := fun p => P p.1 p.2) (F := fun p => (.bool, g p.1.2 p.2.2))
    (fun h hb ha => ⟨h.1.after hb ha, h.2.after hb ha⟩) (fun hb h h' => hf hb h.1 h.2 h') hb
    (hzip hx htail) h1
  refine ⟨hp, ?_⟩
  replace hb := ha.good
  obtain ⟨t, ht, ha', hk⟩ := conjunction_ok hb hks
    (fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl) (by
    rcases hx with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp at h2 ⊢) h
  refine ⟨t, ?_, ha.trans ha', hk⟩
  rw [← ht]
  congr 1
  simp only [terms, List.map_map, EremosTerms.links]
  rw [← List.map_tail, List.zipWith_map, ← List.map_uncurry_zip_eq_zipWith]
  rfl

/-! ## Arithmetic -/

/-- An integer as a real. -/
def toReal (x : Val) : Val := if x.1 = .int then (.real, asReal x.2) else x

/-- If one of the arguments is a real, then so are the integers. -/
def reals (xs : List Val) : List Val := if xs.any (·.1 = .real) then xs.map toReal else xs

def Number (x : Val) : Prop := x.1 = .int ∨ x.1 = .real

section

variable {b b' : Builder} {i j k : Nat} {x y : Val} {name : String}

theorem mkInt_ok {n : Int} (hb : Good b) (h : Eremos.Reader.mkInt n b = .ok (k, b')) :
    Gives b b' k (.int, .Numeral n) := by
  obtain ⟨s, hs, h⟩ := mk0 hb h
  obtain rfl := Option.some.inj hs
  exact h

theorem mkReal_ok {q : Rat} (hb : Good b) (h : Eremos.Reader.mkReal q b = .ok (k, b')) :
    Gives b b' k (.real, .Rational q) := by
  obtain ⟨s, hs, h⟩ := mk0 hb h
  obtain rfl := Option.some.inj hs
  exact h

theorem mkNot_ok (hb : Good b) (hx : Is b i x) (h : Eremos.Reader.mkNot i name b = .ok (k, b')) :
    x.1 = .bool ∧ Gives b b' k (.bool, .not x.2) := by
  obtain ⟨s, hs, h⟩ := mk1 hb hx h
  obtain ⟨s', x⟩ := x
  cases s' <;> simp [Op.sort] at hs
  subst hs
  exact ⟨rfl, h⟩

theorem mkToReal_ok (hb : Good b) (hx : Is b i x)
    (h : Eremos.Reader.mkToReal i name b = .ok (k, b')) : Number x ∧ Gives b b' k (toReal x) := by
  obtain ⟨r, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := isReal_ok hx h1
  by_cases hr : x.1 = .real
  · simp only [hr, decide_true, ite_true] at h
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨.inr hr, .refl hb, by rwa [toReal, ite_eq_right (by simp [hr])]⟩
  · simp only [hr, decide_false, Bool.false_eq_true, ite_false] at h
    obtain ⟨o, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, ho⟩ := literal_ok hb hx h1
    cases o with
    | some n =>
      subst ho
      exact ⟨.inl rfl, mkReal_ok hb h⟩
    | none =>
      obtain ⟨s, hs, h⟩ := mk1 hb hx h
      obtain ⟨s', x⟩ := x
      cases s' <;> simp [Op.sort] at hs
      subst hs
      refine ⟨.inl rfl, ?_⟩
      have : asReal x = .to_real x := by
        unfold asReal
        split
        · exact absurd rfl (ho _)
        · rfl
      rw [toReal, ite_eq_left rfl, this]
      exact h

theorem toReal_real (hr : x.1 ≠ .int) : toReal x = x := ite_eq_right hr

/-- `mixed` casts integers to reals where `arithTerm` does. -/
theorem mixed_ok {is js : List Nat} {xs : List Val} (hb : Good b) (hx : Are b is xs)
    (h : Eremos.Reader.mixed is name b = .ok (js, b')) : After b b' ∧ Are b' js (reals xs) := by
  simp only [Eremos.Reader.mixed, bind_ok, get_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h
  have hany (s : Srt) : is.any (b.sorts[·]? == some s) = xs.any (·.1 = s) := by
    clear h
    induction hx with
    | nil => rfl
    | cons h _ ih =>
      rw [List.any_cons, List.any_cons, ih, h.sort]
      congr 1
  rw [hany, hany] at h
  by_cases hr : xs.any (·.1 = .real) = true
  · by_cases hi : xs.any (·.1 = .int) = true
    · simp only [hr, hi, Bool.and_self, ite_true] at h
      obtain ⟨-, ha, hks⟩ := mapM_ok (R := fun b' i x => b.sorts[i]? = some x.1 ∧ Is b' i x)
        (P := fun _ => True) (F := toReal)
        (fun h hb ha => ⟨h.1, h.2.after hb ha⟩) (fun {b1 b2 i x k} hb1 hx h => by
          obtain ⟨hs, hx⟩ := hx
          simp only [hs] at h
          by_cases hi : x.1 = .int
          · simp only [hi, BEq.rfl, ite_true] at h
            exact ⟨trivial, (mkToReal_ok hb1 hx h).2⟩
          · rw [ite_eq_right (by simp [hi])] at h
            obtain ⟨rfl, rfl⟩ := pure_ok.mp h
            exact ⟨trivial, .refl hb1, by rwa [toReal_real hi]⟩)
        hb (hx.imp fun _ _ h => ⟨h.sort, h⟩) h
      rw [reals, ite_eq_left hr]
      exact ⟨ha, hks⟩
    · simp only [hi, Bool.and_false, Bool.false_eq_true, ite_false] at h
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h
      have : xs.map toReal = xs := by
        refine (List.map_congr_left fun x hx => toReal_real fun he => hi ?_).trans (List.map_id _)
        exact List.any_eq_true.mpr ⟨x, hx, decide_eq_true he⟩
      rw [reals, ite_eq_left hr, this]
      exact ⟨.refl hb, hx⟩
  · simp only [hr, Bool.false_and, Bool.false_eq_true, ite_false] at h
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    rw [reals, ite_eq_right hr]
    exact ⟨.refl hb, hx⟩

theorem add_step : Step (Eremos.Reader.mkAdd name) (fun x y => Number x ∧ y.1 = x.1)
    fun x y => (x.1, .plus x.2 y.2) := by
  intro b b' i j k x y hb hx hy h
  obtain ⟨r, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := isReal_ok hx h1
  obtain ⟨s, hs, h⟩ := mk2 hb hx hy h
  obtain ⟨sx, x⟩ := x
  obtain ⟨sy, y⟩ := y
  cases sx <;> cases sy <;> simp [Op.sort] at hs <;> subst hs
  · exact ⟨⟨.inl rfl, rfl⟩, h⟩
  · exact ⟨⟨.inr rfl, rfl⟩, h⟩

theorem mul_step : Step (Eremos.Reader.mkMul name) (fun x y => Number x ∧ y.1 = x.1)
    fun x y => (x.1, .mult x.2 y.2) := by
  intro b b' i j k x y hb hx hy h
  obtain ⟨r, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := isReal_ok hx h1
  obtain ⟨s, hs, h⟩ := mk2 hb hx hy h
  obtain ⟨sx, x⟩ := x
  obtain ⟨sy, y⟩ := y
  cases sx <;> cases sy <;> simp [Op.sort] at hs <;> subst hs
  · exact ⟨⟨.inl rfl, rfl⟩, h⟩
  · exact ⟨⟨.inr rfl, rfl⟩, h⟩

theorem le_step : Step (Eremos.Reader.mkLe name) (fun x y => Number x ∧ y.1 = x.1)
    fun x y => (.bool, .leq x.2 y.2) := by
  intro b b' i j k x y hb hx hy h
  obtain ⟨r, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := isReal_ok hx h1
  obtain ⟨s, hs, h⟩ := mk2 hb hx hy h
  obtain ⟨sx, x⟩ := x
  obtain ⟨sy, y⟩ := y
  cases sx <;> cases sy <;> simp [Op.sort] at hs <;> subst hs
  · exact ⟨⟨.inl rfl, rfl⟩, h⟩
  · exact ⟨⟨.inr rfl, rfl⟩, h⟩

/-- `a < b` is `¬ b ≤ a`. -/
theorem lt_step : Step (fun i j => Eremos.Reader.mkLt i j name) (fun x y => Number x ∧ y.1 = x.1)
    fun x y => (.bool, .not (.leq y.2 x.2)) := by
  intro b b' i j k x y hb hx hy h
  obtain ⟨l, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨⟨hn, hs⟩, ha, hl⟩ := le_step hb hy hx h1
  later hb ha
  obtain ⟨-, ha', hk⟩ := mkNot_ok hb hl h
  refine ⟨⟨?_, hs.symm⟩, ha.trans ha', hk⟩
  rwa [Number, hs]

theorem mkNeg_ok (hb : Good b) (hx : Is b i x) (h : Eremos.Reader.mkNeg i b = .ok (k, b')) :
    Number x ∧ Gives b b' k (x.1, EremosTerms.negTerm x.1.toSmt x.2) := by
  obtain ⟨o, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, ho⟩ := literal_ok hb hx h1
  cases o with
  | some n =>
    subst ho
    exact ⟨.inl rfl, mkInt_ok hb h⟩
  | none =>
    obtain ⟨o, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, hq⟩ := realLiteral_ok hb hx h1
    cases o with
    | some n =>
      subst hq
      exact ⟨.inr rfl, mkReal_ok hb h⟩
    | none =>
      obtain ⟨r, b1, h1, h⟩ := bind_ok.mp h
      obtain ⟨rfl, rfl⟩ := isReal_ok hx h1
      have ⟨m, b1, ⟨ha, hm⟩, h⟩ : ∃ m b1, Gives b b1 m
          (if x.1 = .real then (.real, .Rational (-1)) else (.int, .Numeral (-1))) ∧
          Eremos.Reader.mkMul "-" m i b1 = .ok (k, b') := by
        by_cases hr : x.1 = .real
        · simp only [hr, decide_true, ite_true] at h ⊢
          obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
          exact ⟨m, b1, mkReal_ok hb h1, h⟩
        · simp only [hr, decide_false, Bool.false_eq_true, ite_false] at h ⊢
          obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
          exact ⟨m, b1, mkInt_ok hb h1, h⟩
      later hb ha
      obtain ⟨⟨-, hs⟩, ha', hk⟩ := mul_step hb hm hx h
      obtain ⟨s, t⟩ := x
      have ht : EremosTerms.negTerm s.toSmt t =
          .mult (if s.toSmt = .Real then .Rational (-1) else .Numeral (-1)) t := by
        unfold EremosTerms.negTerm
        split
        · exact absurd rfl (ho _)
        · exact absurd rfl (hq _)
        · rfl
      by_cases hr : s = .real
      · subst hr
        exact ⟨.inr rfl, ha.trans ha', by rw [ht]; exact hk⟩
      · simp only [hr, ite_false] at hs hk
        subst hs
        exact ⟨.inl rfl, ha.trans ha', by rw [ht]; exact hk⟩

theorem sub_step : Step Eremos.Reader.mkSub (fun x y => Number x ∧ y.1 = x.1)
    fun x y => (x.1, .plus x.2 (EremosTerms.negTerm y.1.toSmt y.2)) := by
  intro b b' i j k x y hb hx hy h
  obtain ⟨l, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, ha, hl⟩ := mkNeg_ok hb hy h1
  later hb ha
  obtain ⟨hn, ha', hk⟩ := add_step hb hx hl h
  exact ⟨hn, ha.trans ha', hk⟩

/-- Division of reals. -/
theorem ratio_step : Step (Eremos.Reader.mkRatio name) (fun x y => x.1 = .real ∧ y.1 = .real)
    fun x y => (.real, EremosTerms.ratioTerm x.2 y.2) := by
  intro b b' i j k x y hb hx hy h
  obtain ⟨o, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, ho⟩ := realLiteral_ok hb hx h1
  obtain ⟨o', b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, ho'⟩ := realLiteral_ok hb hy h1
  have plain (h : Eremos.Reader.mk .realDiv [i, j] name b = .ok (k, b')) :
      (x.1 = .real ∧ y.1 = .real) ∧ Gives b b' k (.real, .qdiv x.2 y.2) := by
    obtain ⟨s, hs, h⟩ := mk2 hb hx hy h
    obtain ⟨sx, x⟩ := x
    obtain ⟨sy, y⟩ := y
    cases sx <;> cases sy <;> simp [Op.sort] at hs
    subst hs
    exact ⟨⟨rfl, rfl⟩, h⟩
  cases o' with
  | none =>
    have ht : EremosTerms.ratioTerm x.2 y.2 = .qdiv x.2 y.2 := by
      unfold EremosTerms.ratioTerm
      split
      · rename_i h; exact absurd h (ho' _)
      · rfl
    simp only [ht]
    cases o <;> exact plain h
  | some q =>
    subst ho'
    cases o with
    | none =>
      have ht : EremosTerms.ratioTerm x.2 (.Rational q) =
          if q = 0 then .qdiv x.2 (.Rational q) else .mult (.Rational q⁻¹) x.2 := by
        simp only [EremosTerms.ratioTerm]
      simp only [ht]
      by_cases hq : q = 0
      · simp only [hq, ite_true] at h ⊢ plain
        exact plain h
      · simp only [hq, ite_false] at h ⊢
        obtain ⟨l, b1, h1, h⟩ := bind_ok.mp h
        obtain ⟨ha, hl⟩ := mkReal_ok hb h1
        later hb ha
        obtain ⟨⟨-, hs⟩, ha', hk⟩ := mul_step hb hl hx h
        exact ⟨⟨hs, trivial⟩, ha.trans ha', hk⟩
    | some p =>
      subst ho
      simp only [EremosTerms.ratioTerm]
      by_cases hq : q = 0
      · simp only [hq, ite_true] at h ⊢ plain
        exact plain h
      · simp only [hq, ite_false] at h ⊢
        exact ⟨⟨trivial, trivial⟩, mkReal_ok hb h⟩

end

end Noesis.EremosNodes
