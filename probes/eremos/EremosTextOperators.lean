import EremosOperators
import EremosTextFrames

/-!
# The operators on strings that Eremos reads

An operator on strings gives the term that `EremosTexts.lean` has for it. Its arguments and its
result can be regular expressions, which are not nodes: Noesis's term for one is what `regex?` turns
into Eremos's expression.
-/

namespace Noesis.EremosNodes

set_option autoImplicit false

open Smtm SmtEval
open Eremos (Node Op Srt Builder ReadM Item Regex TextOp)
open Eremos.Reader (applyTextOperator)
open EremosTexts (regex? regexOf joined Join textTerm literal? text)
open LogosTheories (Read)

attribute [local instance] EremosWords.style

/-! ## Terms and expressions -/

/-- The item stands for the term `t`. -/
def IsItem (b : Builder) : Item → SmtTerm → Prop
  | .term i, t => ∃ s, Is b i (s, t)
  | .regex e, t => regex? t = some e

/-- The item is the term `r`. -/
inductive Shows (b : Builder) : Item → Read → Prop
  | term {i : Nat} {s : Srt} {r : Read} (h : Is b i (s, r.term)) (hs : r.sort = s.toSmt) : Shows b (.term i) r
  | regex {e : Regex} {r : Read} (h : regex? r.term = some e) (hs : r.sort = .RegLan) : Shows b (.regex e) r

variable {b b' : Builder} {j : Item} {r : Read}

theorem isText_iff (s : Srt) : s.toSmt = text ↔ s = .string := by cases s <;> simp [Srt.toSmt]

theorem Shows.text (h : Shows b j r) (hs : r.sort = text) : ∃ i, j = .term i ∧ Is b i (.string, r.term) := by
  cases h with
  | term h hs' => exact ⟨_, rfl, (isText_iff _).mp (hs'.symm.trans hs) ▸ h⟩
  | regex _ hs' => cases hs'.symm.trans hs

theorem Shows.int (h : Shows b j r) (hs : r.sort = .Int) : ∃ i, j = .term i ∧ Is b i (.int, r.term) := by
  cases h with
  | term h hs' => exact ⟨_, rfl, (isInt_iff _).mp (hs'.symm.trans hs) ▸ h⟩
  | regex _ hs' => cases hs'.symm.trans hs

theorem Shows.expression (h : Shows b j r) (hs : r.sort = .RegLan) :
    ∃ e, j = .regex e ∧ regex? r.term = some e := by
  cases h with
  | term _ hs' => exact absurd (hs'.symm.trans hs) (not_regex _)
  | regex h _ => exact ⟨_, rfl, h⟩

/-! ## Literals -/

/-- Only the node of a literal has the term of a string. -/
theorem string_op {op : Op} {ss : List Srt} {s : Srt} {ts : List SmtTerm} (h : op.sort ss = some s)
    {t : Eremos.Text} (ht : op.toSmt ts = .String t) : op = .text (.literal t) := by
  cases op with
  | apply f ps s =>
    rcases foldl_apply ts (.UConst (native_string_lit f) (Eremos.functionType ps s)) with h
      | ⟨_, _, h⟩ <;>
      simp [Op.toSmt, h] at ht
  | construct d c =>
    rcases foldl_apply ts (.DtCons (native_string_lit d.name) d.block.toSmt c) with h | ⟨_, _, h⟩
      <;>
      simp [Op.toSmt, h] at ht
  | distinct =>
    rcases ts with _ | ⟨a, _ | ⟨b, ts⟩⟩ <;> simp [Op.toSmt, Eremos.distinctTerm] at ht
  | text f => cases f <;> rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ts⟩⟩⟩⟩ <;> simp [Op.toSmt,
      Eremos.TextOp.toSmt] at ht ⊢
              exact ht
  | wordUnary f w =>
    rcases ts with _ | ⟨a, _ | ⟨b, ts⟩⟩ <;> cases f <;> cases w <;>
      simp [Op.toSmt, Eremos.WordUnary.toSmt, Eremos.lowestTerm, Eremos.highestTerm] at ht
  | wordBinary f w =>
    rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, ts⟩⟩⟩ <;> cases f <;>
      simp [Op.toSmt, Eremos.WordBinary.toSmt] at ht
  | _ => rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ts⟩⟩⟩⟩ <;> simp [Op.toSmt] at ht

theorem literal_none {t : SmtTerm} (h1 : ∀ n, t ≠ .Numeral n) (h2 : ∀ s, t ≠ .String s) : literal? t = none := by
  unfold literal?
  split
  · exact absurd rfl (h1 _)
  · exact absurd rfl (h2 _)
  · rfl

theorem simpleLiteral_ok {i : Nat} {x : Val} {o : Option Eremos.Val} (hb : Good b) (hx : Is b i x)
    (h : Eremos.Reader.simpleLiteral? i b = .ok (o, b')) :
    b = b' ∧ o = literal? x.2 ∧ ∀ s, o = some (.text s) → s.valid = true ∧ x.2 = .String s := by
  obtain ⟨n, ss, hn, hs, ht, hss⟩ := hx.node hb
  simp only [Eremos.Reader.simpleLiteral?, bind_ok, get_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h
  rw [hn] at h
  obtain ⟨op, args⟩ := n
  have nil (h : ss = []) : args = [] := by
    subst h
    cases args with
    | nil => rfl
    | cons a args => rw [sortsOf_cons] at hss; simp [Option.bind_eq_some_iff] at hss
  -- The other operators do not have the term of a literal.
  have other (h1 : ∀ n, op ≠ .int n) (h2 : ∀ s, op ≠ .text (.literal s))
      (h : (pure none : ReadM (Option Eremos.Val)) b = .ok (o, b')) :
      b = b' ∧ o = literal? x.2 ∧ ∀ s, o = some (.text s) → s.valid = true ∧ x.2 = .String s := by
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨rfl, (literal_none (fun n h => h1 n ((number_op hs).1 n (ht ▸ h))) fun s h =>
      h2 s (string_op hs (ht ▸ h))).symm, by simp⟩
  cases op with
  | int k =>
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    obtain rfl := nil (by cases ss <;> simp [Op.sort] at hs ⊢)
    exact ⟨rfl, by rw [ht]; rfl, by simp⟩
  | text f =>
    cases f with
    | literal s =>
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h
      have hv : ss = [] ∧ s.valid = true := by
        by_contra hv
        exact absurd (hs.symm.trans (ite_eq_right hv)) (by simp)
      obtain rfl := nil hv.1
      refine ⟨rfl, by rw [ht]; rfl, fun s' h => ?_⟩
      cases h
      exact ⟨hv.2, ht⟩
    | _ => exact other (by simp) (by simp) h
  | _ => exact other (by simp) (by simp) h

theorem simpleLiterals_ok : ∀ {is : List Nat} {xs : List Val} {os : List (Option Eremos.Val)} {b b' : Builder},
    Good b → Are b is xs → is.mapM Eremos.Reader.simpleLiteral? b = .ok (os, b') →
      b = b' ∧ os = (terms xs).map literal?
  | [], _, os, _, _, _, .nil, h => by
    obtain ⟨rfl, rfl⟩ := pure_ok.mp (List.mapM_nil (m := ReadM) (f := Eremos.Reader.simpleLiteral?) ▸ h)
    exact ⟨rfl, rfl⟩
  | i :: is, x :: xs, os, _, _, hb, .cons hx hxs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨o, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨os', b2, h2, h⟩ := bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    obtain ⟨rfl, rfl, -⟩ := simpleLiteral_ok hb hx h1
    obtain ⟨rfl, rfl⟩ := simpleLiterals_ok hb hxs h2
    exact ⟨rfl, rfl⟩

theorem mkText_gives {t : Eremos.Text} {i : Nat} (hb : Good b)
    (h : Eremos.Reader.mkText t b = .ok (i, b')) : Gives b b' i (.string, .String t) := by
  unfold Eremos.Reader.mkText at h
  split at h
  · obtain ⟨s, hs, h⟩ := mk0 hb h
    simp only [Op.sort, Option.ite_none_right_eq_some, Option.some.injEq] at hs
    obtain ⟨-, rfl⟩ := hs
    exact h
  · obtain ⟨_, _, h, -⟩ := bind_ok.mp h
    exact (malformed_ok.mp h).elim

/-- **An operator on strings builds the term that Noesis has for it,** which is a literal if the
arguments are. -/
theorem mkTextOp_ok {f : TextOp} {name : String} {is : List Nat} {xs : List Val} {k : Nat} (hb : Good b)
    (hx : Are b is xs) (h : Eremos.Reader.mkTextOp f name is b = .ok (k, b')) :
    xs.map (·.1) = f.params ∧ Gives b b' k (f.result, textTerm f (terms xs)) := by
  obtain ⟨os, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := simpleLiterals_ok hb hx h1
  clear h1
  have hid : ((terms xs).map literal?).mapM id = (terms xs).mapM literal? := by
    rw [List.mapM_map]; rfl
  rw [hid] at h
  have plain (h : Eremos.Reader.mk (.text f) is name b = .ok (k, b'))
      (ht : textTerm f (terms xs) = f.toSmt (terms xs)) :
      xs.map (·.1) = f.params ∧ Gives b b' k (f.result, textTerm f (terms xs)) := by
    obtain ⟨s, hs, h⟩ := mk_are hb hx h
    simp only [Op.sort, Option.ite_none_right_eq_some, Option.some.injEq] at hs
    exact ⟨hs.1.1, by rw [hs.2, ht]; exact h⟩
  cases hl : (terms xs).mapM literal? with
  | none =>
    rw [hl] at h
    exact plain h (by unfold textTerm; rw [hl]; rfl)
  | some vs =>
    rw [hl] at h
    dsimp only at h
    cases he : f.eval vs with
    | none =>
      rw [he] at h
      exact plain h (by unfold textTerm; rw [hl, Option.bind_some, he])
    | some v =>
      have hbind : ((terms xs).mapM literal?).bind f.eval = some v := by rw [hl, Option.bind_some, he]
      obtain ⟨hv, hvs⟩ := EremosTexts.folded_ok hl he
      -- The nodes have the sorts of the literals.
      have hsorts : xs.map (·.1) = f.params := by
        have key : ∀ {is : List Nat} {xs : List Val} {vs : List Eremos.Val} {ss : List Srt}, Are b is xs →
            (terms xs).mapM literal? = some vs → List.Forall₂ Eremos.Val.IsPlain vs ss → xs.map (·.1) = ss := by
          intro is xs vs ss hx
          induction hx generalizing vs ss with
          | nil => intro hl hv; cases hl; cases hv; rfl
          | @cons i x is xs hx _ ih =>
            intro hl hv
            simp only [terms, List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.pure_def, Option.some.injEq] at hl
            obtain ⟨v, h1, us, h2, rfl⟩ := hl
            cases hv with | cons hv hvs =>
            rw [List.map_cons, ih h2 hvs]
            congr 1
            have ht := hb.typeof hx.sort
            rw [hx.term] at ht
            unfold literal? at h1
            split at h1 <;> cases h1
            · rename_i he
              rw [he] at ht
              cases hv
              exact (isInt_iff _).mp ht.symm
            · rename_i he
              cases hv with | text hv =>
              rw [he, EremosTexts.string_sort hv] at ht
              exact (isText_iff _).mp ht.symm
        exact key hx hl hvs
      refine ⟨hsorts, ?_⟩
      rw [he] at h
      cases v with
      | text s =>
        have ht : textTerm f (terms xs) = .String s := by unfold textTerm; rw [hbind]
        have hT : f.result = .string := by generalize f.result = T at hv; cases hv; rfl
        rw [ht, hT]
        exact mkText_gives hb h
      | int n =>
        have ht : textTerm f (terms xs) = .Numeral n := by unfold textTerm; rw [hbind]
        have hT : f.result = .int := by generalize f.result = T at hv; cases hv; rfl
        rw [ht, hT]
        exact mkInt_ok hb h
      | bool v =>
        have ht : textTerm f (terms xs) = .Boolean v := by unfold textTerm; rw [hbind]
        have hT : f.result = .bool := by generalize f.result = T at hv; cases hv; rfl
        rw [ht, hT]
        obtain ⟨s, hs, h⟩ := mk0 hb h
        cases hs
        exact h
      | _ =>
        exfalso
        generalize f.result = T at hv
        cases hv

/-! ## Operators on terms -/

/-- Where the operator `x` on strings succeeds, its result is the term that `g` builds. -/
def TextAgrees (x : String) (g : LogosTheories.Builder) : Prop :=
  ∀ ⦃b b' : Builder⦄ ⦃is : List Item⦄ ⦃rs : List Read⦄ ⦃j : Item⦄, Good b → List.Forall₂ (Shows b) is rs →
    applyTextOperator x is b = .ok (j, b') →
      ∀ t, g (rs.map (·.sort)) (rs.map (·.term)) = some t → IsItem b' j t

theorem term_ok {m : ReadM Nat} (h : (do return .term (← m) : ReadM Item) b = .ok (j, b')) :
    ∃ i, j = .term i ∧ m b = .ok (i, b') := by
  obtain ⟨i, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := pure_ok.mp h
  exact ⟨i, rfl, h1⟩

theorem sorted_some {Us Ts : List SmtType} {f : List SmtTerm → Option SmtTerm} {ts : List SmtTerm} {t : SmtTerm}
    (h : EremosTexts.sortedTerms Us f Ts ts = some t) : Ts = Us ∧ f ts = some t := by
  unfold EremosTexts.sortedTerms at h
  split at h
  · exact ⟨‹_›, h⟩
  · contradiction

section
variable {is : List Item} {rs : List Read}

theorem Shown.one (h : List.Forall₂ (Shows b) is rs) {T : SmtType} (hs : rs.map (·.sort) = [T]) :
    ∃ i r, is = [i] ∧ rs = [r] ∧ Shows b i r ∧ r.sort = T := by
  obtain ⟨r, rfl, hr⟩ := Eremos.map_one hs
  cases h with | cons h hn =>
  cases hn
  exact ⟨_, _, rfl, rfl, h, hr⟩

theorem Shown.two (h : List.Forall₂ (Shows b) is rs) {T U : SmtType} (hs : rs.map (·.sort) = [T, U]) :
    ∃ i k r s, is = [i, k] ∧ rs = [r, s] ∧ Shows b i r ∧ Shows b k s ∧ r.sort = T ∧ s.sort = U := by
  obtain ⟨r, s, rfl, hr, hs⟩ := Eremos.map_two hs
  cases h with | cons h hn =>
  cases hn with | cons h' hn =>
  cases hn
  exact ⟨_, _, _, _, rfl, rfl, h, h', hr, hs⟩

theorem Shown.three (h : List.Forall₂ (Shows b) is rs) {T U V : SmtType} (hs : rs.map (·.sort) = [T, U, V]) :
    ∃ i k l r s u, is = [i, k, l] ∧ rs = [r, s, u] ∧ Shows b i r ∧ Shows b k s ∧ Shows b l u ∧
      r.sort = T ∧ s.sort = U ∧ u.sort = V := by
  obtain ⟨r, s, u, rfl, hr, hs, hu⟩ := Eremos.map_three hs
  cases h with | cons h hn =>
  cases hn with | cons h' hn =>
  cases hn with | cons h'' hn =>
  cases hn
  exact ⟨_, _, _, _, _, _, rfl, rfl, h, h', h'', hr, hs, hu⟩

/-- Terms of the sorts `ss`. -/
theorem shown_are : ∀ {is : List Item} {rs : List Read} {ss : List Srt}, List.Forall₂ (Shows b) is rs →
    rs.map (·.sort) = ss.map (·.toSmt) →
    ∃ js xs, is = js.map .term ∧ Are b js xs ∧ terms xs = rs.map (·.term)
  | [], _, _, .nil, _ => ⟨[], [], rfl, .nil, rfl⟩
  | i :: is, r :: rs, ss, .cons h hs, hr => by
    rcases ss with _ | ⟨s, ss⟩
    · cases hr
    obtain ⟨h1, h2⟩ := List.cons.inj hr
    obtain ⟨js, xs, rfl, hj, ht⟩ := shown_are hs h2
    cases h with
    | @term i s' _ h _ => exact ⟨i :: js, (s', r.term) :: xs, rfl, .cons h hj, by simp [terms, ← ht]⟩
    | regex _ h => exact absurd (h1.symm.trans h) (not_regex _)

end

/-- An operator with a term of its own. -/
theorem plain_agrees {x : String} {f : TextOp}
    (h0 : ∀ js : List Nat, js.length = f.params.length →
      applyTextOperator x (js.map .term) = (do return .term (← Eremos.Reader.mkTextOp f x js))) :
    TextAgrees x (EremosTexts.plainTerm f) := by
  intro b b' is rs j hb hv h t ht
  obtain ⟨hs, ht⟩ := sorted_some ht
  obtain ⟨js, xs, rfl, hj, hterms⟩ := shown_are hv hs
  have hlen : js.length = f.params.length := by
    simpa using hv.length_eq.trans (by simpa using congrArg List.length hs)
  rw [h0 js hlen] at h
  replace h := term_ok h
  obtain ⟨i, rfl, h⟩ := h
  cases ht
  rw [← hterms]
  exact ⟨_, (mkTextOp_ok hb hj h).2.2⟩

theorem chain_two {f : Nat → Nat → ReadM Nat} (i k : Nat) : Eremos.Reader.chain f [i, k] = f i k := by
  simp [Eremos.Reader.chain, Eremos.Reader.conjunction, Eremos.Reader.leftAssoc]

theorem less_agrees : TextAgrees "str.<" (EremosTexts.plainTerm .less) := by
  refine plain_agrees fun js hj => ?_
  obtain ⟨i, k, rfl⟩ := List.length_eq_two.mp hj
  rw [← chain_two (f := fun a b => Eremos.Reader.mkTextOp .less "str.<" [a, b])]
  rfl

theorem atMost_agrees : TextAgrees "str.<=" (EremosTexts.sortedTerms [text, text]
    (EremosTexts.binaryText fun a b => .or (.eq a b) (textTerm .less [a, b]))) := by
  intro b b' is rs j hb hv h t ht
  obtain ⟨hs, ht⟩ := sorted_some ht
  obtain ⟨_, _, r, s, rfl, rfl, hr, hs, h1, h2⟩ := Shown.two hv hs
  obtain ⟨i, rfl, hi⟩ := hr.text h1
  obtain ⟨k, rfl, hk⟩ := hs.text h2
  cases ht
  have h0 : applyTextOperator "str.<=" [.term i, .term k] = (do return .term (← Eremos.Reader.chain (fun a b => do
      Eremos.Reader.mk .or [← Eremos.Reader.mk .eq [a, b] "str.<=", ← Eremos.Reader.mkTextOp .less "str.<=" [a, b]]
        "str.<=") [i, k])) := rfl
  rw [h0, chain_two] at h
  replace h := term_ok h
  obtain ⟨l, rfl, h⟩ := h
  obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, ha, hm⟩ := mkEq_ok hb hi hk h1
  later hb ha
  obtain ⟨n, b2, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, ha, hn⟩ := mkTextOp_ok hb (.cons hi (.cons hk .nil)) h1
  later hb ha
  exact ⟨_, (same_or hb hm hn h).2.2⟩

theorem at_agrees : TextAgrees "str.at" (EremosTexts.sortedTerms [text, .Int]
    (EremosTexts.binaryText fun a i => textTerm .substr [a, i, .Numeral 1])) := by
  intro b b' is rs j hb hv h t ht
  obtain ⟨hs, ht⟩ := sorted_some ht
  obtain ⟨_, _, r, s, rfl, rfl, hr, hs, h1, h2⟩ := Shown.two hv hs
  obtain ⟨i, rfl, hi⟩ := hr.text h1
  obtain ⟨k, rfl, hk⟩ := hs.int h2
  cases ht
  replace h := term_ok (m := do
    Eremos.Reader.mkTextOp .substr "str.at" ([i, k] ++ [← Eremos.Reader.mkInt 1])) h
  obtain ⟨l, rfl, h⟩ := h
  obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha, hm⟩ := mkInt_ok hb h1
  later hb ha
  exact ⟨_, (mkTextOp_ok hb (.cons hi (.cons hk (.cons hm .nil))) h).2.2⟩

theorem prefix_agrees : TextAgrees "str.prefixof" (EremosTexts.sortedTerms [text, text]
    (EremosTexts.binaryText EremosTexts.prefixTerm)) := by
  intro b b' is rs j hb hv h t ht
  obtain ⟨hs, ht⟩ := sorted_some ht
  obtain ⟨_, _, r, s, rfl, rfl, hr, hs, h1, h2⟩ := Shown.two hv hs
  obtain ⟨i, rfl, hi⟩ := hr.text h1
  obtain ⟨k, rfl, hk⟩ := hs.text h2
  cases ht
  replace h := term_ok (m := Eremos.Reader.mkPrefix "str.prefixof" i k) h
  obtain ⟨l, rfl, h⟩ := h
  obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha, hm⟩ := mkInt_ok hb h1
  later hb ha
  obtain ⟨n, b2, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, ha, hn⟩ := mkTextOp_ok hb (.cons hi .nil) h1
  later hb ha
  obtain ⟨p, b3, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, ha, hp⟩ := mkTextOp_ok hb (.cons hk (.cons hm (.cons hn .nil))) h1
  later hb ha
  exact ⟨_, (mkEq_ok hb hi hp h).2.2⟩

/-- The length of a string is not a fraction, so its opposite is written alike. -/
theorem neg_length (a : SmtTerm) : EremosTerms.negTerm .Int (textTerm .length [a]) =
    EremosTexts.oppositeTerm (textTerm .length [a]) := by
  unfold textTerm
  split <;> rfl

theorem suffix_agrees : TextAgrees "str.suffixof" (EremosTexts.sortedTerms [text, text]
    (EremosTexts.binaryText EremosTexts.suffixTerm)) := by
  intro b b' is rs j hb hv h t ht
  obtain ⟨hs, ht⟩ := sorted_some ht
  obtain ⟨_, _, r, s, rfl, rfl, hr, hs, h1, h2⟩ := Shown.two hv hs
  obtain ⟨i, rfl, hi⟩ := hr.text h1
  obtain ⟨k, rfl, hk⟩ := hs.text h2
  cases ht
  replace h := term_ok (m := Eremos.Reader.mkSuffix "str.suffixof" i k) h
  obtain ⟨l, rfl, h⟩ := h
  obtain ⟨n, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, ha, hn⟩ := mkTextOp_ok hb (.cons hi .nil) h1
  later hb ha
  obtain ⟨m, b2, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, ha, hm⟩ := mkTextOp_ok hb (.cons hk .nil) h1
  later hb ha
  obtain ⟨d, b3, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, ha, hd⟩ := sub_step hb hm hn h1
  later hb ha
  obtain ⟨p, b4, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, ha, hp⟩ := mkTextOp_ok hb (.cons hk (.cons hd (.cons hn .nil))) h1
  later hb ha
  have ht : EremosTexts.suffixTerm r.term s.term = .eq r.term (textTerm .substr [s.term,
      .plus (textTerm .length [s.term]) (EremosTerms.negTerm .Int (textTerm .length [r.term])),
      textTerm .length [r.term]]) := by
    rw [neg_length]
    rfl
  change ∃ u, Is b' l (u, EremosTexts.suffixTerm r.term s.term)
  rw [ht]
  exact ⟨_, (mkEq_ok hb hi hp h).2.2⟩

theorem digit_agrees : TextAgrees "str.is_digit" (EremosTexts.sortedTerms [text]
    (EremosTexts.unaryText EremosTexts.digitTerm)) := by
  intro b b' is rs j hb hv h t ht
  obtain ⟨hs, ht⟩ := sorted_some ht
  obtain ⟨_, r, rfl, rfl, hr, h1⟩ := Shown.one hv hs
  obtain ⟨i, rfl, hi⟩ := hr.text h1
  cases ht
  replace h := term_ok (m := do
    let c ← Eremos.Reader.mkTextOp .toCode "str.is_digit" [i]
    Eremos.Reader.mk .and [← Eremos.Reader.mkLe "str.is_digit" (← Eremos.Reader.mkInt 48) c,
      ← Eremos.Reader.mkLe "str.is_digit" c (← Eremos.Reader.mkInt 57)] "str.is_digit") h
  obtain ⟨l, rfl, h⟩ := h
  obtain ⟨c, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, ha, hc⟩ := mkTextOp_ok hb (.cons hi .nil) h1
  later hb ha
  obtain ⟨m, b2, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha, hm⟩ := mkInt_ok hb h1
  later hb ha
  obtain ⟨p, b3, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, ha, hp⟩ := le_step hb hm hc h1
  later hb ha
  obtain ⟨n, b4, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha, hn⟩ := mkInt_ok hb h1
  later hb ha
  obtain ⟨q, b5, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, ha, hq⟩ := le_step hb hc hn h1
  later hb ha
  exact ⟨_, (same_and hb hp hq h).2.2⟩

/-- The items are terms. -/
theorem terms_of (js : List Nat) :
    (js.map Item.term).mapM (fun | .term i => some i | .regex _ => none : Item → Option Nat) = some js := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [List.map_cons, List.mapM_cons, ih]; rfl

theorem append_agrees : TextAgrees "str.++" EremosTexts.appendTerm := by
  intro b b' is rs j hb hv h t ht
  unfold EremosTexts.appendTerm at ht
  split at ht <;> try contradiction
  rename_i hs
  have hs : rs.map (·.sort) = (List.replicate rs.length Srt.string).map (·.toSmt) := by
    rw [List.map_replicate]
    exact List.eq_replicate_iff.mpr ⟨by simp, fun T hT => by simpa [Srt.toSmt] using List.all_eq_true.mp hs T hT⟩
  obtain ⟨js, xs, rfl, hj, hterms⟩ := shown_are hv hs
  have h0 : applyTextOperator "str.++" (js.map .term) = (do return .term (← Eremos.Reader.leftAssoc
      (fun a b => Eremos.Reader.mkTextOp .append "str.++" [a, b]) js)) := by
    unfold applyTextOperator
    dsimp only
    generalize hts : (List.mapM _ (js.map Item.term) : Option (List Nat)) = ts
    obtain rfl : some js = ts := (terms_of js).symm.trans hts
    rfl
  rw [h0] at h
  replace h := term_ok h
  obtain ⟨i, rfl, h⟩ := h
  rw [← hterms] at ht
  have hop : Same (fun a b => Eremos.Reader.mkTextOp .append "str.++" [a, b]) (· = .string)
      fun x y => textTerm .append [x, y.2] := by
    intro b b' i j k x y hb hx hy h
    obtain ⟨h1, h2⟩ := mkTextOp_ok hb (.cons hx (.cons hy .nil)) h
    simp only [List.map_cons, List.map_nil, TextOp.params, List.cons.injEq, and_true] at h1
    exact ⟨⟨h1.1, h1.2.trans h1.1.symm⟩, by dsimp only; rw [h1.1]; exact h2⟩
  have hlen : 2 ≤ js.length := by
    rw [hj.length_eq]
    rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩
    · cases ht
    · cases ht
    · simp
  obtain ⟨x, y, ys, rfl, -, -, hk⟩ :=
    same_left (C := (· = .string)) (g := fun x y => textTerm .append [x, y.2]) hop hb hj hlen h
  cases ht
  exact ⟨_, foldl_terms (fun a b => textTerm .append [a, b]) _ _ ▸ hk.2⟩

end Noesis.EremosNodes
