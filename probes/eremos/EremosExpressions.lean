import EremosTextOperators
import EremosWordOperators

/-!
# The regular expressions that Eremos reads

Eremos has no terms for regular expressions. We prove that the expression which it makes of an
operator is the one for Noesis's term, and that an operator which uses one gives the same term.
-/

namespace Noesis.EremosNodes

set_option autoImplicit false

open Smtm SmtEval
open Eremos (Node Op Srt Builder ReadM Item Regex TextOp)
open Eremos.Reader (applyTextOperator)
open EremosTexts (regex? regexOf joined Join textTerm literal? text)
open LogosTheories (Read)

attribute [local instance] EremosWords.style

/-! ## Operators with an expression -/

theorem member_agrees : TextAgrees "str.in_re" (EremosTexts.sortedTerms [text, .RegLan] EremosTexts.memberTerm) := by
  intro b b' is rs j hb hv h t ht
  obtain ⟨hs, ht⟩ := sorted_some ht
  obtain ⟨_, _, r, s, rfl, rfl, hr, hs, h1, h2⟩ := Shown.two hv hs
  obtain ⟨i, rfl, hi⟩ := hr.text h1
  obtain ⟨e, rfl, he⟩ := hs.expression h2
  simp only [EremosTexts.memberTerm, List.map_cons, List.map_nil, he, Option.some.injEq] at ht
  subst ht
  replace h := term_ok (m := Eremos.Reader.mkTextOp (.member e) "str.in_re" [i]) h
  obtain ⟨l, rfl, h⟩ := h
  exact ⟨_, (mkTextOp_ok hb (.cons hi .nil) h).2.2⟩

theorem index_agrees :
    TextAgrees "str.indexof_re" (EremosTexts.sortedTerms [text, .RegLan, .Int] EremosTexts.indexTerm) := by
  intro b b' is rs j hb hv h t ht
  obtain ⟨hs, ht⟩ := sorted_some ht
  obtain ⟨_, _, _, r, s, u, rfl, rfl, hr, hs, hu, h1, h2, h3⟩ := Shown.three hv hs
  obtain ⟨i, rfl, hi⟩ := hr.text h1
  obtain ⟨e, rfl, he⟩ := hs.expression h2
  obtain ⟨k, rfl, hk⟩ := hu.int h3
  simp only [EremosTexts.indexTerm, List.map_cons, List.map_nil, he, Option.some.injEq] at ht
  subst ht
  replace h := term_ok (m := Eremos.Reader.mkTextOp (.indexIn e) "str.indexof_re" [i, k]) h
  obtain ⟨l, rfl, h⟩ := h
  exact ⟨_, (mkTextOp_ok hb (.cons hi (.cons hk .nil)) h).2.2⟩

theorem replace_agrees :
    TextAgrees "str.replace_re" (EremosTexts.sortedTerms [text, .RegLan, text] EremosTexts.replaceTerm) := by
  intro b b' is rs j hb hv h t ht
  obtain ⟨hs, ht⟩ := sorted_some ht
  obtain ⟨_, _, _, r, s, u, rfl, rfl, hr, hs, hu, h1, h2, h3⟩ := Shown.three hv hs
  obtain ⟨i, rfl, hi⟩ := hr.text h1
  obtain ⟨e, rfl, he⟩ := hs.expression h2
  obtain ⟨k, rfl, hk⟩ := hu.text h3
  simp only [EremosTexts.replaceTerm, List.map_cons, List.map_nil, he, Option.some.injEq] at ht
  subst ht
  replace h := term_ok (m := Eremos.Reader.mkTextOp (.replaceIn e) "str.replace_re" [i, k]) h
  obtain ⟨l, rfl, h⟩ := h
  exact ⟨_, (mkTextOp_ok hb (.cons hi (.cons hk .nil)) h).2.2⟩

theorem replaceAll_agrees :
    TextAgrees "str.replace_re_all" (EremosTexts.sortedTerms [text, .RegLan, text] EremosTexts.replaceAllTerm) := by
  intro b b' is rs j hb hv h t ht
  obtain ⟨hs, ht⟩ := sorted_some ht
  obtain ⟨_, _, _, r, s, u, rfl, rfl, hr, hs, hu, h1, h2, h3⟩ := Shown.three hv hs
  obtain ⟨i, rfl, hi⟩ := hr.text h1
  obtain ⟨e, rfl, he⟩ := hs.expression h2
  obtain ⟨k, rfl, hk⟩ := hu.text h3
  simp only [EremosTexts.replaceAllTerm, List.map_cons, List.map_nil, he, Option.some.injEq] at ht
  subst ht
  replace h := term_ok (m := Eremos.Reader.mkTextOp (.replaceAllIn e) "str.replace_re_all" [i, k]) h
  obtain ⟨l, rfl, h⟩ := h
  exact ⟨_, (mkTextOp_ok hb (.cons hi (.cons hk .nil)) h).2.2⟩

/-! ## Expressions -/

theorem regex?_iff {t : SmtTerm} {e : Regex} : regex? t = some e ↔ regexOf t = some e ∧ e.valid = true :=
  Option.filter_eq_some_iff

/-- An operator on one expression. -/
theorem unary_agrees {x : String} {f : Regex → Regex} {g : SmtTerm → SmtTerm}
    (h0 : ∀ e, applyTextOperator x [.regex e] = pure (.regex (f e)))
    (h1 : ∀ i, ∃ m, applyTextOperator x [.term i] = Eremos.Reader.malformed m)
    (h2 : ∀ {t e}, regexOf t = some e → regexOf (g t) = some (f e)) (h3 : ∀ e : Regex, (f e).valid = e.valid) :
    TextAgrees x (LogosTheories.unaryTerm g) := by
  intro b b' is rs j hb hv h t ht
  cases hv with
  | nil => cases ht
  | @cons i r is rs hr hv =>
    cases hv with
    | cons => cases ht
    | nil =>
      cases ht
      cases hr with
      | term =>
        obtain ⟨m, h1⟩ := h1 _
        rw [h1] at h
        exact (malformed_ok.mp h).elim
      | regex he =>
        rw [h0] at h
        obtain ⟨rfl, rfl⟩ := pure_ok.mp h
        obtain ⟨h4, h5⟩ := regex?_iff.mp he
        exact regex?_iff.mpr ⟨h2 h4, (h3 _).trans h5⟩

/-- The expressions among the items, if all are. -/
def expressionsOf (is : List Item) : Option (List Regex) := is.mapM fun
  | .regex r => some r
  | .term _ => none

theorem expressions_ok {b : Builder} : ∀ {is : List Item} {rs : List Read} {es : List Regex}, List.Forall₂ (Shows b) is rs →
    expressionsOf is = some es →
      List.Forall₂ (fun e t => regex? t = some e) es (rs.map (·.term)) ∧ ∀ T ∈ rs.map (·.sort), T = .RegLan
  | [], _, es, .nil, h => by cases h; exact ⟨.nil, by simp⟩
  | i :: is, r :: rs, es, .cons hr hrs, h => by
    simp only [expressionsOf, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨e, he, es, hes, rfl⟩ := h
    obtain ⟨h1, h2⟩ := expressions_ok hrs hes
    cases hr with
    | term => cases he
    | regex h hs =>
      cases he
      exact ⟨.cons h h1, by simpa [hs] using h2⟩

/-- An operator that nests expressions to the left. -/
theorem nested_agrees {x : String} {f : Regex → Regex → Regex} {g : LogosTheories.Builder}
    (h0 : ∀ is, ∃ m, applyTextOperator x is = match expressionsOf is with
      | some (e :: es) => pure (.regex (es.foldl f e))
      | _ => Eremos.Reader.malformed m)
    (hf : ∀ r s : Regex, (f r s).valid = (r.valid && s.valid))
    (hg : ∀ {Ts ts t e es}, g Ts ts = some t → List.Forall₂ (fun e t => regexOf t = some e) (e :: es) ts →
      regexOf t = some (es.foldl f e)) : TextAgrees x g := by
  intro b b' is rs j hb hv h t ht
  obtain ⟨m, h0⟩ := h0 is
  rw [h0] at h
  split at h
  · rename_i e es he
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    obtain ⟨h1, -⟩ := expressions_ok hv he
    have hvalid : ∀ {es : List Regex} {ts : List SmtTerm} {e : Regex},
        List.Forall₂ (fun e t => regex? t = some e) es ts → e.valid = true → (es.foldl f e).valid = true := by
      intro es ts e h
      induction h generalizing e with
      | nil => exact id
      | cons h _ ih => exact fun he => ih (by rw [hf, he, (regex?_iff.mp h).2]; rfl)
    refine regex?_iff.mpr ⟨hg ht (h1.imp fun _ _ h => (regex?_iff.mp h).1), ?_⟩
    generalize rs.map (·.term) = ts at h1
    cases h1 with
    | cons h h1 => exact hvalid h1 (regex?_iff.mp h).2
  · exact (malformed_ok.mp h).elim

/-- CPC's operator, and the expression with which it ends the arguments. -/
def _root_.Noesis.EremosTexts.Join.term : Join → SmtTerm → SmtTerm → SmtTerm
  | .append => .re_concat | .union => .re_union | .inter => .re_inter

def _root_.Noesis.EremosTexts.Join.last : Join → SmtTerm
  | .append => .str_to_re (.String []) | .union => .re_none | .inter => .re_all

theorem joined_all (c : Join) : ∀ {es : List Regex} {ts : List SmtTerm} {e : Regex},
    List.Forall₂ (fun e t => regexOf t = some e) es ts →
      joined c e (ts.foldr c.term c.last) = some (es.foldl c.regex e)
  | [], _, e, .nil => by cases c <;> simp [joined, Join.last]
  | e' :: es, t :: ts, e, .cons h hs => by
    have ih := joined_all c (e := c.regex e e') hs
    cases c <;> simpa [joined, Join.term, Join.regex, h] using ih

theorem join_term {c : Join} {Ts : List SmtType} {ts : List SmtTerm} {t : SmtTerm} {e : Regex} {es : List Regex}
    (h : LogosTheories.naryTerm c.term (fun _ => c.last) Ts ts = some t)
    (hs : List.Forall₂ (fun e t => regexOf t = some e) (e :: es) ts) : regexOf t = some (es.foldl c.regex e) := by
  unfold LogosTheories.naryTerm at h
  split at h <;> try contradiction
  cases hs with
  | @cons _ a _ ts ha hs =>
    unfold LogosTheories.withUnit at h
    split at h <;> try contradiction
    rename_i he
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    cases h
    have := joined_all c (e := e) hs
    rw [List.foldr_cons]
    cases c <;> simpa [regexOf, Join.term, ha] using this

local macro "nested" : tactic => `(tactic|
  (intro is
   unfold applyTextOperator expressionsOf
   dsimp only
   generalize (List.mapM _ is : Option (List Regex)) = es
   rcases es with _ | _ | _ <;> first | exact ⟨_, rfl⟩ | exact ⟨"", rfl⟩))

theorem concat_agrees : TextAgrees "re.++" (LogosTheories.naryTerm .re_concat fun _ => .str_to_re (.String [])) :=
  nested_agrees (f := .append) (by nested) (fun _ _ => rfl) fun h hs => join_term (c := .append) h hs

theorem union_agrees : TextAgrees "re.union" (LogosTheories.naryTerm .re_union fun _ => .re_none) :=
  nested_agrees (f := .union) (by nested) (fun _ _ => rfl) fun h hs => join_term (c := .union) h hs

theorem inter_agrees : TextAgrees "re.inter" (LogosTheories.naryTerm .re_inter fun _ => .re_all) :=
  nested_agrees (f := .inter) (by nested) (fun _ _ => rfl) fun h hs => join_term (c := .inter) h hs

theorem diff_agrees : TextAgrees "re.diff" (LogosTheories.leftTerm .re_diff) := by
  refine nested_agrees (f := fun r s => .inter r (.comp s)) (by nested) (fun _ _ => rfl)
    fun {_ _ _ e _} h hs => ?_
  cases hs with | @cons _ a es ts ha hs =>
  cases hs with
  | nil => cases h
  | @cons e' c es ts hc hs =>
    cases h
    have all : ∀ {es : List Regex} {ts : List SmtTerm} {t : SmtTerm} {e : Regex},
        List.Forall₂ (fun e t => regexOf t = some e) es ts → regexOf t = some e →
          regexOf (ts.foldl .re_diff t) = some (es.foldl (fun r s => .inter r (.comp s)) e) := by
      intro es ts t e h
      induction h generalizing t e with
      | nil => exact id
      | cons h _ ih => exact fun ht => ih (by simp [regexOf, ht, h])
    exact all (e := .inter e (.comp e')) hs (by simp [regexOf, ha, hc])

/-- An expression that depends on a term is refused. -/
theorem constantOnly_ok {x : String} {a : Nat} {b b' : Builder} {j : Item} :
    applyTextOperator.constantOnly x a b ≠ .ok (j, b') := by
  intro h
  unfold applyTextOperator.constantOnly at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  split at h
  · obtain ⟨_, _, h, -⟩ := bind_ok.mp h
    exact malformed_ok.mp h
  · exact unsupported_ok.mp h

theorem toRe_agrees : TextAgrees "str.to_re" (LogosTheories.unaryTerm .str_to_re) := by
  intro b b' is rs j hb hv h t ht
  cases hv with
  | nil => cases ht
  | @cons i r is rs hr hv =>
    cases hv with
    | cons => cases ht
    | nil =>
      cases ht
      cases hr with
      | regex => exact (malformed_ok.mp h).elim
      | term hi =>
        obtain ⟨o, b1, h1, h⟩ := bind_ok.mp h
        obtain ⟨rfl, -, h2⟩ := simpleLiteral_ok hb hi h1
        split at h
        · obtain ⟨rfl, rfl⟩ := pure_ok.mp h
          obtain ⟨hv, ht⟩ := h2 _ rfl
          exact regex?_iff.mpr ⟨by dsimp only at ht ⊢; rw [ht, regexOf], hv⟩
        · exact absurd h constantOnly_ok

theorem range_agrees : TextAgrees "re.range" (LogosTheories.binaryTerm .re_range) := by
  intro b b' is rs j hb hv h t ht
  rcases hv with _ | ⟨hr, _ | ⟨hs, _ | _⟩⟩ <;> cases ht
  cases hr with
  | regex => cases hs <;> exact (malformed_ok.mp h).elim
  | term hi =>
    cases hs with
    | regex => exact (malformed_ok.mp h).elim
    | term hk =>
      obtain ⟨o, b1, h1, h⟩ := bind_ok.mp h
      obtain ⟨rfl, -, h2⟩ := simpleLiteral_ok hb hi h1
      obtain ⟨p, b1, h1, h⟩ := bind_ok.mp h
      obtain ⟨rfl, -, h3⟩ := simpleLiteral_ok hb hk h1
      split at h
      · obtain ⟨rfl, rfl⟩ := pure_ok.mp h
        obtain ⟨hv, ht⟩ := h2 _ rfl
        obtain ⟨hw, hu⟩ := h3 _ rfl
        refine regex?_iff.mpr ⟨by dsimp only at ht hu ⊢; rw [ht, hu, regexOf, hv, hw]; rfl, ?_⟩
        unfold Eremos.Reader.mkRange
        split
        · simpa [Regex.valid, Eremos.Text.valid] using And.intro hv hw
        · rfl
      · exact absurd h constantOnly_ok
      · exact absurd h constantOnly_ok

/-! ## Equations of expressions -/

theorem mkSame_ok {x : String} {r s : Regex} {t u : SmtTerm} {b b' : Builder} {k : Nat} (hb : Good b)
    (hr : regex? t = some r) (hs : regex? u = some s)
    (h : applyTextOperator.mkSame x r s b = .ok (k, b')) : Gives b b' k (.bool, EremosTexts.sameTerm t u) := by
  unfold EremosTexts.sameTerm
  rw [ite_eq_left ⟨EremosTexts.regex?_sort hr, EremosTexts.regex?_sort hs⟩, hr, hs]
  unfold applyTextOperator.mkSame at h
  dsimp only
  split at h
  · rename_i he
    rw [ite_eq_left he]
    obtain ⟨s, hs, h⟩ := mk0 hb h
    cases hs
    exact h
  · rename_i he
    rw [ite_eq_right he]
    obtain ⟨T, hT, h⟩ := mk0 hb h
    have : (if [] = (TextOp.same r s).params ∧ (TextOp.same r s).valid then some (TextOp.same r s).result
      else none) = some T := hT
    split at this <;> cases this
    exact h

theorem same_agrees : TextAgrees "=" EremosTerms.equalTerm := by
  intro b b' is rs j hb hv h t ht
  have h0 : ∃ m, applyTextOperator "=" is = match expressionsOf is with
      | some rs => (do return .term (← applyTextOperator.chainOf (applyTextOperator.mkSame "=") rs))
      | none => Eremos.Reader.malformed m := by
    unfold applyTextOperator expressionsOf
    dsimp only
    generalize (List.mapM _ is : Option (List Regex)) = es
    rcases es with _ | _
    · exact ⟨_, rfl⟩
    · exact ⟨"", rfl⟩
  obtain ⟨m, h0⟩ := h0
  rw [h0] at h
  split at h
  · rename_i es he
    replace h := term_ok h
    obtain ⟨k, rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := expressions_ok hv he
    have hreal : (rs.map (·.sort)).any (· = .Real) = false :=
      List.any_eq_false.mpr fun T hT => by simp [h2 T hT]
    have hg : EremosTerms.conjunction (EremosTerms.links EremosTexts.sameTerm (rs.map (·.term))) = some t := by
      rw [EremosTerms.equalTerm, ite_eq_left (List.all_eq_true.mpr fun T hT => by simp [h2 T hT]),
        LogosTheories.arithTerm, hreal] at ht
      exact ht
    generalize rs.map (·.term) = ts at h1 hg
    obtain ⟨ks, b1, h3, h⟩ := bind_ok.mp h
    have hzip : ∀ {es fs : List Regex} {ts us : List SmtTerm},
        List.Forall₂ (fun e t => regex? t = some e) es ts → List.Forall₂ (fun e t => regex? t = some e) fs us →
          List.Forall₂ (fun (p : Regex × Regex) (q : SmtTerm × SmtTerm) => regex? q.1 = some p.1 ∧
            regex? q.2 = some p.2) (es.zip fs) (ts.zip us) := by
      intro es fs ts us h
      induction h generalizing fs us with
      | nil => intro _; exact .nil
      | cons h _ ih =>
        intro h'
        cases h' with
        | nil => exact .nil
        | cons h' hr => exact .cons ⟨h, h'⟩ (ih hr)
    have htail : List.Forall₂ (fun e t => regex? t = some e) es.tail ts.tail := by
      cases h1 with | nil => exact .nil | cons _ hr => exact hr
    obtain ⟨-, ha, hks⟩ := mapM_ok (R := fun _ (p : Regex × Regex) (q : SmtTerm × SmtTerm) =>
        regex? q.1 = some p.1 ∧ regex? q.2 = some p.2) (P := fun _ => True)
      (F := fun q => (.bool, EremosTexts.sameTerm q.1 q.2)) (fun h _ _ => h)
      (fun hb h h' => ⟨trivial, mkSame_ok hb h.1 h.2 h'⟩) hb (hzip h1 htail) h3
    have hterms : terms ((ts.zip ts.tail).map fun q => ((.bool, EremosTexts.sameTerm q.1 q.2) : Val)) =
        EremosTerms.links EremosTexts.sameTerm ts := by
      rw [terms, List.map_map, EremosTerms.links, ← List.map_uncurry_zip_eq_zipWith]
      rfl
    obtain ⟨t', ht', -, hk⟩ := conjunction_ok ha.good hks
      (fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl) (by
        intro hnil
        rw [← hterms, hnil] at hg
        cases hg) h
    rw [hterms, hg] at ht'
    cases ht'
    exact ⟨_, hk⟩
  · exact (malformed_ok.mp h).elim

theorem different_agrees : TextAgrees "distinct" EremosTerms.differentTerm := by
  intro b b' is rs j hb hv h t ht
  have none (h0 : ∃ m, (applyTextOperator "distinct" is = Eremos.Reader.unsupported m ∨
      applyTextOperator "distinct" is = Eremos.Reader.malformed m)) : False := by
    obtain ⟨m, h0 | h0⟩ := h0 <;> rw [h0] at h
    · exact unsupported_ok.mp h
    · exact malformed_ok.mp h
  by_cases h2 : ∃ r s, is = [.regex r, .regex s]
  · obtain ⟨r, s, rfl⟩ := h2
    clear none
    rcases hv with _ | ⟨hr, _ | ⟨hs, _ | _⟩⟩
    cases hr with | regex hr h1 =>
    cases hs with | regex hs h2 =>
    simp only [List.map_cons, List.map_nil, h1, h2, EremosTerms.differentTerm, Option.some.injEq] at ht
    subst ht
    replace h := term_ok (m := do Eremos.Reader.mkNot (← applyTextOperator.mkSame "distinct" r s) "distinct") h
    obtain ⟨k, rfl, h⟩ := h
    obtain ⟨l, b1, h3, h⟩ := bind_ok.mp h
    obtain ⟨ha, hl⟩ := mkSame_ok hb hr hs h3
    exact ⟨_, (mkNot_ok ha.good hl h).2.2⟩
  · refine (none ?_).elim
    unfold applyTextOperator
    dsimp only
    generalize (List.mapM _ is : Option (List Regex)) = es
    generalize (List.mapM _ is : Option (List Nat)) = ts
    rcases is with _ | ⟨_ | r, _ | ⟨_ | s, _ | ⟨_, _⟩⟩⟩ <;>
      first
        | exact absurd ⟨_, _, rfl⟩ h2
        | (rcases es with _ | _
           · exact ⟨_, .inr rfl⟩
           · exact ⟨_, .inl rfl⟩)

/-! ## The table -/

private theorem plain_one {x : String} {f : TextOp} {s : Srt} (hf : f.params = [s])
    (h : ∀ i, applyTextOperator x [.term i] = (do return .term (← Eremos.Reader.mkTextOp f x [i]))) :
    TextAgrees x (EremosTexts.plainTerm f) := plain_agrees fun js hj => by
  rw [hf] at hj
  obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hj
  exact h i

private theorem plain_two {x : String} {f : TextOp} {s t : Srt} (hf : f.params = [s, t])
    (h : ∀ i k, applyTextOperator x [.term i, .term k] = (do return .term (← Eremos.Reader.mkTextOp f x [i, k]))) :
    TextAgrees x (EremosTexts.plainTerm f) := plain_agrees fun js hj => by
  rw [hf] at hj
  obtain ⟨i, k, rfl⟩ := List.length_eq_two.mp hj
  exact h i k

private theorem plain_three {x : String} {f : TextOp} {s t u : Srt} (hf : f.params = [s, t, u])
    (h : ∀ i k l, applyTextOperator x [.term i, .term k, .term l] =
      (do return .term (← Eremos.Reader.mkTextOp f x [i, k, l]))) :
    TextAgrees x (EremosTexts.plainTerm f) := plain_agrees fun js hj => by
  rw [hf] at hj
  obtain ⟨i, k, l, rfl⟩ := List.length_eq_three.mp hj
  exact h i k l

/-- **Each of Eremos's operators on strings builds the term that Noesis has for it.** -/
theorem text_agrees {x : String} {g : LogosTheories.Builder}
    (h : (Eremos.Reader.textOperators.find? (·.1 == x)).isSome) (hg : EremosTerms.builder x = some g) :
    TextAgrees x g := by
  obtain ⟨⟨y, least, greatest⟩, h⟩ := Option.isSome_iff_exists.mp h
  have hm := List.mem_of_find?_eq_some h
  obtain rfl : y = x := by simpa using List.find?_some h
  clear h
  simp only [Eremos.Reader.textOperators, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm |
    hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;> obtain ⟨rfl, -, -⟩ := hm <;> cases hg
  · exact append_agrees
  · exact plain_one rfl fun _ => rfl
  · exact less_agrees
  · exact atMost_agrees
  · exact at_agrees
  · exact plain_three rfl fun _ _ _ => rfl
  · exact prefix_agrees
  · exact suffix_agrees
  · exact plain_two rfl fun _ _ => rfl
  · exact plain_three rfl fun _ _ _ => rfl
  · exact plain_three rfl fun _ _ _ => rfl
  · exact plain_three rfl fun _ _ _ => rfl
  · exact digit_agrees
  · exact plain_one rfl fun _ => rfl
  · exact plain_one rfl fun _ => rfl
  · exact plain_one rfl fun _ => rfl
  · exact plain_one rfl fun _ => rfl
  · exact toRe_agrees
  · exact member_agrees
  · exact replace_agrees
  · exact replaceAll_agrees
  · exact index_agrees
  · exact concat_agrees
  · exact union_agrees
  · exact inter_agrees
  · exact diff_agrees
  · exact unary_agrees (f := .star) (fun _ => rfl) (fun _ => ⟨_, rfl⟩) (fun h => by simp [regexOf, h])
      fun _ => rfl
  · exact unary_agrees (f := fun r => .append r (.star r)) (fun _ => rfl) (fun _ => ⟨_, rfl⟩)
      (fun h => by simp [regexOf, h]) fun _ => by simp [Regex.valid]
  · exact unary_agrees (f := fun r => .union r (.text [])) (fun _ => rfl) (fun _ => ⟨_, rfl⟩)
      (fun h => by simp [regexOf, h]) fun _ => by simp [Regex.valid, Eremos.Text.valid]
  · exact unary_agrees (f := .comp) (fun _ => rfl) (fun _ => ⟨_, rfl⟩) (fun h => by simp [regexOf, h])
      fun _ => rfl
  · exact range_agrees

/-- No other operator is applied to an expression, except for `=` and `distinct`. -/
theorem table_text {x : String} {entry : String × Nat × Option Nat} {b b' : Builder} {is : List Item} {j : Item}
    (hx : table.find? (·.1 == x) = some entry) (h : applyTextOperator x is b = .ok (j, b')) :
    x = "=" ∨ x = "distinct" := by
  have hm := List.mem_of_find?_eq_some hx
  obtain ⟨y, least, greatest⟩ := entry
  obtain rfl : y = x := by simpa using List.find?_some hx
  clear hx
  simp only [table, Eremos.Reader.operators, Eremos.Reader.realOperators, Eremos.Reader.arrayOperators,
    Eremos.Reader.wordOperators, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hm
  rcases hm with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm |
    hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm |
    hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;> obtain ⟨rfl, -, -⟩ := hm <;>
    first
      | exact .inl rfl
      | exact .inr rfl
      | exact (malformed_ok.mp h).elim
      | exact (unsupported_ok.mp h).elim

/-- The names of expressions stand for the same. -/
theorem constant_shows {x : String} {e : Regex} {g : LogosTheories.Builder} {r : Read} {b : Builder}
    (h : Eremos.Reader.textConstant? x = some e) (hg : EremosTerms.builder x = some g)
    (hr : LogosTheories.build g [] = some r) : Shows b (.regex e) r := by
  unfold Eremos.Reader.textConstant? at h
  split at h <;> cases h <;> cases hg <;> cases hr <;> exact .regex rfl rfl

/-- `re.^` and `re.loop`. -/
theorem loop_item {f x : String} {is : List String} {ns : List Nat} {g : LogosTheories.Builder} {e s : Regex}
    {r : Read} {t : SmtTerm} (hf : SmtLib.symbolName f = some x)
    (hi : LogosTheories.numerals is = some (ns.map Int.ofNat))
    (hg : EremosTerms.indexedBuilder f is = some g) (he : regex? r.term = some e)
    (hs : (x = "re.^" ∧ ∃ n, ns = [n] ∧ s = .loop n n e) ∨ x = "re.loop" ∧ ∃ m n, ns = [m, n] ∧ s = .loop m n e)
    (ht : g [r.sort] [r.term] = some t) : regex? t = some s := by
  obtain ⟨h1, h2⟩ := regex?_iff.mp he
  rcases hs with ⟨rfl, n, rfl, rfl⟩ | ⟨rfl, m, n, rfl, rfl⟩ <;>
    simp only [EremosTerms.indexedBuilder, hf, hi, Option.bind_eq_bind, Option.bind_some, List.map_cons, List.map_nil,
      Option.some.injEq] at hg <;> subst hg <;> cases ht
  · exact regex?_iff.mpr ⟨by simp [regexOf, h1], h2⟩
  · exact regex?_iff.mpr ⟨by simp [regexOf, h1], h2⟩

end Noesis.EremosNodes
