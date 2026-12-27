import EremosWords
import Eremos.Reader
import EremosProofs.TextOp

/-!
# The terms for strings that Eremos reads

Eremos computes an operator whose arguments are literals, and it has no terms for regular
expressions: one is a part of the operator that uses it. Here expressions stay the terms that CPC
has, and an operator that uses one turns it into Eremos's (`regex?`). The two match the same
strings. `builders` has the terms for the operators, and we prove that they mean what
`Theories.lean` says.
-/

namespace Noesis.EremosTexts

set_option autoImplicit false

open Smtm SmtEval LogosTheories
open Eremos (Regex TextOp Val Text)

attribute [local instance] EremosWords.style

/-! ## Regular expressions -/

/-- The operators on expressions that take many arguments. -/
inductive Join where
  | append | union | inter
deriving DecidableEq

def Join.regex : Join → Regex → Regex → Regex
  | .append => .append | .union => .union | .inter => .inter

mutual

/-- What Eremos reads an expression as. CPC nests `re.++` to the right and adds a unit, and Eremos
nests it to the left. It writes `re.+`, `re.opt` and `re.diff` with others. -/
def regexOf : SmtTerm → Option Regex
  | .re_none => some .none
  | .re_all => some .all
  | .re_allchar => some .char
  | .str_to_re (.String s) => some (.text s)
  | .re_range (.String s) (.String t) =>
    if Eremos.Text.valid s && Eremos.Text.valid t then some (Eremos.Reader.mkRange s t) else none
  | .re_mult a => (regexOf a).map .star
  | .re_plus a => (regexOf a).map fun r => .append r (.star r)
  | .re_opt a => (regexOf a).map fun r => .union r (.text [])
  | .re_comp a => (regexOf a).map .comp
  | .re_diff a b => do
    let r ← regexOf a
    let s ← regexOf b
    return .inter r (.comp s)
  | .re_exp (.Numeral n) a => if n < 0 then none else (regexOf a).map (.loop n.toNat n.toNat)
  | .re_loop (.Numeral i) (.Numeral j) a =>
    if i < 0 ∨ j < 0 then none else (regexOf a).map (.loop i.toNat j.toNat)
  | .re_concat a b => do joined .append (← regexOf a) b
  | .re_union a b => do joined .union (← regexOf a) b
  | .re_inter a b => do joined .inter (← regexOf a) b
  | _ => none

/-- The same for the rest of the arguments of `j`, where `r` has those before. -/
def joined (j : Join) (r : Regex) : SmtTerm → Option Regex
  | .re_concat a b => do if j = .append then joined j (.append r (← regexOf a)) b else none
  | .re_union a b => do if j = .union then joined j (.union r (← regexOf a)) b else none
  | .re_inter a b => do if j = .inter then joined j (.inter r (← regexOf a)) b else none
  | .str_to_re (.String []) => if j = .append then some r else none
  | .re_none => if j = .union then some r else none
  | .re_all => if j = .inter then some r else none
  | _ => none

end

def regex? (t : SmtTerm) : Option Regex := (regexOf t).filter (·.valid)

/-! ## The terms -/

def literal? : SmtTerm → Option Val
  | .Numeral n => some (.int n)
  | .String s => some (.text s)
  | _ => none

/-- An operator on strings. If the arguments are literals, then so is the result. -/
def textTerm (f : TextOp) (ts : List SmtTerm) : SmtTerm :=
  match (ts.mapM literal?).bind f.eval with
  | some (.text s) => .String s
  | some (.int n) => .Numeral n
  | some (.bool b) => .Boolean b
  | _ => f.toSmt ts

/-- The opposite of an integer. That of a literal is a literal. -/
def oppositeTerm : SmtTerm → SmtTerm
  | .Numeral n => .Numeral (-n)
  | t => .mult (.Numeral (-1)) t

def prefixTerm (a b : SmtTerm) : SmtTerm :=
  .eq a (textTerm .substr [b, .Numeral 0, textTerm .length [a]])

def suffixTerm (a b : SmtTerm) : SmtTerm :=
  let n := textTerm .length [a]
  .eq a (textTerm .substr [b, .plus (textTerm .length [b]) (oppositeTerm n), n])

def digitTerm (a : SmtTerm) : SmtTerm :=
  let c := textTerm .toCode [a]
  .and (.leq (.Numeral 48) c) (.leq c (.Numeral 57))

/-- Whether two expressions match the same strings. -/
def sameTerm (a b : SmtTerm) : SmtTerm :=
  if __smtx_typeof a = .RegLan ∧ __smtx_typeof b = .RegLan then
    match regex? a, regex? b with
    | some r, some s => if r = s then .Boolean true else .eq r.toSmt s.toSmt
    | _, _ => .eq a b
  else .eq a b

abbrev text : SmtType := .Seq .Char

/-- An operator on arguments of the sorts `Us`. -/
def sortedTerms (Us : List SmtType) (f : List SmtTerm → Option SmtTerm) : Builder := fun Ts ts =>
  if Ts = Us then f ts else none

def appendTerm : Builder := fun Ts ts =>
  if Ts.all (· = text) then leftAssoc (fun a b => textTerm .append [a, b]) ts else none

def plainTerm (f : TextOp) : Builder := sortedTerms (f.params.map (·.toSmt)) fun ts => some (textTerm f ts)

def memberTerm : List SmtTerm → Option SmtTerm
  | [a, e] => some (match regex? e with
    | some r => textTerm (.member r) [a]
    | none => .str_in_re a e)
  | _ => none

def indexTerm : List SmtTerm → Option SmtTerm
  | [a, e, i] => some (match regex? e with
    | some r => textTerm (.indexIn r) [a, i]
    | none => .str_indexof_re a e i)
  | _ => none

def replaceTerm : List SmtTerm → Option SmtTerm
  | [a, e, b] => some (match regex? e with
    | some r => textTerm (.replaceIn r) [a, b]
    | none => .str_replace_re a e b)
  | _ => none

def replaceAllTerm : List SmtTerm → Option SmtTerm
  | [a, e, b] => some (match regex? e with
    | some r => textTerm (.replaceAllIn r) [a, b]
    | none => .str_replace_re_all a e b)
  | _ => none

def unaryText (f : SmtTerm → SmtTerm) : List SmtTerm → Option SmtTerm
  | [a] => some (f a)
  | _ => none

def binaryText (f : SmtTerm → SmtTerm → SmtTerm) : List SmtTerm → Option SmtTerm
  | [a, b] => some (f a b)
  | _ => none

def builders : List (String × Builder) := [
  ("str.++", appendTerm),
  ("str.len", plainTerm .length),
  ("str.<", plainTerm .less),
  ("str.<=", sortedTerms [text, text] (binaryText fun a b => .or (.eq a b) (textTerm .less [a, b]))),
  ("str.at", sortedTerms [text, .Int] (binaryText fun a i => textTerm .substr [a, i, .Numeral 1])),
  ("str.substr", plainTerm .substr),
  ("str.prefixof", sortedTerms [text, text] (binaryText prefixTerm)),
  ("str.suffixof", sortedTerms [text, text] (binaryText suffixTerm)),
  ("str.contains", plainTerm .contains),
  ("str.indexof", plainTerm .indexOf),
  ("str.replace", plainTerm .replace),
  ("str.replace_all", plainTerm .replaceAll),
  ("str.is_digit", sortedTerms [text] (unaryText digitTerm)),
  ("str.to_code", plainTerm .toCode),
  ("str.from_code", plainTerm .ofCode),
  ("str.to_int", plainTerm .toInt),
  ("str.from_int", plainTerm .ofInt),
  ("str.in_re", sortedTerms [text, .RegLan] memberTerm),
  ("str.indexof_re", sortedTerms [text, .RegLan, .Int] indexTerm),
  ("str.replace_re", sortedTerms [text, .RegLan, text] replaceTerm),
  ("str.replace_re_all", sortedTerms [text, .RegLan, text] replaceAllTerm)]

/-- The operators whose result is an expression. They have the terms of CPC. -/
def expressions : List String :=
  ["str.to_re", "re.none", "re.all", "re.allchar", "re.++", "re.union", "re.inter", "re.diff",
    "re.*", "re.+", "re.opt", "re.comp", "re.range"]

def builder (x : String) : Option Builder :=
  if expressions.contains x then LogosTheories.builders.lookup x else builders.lookup x

/-- How often a term repeats its arguments. -/
def copies (x : String) : Nat :=
  if ["str.<=", "str.prefixof", "str.is_digit", "re.+"].contains x then 2
  else if x = "str.suffixof" then 3 else 1

/-! ## What the expressions match -/

open Eremos (Matches textValue chars unpack_text)

theorem string_sort {s : Text} (h : s.valid = true) : __smtx_typeof (.String s) = text := by
  have : native_string_valid s = true := by
    rw [native_string_valid, List.all_eq_true]
    exact fun c hc => Eremos.char_valid_iff.mpr (Eremos.Text.valid_iff.mp h c hc)
  simp only [__smtx_typeof, this, native_ite, ite_true]

variable (W : SmtModel)

private theorem loop_ok {r : Regex} {l : SmtRegLan} (hr : Matches r l) (lo hi : Nat) :
    ∃ m, __smtx_model_eval_re_loop (.Numeral lo) (.Numeral hi) (.RegLan l) = .RegLan m ∧
      Matches (.loop lo hi r) m := by
  open Eremos in
  have hexp : ∀ n : Nat, ∃ m, __smtx_re_exp_rec n (.RegLan l) = .RegLan m ∧ den m = den l ^ n := by
    intro n
    induction n with
    | zero => exact ⟨_, rfl, by rw [pow_zero]; rfl⟩
    | succ n ih =>
      obtain ⟨m, hm, hden⟩ := ih
      exact ⟨_, by rw [__smtx_re_exp_rec, hm, __smtx_model_eval_re_concat],
        by rw [den_concat, hden, pow_succ]⟩
  have hrec : ∀ n : Nat, ∃ m, __smtx_re_loop_rec n (.Numeral lo) (.Numeral (lo + n : Nat)) (.RegLan l) =
      .RegLan m ∧ ∀ w, w ∈ Eremos.den m ↔ ∃ k, lo ≤ k ∧ k ≤ lo + n ∧ w ∈ Eremos.den l ^ k := by
    intro n
    induction n with
    | zero =>
      obtain ⟨m, hm, hden⟩ := hexp lo
      refine ⟨m, by simpa [__smtx_re_loop_rec, __smtx_model_eval_re_exp, native_int_to_nat] using hm,
        fun w => ?_⟩
      rw [hden]
      exact ⟨fun h => ⟨lo, le_rfl, le_rfl, h⟩, fun ⟨k, h1, h2, hw⟩ => by
        rwa [show k = lo by omega] at hw⟩
    | succ n ih =>
      obtain ⟨m, hm, hden⟩ := ih
      obtain ⟨m', hm', hden'⟩ := hexp (lo + (n + 1))
      have hpred : native_zplus ((lo + (n + 1) : Nat) : Int) (native_zneg 1) = ((lo + n : Nat) : Int) := by
        simp only [native_zplus, native_zneg]
        push_cast
        ring
      have hnat : native_int_to_nat ((lo + (n + 1) : Nat) : Int) = lo + (n + 1) := by
        simp only [native_int_to_nat, Int.toNat_natCast]
      refine ⟨native_re_union m m', ?_, fun w => ?_⟩
      · rw [__smtx_re_loop_rec, hpred, hm, __smtx_model_eval_re_exp, hnat, hm',
          __smtx_model_eval_re_union]
      · rw [Eremos.den_union, Language.mem_add, hden, hden']
        constructor
        · rintro (⟨k, h1, h2, h⟩ | h)
          · exact ⟨k, h1, by omega, h⟩
          · exact ⟨_, by omega, le_rfl, h⟩
        · rintro ⟨k, h1, h2, h⟩
          by_cases hk : k ≤ lo + n
          · exact .inl ⟨k, h1, hk, h⟩
          · obtain rfl : k = lo + (n + 1) := by omega
            exact .inr h
  by_cases hlt : hi < lo
  · refine ⟨native_re_none, ?_, fun w hw => ?_⟩
    · simp [__smtx_model_eval_re_loop, __smtx_model_eval_gt, __smtx_model_eval_lt,
        __smtx_model_eval_ite, native_zlt, hlt]
    · rw [Regex.mem_loop]
      exact ⟨fun h => absurd h (Language.notMem_zero _), fun ⟨n, h1, h2, _⟩ => by omega⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hlt)
    obtain ⟨m, hm, hden⟩ := hrec n
    have hdiff : native_int_to_nat (native_zplus ((lo + n : Nat) : Int) (native_zneg lo)) = n := by
      simp [native_int_to_nat, native_zplus, native_zneg]
    refine ⟨m, ?_, fun w hw => ?_⟩
    · have hgt : ¬((lo + n : Nat) : Int) < lo := by omega
      simp only [__smtx_model_eval_re_loop, __smtx_model_eval_gt, __smtx_model_eval_lt, native_zlt,
        hgt, decide_false, __smtx_model_eval_ite, hdiff]
      exact hm
    · rw [hden, Regex.mem_loop]
      exact exists_congr fun k => and_congr_right fun _ => and_congr_right fun _ => hr.pow k w hw

private theorem exp_ok {r : Regex} {l : SmtRegLan} (hr : Matches r l) (n : Nat) :
    ∃ m, __smtx_model_eval_re_exp (.Numeral n) (.RegLan l) = .RegLan m ∧
      Matches (.loop n n r) m := by
  obtain ⟨m, hm, h⟩ := loop_ok hr n n
  refine ⟨m, ?_, h⟩
  simpa [__smtx_model_eval_re_loop, __smtx_model_eval_gt, __smtx_model_eval_lt, native_zlt,
    __smtx_model_eval_ite, native_zplus, native_zneg, native_int_to_nat, __smtx_re_loop_rec] using hm

/-- The term is an expression, and Eremos's has the same language as its value. -/
def Good (r : Regex) (t : SmtTerm) : Prop :=
  r.valid = true → __smtx_typeof t = .RegLan ∧ ∃ l, __smtx_model_eval W t = .RegLan l ∧ Matches r l

/-- `t` evaluates to the rest, and `r` is what comes before it, joined with it. -/
def Rest (j : Join) (before r : Regex) (t : SmtTerm) : Prop :=
  r.valid = true → before.valid = true ∧ __smtx_typeof t = .RegLan ∧
    ∃ s : Regex, ∃ l, __smtx_model_eval W t = .RegLan l ∧ Matches s l ∧
      r.language = (j.regex before s).language

theorem _root_.Eremos.Matches.congr {r s : Regex} {l : SmtRegLan} (h : Matches r l)
    (he : s.language = r.language) : Matches s l := fun w hw => by rw [h w hw, he]

theorem range_ok (s t : Text) (h : (Eremos.Reader.mkRange s t).valid = true) :
    Matches (Eremos.Reader.mkRange s t) (native_re_range (chars s) (chars t)) := by
  unfold Eremos.Reader.mkRange at h ⊢
  split at h
  · simp only [Regex.valid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .range h.1 h.2
  · rename_i hne
    have : native_re_range (chars s) (chars t) = native_re_none := by
      rcases s with _ | ⟨c, _ | ⟨c', s⟩⟩ <;> rcases t with _ | ⟨d, _ | ⟨d', t⟩⟩ <;> try rfl
      exact absurd rfl (hne c d rfl)
    rw [this]
    exact .none

private theorem char_ok : Matches .char native_re_allchar := fun w hw => by
  rw [Regex.char, Regex.mem_range]
  constructor
  · rintro ⟨v, h, hv⟩
    match w, h with
    | [c], h =>
      obtain rfl := (List.cons.inj h).1
      simp only [native_re_elem_valid, Eremos.char_valid_iff] at hv
      exact ⟨c, rfl, Nat.zero_le _, hv, hv⟩
  · rintro ⟨c, rfl, _, _, h⟩
    exact ⟨.Char c, rfl, by simp [native_re_elem_valid, Eremos.char_valid_iff, h]⟩

private theorem all_ok : Matches .all native_re_all := char_ok.star

private theorem joined_end {j : Join} {r s : Regex} {l : SmtRegLan} {t : SmtTerm}
    (hT : __smtx_typeof t = .RegLan) (ht : __smtx_model_eval W t = .RegLan l) (hs : Matches s l)
    (h : (j.regex r s).language = r.language) : Rest W j r r t :=
  fun hr => ⟨hr, hT, s, l, ht, hs, h.symm⟩

local macro "sorted" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [__smtx_typeof, native_ite, native_Teq, $ts,*])

private theorem append_empty (r : Regex) : (Regex.append r (.text [])).language = r.language := by
  rw [Regex.language, Regex.language_empty, mul_one]

private theorem union_none (r : Regex) : (Regex.union r .none).language = r.language := by
  rw [Regex.language, Regex.language, add_zero]

private theorem inter_all (r : Regex) : (Regex.inter r .all).language = r.language := by
  ext w
  rw [Regex.mem_inter, Regex.mem_all]
  exact ⟨And.left, fun h => ⟨h, Regex.valid_of_mem h⟩⟩

private theorem append_assoc (r s t : Regex) :
    (Regex.append (.append r s) t).language = (Regex.append r (.append s t)).language := by
  simp only [Regex.language, mul_assoc]

private theorem union_assoc (r s t : Regex) :
    (Regex.union (.union r s) t).language = (Regex.union r (.union s t)).language := by
  simp only [Regex.language, add_assoc]

private theorem inter_assoc (r s t : Regex) :
    (Regex.inter (.inter r s) t).language = (Regex.inter r (.inter s t)).language := by
  ext w
  simp only [Regex.mem_inter, and_assoc]

private theorem nil_ok : Matches (.text []) (native_str_to_re (native_unpack_seq (.empty .Char))) :=
  .text []

private theorem and_eq {p q : Bool} (h : (p && q) = true) : p = true ∧ q = true := by simpa using h

private theorem and_valid {r s : Regex} (h : (r.valid && s.valid) = true) :
    r.valid = true ∧ s.valid = true := and_eq h

private theorem num {n : Int} (h : ¬ n < 0) : ((n.toNat : Nat) : Int) = n := Int.toNat_of_nonneg (by omega)

mutual

theorem regexOf_ok (t : SmtTerm) {r : Regex} (h : regexOf t = some r) : Good W r t := by
  unfold regexOf at h
  split at h
  case h_1 => cases h; exact fun _ => ⟨rfl, _, rfl, .none⟩
  case h_2 => cases h; exact fun _ => ⟨rfl, _, rfl, all_ok⟩
  case h_3 => cases h; exact fun _ => ⟨rfl, _, rfl, char_ok⟩
  case h_4 =>
    cases h
    exact fun hv => ⟨by rw [__smtx_typeof, string_sort hv]; rfl, _,
      congrArg (fun v => SmtValue.RegLan (native_str_to_re v)) (unpack_text _), .text _⟩
  case h_5 =>
    split at h <;> cases h
    rename_i hs
    exact fun hv => ⟨by rw [__smtx_typeof, string_sort (and_eq hs).1, string_sort (and_eq hs).2]; rfl,
      _, by simp only [__smtx_model_eval, __smtx_model_eval_re_range, unpack_text], range_ok _ _ hv⟩
  case h_6 a =>
    obtain ⟨r, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    intro hv
    obtain ⟨hT, l, hl, hr⟩ := regexOf_ok a ha hv
    exact ⟨by sorted [hT], _, by simp only [__smtx_model_eval, hl, __smtx_model_eval_re_mult], hr.star⟩
  case h_7 a =>
    obtain ⟨r, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    intro hv
    obtain ⟨hT, l, hl, hr⟩ := regexOf_ok a ha (and_valid hv).1
    exact ⟨by sorted [hT], _, by simp only [__smtx_model_eval, hl, __smtx_model_eval_re_plus,
      __smtx_model_eval_re_mult, __smtx_model_eval_re_concat], hr.append hr.star⟩
  case h_8 a =>
    obtain ⟨r, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    intro hv
    obtain ⟨hT, l, hl, hr⟩ := regexOf_ok a ha (and_valid hv).1
    exact ⟨by sorted [hT], _, by simp only [__smtx_model_eval, hl, __smtx_model_eval_re_opt,
      __smtx_model_eval_re_union], hr.union nil_ok⟩
  case h_9 a =>
    obtain ⟨r, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    intro hv
    obtain ⟨hT, l, hl, hr⟩ := regexOf_ok a ha hv
    exact ⟨by sorted [hT], _, by simp only [__smtx_model_eval, hl, __smtx_model_eval_re_comp], hr.comp⟩
  case h_10 a b =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨r, ha, s, hb, rfl⟩ := h
    intro hv
    obtain ⟨hT, l, hl, hr⟩ := regexOf_ok a ha (and_valid hv).1
    obtain ⟨hU, m, hm, hs⟩ := regexOf_ok b hb (and_valid hv).2
    exact ⟨by sorted [hT, hU], _,
      by simp only [__smtx_model_eval, hl, hm, __smtx_model_eval_re_diff, native_re_diff],
      hr.inter hs.comp⟩
  case h_11 n a =>
    split at h <;> try contradiction
    rename_i hn
    obtain ⟨r, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    intro hv
    obtain ⟨hT, l, hl, hr⟩ := regexOf_ok a ha hv
    obtain ⟨m, hm, h⟩ := exp_ok hr n.toNat
    rw [num hn] at hm
    exact ⟨by sorted [hT, __smtx_typeof_re_exp, native_zleq, not_lt.mp hn], m,
      by simpa only [__smtx_model_eval, hl] using hm, h⟩
  case h_12 i j a =>
    split at h <;> try contradiction
    rename_i hn
    obtain ⟨r, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    intro hv
    obtain ⟨hT, l, hl, hr⟩ := regexOf_ok a ha hv
    obtain ⟨m, hm, h⟩ := loop_ok hr i.toNat j.toNat
    rw [num fun h => hn (.inl h), num fun h => hn (.inr h)] at hm
    rw [not_or, not_lt, not_lt] at hn
    exact ⟨by sorted [hT, __smtx_typeof_re_loop, native_zleq, hn.1, hn.2], m,
      by simpa only [__smtx_model_eval, hl] using hm, h⟩
  case h_13 a b =>
    obtain ⟨r, ha, h⟩ := Option.bind_eq_some_iff.mp h
    intro hv
    obtain ⟨hw, hU, s, m, hm, hs, he⟩ := joined_ok b h hv
    obtain ⟨hT, l, hl, hr⟩ := regexOf_ok a ha hw
    exact ⟨by sorted [hT, hU], _,
      by simp only [__smtx_model_eval, hl, hm, __smtx_model_eval_re_concat], (hr.append hs).congr he⟩
  case h_14 a b =>
    obtain ⟨r, ha, h⟩ := Option.bind_eq_some_iff.mp h
    intro hv
    obtain ⟨hw, hU, s, m, hm, hs, he⟩ := joined_ok b h hv
    obtain ⟨hT, l, hl, hr⟩ := regexOf_ok a ha hw
    exact ⟨by sorted [hT, hU], _,
      by simp only [__smtx_model_eval, hl, hm, __smtx_model_eval_re_union], (hr.union hs).congr he⟩
  case h_15 a b =>
    obtain ⟨r, ha, h⟩ := Option.bind_eq_some_iff.mp h
    intro hv
    obtain ⟨hw, hU, s, m, hm, hs, he⟩ := joined_ok b h hv
    obtain ⟨hT, l, hl, hr⟩ := regexOf_ok a ha hw
    exact ⟨by sorted [hT, hU], _,
      by simp only [__smtx_model_eval, hl, hm, __smtx_model_eval_re_inter], (hr.inter hs).congr he⟩
  case h_16 => contradiction
termination_by sizeOf t

theorem joined_ok (t : SmtTerm) {j : Join} {before r : Regex} (h : joined j before t = some r) :
    Rest W j before r t := by
  unfold joined at h
  split at h
  case h_1 a b =>
    split at h <;> try contradiction
    rename_i hj
    subst hj
    obtain ⟨r', ha, h⟩ := Option.bind_eq_some_iff.mp h
    intro hv
    obtain ⟨hw, hU, s, m, hm, hs, he⟩ := joined_ok b h hv
    obtain ⟨hT, l, hl, hr⟩ := regexOf_ok a ha (and_valid hw).2
    exact ⟨(and_valid hw).1, by sorted [hT, hU], .append r' s, _,
      by simp only [__smtx_model_eval, hl, hm, __smtx_model_eval_re_concat], hr.append hs,
      he.trans (append_assoc _ _ _)⟩
  case h_2 a b =>
    split at h <;> try contradiction
    rename_i hj
    subst hj
    obtain ⟨r', ha, h⟩ := Option.bind_eq_some_iff.mp h
    intro hv
    obtain ⟨hw, hU, s, m, hm, hs, he⟩ := joined_ok b h hv
    obtain ⟨hT, l, hl, hr⟩ := regexOf_ok a ha (and_valid hw).2
    exact ⟨(and_valid hw).1, by sorted [hT, hU], .union r' s, _,
      by simp only [__smtx_model_eval, hl, hm, __smtx_model_eval_re_union], hr.union hs,
      he.trans (union_assoc _ _ _)⟩
  case h_3 a b =>
    split at h <;> try contradiction
    rename_i hj
    subst hj
    obtain ⟨r', ha, h⟩ := Option.bind_eq_some_iff.mp h
    intro hv
    obtain ⟨hw, hU, s, m, hm, hs, he⟩ := joined_ok b h hv
    obtain ⟨hT, l, hl, hr⟩ := regexOf_ok a ha (and_valid hw).2
    exact ⟨(and_valid hw).1, by sorted [hT, hU], .inter r' s, _,
      by simp only [__smtx_model_eval, hl, hm, __smtx_model_eval_re_inter], hr.inter hs,
      he.trans (inter_assoc _ _ _)⟩
  case h_4 =>
    split at h <;> cases h
    rename_i hj
    subst hj
    exact joined_end W (s := .text []) rfl rfl (.text []) (append_empty _)
  case h_5 =>
    split at h <;> cases h
    rename_i hj
    subst hj
    exact joined_end W (s := .none) rfl rfl .none (union_none _)
  case h_6 =>
    split at h <;> cases h
    rename_i hj
    subst hj
    exact joined_end W (s := .all) rfl rfl all_ok (inter_all _)
  case h_7 => contradiction
termination_by sizeOf t

end

theorem regex?_ok {t : SmtTerm} {r : Regex} (h : regex? t = some r) :
    r.valid = true ∧ ∃ l, __smtx_model_eval W t = .RegLan l ∧ Matches r l := by
  obtain ⟨h, hv⟩ := Option.filter_eq_some_iff.mp h
  exact ⟨hv, (regexOf_ok W t h hv).2⟩

/-- What Eremos reads as an expression is one. -/
theorem regex?_sort {t : SmtTerm} {r : Regex} (h : regex? t = some r) : __smtx_typeof t = .RegLan := by
  obtain ⟨h, hv⟩ := Option.filter_eq_some_iff.mp h
  exact (regexOf_ok default t h hv).1

/-! ## The operators -/

private theorem literal_plain {t : SmtTerm} {v : Val} (h : literal? t = some v) :
    __smtx_model_eval W t = v.plain := by
  unfold literal? at h
  split at h <;> cases h <;> rfl

private theorem literals_plain : ∀ {ts : List SmtTerm} {vs : List Val},
    ts.mapM literal? = some vs → ts.map (__smtx_model_eval W) = vs.map Val.plain := by
  intro ts
  induction ts with
  | nil => intro vs h; cases h; rfl
  | cons t ts ih =>
    intro vs h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, hv, us, hus, rfl⟩ := h
    exact List.cons_eq_cons.mpr ⟨literal_plain W hv, ih hus⟩

theorem textTerm_eval (f : TextOp) (ts : List SmtTerm) :
    __smtx_model_eval W (textTerm f ts) = __smtx_model_eval W (f.toSmt ts) := by
  have key : ∀ {v}, (ts.mapM literal?).bind f.eval = some v →
      __smtx_model_eval W (f.toSmt ts) = v.plain := by
    intro v h
    obtain ⟨vs, hvs, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hf, hp, hu⟩ := Eremos.TextOp.eval_spec h
    obtain ⟨w, hw, he, _⟩ := Eremos.TextOp.eval_toSmt W hf (literals_plain W hvs) hp
    rw [he, hu w hw]
  unfold textTerm
  split
  · rename_i h; exact (key h).symm
  · rename_i h; exact (key h).symm
  · rename_i h; exact (key h).symm
  · rfl

/-! ## Sorts -/

theorem regex_sort : ∀ {r : Regex}, r.valid = true → __smtx_typeof r.toSmt = .RegLan
  | .none, _ => rfl
  | .text s, h => by simp only [Eremos.Regex.toSmt, __smtx_typeof.eq_def (.str_to_re _), string_sort h]; rfl
  | .range lo hi, h => by
    simp only [Regex.valid, Bool.and_eq_true, decide_eq_true_eq] at h
    have hl : Eremos.Text.valid [lo] = true := by simp [Eremos.Text.valid, h.1]
    have hh : Eremos.Text.valid [hi] = true := by simp [Eremos.Text.valid, h.2]
    simp only [Eremos.Regex.toSmt, __smtx_typeof.eq_def (.re_range _ _), string_sort hl, string_sort hh]
    rfl
  | .append r s, h | .union r s, h | .inter r s, h => by
    simp [Eremos.Regex.toSmt, __smtx_typeof, regex_sort (and_valid h).1, regex_sort (and_valid h).2,
      native_ite, native_Teq]
  | .star r, h | .comp r, h => by
    simp [Eremos.Regex.toSmt, __smtx_typeof, regex_sort (r := r) h, native_ite, native_Teq]
  | .loop lo hi r, h => by
    simp [Eremos.Regex.toSmt, __smtx_typeof, regex_sort (r := r) h, native_ite,
      __smtx_typeof_re_loop, native_zleq]

/-- The value of an operator on literals has the sort of its result. -/
theorem folded_ok {f : TextOp} {ts : List SmtTerm} {vs : List Val} {v : Val} (hvs : ts.mapM literal? = some vs)
    (h : f.eval vs = some v) : v.IsPlain f.result ∧ List.Forall₂ Val.IsPlain vs f.params := by
  obtain ⟨hf, hp, hu⟩ := Eremos.TextOp.eval_spec h
  obtain ⟨w, hw, _, hr⟩ := Eremos.TextOp.eval_toSmt default hf (literals_plain default hvs) hp
  exact ⟨hu w hw ▸ hr, hp⟩

theorem textTerm_sort {f : TextOp} (hf : f.valid = true) {ts : List SmtTerm}
    (hs : sortsOf ts = f.params.map (·.toSmt)) :
    __smtx_typeof (textTerm f ts) = f.result.toSmt := by
  have key : ∀ {v}, (ts.mapM literal?).bind f.eval = some v → v.IsPlain f.result := by
    intro v h
    obtain ⟨vs, hvs, h⟩ := Option.bind_eq_some_iff.mp h
    exact (folded_ok hvs h).1
  unfold textTerm
  split
  · rename_i h
    have h := key h
    generalize f.result = T at h ⊢
    cases h with
    | text h => exact string_sort h
  · rename_i h
    have h := key h
    generalize f.result = T at h ⊢
    cases h
    rfl
  · rename_i h
    have h := key h
    generalize f.result = T at h ⊢
    cases h
    rfl
  · clear key
    cases f <;> simp only [TextOp.params, List.map_cons, List.map_nil, Eremos.Srt.toSmt] at hs <;>
      rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ts⟩⟩⟩⟩ <;>
      simp only [sortsOf, List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_true,
        and_false] at hs
    all_goals first
      | simp [TextOp.toSmt, TextOp.result, Eremos.Srt.toSmt, string_sort hf]
      | (simp [TextOp.toSmt, TextOp.result, Eremos.Srt.toSmt, __smtx_typeof, hs, native_ite, native_Teq,
          __smtx_typeof_seq_op_1_ret, __smtx_typeof_seq_op_2, __smtx_typeof_seq_op_2_ret,
          __smtx_typeof_seq_op_3, __smtx_typeof_str_substr, __smtx_typeof_str_indexof,
          __smtx_typeof_seq_diff]; done)
      | simp [TextOp.toSmt, TextOp.result, Eremos.Srt.toSmt, __smtx_typeof, hs, native_ite, native_Teq,
          regex_sort hf]
      | (simp only [TextOp.valid, Bool.and_eq_true] at hf
         simp [TextOp.toSmt, TextOp.result, Eremos.Srt.toSmt, __smtx_typeof, native_ite, native_Teq,
          regex_sort hf.1, regex_sort hf.2, __smtx_typeof_eq, __smtx_typeof_guard])

/-! ## The table -/

section
variable {M : SmtModel}

private theorem sorted_ok {F : Meaning} {Us : List SmtType} {f : List SmtTerm → Option SmtTerm}
    {T : SmtType}
    (he : ∀ {W ts t}, Near M W → (∀ a ∈ ts, typed a) → sortsOf ts = Us → f ts = some t →
      F M (ts.map (__smtx_model_eval W)) = some (__smtx_model_eval W t))
    (hs : ∀ {ts}, sortsOf ts = Us → ∃ t, f ts = some t ∧ __smtx_typeof t = T) :
    Builds M F (sortedTerms Us f) where
  eval hW hts ht := by
    unfold sortedTerms at ht
    split at ht <;> try contradiction
    rename_i h
    exact he hW hts h ht
  sort {ts ts' t} h ht := by
    unfold sortedTerms at ht ⊢
    split at ht <;> try contradiction
    rename_i h'
    obtain ⟨u, hu, hT⟩ := hs h'
    obtain ⟨u', hu', hT'⟩ := hs (h ▸ h')
    obtain rfl := Option.some.inj (hu.symm.trans ht)
    exact ⟨u', by rw [ite_eq_left h', hu'], hT'.trans hT.symm⟩

private theorem plain_ok {F : Meaning} {f : TextOp} (hf : f.valid = true)
    (he : ∀ W ts, ts.length = f.params.length →
      F M (ts.map (__smtx_model_eval W)) = some (__smtx_model_eval W (f.toSmt ts))) :
    Builds M F (plainTerm f) :=
  sorted_ok (T := f.result.toSmt)
    (fun {W ts _} _ _ hs ht => by
      obtain rfl := Option.some.inj ht
      rw [textTerm_eval]
      exact he W ts (by simpa [sortsOf] using congrArg List.length hs))
    (fun hs => ⟨_, rfl, textTerm_sort hf hs⟩)

private theorem one {ts : List SmtTerm} {T : SmtType} (h : sortsOf ts = [T]) :
    ∃ a, ts = [a] ∧ __smtx_typeof a = T := by
  exact Eremos.map_one h

private theorem two {ts : List SmtTerm} {T U : SmtType} (h : sortsOf ts = [T, U]) :
    ∃ a b, ts = [a, b] ∧ __smtx_typeof a = T ∧ __smtx_typeof b = U := Eremos.map_two h

private theorem three {ts : List SmtTerm} {T U V : SmtType} (h : sortsOf ts = [T, U, V]) :
    ∃ a b c, ts = [a, b, c] ∧ __smtx_typeof a = T ∧ __smtx_typeof b = U ∧ __smtx_typeof c = V :=
  Eremos.map_three h

private theorem opposite_eval (t : SmtTerm) (h : ∃ n, __smtx_model_eval W t = .Numeral n) :
    __smtx_model_eval W (oppositeTerm t) = __smtx_model_eval_uneg (__smtx_model_eval W t) := by
  obtain ⟨n, hn⟩ := h
  unfold oppositeTerm
  split
  · rfl
  · simp [__smtx_model_eval, hn, __smtx_model_eval_mult, __smtx_model_eval_uneg, native_zmult,
      native_zneg]

private theorem opposite_sort {t : SmtTerm} (h : __smtx_typeof t = .Int) :
    __smtx_typeof (oppositeTerm t) = .Int := by
  unfold oppositeTerm
  split
  · rfl
  · simp [__smtx_typeof, h, __smtx_typeof_arith_overload_op_2]

private theorem length_sort {a : SmtTerm} (h : __smtx_typeof a = text) :
    __smtx_typeof (textTerm .length [a]) = .Int :=
  textTerm_sort (f := .length) rfl (by simp [sortsOf, h, TextOp.params, Eremos.Srt.toSmt])

private theorem substr_sort {a i n : SmtTerm} (h : __smtx_typeof a = text)
    (hi : __smtx_typeof i = .Int) (hn : __smtx_typeof n = .Int) :
    __smtx_typeof (textTerm .substr [a, i, n]) = text :=
  textTerm_sort (f := .substr) rfl (by simp [sortsOf, h, hi, hn, TextOp.params, Eremos.Srt.toSmt])

private theorem text_eval {W : SmtModel} (hW : model_wf W) {a : SmtTerm} (ha : typed a)
    (h : __smtx_typeof a = text) : ∃ s : Text, s.valid = true ∧ __smtx_model_eval W a = textValue s :=
  Eremos.eq_text_of_typeof ((eval_type hW ha).trans h)

private theorem eq_sort {a b : SmtTerm} (ha : __smtx_typeof a = text) (hb : __smtx_typeof b = text) :
    __smtx_typeof (.eq a b) = .Bool := by
  simp [__smtx_typeof, ha, hb, __smtx_typeof_eq, __smtx_typeof_guard, native_ite, native_Teq]

private theorem append_text (s t : Text) :
    __smtx_model_eval_str_concat (textValue s) (textValue t) = textValue (s ++ t) := by
  simp only [textValue, __smtx_model_eval_str_concat, unpack_text, Eremos.elem_typeof_text,
    native_seq_concat, ← Eremos.chars_append, Eremos.pack_chars]

private theorem append_ok : Builds M (nary __smtx_model_eval_str_concat emptySeq) appendTerm where
  eval {W ts t} hW hts ht := by
    unfold appendTerm at ht
    split at ht <;> try contradiction
    rename_i hs
    have hp : ∀ a ∈ ts, ∃ s : Text, s.valid = true ∧ __smtx_model_eval W a = textValue s := fun a ha =>
      text_eval hW.wf (hts a ha) (by simpa using List.all_eq_true.mp hs _ (List.mem_map_of_mem ha))
    rcases ts with _ | ⟨a, _ | ⟨b, ts⟩⟩ <;> simp only [leftAssoc, reduceCtorEq, Option.some.injEq] at ht
    subst ht
    have go : ∀ (as : List SmtTerm) (a : SmtTerm),
        __smtx_model_eval W (as.foldl (fun a b => textTerm .append [a, b]) a) =
          (as.map (__smtx_model_eval W)).foldl __smtx_model_eval_str_concat (__smtx_model_eval W a) := by
      intro as
      induction as with
      | nil => intro a; rfl
      | cons b as ih =>
        intro a
        rw [List.foldl_cons, ih, textTerm_eval]
        rfl
    refine congrArg some (Eq.trans ?_ (go (b :: ts) a).symm)
    obtain ⟨s, hs, ha⟩ := hp a (by simp)
    simp only [List.map_cons, ha, Eremos.typeof_text hs]
    refine EremosWords.foldr_eq_foldl (P := fun v => ∃ s : Text, v = textValue s) ?_ ?_ ⟨s, rfl⟩
      ⟨[], rfl⟩ ?_ ((hp b (by simp)).imp fun _ => And.right) _ ?_
    · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨_, append_text s t⟩
    · rintro _ _ _ ⟨s, rfl⟩ ⟨t, rfl⟩ ⟨u, rfl⟩
      simp only [append_text, List.append_assoc]
    · rintro _ ⟨t, rfl⟩
      rw [append_text]
      exact (append_text (s ++ t) []).trans (by rw [List.append_nil])
    · intro v hv
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
      exact (hp c (by simp [hc])).imp fun _ => And.right
  sort {ts ts' t} hs ht := by
    unfold appendTerm at ht ⊢
    split at ht <;> try contradiction
    rename_i h
    rw [ite_eq_left h]
    have go : ∀ (as : List SmtTerm) (a : SmtTerm), (∀ b ∈ as, __smtx_typeof b = text) →
        __smtx_typeof a = text →
        __smtx_typeof (as.foldl (fun a b => textTerm .append [a, b]) a) = text := by
      intro as
      induction as with
      | nil => intro a _ h; exact h
      | cons b as ih =>
        intro a has ha
        exact ih _ (fun c hc => has c (by simp [hc])) (textTerm_sort (f := .append) rfl
          (by simp [sortsOf, ha, has b (by simp), TextOp.params, Eremos.Srt.toSmt]))
    have all : ∀ {us : List SmtTerm}, (sortsOf us).all (· = text) → ∀ a ∈ us, __smtx_typeof a = text :=
      fun h a ha => by simpa using List.all_eq_true.mp h _ (List.mem_map_of_mem ha)
    have h1 := all h
    have h2 := all (hs ▸ h)
    rcases ts with _ | ⟨a, _ | ⟨b, ts⟩⟩ <;> simp only [leftAssoc, reduceCtorEq, Option.some.injEq] at ht
    subst ht
    obtain ⟨a', _, rfl, _, hr⟩ := sortsOf_cons hs
    obtain ⟨b', ts', rfl, _, hr⟩ := sortsOf_cons hr
    exact ⟨_, rfl, (go (b' :: ts') a' (fun c hc => h2 c (List.mem_cons_of_mem _ hc)) (h2 _ (by simp))).trans
      (go (b :: ts) a (fun c hc => h1 c (List.mem_cons_of_mem _ hc)) (h1 _ (by simp))).symm⟩

private theorem minus_eval (a b : SmtValue) :
    __smtx_model_eval_plus a (__smtx_model_eval_uneg b) = __smtx_model_eval__ a b := by
  cases a <;> cases b <;> rfl

/-- An operator with an expression has the same value for all that match the same strings. -/
private theorem expression {W : SmtModel} {e : SmtTerm} {r : Regex} (h : regex? e = some r) :
    r.valid = true ∧ ∃ l m, __smtx_model_eval W e = .RegLan l ∧ __smtx_model_eval W r.toSmt = .RegLan m ∧
      Matches r l ∧ Matches r m := by
  obtain ⟨hv, l, hl, hr⟩ := regex?_ok W h
  obtain ⟨m, hm, hr'⟩ := Regex.eval_toSmt W hv
  exact ⟨hv, l, m, hl, hm, hr, hr'⟩

private theorem builders_ok : ∀ x ∈ builders,
    ∃ f, LogosTheories.operators.lookup x.1 = some f ∧ Builds M f x.2 := by
  simp only [builders, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨⟨_, rfl, append_ok⟩, ⟨_, rfl, plain_ok rfl ?_⟩, ⟨_, rfl, plain_ok rfl ?_⟩,
    ⟨_, rfl, sorted_ok (T := .Bool) ?leq ?leqSort⟩, ⟨_, rfl, sorted_ok (T := text) ?char ?charSort⟩,
    ⟨_, rfl, plain_ok rfl ?_⟩, ⟨_, rfl, sorted_ok (T := .Bool) ?pre ?preSort⟩,
    ⟨_, rfl, sorted_ok (T := .Bool) ?suf ?sufSort⟩, ⟨_, rfl, plain_ok rfl ?_⟩, ⟨_, rfl, plain_ok rfl ?_⟩,
    ⟨_, rfl, plain_ok rfl ?_⟩, ⟨_, rfl, plain_ok rfl ?_⟩, ⟨_, rfl, sorted_ok (T := .Bool) ?digit ?digitSort⟩,
    ⟨_, rfl, plain_ok rfl ?_⟩, ⟨_, rfl, plain_ok rfl ?_⟩, ⟨_, rfl, plain_ok rfl ?_⟩,
    ⟨_, rfl, plain_ok rfl ?_⟩, ⟨_, rfl, sorted_ok (T := .Bool) ?mem ?memSort⟩,
    ⟨_, rfl, sorted_ok (T := .Int) ?index ?indexSort⟩, ⟨_, rfl, sorted_ok (T := text) ?rep ?repSort⟩,
    ⟨_, rfl, sorted_ok (T := text) ?all ?allSort⟩⟩
  case leq =>
    intro W ts t _ _ hs ht
    obtain ⟨a, b, rfl, _, _⟩ := two hs
    obtain rfl := Option.some.inj ht
    simp only [__smtx_model_eval, textTerm_eval]
    rfl
  case leqSort =>
    intro ts hs
    obtain ⟨a, b, rfl, ha, hb⟩ := two hs
    have := textTerm_sort (f := .less) rfl (ts := [a, b])
      (by simp [sortsOf, ha, hb, TextOp.params, Eremos.Srt.toSmt])
    exact ⟨_, rfl, by simp only [__smtx_typeof.eq_def (.or _ _), eq_sort ha hb, this]; rfl⟩
  case char =>
    intro W ts t _ _ hs ht
    obtain ⟨a, b, rfl, _, _⟩ := two hs
    obtain rfl := Option.some.inj ht
    rw [textTerm_eval]
    rfl
  case charSort =>
    intro ts hs
    obtain ⟨a, b, rfl, ha, hb⟩ := two hs
    exact ⟨_, rfl, substr_sort ha hb rfl⟩
  case pre =>
    intro W ts t _ _ hs ht
    obtain ⟨a, b, rfl, _, _⟩ := two hs
    obtain rfl := Option.some.inj ht
    simp only [prefixTerm, __smtx_model_eval.eq_def _ (.eq _ _), textTerm_eval, TextOp.toSmt,
      __smtx_model_eval.eq_def _ (.str_substr _ _ _)]
    rfl
  case preSort =>
    intro ts hs
    obtain ⟨a, b, rfl, ha, hb⟩ := two hs
    exact ⟨_, rfl, eq_sort ha (substr_sort hb rfl (length_sort ha))⟩
  case suf =>
    intro W ts t hW hts hs ht
    obtain ⟨a, b, rfl, ha, _⟩ := two hs
    obtain rfl := Option.some.inj ht
    obtain ⟨s, _, hv⟩ := text_eval hW.wf (hts a (by simp)) ha
    simp only [suffixTerm, __smtx_model_eval.eq_def _ (.eq _ _), textTerm_eval, TextOp.toSmt,
      __smtx_model_eval.eq_def _ (.str_substr _ _ _), __smtx_model_eval.eq_def _ (.plus _ _)]
    rw [opposite_eval _ _ (by
      rw [textTerm_eval]
      simp only [TextOp.toSmt, __smtx_model_eval, hv]
      exact ⟨_, rfl⟩), textTerm_eval]
    simp only [TextOp.toSmt, __smtx_model_eval, minus_eval]
    rfl
  case sufSort =>
    intro ts hs
    obtain ⟨a, b, rfl, ha, hb⟩ := two hs
    refine ⟨_, rfl, eq_sort ha (substr_sort hb ?_ (length_sort ha))⟩
    simp only [__smtx_typeof.eq_def (.plus _ _), length_sort hb, opposite_sort (length_sort ha)]
    rfl
  case digit =>
    intro W ts t _ _ hs ht
    obtain ⟨a, rfl, _⟩ := one hs
    obtain rfl := Option.some.inj ht
    simp only [digitTerm, __smtx_model_eval, textTerm_eval]
    rfl
  case digitSort =>
    intro ts hs
    obtain ⟨a, rfl, ha⟩ := one hs
    have := textTerm_sort (f := .toCode) rfl (ts := [a])
      (by simp [sortsOf, ha, TextOp.params, Eremos.Srt.toSmt])
    exact ⟨_, rfl, by simp only [digitTerm, __smtx_typeof, this]; rfl⟩
  case mem =>
    intro W ts t hW hts hs ht
    obtain ⟨a, e, rfl, ha, _⟩ := two hs
    obtain rfl := Option.some.inj ht
    split
    · rename_i r hr
      obtain ⟨hv, l, m, hl, hm, h, h'⟩ := expression (W := W) hr
      obtain ⟨s, hs, hv⟩ := text_eval hW.wf (hts a (by simp)) ha
      rw [textTerm_eval]
      simp only [TextOp.toSmt, __smtx_model_eval, List.map_cons, List.map_nil, hv, hl, hm]
      refine congrArg some ?_
      simp only [textValue, __smtx_model_eval_str_in_re, unpack_text, Eremos.in_re_eq h hs,
        Eremos.in_re_eq h' hs]
    · rfl
  case memSort =>
    intro ts hs
    obtain ⟨a, e, rfl, ha, he⟩ := two hs
    refine ⟨_, rfl, ?_⟩
    split
    · rename_i r hr
      exact textTerm_sort (f := .member r) (regex?_ok default hr).1
        (by simp [sortsOf, ha, TextOp.params, Eremos.Srt.toSmt])
    · simp [__smtx_typeof, ha, he, native_ite, native_Teq]
  case index =>
    intro W ts t hW hts hs ht
    obtain ⟨a, e, i, rfl, ha, _, _⟩ := three hs
    obtain rfl := Option.some.inj ht
    split
    · rename_i r hr
      obtain ⟨hv, l, m, hl, hm, h, h'⟩ := expression (W := W) hr
      obtain ⟨s, hs, hv⟩ := text_eval hW.wf (hts a (by simp)) ha
      rw [textTerm_eval]
      simp only [TextOp.toSmt, __smtx_model_eval, List.map_cons, List.map_nil, hv, hl, hm]
      refine congrArg some ?_
      cases __smtx_model_eval W i <;> try rfl
      simp only [textValue, __smtx_model_eval_str_indexof_re, unpack_text, Eremos.indexof_re_eq h hs,
        Eremos.indexof_re_eq h' hs]
    · rfl
  case indexSort =>
    intro ts hs
    obtain ⟨a, e, i, rfl, ha, he, hi⟩ := three hs
    refine ⟨_, rfl, ?_⟩
    split
    · rename_i r hr
      exact textTerm_sort (f := .indexIn r) (regex?_ok default hr).1
        (by simp [sortsOf, ha, hi, TextOp.params, Eremos.Srt.toSmt])
    · simp [__smtx_typeof, ha, he, hi, native_ite, native_Teq]
  case rep =>
    intro W ts t hW hts hs ht
    obtain ⟨a, e, b, rfl, ha, _, hb⟩ := three hs
    obtain rfl := Option.some.inj ht
    split
    · rename_i r hr
      obtain ⟨hv, l, m, hl, hm, h, h'⟩ := expression (W := W) hr
      obtain ⟨s, hs, hv⟩ := text_eval hW.wf (hts a (by simp)) ha
      obtain ⟨u, _, hu⟩ := text_eval hW.wf (hts b (by simp)) hb
      rw [textTerm_eval]
      simp only [TextOp.toSmt, __smtx_model_eval, List.map_cons, List.map_nil, hv, hu, hl, hm]
      refine congrArg some ?_
      simp only [textValue, __smtx_model_eval_str_replace_re, unpack_text, Eremos.replace_re_eq h hs,
        Eremos.replace_re_eq h' hs]
    · rfl
  case repSort =>
    intro ts hs
    obtain ⟨a, e, b, rfl, ha, he, hb⟩ := three hs
    refine ⟨_, rfl, ?_⟩
    split
    · rename_i r hr
      exact textTerm_sort (f := .replaceIn r) (regex?_ok default hr).1
        (by simp [sortsOf, ha, hb, TextOp.params, Eremos.Srt.toSmt])
    · simp [__smtx_typeof, ha, he, hb, native_ite, native_Teq]
  case all =>
    intro W ts t hW hts hs ht
    obtain ⟨a, e, b, rfl, ha, _, hb⟩ := three hs
    obtain rfl := Option.some.inj ht
    split
    · rename_i r hr
      obtain ⟨hv, l, m, hl, hm, h, h'⟩ := expression (W := W) hr
      obtain ⟨s, hs, hv⟩ := text_eval hW.wf (hts a (by simp)) ha
      obtain ⟨u, _, hu⟩ := text_eval hW.wf (hts b (by simp)) hb
      rw [textTerm_eval]
      simp only [TextOp.toSmt, __smtx_model_eval, List.map_cons, List.map_nil, hv, hu, hl, hm]
      refine congrArg some ?_
      simp only [textValue, __smtx_model_eval_str_replace_re_all, unpack_text,
        Eremos.native_str_replace_re_all_eq h hs, Eremos.native_str_replace_re_all_eq h' hs]
    · rfl
  case allSort =>
    intro ts hs
    obtain ⟨a, e, b, rfl, ha, he, hb⟩ := three hs
    refine ⟨_, rfl, ?_⟩
    split
    · rename_i r hr
      exact textTerm_sort (f := .replaceAllIn r) (regex?_ok default hr).1
        (by simp [sortsOf, ha, hb, TextOp.params, Eremos.Srt.toSmt])
    · simp [__smtx_typeof, ha, he, hb, native_ite, native_Teq]
  all_goals
    intro W ts h
    rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ts⟩⟩⟩⟩ <;>
      first | (simp [TextOp.params] at h; done) | rfl

theorem builder_ok {x : String} {g : Builder} (h : builder x = some g) :
    ∃ f, LogosTheories.operators.lookup x = some f ∧ Builds M f g := by
  unfold builder at h
  split at h
  · exact LogosTheories.builder_agrees M h
  · obtain ⟨l, r, hl, _⟩ := List.lookup_eq_some_iff.mp h
    exact builders_ok (x, g) (by simp [hl])

/-! ## Whether two expressions are the same -/

theorem sameTerm_eval (a b : SmtTerm) : __smtx_model_eval W (sameTerm a b) =
    __smtx_model_eval_eq (__smtx_model_eval W a) (__smtx_model_eval W b) := by
  unfold sameTerm
  split
  · split
    · rename_i r s hr hs
      obtain ⟨_, l, l', hl, hl', h, h'⟩ := expression (W := W) hr
      obtain ⟨_, m, m', hm, hm', k, k'⟩ := expression (W := W) hs
      obtain ⟨c, hc, h1⟩ := h.eval_eq k
      obtain ⟨c', hc', h2⟩ := h'.eval_eq k'
      rw [hl, hm, hc]
      split
      · rename_i he
        rw [h1.mpr (he ▸ rfl)]
        rfl
      · simp only [__smtx_model_eval, hl', hm', hc']
        rw [Bool.eq_iff_iff.mpr (h2.trans h1.symm)]
    · rfl
  · rfl

theorem sameTerm_sort : Sorts2 sameTerm := by
  have key : ∀ {a b : SmtTerm}, __smtx_typeof a = .RegLan → __smtx_typeof b = .RegLan →
      __smtx_typeof (sameTerm a b) = .Bool := by
    intro a b ha hb
    have : ∀ {a b : SmtTerm}, __smtx_typeof a = .RegLan → __smtx_typeof b = .RegLan →
        __smtx_typeof (.eq a b) = .Bool := fun ha hb => by
      simp [__smtx_typeof, ha, hb, __smtx_typeof_eq, __smtx_typeof_guard, native_ite, native_Teq]
    unfold sameTerm
    rw [ite_eq_left ⟨ha, hb⟩]
    split
    · rename_i r s hr hs
      split
      · rfl
      · exact this (regex_sort (regex?_ok default hr).1) (regex_sort (regex?_ok default hs).1)
    · exact this ha hb
  intro a a' b b' ha hb
  by_cases h : __smtx_typeof a = .RegLan ∧ __smtx_typeof b = .RegLan
  · rw [key h.1 h.2, key (ha ▸ h.1) (hb ▸ h.2)]
  · unfold sameTerm
    rw [ite_eq_right h, ite_eq_right (ha ▸ hb ▸ h)]
    simp only [__smtx_typeof, ha, hb]

end

end Noesis.EremosTexts
