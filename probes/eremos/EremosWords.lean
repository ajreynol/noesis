import ReaderOperators

/-!
# The bit-vector terms that Eremos reads

Eremos's reader writes the signed operators, `bvsub`, `repeat` and the rotations with a few basic
ones. `builders` and `indexedBuilder` have these terms, and we prove that they mean what
`Theories.lean` says.

The proofs go through Lean's `BitVec`: each bit-vector value of Logos is `word v` for some `v`.
-/

namespace Noesis.EremosWords

set_option autoImplicit false

open Smtm SmtEval LogosTheories

/-- Eremos has no other casts than that of a whole term. The other choices are not used. -/
@[reducible] def style : Style :=
  { negativeConstants := false, dropsUnits := false, castsInside := false }

attribute [local instance] style

/-! ## The terms -/

/-- The highest bit. -/
def signTerm (w : Nat) (a : SmtTerm) : SmtTerm :=
  .extract (.Numeral (w - 1 : Nat)) (.Numeral (w - 1 : Nat)) a

def negativeTerm (w : Nat) (a : SmtTerm) : SmtTerm := .eq (signTerm w a) (.Binary 1 1)

/-- `a` is negative and `b` is not, or the signs are equal and `a < b` without them. -/
def signedLtTerm (w : Nat) (a b : SmtTerm) : SmtTerm :=
  .or (.and (negativeTerm w a) (.eq (signTerm w b) (.Binary 1 0)))
    (.and (.eq (signTerm w a) (signTerm w b)) (.bvult a b))

def magnitudeTerm (w : Nat) (a : SmtTerm) : SmtTerm := .ite (negativeTerm w a) (.bvneg a) a

def shiftTerm (w : Nat) (a b : SmtTerm) : SmtTerm :=
  .ite (negativeTerm w a) (.bvnot (.bvlshr (.bvnot a) b)) (.bvlshr a b)

def divTerm (w : Nat) (a b : SmtTerm) : SmtTerm :=
  let q := .bvudiv (magnitudeTerm w a) (magnitudeTerm w b)
  .ite (.eq (negativeTerm w a) (negativeTerm w b)) q (.bvneg q)

def remTerm (w : Nat) (a b : SmtTerm) : SmtTerm :=
  let m := .bvurem (magnitudeTerm w a) (magnitudeTerm w b)
  .ite (negativeTerm w a) (.bvneg m) m

def modTerm (w : Nat) (a b : SmtTerm) : SmtTerm :=
  let m := .bvurem (magnitudeTerm w a) (magnitudeTerm w b)
  let s := negativeTerm w a
  .ite (.eq m (.Binary w 0)) m
    (.ite (.eq s (negativeTerm w b)) (.ite s (.bvneg m) m)
      (.ite s (.bvadd (.bvneg m) b) (.bvadd m b)))

/-- The number with a sign. -/
def signedTerm (w : Nat) (a : SmtTerm) : SmtTerm :=
  .ite (negativeTerm w a) (.plus (.ubv_to_int a) (.Numeral (-(2 ^ w : Nat)))) (.ubv_to_int a)

/-- `a`, `n + 1` times. -/
def repeatTerm (a : SmtTerm) : Nat → SmtTerm
  | 0 => a
  | n + 1 => .concat a (repeatTerm a n)

/-- The low `k` bits moved above the others. -/
def rotateTerm (w k : Nat) (a : SmtTerm) : SmtTerm :=
  if k = 0 then a else
    .concat (.extract (.Numeral (k - 1 : Nat)) (.Numeral 0) a)
      (.extract (.Numeral (w - 1 : Nat)) (.Numeral k) a)

def isWord : SmtType → Bool | .BitVec _ => true | _ => false

/-- An operator on a bit-vector of width `w`. -/
def wordTerm (f : Nat → SmtTerm → SmtTerm) : Builder := fun
  | [.BitVec w], [a] => if w = 0 then none else some (f w a)
  | _, _ => none

/-- An operator on two bit-vectors of width `w`. -/
def wordsTerm (f : Nat → SmtTerm → SmtTerm → SmtTerm) : Builder := fun
  | [.BitVec w, .BitVec v], [a, b] => if w = 0 ∨ w ≠ v then none else some (f w a b)
  | _, _ => none

/-- `(f (f a b) c)` for bit-vectors of one width. -/
def sameTerm (f : SmtTerm → SmtTerm → SmtTerm) : Builder := fun Ts ts =>
  match Ts with
  | .BitVec w :: _ => if Ts.all (· = .BitVec w) then leftAssoc f ts else none
  | _ => none

def concatTerm : Builder := fun Ts ts => if Ts.all isWord then leftAssoc .concat ts else none

def builders : List (String × Builder) := [
  ("concat", concatTerm),
  ("bvnot", unaryTerm .bvnot),
  ("bvneg", unaryTerm .bvneg),
  ("bvand", sameTerm .bvand),
  ("bvor", sameTerm .bvor),
  ("bvxor", sameTerm .bvxor),
  ("bvadd", sameTerm .bvadd),
  ("bvmul", sameTerm .bvmul),
  ("bvnand", binaryTerm fun a b => .bvnot (.bvand a b)),
  ("bvnor", binaryTerm fun a b => .bvnot (.bvor a b)),
  ("bvxnor", binaryTerm fun a b => .bvnot (.bvxor a b)),
  ("bvcomp", wordsTerm fun _ a b => .ite (.eq a b) (.Binary 1 1) (.Binary 1 0)),
  ("bvsub", binaryTerm fun a b => .bvadd a (.bvneg b)),
  ("bvudiv", binaryTerm .bvudiv),
  ("bvurem", binaryTerm .bvurem),
  ("bvsdiv", wordsTerm divTerm),
  ("bvsrem", wordsTerm remTerm),
  ("bvsmod", wordsTerm modTerm),
  ("bvshl", binaryTerm .bvshl),
  ("bvlshr", binaryTerm .bvlshr),
  ("bvashr", wordsTerm shiftTerm),
  ("bvult", binaryTerm .bvult),
  ("bvule", wordsTerm fun _ a b => .not (.bvult b a)),
  ("bvugt", binaryTerm fun a b => .bvult b a),
  ("bvuge", wordsTerm fun _ a b => .not (.bvult a b)),
  ("bvslt", wordsTerm signedLtTerm),
  ("bvsle", wordsTerm fun w a b => .not (signedLtTerm w b a)),
  ("bvsgt", wordsTerm fun w a b => signedLtTerm w b a),
  ("bvsge", wordsTerm fun w a b => .not (signedLtTerm w a b)),
  ("ubv_to_int", unaryTerm .ubv_to_int),
  ("sbv_to_int", wordTerm signedTerm)]

/-- The operators and constants `(_ x i ...)`. -/
def indexedBuilder (x : String) (indices : List String) : Option Builder :=
  match x, numerals indices with
  | "extract", some [i, j] => some (unaryTerm (.extract (.Numeral i) (.Numeral j)))
  | "zero_extend", some [i] => some (unaryTerm (.zero_extend (.Numeral i)))
  | "sign_extend", some [i] => some (unaryTerm (.sign_extend (.Numeral i)))
  | "repeat", some [i] =>
    if i < 1 then none else some (wordTerm fun _ a => repeatTerm a (i.toNat - 1))
  | "rotate_left", some [i] => some (wordTerm fun w => rotateTerm w ((w - i.toNat % w) % w))
  | "rotate_right", some [i] => some (wordTerm fun w => rotateTerm w (i.toNat % w))
  | "int_to_bv", some [i] => some (unaryTerm (.int_to_bv (.Numeral i)))
  | "int2bv", some [i] => some (unaryTerm (.int_to_bv (.Numeral i)))
  | x, _ => (bvConstant x indices).map fun (w, n) => constantTerm (.Binary w n)

/-- How often a term repeats its arguments. -/
def copies (x : String) (indices : List String) : Nat :=
  match x, numerals indices with
  | "repeat", some [i] => i.toNat
  | "rotate_left", _ | "rotate_right", _ => 2
  | "bvslt", _ | "bvsle", _ | "bvsgt", _ | "bvsge", _ | "bvashr", _ | "sbv_to_int", _ => 3
  | "bvsdiv", _ | "bvsrem", _ => 7
  | "bvsmod", _ => 21
  | _, _ => 1

/-! ## Bit-vector values -/

def word {w : Nat} (v : BitVec w) : SmtValue := .Binary w v.toNat

private theorem pow2 (w : Nat) : native_int_pow2 (w : Int) = (2 ^ w : Nat) := by
  simp [native_int_pow2, native_zexp_total, show ¬ (w : Int) < 0 by omega]

theorem word_of {v : SmtValue} {w : Nat} (h : __smtx_typeof_value v = .BitVec w) :
    ∃ x : BitVec w, v = word x := by
  obtain ⟨n, rfl⟩ := bitvec_value_canonical h
  have hr := bitvec_payload_range_of_canonical (bitvec_width_nonneg h) (bitvec_payload_canonical h)
  rw [show native_nat_to_int w = (w : Int) from rfl, pow2] at hr
  refine ⟨BitVec.ofNat w n.toNat, ?_⟩
  have hn : n.toNat < 2 ^ w := (Int.toNat_lt hr.1).mpr hr.2
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Int.toNat_of_nonneg hr.1]
  rfl

private theorem word_wrap (w : Nat) (i : Int) :
    SmtValue.Binary w (native_mod_total i (native_int_pow2 w)) = word (BitVec.ofInt w i) := by
  have : 0 ≤ i % (2 ^ w : Nat) := Int.emod_nonneg _ (by positivity)
  simp only [word, pow2, native_mod_total, BitVec.toNat_ofInt]
  rw [Int.toNat_of_nonneg this]

private theorem pred {n : Nat} (h : 0 < n) : ((n - 1 : Nat) : Int) = n - 1 := by omega

private theorem pred_succ {i : Int} (h : ¬ i < 1) : i.toNat - 1 + 1 = i.toNat := by omega

/-- Values are equal if their widths and their bits are. -/
private theorem word_ext {n m : Nat} {a : BitVec n} {b : BitVec m} (h : n = m)
    (hb : ∀ i, i < n → a.getLsbD i = b.getLsbD i) : word a = word b := by
  subst h
  exact congrArg word (BitVec.eq_of_getLsbD_eq hb)

section
variable {w : Nat} (a b : BitVec w)

/-- Logos gives the empty bit-vector separately. -/
private theorem word_guard (v : BitVec w) :
    SmtValue.Binary w (native_mod_total (native_ite (native_zeq w 0) 0 v.toInt)
      (native_int_pow2 w)) = word v := by
  rw [word_wrap]
  refine congrArg word ?_
  by_cases hw : w = 0
  · subst hw
    exact Subsingleton.elim _ _
  · simp [native_zeq, native_ite, hw]

private theorem and_word : __smtx_model_eval_bvand (word a) (word b) = word (a &&& b) := by
  rw [← word_guard (a &&& b)]
  simp only [__smtx_model_eval_bvand, word, native_binary_and, native_piand, Int.toNat_natCast,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem or_word : __smtx_model_eval_bvor (word a) (word b) = word (a ||| b) := by
  rw [← word_guard (a ||| b)]
  simp only [__smtx_model_eval_bvor, word, native_binary_or, impl_native_pior, Int.toNat_natCast,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem xor_word : __smtx_model_eval_bvxor (word a) (word b) = word (a ^^^ b) := by
  rw [← word_guard (a ^^^ b)]
  simp only [__smtx_model_eval_bvxor, word, native_binary_xor, impl_native_pixor, Int.toNat_natCast,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem add_word : __smtx_model_eval_bvadd (word a) (word b) = word (a + b) := by
  simp [__smtx_model_eval_bvadd, word, native_zplus, pow2, native_mod_total]

private theorem mul_word : __smtx_model_eval_bvmul (word a) (word b) = word (a * b) := by
  simp [__smtx_model_eval_bvmul, word, native_zmult, pow2, native_mod_total]

end

private theorem concat_word {n m : Nat} (a : BitVec n) (b : BitVec m) :
    __smtx_model_eval_concat (word a) (word b) = word (a ++ b) := by
  have h : ((a ++ b).toNat : Int) = a.toNat * (2 ^ m : Nat) + b.toNat := by
    rw [BitVec.toNat_append_eq_mul_add]
    push_cast
    rfl
  have hl : (a ++ b).toNat < 2 ^ (n + m) := (a ++ b).isLt
  simp only [__smtx_model_eval_concat, word, native_zplus, native_binary_concat, native_zmult, pow2]
  rw [← h, ← Nat.cast_add, pow2, native_mod_total, ← Int.natCast_emod, Nat.mod_eq_of_lt hl]

private theorem extract_word {w : Nat} (a : BitVec w) (l n : Nat) {h : Int}
    (hh : h = l + n - 1) :
    __smtx_model_eval_extract (.Numeral h) (.Numeral l) (word a) = word (a.extractLsb' l n) := by
  have hn : native_zplus (native_zplus h 1) (native_zneg l) = (n : Int) := by
    change h + 1 + -(l : Int) = n
    omega
  simp only [__smtx_model_eval_extract, word, hn, pow2, native_mod_total, native_binary_extract,
    native_div_total, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  push_cast
  rfl

/-! ## Operators with any number of arguments -/

/-- Nested to the left without a unit, or to the right with one. It is enough that `f` is
associative on the values that it is applied to. -/
theorem foldr_eq_foldl {α : Type} {f : α → α → α} {P : α → Prop}
    (closed : ∀ a b, P a → P b → P (f a b))
    (assoc : ∀ a b c, P a → P b → P c → f (f a b) c = f a (f b c)) {a u : α} (ha : P a) (hu : P u)
    (unit : ∀ b, P b → f (f a b) u = f a b) {b : α} (hb : P b) (as : List α) (has : ∀ c ∈ as, P c) :
    (a :: b :: as).foldr f u = (b :: as).foldl f a := by
  have hr : ∀ as : List α, (∀ c ∈ as, P c) → P (as.foldr f u) := by
    intro as
    induction as with
    | nil => intro _; exact hu
    | cons b as ih => intro h; exact closed _ _ (h b (by simp)) (ih fun c hc => h c (by simp [hc]))
  have hl : ∀ (as : List α) (a : α), P a → (∀ c ∈ as, P c) → P (as.foldl f a) := by
    intro as
    induction as with
    | nil => intro a ha _; exact ha
    | cons b as ih =>
      intro a ha h
      exact ih _ (closed _ _ ha (h b (by simp))) fun c hc => h c (by simp [hc])
  have out : ∀ (as : List α) (a b : α), P a → P b → (∀ c ∈ as, P c) →
      as.foldl f (f a b) = f a (as.foldl f b) := by
    intro as
    induction as with
    | nil => intros; rfl
    | cons c as ih =>
      intro a b ha hb h
      have hc := h c (by simp)
      rw [List.foldl_cons, assoc a b c ha hb hc,
        ih _ _ ha (closed _ _ hb hc) fun c hc => h c (by simp [hc])]
      rfl
  have go : ∀ (as : List α) (a : α), P a → (∀ c ∈ as, P c) →
      f a (as.foldr f u) = f (as.foldl f a) u := by
    intro as
    induction as with
    | nil => intros; rfl
    | cons b as ih =>
      intro a ha h
      have hb := h b (by simp)
      have h' : ∀ c ∈ as, P c := fun c hc => h c (by simp [hc])
      rw [List.foldr_cons, List.foldl_cons, ← assoc _ _ _ ha hb (hr as h'),
        ih _ (closed _ _ ha hb) h']
  rw [List.foldr_cons, go _ _ ha (by simpa using ⟨hb, has⟩), List.foldl_cons,
    out as a b ha hb has, unit _ (hl as b hb has)]

variable {M : SmtModel}

/-- The sort of an operator's term is a function of the sorts of its arguments. -/
macro "sorts" : tactic =>
  `(tactic| (try unfold Sorts1
             try unfold Sorts2
             intros
             simp only [__smtx_typeof, *]))

/-- `(f (f a b) c)`, where CPC writes `(f a (f b (f c unit)))`. The builder checks with `ok` that
the values satisfy `P`. -/
theorem joined {f : SmtValue → SmtValue → SmtValue} {g : SmtTerm → SmtTerm → SmtTerm}
    {unit : SmtType → SmtValue} {ok : List SmtType → Prop} [DecidablePred ok]
    (h : ∀ W a b, __smtx_model_eval W (g a b) = f (__smtx_model_eval W a) (__smtx_model_eval W b))
    (hg : Sorts2 g)
    (P : List SmtType → SmtValue → Prop)
    (values : ∀ Ts, ok Ts → ∀ v, __smtx_typeof_value v ∈ Ts → P Ts v)
    (units : ∀ Ts T, ok Ts → T ∈ Ts → P Ts (unit T))
    (closed : ∀ Ts a b, ok Ts → P Ts a → P Ts b → P Ts (f a b))
    (assoc : ∀ Ts a b c, ok Ts → P Ts a → P Ts b → P Ts c → f (f a b) c = f a (f b c))
    (one : ∀ Ts a b, ok Ts → P Ts a → P Ts b → f (f a b) (unit (__smtx_typeof_value a)) = f a b) :
    Builds M (nary f unit) (fun Ts ts => if ok Ts then leftAssoc g ts else none) where
  eval {W ts t} hW hts ht := by
    split at ht <;> try contradiction
    rename_i hok
    have := (Builds.left (M := M) h hg).eval hW hts ht
    have hv : ∀ a ∈ ts, P (sortsOf ts) (__smtx_model_eval W a) := fun a ha =>
      values _ hok _ (by rw [eval_type hW.wf (hts a ha)]; exact List.mem_map_of_mem ha)
    rcases ts with _ | ⟨a, _ | ⟨b, ts⟩⟩ <;> simp only [leftAssoc, reduceCtorEq] at ht
    refine Eq.trans ?_ this
    refine congrArg some (foldr_eq_foldl (closed _ · · hok) (assoc _ · · · hok) (hv a (by simp))
      (units _ _ hok ?_) (one _ _ · hok (hv a (by simp))) (hv b (by simp)) _ ?_)
    · rw [eval_type hW.wf (hts a (by simp))]
      simp
    · intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      exact hv d (by simp [hd])
  sort hs ht := by
    split at ht <;> try contradiction
    rename_i hok
    obtain ⟨t', ht', hT⟩ := (Builds.left (M := M) h hg).sort hs ht
    exact ⟨t', (ite_eq_left hok).trans ht', hT⟩

private theorem same {f : SmtValue → SmtValue → SmtValue} {g : SmtTerm → SmtTerm → SmtTerm}
    {n : Nat → Int} (op : ∀ w, BitVec w → BitVec w → BitVec w) (unit : ∀ w, BitVec w)
    (h : ∀ W a b, __smtx_model_eval W (g a b) = f (__smtx_model_eval W a) (__smtx_model_eval W b))
    (hg : Sorts2 g) (hop : ∀ w (a b : BitVec w), f (word a) (word b) = word (op w a b))
    (hn : ∀ w, n w = (unit w).toNat) (assoc : ∀ w a b c, op w (op w a b) c = op w a (op w b c))
    (one : ∀ w a, op w a (unit w) = a) : Builds M (nary f (bits n)) (sameTerm g) := by
  have hj : ∀ w, Builds M (nary f (bits n))
      (fun Ts ts => if Ts.all (· = .BitVec w) then leftAssoc g ts else none) := by
    intro w
    refine joined (P := fun _ v => ∃ x : BitVec w, v = word x) h hg ?_ ?_ ?_ ?_ ?_
    · intro Ts hok v hv
      exact word_of (by simpa using List.all_eq_true.mp hok _ hv)
    · intro Ts T hok hT
      obtain rfl : T = .BitVec w := by simpa using List.all_eq_true.mp hok _ hT
      exact ⟨unit w, by simp only [bits, word, hn]⟩
    · rintro _ _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨_, hop w x y⟩
    · rintro _ _ _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨z, rfl⟩
      simp only [hop, assoc]
    · rintro _ _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      have hT : __smtx_typeof_value (word x) = .BitVec w := by
        have hx : (x.toNat : Int) % (2 ^ w : Nat) = x.toNat := by
          rw [← Int.natCast_emod, Nat.mod_eq_of_lt x.isLt]
        simp only [__smtx_typeof_value, word, pow2, native_mod_total, hx]
        simp [native_ite, native_and, native_zleq, native_zeq, native_int_to_nat]
      have hu : bits n (.BitVec w) = word (unit w) := by simp only [bits, word, hn]
      rw [hT, hu, hop, hop, one]
  constructor
  · intro W ts t hW hts ht
    unfold sameTerm at ht
    split at ht <;> try contradiction
    exact (hj _).eval hW hts ht
  · intro ts ts' t hs ht
    unfold sameTerm at ht ⊢
    split at ht <;> try contradiction
    exact (hj _).sort hs ht

private theorem concat_ok : Builds M (nary __smtx_model_eval_concat fun _ => .Binary 0 0)
    concatTerm := by
  refine joined (P := fun _ v => ∃ w, ∃ x : BitVec w, v = word x) (fun _ _ _ => rfl) (by sorts)
    ?_ ?_ ?_ ?_ ?_
  · intro Ts hok v hv
    have := List.all_eq_true.mp hok _ hv
    unfold isWord at this
    split at this <;> try contradiction
    rename_i w hw
    exact ⟨w, word_of hw⟩
  · intro _ _ _ _
    exact ⟨0, 0, rfl⟩
  · rintro _ _ _ _ ⟨n, x, rfl⟩ ⟨m, y, rfl⟩
    exact ⟨_, _, concat_word x y⟩
  · rintro _ _ _ _ _ ⟨n, x, rfl⟩ ⟨m, y, rfl⟩ ⟨k, z, rfl⟩
    simp only [concat_word]
    simp only [word, BitVec.toNat_append_eq_mul_add]
    congr 1
    · push_cast; ring
    · push_cast; ring
  · rintro _ _ _ _ ⟨n, x, rfl⟩ ⟨m, y, rfl⟩
    rw [concat_word, show SmtValue.Binary 0 0 = word (0 : BitVec 0) from rfl, concat_word]
    simp [word]

/-! ## Operators on one or two bit-vectors of a known width -/

private theorem word_ok {f : SmtValue → SmtValue} {g : Nat → SmtTerm → SmtTerm}
    (h : ∀ W t w (a : BitVec w), 0 < w → __smtx_model_eval W t = word a →
      __smtx_model_eval W (g w t) = f (word a))
    (hg : ∀ w, Sorts1 (g w)) : Builds M (unary f) (wordTerm g) where
  eval {W ts t} hW hts ht := by
    unfold wordTerm at ht
    split at ht <;> try contradiction
    rename_i w a hT
    split at ht <;> try contradiction
    rename_i hw
    obtain rfl := Option.some.inj ht
    simp only [sortsOf, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hT
    obtain ⟨x, hx⟩ := word_of ((eval_type hW.wf (hts a (by simp))).trans hT)
    refine congrArg some ?_
    rw [h W a w x (Nat.pos_of_ne_zero hw) hx, hx]
  sort {ts ts' t} hs ht := by
    unfold wordTerm at ht ⊢
    split at ht <;> try contradiction
    rename_i w a hT
    split at ht <;> try contradiction
    rename_i hw
    obtain rfl := Option.some.inj ht
    obtain ⟨a', _, rfl, ha, hr⟩ := sortsOf_cons hs
    obtain rfl := sortsOf_nil hr
    rw [hT]
    exact ⟨_, ite_eq_right hw, (hg w _ _ ha).symm⟩

private theorem words_ok {f : SmtValue → SmtValue → SmtValue} {g : Nat → SmtTerm → SmtTerm → SmtTerm}
    (h : ∀ W t u w (a b : BitVec w), 0 < w → __smtx_model_eval W t = word a →
      __smtx_model_eval W u = word b → __smtx_model_eval W (g w t u) = f (word a) (word b))
    (hg : ∀ w, Sorts2 (g w)) : Builds M (binary f) (wordsTerm g) where
  eval {W ts t} hW hts ht := by
    unfold wordsTerm at ht
    split at ht <;> try contradiction
    rename_i w v a b hT
    split at ht <;> try contradiction
    rename_i hw
    obtain rfl := Option.some.inj ht
    obtain ⟨h0, hv⟩ := not_or.mp hw
    obtain rfl := not_not.mp hv
    simp only [sortsOf, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hT
    obtain ⟨x, hx⟩ := word_of ((eval_type hW.wf (hts a (by simp))).trans hT.1)
    obtain ⟨y, hy⟩ := word_of ((eval_type hW.wf (hts b (by simp))).trans hT.2)
    refine congrArg some ?_
    rw [h W a b w x y (Nat.pos_of_ne_zero h0) hx hy, hx, hy]
  sort {ts ts' t} hs ht := by
    unfold wordsTerm at ht ⊢
    split at ht <;> try contradiction
    rename_i w v a b hT
    split at ht <;> try contradiction
    rename_i hw
    obtain rfl := Option.some.inj ht
    obtain ⟨a', _, rfl, ha, hr⟩ := sortsOf_cons hs
    obtain ⟨b', _, rfl, hb, hr⟩ := sortsOf_cons hr
    obtain rfl := sortsOf_nil hr
    rw [hT]
    exact ⟨_, ite_eq_right hw, (hg w _ _ _ _ ha hb).symm⟩

/-- `bvult` may have more arguments in SMT-LIB, but not in Eremos. -/
private theorem two {f : SmtValue → SmtValue → SmtValue} {g : Builder} (h : Builds M (binary f) g)
    (h2 : ∀ {Ts ts t}, g Ts ts = some t → ts.length = 2) : Builds M (chain f) g where
  eval {W ts t} hW hts ht := by
    have hl := h2 ht
    rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, ts⟩⟩⟩ <;> simp at hl
    exact h.eval hW hts ht
  sort := h.sort

/-! ## Signs -/

section
variable {w : Nat} (a b : BitVec w)

private theorem size : __smtx_bv_sizeof_value (word a) = (w : Int) := rfl

/-- The index of the highest bit, as Logos computes it. -/
private theorem top {w : Nat} (hw : 0 < w) :
    __smtx_model_eval__ (.Numeral (w : Int)) (.Numeral 1) = .Numeral (w - 1 : Nat) := by
  refine congrArg SmtValue.Numeral ?_
  change (w : Int) + -1 = (w - 1 : Nat)
  omega

private theorem sign_eval (hw : 0 < w) : __smtx_model_eval_extract (.Numeral (w - 1 : Nat))
    (.Numeral (w - 1 : Nat)) (word a) = if a.msb then .Binary 1 1 else .Binary 1 0 := by
  rw [extract_word a (w - 1) 1 (by omega)]
  have hl := a.isLt
  have hp : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hd : (a.extractLsb' (w - 1) 1).toNat = if a.msb then 1 else 0 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.msb_eq_decide]
    split <;> rename_i h <;> simp only [decide_eq_true_eq] at h
    · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
    · rw [Nat.div_eq_of_lt (by omega)]
  simp only [word, hd]
  split <;> rfl

private theorem lt_word : __smtx_model_eval_bvult (word a) (word b) =
    .Boolean (decide (a.toNat < b.toNat)) := by
  simp [__smtx_model_eval_bvult, __smtx_model_eval_bvugt, word, native_zlt]

private theorem eq_word : __smtx_model_eval_eq (word a) (word b) =
    .Boolean (decide (a.toNat = b.toNat)) := by
  simp [__smtx_model_eval_eq, word, native_veq]

end

private theorem ite_eval (c : Bool) (a b : SmtValue) :
    __smtx_model_eval_ite (.Boolean c) a b = if c then a else b := by
  cases c <;> rfl

private theorem eq_binary (a : SmtValue) (w n : Int) :
    __smtx_model_eval_eq a (.Binary w n) = .Boolean (decide (a = .Binary w n)) := by
  cases a <;> rfl

private theorem eq_boolean (b c : Bool) :
    __smtx_model_eval_eq (.Boolean b) (.Boolean c) = .Boolean (b == c) := by
  cases b <;> cases c <;> rfl

/-- Compute with truth values and bits. -/
local macro "bits" : tactic =>
  `(tactic| simp [__smtx_model_eval_not, __smtx_model_eval_and, __smtx_model_eval_or, ite_eval,
      eq_binary, eq_boolean, native_not, native_and, native_or])

private theorem not_lt_eval (W : SmtModel) (t u : SmtTerm) (w : Nat) (a b : BitVec w)
    (ht : __smtx_model_eval W t = word a) (hu : __smtx_model_eval W u = word b) :
    __smtx_model_eval W (.not (.bvult u t)) = __smtx_model_eval_bvule (word a) (word b) := by
  simp only [__smtx_model_eval, ht, hu, __smtx_model_eval_bvule, __smtx_model_eval_bvuge]
  rw [show __smtx_model_eval_bvugt (word b) (word a) = __smtx_model_eval_bvult (word a) (word b)
    from rfl, lt_word, lt_word, eq_word]
  refine congrArg SmtValue.Boolean ?_
  rw [Bool.eq_iff_iff]
  simp [native_not, native_or]
  omega

private theorem signedLt_eval (W : SmtModel) (t u : SmtTerm) (w : Nat) (a b : BitVec w) (hw : 0 < w)
    (ht : __smtx_model_eval W t = word a) (hu : __smtx_model_eval W u = word b) :
    __smtx_model_eval W (signedLtTerm w t u) = __smtx_model_eval_bvslt (word a) (word b) := by
  simp only [signedLtTerm, negativeTerm, signTerm, __smtx_model_eval, ht, hu, sign_eval _ hw,
    __smtx_model_eval_bvslt, __smtx_model_eval_bvsgt, size, top hw]
  rw [show __smtx_model_eval_bvugt (word b) (word a) = __smtx_model_eval_bvult (word a) (word b)
    from rfl, lt_word]
  cases a.msb <;> cases b.msb <;> bits

private theorem signedLt_sort (w : Nat) : Sorts2 (signedLtTerm w) := by
  intro a a' b b' ha hb
  simp only [signedLtTerm, negativeTerm, signTerm, __smtx_typeof, ha, hb]

private theorem not_signedLt_eval (W : SmtModel) (t u : SmtTerm) (w : Nat) (a b : BitVec w)
    (hw : 0 < w) (ht : __smtx_model_eval W t = word a) (hu : __smtx_model_eval W u = word b) :
    __smtx_model_eval W (.not (signedLtTerm w u t)) =
      __smtx_model_eval_bvsle (word a) (word b) := by
  rw [show __smtx_model_eval W (.not (signedLtTerm w u t)) =
    __smtx_model_eval_not (__smtx_model_eval W (signedLtTerm w u t)) from rfl]
  simp only [signedLtTerm, negativeTerm, signTerm, __smtx_model_eval, ht, hu, sign_eval _ hw,
    __smtx_model_eval_bvsle, __smtx_model_eval_bvsge, __smtx_model_eval_bvsgt, size, top hw]
  rw [show __smtx_model_eval_bvugt (word b) (word a) = __smtx_model_eval_bvult (word a) (word b)
    from rfl, lt_word, lt_word, eq_word, BitVec.msb_eq_decide, BitVec.msb_eq_decide]
  by_cases h1 : 2 ^ (w - 1) ≤ a.toNat <;> by_cases h2 : 2 ^ (w - 1) ≤ b.toNat <;>
    simp only [h1, h2] <;> bits <;>
    first | omega | (rw [Bool.eq_iff_iff]; simp; omega)

private theorem shift_eval (W : SmtModel) (t u : SmtTerm) (w : Nat) (a b : BitVec w) (hw : 0 < w)
    (ht : __smtx_model_eval W t = word a) (hu : __smtx_model_eval W u = word b) :
    __smtx_model_eval W (shiftTerm w t u) = __smtx_model_eval_bvashr (word a) (word b) := by
  simp only [shiftTerm, negativeTerm, signTerm, __smtx_model_eval, ht, hu, sign_eval _ hw,
    __smtx_model_eval_bvashr, size, top hw]
  cases a.msb <;> bits

private theorem div_eval (W : SmtModel) (t u : SmtTerm) (w : Nat) (a b : BitVec w) (hw : 0 < w)
    (ht : __smtx_model_eval W t = word a) (hu : __smtx_model_eval W u = word b) :
    __smtx_model_eval W (divTerm w t u) = __smtx_model_eval_bvsdiv (word a) (word b) := by
  simp only [divTerm, magnitudeTerm, negativeTerm, signTerm, __smtx_model_eval, ht, hu,
    sign_eval _ hw, __smtx_model_eval_bvsdiv, size, top hw]
  cases a.msb <;> cases b.msb <;> bits

private theorem rem_eval (W : SmtModel) (t u : SmtTerm) (w : Nat) (a b : BitVec w) (hw : 0 < w)
    (ht : __smtx_model_eval W t = word a) (hu : __smtx_model_eval W u = word b) :
    __smtx_model_eval W (remTerm w t u) = __smtx_model_eval_bvsrem (word a) (word b) := by
  simp only [remTerm, magnitudeTerm, negativeTerm, signTerm, __smtx_model_eval, ht, hu,
    sign_eval _ hw, __smtx_model_eval_bvsrem, size, top hw]
  cases a.msb <;> cases b.msb <;> bits

private theorem mod_eval (W : SmtModel) (t u : SmtTerm) (w : Nat) (a b : BitVec w) (hw : 0 < w)
    (ht : __smtx_model_eval W t = word a) (hu : __smtx_model_eval W u = word b) :
    __smtx_model_eval W (modTerm w t u) = __smtx_model_eval_bvsmod (word a) (word b) := by
  simp only [modTerm, magnitudeTerm, negativeTerm, signTerm, __smtx_model_eval, ht, hu,
    sign_eval _ hw, __smtx_model_eval_bvsmod, size, top hw]
  cases a.msb <;> cases b.msb <;> bits

private theorem signed_eval (W : SmtModel) (t : SmtTerm) (w : Nat) (a : BitVec w) (hw : 0 < w)
    (ht : __smtx_model_eval W t = word a) :
    __smtx_model_eval W (signedTerm w t) = __smtx_model_eval_sbv_to_int (word a) := by
  have hl := a.isLt
  have hp : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hv : __smtx_model_eval_sbv_to_int (word a) =
      .Numeral (if a.msb then (a.toNat : Int) + -(2 ^ w : Nat) else (a.toNat : Int)) := by
    refine congrArg SmtValue.Numeral ?_
    change 2 * ((a.toNat : Int) % native_int_pow2 (w + -1)) + -(a.toNat : Int) =
      (if a.msb then (a.toNat : Int) + -(2 ^ w : Nat) else (a.toNat : Int) : Int)
    rw [show (w : Int) + -1 = (w - 1 : Nat) by omega, pow2, ← Int.natCast_emod,
      BitVec.msb_eq_decide]
    split <;> rename_i h <;> simp only [decide_eq_true_eq] at h
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  simp only [signedTerm, negativeTerm, signTerm, __smtx_model_eval, ht, sign_eval _ hw, hv]
  cases a.msb <;> bits <;> rfl

/-! ## Repeated and rotated bit-vectors -/

private theorem repeat_eval (W : SmtModel) (t : SmtTerm) {w : Nat} (a : BitVec w)
    (ht : __smtx_model_eval W t = word a) (n : Nat) :
    __smtx_model_eval W (repeatTerm t n) = __smtx_repeat_rec (n + 1) (word a) := by
  induction n with
  | zero =>
    change _ = __smtx_model_eval_concat (word a) (word (0 : BitVec 0))
    rw [concat_word, repeatTerm, ht]
    simp [word]
  | succ n ih =>
    change __smtx_model_eval_concat _ _ = __smtx_model_eval_concat _ _
    rw [ih, ht]

private theorem repeat_sort (n : Nat) : Sorts1 (repeatTerm · n) := by
  intro a a' h
  induction n with
  | zero => exact h
  | succ n ih => simp only [repeatTerm, __smtx_typeof, h, ih]

section
variable {w : Nat} (a : BitVec w)

private theorem rotate_bit (r i : Nat) :
    (a.rotateRight r).getLsbD i = (decide (i < w) && a.getLsbD ((i + r) % w)) := by
  rw [BitVec.getLsbD_rotateRight]
  by_cases hi : i < w
  · have hr : r % w < w := Nat.mod_lt _ (by omega)
    rw [← Nat.add_mod_mod i r w]
    generalize r % w = s at hr ⊢
    by_cases h : i < w - s
    · rw [Nat.mod_eq_of_lt (by omega)]
      simp [h, hi, Nat.add_comm]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [h, hi, decide_true, Bool.true_and, ite_false]
      congr 1
      omega
  · have : ¬ i < w - r % w := by omega
    simp [this, hi]

/-- Rotating by the same number of bits, up to multiples of the width. -/
private theorem rotate_congr {r s : Nat} (h : r % w = s % w) :
    a.rotateRight r = a.rotateRight s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [rotate_bit, rotate_bit, Nat.add_mod, h, ← Nat.add_mod]

private theorem rotate_zero : a.rotateRight 0 = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rotate_bit, Nat.add_zero, Nat.mod_eq_of_lt hi]
  simp [hi]

private theorem rotate_rotate (r s : Nat) :
    (a.rotateRight r).rotateRight s = a.rotateRight (s + r) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rotate_bit, rotate_bit, rotate_bit, Nat.mod_add_mod, Nat.add_assoc]
  simp [Nat.mod_lt (i + s) (Nat.zero_lt_of_lt hi)]

private theorem rotate_word {k : Nat} (hk : k ≤ w) {i j : Int} (hi : i = k - 1) (hj : j = w - 1) :
    __smtx_model_eval_concat (__smtx_model_eval_extract (.Numeral i) (.Numeral 0) (word a))
      (__smtx_model_eval_extract (.Numeral j) (.Numeral k) (word a)) =
        word (a.rotateRight k) := by
  have h0 := extract_word a 0 k (h := i) (by simp [hi])
  rw [Nat.cast_zero] at h0
  rw [h0, extract_word a k (w - k) (by omega), concat_word]
  refine word_ext (by omega) fun i hi => ?_
  rw [rotate_bit, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  by_cases h : i < w - k
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp [h, show i < w by omega, Nat.add_comm]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [h, show i < w by omega, show i - (w - k) < k by omega, decide_true, Bool.true_and,
      ite_false]
    congr 1
    omega

private theorem right_eval (hw : 0 < w) (n : Nat) :
    __smtx_rotate_right_rec n (word a) = word (a.rotateRight n) := by
  induction n generalizing a with
  | zero => rw [rotate_zero]; rfl
  | succ n ih =>
    have h := rotate_word a (k := 1) hw (i := 0) (j := (w : Int) + -1) (by simp) (by omega)
    change __smtx_rotate_right_rec n (__smtx_model_eval_concat
      (__smtx_model_eval_extract (.Numeral 0) (.Numeral 0) (word a))
      (__smtx_model_eval_extract (.Numeral ((w : Int) + -1)) (.Numeral 1) (word a))) = _
    rw [Nat.cast_one] at h
    rw [h, ih, rotate_rotate]

private theorem left_eval (hw : 0 < w) (n : Nat) :
    __smtx_rotate_left_rec n (word a) = word (a.rotateRight (n * (w - 1))) := by
  induction n generalizing a with
  | zero => rw [Nat.zero_mul, rotate_zero]; rfl
  | succ n ih =>
    have h := rotate_word a (k := w - 1) (by omega) (i := (w : Int) + -1 + -1)
      (j := (w : Int) + -1) (by omega) (by omega)
    rw [show ((w - 1 : Nat) : Int) = (w : Int) + -1 by omega] at h
    change __smtx_rotate_left_rec n (__smtx_model_eval_concat
      (__smtx_model_eval_extract (.Numeral ((w : Int) + -1 + -1)) (.Numeral 0) (word a))
      (__smtx_model_eval_extract (.Numeral ((w : Int) + -1)) (.Numeral ((w : Int) + -1))
        (word a))) = _
    rw [h, ih, rotate_rotate, Nat.succ_mul]

end

private theorem rotate_eval (W : SmtModel) (t : SmtTerm) {w k : Nat} (a : BitVec w) (hk : k < w)
    (ht : __smtx_model_eval W t = word a) :
    __smtx_model_eval W (rotateTerm w k t) = word (a.rotateRight k) := by
  unfold rotateTerm
  split
  · rename_i h
    rw [h, rotate_zero, ht]
  · simp only [__smtx_model_eval, ht]
    exact rotate_word a hk.le (pred (by omega)) (pred (by omega))

private theorem rotate_sort (w k : Nat) : Sorts1 (rotateTerm w k) := by
  intro a a' h
  unfold rotateTerm
  split
  · exact h
  · simp only [__smtx_typeof, h]

/-- `n` rotations by one bit to the left are one to the right. -/
private theorem left_right {w : Nat} (hw : 0 < w) (n : Nat) :
    ((w - n % w) % w) % w = (n * (w - 1)) % w := by
  have hn : n % w < w := Nat.mod_lt _ hw
  have h : (n * (w - 1)) % w = ((n % w) * (w - 1)) % w := (Nat.mod_mul_mod _ _ _).symm
  rw [h, Nat.mod_mod]
  generalize n % w = r at hn
  rcases r with _ | r
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m, w = r + m + 1 := ⟨w - r - 1, by omega⟩
    rw [show (r + 1) * (r + m + 1 - 1) = (r + m + 1 - (r + 1)) + (r + m + 1) * r by
      rw [show r + m + 1 - 1 = r + m by omega, show r + m + 1 - (r + 1) = m by omega]; ring,
      Nat.add_mul_mod_self_left]

/-! ## The tables -/

theorem builders_ok (M : SmtModel) : ∀ x ∈ builders,
    ∃ f, LogosTheories.operators.lookup x.1 = some f ∧ Builds M f x.2 := by
  simp only [builders, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨⟨_, rfl, concat_ok⟩,
    ⟨_, rfl, Builds.unary (fun _ _ => rfl) (by sorts)⟩,
    ⟨_, rfl, Builds.unary (fun _ _ => rfl) (by sorts)⟩,
    ⟨_, rfl, same (fun _ => (· &&& ·)) (fun w => BitVec.allOnes w) (fun _ _ _ => rfl) (by sorts)
      (fun _ => and_word) (fun w => ?_) (fun _ => BitVec.and_assoc)
      fun _ _ => BitVec.and_allOnes⟩,
    ⟨_, rfl, same (fun _ => (· ||| ·)) (fun _ => 0) (fun _ _ _ => rfl) (by sorts)
      (fun _ => or_word) (fun _ => by simp) (fun _ => BitVec.or_assoc) fun _ _ => BitVec.or_zero⟩,
    ⟨_, rfl, same (fun _ => (· ^^^ ·)) (fun _ => 0) (fun _ _ _ => rfl) (by sorts)
      (fun _ => xor_word) (fun _ => by simp) (fun _ => BitVec.xor_assoc)
      fun _ _ => BitVec.xor_zero⟩,
    ⟨_, rfl, same (fun _ => (· + ·)) (fun _ => 0) (fun _ _ _ => rfl) (by sorts)
      (fun _ => add_word) (fun _ => by simp) (fun _ => BitVec.add_assoc)
      fun _ => BitVec.add_zero⟩,
    ⟨_, rfl, same (fun _ => (· * ·)) (fun _ => 1) (fun _ _ _ => rfl) (by sorts)
      (fun _ => mul_word) (fun _ => by simp) (fun _ => BitVec.mul_assoc)
      fun _ => BitVec.mul_one⟩,
    ⟨_, rfl, Builds.binary (fun _ _ _ => rfl) (by sorts)⟩,
    ⟨_, rfl, Builds.binary (fun _ _ _ => rfl) (by sorts)⟩,
    ⟨_, rfl, Builds.binary (fun _ _ _ => rfl) (by sorts)⟩,
    ⟨_, rfl, words_ok (fun _ _ _ _ _ _ _ ht hu => by rw [← ht, ← hu]; rfl) fun _ => by sorts⟩,
    ⟨_, rfl, Builds.binary (fun _ _ _ => rfl) (by sorts)⟩,
    ⟨_, rfl, Builds.binary (fun _ _ _ => rfl) (by sorts)⟩,
    ⟨_, rfl, Builds.binary (fun _ _ _ => rfl) (by sorts)⟩,
    ⟨_, rfl, words_ok div_eval fun _ _ _ _ _ ha hb => by
      simp only [divTerm, magnitudeTerm, negativeTerm, signTerm, __smtx_typeof, ha, hb]⟩,
    ⟨_, rfl, words_ok rem_eval fun _ _ _ _ _ ha hb => by
      simp only [remTerm, magnitudeTerm, negativeTerm, signTerm, __smtx_typeof, ha, hb]⟩,
    ⟨_, rfl, words_ok mod_eval fun _ _ _ _ _ ha hb => by
      simp only [modTerm, magnitudeTerm, negativeTerm, signTerm, __smtx_typeof, ha, hb]⟩,
    ⟨_, rfl, Builds.binary (fun _ _ _ => rfl) (by sorts)⟩,
    ⟨_, rfl, Builds.binary (fun _ _ _ => rfl) (by sorts)⟩,
    ⟨_, rfl, words_ok shift_eval fun _ _ _ _ _ ha hb => by
      simp only [shiftTerm, negativeTerm, signTerm, __smtx_typeof, ha, hb]⟩,
    ⟨_, rfl, two (Builds.binary (fun _ _ _ => rfl) (by sorts)) ?_⟩,
    ⟨_, rfl, words_ok (fun W t u w a b _ => not_lt_eval W t u w a b) fun _ => by sorts⟩,
    ⟨_, rfl, Builds.binary (fun _ _ _ => rfl) (by sorts)⟩,
    ⟨_, rfl, words_ok (fun W t u w a b _ ht hu => not_lt_eval W u t w b a hu ht)
      fun _ => by sorts⟩,
    ⟨_, rfl, words_ok signedLt_eval signedLt_sort⟩,
    ⟨_, rfl, words_ok not_signedLt_eval fun w a a' b b' ha hb => by
      simp only [__smtx_typeof, signedLt_sort w _ _ _ _ hb ha]⟩,
    ⟨_, rfl, words_ok (fun W t u w a b hw ht hu => signedLt_eval W u t w b a hw hu ht)
      fun w a a' b b' ha hb => signedLt_sort w _ _ _ _ hb ha⟩,
    ⟨_, rfl, words_ok (fun W t u w a b hw ht hu => not_signedLt_eval W u t w b a hw hu ht)
      fun w a a' b b' ha hb => by simp only [__smtx_typeof, signedLt_sort w _ _ _ _ ha hb]⟩,
    ⟨_, rfl, Builds.unary (fun _ _ => rfl) (by sorts)⟩,
    ⟨_, rfl, word_ok signed_eval fun _ _ _ h => by
      simp only [signedTerm, negativeTerm, signTerm, __smtx_typeof, h]⟩⟩
  · have := Nat.one_le_two_pow (n := w)
    rw [BitVec.toNat_allOnes]
    push_cast [Nat.cast_sub this]
    rfl
  · intro Ts ts t h
    unfold binaryTerm at h
    split at h <;> first | rfl | contradiction

theorem indexed_ok (M : SmtModel) {f x : String} {is : List String} {g : Builder}
    (hx : SmtLib.symbolName f = some x) (h : indexedBuilder x is = some g) :
    ∃ m, indexed f is = some m ∧ Builds M m g := by
  simp only [indexed, hx, Option.bind_eq_bind, Option.bind_some]
  unfold indexedBuilder at h
  generalize numerals is = ns at h ⊢
  split at h
  case h_4 i =>
    split at h <;> try contradiction
    rename_i hi
    obtain rfl := Option.some.inj h
    refine ⟨_, rfl, word_ok (fun W t w a _ ht => ?_) fun _ => repeat_sort _⟩
    rw [repeat_eval W t a ht, pred_succ hi]
    rfl
  case h_5 i =>
    obtain rfl := Option.some.inj h
    refine ⟨_, rfl, word_ok (fun W t w a hw ht => ?_) fun _ => rotate_sort _ _⟩
    rw [rotate_eval W t a (Nat.mod_lt _ hw) ht]
    refine Eq.trans ?_ (left_eval a hw i.toNat).symm
    rw [rotate_congr a (left_right hw _)]
  case h_6 i =>
    obtain rfl := Option.some.inj h
    refine ⟨_, rfl, word_ok (fun W t w a hw ht => ?_) fun _ => rotate_sort _ _⟩
    rw [rotate_eval W t a (Nat.mod_lt _ hw) ht]
    refine Eq.trans ?_ (right_eval a hw i.toNat).symm
    rw [rotate_congr a (Nat.mod_mod _ _)]
  case h_9 =>
    obtain ⟨⟨w, n⟩, hn, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨LogosTheories.constant (.Binary w n), ?_, Builds.constant fun _ => rfl⟩
    split <;> simp_all [bvConstant, charConstant] <;> split at hn <;> contradiction
  all_goals
    obtain rfl := Option.some.inj h
    exact ⟨_, rfl, Builds.unary (fun _ _ => rfl) (by sorts)⟩

end Noesis.EremosWords
