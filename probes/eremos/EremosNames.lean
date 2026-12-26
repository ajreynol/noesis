import EremosSorts

/-!
# The declarations that Eremos reads

After a declaration that both Noesis and Eremos read, the same names stand for the same things
(`declare_ok`, `declareSort_ok`, `addSort_ok`).
-/

namespace Noesis.EremosNames

set_option autoImplicit false

open Smtm SmtEval
open LogosTheories hiding Builder Related
open EremosLexer (ofSexp ofSexps ofSexps_eq)
open EremosNodes EremosSorts
open SmtLib.Syntax (SortExpr SortDef SortScope)
open Eremos (Srt Builder ReadM Global functionType)

/-- What Noesis knows about the name `x` of a term, and what Eremos does. -/
inductive SameName (x : String) : Option Item → Global → Prop
  | const (srt : Srt) : SameName x
      (some (.value ⟨.UConst (native_string_lit x) srt.toSmt, srt.toSmt, [], 1⟩)) (.const srt)
  | declared (params : List Srt) (srt : Srt) (h : params ≠ []) : SameName x
      (some (.value ⟨.UConst (native_string_lit x) (functionType params srt),
        functionType params srt, [], 1⟩)) (.declared params srt)
  /-- Noesis leaves out the names that `:named` gives, and refuses a text that uses one. -/
  | named (node : Nat) : SameName x none (.term node)

/-- Noesis's names, sorts and constants so far are those of Eremos's builder. -/
structure Agree (scope : SortScope) (n : Nat) (items : List (String × Item)) (b : Builder) :
    Prop where
  good : Good b
  sorts : SortNames scope n b
  names : ∀ x g, b.globals[x]? = some g → SameName x (items.lookup x) g
  /-- A text may declare a name such as `select`. So Eremos has to know every name that Noesis
  does, or it would read the operator of the theory. -/
  known : ∀ x, b.globals[x]? = none → items.lookup x = none
  theory : ∀ x, Eremos.Reader.isTheorySymbol x = true → b.globals[x]? = none
  checking : b.checking = none
  numerals : b.realNumerals = false
  nodes : ∀ (x : String) (i : Nat), b.globals[x]? = some (.term i) → i < b.nodes.size

/-! ## Constants and functions -/

theorem checkFresh_ok {x : String} {b b' : Builder} {u : Unit}
    (h : Eremos.Reader.checkFresh x b = .ok (u, b')) :
    b = b' ∧ Eremos.Reader.isTheorySymbol x = false ∧ b.globals[x]? = none := by
  unfold Eremos.Reader.checkFresh at h
  split at h
  · simp only [bind_ok, unsupported_ok, false_and, exists_false] at h
  split at h
  · simp only [bind_ok, malformed_ok, false_and, exists_false] at h
  rename_i ht
  simp only [bind_ok, get_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h
  split at h
  · simp only [malformed_ok] at h
  · rename_i hc
    refine ⟨(pure_ok.mp h).2, by simpa using ht, ?_⟩
    simpa [← Std.TreeMap.isSome_getElem?_eq_contains] using hc

/-- `ss'` are the sorts `ss` without the names of `scope`. -/
def ExpandsAll (scope : SortScope) (ss ss' : List SortExpr) : Prop :=
  SortExpr.expandAll scope ss = some ss' ∨ scope = [] ∧ ss' = ss

theorem sort_read {s : SortExpr} {T : SmtType} (h : sort s = some T) :
    LogosTheories.readSort s = some T := by
  simp only [sort, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨T', hT, h⟩ := h
  split at h
  · rw [hT, h]
  · contradiction

theorem readSorts_ok {scope : SortScope} {n : Nat} : ∀ {xs : List Sexp} {b b' : Builder}
    {ss ss' : List SortExpr} {Ts : List SmtType} {srts : List Srt}, SortNames scope n b →
    SmtLib.Syntax.sorts xs = some ss → ExpandsAll scope ss ss' → ss'.mapM sort = some Ts →
    (ofSexps xs).mapM Eremos.Reader.readSort b = .ok (srts, b') →
    Ts = srts.map (·.toSmt) ∧ b = b' := by
  intro xs
  induction xs with
  | nil =>
    intro b b' ss ss' Ts srts _ hs he hT h
    obtain rfl := Option.some.inj hs
    obtain rfl : ss' = [] := by
      rcases he with he | ⟨-, he⟩
      · exact (Option.some.inj he).symm
      · exact he
    obtain rfl := Option.some.inj hT
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    intro b b' ss ss' Ts srts hn hs he hT h
    simp only [SmtLib.Syntax.sorts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hs
    obtain ⟨s, hs1, ss1, hs2, rfl⟩ := hs
    obtain ⟨s', ss1', rfl, he1, he2⟩ : ∃ s' ss1', ss' = s' :: ss1' ∧ Expands scope s s' ∧
        ExpandsAll scope ss1 ss1' := by
      rcases he with he | ⟨hc, rfl⟩
      · simp only [SortExpr.expandAll, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at he
        obtain ⟨s', h1, ss1', h2, rfl⟩ := he
        exact ⟨s', ss1', rfl, .inl h1, .inl h2⟩
      · exact ⟨s, ss1, rfl, .inr ⟨hc, rfl⟩, .inr ⟨hc, rfl⟩⟩
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hT
    obtain ⟨T, hT1, Ts1, hT2, rfl⟩ := hT
    simp only [ofSexps, List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨srt, b1, h1, srts1, b2, h2, rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := readSort_ok x hn hs1 he1 (sort_read hT1) h1
    obtain ⟨rfl, rfl⟩ := ih hn hs2 he2 hT2 h2
    exact ⟨rfl, rfl⟩

/-- **A declared constant or function is the same for both.** -/
theorem declare_ok {scope : SortScope} {n k : Nat} {items : List (String × Item)} {b b' : Builder}
    {x : String} {xs : List Sexp} {y : Sexp} {ss ss' : List SortExpr} {s s' : SortExpr}
    {Ts : List SmtType} {T : SmtType} {c : Constant} {item : Item} {u : Unit}
    (hr : Agree scope n items b) (hxs : SmtLib.Syntax.sorts xs = some ss)
    (hes : ExpandsAll scope ss ss') (hTs : ss'.mapM sort = some Ts)
    (hy : SmtLib.Syntax.sort y = some s) (he : Expands scope s s') (hT : sort s' = some T)
    (hc : LogosTheories.declare EremosTheories.naming k x (Ts.foldr .FunType T) = some (c, item))
    (h : Eremos.Reader.declare x (ofSexps xs) (ofSexp y) b = .ok (u, b')) :
    Agree scope n ((x, item) :: items) b' ∧ b'.nodes = b.nodes := by
  simp only [Eremos.Reader.declare, bind_ok] at h
  obtain ⟨_, b1, hf, srts, b2, h1, srt, b3, h2, h⟩ := h
  obtain ⟨rfl, ht, hg⟩ := checkFresh_ok hf
  obtain ⟨rfl, rfl⟩ := readSorts_ok hr.sorts hxs hes hTs h1
  obtain ⟨rfl, rfl⟩ := readSort_ok y hr.sorts hy he (sort_read hT) h2
  obtain rfl := modify_ok.mp h
  have hty : (srts.map (·.toSmt)).foldr .FunType srt.toSmt = functionType srts srt := by
    rw [functionType, List.foldr_map]
  unfold LogosTheories.declare at hc
  rw [hty] at hc
  simp only at hc
  split at hc
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hc)
    refine ⟨⟨⟨hr.good.1, hr.good.2, hr.good.3, hr.good.4, hr.good.5⟩,
      ⟨hr.sorts.1, hr.sorts.2, hr.sorts.3⟩, ?_, ?_, ?_, hr.checking, hr.numerals, ?_⟩, rfl⟩
    · intro z g hz
      rw [List.lookup_cons]
      simp only [Std.TreeMap.getElem?_insert] at hz
      by_cases hzx : x = z
      · subst hzx
        simp only [Std.ReflCmp.compare_self, ite_true, Option.some.injEq] at hz
        simp only [beq_self_eq_true]
        subst hz
        cases srts with
        | nil => exact .const srt
        | cons p ps => exact .declared (p :: ps) srt (by simp)
      · rw [ite_eq_right (by simpa using hzx)] at hz
        have : (z == x) = false := by simpa using fun e => hzx e.symm
        rw [this]
        exact hr.names z g hz
    · intro z hz
      rw [List.lookup_cons]
      simp only [Std.TreeMap.getElem?_insert] at hz
      by_cases hzx : x = z
      · simp [hzx] at hz
      · rw [ite_eq_right (by simpa using hzx)] at hz
        have : (z == x) = false := by simpa using fun e => hzx e.symm
        rw [this]
        exact hr.known z hz
    · intro z hz
      simp only [Std.TreeMap.getElem?_insert]
      rw [ite_eq_right]
      · exact hr.theory z hz
      · simp only [Std.LawfulEqCmp.compare_eq_iff_eq]
        rintro rfl
        rw [ht] at hz
        contradiction
    · intro z i hz
      simp only [Std.TreeMap.getElem?_insert] at hz
      split at hz
      · cases srts <;> simp at hz
      · exact hr.nodes z i hz
  · contradiction

/-! ## Sorts -/

theorem checkFreshSort_ok {x : String} {b b' : Builder} {u : Unit}
    (h : Eremos.Reader.checkFreshSort x b = .ok (u, b')) :
    b = b' ∧ x ∉ theorySorts ∧ b.sortNames[x]? = none := by
  unfold Eremos.Reader.checkFreshSort at h
  split at h
  · simp only [bind_ok, malformed_ok, false_and, exists_false] at h
  rename_i ht
  simp only [bind_ok, get_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h
  split at h
  · simp only [malformed_ok] at h
  · rename_i hc
    refine ⟨(pure_ok.mp h).2, by simpa [theorySorts] using ht, ?_⟩
    simpa [← Std.TreeMap.isSome_getElem?_eq_contains] using hc

/-- A name for a sort is new for both, and then stands for the same. -/
theorem addSort_ok {scope : SortScope} {n : Nat} {items : List (String × Item)} {b b' : Builder}
    {x : String} {srt : Srt} {d : SortDef} {u : Unit} (hr : Agree scope n items b)
    (hd : SameSort (some d) (some srt)) (h : Eremos.Reader.addSort x srt b = .ok (u, b')) :
    Agree ((x, d) :: scope) n items b' ∧ b'.nodes = b.nodes ∧ b'.declaredSorts = b.declaredSorts := by
  simp only [Eremos.Reader.addSort, bind_ok] at h
  obtain ⟨_, b1, hf, h⟩ := h
  obtain ⟨rfl, ht, hg⟩ := checkFreshSort_ok hf
  obtain rfl := modify_ok.mp h
  refine ⟨⟨⟨hr.good.1, hr.good.2, hr.good.3, hr.good.4, hr.good.5⟩,
    ⟨hr.sorts.1, ?_, ?_⟩, hr.names, hr.known, hr.theory, hr.checking, hr.numerals,
    hr.nodes⟩, rfl, rfl⟩
  · intro z
    rw [List.lookup_cons]
    simp only [Std.TreeMap.getElem?_insert]
    by_cases hzx : x = z
    · subst hzx
      simpa using hd
    · rw [ite_eq_right (by simpa using hzx)]
      have : (z == x) = false := by simpa using fun e => hzx e.symm
      rw [this]
      exact hr.sorts.names z
  · intro z hz
    rw [List.lookup_cons]
    have : (z == x) = false := by
      simp only [beq_eq_false_iff_ne]
      rintro rfl
      exact ht hz
    rw [this]
    exact hr.sorts.theory z hz

/-- **A declared sort is the same for both.** -/
theorem declareSort_ok {scope : SortScope} {n : Nat} {items : List (String × Item)}
    {b b' : Builder} {x : String} {u : Unit} (hr : Agree scope n items b)
    (h : Eremos.Reader.declareSort x b = .ok (u, b')) :
    Agree ((x, .declared n) :: scope) (n + 1) items b' ∧ b'.nodes = b.nodes := by
  simp only [Eremos.Reader.declareSort, bind_ok, get_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, b1, h1, h⟩ := h
  obtain rfl := modify_ok.mp h
  rw [hr.sorts.count] at h1 ⊢
  obtain ⟨h2, h3, -⟩ := addSort_ok hr (.declared n) h1
  exact ⟨⟨⟨h2.good.1, h2.good.2, h2.good.3, h2.good.4, h2.good.5⟩,
    ⟨rfl, h2.sorts.2, h2.sorts.3⟩, h2.names, h2.known, h2.theory, h2.checking, h2.numerals,
    h2.nodes⟩, h3⟩

/-- **A defined sort is the same for both.** -/
theorem defineSort_ok {scope : SortScope} {n : Nat} {items : List (String × Item)}
    {b b' : Builder} {x : String} {y : Sexp} {s s' : SortExpr} {u : Unit}
    (hr : Agree scope n items b) (hy : SmtLib.Syntax.sort y = some s)
    (he : s.expand scope = some s')
    (h : (do Eremos.Reader.addSort x (← Eremos.Reader.readSort (ofSexp y)) : ReadM Unit) b =
      .ok (u, b')) :
    Agree ((x, .defined [] s') :: scope) n items b' ∧ b'.nodes = b.nodes := by
  simp only [bind_ok] at h
  obtain ⟨srt, b1, h1, h⟩ := h
  obtain ⟨-, rfl⟩ := form _ h1
  obtain ⟨h2, h3, -⟩ := addSort_ok hr
    (.defined s' srt (fun T hT => (readSort_ok y hr.sorts hy (.inl he) hT h1).1)
      (expands_plain hr.sorts hy (.inl he))) h
  exact ⟨h2, h3⟩

end Noesis.EremosNames
