import EremosPatterns
import EremosDatatypes
import EremosSyntax
import EremosLiterals

/-!
# What Noesis and Eremos make of the parts of a term

If both read the parts of a term and get the same, then they get the same for a name, for an
operator or a function with arguments, for the names that a `let` or a quantifier binds, and for
constants.
-/

namespace Noesis.EremosNodes

set_option autoImplicit false

open Smtm SmtEval
open Eremos (Node Op Srt Builder ReadM Global Item Locals)
open Eremos.Reader (Task start run)
open SmtLib (symbolName numeralValue literalValue)
open SmtLib.Syntax (SortScope SortedVar Expr)
open EremosNames (Top Within SameName ofDatatype ProperNames)
open EremosLexer (atomOf ofSexp ofSexps ofSexps_eq)
open EremosSorts (atomOf_symbol atomOf_numeral ofSexp_reserved)
open ReaderSyntax
open EremosSyntax
open DatatypeSyntax (castTerm_self datatype_builds)
open LogosTheories (Read Scope build)

attribute [local instance] EremosWords.style

/-! ## Terms that both read -/

/-- The nodes `js` are the terms `rs`. -/
theorem shows_all {b : Builder} : ∀ {js : List Nat} {rs : List Read}, List.Forall₂ (Shows b) (js.map .term) rs →
    ∃ xs, Are b js xs ∧ sorts xs = rs.map (·.sort) ∧ terms xs = rs.map (·.term)
  | [], _, .nil => ⟨[], .nil, rfl, rfl⟩
  | _ :: _, _, .cons (.term (s := s) hi hs) h =>
    let ⟨xs, hj, h1, h2⟩ := shows_all h
    ⟨(s, _) :: xs, .cons hi hj, by simpa [sorts, hs] using h1, by simpa [terms] using h2⟩

theorem shows_valid {b : Builder} {is : List Item} {rs : List Read} (hb : Good b) (h : List.Forall₂ (Shows b) is rs) :
    ∀ i ∈ is, Valid b i := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h.valid hb
    · exact ih i hi

/-- What an operator builds from terms with sorts. -/
theorem build_item {g : LogosTheories.Builder} {rs : List Read} {c : Nat} {j : Item} {r : Read} {b : Builder}
    (hg : ∀ M, ∃ m, LogosTheories.Builds M m g) (h : build g rs c = some r) (hb : Good b)
    (hrs : ∀ a ∈ rs, __smtx_typeof a.term = a.sort)
    (hi : ∀ t, g (rs.map (·.sort)) (rs.map (·.term)) = some t → IsItem b j t) : Shows b j r := by
  obtain ⟨m, hg⟩ := hg default
  simp only [build, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨u, hu, h⟩ := h
  replace hi := hi u hu
  split at h <;> try contradiction
  rename_i hsample
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨u', hu', h⟩ := h
  split at h <;> try contradiction
  obtain rfl := Option.some.inj h
  have hsorts : rs.map (·.sort) = LogosTheories.sortsOf (rs.map (·.term)) := by
    rw [LogosTheories.sortsOf, List.map_map]
    exact List.map_congr_left fun a ha => (hrs a ha).symm
  rw [hsorts] at hu hu' hsample
  obtain ⟨v, hv, hT⟩ := hg.sort hsample.symm hu
  rw [hu'] at hv
  obtain rfl := Option.some.inj hv
  cases j with
  | regex e => exact .regex hi (hT.trans (EremosTexts.regex?_sort hi))
  | term i =>
    obtain ⟨s, hi⟩ := hi
    have := hb.typeof hi.sort
    rw [hi.term] at this
    exact .term hi (hT.trans this)

theorem build_shows {g : LogosTheories.Builder} {rs : List Read} {c i : Nat} {r : Read}
    {b : Builder} {s : Srt} {t : SmtTerm}
    (hg : ∀ M, ∃ m, LogosTheories.Builds M m g) (h : build g rs c = some r) (hb : Good b)
    (hrs : ∀ a ∈ rs, __smtx_typeof a.term = a.sort) (hi : Is b i (s, t))
    (ht : ∀ t', g (rs.map (·.sort)) (rs.map (·.term)) = some t' → t' = t) : Shows b (.term i) r :=
  build_item hg h hb hrs fun t' h' => ⟨s, ht t' h' ▸ hi⟩

/-- What an operator of a datatype builds. -/
theorem datatype_shows {d : Eremos.Datatype} {o : SmtLib.DatatypeOp} {op : Op} (hd : SameTerm d o op)
    {b b1 : Builder} {js : List Nat} {xs : List Val} {rs : List Read} {c i : Nat} {name : String} {r : Read}
    (hb : Good b) (hj : Are b js xs) (hs : sorts xs = rs.map (·.sort)) (ht : terms xs = rs.map (·.term))
    (hrs : ∀ a ∈ rs, __smtx_typeof a.term = a.sort) (hr : build (ofDatatype d o) rs c = some r)
    (h : Eremos.Reader.mk op js name b = .ok (i, b1)) : After b b1 ∧ Shows b1 (.term i) r := by
  obtain ⟨s, h1, h2, h3⟩ := mk_are hb hj h
  refine ⟨h2, build_shows (datatype_builds _ _) hr h2.good hrs h3 fun t' h4 => ?_⟩
  rw [← hs, ← ht] at h4
  exact hd h1 h4

theorem builder_builds {x : String} {g : LogosTheories.Builder} (h : EremosTerms.builder x = some g)
    (M : SmtModel) :
    ∃ m, LogosTheories.Builds M m g :=
  let ⟨m, _, h⟩ := LogosTheories.Dialect.builder_agrees h M
  ⟨m, h⟩

/-- A file cannot declare a name that is a term by itself, and no operator has the name of a tester. -/
theorem builder_symbol {x : String} {g : LogosTheories.Builder} (h : EremosTerms.builder x = some g) :
    (Eremos.Reader.isTheorySymbol x = true ∨ (Eremos.Reader.textConstant? x).isSome ∨ g [] [] = none) ∧
      x.startsWith "is-" = false := by
  have mem {bs : List (String × LogosTheories.Builder)} (h : bs.lookup x = some g) : (x, g) ∈ bs := by
    obtain ⟨l, r, hl, -⟩ := List.lookup_eq_some_iff.mp h
    rw [hl]; simp
  unfold EremosTerms.builder EremosTexts.builder at h
  rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
  · split at h
    · rename_i hx
      have all : (LogosTheories.builders.all fun p => !EremosTexts.expressions.contains p.1 ||
          ((Eremos.Reader.textConstant? p.1).isSome || (p.2 [] []).isNone) && !p.1.startsWith "is-") = true := by
        decide +kernel
      have := List.all_eq_true.mp all _ (mem h)
      rw [hx, Bool.not_true, Bool.false_or] at this
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Option.isNone_iff_eq_none] at this
      exact ⟨.inr this.1, this.2⟩
    · have all : (EremosTexts.builders.all fun p => (p.2 [] []).isNone && !p.1.startsWith "is-") = true := by
        decide +kernel
      have := List.all_eq_true.mp all _ (mem h)
      simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at this
      exact ⟨.inr (.inr this.1), this.2⟩
  · have all : ((EremosTerms.builders ++ EremosWords.builders).all fun p =>
        (Eremos.Reader.isTheorySymbol p.1 || (p.2 [] []).isNone) && !p.1.startsWith "is-") = true := by
      decide +kernel
    have := List.all_eq_true.mp all _ (mem h)
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Option.isNone_iff_eq_none] at this
    exact ⟨this.1.imp id .inr, this.2⟩

variable {real : Bool} {scope : SortScope} {n : Nat} {top : Top} {items : List (String × LogosTheories.Item)}

/-- **A name that both read stands for the same term.** -/
theorem symbol_shows {sc : Scope} {l : Locals} {b b' : Builder} {x : String} {j : Item} {r : Read}
    (ha : Within real scope n top items b) (hs : InScope items sc l b) (hx : Name x)
    (h : Stands b l x j b') (hr : (match sc.items.lookup x with
      | some (.value r) | some (.term r) => some r
      | some (.constructor value ..) => value
      | some (.function ..) => none
      | none => do build (← EremosTerms.builder x) []) = some r) : Goes real scope n top items b b' ∧
          Shows b' j r := by
  have hg := (stands_goes ha (hs.held ha.good) h).1
  refine ⟨hg, ?_⟩
  -- A name from `:named` is not one of the theories.
  have unnamed (h : (b.globals[x]?).isSome) (hc : Eremos.Reader.textConstant? x = none) (hr : (do build (← EremosTerms.builder x) []) = some r) : False := by
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨g, hg, hr⟩ := hr
    rcases (builder_symbol hg).1 with h1 | h1 | h1
    · simp [ha.theory x h1] at h
    · simp [hc] at h1
    · simp [build, h1] at hr
  cases h with
  | bound h =>
    obtain ⟨r', hr' | hr', h⟩ := hs.bound x j h <;> rw [hr'] at hr <;> obtain rfl :=
      Option.some.inj hr <;> exact h
  | const hl h hm =>
    rw [hs.free x hl] at hr
    have := ha.names x _ h
    generalize items.lookup x = o at hr this
    cases this
    obtain rfl := Option.some.inj hr
    obtain ⟨s, h1, h2⟩ := mk0 ha.good hm
    obtain rfl := Option.some.inj h1
    exact .term h2.2 rfl
  | term hl h =>
    rw [hs.free x hl] at hr
    have := ha.names x _ h
    generalize items.lookup x = o at hr this
    cases this with
    | term h =>
      obtain rfl := Option.some.inj hr
      obtain ⟨s, h, hs⟩ := h
      exact .term h hs
    | named _ hc => exact (unnamed (by simp [h]) hc hr).elim
  | expression hl h =>
    rw [hs.free x hl] at hr
    have := ha.names x _ h
    generalize items.lookup x = o at hr this
    cases this with
    | regex h hs =>
      obtain rfl := Option.some.inj hr
      exact .regex h hs
    | namedRegex hc => exact (unnamed (by simp [h]) hc hr).elim
  | constructor hl h hm =>
    rw [hs.free x hl] at hr
    have := ha.names x _ h
    generalize items.lookup x = o at hr this
    cases this
    exact (datatype_shows (same_construct _ _) ha.good .nil rfl rfl (by simp) hr hm).2
  | @bool i v b' hl h hv hm =>
    rw [hs.free x hl, ha.known x hx h] at hr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨g, hg', hr⟩ := hr
    obtain ⟨s, h1, h2, h3⟩ := mk0 ha.good hm
    refine build_shows (builder_builds hg') hr h2.good (by simp) h3 ?_
    subst hv
    cases v <;> cases hg' <;> intro t' ht <;> cases ht <;> rfl
  | regex hl h ht =>
    rw [hs.free x hl, ha.known x hx h] at hr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨g, hg, hr⟩ := hr
    exact constant_shows ht hg hr

/-- A constructor without fields is the same term under its other name. -/
theorem constructorItem_value {g : SmtLib.DatatypeOp → LogosTheories.Builder} {c : Nat}
    {binders : List LogosTheories.Variable} {r : Read}
    (h : (LogosTheories.constructorItem g 0 c).applyTo binders [] = some r) :
    build (g (.constructor c)) [] = some r := by
  unfold LogosTheories.constructorItem at h
  rw [ite_eq_left rfl] at h
  cases hb : build (g (.constructor c)) [] with
  | some r' => rw [hb] at h; exact h
  | none =>
    rw [hb] at h
    exact hb.symm.trans h

/-- **`(as x S)` stands for the term that `x` stands for,** where both read it. -/
theorem ascribed_shows {sc : Scope} {l : Locals} {b b' : Builder} {f x : String} {s : SmtLib.Syntax.SortExpr}
    {j : Item} {r : Read} (ha : Within real scope n top items b) (hs : InScope items sc l b)
    (hf : symbolName f = some x) (hx : Name x) (h : Stands b l x j b')
    (hr : LogosTheories.read sc (.qualified f s []) = some r) :
    Goes real scope n top items b b' ∧ Shows b' j r := by
  simp only [LogosTheories.read, LogosTheories.readAll, hf, Option.bind_eq_bind, Option.bind_some] at hr
  refine symbol_shows ha hs hx h ?_
  have other (hl : sc.items.lookup x = none ∨
      ∃ r, sc.items.lookup x = some (.value r) ∨ sc.items.lookup x = some (.term r)) :
      (match sc.items.lookup x with
        | some (.value r) | some (.term r) => some r
        | some (.constructor value ..) => value
        | some (.function ..) => none
        | none => do build (← EremosTerms.builder x) []) = some r := by
    rcases hl with hl | ⟨r', hl | hl⟩ <;> rw [hl] at hr ⊢ <;>
      obtain ⟨r1, h2, h3⟩ := Option.bind_eq_some_iff.mp hr
    · contradiction
    all_goals
      split at h3 <;> try contradiction
      obtain rfl := Option.some.inj h3
      exact h2
  cases h with
  | bound h =>
    obtain ⟨r, hr, -⟩ := hs.bound x j h
    exact other (.inr ⟨r, hr⟩)
  | const hl h | term hl h | expression hl h =>
    refine other ?_
    rw [hs.free x hl]
    have := ha.names x _ h
    generalize items.lookup x = o at this
    cases this <;> simp
  | bool hl h | regex hl h =>
    refine other (.inl ?_)
    rw [hs.free x hl]
    exact ha.known x hx h
  | @constructor d c i b' hl h hm =>
    have := ha.names x _ h
    rw [hs.free x hl] at hr ⊢
    generalize items.lookup x = o at hr this
    cases this
    obtain ⟨i, h1, h2⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨name, h3, h4⟩ := Option.bind_eq_some_iff.mp h1
    cases s <;> simp only [SmtLib.declaredQualified, hf, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq, reduceCtorEq] at h3
    subst h3
    rw [hs.unbound fun h => name_ascribed h rfl] at h4
    obtain ⟨d', c', k', h5, rfl⟩ := ha.ascribed x _ _ hx h4
    cases h.symm.trans h5
    exact constructorItem_value h2

/-- A declared function, applied to terms that have the sorts of its parameters. -/
theorem applyAll_exact {srt : Srt} : ∀ {params : List Srt} {rs : List Read} {f r : Read},
    rs.map (·.sort) = params.map (·.toSmt) → f.sort = Eremos.functionType params srt →
      LogosTheories.applyAll f rs = some r →
    r.term = (rs.map (·.term)).foldl .Apply f.term ∧ r.sort = srt.toSmt := by
  intro params
  induction params with
  | nil =>
    intro rs f r h hf ha
    obtain rfl : rs = [] := by simpa using h
    obtain rfl := Option.some.inj ha
    exact ⟨rfl, hf⟩
  | cons p params ih =>
    intro rs f r h hf ha
    rcases rs with _ | ⟨a, rs⟩
    · simp at h
    simp only [List.map_cons, List.cons.injEq] at h
    have hf : f.sort = .FunType p.toSmt (Eremos.functionType params srt) := hf
    simp only [LogosTheories.applyAll, hf] at ha
    split at ha
    · obtain ⟨h1, h2⟩ := ih h.2 rfl ha
      refine ⟨?_, h2⟩
      rw [h1, h.1, castTerm_self]
      rfl
    · contradiction

/-- With few terms, `distinct` is read alike everywhere. -/
theorem build_distinct {rs : List Read} {c least : Nat} (h : rs.length < least) (h' : rs.length < 10) :
    build (EremosTerms.distinctTerm least) rs c =
      build EremosTerms.differentTerm rs c := by
  have : ∀ ts, EremosTerms.distinctTerm least (rs.map (·.sort)) ts =
      EremosTerms.differentTerm (rs.map (·.sort)) ts := by
    intro ts
    rw [EremosTerms.distinctTerm, ite_eq_right]
    simp only [List.length_map]
    omega
  simp only [build, this]

/-- An operator is the same outside of quantifiers, except for a `distinct` of many terms. -/
theorem inner_builder {sc : Scope} {s : String} {rs : List Read} {c : Nat} {r : Read}
    {g : LogosTheories.Builder} (hg : sc.builder s = some g) (hr : build g rs c = some r)
    (hd : ¬(s = "distinct" ∧ 10 ≤ rs.length ∧ sc.binders.length = 0)) :
    ∃ g', EremosTerms.builder s = some g' ∧ build g' rs c = some r := by
  unfold LogosTheories.Scope.builder at hg
  split at hg
  · rename_i he
    replace hg : EremosTerms.outerBuilder s = some g := hg
    unfold EremosTerms.outerBuilder at hg
    split at hg
    · rename_i hs
      obtain rfl := Option.some.inj hg
      have : rs.length < 10 := by
        have : sc.binders.length = 0 := by simpa using he
        exact Nat.lt_of_not_le fun h => hd ⟨hs, h, this⟩
      exact ⟨_, by rw [hs]; rfl, (build_distinct this this).symm.trans hr⟩
    · exact ⟨g, hg, hr⟩
  · exact ⟨g, hg, hr⟩

theorem scope_operator {sc : Scope} {s : String} {g : LogosTheories.Builder}
    (hg : sc.builder s = some g) : ∃ g', EremosTerms.builder s = some g' := by
  unfold LogosTheories.Scope.builder at hg
  split at hg
  · replace hg : EremosTerms.outerBuilder s = some g := hg
    unfold EremosTerms.outerBuilder at hg
    split at hg
    · rename_i hs
      exact ⟨_, by rw [hs]; rfl⟩
    · exact ⟨g, hg⟩
  · exact ⟨g, hg⟩

/-- **A function or an operator that both read makes the same term.** `b0` is the builder before the
arguments. -/
theorem applies_shows {b0 b : Builder} {s : String} {d k c : Nat} {task : Task} {tasks : List Task}
    {is done : List Item}
    {R : Item × Builder} {rs : List Read} {r : Read} {sc : Scope}
      (hw : Bodies real n top) (ha0 : Within real scope n top items b0) (h0 : Adds b0 b)
    (ha : Within real scope n top items b) (hname : Name s) (ht : Applies b0 s d k task) (hd : sc.binders.length = d)
    (hk : is.length = k)
       (hv : List.Forall₂ (Shows b) is rs)
    (hr : (match items.lookup s with
      | some i => i.applyTo sc.binders rs
      | none => do build (← sc.builder s) rs c) = some r)
    (h : run (task :: tasks) (is.reverse ++ done) b = .ok R) :
    ∃ i b1, run tasks (i :: done) b1 = .ok R ∧ Goes real scope n top items b b1 ∧ Shows b1 i r := by
  have htake : ((is.reverse ++ done).take k).reverse = is := by
    rw [List.take_left' (by simpa using hk), List.reverse_reverse]
  have hdrop : (is.reverse ++ done).drop k = done := List.drop_left' (by simpa using hk)
  have hty : ∀ a ∈ rs, __smtx_typeof a.term = a.sort := by
    intro a ha'
    obtain ⟨i, -, hi⟩ : ∃ i ∈ is, Shows b i a := by
      clear hr hk htake hdrop h
      induction hv with
      | nil => cases ha'
      | cons h _ ih =>
        rcases List.mem_cons.mp ha' with rfl | ha'
        · exact ⟨_, by simp, h⟩
        · obtain ⟨i, hi, h⟩ := ih ha'
          exact ⟨i, by simp [hi], h⟩
    exact hi.typed ha.good
  have node {d : Eremos.Datatype} {o : SmtLib.DatatypeOp} {op : Op} {name : String} (hd : SameTerm d o op)
      (hr : (if rs.length = k then build (ofDatatype d o) rs (LogosTheories.copies o rs) else none) = some r)
      (h : run (.node op name k :: tasks) (is.reverse ++ done) b = .ok R) :
      ∃ i b1, run tasks (i :: done) b1 = .ok R ∧ Goes real scope n top items b b1 ∧ Shows b1 i r := by
    obtain ⟨js', i, b1, hj', h1, h2⟩ := run_node h
    clear h
    rw [htake] at hj'
    rw [hdrop] at h2
    subst hj'
    split at hr <;> try contradiction
    obtain ⟨xs, hj, hs, hts⟩ := shows_all hv
    obtain ⟨h3, h4⟩ := datatype_shows hd ha.good hj hs hts hty hr h1
    exact ⟨_, b1, h2, h3.goes ha, h4⟩
  -- An operator with an expression among its arguments.
  have text {g : LogosTheories.Builder} {i : Item} {b1 : Builder} (hf : TextAgrees s g)
      (hg : ∀ M, ∃ m, LogosTheories.Builds M m g) (hr : build g rs c = some r)
      (h1 : Eremos.Reader.applyTextOperator s is b = .ok (i, b1)) (h : run tasks (i :: done) b1 = .ok R) :
      ∃ i b1, run tasks (i :: done) b1 = .ok R ∧ Goes real scope n top items b b1 ∧ Shows b1 i r := by
    have h2 := (text_after ha.good (shows_valid ha.good hv) h1).1
    exact ⟨i, b1, h, h2.goes ha, build_item hg hr h2.good hty (hf ha.good hv h1)⟩
  cases ht with
  | call hg hn =>
    subst hn
    obtain ⟨h1, h2⟩ := Within.function ha0 h0 hg
    obtain ⟨i, b1, h3, h4, -, h5⟩ := call_goes hw ha h1 h2 (by simpa using hk)
      (shows_valid ha.good hv) h
    obtain ⟨m, F, h6⟩ : ∃ m F, items.lookup s = some (.function m F) := by
      generalize items.lookup s = o at h1
      cases h1
      exact ⟨_, _, rfl⟩
    rw [h6] at hr
    unfold LogosTheories.Item.applyTo at hr
    dsimp only at hr
    split at hr <;> try contradiction
    exact ⟨i, b1, h3.rest h, h4, h5 m F _ rs r h6 hd hv hr⟩
  | constructor hg =>
    have := ha0.names s _ hg
    generalize items.lookup s = o at hr this
    cases this
    exact node (same_construct _ _) hr h
  | selector hg hn =>
    subst hn
    have := ha0.names s _ hg
    generalize items.lookup s = o at hr this
    cases this
    exact node (same_select _ _ _) hr h
  | tester hg ht =>
    rw [ha0.known s hname hg] at hr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨g, hg, -⟩ := hr
    obtain ⟨g, hg⟩ := scope_operator hg
    rw [(builder_symbol hg).2] at ht
    contradiction
  | @declared params result hg hn =>
    subst hn
    have := ha0.names s _ hg
    generalize items.lookup s = o at hr this
    cases this
    obtain ⟨js', i, b1, hj', h1, h⟩ := run_node h
    rw [htake] at hj'
    subst hj'
    obtain ⟨xs, hj, hs, hts⟩ := shows_all hv
    rw [hdrop] at h
    obtain ⟨srt, h2, h3, h4⟩ := mk_are ha.good hj h1
    simp only [Op.sort, Option.ite_none_right_eq_some, Option.some.injEq] at h2
    obtain ⟨⟨-, h5⟩, rfl⟩ := h2
    obtain ⟨h6, h7⟩ := applyAll_exact (srt := result) (params := params)
      (by rw [← hs, ← h5]; simp [sorts]) rfl hr
    refine ⟨_, b1, h, h3.goes ha, .term ?_ h7⟩
    rw [h6, ← hts]
    exact h4
  | text hg ht =>
    rw [ha0.known s hname hg] at hr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨g, hg', hr⟩ := hr
    obtain ⟨g, hg', hr⟩ := inner_builder hg' hr (by
      rintro ⟨rfl, -⟩
      exact absurd ht (by decide))
    obtain ⟨i, b1, h1, h⟩ := run_text h
    rw [htake] at h1
    rw [hdrop] at h
    exact text (text_agrees ht hg') (builder_builds hg') hr h1 h
  | distinct hg hs' hn hd0 =>
    subst hs'
    rw [ha0.known _ hname hg] at hr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨g, hg', hr⟩ := hr
    obtain rfl : EremosTerms.distinctTerm 10 = g := by
      have : sc.binders.isEmpty = true := by simpa using hd.trans hd0
      rw [LogosTheories.Scope.builder, ite_eq_left this] at hg'
      exact Option.some.inj hg'
    obtain ⟨js', i, b1, hj', h1, h⟩ := run_distinct h
    rw [htake] at hj'
    subst hj'
    obtain ⟨xs, hj, hs, hts⟩ := shows_all hv
    rw [hdrop] at h
    obtain ⟨srt, t, h2, h3, h4⟩ := mkAllDistinct_ok (least := 10) ha.good hj (by
      have : js'.length = k := by simpa using hk
      omega) (by decide) h1
    refine ⟨_, b1, h, h3.goes ha, build_shows (fun M => ?_) hr h3.good hty h4 fun t' ht' => ?_⟩
    · obtain ⟨m, -, h⟩ := LogosTheories.Scope.builder_agrees hg' M
      exact ⟨m, h⟩
    · rw [← hs, ← hts, h2] at ht'
      exact (Option.some.inj ht').symm
  | @operator x least greatest hg ho hn hmany =>
    rw [ha0.known s hname hg] at hr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨g, hg', hr⟩ := hr
    obtain ⟨g, hg', hr⟩ := inner_builder hg' hr (by
      rw [← hv.length_eq, hk, hd]
      exact hmany)
    obtain rfl : x = s := by simpa using List.find?_some ho
    rcases run_operator h with ⟨js', i, b1, hj', h1, h⟩ | ⟨-, i, b1, h1, h⟩
    · rw [htake] at hj'
      subst hj'
      obtain ⟨xs, hj, hs, hts⟩ := shows_all hv
      rw [hdrop] at h
      obtain ⟨srt, t, h2, h3, h4⟩ := operator_fits ho hg' ha.good hj (by
        have : js'.length = k := by simpa using hk
        rwa [this]) h1
      refine ⟨_, b1, h, h3.goes ha, build_shows (builder_builds hg') hr h3.good hty h4 fun t' ht' =>
        h2 t' ?_⟩
      rw [hs, hts]
      exact ht'
    · rw [htake] at h1
      rw [hdrop] at h
      refine text ?_ (builder_builds hg') hr h1 h
      rcases table_text ho h1 with rfl | rfl <;> cases hg'
      · exact same_agrees
      · exact different_agrees

/-- Where Noesis reads `x` and Eremos does too, it is the same term. -/
def ReadsSame (real : Bool) (scope : SortScope) (n : Nat) (top : Top) (items : List (String × LogosTheories.Item))
    (x : Sexp) : Prop :=
  ∀ {sc : Scope} {l : Locals} {b : Builder} {tasks : List Task} {done : List Item}
    {R : Item × Builder} {r : Read},
    Within real scope n top items b → InScope items sc l b → Means real scope sc x r →
      run (.read (ofSexp x) l :: tasks) done b = .ok R →
    ∃ j b1, run tasks (j :: done) b1 = .ok R ∧ Goes real scope n top items b b1 ∧ Shows b1 j r

/-! ## Lists of terms -/

theorem reads_shown {l : Locals} {sc : Scope} {tasks : List Task} {R : Item × Builder} :
    ∀ {xs : List Sexp} {rs : List Read} {b : Builder} {done : List Item},
      (∀ x ∈ xs, ReadsSame real scope n top items x) →
    Within real scope n top items b → InScope items sc l b → List.Forall₂ (Means real scope sc) xs rs →
    run ((xs.map ofSexp).map (.read · l) ++ tasks) done b = .ok R →
    ∃ (is : List Item) (b1 : Builder), run tasks (is.reverse ++ done) b1 = .ok R ∧
      Goes real scope n top items b b1 ∧
      List.Forall₂ (Shows b1) is rs
  | [], _, b, done, _, ha, _, .nil, h => ⟨[], b, h, ⟨ha, .refl b⟩, .nil⟩
  | x :: xs, _, b, done, hx, ha, hs, .cons hr hrs, h => by
    obtain ⟨j, b1, h, hg, hj⟩ := hx x (by simp) ha hs hr h
    obtain ⟨is, b2, h, hg2, hi⟩ := reads_shown (fun y hy => hx y (by simp [hy])) hg.1
      (hs.adds ha.good hg.2) hrs h
    exact ⟨j :: is, b2, by simpa using h, hg.trans hg2, .cons (hj.after hg.1.good hg2.2) hi⟩

/-! ## Constants -/

/-- A constant has the sort of its node. -/
theorem literal_shows {b : Builder} {i : Nat} {s : Srt} {t : SmtTerm} (hb : Good b)
    (hi : Is b i (s, t)) :
    Shows b (.term i) ⟨t, __smtx_typeof t, [], 1⟩ := by
  refine .term hi ?_
  have := hb.typeof hi.sort
  rwa [hi.term] at this

theorem mkText_ok {t : Eremos.Text} {b b' : Builder} {i : Nat} (hb : Good b)
    (h : Eremos.Reader.mkText t b = .ok (i, b')) :
    ∃ s, Gives b b' i (s, .String t) := by
  unfold Eremos.Reader.mkText at h
  split at h
  · obtain ⟨s, -, h⟩ := mk0 hb h
    exact ⟨s, h⟩
  · obtain ⟨_, _, h, -⟩ := bind_ok.mp h
    exact (malformed_ok.mp h).elim

theorem numeral_none {a : String} {t : Eremos.Sexp} (h : atomOf a.toList = t)
    (ht : ∀ n, t ≠ .numeral n) :
    numeralValue a = none := by
  cases hn : numeralValue a with
  | none => rfl
  | some n => exact absurd (h.symm.trans (atomOf_numeral hn)) (ht n)

theorem symbol_none {a : String} {t : Eremos.Sexp} (h : atomOf a.toList = t)
    (h1 : ∀ s, t ≠ .symbol s)
    (h2 : ∀ s, t ≠ .reserved s) : symbolName a = none := by
  cases hn : symbolName a with
  | none => rfl
  | some n => rcases atomOf_symbol hn with h' | ⟨h', -⟩
              · exact absurd (h.symm.trans h') (h1 n)
              · exact absurd (h.symm.trans h') (h2 n)

theorem literal_atom {a : String} {v : SmtLib.Literal} (h : literalValue a = some v) :
    atomOf a.toList = .other a ∨ ∃ s, atomOf a.toList = .string s := by
  cases v with
  | decimal d p => exact .inl (decimal_ok h).2.2
  | bits w n => exact .inl (bits_ok h).2
  | string cs =>
    obtain ⟨inner, h, -⟩ := string_atom h
    exact .inr ⟨_, h⟩

/-! ## The bindings of a `let` -/

/-- The bindings of a `let` are terms that Noesis reads, with names that both read. -/
theorem means_let {sc : Scope} : ∀ {ys : List Sexp} {bs : List (String × Eremos.Sexp)}
    {ds ds' : List (String × Expr)}
    {rs : List (String × Read)}, (∀ y ∈ ys, ProperNames y) → ofSexps ys = bs.map binding →
    SmtLib.Syntax.bindings ys = some ds →
    ExpandsBindings real scope ds ds' → LogosTheories.readBindings sc ds' = some rs →
    ∃ zs : List Sexp, zs.map ofSexp = bs.map (·.2) ∧ rs.map (·.1) = bs.map (·.1) ∧
      List.Forall₂ (Means real scope sc) zs (rs.map (·.2)) ∧ (∀ p ∈ rs, Name p.1) ∧
      ∀ z ∈ zs, sizeOf z < sizeOf ys ∧ ProperNames z
  | [], [], ds, ds', rs, _, _, h1, h2, h3 => by
    simp only [SmtLib.Syntax.bindings, Option.some.injEq] at h1
    subst h1
    cases h2
    simp only [LogosTheories.readBindings, Option.some.injEq] at h3
    subst h3
    exact ⟨[], rfl, rfl, .nil, by simp, by simp⟩
  | [], _ :: _, _, _, _, _, h, _, _, _ => by simp [ofSexps] at h
  | _ :: _, [], _, _, _, _, h, _, _, _ => by simp [ofSexps] at h
  | y :: ys, (s, e) :: bs, ds, ds', rs, hb, h, h1, h2, h3 => by
    rw [ofSexps, List.map_cons, List.cons.injEq] at h
    obtain ⟨hy, hys⟩ := h
    obtain ⟨us, rfl, hus⟩ := ofSexp_list hy
    obtain ⟨u, us, rfl, hu, hus⟩ := ofSexps_cons hus
    obtain ⟨z, us, rfl, hz, hus⟩ := ofSexps_cons hus
    obtain rfl := ofSexps_nil hus
    obtain ⟨a, rfl, ha⟩ := ofSexp_atom hu (by simp)
    simp only [SmtLib.Syntax.bindings, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h1
    obtain ⟨a', ha', F, hF, ds, hds, rfl⟩ := h1
    obtain ⟨rfl, hs⟩ := name_ok ha ha'
    cases h2 with
    | @cons _ q _ _ h4 h5 =>
      obtain ⟨x, F'⟩ := q
      obtain ⟨rfl, h4⟩ := h4
      simp only [LogosTheories.readBindings, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at h3
      obtain ⟨m, hm, r, hr, rs, hrs, rfl⟩ := h3
      obtain rfl := Option.some.inj (hm.symm.trans hs)
      obtain ⟨zs, h6, h7, h8, h10, h9⟩ := means_let (fun y hy => hb y (.tail _ hy)) hys hds h5 hrs
      have hb' := hb _ (.head _)
      refine ⟨z :: zs, by simp [h6, hz], by simp [h7], .cons ⟨F, F', hF, h4, hr⟩ h8, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact (hb'.mem (.head _)).atom hs
        · exact h10 p hp
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · refine ⟨?_, hb'.mem (.tail _ (.head _))⟩
        simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, Sexp.expr.sizeOf_spec]
        omega
      · refine ⟨?_, (h9 w hw).2⟩
        have := (h9 w hw).1
        simp only [List.cons.sizeOf_spec]
        omega

/-! ## Quantifiers -/

theorem closed_append {t : SmtTerm} : ∀ {d : Nat} {xs ys : List (Srt × Nat)},
    closed d (xs ++ ys) t = closed d ys (closed d xs t)
  | _, [], _ => rfl
  | d, x :: xs, ys => by rw [List.cons_append, closed, closed_append]; rfl

theorem closed_shift : ∀ {xs : List (Srt × Nat)} {d : Nat} {t : SmtTerm},
    closed d (xs.map fun x => (x.1, x.2 + 1)) t = closed (d + 1) xs t
  | [], _, _ => rfl
  | x :: xs, d, t => by
    rw [List.map_cons, closed, closed, closed_shift, show d + (x.2 + 1) = d + 1 + x.2 by omega]

theorem closed_cons {T : Srt} {Ts : List Srt} {d : Nat} {t : SmtTerm} :
    closed d (T :: Ts).zipIdx.reverse t = .forall (Eremos.boundName d) T.toSmt
      (closed (d + 1) Ts.zipIdx.reverse t) := by
  have : Ts.zipIdx 1 = Ts.zipIdx.map fun x => (x.1, x.2 + 1) := by
    rw [List.zipIdx_succ]
  rw [List.zipIdx_cons, List.reverse_cons, closed_append, Nat.zero_add, this, ← List.map_reverse,
    closed_shift]
  rfl

/-- **Both bring the variables of a quantifier into scope alike,** and quantify over them alike. -/
theorem binds_same {f : Scope → Option Read} {xs : List Eremos.Sexp} {l l' : Locals}
    {b b' : Builder} {Ts : List Srt}
    (h : Binds xs l b l' Ts b') : ∀ {ys : List Sexp} {vs vs' : List SortedVar} {sc : Scope}
       {r : Read}, (∀ y ∈ ys, ProperNames y) → ofSexps ys = xs →
    ys.mapM SmtLib.Syntax.sortedVar = some vs → ExpandsVars scope vs vs' → Within real scope n top items b →
      InScope items sc l b →
    LogosTheories.readQuantifier f sc vs' = some r →
    ∃ sc' r0, f sc' = some r0 ∧ InScope items sc' l' b' ∧ Goes real scope n top items b b' ∧
      r.term = closed l.depth Ts.zipIdx.reverse r0.term ∧
        ((xs = [] ∧ r = r0) ∨ r.sort = .Bool) := by
  induction h with
  | nil l b =>
    intro ys vs vs' sc r _ hy h1 h2 ha hs h3
    obtain rfl := ofSexps_nil hy
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h1
    subst h1
    cases h2
    simp only [LogosTheories.readQuantifier] at h3
    exact ⟨sc, r, h3, hs, ⟨ha, .refl b⟩, rfl, .inl ⟨rfl, rfl⟩⟩
  | @cons x s xs l l' b b1 b' T Ts i hsort hm h ih =>
    intro ys vs vs' sc r hb hy h1 h2 ha hs h3
    obtain ⟨y, ys, rfl, hy, hys⟩ := ofSexps_cons hy
    obtain ⟨us, rfl, hus⟩ := ofSexp_list hy
    obtain ⟨u, us, rfl, hu, hus⟩ := ofSexps_cons hus
    obtain ⟨z, us, rfl, hz, hus⟩ := ofSexps_cons hus
    obtain rfl := ofSexps_nil hus
    obtain ⟨a, rfl, hx⟩ := ofSexp_atom hu (by simp)
    simp only [List.mapM_cons, SmtLib.Syntax.sortedVar, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h1
    obtain ⟨_, ⟨a', ha', S, hS, rfl⟩, vs, hvs, rfl⟩ := h1
    obtain ⟨rfl, hname⟩ := name_ok hx ha'
    cases h2 with
    | @cons _ q _ qs h4 h5 =>
      obtain ⟨a, S'⟩ := q
      obtain ⟨rfl, h4⟩ := h4
      simp only [LogosTheories.readQuantifier, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at h3
      obtain ⟨T', hT', x', hx', ⟨v, inner⟩, hv, r1, hr1, rfl⟩ := h3
      obtain rfl := Option.some.inj (hx'.symm.trans hname)
      subst hz
      obtain ⟨rfl, -⟩ := EremosSorts.readSort_ok z ha.sorts hS h4 (sort_read hT') hsort
      unfold Scope.bind at hv
      dsimp only at hv
      split at hv
      · rename_i hfree
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hv)
        obtain ⟨S1, h6, h7, h8⟩ := mk0 ha.good hm
        obtain rfl := Option.some.inj h6
        have hvar : sc.variableFor x' T.toSmt = (Eremos.boundName l.depth, T.toSmt) := by
          rw [← hs.depth]; rfl
        have hg := h7.goes ha
        have hs1 := hs.adds ha.good hg.2
        rw [hvar] at hr1
        obtain ⟨sc', r0, h9, h10, h11, h12, h13⟩ := ih (fun y hy => hb y (.tail _ hy)) hys hvs h5 hg.1 (by
          constructor
          · intro y j hj
            simp only [Std.TreeMap.getElem?_insert] at hj
            by_cases hy : x' = y
            · subst hy
              simp only [Std.ReflCmp.compare_self, ite_true, Option.some.injEq] at hj
              subst hj
              exact ⟨⟨.Var (Eremos.boundName l.depth) T.toSmt, T.toSmt,
                [(Eremos.boundName l.depth, T.toSmt)], 1⟩,
                .inl (by simp), .term h8 rfl⟩
            · rw [ite_eq_right (by simpa using hy)] at hj
              obtain ⟨r', hr', hs'⟩ := hs1.bound y j hj
              have : (y == x') = false := by simpa using Ne.symm hy
              exact ⟨r', by simpa [List.lookup_cons, this] using hr', hs'⟩
          · intro y j hj
            simp only [Std.TreeMap.getElem?_insert] at hj
            split at hj
            · rename_i hxy
              obtain rfl : x' = y := by simpa using hxy
              exact ((hb _ (.head _)).mem (.head _)).atom hname
            · exact hs1.bars y j hj
          · intro y hy
            simp only [Std.TreeMap.getElem?_insert] at hy
            split at hy
            · contradiction
            · rename_i hxy
              have : (y == x') = false := by simpa using fun e : y = x' => hxy (by simp [e])
              simpa [List.lookup_cons, this] using hs1.free y hy
          · simp [hs1.depth]) hr1
        refine ⟨sc', r0, h9, h10, hg.trans h11, ?_, .inr rfl⟩
        rw [closed_cons, ← h12, hvar]
        rfl
      · contradiction

/-! ## Indices -/

theorem numeral_atom {a : String} {n : Nat} (h : atomOf a.toList = .numeral n)
    (hc : (numeralValue a).isSome ∨ (symbolName a).isSome ∨ (literalValue a).isSome) :
       numeralValue a = some n := by
  have hs := symbol_none h (by simp) (by simp)
  have hl : literalValue a = none := by
    cases hv : literalValue a with
    | none => rfl
    | some v => rcases literal_atom hv with h' | ⟨s, h'⟩ <;> rw [h'] at h <;> contradiction
  simp only [hs, hl, Option.isSome_none, or_false, Bool.false_eq_true, Option.isSome_iff_exists]
    at hc
  obtain ⟨m, hm⟩ := hc
  rw [atomOf_numeral hm] at h
  rw [hm, Eremos.Sexp.numeral.inj h]

theorem index_numeral {y : Sexp} {i : String} {n : Nat} (h : SmtLib.Syntax.index y = some i)
    (hy : ofSexp y = .numeral n) :
    numeralValue i = some n := by
  obtain ⟨a, rfl, ha⟩ := ofSexp_atom hy (by simp)
  simp only [SmtLib.Syntax.index] at h
  split at h
  · rename_i hc
    obtain rfl := Option.some.inj h
    simp only [Bool.or_eq_true, or_assoc] at hc
    rcases hc with hc | hc | hc
    · exact numeral_atom ha (.inl hc)
    · exact numeral_atom ha (.inr (.inl hc))
    · obtain ⟨t, ht⟩ := String.startsWith_string_iff.mp hc
      rw [← ht] at ha
      simp [atomOf] at ha
  · contradiction

/-- An index that Eremos reads as a symbol. -/
theorem index_symbol {e f i : String} (h : SmtLib.Syntax.index (.atom e) = some i)
    (he : atomOf e.toList = .symbol f) : i = e ∧ symbolName e = some f := by
  simp only [SmtLib.Syntax.index] at h
  split at h
  · rename_i hc
    refine ⟨(Option.some.inj h).symm, ?_⟩
    rw [numeral_none he (by simp)] at hc
    simp only [Option.isSome_none, Bool.false_or, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hc
      rw [hs, name_eq he hs]
    · obtain ⟨t, ht⟩ := String.startsWith_string_iff.mp hc
      rw [← ht] at he
      simp [atomOf] at he
  · contradiction

theorem indices_ok : ∀ {ys : List Sexp} {is : List String} {ns : List Nat},
    ys.mapM SmtLib.Syntax.index = some is →
    ofSexps ys = ns.map .numeral → Indices is ns
  | [], is, ns, h, hy => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    cases ns with
    | nil => rfl
    | cons => simp [ofSexps] at hy
  | y :: ys, is, ns, h, hy => by
    cases ns with
    | nil => simp [ofSexps] at hy
    | cons n ns =>
      rw [ofSexps, List.map_cons, List.cons.injEq] at hy
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨i, hi, is, his, rfl⟩ := h
      have h1 := index_numeral hi hy.1
      have h2 := indices_ok his hy.2
      simp only [Indices, LogosTheories.numerals] at h2 ⊢
      simp [List.mapM_cons, h1, h2]

theorem numeral_toNat {a : String} {n : Nat} (h : numeralValue a = some n) : a.toNat? = some n := by
  have hd : a.toList ≠ [] ∧ ∀ d ∈ a.toList, d.isDigit = true := by
    unfold numeralValue at h
    split at h
    · rename_i hl; rw [hl]; simp
    · rename_i c cs _ hl
      split at h
      · rename_i hc
        rw [hl]
        refine ⟨by simp, fun d hd => ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hc.1
        · exact List.all_eq_true.mp hc.2.2 d hd
      · contradiction
    · contradiction
  have h1 := toNat_digits hd.1 hd.2
  rw [String.ofList_toList] at h1
  have h2 := atomOf_numeral h
  obtain ⟨c, s, hl⟩ := List.exists_cons_of_ne_nil hd.1
  have ha : String.ofList (c :: s) = a := by rw [← hl]; simp
  have hc := hd.2 c (by simp [hl])
  have hne : ∀ d : Char, d.isDigit = false → c ≠ d := fun d hd e => by
    rw [e, hd] at hc; contradiction
  have hall : s.all Lexer.isDigit = true := by
    simpa [ReaderSyntax.isDigit_eq] using fun d h' => hd.2 d (by simp [hl, h'])
  rw [hl] at h2
  simp only [atomOf, hne '|' (by decide), hne '"' (by decide), hne ':' (by decide),
    hne '#' (by decide),
    ReaderSyntax.isDigit_eq, hc, hall, ite_true, ite_false, ha, h1, Option.getD_some,
    Eremos.Sexp.numeral.injEq] at h2
  rw [h1, h2]

/-! ## Constants such as `(_ bv5 8)` -/

theorem wordName_prefix {s : String} {n : Nat} (h : wordName s = some n) : ∃ t : String,
    s = "bv" ++ t ∧ t.toNat? = some n := by
  simp only [wordName, Option.bind_eq_some_iff] at h
  obtain ⟨t, ht, h⟩ := h
  split at h
  · contradiction
  · exact ⟨t.copy, String.eq_append_of_dropPrefix?_string_eq_some ht, by
      rw [String.Slice.toNat?_copy]; exact h⟩

theorem word_builder {f s : String} {is : List String} {g : LogosTheories.Builder} {w n : Nat}
    (hf : symbolName f = some s)
    (hn : wordName s = some n) (hi : Indices is [w]) (h : EremosTerms.indexedBuilder f is = some g)
       :
    g = LogosTheories.constantTerm (.Binary w n) := by
  obtain ⟨t, rfl, ht⟩ := wordName_prefix hn
  have hne : ∀ x : String, x.toList.take 2 ≠ ['b', 'v'] → "bv" ++ t = x → False := by
    rintro x hx rfl
    simp at hx
  simp only [EremosTerms.indexedBuilder, hf, Option.bind_eq_bind, Option.bind_some] at h
  split at h
  iterate 3
    · rename_i hx _
      exact (hne _ (by decide) hx).elim
  · rename_i hx
    exact (hne _ (by decide) hx).elim
  unfold EremosWords.indexedBuilder at h
  split at h
  all_goals try (rename_i hx _; exact (hne _ (by decide) hx).elim)
  obtain ⟨⟨w', n'⟩, h1, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold LogosTheories.bvConstant at h1
  split at h1
  · rename_i i
    split at h1
    · contradiction
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
    obtain ⟨m, h2, v, h3, h1⟩ := h1
    split at h1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
      have h4 : String.ofList (("bv" ++ t).toList.drop 2) = t := by simp
      rw [h4] at h2
      obtain rfl := Option.some.inj ((numeral_toNat h2).symm.trans ht)
      simp only [Indices, LogosTheories.numerals, List.mapM_cons, h3, List.mapM_nil] at hi
      simp at hi
      rw [hi]
    · contradiction
  · contradiction

/-- `(_ char #x41)` -/
theorem char_index {e i a : String} {w m n : Nat} (h : SmtLib.Syntax.index (.atom e) = some i)
    (he : atomOf e.toList = .other a) (ha : Eremos.Reader.parseBits a = some (w, m))
    (hc : LogosTheories.charConstant [i] = some n) : m = n := by
  obtain rfl : i = e := by
    simp only [SmtLib.Syntax.index] at h
    split at h
    · exact (Option.some.inj h).symm
    · contradiction
  unfold LogosTheories.charConstant at hc
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨v, h1, hc⟩ := hc
  split at hc <;> try contradiction
  split at hc <;> try contradiction
  obtain rfl := Option.some.inj hc
  obtain ⟨h2, h3⟩ := bits_ok h1
  rw [h3] at he
  obtain rfl := Eremos.Sexp.other.inj he
  rw [h2] at ha
  cases ha
  rfl

end Noesis.EremosNodes
