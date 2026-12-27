import EremosSorts
import DatatypeSyntax

/-!
# The declarations that Eremos reads

After a declaration that both Noesis and Eremos read, the same names stand for the same things
(`Agree.add`, `declare_ok`, `declareSort_ok`, `addSort_ok`).
-/

namespace Noesis.EremosNames

set_option autoImplicit false

open Smtm SmtEval
open LogosTheories hiding Builder Related
open EremosLexer (ofSexp ofSexps ofSexps_eq)
open EremosNodes EremosSorts ReaderSyntax
open SmtLib.Syntax (SortExpr SortDef SortScope)
open Eremos (Srt Builder ReadM Global functionType)
open SmtLib (testerName ascribedName)

/-- Noesis's terms for the operators of the datatype `d`. -/
def ofDatatype (d : Eremos.Datatype) : SmtLib.DatatypeOp → LogosTheories.Builder :=
  datatypeTerm (Srt.datatype d).toSmt

/-- What Noesis knows about the name `x` of a term, and what Eremos does. -/
inductive SameName (x : String) : Option Item → Global → Prop
  | const (srt : Srt) : SameName x
      (some (.value ⟨.UConst (native_string_lit x) srt.toSmt, srt.toSmt, [], 1⟩)) (.const srt)
  | declared (params : List Srt) (srt : Srt) (h : params ≠ []) : SameName x
      (some (.value ⟨.UConst (native_string_lit x) (functionType params srt),
        functionType params srt, [], 1⟩)) (.declared params srt)
  | constructor (d : Eremos.Datatype) (c arity : Nat) : SameName x
      (some (namedItem (ofDatatype d) arity c)) (.constructor d c arity)
  | selector (d : Eremos.Datatype) (c field : Nat) : SameName x
      (some (operatorItem (ofDatatype d) 1 (.selector c field))) (.selector d c field)
  /-- Noesis leaves out the names that `:named` gives, and refuses a text that uses one. -/
  | named (node : Nat) : SameName x none (.term node)

/-- Noesis's names, sorts and constants so far are those of Eremos's builder. `real` says whether
numerals are reals. -/
structure Agree (real : Bool) (scope : SortScope) (n : Nat) (items : List (String × Item)) (b : Builder) :
    Prop where
  good : Good b
  sorts : SortNames scope n b
  names : ∀ x g, b.globals[x]? = some g → SameName x (items.lookup x) g
  bars : ∀ x g, b.globals[x]? = some g → Name x
  /-- A text may declare a name such as `select`. So Eremos has to know every name that Noesis
  does, or it would read the operator of the theory. -/
  known : ∀ x, Name x → b.globals[x]? = none → items.lookup x = none
  /-- `(_ is c)` -/
  testers : ∀ x d c arity, b.globals[x]? = some (.constructor d c arity) →
    items.lookup (testerName x) = some (operatorItem (ofDatatype d) 1 (.tester c))
  /-- `(as c S)` -/
  ascribed : ∀ x y item, Name x → items.lookup (ascribedName x y) = some item →
    ∃ d c arity, b.globals[x]? = some (.constructor d c arity) ∧ item = constructorItem (ofDatatype d) arity c
  theory : ∀ x, Eremos.Reader.isTheorySymbol x = true → b.globals[x]? = none
  checking : b.checking = none
  numerals : b.realNumerals = real
  nodes : ∀ (x : String) (i : Nat), b.globals[x]? = some (.term i) → i < b.nodes.size

/-- What a declaration adds: `gs` for Eremos, and `new` for Noesis. -/
structure NewNames (gs : List (String × Global)) (new : List (String × Item)) : Prop where
  bars : ∀ x g, gs.lookup x = some g → Name x
  theory : ∀ x g, gs.lookup x = some g → Eremos.Reader.isTheorySymbol x = false
  names : ∀ x g, gs.lookup x = some g → SameName x (new.lookup x) g
  known : ∀ x, Name x → gs.lookup x = none → new.lookup x = none
  testers : ∀ x d c arity, gs.lookup x = some (.constructor d c arity) →
    new.lookup (testerName x) = some (operatorItem (ofDatatype d) 1 (.tester c))
  tested : ∀ x item, new.lookup (testerName x) = some item → ∃ g, gs.lookup x = some g
  ascribed : ∀ x y item, Name x → new.lookup (ascribedName x y) = some item →
    ∃ d c arity, gs.lookup x = some (.constructor d c arity) ∧ item = constructorItem (ofDatatype d) arity c

/-- **After a declaration of new names, the names still stand for the same.** -/
theorem Agree.add {real : Bool} {scope scope' : SortScope} {n : Nat} {items new : List (String × Item)}
    {b b' : Builder} {gs : List (String × Global)} (h : Agree real scope n items b) (hg : NewNames gs new)
    (hf : ∀ x g, gs.lookup x = some g → b.globals[x]? = none)
    (hb : ∀ x : String, b'.globals[x]? = (gs.lookup x).or b.globals[x]?)
    (good : Good b') (sorts : SortNames scope' n b') (checking : b'.checking = b.checking)
    (numerals : b'.realNumerals = b.realNumerals) (size : b'.nodes = b.nodes)
    (nodes : ∀ (x : String) (i : Nat), gs.lookup x = some (.term i) → i < b.nodes.size) :
    Agree real scope' n (new ++ items) b' where
  good := good
  sorts := sorts
  names x g hx := by
    rw [hb] at hx
    rw [DatatypeSyntax.lookup_append]
    cases hl : gs.lookup x with
    | some g' =>
      rw [hl] at hx
      obtain rfl := Option.some.inj hx
      have h1 := hg.names x g' hl
      cases hn : new.lookup x with
      | some i => rwa [hn] at h1
      | none =>
        rw [hn] at h1
        rwa [Option.none_or, h.known x (hg.bars x g' hl) (hf x g' hl)]
    | none =>
      rw [hl] at hx
      rw [hg.known x (h.bars x g hx) hl]
      exact h.names x g hx
  bars x g hx := by
    rw [hb] at hx
    cases hl : gs.lookup x with
    | some g' => exact hg.bars x g' hl
    | none => rw [hl] at hx; exact h.bars x g hx
  known x hx hn := by
    rw [hb, Option.or_eq_none_iff] at hn
    rw [DatatypeSyntax.lookup_append, hg.known x hx hn.1, h.known x hx hn.2]
    rfl
  testers x d c arity hx := by
    rw [hb] at hx
    rw [DatatypeSyntax.lookup_append]
    cases hl : gs.lookup x with
    | some g' =>
      rw [hl] at hx
      obtain rfl := Option.some.inj hx
      rw [hg.testers x d c arity hl]
      rfl
    | none =>
      rw [hl] at hx
      cases hn : new.lookup (testerName x) with
      | some i =>
        obtain ⟨g, h1⟩ := hg.tested x i hn
        rw [hl] at h1
        contradiction
      | none => exact h.testers x d c arity hx
  ascribed x y item hx hi := by
    rw [DatatypeSyntax.lookup_append] at hi
    cases hn : new.lookup (ascribedName x y) with
    | some i =>
      rw [hn] at hi
      obtain rfl := Option.some.inj hi
      obtain ⟨d, c, arity, h1, h2⟩ := hg.ascribed x y i hx hn
      exact ⟨d, c, arity, by rw [hb, h1]; rfl, h2⟩
    | none =>
      rw [hn] at hi
      obtain ⟨d, c, arity, h1, h2⟩ := h.ascribed x y item hx hi
      refine ⟨d, c, arity, ?_, h2⟩
      rw [hb]
      cases hl : gs.lookup x with
      | some g => rw [hf x g hl] at h1; contradiction
      | none => exact h1
  theory x hx := by
    rw [hb, h.theory x hx]
    cases hl : gs.lookup x with
    | some g => rw [hg.theory x g hl] at hx; contradiction
    | none => rfl
  checking := checking.trans h.checking
  numerals := numerals.trans h.numerals
  nodes x i hx := by
    rw [size]
    rw [hb] at hx
    cases hl : gs.lookup x with
    | some g =>
      rw [hl] at hx
      obtain rfl := Option.some.inj hx
      exact nodes x i hl
    | none => rw [hl] at hx; exact h.nodes x i hx

/-- A name that is not that of a datatype's constructor or selector. -/
theorem NewNames.single {x : String} {g : Global} {new : List (String × Item)} (hx : Name x)
    (ht : Eremos.Reader.isTheorySymbol x = false) (hg : ∀ d c arity, g ≠ .constructor d c arity)
    (hs : SameName x (new.lookup x) g) (hn : ∀ y, y ≠ x → new.lookup y = none) : NewNames [(x, g)] new := by
  have key : ∀ {y g'}, [(x, g)].lookup y = some g' → y = x ∧ g' = g := by
    intro y g' h
    rw [List.lookup_cons] at h
    split at h
    · rename_i he
      exact ⟨eq_of_beq he, (Option.some.inj h).symm⟩
    · contradiction
  constructor
  · intro y g' h; obtain ⟨rfl, -⟩ := key h; exact hx
  · intro y g' h; obtain ⟨rfl, -⟩ := key h; exact ht
  · intro y g' h; obtain ⟨rfl, rfl⟩ := key h; exact hs
  · intro y _ h
    refine hn y ?_
    rintro rfl
    simp at h
  · intro y d c arity h
    exact absurd (key h).2.symm (hg d c arity)
  · intro y item h
    rw [hn _ (testerName_ne hx)] at h
    contradiction
  · intro y z item _ h
    rw [hn _ (name_ascribed hx).symm] at h
    contradiction

theorem insert_lookup {α : Type} {m : Std.TreeMap String α} {x : String} {v : α} (y : String) :
    (m.insert x v)[y]? = ([(x, v)].lookup y).or m[y]? := by
  rw [Std.TreeMap.getElem?_insert, List.lookup_cons]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right (by simpa using h), beq_eq_false_iff_ne.mpr (Ne.symm h)]
    rfl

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
theorem declare_ok {real : Bool} {scope : SortScope} {n k : Nat} {items : List (String × Item)}
    {b b' : Builder}
    {x : String} {xs : List Sexp} {y : Sexp} {ss ss' : List SortExpr} {s s' : SortExpr}
    {Ts : List SmtType} {T : SmtType} {c : Constant} {item : Item} {u : Unit}
    (hr : Agree real scope n items b) (hxs : SmtLib.Syntax.sorts xs = some ss)
    (hes : ExpandsAll scope ss ss') (hTs : ss'.mapM sort = some Ts)
    (hy : SmtLib.Syntax.sort y = some s) (he : Expands scope s s') (hT : sort s' = some T)
    (hname : Name x)
    (hc : LogosTheories.declare EremosTheories.naming k x (Ts.foldr .FunType T) = some (c, item))
    (h : Eremos.Reader.declare x (ofSexps xs) (ofSexp y) b = .ok (u, b')) :
    Agree real scope n ((x, item) :: items) b' ∧ b'.nodes = b.nodes := by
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
    refine ⟨hr.add (new := [_]) (.single hname ht ?_ ?_ fun y hy => ?_) (fun y g hy => ?_) insert_lookup
      ⟨hr.good.1, hr.good.2, hr.good.3, hr.good.4, hr.good.5⟩ ⟨hr.sorts.1, hr.sorts.2, hr.sorts.3⟩
      rfl rfl rfl fun y i hy => ?_, rfl⟩
    · cases srts <;> simp
    · rw [List.lookup_cons, beq_self_eq_true]
      cases srts with
      | nil => exact .const srt
      | cons p ps => exact .declared (p :: ps) srt (by simp)
    · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hy]
      rfl
    · rw [List.lookup_cons] at hy
      split at hy
      · rename_i he
        rw [eq_of_beq he]
        exact hg
      · contradiction
    · rw [List.lookup_cons] at hy
      split at hy
      · cases srts <;> simp at hy
      · contradiction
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
theorem addSort_ok {real : Bool} {scope : SortScope} {n : Nat} {items : List (String × Item)}
    {b b' : Builder}
    {x : String} {srt : Srt} {d : SortDef} {u : Unit} (hr : Agree real scope n items b)
    (hd : SameSort (some d) (some srt)) (h : Eremos.Reader.addSort x srt b = .ok (u, b')) :
    Agree real ((x, d) :: scope) n items b' ∧ b'.nodes = b.nodes ∧ b'.declaredSorts = b.declaredSorts := by
  simp only [Eremos.Reader.addSort, bind_ok] at h
  obtain ⟨_, b1, hf, h⟩ := h
  obtain ⟨rfl, ht, hg⟩ := checkFreshSort_ok hf
  obtain rfl := modify_ok.mp h
  refine ⟨⟨⟨hr.good.1, hr.good.2, hr.good.3, hr.good.4, hr.good.5⟩,
    ⟨hr.sorts.1, ?_, ?_⟩, hr.names, hr.bars, hr.known, hr.testers, hr.ascribed, hr.theory, hr.checking,
    hr.numerals, hr.nodes⟩, rfl, rfl⟩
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
theorem declareSort_ok {real : Bool} {scope : SortScope} {n : Nat} {items : List (String × Item)}
    {b b' : Builder} {x : String} {u : Unit} (hr : Agree real scope n items b)
    (h : Eremos.Reader.declareSort x b = .ok (u, b')) :
    Agree real ((x, .declared n) :: scope) (n + 1) items b' ∧ b'.nodes = b.nodes := by
  simp only [Eremos.Reader.declareSort, bind_ok, get_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, b1, h1, h⟩ := h
  obtain rfl := modify_ok.mp h
  rw [hr.sorts.count] at h1 ⊢
  obtain ⟨h2, h3, -⟩ := addSort_ok hr (.declared n) h1
  exact ⟨⟨⟨h2.good.1, h2.good.2, h2.good.3, h2.good.4, h2.good.5⟩,
    ⟨rfl, h2.sorts.2, h2.sorts.3⟩, h2.names, h2.bars, h2.known, h2.testers, h2.ascribed, h2.theory,
    h2.checking, h2.numerals, h2.nodes⟩, h3⟩

/-- **A defined sort is the same for both.** -/
theorem defineSort_ok {real : Bool} {scope : SortScope} {n : Nat} {items : List (String × Item)}
    {b b' : Builder} {x : String} {y : Sexp} {s s' : SortExpr} {u : Unit}
    (hr : Agree real scope n items b) (hy : SmtLib.Syntax.sort y = some s)
    (he : s.expand scope = some s')
    (h : (do Eremos.Reader.addSort x (← Eremos.Reader.readSort (ofSexp y)) : ReadM Unit) b =
      .ok (u, b')) :
    Agree real ((x, .defined [] s') :: scope) n items b' ∧ b'.nodes = b.nodes := by
  simp only [bind_ok] at h
  obtain ⟨srt, b1, h1, h⟩ := h
  obtain ⟨-, rfl⟩ := form _ h1
  obtain ⟨h2, h3, -⟩ := addSort_ok hr
    (.defined s' srt fun T hT => (readSort_ok y hr.sorts hy (.inl he) hT h1).1) h
  exact ⟨h2, h3⟩

end Noesis.EremosNames
