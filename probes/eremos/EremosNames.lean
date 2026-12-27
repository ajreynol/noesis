import EremosSorts
import EremosTexts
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

/-- Node `i` is the term `r`. -/
def Shown (b : Builder) (i : Nat) (r : Read) : Prop := ∃ s, Has b i s r.term ∧ r.sort = s.toSmt

/-- `:named` gives the name of a constant of the theory of strings. -/
def namesConstant : Eremos.Sexp → List Eremos.Sexp → Bool
  | .keyword ":named", .symbol s :: _ => (Eremos.Reader.textConstant? s).isSome
  | _, _ => false

mutual

/-- Whether a `:named` in the term hides a constant such as `re.none`. Eremos allows this, and the constant
is then the term with the name. Noesis does not read names from `:named`. -/
def hides : Eremos.Sexp → Bool
  | .list xs => hidesAny xs
  | _ => false

def hidesAny : List Eremos.Sexp → Bool
  | [] => false
  | x :: xs => hides x || namesConstant x xs || hidesAny xs

end

/-- What the proofs need to know about the names in `x`. -/
structure ProperNames (x : Sexp) : Prop where
  bars : ∀ t ∈ Lexer.tokensOf x, ∀ s, EremosLexer.atomOf t = .symbol s → Name s
  shown : hides (EremosLexer.ofSexp x) = false

/-- What Noesis and Eremos agree on about the names at some place, besides what each name stands for.
Functions have scopes before `level`. -/
structure SameScope (scope : SortScope) (items : List (String × Item)) (globals : Std.TreeMap String Global)
    (sortNames : Std.TreeMap String Srt) (level : Nat) : Prop where
  bars : ∀ x g, globals[x]? = some g → Name x
  /-- A text may declare a name such as `select`. So Eremos has to know every name that Noesis
  does, or it would read the operator of the theory. -/
  known : ∀ x, Name x → globals[x]? = none → items.lookup x = none
  /-- `(_ is c)` -/
  testers : ∀ x d c arity, globals[x]? = some (.constructor d c arity) →
    items.lookup (testerName x) = some (operatorItem (ofDatatype d) 1 (.tester c))
  /-- `(as c S)` -/
  ascribed : ∀ x y item, Name x → items.lookup (ascribedName x y) = some item →
    ∃ d c arity, globals[x]? = some (.constructor d c arity) ∧ item = constructorItem (ofDatatype d) arity c
  theory : ∀ x, Eremos.Reader.isTheorySymbol x = true → globals[x]? = none
  sameSorts : ∀ x, SameSort (scope.lookup x) sortNames[x]?
  theorySorts : ∀ x ∈ theorySorts, scope.lookup x = none
  below : ∀ (x : String) ps r t k, globals[x]? = some (.function ps r t k) → k < level

/-- What Noesis knows about the name `x` of a term, and what Eremos does. `real` says whether numerals
are reals, and `top` is what Noesis knows at the end of the text so far. -/
inductive SameName (real : Bool) (top : List (String × Item)) (b : Builder) : String → Option Item → Global → Prop
  | const {x : String} (srt : Srt) : SameName real top b x
      (some (.value ⟨.UConst (native_string_lit x) srt.toSmt, srt.toSmt, [], 1⟩)) (.const srt)
  | declared {x : String} (params : List Srt) (srt : Srt) (h : params ≠ []) : SameName real top b x
      (some (.value ⟨.UConst (native_string_lit x) (functionType params srt),
        functionType params srt, [], 1⟩)) (.declared params srt)
  | constructor {x : String} (d : Eremos.Datatype) (c arity : Nat) : SameName real top b x
      (some (namedItem (ofDatatype d) arity c)) (.constructor d c arity)
  | selector {x : String} (d : Eremos.Datatype) (c field : Nat) : SameName real top b x
      (some (operatorItem (ofDatatype d) 1 (.selector c field))) (.selector d c field)
  /-- Noesis leaves out the names that `:named` gives, and refuses a text that uses one. -/
  | named {x : String} {node : Nat} (h : node < b.nodes.size) (hx : Eremos.Reader.textConstant? x = none) :
      SameName real top b x none (.term node)
  /-- A definition without parameters. -/
  | term {x : String} {node : Nat} {r : Read} (h : Shown b node r) :
      SameName real top b x (some (.term r)) (.term node)
  /-- A regular expression with `:named`. -/
  | namedRegex {x : String} {e : Eremos.Regex} (hx : Eremos.Reader.textConstant? x = none) :
      SameName real top b x none (.regex e)
  /-- A definition of a regular expression. -/
  | regex {x : String} {e : Eremos.Regex} {r : Read} (h : EremosTexts.regex? r.term = some e)
      (hs : r.sort = .RegLan) : SameName real top b x (some (.term r)) (.regex e)
  /-- A definition with parameters. Both read its body where it is used, and names stand there for what
  they did at the definition. -/
  | function {x : String} {scope : SortScope} {items : List (String × Item)} {names : Eremos.Names}
      {params : List (String × Srt)} {result : Srt} {y : Sexp} {F F' : SmtLib.Syntax.Expr} {k : Nat} (hx : Name x)
      (hne : params ≠ []) (hps : ∀ p ∈ params, Name p.1) (hy : SmtLib.Syntax.term y = some F) (hbar : ProperNames y)
      (he : ExpandsTerm real scope F F') (hk : b.scopes[k]? = some names)
      (hs : SameScope scope items names.globals names.sortNames k)
      (hn : ∀ z g, names.globals[z]? = some g → SameName real top b z (items.lookup z) g)
      (ht : top.lookup x = some (.function params.length (applyDefined items (params.map (·.1))
        (params.map (·.2.toSmt)) result.toSmt F'))) :
      SameName real top b x (some (.function params.length (applyDefined items (params.map (·.1))
        (params.map (·.2.toSmt)) result.toSmt F'))) (.function params result (ofSexp y) k)

/-- Node `i` is what the function `F` gives for the nodes `args`, below `d` quantified variables. -/
structure CallOk (b : Builder) (F : List LogosTheories.Variable → List Read → Option Read) (args : List Nat)
    (d i : Nat) : Prop where
  old : ∀ a ∈ args, a < b.nodes.size
  node : i < b.nodes.size
  shown : ∀ (binders : List LogosTheories.Variable) (rs : List Read) (r : Read), binders.length = d →
    List.Forall₂ (Shown b) args rs → F binders rs = some r → Shown b i r

/-- What Eremos remembers of the calls of functions is right. -/
def CallsOk (top : List (String × Item)) (b : Builder) : Prop :=
  ∀ (f : String) (args : List Nat) (d i : Nat), b.calls[(f, args, d)]? = some i →
    Name f ∧ ∃ m F, top.lookup f = some (.function m F) ∧ CallOk b F args d i

/-- What there is around the place where a term is read: what Noesis knows at the end of the text so
far, and from which scope on there are no functions. -/
structure Top where
  items : List (String × Item)
  level : Nat

/-- Noesis's names, sorts and constants at some place are those of Eremos's builder. `real` says
whether numerals are reals. -/
structure Within (real : Bool) (scope : SortScope) (n : Nat) (top : Top) (items : List (String × Item))
    (b : Builder) : Prop extends SameScope scope items b.globals b.sortNames top.level where
  good : Good b
  count : b.declaredSorts = n + 1
  names : ∀ x g, b.globals[x]? = some g → SameName real top.items b x (items.lookup x) g
  calls : CallsOk top.items b
  checking : b.checking = none
  numerals : b.realNumerals = real

/-- The same at the end of the text so far. -/
abbrev Agree (real : Bool) (scope : SortScope) (n : Nat) (items : List (String × Item)) (b : Builder) : Prop :=
  Within real scope n ⟨items, b.scopes.size⟩ items b

section

variable {real : Bool} {scope scope' : SortScope} {n : Nat} {top top' : Top} {items new : List (String × Item)}
  {b b' : Builder} {gs : List (String × Global)}

theorem Within.sorts (h : Within real scope n top items b) : SortNames scope n b :=
  ⟨h.count, h.sameSorts, h.theorySorts⟩

theorem Shown.lt {i : Nat} {r : Read} (h : Shown b i r) (hb : Good b) : i < b.nodes.size :=
  let ⟨_, h, _⟩ := h
  hb.size ▸ h.lt

theorem Shown.grow {i : Nat} {r : Read} (h : Shown b i r) (hb : Good b) (h1 : Grows b.nodes b'.nodes)
    (h2 : Grows b.sorts b'.sorts) : Shown b' i r :=
  let ⟨s, h, hs⟩ := h
  ⟨s, ⟨h2 _ _ h.sort, (term_grows h1 hb.ordered i (hb.size ▸ h.lt)).trans h.term⟩, hs⟩

/-- A node that was there before is the term that it is now. -/
theorem Shown.back {i : Nat} {r : Read} (h : Shown b' i r) (hb : Good b) (h1 : Grows b.nodes b'.nodes)
    (h2 : Grows b.sorts b'.sorts) (hi : i < b.nodes.size) : Shown b i r := by
  obtain ⟨s, h, hs⟩ := h
  refine ⟨s, ⟨?_, (term_grows h1 hb.ordered i hi).symm.trans h.term⟩, hs⟩
  have h3 := Array.getElem?_eq_getElem (hb.size.symm ▸ hi : i < b.sorts.size)
  rw [h3, ← h2 _ _ h3]
  exact h.sort

theorem Within.nodes (h : Within real scope n top items b) (x : String) (i : Nat)
    (hx : b.globals[x]? = some (.term i)) : i < b.nodes.size := by
  have := h.names x _ hx
  generalize items.lookup x = o at this
  cases this with
  | named h => exact h
  | term h' => exact h'.lt h.good

/-- Nodes that were there before are the terms that they are now. -/
theorem shown_back {js : List Nat} {rs : List Read} (hr : List.Forall₂ (Shown b') js rs) (hb : Good b)
    (h1 : Grows b.nodes b'.nodes) (h2 : Grows b.sorts b'.sorts) (hj : ∀ j ∈ js, j < b.nodes.size) :
    List.Forall₂ (Shown b) js rs := by
  induction hr with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.back hb h1 h2 (hj _ (.head _))) (ih fun a h => hj a (.tail _ h))

/-- What names stand for stays the same when there are more nodes, scopes and names. -/
theorem SameName.grow {top top' : List (String × Item)} (hb : Good b) (h1 : Grows b.nodes b'.nodes)
    (h2 : Grows b.sorts b'.sorts) (h3 : Grows b.scopes b'.scopes)
    (h4 : ∀ x i, Name x → top.lookup x = some i → top'.lookup x = some i) {x : String} {o : Option Item} {g : Global}
    (h : SameName real top b x o g) : SameName real top' b' x o g := by
  induction h with
  | const => exact .const _
  | declared _ _ h => exact .declared _ _ h
  | constructor => exact .constructor _ _ _
  | selector => exact .selector _ _ _
  | named h hx => exact .named (Nat.lt_of_lt_of_le h h1.size) hx
  | term h => exact .term (h.grow hb h1 h2)
  | namedRegex hx => exact .namedRegex hx
  | regex h hs => exact .regex h hs
  | function hx hne hps hy hbar he hk hs _ ht ih =>
    exact .function hx hne hps hy hbar he (h3 _ _ hk) hs ih (h4 _ _ hx ht)

theorem CallOk.grow {F : List LogosTheories.Variable → List Read → Option Read} {args : List Nat} {d i : Nat}
    (h : CallOk b F args d i) (hb : Good b) (h1 : Grows b.nodes b'.nodes) (h2 : Grows b.sorts b'.sorts) :
    CallOk b' F args d i where
  old a ha := Nat.lt_of_lt_of_le (h.old a ha) h1.size
  node := Nat.lt_of_lt_of_le h.node h1.size
  shown vs rs r hv hr hF := (h.shown vs rs r hv (shown_back hr hb h1 h2 h.old) hF).grow hb h1 h2

theorem CallsOk.grow {top top' : List (String × Item)} (h : CallsOk top b) (hb : Good b)
    (h1 : Grows b.nodes b'.nodes) (h2 : Grows b.sorts b'.sorts) (h3 : b'.calls = b.calls)
    (h4 : ∀ x i, Name x → top.lookup x = some i → top'.lookup x = some i) : CallsOk top' b' := by
  intro f args d i hi
  rw [h3] at hi
  obtain ⟨hf, m, F, ht, hc⟩ := h f args d i hi
  exact ⟨hf, m, F, h4 f _ hf ht, hc.grow hb h1 h2⟩

/-- What a declaration adds: `gs` for Eremos, and `new` for Noesis. Afterwards Noesis knows `top`, and
Eremos has the builder `b`. -/
structure NewNames (real : Bool) (top : List (String × Item)) (b : Builder) (gs : List (String × Global))
    (new : List (String × Item)) : Prop where
  bars : ∀ x g, gs.lookup x = some g → Name x
  theory : ∀ x g, gs.lookup x = some g → Eremos.Reader.isTheorySymbol x = false
  names : ∀ x g, gs.lookup x = some g → SameName real top b x (new.lookup x) g
  known : ∀ x, Name x → gs.lookup x = none → new.lookup x = none
  testers : ∀ x d c arity, gs.lookup x = some (.constructor d c arity) →
    new.lookup (testerName x) = some (operatorItem (ofDatatype d) 1 (.tester c))
  tested : ∀ x item, new.lookup (testerName x) = some item → ∃ g, gs.lookup x = some g
  ascribed : ∀ x y item, Name x → new.lookup (ascribedName x y) = some item →
    ∃ d c arity, gs.lookup x = some (.constructor d c arity) ∧ item = constructorItem (ofDatatype d) arity c

/-- **After a declaration of new names, the names still stand for the same.** -/
theorem Within.add (h : Within real scope n top items b) (hg : NewNames real top'.items b' gs new)
    (hf : ∀ x g, gs.lookup x = some g → items.lookup x = none)
    (hb : ∀ x : String, b'.globals[x]? = (gs.lookup x).or b.globals[x]?)
    (good : Good b') (sorts : SortNames scope' n b') (checking : b'.checking = b.checking)
    (numerals : b'.realNumerals = b.realNumerals) (nodes : b'.nodes = b.nodes) (srts : b'.sorts = b.sorts)
    (calls : b'.calls = b.calls) (scopes : Grows b.scopes b'.scopes)
    (ht : ∀ x i, Name x → top.items.lookup x = some i → top'.items.lookup x = some i) (hl : top.level ≤ top'.level)
    (below : ∀ (x : String) ps r t k, gs.lookup x = some (.function ps r t k) → k < top'.level) :
    Within real scope' n top' (new ++ items) b' where
  good := good
  count := sorts.count
  sameSorts := sorts.names
  theorySorts := sorts.theory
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
        rwa [Option.none_or, hf x g' hl]
    | none =>
      rw [hl] at hx
      rw [hg.known x (h.bars x g hx) hl]
      exact (h.names x g hx).grow h.good (nodes ▸ .refl _) (srts ▸ .refl _) scopes ht
  calls := h.calls.grow h.good (nodes ▸ .refl _) (srts ▸ .refl _) calls ht
  below x ps r t k hx := by
    rw [hb] at hx
    cases hl' : gs.lookup x with
    | some g =>
      rw [hl'] at hx
      obtain rfl := Option.some.inj hx
      exact below x ps r t k hl'
    | none =>
      rw [hl'] at hx
      exact Nat.lt_of_lt_of_le (h.below x ps r t k hx) hl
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
      | some g =>
        have := h.names x _ h1
        rw [hf x g hl] at this
        contradiction
      | none => exact h1
  theory x hx := by
    rw [hb, h.theory x hx]
    cases hl : gs.lookup x with
    | some g => rw [hg.theory x g hl] at hx; contradiction
    | none => rfl
  checking := checking.trans h.checking
  numerals := numerals.trans h.numerals

/-- The same at the end of the text so far. -/
theorem Agree.add (h : Agree real scope n items b) (hg : NewNames real (new ++ items) b' gs new)
    (hf : ∀ x g, gs.lookup x = some g → items.lookup x = none)
    (hb : ∀ x : String, b'.globals[x]? = (gs.lookup x).or b.globals[x]?)
    (good : Good b') (sorts : SortNames scope' n b') (checking : b'.checking = b.checking)
    (numerals : b'.realNumerals = b.realNumerals) (nodes : b'.nodes = b.nodes) (srts : b'.sorts = b.sorts)
    (calls : b'.calls = b.calls) (scopes : Grows b.scopes b'.scopes)
    (below : ∀ (x : String) ps r t k, gs.lookup x = some (.function ps r t k) → k < b'.scopes.size) :
    Agree real scope' n (new ++ items) b' := by
  refine Within.add h hg hf hb good sorts checking numerals nodes srts calls scopes (fun x i hx hi => ?_)
    scopes.size below
  rw [DatatypeSyntax.lookup_append]
  cases hl : gs.lookup x with
  | some g => rw [show items.lookup x = none from hf x g hl] at hi; contradiction
  | none => rw [hg.known x hx hl]; exact hi

end

/-- A name that is not that of a datatype's constructor or selector. -/
theorem NewNames.single {real : Bool} {top : List (String × Item)} {b : Builder} {x : String} {g : Global}
    {new : List (String × Item)} (hx : Name x)
    (ht : Eremos.Reader.isTheorySymbol x = false) (hg : ∀ d c arity, g ≠ .constructor d c arity)
    (hs : SameName real top b x (new.lookup x) g) (hn : ∀ y, y ≠ x → new.lookup y = none) :
    NewNames real top b [(x, g)] new := by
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
    Agree real scope n ((x, item) :: items) b' ∧ b'.nodes = b.nodes ∧ b'.scopes = b.scopes := by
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
    refine ⟨Agree.add hr (new := [_]) (.single hname ht ?_ ?_ fun y hy => ?_) (fun y g hy => ?_) insert_lookup
      ⟨hr.good.1, hr.good.2, hr.good.3, hr.good.4, hr.good.5⟩ ⟨hr.sorts.1, hr.sorts.2, hr.sorts.3⟩
      rfl rfl rfl rfl rfl (.refl _) fun y ps r t k hy => ?_, rfl, rfl⟩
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
        exact hr.known x hname hg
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

/-- Other sorts, logics and patterns do not change what terms stand for. -/
theorem Within.sorted {real : Bool} {scope scope' : SortScope} {n n' : Nat} {top : Top} {items : List (String × Item)}
    {b : Builder} (h : Within real scope n top items b) (sortNames : Std.TreeMap String Srt)
    (datatypeSizes : Std.HashMap String Nat) (declaredSorts : Nat) (b' : Builder)
    (hb : b' = { b with sortNames, datatypeSizes, declaredSorts }) (sorts : SortNames scope' n' b') :
    Within real scope' n' top items b' := by
  subst hb
  exact {
    bars := h.bars
    known := h.known
    testers := h.testers
    ascribed := h.ascribed
    theory := h.theory
    sameSorts := sorts.names
    theorySorts := sorts.theory
    below := h.below
    good := ⟨h.good.1, h.good.2, h.good.3, h.good.4, h.good.5⟩
    count := sorts.count
    names := fun x g hx => (h.names x g hx).grow (b' := { b with sortNames, datatypeSizes, declaredSorts }) h.good
      (.refl _) (.refl _) (.refl _) fun _ _ _ h => h
    calls := h.calls.grow h.good (.refl _) (.refl _) rfl fun _ _ _ h => h
    checking := h.checking
    numerals := h.numerals }

/-- Before there are functions with parameters, the names stand for the same whatever numerals are. A function's
body is read where the function is used, so the logic must not change after its definition. -/
theorem Agree.logic {real : Bool} {scope : SortScope} {n : Nat} {items : List (String × Item)} {b : Builder}
    (h : Agree real scope n items b) (h0 : b.scopes.size = 0) (real' : Bool) :
    Agree real' scope n items { b with realNumerals := real' } := {
  h.toSameScope with
  good := ⟨h.good.1, h.good.2, h.good.3, h.good.4, h.good.5⟩
  count := h.count
  names := fun x g hx => by
    have h1 := h.names x g hx
    have h2 := h.below x
    rw [hx] at h2
    generalize items.lookup x = o at h1
    cases h1 with
    | const => exact .const _
    | declared _ _ h => exact .declared _ _ h
    | constructor => exact .constructor _ _ _
    | selector => exact .selector _ _ _
    | named h hc => exact .named h hc
    | term h => obtain ⟨s, h, hs⟩ := h; exact .term ⟨s, ⟨h.sort, h.term⟩, hs⟩
    | namedRegex hc => exact .namedRegex hc
    | regex h hs => exact .regex h hs
    | function =>
      have := h2 _ _ _ _ rfl
      dsimp only at this
      omega
  calls := h.calls.grow (b' := { b with realNumerals := real' }) h.good (.refl _) (.refl _) rfl fun _ _ _ h => h
  checking := h.checking
  numerals := rfl }

/-- A name for a sort is new for both, and then stands for the same. -/
theorem addSort_ok {real : Bool} {scope : SortScope} {n : Nat} {items : List (String × Item)}
    {b b' : Builder}
    {x : String} {srt : Srt} {d : SortDef} {u : Unit} (hr : Agree real scope n items b)
    (hd : SameSort (some d) (some srt)) (h : Eremos.Reader.addSort x srt b = .ok (u, b')) :
    Agree real ((x, d) :: scope) n items b' ∧ b'.nodes = b.nodes ∧ b'.declaredSorts = b.declaredSorts ∧
      b'.scopes = b.scopes := by
  simp only [Eremos.Reader.addSort, bind_ok] at h
  obtain ⟨_, b1, hf, h⟩ := h
  obtain ⟨rfl, ht, hg⟩ := checkFreshSort_ok hf
  obtain rfl := modify_ok.mp h
  refine ⟨hr.sorted _ _ _ _ rfl ⟨hr.count, ?_, ?_⟩, rfl, rfl, rfl⟩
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
    Agree real ((x, .declared n) :: scope) (n + 1) items b' ∧ b'.nodes = b.nodes ∧ b'.scopes = b.scopes := by
  simp only [Eremos.Reader.declareSort, bind_ok, get_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, b1, h1, h⟩ := h
  obtain rfl := modify_ok.mp h
  rw [hr.count] at h1 ⊢
  obtain ⟨h2, h3, -, h4⟩ := addSort_ok hr (.declared n) h1
  exact ⟨h2.sorted _ _ _ _ rfl ⟨rfl, h2.sorts.2, h2.sorts.3⟩, h3, h4⟩

/-- **A defined sort is the same for both.** -/
theorem defineSort_ok {real : Bool} {scope : SortScope} {n : Nat} {items : List (String × Item)}
    {b b' : Builder} {x : String} {y : Sexp} {s s' : SortExpr} {u : Unit}
    (hr : Agree real scope n items b) (hy : SmtLib.Syntax.sort y = some s)
    (he : s.expand scope = some s')
    (h : (do Eremos.Reader.addSort x (← Eremos.Reader.readSort (ofSexp y)) : ReadM Unit) b =
      .ok (u, b')) :
    Agree real ((x, .defined [] s') :: scope) n items b' ∧ b'.nodes = b.nodes ∧ b'.scopes = b.scopes := by
  simp only [bind_ok] at h
  obtain ⟨srt, b1, h1, h⟩ := h
  obtain ⟨-, rfl⟩ := form _ h1
  obtain ⟨h2, h3, -, h4⟩ := addSort_ok hr
    (.defined s' srt fun T hT => (readSort_ok y hr.sorts hy (.inl he) hT h1).1) h
  exact ⟨h2, h3, h4⟩

end Noesis.EremosNames
