import DatatypeSyntax
import EremosSyntax

/-!
# The datatypes that Eremos reads

Eremos puts the datatypes of a block in an order in which each has a constructor that needs only
later ones. `orderBlock_ok` proves that this is the order that Noesis's `oneByOne` gives.
`readConstructors_ok` proves that both read the same constructors.
-/

namespace Noesis.EremosBlocks

set_option autoImplicit false

open Smtm SmtEval
open EremosNodes (bind_ok pure_ok malformed_ok)
open EremosTerms (oneByOne)
open Eremos (Field Fields Constructors Block Builder ReadM)
open Eremos.Reader (Declared)
open LogosTheories (ready)

/-! ## The datatypes of a block -/

/-- The fields of a constructor, without their names. -/
def fieldsOf (c : Declared) : Fields := c.fields.foldr (fun (_, f) fs => .cons f fs) .nil

def constructorsOf (cs : List Declared) : Constructors :=
  cs.foldr (fun c cs => .cons (fieldsOf c) cs) .nil

def blockOf (ds : List (String × List Declared)) : Block :=
  ds.foldr (init := .nil) fun (s, cs) b => .cons s (constructorsOf cs) b

/-- A datatype in Logos's terms. -/
def row (d : String × List Declared) : native_String × SmtDatatype :=
  (native_string_lit d.1, (constructorsOf d.2).toSmt)

theorem lit_inj {x y : String} (h : native_string_lit x = native_string_lit y) : x = y := by
  unfold native_string_lit at h
  exact String.ext (List.map_injective_iff.mpr (fun a b h => Char.ext (UInt32.toNat_inj.mp h)) h)

/-- What Eremos asks of a datatype before it takes it. -/
def isReady (names : String → Bool) (cs : List Declared) : Bool :=
  cs.any fun c => c.fields.all fun
    | (_, .inner n) => names n
    | _ => true

theorem ready_fields {placed : List (native_String × SmtDatatype)} {names : String → Bool}
    (h : ∀ n, names n = placed.any (·.1 = native_string_lit n)) : ∀ fs : List (String × Field),
    ready.fieldsReady placed (Fields.toSmt (fs.foldr (fun (_, f) fs => .cons f fs) .nil)) =
      fs.all fun
        | (_, .inner n) => names n
        | _ => true
  | [] => rfl
  | (_, f) :: fs => by
    rw [List.foldr_cons, List.all_cons, ← ready_fields h fs]
    cases f <;> simp [Fields.toSmt, Field.toSmt, ready.fieldsReady, h]

theorem ready_row {placed : List (native_String × SmtDatatype)} {names : String → Bool}
    (h : ∀ n, names n = placed.any (·.1 = native_string_lit n)) : ∀ cs : List Declared,
    ready placed (constructorsOf cs).toSmt = isReady names cs
  | [] => rfl
  | c :: cs => by
    have ih := ready_row h cs
    unfold isReady at ih ⊢
    rw [List.any_cons, ← ih, ← ready_fields h]
    rfl

/-- `names` are the names of the datatypes in `found`. -/
def Names (found : List (String × List Declared)) (names : Std.HashSet String) : Prop :=
  ∀ n, names.contains n = (found.map row).any (·.1 = native_string_lit n)

theorem names_insert {found : List (String × List Declared)} {names : Std.HashSet String}
    {d : String × List Declared} (h : Names found names) : Names (d :: found) (names.insert d.1) := by
  intro n
  rw [Std.HashSet.contains_insert, h n, List.map_cons, List.any_cons]
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact ⟨fun h => congrArg native_string_lit h, lit_inj⟩

/-! ## The loops -/

/-- A loop that ends has what it keeps. -/
theorem loop_reads {β : Type} (f : Unit → β → ReadM (ForInStep β)) (I Q : β → Prop) (m : β → Nat)
    (h : ∀ s, I s → ∀ b r b', f () s b = .ok (r, b') → b = b' ∧ match r with
      | .done t => Q t
      | .yield t => I t ∧ m t < m s) (l : Lean.Loop) (s : β) (hs : I s) {b b' : Builder} {t : β}
    (hr : (forIn l s f : ReadM β) b = .ok (t, b')) : b = b' ∧ Q t := by
  induction hk : m s using Nat.strongRecOn generalizing s b with
  | ind k ih =>
    change Lean.Loop.forIn l s f b = _ at hr
    rw [Lean.Loop.forIn_eq_of_monadTail] at hr
    obtain ⟨r, b1, h1, h2⟩ := bind_ok.mp hr
    obtain ⟨rfl, h3⟩ := h s hs b r b1 h1
    cases r with
    | done t' =>
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h2
      exact ⟨rfl, h3⟩
    | yield t' => exact ih (m t') (hk ▸ h3.2) t' h3.1 h2 rfl

/-- One round of the order. -/
theorem round_ok : ∀ {left found others : List (String × List Declared)} {names : Std.HashSet String}
    {f : String × List Declared → List (String × List Declared) × Std.HashSet String ×
      List (String × List Declared) → ReadM (ForInStep (List (String × List Declared) ×
        Std.HashSet String × List (String × List Declared)))}
    {r : List (String × List Declared) × Std.HashSet String × List (String × List Declared)}
    {b b' : Builder},
    (∀ d s, f d s = if isReady s.2.1.contains d.2 = true
      then pure (.yield (d :: s.1, s.2.1.insert d.1, s.2.2))
      else pure (.yield (s.1, s.2.1, d :: s.2.2))) → Names found names →
    forIn left (found, names, others) f b = .ok (r, b') →
    b = b' ∧ Names r.1 r.2.1 ∧ found.length ≤ r.1.length ∧ (left.map row).foldl oneByOne.step (found.map row, others.map row) =
        (r.1.map row, r.2.2.map row) ∧
      (r.2.2 ++ r.1).Perm (left ++ (others ++ found))
  | [], found, others, names, f, r, b, b', _, hn, h => by
    rw [List.forIn_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨rfl, hn, Nat.le_refl _, rfl, .refl _⟩
  | d :: left, found, others, names, f, r, b, b', hf, hn, h => by
    rw [List.forIn_cons, hf] at h
    obtain ⟨t, b1, h1, h⟩ := bind_ok.mp h
    have hready : ready (found.map row) (row d).2 = isReady names.contains d.2 := ready_row hn d.2
    rw [List.map_cons, List.foldl_cons, oneByOne.step, hready]
    split at h1
    · rename_i hr
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h1
      obtain ⟨rfl, h2, h5, h3, h4⟩ := round_ok hf (names_insert hn) h
      rw [ite_eq_left hr]
      exact ⟨rfl, h2, Nat.le_of_succ_le h5, h3, h4.trans ((List.perm_middle.append_left left).trans List.perm_middle |>.trans
        (by simp))⟩
    · rename_i hr
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h1
      obtain ⟨rfl, h2, h5, h3, h4⟩ := round_ok hf hn h
      rw [ite_eq_right hr]
      exact ⟨rfl, h2, h5, h3, h4.trans List.perm_middle⟩

theorem oneByOne_nil : ∀ (n : Nat) (placed : List (native_String × SmtDatatype)),
    oneByOne n placed [] = placed
  | 0, _ => rfl
  | n + 1, placed => oneByOne_nil n placed

/-- **Eremos orders a block as Noesis does.** -/
theorem orderBlock_ok {ds found : List (String × List Declared)} {b b' : Builder}
    (h : Eremos.Reader.orderBlock ds b = .ok (found, b')) :
    b = b' ∧ found.map row = oneByOne ds.length [] (ds.map row) ∧ found.Perm ds := by
  unfold Eremos.Reader.orderBlock at h
  obtain ⟨s, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := pure_ok.mp h
  refine loop_reads _
    (fun s => Names s.2.1 s.2.2 ∧ (s.1 ++ s.2.1).Perm ds ∧ ∃ k, s.1.length ≤ k ∧
      oneByOne k (s.2.1.map row) (s.1.map row) = oneByOne ds.length [] (ds.map row))
    (fun s => s.2.1.map row = oneByOne ds.length [] (ds.map row) ∧ s.2.1.Perm ds)
    (fun s => s.1.length) ?_ _ _ ⟨fun n => by simp, by simp, _, Nat.le_refl _, rfl⟩ h1
  rintro ⟨left, found, names⟩ ⟨hn, hp, k, hk, ho⟩ b r b' h
  dsimp only at hn hp hk ho h
  split at h
  · rename_i hl
    obtain ⟨t, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, h2, h5, h3, h4⟩ := round_ok (others := []) (fun d s => rfl) hn h1
    obtain ⟨found', names', others⟩ := t
    dsimp only at h2 h3 h4 h5 h
    rw [List.map_nil] at h3
    split at h
    · obtain ⟨_, _, h, -⟩ := bind_ok.mp h
      exact (malformed_ok.mp h).elim
    rename_i hne
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    -- A round takes at least one, or Eremos refuses the block.
    have hlen : others.length < left.length := by
      have := h4.length_eq
      simp only [List.length_append, List.length_nil, Nat.zero_add] at this
      simp only [beq_iff_eq] at hne
      omega
    refine ⟨rfl, ⟨h2, ((List.reverse_perm _).append_right _).trans (h4.trans hp), ?_⟩, by simpa using hlen⟩
    cases k with
    | zero => omega
    | succ k =>
      refine ⟨k, by simp only [List.length_reverse]; omega, ?_⟩
      rw [← ho, oneByOne, h3, List.map_reverse]
  · rename_i hl
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    obtain rfl : left = [] := by simpa using hl
    rw [List.map_nil, oneByOne_nil] at ho
    exact ⟨rfl, ho, hp⟩

/-! ## The fields -/

open LogosTheories (datatypeName)
open EremosLexer (atomOf ofSexp ofSexps ofSexps_eq)
open EremosSorts (SortNames SameSort readSort_ok ofSexp_symbol theorySorts)
open EremosNodes (unsupported_ok)
open EremosSyntax (ofSexp_list ofSexp_atom ofSexps_cons ofSexps_nil)
open SmtLib (symbolName)
open SmtLib.Syntax (SortExpr SortScope)
open DatatypeSyntax (RawConstructor RawDatatype rawFields rawConstructors rawBlock rawBodies FieldReads defines)
open Eremos (Srt)

attribute [local instance] EremosWords.style

theorem fieldOf_toSmt : ∀ s : Srt, (Eremos.Reader.readConstructors.fieldOf s).toSmt = s.toSmt
  | .array s t => by
    simp only [Eremos.Reader.readConstructors.fieldOf, Field.toSmt, Srt.toSmt, fieldOf_toSmt s, fieldOf_toSmt t]
  | .bool | .int | .real | .string | .word _ | .declared _ | .datatype _ => by
    simp [Eremos.Reader.readConstructors.fieldOf, Field.toSmt, Srt.toSmt]

theorem lookup_defines (names : List String) (sort : String → SortExpr) (scope : SortScope) (x : String) :
    (defines names sort ++ scope).lookup x = if x ∈ names then some (.defined [] (sort x)) else scope.lookup x := by
  induction names with
  | nil => simp [defines]
  | cons y ys ih =>
    rw [defines, List.map_cons, List.cons_append, List.lookup_cons]
    by_cases h : x = y
    · subst h; simp
    · have : (x == y) = false := by simpa using h
      rw [this]
      simp only [List.mem_cons, h, false_or]
      exact ih

/-- Eremos does not know the names of a block while it reads the fields. -/
theorem names_inner {scope : SortScope} {n : Nat} {b : Builder} {names : List String} (h : SortNames scope n b)
    (hn : ∀ x ∈ names, x ∉ theorySorts ∧ b.sortNames[x]? = none) :
    SortNames (defines names .member ++ scope) n b where
  count := h.count
  names x := by
    rw [lookup_defines]
    split
    · rename_i hx
      rw [(hn x hx).2]
      exact .unknown _
    · exact h.names x
  theory x hx := by
    rw [lookup_defines, ite_eq_right fun h => (hn x h).1 hx]
    exact h.theory x hx

/-- Logos's name for a datatype is the symbol itself, if it needs no bars and starts with no dot. -/
def PlainName (x : String) : Prop := datatypeName x = native_string_lit x

theorem readField_ok {scope : SortScope} {n : Nat} {b b' : Builder} {names : List String} {f : String × Sexp}
    {T : SmtType} {fld : Field} (h : SortNames scope n b)
    (hn : ∀ x ∈ names, x ∉ theorySorts ∧ b.sortNames[x]? = none) (hp : ∀ x ∈ names, PlainName x)
    (hr : Eremos.Reader.readConstructors.readField names (ofSexp f.2) b = .ok (fld, b'))
    (hf : FieldReads (defines names .member ++ scope) f T) : T = fld.toSmt ∧ b = b' := by
  obtain ⟨s, s', h1, h2, h3⟩ := hf
  have other (hr : (return Eremos.Reader.readConstructors.fieldOf (← Eremos.Reader.readSort (ofSexp f.2)) : ReadM Field) b =
      .ok (fld, b')) : T = fld.toSmt ∧ b = b' := by
    obtain ⟨srt, b1, h4, h5⟩ := bind_ok.mp hr
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h5
    rw [fieldOf_toSmt]
    exact readSort_ok f.2 (names_inner h hn) h1 (.inl h2) h3 h4
  by_cases hx : ∃ x ∈ names, ofSexp f.2 = .symbol x
  · obtain ⟨x, hi, hx⟩ := hx
    rw [hx] at hr
    have hc : names.contains x = true := by simpa using hi
    simp only [Eremos.Reader.readConstructors.readField, hc, ite_true] at hr
    obtain ⟨rfl, rfl⟩ := pure_ok.mp hr
    obtain ⟨a, ha, hsym⟩ := ofSexp_symbol hx
    rw [ha] at h1
    simp only [SmtLib.Syntax.sort, Option.map_eq_map, Option.map_eq_some_iff] at h1
    obtain ⟨a', ha', rfl⟩ := h1
    obtain ⟨rfl, k, hk⟩ := ReaderSyntax.symbol_ok ha'
    obtain rfl := hsym k hk
    simp only [SortExpr.expand, hk, Option.bind_eq_bind, Option.bind_some, lookup_defines, hi, ite_true,
      Option.some.injEq] at h2
    subst h2
    refine ⟨?_, rfl⟩
    simp only [LogosTheories.readSort, Option.some.injEq] at h3
    rw [← h3, hp k hi]
    rfl
  · refine other ?_
    unfold Eremos.Reader.readConstructors.readField at hr
    cases ho : ofSexp f.2 <;> rw [ho] at hr <;> try exact hr
    rename_i x
    have hc : names.contains x = false := by
      simp only [List.contains_eq_mem, decide_eq_false_iff_not]
      exact fun hi => hx ⟨x, hi, ho⟩
    simpa only [hc, Bool.false_eq_true, ite_false] using hr

/-! ## The constructors -/

/-- Eremos reads the field `f` as `g`. -/
def SameField (scope : SortScope) (names : List String) (f : String × Sexp) (g : String × Field) : Prop :=
  atomOf f.1.toList = .symbol g.1 ∧ ∀ T, FieldReads (defines names .member ++ scope) f T → T = g.2.toSmt

def SameConstructor (scope : SortScope) (names : List String) (c : RawConstructor) (d : Declared) : Prop :=
  atomOf c.1.toList = .symbol d.name ∧ List.Forall₂ (SameField scope names) c.2 d.fields

variable {scope : SortScope} {n : Nat} {names : List String}

theorem readField_same {t : Eremos.Sexp} {b b' : Builder} {fld : Field}
    (h : Eremos.Reader.readConstructors.readField names t b = .ok (fld, b')) : b = b' := by
  have other (h : (return Eremos.Reader.readConstructors.fieldOf (← Eremos.Reader.readSort t) : ReadM Field) b =
      .ok (fld, b')) : b = b' := by
    obtain ⟨srt, b1, h1, h2⟩ := bind_ok.mp h
    exact (EremosSorts.form _ h1).2.trans (pure_ok.mp h2).2
  unfold Eremos.Reader.readConstructors.readField at h
  cases t <;> try exact other h
  rename_i x
  by_cases hc : names.contains x = true
  · simp only [hc, ite_true] at h
    exact (pure_ok.mp h).2
  · simp only [hc, Bool.false_eq_true, ite_false] at h
    exact other h

/-- A field, as Eremos reads it. -/
def fieldPart (names : List String) (c : String) : Eremos.Sexp → ReadM (String × Field)
  | .list [.symbol s, srt] => return (s, ← Eremos.Reader.readConstructors.readField names srt)
  | _ => Eremos.Reader.malformed s!"expected a field of {Eremos.Sexp.quote c}"

theorem fieldPart_ok {c : String} {t : Eremos.Sexp} {b b' : Builder} {g : String × Field}
    (h : fieldPart names c t b = .ok (g, b')) : ∃ srt, t = .list [.symbol g.1, srt] ∧
      Eremos.Reader.readConstructors.readField names srt b = .ok (g.2, b') := by
  unfold fieldPart at h
  split at h
  · obtain ⟨fld, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨_, rfl, h1⟩
  · exact (malformed_ok.mp h).elim

theorem readFields_ok {c : String} {b : Builder} (hs : SortNames scope n b)
    (hn : ∀ x ∈ names, x ∉ theorySorts ∧ b.sortNames[x]? = none) (hp : ∀ x ∈ names, PlainName x) :
    ∀ {xs : List Sexp} {b' : Builder} {gs : List (String × Field)},
    (ofSexps xs).mapM (fieldPart names c) b = .ok (gs, b') →
    ∃ fs, rawFields xs = some fs ∧ List.Forall₂ (SameField scope names) fs gs ∧ b = b'
  | [], b', gs, hr => by
    rw [ofSexps, List.mapM_nil] at hr
    obtain ⟨rfl, rfl⟩ := pure_ok.mp hr
    exact ⟨[], rfl, .nil, rfl⟩
  | x :: xs, b', gs, hr => by
    rw [ofSexps, List.mapM_cons] at hr
    obtain ⟨g, b1, h1, hr⟩ := bind_ok.mp hr
    obtain ⟨gs, b2, h2, hr⟩ := bind_ok.mp hr
    obtain ⟨rfl, rfl⟩ := pure_ok.mp hr
    obtain ⟨srt, hx, hf⟩ := fieldPart_ok h1
    obtain ⟨us, rfl, hus⟩ := ofSexp_list hx
    obtain ⟨u, us, rfl, hu, hus⟩ := ofSexps_cons hus
    obtain ⟨y, us, rfl, rfl, hnil⟩ := ofSexps_cons hus
    obtain rfl := ofSexps_nil hnil
    obtain ⟨a, rfl, ha⟩ := ofSexp_atom hu (by simp)
    obtain rfl := readField_same hf
    obtain ⟨fs, h3, h4, rfl⟩ := readFields_ok hs hn hp h2
    exact ⟨(a, y) :: fs, by simp [rawFields, h3],
      .cons ⟨ha, fun T hT => (readField_ok (f := (a, y)) hs hn hp hf hT).1⟩ h4, rfl⟩

/-- A constructor, as Eremos reads it. -/
def constructorPart (names : List String) : Eremos.Sexp → ReadM Declared
  | .list (.symbol c :: fields) => return { name := c, fields := ← fields.mapM (fieldPart names c) }
  | _ => Eremos.Reader.malformed "expected a constructor"

theorem readParts_ok {b : Builder} (hs : SortNames scope n b)
    (hn : ∀ x ∈ names, x ∉ theorySorts ∧ b.sortNames[x]? = none) (hp : ∀ x ∈ names, PlainName x) :
    ∀ {xs : List Sexp} {b' : Builder} {ds : List Declared},
    (ofSexps xs).mapM (constructorPart names) b = .ok (ds, b') →
    ∃ cs, rawConstructors xs = some cs ∧ List.Forall₂ (SameConstructor scope names) cs ds ∧ b = b'
  | [], b', ds, hr => by
    rw [ofSexps, List.mapM_nil] at hr
    obtain ⟨rfl, rfl⟩ := pure_ok.mp hr
    exact ⟨[], rfl, .nil, rfl⟩
  | x :: xs, b', ds, hr => by
    rw [ofSexps, List.mapM_cons] at hr
    obtain ⟨d, b1, h1, hr⟩ := bind_ok.mp hr
    obtain ⟨ds, b2, h2, hr⟩ := bind_ok.mp hr
    obtain ⟨rfl, rfl⟩ := pure_ok.mp hr
    generalize hx : ofSexp x = t at h1
    unfold constructorPart at h1
    split at h1
    · rename_i c fields
      obtain ⟨gs, b3, h3, h1⟩ := bind_ok.mp h1
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h1
      obtain ⟨us, rfl, hus⟩ := ofSexp_list hx
      obtain ⟨u, us, rfl, hu, rfl⟩ := ofSexps_cons hus
      obtain ⟨a, rfl, ha⟩ := ofSexp_atom hu (by simp)
      obtain ⟨fs, h4, h5, rfl⟩ := readFields_ok hs hn hp h3
      obtain ⟨cs, h6, h7, rfl⟩ := readParts_ok hs hn hp h2
      exact ⟨(a, fs) :: cs, by simp [rawConstructors, h4, h6], .cons ⟨ha, h5⟩ h7, rfl⟩
    · exact (malformed_ok.mp h1).elim

/-- **Both read the same constructors of a datatype.** -/
theorem readConstructors_ok {b b' : Builder} {x : Sexp} {ds : List Declared} (hs : SortNames scope n b)
    (hn : ∀ x ∈ names, x ∉ theorySorts ∧ b.sortNames[x]? = none) (hp : ∀ x ∈ names, PlainName x)
    (h : Eremos.Reader.readConstructors names (ofSexp x) b = .ok (ds, b')) :
    ∃ xs cs, x = .expr xs ∧ rawConstructors xs = some cs ∧
      List.Forall₂ (SameConstructor scope names) cs ds ∧ b = b' := by
  generalize hx : ofSexp x = t at h
  unfold Eremos.Reader.readConstructors at h
  split at h
  · exact (unsupported_ok.mp h).elim
  · exact (malformed_ok.mp h).elim
  · obtain ⟨xs, rfl, rfl⟩ := ofSexp_list hx
    obtain ⟨cs, h1, h2, h3⟩ := readParts_ok (names := names) hs hn hp h
    exact ⟨xs, cs, rfl, h1, h2, h3⟩
  · exact (malformed_ok.mp h).elim

/-! ## The sort of a datatype -/

/-- Eremos reads the datatype `r` as `d`. -/
def SameDatatype (scope : SortScope) (names : List String) (r : RawDatatype) (d : String × List Declared) : Prop :=
  atomOf r.1.toList = .symbol d.1 ∧ List.Forall₂ (SameConstructor scope names) r.2 d.2

theorem blockOf_toSmt : ∀ ds : List (String × List Declared),
    (blockOf ds).toSmt = (ds.map row).foldr (fun d => .cons d.1 d.2) .nil
  | [] => rfl
  | d :: ds => by
    rw [List.map_cons, List.foldr_cons, ← blockOf_toSmt ds]
    rfl

theorem fields_toSmt {fs : List (String × Sexp)} {gs : List (String × Field)} {Ts : List SmtType}
    (h1 : List.Forall₂ (SameField scope names) fs gs)
    (h2 : List.Forall₂ (FieldReads (defines names .member ++ scope)) fs Ts) :
    Ts.foldr .cons .unit = (Fields.toSmt (gs.foldr (fun (_, f) fs => .cons f fs) .nil)) := by
  induction h1 generalizing Ts with
  | nil => cases h2; rfl
  | cons h3 _ ih =>
    cases h2 with
    | cons h4 h5 =>
      rw [List.foldr_cons, List.foldr_cons, ih h5, h3.2 _ h4]
      rfl

theorem constructors_toSmt {cs : List RawConstructor} {ds : List Declared} {Tss : List (List SmtType)}
    (h1 : List.Forall₂ (SameConstructor scope names) cs ds)
    (h2 : List.Forall₂ (fun (c : RawConstructor) Ts => List.Forall₂ (FieldReads (defines names .member ++ scope)) c.2 Ts)
      cs Tss) :
    Tss.foldr (fun Ts r => .sum (Ts.foldr .cons .unit) r) .null = (constructorsOf ds).toSmt := by
  induction h1 generalizing Tss with
  | nil => cases h2; rfl
  | cons h3 _ ih =>
    cases h2 with
    | cons h4 h5 =>
      rw [List.foldr_cons, ih h5, fields_toSmt h3.2 h4]
      rfl

theorem rows_ok {rs : List RawDatatype} {ds : List (String × List Declared)}
    {sorts : List (String × List (List SortExpr))} {Tsss : List (List (List SmtType))}
    (h1 : List.Forall₂ (SameDatatype scope names) rs ds) (hp : ∀ d ∈ ds, PlainName d.1)
    (h2 : List.Forall₂ (fun d Tss => List.Forall₂ (fun (c : RawConstructor) Ts =>
      List.Forall₂ (FieldReads (defines names .member ++ scope)) c.2 Ts) d.2 Tss) rs Tsss)
    (h3 : List.Forall₂ (fun (d : RawDatatype) s => symbolName d.1 = some s.1) rs sorts) :
    ((sorts.zip Tsss).map fun d => (datatypeName d.1.1,
      d.2.foldr (fun Ts r => .sum (Ts.foldr .cons .unit) r) SmtDatatype.null)) = ds.map row := by
  induction h1 generalizing Tsss sorts with
  | nil => cases h2; cases h3; rfl
  | cons h4 _ ih =>
    cases h2 with
    | cons h5 h6 =>
      cases h3 with
      | cons h7 h8 =>
        rw [List.zip_cons_cons, List.map_cons, List.map_cons, ih (fun d h => hp d (by simp [h])) h6 h8,
          constructors_toSmt h4.2 h5, EremosSyntax.name_eq h4.1 h7, hp _ (by simp)]
        rfl

/-- **A datatype has the same sort for both.** -/
theorem datatype_ok {rs : List RawDatatype} {ds found : List (String × List Declared)}
    {block : List SmtLib.Syntax.Datatype} {sorts : List (String × List (List SortExpr))} {b b' : Builder}
    {x : String} {T : SmtType} (h1 : List.Forall₂ (SameDatatype scope names) rs ds)
    (hp : ∀ d ∈ ds, PlainName d.1) (hx : PlainName x)
    (h2 : List.Forall₂ (DatatypeSyntax.IsDatatype (defines names .member ++ scope)) rs block)
    (h3 : SmtLib.Syntax.blockSorts block = some sorts)
    (ho : Eremos.Reader.orderBlock ds b = .ok (found, b'))
    (h : LogosTheories.readSort (.datatype x sorts) = some T) :
    T = .Datatype (native_string_lit x) (blockOf found).toSmt := by
  obtain ⟨rows, h4, rfl⟩ := DatatypeSyntax.read_datatype h
  obtain ⟨Tsss, h5, rfl⟩ := DatatypeSyntax.read_block h4
  obtain ⟨h6, h7⟩ := DatatypeSyntax.block_fields h2 h3 h5
  rw [rows_ok h1 hp h6 h7, hx, blockOf_toSmt, (orderBlock_ok ho).2.1]
  congr 2
  change oneByOne (ds.map row).length [] (ds.map row) = _
  rw [List.length_map]

end Noesis.EremosBlocks
