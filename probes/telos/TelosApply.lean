import TelosTable

/-!
# How Telos applies operators

`operators_right` says that for each operator the node `opNode` has the term that Noesis reads.
Here we show that Telos's reader builds that node.
-/

namespace Noesis.TelosApply

set_option autoImplicit false

open Telos (Node Op Kind TypeNode)
open Telos.Frontend SmtOps
open Telos.Frontend.Elab (M assemble opApp opTable resolveOp mkApp)
open TelosState TelosNodes TelosOperators TelosTable
open TelosTables (Keeps)
open LogosTheories (Builder)

variable {W : Whole} {E : Env W}

/-! ## The table -/

theorem table_step {ds : List Decl} : ∀ {m : Std.HashMap String (Array Decl)} {before : List Decl},
    (∀ x : String, m[x]? = if before.filter (·.name == x) = [] then none
      else some (before.filter (·.name == x)).toArray) →
    ∀ x : String, (ds.foldl (fun m d => m.insert d.name ((m.getD d.name #[]).push d)) m)[x]? =
      if (before ++ ds).filter (·.name == x) = [] then none
      else some ((before ++ ds).filter (·.name == x)).toArray := by
  induction ds with
  | nil => intro m before h x; simpa using h x
  | cons d ds ih =>
    intro m before h x
    rw [List.foldl_cons, ih (before := before ++ [d]) _ x]
    · simp
    intro y
    rw [Std.HashMap.getElem?_insert, List.filter_append]
    by_cases hy : d.name = y
    · subst hy
      have : m.getD d.name #[] = (before.filter (·.name == d.name)).toArray := by
        rw [Std.HashMap.getD_eq_getD_getElem?, h]
        split
        · rename_i h; rw [h]; rfl
        · rfl
      rw [this]
      simp
    · simp [hy, h y]

theorem opTable_look (x : String) : opTable[x]? = if look x = [] then none else some (look x).toArray := by
  unfold opTable look
  rw [← Array.foldl_toList]
  exact table_step (before := []) (by simp) x

/-! ## Combining arguments -/

theorem yields_foldlM {α : Type} {f : Node → α → M Node} {g : Node → α → Node}
    (h : ∀ a b, Yields E (f a b) (· = g a b)) : ∀ (l : List α) (a : Node), (hk : ∀ a b, Keeps (f a b) := by keeps) →
    Yields E (l.foldlM f a) (· = l.foldl g a)
  | [], a, _ => by rw [List.foldlM_nil]; exact yields_pure rfl
  | b :: l, a, hk => by
    rw [List.foldlM_cons, List.foldl_cons]
    exact (h a b).bind (fun _ h' => h' ▸ yields_foldlM h l _ hk) fun _ => TelosTables.holds_foldlM hk

theorem yields_foldrM {α : Type} {f : α → Node → M Node} {g : α → Node → Node}
    (h : ∀ a b, Yields E (f a b) (· = g a b)) : ∀ (l : List α) (a : Node), (hk : ∀ a b, Keeps (f a b) := by keeps) →
    Yields E (l.foldrM f a) (· = l.foldr g a)
  | [], a, _ => by rw [List.foldrM_nil]; exact yields_pure rfl
  | b :: l, a, hk => by
    rw [List.foldrM_cons, List.foldr_cons]
    exact (yields_foldrM h l a hk).bind (fun _ h' => h' ▸ h b _) fun _ => hk _ _

theorem rightAssoc_foldr {f : Node → Node → Node} : ∀ (cs : List Node) (a z : Node),
    LogosTheories.rightAssoc f (a :: cs ++ [z]) = some ((a :: cs).foldr f z)
  | [], a, z => rfl
  | b :: cs, a, z => by
    have := rightAssoc_foldr (f := f) cs b z
    cases cs with
    | nil => rfl
    | cons c cs =>
      change (LogosTheories.rightAssoc f (b :: c :: cs ++ [z])).map (f a) = _
      rw [this]; rfl

theorem yields_guard {α : Type} {c : Prop} [Decidable c] {e : String} {f : PUnit → M α} {x : M α}
    {P : α → Prop} (h : ¬c → Yields E x P) : Yields E (if c then throw e >>= f else x) P :=
  yields_ite (fun _ _ hs _ => hs) h

theorem yields_assemble (name : String) (ar : Arity) (k : Kind) (cs : Array Node) :
    Yields E (assemble name ar k cs) (fun n => combine ar k cs.toList = some n) := by
  obtain ⟨cs⟩ := cs
  unfold assemble combine combineWith
  cases ar with
  | exact m =>
    dsimp only
    refine yields_guard fun hl => (yields_mkApp _ _).mono fun n h => ?_
    have hl : cs.length = m := by simpa using hl
    simp [hl, h]
  | rightAssocNil | argList =>
    dsimp only
    refine yields_ite (fun _ => (yields_throw (P := fun _ => False)).bind fun _ h => h.elim) fun hl =>
      (yields_mkApp _ _).mono fun n h => ?_
    have hl : ¬cs.length < 2 := by simpa using hl
    simp [hl, h]
  | leftAssoc =>
    dsimp only
    cases cs with
    | nil => exact yields_throw
    | cons a cs =>
      refine yields_guard fun hl => ?_
      cases cs with
      | nil => exact absurd (by simp) hl
      | cons b cs =>
        rw [← Array.foldlM_toList]
        refine (yields_foldlM (g := fun a b => castNode (.kind k) [a, b].toArray)
          (fun a b => yields_mkApp _ _) _ _).mono fun n h => ?_
        simp only [LogosTheories.leftAssoc, h]
        simp
        rfl
  | rightAssoc =>
    dsimp only
    rcases List.eq_nil_or_concat cs with rfl | ⟨cs, z, rfl⟩
    · exact yields_throw
    · have h1 : (⟨cs.concat z⟩ : Array Node).back? = some z := by simp
      have h2 : (⟨cs.concat z⟩ : Array Node).pop = ⟨cs⟩ := by simp
      rw [h1, h2]
      refine yields_guard fun hl => ?_
      cases cs with
      | nil => exact absurd (by simp) hl
      | cons a cs =>
        rw [← Array.foldrM_toList]
        refine (yields_foldrM (g := fun a b => castNode (.kind k) [a, b].toArray)
          (fun a b => yields_mkApp _ _) _ _).mono fun n h => ?_
        rw [h, List.concat_eq_append]
        exact rightAssoc_foldr (f := fun a b => castNode (.kind k) [a, b].toArray) cs a z
  | chainable =>
    dsimp only
    refine yields_guard fun hl => ?_
    rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · exact absurd (by simp) hl
    · exact absurd (by simp) hl
    · exact (yields_mkApp _ _).mono fun n h => by simp [h]
    · rw [ite_eq_right (by simp)]
      refine (yields_mapArray (g := fun i => castNode (.kind k)
        #[(⟨a :: b :: c :: rest⟩ : Array Node)[i]!, (⟨a :: b :: c :: rest⟩ : Array Node)[i + 1]!])
        fun i => yields_mkApp _ _).bind fun steps h => ?_
      refine (yields_mkApp _ _).mono fun n h' => ?_
      rw [h', h]
      refine congrArg some (congrArg (Node.app (.kind .AND)) ?_)
      apply Array.ext
      · simp
      · intro i h1 h2
        simp only [List.size_toArray, List.length_zipWith, List.length_cons] at h1
        have h3 : i < (a :: b :: c :: rest).length := by simp; omega
        have h4 : i + 1 < (a :: b :: c :: rest).length := by simp; omega
        simp only [List.getElem_toArray, List.getElem_zipWith, Array.getElem_map, List.getElem_range]
        rw [getElem!_pos _ _ (by simpa using h3), getElem!_pos _ _ (by simpa using h4)]
        rfl

/-! ## Operators -/

/-- A declaration that `headNode` covers. -/
def isPlain (d : Decl) : Bool :=
  d.indexArity == 0 && match d.head with
    | .bool _ => d.arity == .exact 0
    | .kind _ => true
    | _ => false

theorem yields_opApp (upto : Nat) (name : String) {d : Decl} (hd : isPlain d = true) (it : M (List Node))
    (cs : Array Node) :
    Yields E (opApp upto name d #[] it cs) (fun n => headNode d cs.toList = some n) := by
  obtain ⟨_, _, ar, head⟩ := d
  unfold opApp headNode
  cases head with
  | bool b =>
    dsimp only
    obtain ⟨cs⟩ := cs
    refine yields_ite (fun h => (yields_intern _).mono fun n hn => ?_) fun _ => yields_throw
    rw [hn, ite_eq_left (by simpa using h)]
  | kind k => exact yields_assemble name ar k cs
  | _ => simp [isPlain] at hd

/-- Each operator that Noesis reads has only declarations that `headNode` covers. -/
theorem builders_plain : letI := TelosTheories.style
    ∀ x ∈ LogosTheories.builders.map (·.1), x ≠ "tuple" → (look x).all isPlain = true := by
  decide +kernel

theorem builder_plain {x : String} {g : Builder} (h : TelosTheories.builder x = some g) (hx : x ≠ "tuple") :
    ∀ d ∈ look x, isPlain d = true := by
  obtain ⟨g', h1, -⟩ := Option.map_eq_some_iff.mp h
  exact List.all_eq_true.mp (builders_plain x (List.mem_map.mpr ⟨_, mem_of_lookup h1, rfl⟩) hx)

theorem orElse_left {α : Type} {a b : Option α} {c : α} (h : a = some c) : (a <|> b) = some c := by
  subst h; rfl

/-- What a symbol without arguments stands for if it is not declared. -/
theorem yields_opAtom (upto : Nat) (name x : String) (hx : ∀ d ∈ look x, isPlain d = true) :
    Yields E (match opTable[x]? with
      | some ds =>
        let ds := ds.filter (·.indexArity == 0)
        match ds.find? (fun d => d.arity == SmtOps.Arity.exact 0) <|> ds[0]? with
        | some d => some <$> opApp upto name d #[] (pure []) #[]
        | none => pure none
      | none => pure none)
      (fun o => ∀ n, o = some n → opNode x [] = some n) := by
  rw [opTable_look]
  by_cases hl : look x = []
  · rw [ite_eq_left hl]
    exact yields_pure (by simp)
  rw [ite_eq_right hl]
  dsimp only
  have hf : (look x).toArray.filter (·.indexArity == 0) = (look x).toArray := by
    rw [Array.filter_eq_self]
    intro d hd
    have := hx d (by simpa using hd)
    simp only [isPlain, Bool.and_eq_true] at this
    exact this.1
  rw [hf]
  split
  · rename_i d hd
    have hm : d ∈ look x := by
      rcases orElse_some hd with h | h
      · simpa using Array.mem_of_find?_eq_some h
      · simpa using Array.mem_of_getElem? h
    refine ((yields_opApp upto name (hx d hm) _ _).mono fun n hn m hm => ?_).map
    obtain rfl := Option.some.inj hm
    -- Only a constant takes no arguments.
    have h0 : d.arity = .exact 0 := by
      have hp := hx d ‹_›
      obtain ⟨_, _, ar, head⟩ := d
      cases head with
      | bool b =>
        have : (ar == .exact 0) = true := (by simpa [isPlain] using hp : _ ∧ _).2
        cases ar with
        | exact m => exact congrArg Arity.exact (eq_of_beq (α := Nat) this)
        | _ => contradiction
      | kind k =>
        dsimp only [headNode, combine, combineWith] at hn
        cases ar with
        | exact m =>
          by_cases h : m = 0
          · rw [h]
          · simp [Ne.symm h] at hn
        | _ => simp [LogosTheories.leftAssoc, LogosTheories.rightAssoc] at hn
      | _ => simp [isPlain] at hp
    have he : (look x).toArray.find? (fun d => d.arity == .exact 0) = some d := by
      cases h : (look x).toArray.find? (fun d => d.arity == .exact 0) with
      | some d' =>
        rw [h] at hd
        exact hd
      | none =>
        rw [Array.find?_eq_none] at h
        exact absurd (by rw [h0]; rfl) (h d (by simpa using ‹d ∈ look x›))
    have hr : resolveOp (look x).toArray 0 0 = some d := by
      unfold resolveOp
      dsimp only
      rw [hf]
      have : (fun d : Decl => match d.arity with | .exact n => n == 0 | _ => false) =
          fun d => d.arity == .exact 0 := by
        funext d
        cases d.arity <;> rfl
      have he' := (congrArg (fun p => (look x).toArray.find? p) this).trans he
      exact orElse_left he'
    unfold opNode
    rw [show ([] : List Node).length = 0 from rfl, hr]
    exact hn
  · exact yields_pure (by simp)

theorem yields_op (upto : Nat) (name x : String) (hx : ∀ d ∈ look x, isPlain d = true) (cs : Array Node)
    {flat : Array Decl → M (Option Node)}
    (hflat : ∀ ds, ds.filter (fun d => d.indexArity > 0 && d.indexArity ≤ cs.size) = #[] →
      Yields E (flat ds) (fun _ => False)) :
    Yields E (match opTable[x]? with
      | none => pure none
      | some ds => match resolveOp ds 0 cs.size with
        | some d => some <$> opApp upto name d #[] (pure []) cs
        | none => flat ds)
      (fun o => ∀ n, o = some n → opNode x cs.toList = some n) := by
  rw [opTable_look]
  by_cases hl : look x = []
  · rw [ite_eq_left hl]
    exact yields_pure (by simp)
  rw [ite_eq_right hl]
  dsimp only
  split
  · rename_i d hd
    have hm : d ∈ look x := by
      unfold resolveOp at hd
      rcases orElse_some hd with h | h
      · simpa using (Array.mem_filter.mp (Array.mem_of_find?_eq_some h)).1
      · simpa using (Array.mem_filter.mp (Array.mem_of_find?_eq_some h)).1
    refine ((yields_opApp upto name (hx d hm) _ _).mono fun n hn m hm => ?_).map
    obtain rfl := Option.some.inj hm
    unfold opNode
    rw [show cs.toList.length = cs.size from rfl, hd]
    exact hn
  · refine (hflat _ ?_).mono fun _ h => h.elim
    rw [Array.filter_eq_empty_iff]
    intro d hd
    have := hx d (by simpa using hd)
    simp only [isPlain, Bool.and_eq_true, beq_iff_eq] at this
    simp [this.1]

/-! ## Operators with indices -/

def indexNode (k : Kind) (is : List Int) (cs : List Node) : Option Node :=
  if cs.length = 1 then some (.app (.indexed k is.toArray) cs.toArray) else none

theorem right_indexed {k : Kind} {is : List Int} {head : Eo.Term} {f : Smtm.SmtTerm → Smtm.SmtTerm}
    (hs : (Op.indexed k is.toArray).eoShape = .spine head (.exactly 1))
    (hf : ∀ a, __eo_to_smt (.Apply head a) = f (__eo_to_smt a))
    (hn : ∀ a i, f a ≠ .Numeral i) : Right (LogosTheories.unaryTerm f) (indexNode k is) := by
  intro cs Ts n T t' _ h _ ht
  unfold indexNode at h
  split at h <;> try contradiction
  rename_i hl
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hl
  obtain rfl := Option.some.inj h
  obtain rfl := Option.some.inj ht
  refine ⟨?_, fun i hi => absurd hi (hn _ i)⟩
  rw [toSmt_app, hs, Telos.AppShape.toEo]
  simp [Telos.Arity.accepts]
  exact hf _

/-- The operators that take indices for both. -/
def indexedNames : List String :=
  ["extract", "repeat", "zero_extend", "sign_extend", "rotate_left", "rotate_right", "int_to_bv", "int2bv",
    "re.^", "re.loop"]

theorem bv_none {x : String} {is : List String} (hx : ¬"bv".toList <+: x.toList) :
    LogosTheories.bvConstant x is = none := by
  have : x.startsWith "bv" = false := by
    rw [Bool.eq_false_iff, Ne, String.startsWith_string_iff]
    exact hx
  unfold LogosTheories.bvConstant
  split
  · rw [ite_eq_left (by simp [this])]
  · rfl

theorem numerals_length : ∀ {is : List String} {ns : List Int}, LogosTheories.numerals is = some ns →
    is.length = ns.length := by
  intro is ns h
  unfold LogosTheories.numerals at h
  induction is generalizing ns with
  | nil => simp at h; subst h; rfl
  | cons i is ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨n, -, ns', h, rfl⟩ := h
    simp [ih h]

set_option maxRecDepth 100000 in
theorem indexed_right {f x : String} {is : List String} {g : Builder} (hx : SmtLib.symbolName f = some x)
    (h : LogosTheories.indexedTerm f is = some g) (hw : x ∈ indexedNames) :
    ∃ k ns, look x = [⟨x, is.length, .exact 1, .indexed k⟩] ∧ LogosTheories.numerals is = some ns ∧
      Right g (indexNode k ns) := by
  unfold LogosTheories.indexedTerm at h
  rw [hx] at h
  simp only [Option.bind_eq_bind, Option.bind_some] at h
  have hl : ∀ {ns}, LogosTheories.numerals is = some ns → is.length = ns.length := numerals_length
  generalize hns : LogosTheories.numerals is = ns at h ⊢ hl
  simp only [indexedNames, List.mem_cons, List.not_mem_nil, or_false] at hw
  -- An operator with one index, and one with two.
  have one : ∀ {i : Int} {k : Kind} {head : Eo.Term} {f : Smtm.SmtTerm → Smtm.SmtTerm},
      ns = some [i] → look x = [⟨x, 1, .exact 1, .indexed k⟩] →
      (Op.indexed k [i].toArray).eoShape = .spine head (.exactly 1) →
      (∀ a, __eo_to_smt (.Apply head a) = f (__eo_to_smt a)) → (∀ a i, f a ≠ .Numeral i) →
      g = LogosTheories.unaryTerm f →
      ∃ k ns', look x = [⟨x, is.length, .exact 1, .indexed k⟩] ∧ ns = some ns' ∧ Right g (indexNode k ns') := by
    intro i k head f h1 h2 h3 h4 h5 h6
    subst h1 h6
    exact ⟨k, [i], by rw [hl rfl]; exact h2, rfl, right_indexed h3 h4 h5⟩
  have two : ∀ {i j : Int} {k : Kind} {head : Eo.Term} {f : Smtm.SmtTerm → Smtm.SmtTerm},
      ns = some [i, j] → look x = [⟨x, 2, .exact 1, .indexed k⟩] →
      (Op.indexed k [i, j].toArray).eoShape = .spine head (.exactly 1) →
      (∀ a, __eo_to_smt (.Apply head a) = f (__eo_to_smt a)) → (∀ a i, f a ≠ .Numeral i) →
      g = LogosTheories.unaryTerm f →
      ∃ k ns', look x = [⟨x, is.length, .exact 1, .indexed k⟩] ∧ ns = some ns' ∧ Right g (indexNode k ns') := by
    intro i j k head f h1 h2 h3 h4 h5 h6
    subst h1 h6
    exact ⟨k, [i, j], by rw [hl rfl]; exact h2, rfl, right_indexed h3 h4 h5⟩
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (split at h <;> try contradiction) <;>
    first
    | exact one rfl (by rfl) rfl (fun _ => rfl) (by simp) (Option.some.inj h).symm
    | exact two rfl (by rfl) rfl (fun _ => rfl) (by simp) (Option.some.inj h).symm
    | (rw [bv_none (by decide)] at h; contradiction)

end Noesis.TelosApply
