import TelosInputs
import TelosLexer
import SortDefinitions

/-!
# Telos writes out defined sorts as Noesis does

Telos keeps a `define-sort` as a macro, and expands it in the text of the later commands. For definitions
without parameters, that gives the text of `SortDefinitions.inlineFile`.
-/

namespace Noesis.TelosSortDefinitions

set_option autoImplicit false

open SmtLib (symbolName)
open Telos.Frontend (SortMacro expandSort expandSorted expandTermSorts expandSorts)
open Telos.Frontend.Elab (canon)
open ReaderSyntax TelosNames TelosInputs SortDefinitions
open TelosLexer (ofSexp ofSexps ofSexps_eq)

/-! ## The texts that the theorem covers -/

/-- Telos finds the name `a` where Noesis does. -/
def okAtom (a : String) : Bool :=
  match symbolName a with
  | some x => decide (Name x) && canon a == key x
  | none => false

mutual

def okSortText : Sexp → Bool
  | .atom a => a == "Bool" || okAtom a
  | .expr (.atom h :: args) => h == "_" || okSortTexts args
  | .expr _ => false

def okSortTexts : List Sexp → Bool
  | [] => true
  | x :: xs => okSortText x && okSortTexts xs

end

def okVarText : Sexp → Bool
  | .expr [_, s] => okSortText s
  | _ => true

/-- The variables of a quantifier with the parts `xs`, if it is one, and the sort in `(as c S)`. -/
def okBinder : List Sexp → Bool
  | [.atom "as", _, s] => okSortText s
  | [.atom q, .expr vs, _] => !(q == "forall" || q == "exists") || vs.all okVarText
  | _ => true

mutual

def okTermText : Sexp → Bool
  | .atom _ => true
  | .expr xs => okBinder xs && okTermTexts xs

def okTermTexts : List Sexp → Bool
  | [] => true
  | x :: xs => okTermText x && okTermTexts xs

end

/-- The commands that have no sorts. -/
def others : List String := ["declare-sort", "set-info", "set-option"]

/-- The commands of a script with defined sorts in which Telos finds them as Noesis does. -/
def okText (_ : Defs) : Sexp → Bool
  | .expr [.atom "define-sort", .atom a, .expr [], s] => okAtom a && symbolName a != some "Bool" && okSortText s
  | .expr [.atom "declare-const", _, s] => okSortText s
  | .expr [.atom "declare-fun", _, .expr ss, s] => okSortTexts ss && okSortText s
  | .expr [.atom "define-const", _, s, t] => okSortText s && okTermText t
  | .expr [.atom "define-fun", _, .expr ps, s, t] => ps.all okVarText && okSortText s && okTermText t
  | .expr [.atom "assert", t] => okTermText t
  | .expr (.atom c :: xs) => others.contains c && xs.all isAtom
  | _ => false

/-! ## The macros -/

/-- What Telos keeps of the definitions. -/
def macrosOf (ds : Defs) : List SortMacro := ds.map fun d => ⟨key d.1, [], ofSexp d.2⟩

variable {ds : Defs}

theorem find_macro {x : String} (hx : Name x) (hd : ∀ d ∈ ds, Name d.1) :
    (macrosOf ds).find? (·.name == key x) = (ds.lookup x).map fun b => ⟨key x, [], ofSexp b⟩ := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨y, b⟩ := d
    rw [macrosOf, List.map_cons, List.find?_cons, List.lookup_cons]
    by_cases hxy : x = y
    · subst hxy
      simp
    · have hk : key y ≠ key x := fun h => hxy (key_inj hx (hd _ (.head _)) h.symm)
      rw [beq_eq_false_iff_ne.mpr hxy, beq_eq_false_iff_ne.mpr hk]
      exact ih fun d h => hd d (.tail _ h)

/-- What the names of the definitions are. -/
def Named (ds : Defs) : Prop := ∀ d ∈ ds, Name d.1 ∧ d.1 ≠ "Bool"

/-- Telos has no macro for `Bool`. -/
theorem find_bool (hd : Named ds) : (macrosOf ds).find? (·.name == canon "Bool") = none ∧ ds.lookup "Bool" = none := by
  have hc : canon "Bool" = "Bool" := canon_plain (by decide) (by decide)
  constructor
  · rw [List.find?_eq_none, hc]
    intro m hm
    obtain ⟨d, h1, rfl⟩ := List.mem_map.mp hm
    have h2 := hd d h1
    intro he
    exact h2.2 (TelosDeclarations.key_bool h2.1 (by simpa using he))
  · by_contra hc
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hc
    obtain ⟨d, h1, h2⟩ : ∃ d ∈ ds, d.1 = "Bool" := by
      clear hd hc
      induction ds with
      | nil => contradiction
      | cons d ds ih =>
        rw [List.lookup_cons] at hb
        split at hb
        · rename_i h
          exact ⟨d, .head _, (eq_of_beq h).symm⟩
        · obtain ⟨d', h1, h2⟩ := ih hb
          exact ⟨d', .tail _ h1, h2⟩
    exact (hd d h1).2 h2

theorem okAtom_ok {a : String} (h : okAtom a = true) : ∃ x, symbolName a = some x ∧ Name x ∧ canon a = key x := by
  unfold okAtom at h
  split at h <;> try contradiction
  rename_i x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨x, hx, h.1, h.2⟩

/-- A loop over parts of a text. -/
theorem mapM_parts {α β γ : Type} {f : α → Except String β} {k : γ → α} {g : γ → β} : ∀ {xs : List γ} {ys : List β},
    (∀ x ∈ xs, ∀ y, f (k x) = .ok y → y = g x) → (xs.map k).mapM f = .ok ys → ys = xs.map g
  | [], ys, _, h => by cases h; rfl
  | x :: xs, ys, hf, h => by
    rw [List.map_cons, List.mapM_cons] at h
    cases h1 : f (k x) with
    | error e => rw [h1] at h; cases h
    | ok y =>
      rw [h1] at h
      cases h2 : (xs.map k).mapM f with
      | error e => simp [h2, bind, Except.bind] at h
      | ok ys' =>
        simp only [h2, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        rw [← h, List.map_cons, hf x (.head _) y h1, mapM_parts (fun x hx => hf x (.tail _ hx)) h2]

theorem attach_mapM {β : Type} (xs : List Telos.Sexp) (f : Telos.Sexp → Except String β) :
    (xs.attach.mapM fun ⟨x, _⟩ => f x) = xs.mapM f := by
  exact List.mapM_subtype (p := (· ∈ xs)) (l := xs.attach) (f := fun x => f x.1) (g := f) (fun _ _ => rfl) |>.trans
    (by rw [List.unattach_attach])

theorem inlineSorts_eq : ∀ xs, inlineSorts ds xs = xs.map (inlineSort ds)
  | [] => rfl
  | x :: xs => by rw [inlineSorts, inlineSorts_eq xs, List.map_cons]

theorem inlineTerms_eq : ∀ xs, inlineTerms ds xs = xs.map (inlineTerm ds)
  | [] => rfl
  | x :: xs => by rw [inlineTerms, inlineTerms_eq xs, List.map_cons]

theorem okSortTexts_mem : ∀ {xs : List Sexp}, okSortTexts xs = true → ∀ x ∈ xs, okSortText x = true
  | [], _, x, hx => by simp at hx
  | y :: ys, h, x, hx => by
    rw [okSortTexts, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact okSortTexts_mem h.2 x hx

theorem okTermTexts_mem : ∀ {xs : List Sexp}, okTermTexts xs = true → ∀ x ∈ xs, okTermText x = true
  | [], _, x, hx => by simp at hx
  | y :: ys, h, x, hx => by
    rw [okTermTexts, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact okTermTexts_mem h.2 x hx

theorem ok_bind {α β : Type} {x : Except String α} {f : α → Except String β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- **Telos expands the sorts of a sort as Noesis writes them out.** -/
theorem sort_below (hd : Named ds) : ∀ (n : Nat) (y : Sexp), sizeOf y < n → okSortText y = true → ∀ z,
    expandSort (macrosOf ds) (ofSexp y) = .ok z → z = ofSexp (inlineSort ds y) := by
  intro n
  induction n with
  | zero => intro y hn; omega
  | succ n ih =>
    intro y hn hok z hz
    cases y with
    | atom a =>
      rw [okSortText, Bool.or_eq_true, beq_iff_eq] at hok
      rcases hok with rfl | hok
      · have hb := find_bool hd
        rw [ofSexp, expandSort, hb.1] at hz
        cases hz
        rw [inlineSort, show symbolName "Bool" = some "Bool" by decide +kernel, Option.bind_some, hb.2]
        rfl
      obtain ⟨x, hx, hn, hc⟩ := okAtom_ok hok
      rw [ofSexp, expandSort, hc, find_macro hn fun d h => (hd d h).1] at hz
      rw [inlineSort, hx, Option.bind_some]
      cases hl : ds.lookup x with
      | none => rw [hl] at hz; cases hz; rfl
      | some b => rw [hl] at hz; cases hz; rfl
    | expr xs =>
      cases xs with
      | nil => simp [okSortText] at hok
      | cons h args =>
        cases h with
        | expr _ => simp [okSortText] at hok
        | atom h =>
          rw [ofSexp, ofSexps, ofSexp, expandSort] at hz
          rw [inlineSort]
          by_cases hu : h = "_"
          · subst hu
            cases hz
            rfl
          · rw [okSortText, Bool.or_eq_true, beq_iff_eq] at hok
            replace hok := hok.resolve_left hu
            simp only [beq_iff_eq, hu, ite_false] at hz ⊢
            obtain ⟨args', h1, hz⟩ := ok_bind hz
            rw [attach_mapM, ofSexps_eq] at h1
            have h2 := mapM_parts (g := fun x => ofSexp (inlineSort ds x)) (fun x hx => ih x (by
              have := List.sizeOf_lt_of_mem hx
              simp at hn; omega) (okSortTexts_mem hok x hx)) h1
            split at hz
            · -- A macro without parameters takes no arguments.
              rename_i m hm
              obtain ⟨d, -, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hm)
              cases hz
            · cases hz
              rw [ofSexp, ofSexps, ofSexp, ofSexps_eq, inlineSorts_eq, List.map_map, h2]
              rfl

theorem sort_expand (hd : Named ds) {y : Sexp} (h : okSortText y = true) {z : Telos.Sexp}
    (hz : expandSort (macrosOf ds) (ofSexp y) = .ok z) : z = ofSexp (inlineSort ds y) :=
  sort_below hd _ y (Nat.lt_succ_self _) h z hz

theorem vars_expand (hd : Named ds) {vs : List Sexp} (h : vs.all okVarText = true) {zs : List Telos.Sexp}
    (hz : expandSorted (macrosOf ds) (ofSexps vs) = .ok zs) : zs = ofSexps (vs.map (inlineVar ds)) := by
  rw [ofSexps_eq] at hz ⊢
  rw [List.map_map]
  refine mapM_parts (g := fun x => ofSexp (inlineVar ds x)) (fun v hv y hy => ?_) hz
  have hv := List.all_eq_true.mp h v hv
  rcases v with a | (_ | ⟨x, _ | ⟨s, _ | ⟨t, xs⟩⟩⟩)
  · cases hy; rfl
  · cases hy; rfl
  · cases hy; rfl
  · obtain ⟨s', h1, h2⟩ := ok_bind hy
    cases h2
    rw [sort_expand hd hv h1]
    rfl
  · cases hy; rfl

theorem term_below (hd : Named ds) : ∀ (n : Nat) (y : Sexp), sizeOf y < n → okTermText y = true → ∀ z,
    expandTermSorts (macrosOf ds) (ofSexp y) = .ok z → z = ofSexp (inlineTerm ds y) := by
  intro n
  induction n with
  | zero => intro y hn; omega
  | succ n ih =>
    intro y hn hok z hz
    cases y with
    | atom a =>
      rw [ofSexp, expandTermSorts] at hz
      cases hz
      rw [inlineTerm, ofSexp]
    | expr xs =>
      rw [okTermText, Bool.and_eq_true] at hok
      rw [ofSexp, expandTermSorts] at hz
      obtain ⟨ys, h1, hz⟩ := ok_bind hz
      rw [attach_mapM, ofSexps_eq] at h1
      have h2 := mapM_parts (g := fun x => ofSexp (inlineTerm ds x)) (fun x hx => ih x (by
        have := List.sizeOf_lt_of_mem hx
        simp at hn; omega) (okTermTexts_mem hok.2 x hx)) h1
      rw [inlineTerm, inlineTerms_eq]
      by_cases ha : ∃ t s, xs = [.atom "as", t, s]
      · obtain ⟨t, s, rfl⟩ := ha
        subst h2
        have hs : okSortText s = true := by simpa [okBinder] using hok.1
        simp only [ofSexps, ofSexp, List.map_cons, List.map_nil] at hz ⊢
        obtain ⟨s', h11, hz⟩ := ok_bind hz
        cases hz
        rw [rebuild, sort_expand hd hs h11]
        rfl
      by_cases hx : ∃ q vs t, xs = [.atom q, .expr vs, t]
      · obtain ⟨q, vs, t, rfl⟩ := hx
        subst h2
        have hq : q ≠ "as" := by
          rintro rfl
          exact ha ⟨_, _, rfl⟩
        have hv : (q == "forall" || q == "exists") = true → vs.all okVarText = true := by
          intro hc
          have := hok.1
          unfold okBinder at this
          split at this
          · rename_i heq
            exact absurd (Sexp.atom.inj (List.cons.inj heq).1) hq
          · rename_i heq
            obtain rfl := Sexp.expr.inj (List.cons.inj (List.cons.inj heq).2).1
            obtain rfl := Sexp.atom.inj (List.cons.inj heq).1
            simpa only [hc, Bool.not_true, Bool.false_or] using this
          · rename_i heq
            exact absurd rfl (heq _ _ _)
        simp only [ofSexps, ofSexp, List.map_cons, List.map_nil] at hz ⊢
        unfold rebuild
        split
        · rename_i heq _
          exact absurd (Sexp.atom.inj (List.cons.inj heq).1) hq
        case h_3 hne => exact absurd rfl (hne _ _ _ _ _ _ rfl)
        rename_i heq1 heq2
        simp only [List.cons.injEq, Sexp.atom.injEq, Sexp.expr.injEq, and_true] at heq1 heq2
        obtain ⟨rfl, rfl, rfl⟩ := heq1
        obtain ⟨rfl, rfl, rfl⟩ := heq2
        split at hz
        · rename_i hc
          obtain ⟨vs', h11, hz⟩ := ok_bind hz
          cases hz
          rw [ite_eq_left (by simpa using hc), vars_expand hd (hv hc) h11]
          rfl
        · rename_i hc
          cases hz
          rw [ite_eq_right (by simpa using hc)]
          rfl
      · have h3 : z = .expr ys := by
          split at hz
          · rename_i heq
            exfalso
            rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨w, _ | ⟨v, us⟩⟩⟩⟩ <;> simp only [ofSexps, List.cons.injEq, reduceCtorEq,
              and_false, and_true] at heq
            cases x with
            | expr => simp [ofSexp] at heq
            | atom a =>
              rw [ofSexp, Telos.Sexp.atom.injEq] at heq
              exact ha ⟨y, w, by rw [heq.1]⟩
          · rename_i heq
            exfalso
            rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨w, _ | ⟨v, us⟩⟩⟩⟩ <;> simp only [ofSexps, List.cons.injEq, reduceCtorEq,
              and_false, and_true] at heq
            cases x with
            | expr => simp [ofSexp] at heq
            | atom a =>
              cases y with
              | atom => simp [ofSexp] at heq
              | expr vs => exact hx ⟨a, vs, w, rfl⟩
          · cases hz; rfl
        rw [h3, h2]
        unfold rebuild
        split
        · exact absurd ⟨_, _, rfl⟩ ha
        · exact absurd ⟨_, _, _, rfl⟩ hx
        · rw [ofSexp, ofSexps_eq, List.map_map]
          rfl

theorem term_expand (hd : Named ds) {y : Sexp} (h : okTermText y = true) {z : Telos.Sexp}
    (hz : expandTermSorts (macrosOf ds) (ofSexp y) = .ok z) : z = ofSexp (inlineTerm ds y) :=
  term_below hd _ y (Nat.lt_succ_self _) h z hz

/-- What is no term of a command stays. -/
theorem atoms_ok : ∀ {xs : List Sexp}, xs.all isAtom = true → okTermTexts xs = true
  | [], _ => rfl
  | .atom a :: xs, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [okTermTexts, atoms_ok h.2]
    rfl
  | .expr _ :: xs, h => by simp [isAtom] at h

theorem atoms_term {c : String} {xs : List Sexp} (h : xs.all isAtom = true) (hc : c ≠ "as") :
    inlineTerm ds (.expr (.atom c :: xs)) = .expr (.atom c :: xs) ∧ okTermText (.expr (.atom c :: xs)) = true := by
  have hx : ∀ vs t, xs ≠ [.expr vs, t] := by
    rintro vs t rfl
    simp [isAtom] at h
  constructor
  · rw [inlineTerm, inlineTerms, atoms_inline h, inlineTerm]
    unfold rebuild
    split
    · rename_i heq _
      exact absurd (Sexp.atom.inj (List.cons.inj heq).1) hc
    · rename_i heq _
      exact absurd (List.cons.inj heq).2 (hx _ _)
    · rfl
  · rw [okTermText, okTermTexts, atoms_ok h]
    have h2 : okBinder (.atom c :: xs) = true := by
      unfold okBinder
      split
      · rename_i heq
        exact absurd (Sexp.atom.inj (List.cons.inj heq).1) hc
      · rename_i heq
        exact absurd (List.cons.inj heq).2 (hx _ _)
      · rfl
    rw [h2]
    rfl

/-- Telos has the `check-sat` as it is. -/
theorem check_expand {z : Telos.Sexp} (hz : expandSorts (macrosOf ds) (ofSexp (.expr [.atom "check-sat"])) = .ok z) (hd : Named ds) :
    z = ofSexp (.expr [.atom "check-sat"]) := by
  obtain ⟨h1, h2⟩ := atoms_term (ds := ds) (c := "check-sat") (xs := []) rfl (by decide)
  cases ds with
  | nil => cases hz; rfl
  | cons d ds => exact (term_expand hd h2 hz).trans (by rw [h1])

/-- No other command becomes one. -/
theorem check_inline {x : Sexp} (h : inlineCommand ds x = .expr [.atom "check-sat"]) : x = .expr [.atom "check-sat"] := by
  unfold inlineCommand at h
  split at h <;> first | exact h | (simp at h)

/-- **Telos has the commands without the defined sorts.** -/
theorem command_expand (hd : Named ds) {x : Sexp} (h : SortDefinitions.okCommand ds x = true) (h' : okText ds x = true)
    {z : Telos.Sexp} (hz : expandSorts (macrosOf ds) (ofSexp x) = .ok z) (hne : ds ≠ []) : z = ofSexp (inlineCommand ds x) := by
  have hm : (macrosOf ds).isEmpty = false := by cases ds <;> first | contradiction | rfl
  unfold expandSorts at hz
  rw [hm] at hz
  simp only [Bool.false_eq_true, ite_false] at hz
  unfold okText at h'
  split at h'
  · simp [SortDefinitions.okCommand] at h
  · obtain ⟨s', h1, hz⟩ := ok_bind hz
    cases hz
    rw [sort_expand hd h' h1]
    rfl
  · rename_i y ss s
    rw [Bool.and_eq_true] at h'
    obtain ⟨ss', h1, hz⟩ := ok_bind hz
    obtain ⟨s', h2, hz⟩ := ok_bind hz
    cases hz
    rw [ofSexps_eq] at h1
    rw [sort_expand hd h'.2 h2, mapM_parts (g := fun x => ofSexp (inlineSort ds x)) (fun x hx y hy =>
      sort_expand hd (okSortTexts_mem h'.1 x hx) hy) h1]
    simp only [inlineCommand, ofSexp, ofSexps, inlineSorts_eq, ofSexps_eq, List.map_map]
    rfl
  · rw [Bool.and_eq_true] at h'
    obtain ⟨s', h1, hz⟩ := ok_bind hz
    obtain ⟨t', h2, hz⟩ := ok_bind hz
    cases hz
    rw [sort_expand hd h'.1 h1, term_expand hd h'.2 h2]
    rfl
  · simp only [Bool.and_eq_true] at h'
    obtain ⟨ps', h3, hz⟩ := ok_bind hz
    obtain ⟨s', h1, hz⟩ := ok_bind hz
    obtain ⟨t', h2, hz⟩ := ok_bind hz
    cases hz
    rw [vars_expand hd h'.1.1 h3, sort_expand hd h'.1.2 h1, term_expand hd h'.2 h2]
    rfl
  · rename_i t
    have := term_expand hd (y := .expr [.atom "assert", t]) (by simp [okTermText, okTermTexts, okBinder, h']) hz
    rw [this, inline_other (by simp), inlineTerm, inlineTerms, inlineTerms]
    rfl
  · rename_i c xs _ _ _ _ _ _
    rw [Bool.and_eq_true, List.contains_iff_mem] at h'
    have hc : c ≠ "as" ∧ c ∉ ["declare-const", "declare-fun", "define-const", "define-fun", "assert", "declare-datatype",
        "declare-datatypes"] := by
      have h3 := h'.1
      simp only [others, List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl | rfl <;> decide
    have hi : inlineCommand ds (.expr (.atom c :: xs)) = .expr (.atom c :: xs) := by
      unfold inlineCommand
      split <;> first
        | rfl
        | (rename_i heq
           exact absurd (by rw [Sexp.atom.inj (List.cons.inj (Sexp.expr.inj heq)).1]; decide) hc.2)
    obtain ⟨h1, h2⟩ := atoms_term (ds := ds) h'.2 hc.1
    rw [hi, ← h1]
    refine term_expand hd h2 ?_
    split at hz <;> first
      | exact hz
      | (rename_i heq
         rw [ofSexp, ofSexps, ofSexp] at heq
         exact absurd (by rw [Telos.Sexp.atom.inj (List.cons.inj (Telos.Sexp.expr.inj heq)).1]; decide) hc.2)
  · contradiction

end Noesis.TelosSortDefinitions
