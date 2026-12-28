import ReaderSyntax

/-!
# Defined sorts, written out

A `define-sort` without parameters gives a sort a name. Here is the text without these commands, with the
sort wherever its name was, and a proof that Noesis reads that text as it reads the first. So a theorem
about a parser that writes them out, as Telos does, needs no more than that the parser has this text.
-/

namespace Noesis.SortDefinitions

set_option autoImplicit false
-- `Dialect` is an instance with no parameters.
set_option linter.concreteInstances false

open SmtLib (symbolName)
open SmtLib.Syntax
open SmtEval (native_String)

/-- The defined sorts, the last one first. Each is written without the ones before it. -/
abbrev Defs := List (String × Sexp)

mutual

/-- A sort, with the defined ones written out. -/
def inlineSort (ds : Defs) : Sexp → Sexp
  | .atom a => ((symbolName a).bind (ds.lookup ·)).getD (.atom a)
  | .expr (.atom h :: args) => if h = "_" then .expr (.atom h :: args) else .expr (.atom h :: inlineSorts ds args)
  | .expr xs => .expr xs

def inlineSorts (ds : Defs) : List Sexp → List Sexp
  | [] => []
  | x :: xs => inlineSort ds x :: inlineSorts ds xs

end

/-- `(x S)` -/
def inlineVar (ds : Defs) : Sexp → Sexp
  | .expr [x, s] => .expr [x, inlineSort ds s]
  | v => v

def isAtom : Sexp → Bool
  | .atom _ => true
  | .expr _ => false

/-- A term that had the parts `xs`, and now has `ys`: the variables of a quantifier are not terms, and
neither is the sort in `(as c S)`. -/
def rebuild (ds : Defs) : List Sexp → List Sexp → Sexp
  | [.atom "as", _, s], [q, t, _] => .expr [q, t, inlineSort ds s]
  | [.atom q, .expr vs, _], [q', vs', t] =>
    if q = "forall" ∨ q = "exists" then .expr [.atom q, .expr (vs.map (inlineVar ds)), t] else .expr [q', vs', t]
  | _, ys => .expr ys

mutual

/-- A term, with the defined sorts written out. -/
def inlineTerm (ds : Defs) : Sexp → Sexp
  | .atom a => .atom a
  | .expr xs => rebuild ds xs (inlineTerms ds xs)

def inlineTerms (ds : Defs) : List Sexp → List Sexp
  | [] => []
  | x :: xs => inlineTerm ds x :: inlineTerms ds xs

end

mutual

/-- The terms in which sorts are only those of variables, and in `(as c S)`. -/
def plain : Sexp → Bool
  | .atom _ => true
  | .expr [.atom "let", .expr bs, t] => plainBindings bs && plain t
  | .expr [.atom "forall", .expr _, t] | .expr [.atom "exists", .expr _, t] => plain t
  | .expr (.atom "!" :: t :: .atom k :: as) => plain t && plainNotes (.atom k :: as)
  | .expr (.atom "_" :: is) => is.all isAtom
  | .expr [.atom "as", .atom _, _] => true
  | .expr (.expr (.atom "_" :: is) :: xs) => is.all isAtom && plainAll xs
  | .expr (.atom f :: xs) => !["let", "forall", "exists", "!", "as"].contains f && plainAll xs
  | _ => false

def plainAll : List Sexp → Bool
  | [] => true
  | x :: xs => plain x && plainAll xs

def plainBindings : List Sexp → Bool
  | [] => true
  | .expr [.atom _, t] :: bs => plain t && plainBindings bs
  | _ => false

/-- The terms in annotations. -/
def plainNotes : List Sexp → Bool
  | .atom ":pattern" :: .expr ps :: as => plainAll ps && plainNotes as
  | .atom ":no-pattern" :: p :: as => plain p && plainNotes as
  | _ :: as => plainNotes as
  | [] => true

end

mutual

/-- The symbols in a sort. -/
def sortNames : Sexp → List String
  | .atom a => (symbolName a).toList
  | .expr xs => sortNamesAll xs

def sortNamesAll : List Sexp → List String
  | [] => []
  | x :: xs => sortNames x ++ sortNamesAll xs

end

/-- The names that the defined sorts have or contain. -/
def used (ds : Defs) : List String := ds.flatMap fun d => d.1 :: sortNames d.2

/-! ## Sorts -/

/-- Noesis has the scope `A` where it reads the first text, and `S` where it reads the second. -/
structure Alias (ds : Defs) (A S : SortScope) : Prop where
  same : ds = [] → A = S
  defs : ∀ x b, ds.lookup x = some b → ∃ s s', A.lookup x = some (.defined [] s') ∧ sort b = some s ∧ s.expand S = some s'
  others : ∀ x, ds.lookup x = none → A.lookup x = S.lookup x

variable {ds : Defs} {A S : SortScope}

/-- `s` stands for the same in `A` as `t` in `S`. -/
def Keeps (A S : SortScope) (s t : SortExpr) : Prop := ∀ s', s.expand A = some s' → t.expand S = some s'

def KeepsAll (A S : SortScope) (ss ts : List SortExpr) : Prop :=
  ∀ ss', SortExpr.expandAll A ss = some ss' → SortExpr.expandAll S ts = some ss'

mutual

theorem sort_inline (h : Alias ds A S) : ∀ {y : Sexp} {s : SortExpr}, sort y = some s →
    ∃ t, sort (inlineSort ds y) = some t ∧ Keeps A S s t
  | .atom a, s, hs => by
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp (show SortExpr.name <$> symbol a = some s from hs)
    unfold symbol at ha
    split at ha <;> try contradiction
    rename_i hx
    obtain rfl := Option.some.inj ha
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hx
    rw [inlineSort, hx, Option.bind_some]
    cases hl : ds.lookup x with
    | none =>
      refine ⟨_, hs, fun s' h' => ?_⟩
      simp only [SortExpr.expand, hx, Option.bind_eq_bind, Option.bind_some, ← h.others x hl] at h' ⊢
      exact h'
    | some b =>
      obtain ⟨t, t', h1, h2, h3⟩ := h.defs x b hl
      refine ⟨t, h2, fun s' h' => ?_⟩
      simp only [SortExpr.expand, hx, Option.bind_eq_bind, Option.bind_some, h1, ite_true, Option.some.injEq] at h'
      exact h' ▸ h3
  | .expr xs, s, hs => by
    unfold sort at hs
    split at hs <;> try contradiction
    · rename_i x i is heq
      obtain rfl := Sexp.expr.inj heq
      refine ⟨s, by rw [inlineSort, ite_eq_left rfl, sort]; exact hs, fun s' h' => ?_⟩
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hs
      obtain ⟨_, -, _, -, rfl⟩ := hs
      exact h'
    · rename_i f a args hne heq
      obtain rfl := Sexp.expr.inj heq
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hs
      obtain ⟨f', hf, ss, hss, rfl⟩ := hs
      obtain ⟨ts, h1, h2⟩ := sorts_inline h hss
      have hu : f ≠ "_" := by
        rintro rfl
        have : symbol "_" = none := by decide +kernel
        rw [this] at hf
        contradiction
      refine ⟨.app f' ts, ?_, fun s' h' => ?_⟩
      · rw [inlineSort, ite_eq_right hu, inlineSorts]
        rw [inlineSorts] at h1
        rw [sort]
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
          exact ⟨f', hf, ts, h1, rfl⟩
        · intro x i is h3
          exact absurd h3 hu
      · simp only [SortExpr.expand, Option.bind_eq_bind, Option.bind_eq_some_iff] at h' ⊢
        obtain ⟨g, hg, ss', h3, h4⟩ := h'
        refine ⟨g, hg, ss', h2 _ h3, ?_⟩
        cases hl : ds.lookup g with
        | none => rw [← h.others g hl]; exact h4
        | some b =>
          obtain ⟨t, t', h5, -, -⟩ := h.defs g b hl
          rw [h5] at h4
          dsimp only at h4
          split at h4 <;> try contradiction
          rename_i hlen
          exfalso
          -- There is an argument.
          cases ss' with
          | cons => simp at hlen
          | nil =>
            rw [sorts] at hss
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hss
            obtain ⟨_, -, _, -, rfl⟩ := hss
            simp only [SortExpr.expandAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
              Option.some.injEq] at h3
            obtain ⟨_, -, _, -, h3⟩ := h3
            contradiction

theorem sorts_inline (h : Alias ds A S) : ∀ {ys : List Sexp} {ss : List SortExpr}, sorts ys = some ss →
    ∃ ts, sorts (inlineSorts ds ys) = some ts ∧ KeepsAll A S ss ts
  | [], ss, hs => by
    obtain rfl := Option.some.inj hs
    exact ⟨[], rfl, fun _ h => h⟩
  | y :: ys, ss, hs => by
    simp only [sorts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hs
    obtain ⟨s, h1, ss, h2, rfl⟩ := hs
    obtain ⟨t, h3, h4⟩ := sort_inline h h1
    obtain ⟨ts, h5, h6⟩ := sorts_inline h h2
    refine ⟨t :: ts, by simp [inlineSorts, sorts, h3, h5], fun ss' h' => ?_⟩
    simp only [SortExpr.expandAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h' ⊢
    obtain ⟨s', h7, ss', h8, rfl⟩ := h'
    exact ⟨s', h4 _ h7, ss', h6 _ h8, rfl⟩

end

mutual

/-- A sort stands for the same after a symbol that it does not have is declared. -/
theorem expand_new {x : String} {d : SortDef} : ∀ {y : Sexp} {s : SortExpr}, x ∉ sortNames y → sort y = some s →
    s.expand ((x, d) :: S) = s.expand S
  | .atom a, s, hx, hs => by
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp (show SortExpr.name <$> symbol a = some s from hs)
    unfold symbol at ha
    split at ha <;> try contradiction
    rename_i hy
    obtain rfl := Option.some.inj ha
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hy
    have hxy : y ≠ x := by
      rintro rfl
      exact hx (by simp [sortNames, hy])
    simp only [SortExpr.expand, hy, Option.bind_eq_bind, Option.bind_some, List.lookup_cons, beq_eq_false_iff_ne.mpr hxy]
  | .expr xs, s, hx, hs => by
    unfold sort at hs
    split at hs <;> try contradiction
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hs
      obtain ⟨_, -, _, -, rfl⟩ := hs
      rfl
    · rename_i f a args hne heq
      obtain rfl := Sexp.expr.inj heq
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hs
      obtain ⟨f', hf, ss, hss, rfl⟩ := hs
      unfold symbol at hf
      split at hf <;> try contradiction
      rename_i hy
      obtain rfl := Option.some.inj hf
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hy
      rw [sortNames, sortNamesAll, List.mem_append, not_or, sortNames, hy] at hx
      have hxy : y ≠ x := by
        rintro rfl
        exact hx.1 (by simp)
      simp only [SortExpr.expand, hy, Option.bind_eq_bind, Option.bind_some, List.lookup_cons, beq_eq_false_iff_ne.mpr hxy,
        expandAll_new hx.2 hss]

theorem expandAll_new {x : String} {d : SortDef} : ∀ {ys : List Sexp} {ss : List SortExpr}, x ∉ sortNamesAll ys →
    sorts ys = some ss → SortExpr.expandAll ((x, d) :: S) ss = SortExpr.expandAll S ss
  | [], ss, _, hs => by
    obtain rfl := Option.some.inj hs
    rfl
  | y :: ys, ss, hx, hs => by
    simp only [sorts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hs
    obtain ⟨s, h1, ss, h2, rfl⟩ := hs
    rw [sortNamesAll, List.mem_append, not_or] at hx
    rw [SortExpr.expandAll, SortExpr.expandAll, expand_new hx.1 h1, expandAll_new hx.2 h2]

end

theorem lookup_used {y : String} {b : Sexp} (h : ds.lookup y = some b) : y ∈ used ds ∧ ∀ x ∈ sortNames b, x ∈ used ds := by
  have hm : (y, b) ∈ ds := by
    induction ds with
    | nil => contradiction
    | cons c cs ih =>
      rw [List.lookup_cons] at h
      split at h
      · rename_i he
        obtain rfl := Option.some.inj h
        exact (eq_of_beq he) ▸ .head _
      · exact .tail _ (ih h)
  exact ⟨List.mem_flatMap.mpr ⟨_, hm, by simp⟩, fun x hx => List.mem_flatMap.mpr ⟨_, hm, by simp [hx]⟩⟩

/-- A new sort that is not a defined one. -/
theorem Alias.declare {x : String} {d : SortDef} (h : Alias ds A S) (hx : x ∉ used ds) :
    Alias ds ((x, d) :: A) ((x, d) :: S) where
  same hd := by rw [h.same hd]
  defs y b hy := by
    have hy' : y ≠ x ∧ x ∉ sortNames b :=
      ⟨by rintro rfl; exact hx (lookup_used hy).1, fun hc => hx ((lookup_used hy).2 x hc)⟩
    obtain ⟨s, s', h1, h2, h3⟩ := h.defs y b hy
    exact ⟨s, s', by rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hy'.1]; exact h1, h2, by rw [expand_new hy'.2 h2]; exact h3⟩
  others y hy := by
    rw [List.lookup_cons, List.lookup_cons, h.others y hy]

/-- A new defined sort. -/
theorem Alias.define {x : String} {y : Sexp} {s s' : SortExpr} (h : Alias ds A S) (hs : sort y = some s)
    (hs' : s.expand A = some s') : Alias ((x, inlineSort ds y) :: ds) ((x, .defined [] s') :: A) S where
  same hd := by contradiction
  defs z b hz := by
    rw [List.lookup_cons] at hz ⊢
    split at hz
    · rename_i he
      obtain rfl := Option.some.inj hz
      obtain ⟨t, h1, h2⟩ := sort_inline h hs
      exact ⟨t, s', rfl, h1, h2 _ hs'⟩
    · exact h.defs z b hz
  others z hz := by
    rw [List.lookup_cons] at hz ⊢
    split at hz <;> try contradiction
    exact h.others z hz

/-! ## Terms -/

/-- `F` stands for the same in `A` as `G` in `S`. -/
def KeepsTerm (A S : SortScope) (F G : Expr) : Prop :=
  ∀ real F', (F.numerals real).expand A = some F' → (G.numerals real).expand S = some F'

def KeepsTerms (A S : SortScope) (Fs Gs : List Expr) : Prop :=
  ∀ real Fs', Expr.expandAll A (Expr.numeralsAll real Fs) = some Fs' → Expr.expandAll S (Expr.numeralsAll real Gs) = some Fs'

theorem expandAll_append {Fs Gs Hs : List Expr} :
    Expr.expandAll A (Fs ++ Gs) = some Hs ↔ ∃ Fs' Gs', Expr.expandAll A Fs = some Fs' ∧ Expr.expandAll A Gs = some Gs' ∧
      Hs = Fs' ++ Gs' := by
  induction Fs generalizing Hs with
  | nil => simp [Expr.expandAll, eq_comm]
  | cons F Fs ih =>
    simp only [List.cons_append, Expr.expandAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, ih]
    constructor
    · rintro ⟨F', h1, _, ⟨Fs', Gs', h2, h3, rfl⟩, rfl⟩
      exact ⟨F' :: Fs', Gs', ⟨F', h1, Fs', h2, rfl⟩, h3, rfl⟩
    · rintro ⟨_, Gs', ⟨F', h1, Fs', h2, rfl⟩, h3, rfl⟩
      exact ⟨F', h1, _, ⟨Fs', Gs', h2, h3, rfl⟩, rfl⟩

theorem numeralsAll_append {real : Bool} : ∀ {Fs Gs : List Expr},
    Expr.numeralsAll real (Fs ++ Gs) = Expr.numeralsAll real Fs ++ Expr.numeralsAll real Gs
  | [], _ => rfl
  | F :: Fs, Gs => by rw [List.cons_append, Expr.numeralsAll, numeralsAll_append, Expr.numeralsAll, List.cons_append]

theorem size_append (Fs Gs : List Expr) : sizeOf Fs ≤ sizeOf (Fs ++ Gs) ∧ sizeOf Gs ≤ sizeOf (Fs ++ Gs) := by
  induction Fs with
  | nil =>
    have : 1 ≤ sizeOf Gs := by cases Gs <;> simp; omega
    simpa
  | cons F Fs ih =>
    simp only [List.cons_append, List.cons.sizeOf_spec]
    omega

theorem keeps_append {Fs Fs' Gs Gs' : List Expr} (h : KeepsTerms A S Fs Gs) (h' : KeepsTerms A S Fs' Gs') :
    KeepsTerms A S (Fs ++ Fs') (Gs ++ Gs') := by
  intro real Hs hs
  rw [numeralsAll_append, expandAll_append] at hs ⊢
  obtain ⟨F1, F2, h1, h2, rfl⟩ := hs
  exact ⟨F1, F2, h _ _ h1, h' _ _ h2, rfl⟩

def KeepsBindings (A S : SortScope) (bs cs : List (String × Expr)) : Prop :=
  ∀ real bs', Expr.expandBindings A (Expr.numeralsBindings real bs) = some bs' →
    Expr.expandBindings S (Expr.numeralsBindings real cs) = some bs'

def KeepsVars (A S : SortScope) (vs ws : List SortedVar) : Prop :=
  ∀ vs', expandVars A vs = some vs' → expandVars S ws = some vs'

theorem vars_inline (h : Alias ds A S) : ∀ {vs : List Sexp} {vars : List SortedVar}, vs.mapM sortedVar = some vars →
    ∃ ws, (vs.map (inlineVar ds)).mapM sortedVar = some ws ∧ KeepsVars A S vars ws
  | [], vars, hs => by
    obtain rfl := Option.some.inj hs
    exact ⟨[], rfl, fun _ h => h⟩
  | v :: vs, vars, hs => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hs
    obtain ⟨w, hv, ws, hvs, rfl⟩ := hs
    unfold sortedVar at hv
    split at hv <;> try contradiction
    rename_i a y
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
    obtain ⟨a', ha, s, hy, rfl⟩ := hv
    obtain ⟨t, h1, h2⟩ := sort_inline h hy
    obtain ⟨us, h3, h4⟩ := vars_inline h hvs
    refine ⟨(a', t) :: us, by simp [inlineVar, sortedVar, ha, h1, h3], fun vs' h' => ?_⟩
    simp only [expandVars, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h' ⊢
    obtain ⟨_, ⟨s', h5, rfl⟩, us', h6, rfl⟩ := h'
    exact ⟨_, ⟨s', h2 _ h5, rfl⟩, us', h4 _ h6, rfl⟩

theorem atoms_inline : ∀ {is : List Sexp}, is.all isAtom = true → inlineTerms ds is = is
  | [], _ => rfl
  | .atom a :: is, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [inlineTerms, inlineTerm, atoms_inline h.2]
  | .expr _ :: is, h => by simp [isAtom] at h

/-- A term that is no quantifier, and no `(as c S)`. -/
theorem inline_other {q : Sexp} {xs : List Sexp} (h : q ≠ .atom "forall" ∧ q ≠ .atom "exists" ∧ q ≠ .atom "as") :
    inlineTerm ds (.expr (q :: xs)) = .expr (inlineTerm ds q :: inlineTerms ds xs) := by
  rw [inlineTerm, inlineTerms]
  unfold rebuild
  split
  · rename_i heq1 heq2
    exact absurd (List.cons.inj heq1).1 h.2.2
  · rename_i heq1 heq2
    obtain ⟨rfl, -⟩ := List.cons.inj heq1
    rw [ite_eq_right (by rintro (rfl | rfl) <;> simp at h), heq2]
  · rfl

/-- Neither is a list of terms. -/
theorem inline_terms : ∀ {xs : List Sexp} {es : List Expr}, terms xs = some es →
    inlineTerm ds (.expr xs) = .expr (inlineTerms ds xs)
  | [], _, _ => by rw [inlineTerm, inlineTerms]; rfl
  | q :: xs, es, h => by
    simp only [terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨e, h, -⟩ := h
    have word : ∀ w ∈ ["forall", "exists", "as"], term (.atom w) = none := by decide +kernel
    rw [inline_other, inlineTerms]
    refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; rw [word _ (by simp)] at h; contradiction)

theorem inline_atom {x : Sexp} {a : String} (h : inlineTerm ds x = .atom a) : x = .atom a := by
  cases x with
  | atom b => rwa [inlineTerm] at h
  | expr xs =>
    rw [inlineTerm] at h
    unfold rebuild at h
    split at h
    · contradiction
    · split at h <;> contradiction
    · contradiction

theorem inline_list {x : Sexp} {ys : List Sexp} (h : inlineTerm ds x = .expr ys) : ∃ xs, x = .expr xs := by
  cases x with
  | atom b => rw [inlineTerm] at h; contradiction
  | expr xs => exact ⟨xs, rfl⟩

theorem inline_quantifier {q : String} {vs : List Sexp} {t : Sexp} (h : q = "forall" ∨ q = "exists") :
    inlineTerm ds (.expr [.atom q, .expr vs, t]) = .expr [.atom q, .expr (vs.map (inlineVar ds)), inlineTerm ds t] := by
  rw [inlineTerm, inlineTerms, inlineTerms, inlineTerms, inlineTerms, rebuild, ite_eq_left h]
  rintro ⟨⟩
  simp at h

theorem inline_as {c s : Sexp} :
    inlineTerm ds (.expr [.atom "as", c, s]) = .expr [.atom "as", inlineTerm ds c, inlineSort ds s] := by
  rw [inlineTerm, inlineTerms, inlineTerms, inlineTerms, inlineTerms, rebuild, inlineTerm]

/-- The heads that are no functions. -/
def words : List String := ["let", "forall", "exists", "!", "_", "as"]

theorem symbol_word {f f' : String} (h : symbol f = some f') : f ∉ words := by
  intro hm
  have : symbol f = none := by
    simp only [words, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  rw [this] at h
  contradiction

theorem plain_app {f : String} {xs : List Sexp} (hf : f ∉ words) (h : plain (.expr (.atom f :: xs)) = true) :
    plainAll xs = true := by
  simp only [words, List.mem_cons, List.not_mem_nil, or_false, not_or] at hf
  unfold plain at h
  split at h <;> rename_i heq <;> simp only [Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq, reduceCtorEq,
    false_and] at heq
  · exact absurd heq.1 hf.1
  · exact absurd heq.1 hf.2.1
  · exact absurd heq.1 hf.2.2.1
  · exact absurd heq.1 hf.2.2.2.1
  · exact absurd heq.1 hf.2.2.2.2.1
  · exact absurd heq.1 hf.2.2.2.2.2
  · obtain ⟨rfl, rfl⟩ := heq
    rw [Bool.and_eq_true] at h
    exact h.2
  · contradiction

theorem term_app {f : String} {x : Sexp} {xs : List Sexp} (hf : f ∉ words) :
    term (.expr (.atom f :: x :: xs)) = (do return .app (← symbol f) (← terms (x :: xs))) := by
  simp only [words, List.mem_cons, List.not_mem_nil, or_false, not_or] at hf
  rw [term] <;> intros <;> simp_all

theorem inline_pair {x y : Sexp} : inlineTerm ds (.expr [x, y]) = .expr [inlineTerm ds x, inlineTerm ds y] := by
  rw [inlineTerm, inlineTerms, inlineTerms, inlineTerms]
  unfold rebuild
  split
  · rename_i heq _
    simp at heq
  · rename_i heq _
    simp at heq
  · rfl

mutual

theorem term_inline (h : Alias ds A S) : ∀ {x : Sexp} {F : Expr}, plain x = true → term x = some F →
    ∃ G, term (inlineTerm ds x) = some G ∧ KeepsTerm A S F G
  | .atom a, F, _, hF => by
    refine ⟨F, by rw [inlineTerm]; exact hF, ?_⟩
    unfold term at hF
    split at hF <;> try contradiction
    obtain rfl := Option.some.inj hF
    exact fun _ _ h => h
  | .expr xs, F, hp, hF => by
    unfold term at hF
    split at hF <;> try contradiction
    · -- `let`
      rename_i b bs body heq
      obtain rfl := Sexp.expr.inj heq
      rw [plain, Bool.and_eq_true] at hp
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hF
      obtain ⟨es, h1, G, h2, rfl⟩ := hF
      obtain ⟨es', h3, h4⟩ := bindings_inline h hp.1 h1
      obtain ⟨G', h5, h6⟩ := term_inline h hp.2 h2
      have hb : ∃ y, b = .expr y := by
        unfold bindings at h1
        split at h1 <;> try contradiction
        rename_i heq
        exact ⟨_, (List.cons.inj heq).1⟩
      obtain ⟨y, rfl⟩ := hb
      refine ⟨.letE es' G', ?_, fun real F' h' => ?_⟩
      · rw [inline_other (by simp), inlineTerm, inlineTerms, inlineTerms, inlineTerms, inline_other (by simp)]
        rw [inlineTerms] at h3
        rw [term, h3, h5]
        rfl
      · simp only [Expr.numerals, Expr.expand, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h' ⊢
        obtain ⟨bs', h7, G1, h8, rfl⟩ := h'
        exact ⟨bs', h4 _ _ h7, G1, h6 _ _ h8, rfl⟩
    · -- `forall`
      rename_i v vs body heq
      obtain rfl := Sexp.expr.inj heq
      rw [plain] at hp
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hF
      obtain ⟨ws, h1, G, h2, rfl⟩ := hF
      obtain ⟨ws', h3, h4⟩ := vars_inline h h1
      obtain ⟨G', h5, h6⟩ := term_inline h hp h2
      refine ⟨.forallE ws' G', ?_, fun real F' h' => ?_⟩
      · rw [inline_quantifier (.inl rfl), List.map_cons]
        rw [List.map_cons] at h3
        rw [term, h3, h5]
        rfl
      · simp only [Expr.numerals, Expr.expand, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h' ⊢
        obtain ⟨bs', h7, G1, h8, rfl⟩ := h'
        exact ⟨bs', h4 _ h7, G1, h6 _ _ h8, rfl⟩
    · -- `exists`
      rename_i v vs body heq
      obtain rfl := Sexp.expr.inj heq
      rw [plain] at hp
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hF
      obtain ⟨ws, h1, G, h2, rfl⟩ := hF
      obtain ⟨ws', h3, h4⟩ := vars_inline h h1
      obtain ⟨G', h5, h6⟩ := term_inline h hp h2
      refine ⟨.existsE ws' G', ?_, fun real F' h' => ?_⟩
      · rw [inline_quantifier (.inr rfl), List.map_cons]
        rw [List.map_cons] at h3
        rw [term, h3, h5]
        rfl
      · simp only [Expr.numerals, Expr.expand, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h' ⊢
        obtain ⟨bs', h7, G1, h8, rfl⟩ := h'
        exact ⟨bs', h4 _ h7, G1, h6 _ _ h8, rfl⟩
    · -- An annotation
      rename_i body k rest heq
      rw [heq, plain] at hp
      rw [heq]
      split at hF <;> try contradiction
      rename_i hk
      rw [Bool.and_eq_true] at hp
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hF
      obtain ⟨F, h7, ps, h8, rfl⟩ := hF
      obtain ⟨G, h1, h2⟩ := term_inline h hp.1 h7
      obtain ⟨Gs, h3, h4⟩ := notes_inline h hp.2 h8
      refine ⟨.note G Gs, ?_, fun real F' h' => ?_⟩
      · rw [inlineTerms, inlineTerm] at h3
        rw [inline_other (by simp), inlineTerm, inlineTerms, inlineTerms, inlineTerm, term, ite_eq_left hk, h1, h3]
        rfl
      · simp only [Expr.numerals, Expr.expand, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h' ⊢
        obtain ⟨G1, h5, ps', h6, rfl⟩ := h'
        exact ⟨G1, h2 _ _ h5, ps', h4 _ _ h6, rfl⟩
    · -- `(_ f i …)`
      rename_i f i is heq
      obtain rfl := Sexp.expr.inj heq
      rw [plain] at hp
      refine ⟨F, ?_, ?_⟩
      · rw [inline_other (by simp), inlineTerm, atoms_inline hp, term]
        exact hF
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hF
        obtain ⟨f', -, js, -, rfl⟩ := hF
        exact fun real F' h' => h'
    · -- `as`
      rename_i f s heq
      obtain rfl := Sexp.expr.inj heq
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hF
      obtain ⟨f', h1, s', h2, rfl⟩ := hF
      obtain ⟨t, h3, h4⟩ := sort_inline h h2
      refine ⟨.qualified f' t [], by rw [inline_as, inlineTerm, term, h1, h3]; rfl, fun real F' h' => ?_⟩
      simp only [Expr.numerals, Expr.numeralsAll, Expr.expand, Expr.expandAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h' ⊢
      obtain ⟨s1, h5, h6⟩ := h'
      exact ⟨s1, h4 _ h5, h6⟩
    · -- `((_ f i …) t …)`
      rename_i f i is a args heq
      obtain rfl := Sexp.expr.inj heq
      rw [plain, Bool.and_eq_true] at hp
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hF
      obtain ⟨f', h1, js, h2, es, h3, rfl⟩ := hF
      obtain ⟨es', h4, h5⟩ := terms_inline h hp.2 h3
      refine ⟨.indexed f' js es', ?_, fun real F' h' => ?_⟩
      · rw [inline_other (by simp), inline_other (by simp), inlineTerm, atoms_inline hp.1, inlineTerms]
        rw [inlineTerms] at h4
        rw [term, h1, h2, h4]
        rfl
      · simp only [Expr.numerals, Expr.expand, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h' ⊢
        obtain ⟨bs', h7, rfl⟩ := h'
        exact ⟨bs', h5 _ _ h7, rfl⟩
    · -- `((as f S) t …)`
      rename_i heq
      obtain rfl := Sexp.expr.inj heq
      simp [plain] at hp
    · -- An application
      rename_i f a args _ _ _ _ _ _ heq
      obtain rfl := Sexp.expr.inj heq
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hF
      obtain ⟨f', h1, es, h3, rfl⟩ := hF
      have hw := symbol_word h1
      obtain ⟨es', h4, h5⟩ := terms_inline h (plain_app hw hp) h3
      refine ⟨.app f' es', ?_, fun real F' h' => ?_⟩
      · rw [inline_other (by refine ⟨?_, ?_, ?_⟩ <;> (rintro ⟨⟩; exact hw (by simp [words]))), inlineTerm, inlineTerms]
        rw [inlineTerms] at h4
        rw [term_app hw, h1, h4]
        rfl
      · simp only [Expr.numerals, Expr.expand, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h' ⊢
        obtain ⟨bs', h7, rfl⟩ := h'
        exact ⟨bs', h5 _ _ h7, rfl⟩
termination_by x F => (sizeOf F, sizeOf x)
decreasing_by all_goals (apply Prod.Lex.left; decreasing_tactic)

theorem terms_inline (h : Alias ds A S) : ∀ {xs : List Sexp} {Fs : List Expr}, plainAll xs = true → terms xs = some Fs →
    ∃ Gs, terms (inlineTerms ds xs) = some Gs ∧ KeepsTerms A S Fs Gs
  | [], Fs, _, hF => by
    obtain rfl := Option.some.inj hF
    exact ⟨[], rfl, fun _ _ h => h⟩
  | x :: xs, Fs, hp, hF => by
    rw [plainAll, Bool.and_eq_true] at hp
    simp only [terms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hF
    obtain ⟨F, h1, Fs, h2, rfl⟩ := hF
    obtain ⟨G, h3, h4⟩ := term_inline h hp.1 h1
    obtain ⟨Gs, h5, h6⟩ := terms_inline h hp.2 h2
    refine ⟨G :: Gs, by simp [inlineTerms, terms, h3, h5], fun real Fs' h' => ?_⟩
    simp only [Expr.numeralsAll, Expr.expandAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h' ⊢
    obtain ⟨F', h7, Fs', h8, rfl⟩ := h'
    exact ⟨F', h4 _ _ h7, Fs', h6 _ _ h8, rfl⟩
termination_by xs Fs => (sizeOf Fs, sizeOf xs)

theorem bindings_inline (h : Alias ds A S) : ∀ {bs : List Sexp} {es : List (String × Expr)}, plainBindings bs = true →
    bindings bs = some es → ∃ es', bindings (inlineTerms ds bs) = some es' ∧ KeepsBindings A S es es'
  | [], es, _, hF => by
    obtain rfl := Option.some.inj hF
    exact ⟨[], rfl, fun _ _ h => h⟩
  | b :: bs, es, hp, hF => by
    unfold plainBindings at hp
    split at hp <;> try contradiction
    rename_i a t bs' heq
    obtain ⟨rfl, rfl⟩ := List.cons.inj heq
    rw [Bool.and_eq_true] at hp
    simp only [bindings, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hF
    obtain ⟨a', h1, F, h2, es, h3, rfl⟩ := hF
    obtain ⟨G, h4, h5⟩ := term_inline h hp.1 h2
    obtain ⟨es', h6, h7⟩ := bindings_inline h hp.2 h3
    refine ⟨(a', G) :: es', by
      rw [inlineTerms, inline_pair, inlineTerm]
      simp [bindings, h1, h4, h6], fun real Fs' h' => ?_⟩
    simp only [Expr.numeralsBindings, Expr.expandBindings, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h' ⊢
    obtain ⟨F', h8, Fs', h9, rfl⟩ := h'
    exact ⟨F', h5 _ _ h8, Fs', h7 _ _ h9, rfl⟩
termination_by bs es => (sizeOf es, sizeOf bs)

theorem notes_inline (h : Alias ds A S) : ∀ {as : List Sexp} {Fs : List Expr}, plainNotes as = true → patterns as = some Fs →
    ∃ Gs, patterns (inlineTerms ds as) = some Gs ∧ KeepsTerms A S Fs Gs
  | [], Fs, _, hF => by
    obtain rfl := Option.some.inj hF
    exact ⟨[], rfl, fun _ _ h => h⟩
  | a :: as, Fs, hp, hF => by
    unfold patterns at hF
    split at hF
    · rename_i qs as' heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      rw [plainNotes, Bool.and_eq_true] at hp
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hF
      obtain ⟨es, h1, fs, h2, hF⟩ := hF
      have hsize := hF ▸ size_append es fs
      obtain ⟨Gs, h3, h4⟩ := terms_inline h hp.1 h1
      obtain ⟨Hs, h5, h6⟩ := notes_inline h hp.2 h2
      subst hF
      refine ⟨Gs ++ Hs, ?_, keeps_append h4 h6⟩
      rw [inlineTerms, inlineTerms, inlineTerm, inline_terms h1, patterns, h3, h5]
      rfl
    · rename_i q as' heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      rw [plainNotes, Bool.and_eq_true] at hp
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hF
      obtain ⟨e, h1, fs, h2, rfl⟩ := hF
      obtain ⟨G, h3, h4⟩ := term_inline h hp.1 h1
      obtain ⟨Hs, h5, h6⟩ := notes_inline h hp.2 h2
      refine ⟨G :: Hs, by rw [inlineTerms, inlineTerms, inlineTerm, patterns, h3, h5]; rfl, fun real Fs' h' => ?_⟩
      simp only [Expr.numeralsAll, Expr.expandAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h' ⊢
      obtain ⟨F', h7, Fs', h8, rfl⟩ := h'
      exact ⟨F', h4 _ _ h7, Fs', h6 _ _ h8, rfl⟩
    · -- Neither text has a pattern here.
      rename_i h1 h2 heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      have hp : plainNotes as = true := by
        unfold plainNotes at hp
        split at hp
        · rename_i heq
          exact (h1 _ _ (List.cons.inj heq).1 (List.cons.inj heq).2).elim
        · rename_i heq
          exact (h2 _ _ (List.cons.inj heq).1 (List.cons.inj heq).2).elim
        · rename_i heq
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          exact hp
        · contradiction
      obtain ⟨Gs, h3, h4⟩ := notes_inline h hp hF
      refine ⟨Gs, ?_, h4⟩
      rw [inlineTerms, ← h3]
      conv_lhs => unfold patterns
      split
      · rename_i heq
        obtain ⟨h5, h6⟩ := List.cons.inj heq
        cases as with
        | nil => simp [inlineTerms] at h6
        | cons b bs =>
          rw [inlineTerms] at h6
          obtain ⟨qs, rfl⟩ := inline_list (List.cons.inj h6).1
          exact (h1 _ _ (inline_atom h5) rfl).elim
      · rename_i heq
        obtain ⟨h5, h6⟩ := List.cons.inj heq
        cases as with
        | nil => simp [inlineTerms] at h6
        | cons b bs => exact (h2 _ _ (inline_atom h5) rfl).elim
      · rename_i heq
        rw [(List.cons.inj heq).2]
      · contradiction
    · contradiction
termination_by as Fs => (sizeOf Fs, sizeOf as)
decreasing_by
  all_goals first
    | decreasing_tactic
    | (refine Prod.lex_def.mpr ((Nat.lt_or_eq_of_le ?_).imp id fun h => ⟨h, ?_⟩)
       · exact hsize.1
       · subst_vars; simp only [Sexp.expr.sizeOf_spec, List.cons.sizeOf_spec]; omega)
    | (refine Prod.lex_def.mpr ((Nat.lt_or_eq_of_le ?_).imp id fun h => ⟨h, ?_⟩)
       · exact hsize.2
       · subst_vars; simp only [Sexp.expr.sizeOf_spec, List.cons.sizeOf_spec]; omega)

end

/-! ## Commands -/

/-- A command, with the defined sorts written out. -/
def inlineCommand (ds : Defs) : Sexp → Sexp
  | .expr [.atom "declare-const", x, s] => .expr [.atom "declare-const", x, inlineSort ds s]
  | .expr [.atom "declare-fun", x, .expr ss, s] => .expr [.atom "declare-fun", x, .expr (inlineSorts ds ss), inlineSort ds s]
  | .expr [.atom "define-const", x, s, t] => .expr [.atom "define-const", x, inlineSort ds s, inlineTerm ds t]
  | .expr [.atom "define-fun", x, .expr ps, s, t] =>
    .expr [.atom "define-fun", x, .expr (ps.map (inlineVar ds)), inlineSort ds s, inlineTerm ds t]
  | .expr [.atom "assert", t] => .expr [.atom "assert", inlineTerm ds t]
  | c => c

/-- The commands after a `define-sort` that are covered. A new sort has no name that is in use, and there are
no more datatypes. -/
def okCommand (ds : Defs) : Sexp → Bool
  | .expr [.atom "declare-const", _, _] | .expr [.atom "declare-fun", _, .expr _, _] => true
  | .expr [.atom "define-const", _, _, t] | .expr [.atom "define-fun", _, .expr _, _, t] | .expr [.atom "assert", t] => plain t
  | .expr [.atom "declare-sort", .atom a, _] => match symbolName a with
    | some x => !(used ds).contains x
    | none => false
  | .expr (.atom c :: xs) => ["set-info", "set-option"].contains c && xs.all isAtom
  | _ => false

/-- The text without its defined sorts, if it is covered. `ok` says which sorts are. What comes after the
`check-sat` stays, as the problem ends there. -/
def inlineFile (ok : Defs → Sexp → Bool) : Defs → List Sexp → Option (List Sexp)
  | _, [] => some []
  | ds, .expr [.atom "define-sort", .atom a, .expr [], s] :: xs =>
    match symbolName a with
    | some x => if ok ds (.expr [.atom "define-sort", .atom a, .expr [], s]) then inlineFile ok ((x, inlineSort ds s) :: ds) xs else none
    | none => none
  | _, .expr [.atom "check-sat"] :: xs => some (.expr [.atom "check-sat"] :: xs)
  | ds, x :: xs =>
    if ds.isEmpty then (x :: ·) <$> inlineFile ok ds xs
    else if okCommand ds x && ok ds x then (inlineCommand ds x :: ·) <$> inlineFile ok ds xs else none

/-- What `readNumerals` makes of a command. -/
def numerals (real : Bool) : Command → Command
  | .assertion f => .assertion (f.numerals real)
  | .defineFun x params s body => .defineFun x params s (body.numerals real)
  | c => c

def nextReal (real : Bool) : Command → Bool
  | .setLogic l => realLogic l
  | _ => real

theorem numerals_cons (real : Bool) (c : Command) (cs : List Command) :
    readNumerals real (c :: cs) = numerals real c :: readNumerals (nextReal real c) cs := by
  cases c <;> rfl

/-- `c` in the scope `A` comes to the same as `c'` in `S`, whatever follows. -/
structure Follows (ds : Defs) (A S : SortScope) (c c' : Command) : Prop where
  check : c = .checkSat → c' = .checkSat
  other : c ≠ .checkSat → c ≠ .exit → c' ≠ .checkSat ∧ c' ≠ .exit
  next : ∀ real, nextReal real c' = nextReal real c
  step : ∀ {real n cs es}, expandCommands [] A n (numerals real c :: cs) = some es →
    ∃ A' S' n' e es', Alias ds A' S' ∧ es = e ++ es' ∧ expandCommands [] A' n' cs = some es' ∧
      ∀ ds' fs, expandCommands [] S' n' ds' = some fs → expandCommands [] S n (numerals real c' :: ds') = some (e ++ fs)

/-- A command that leaves the scope as it is. -/
theorem follows_one {c c' : Command} (h : Alias ds A S) (check : c = .checkSat → c' = .checkSat)
    (other : c ≠ .checkSat → c ≠ .exit → c' ≠ .checkSat ∧ c' ≠ .exit) (next : ∀ real, nextReal real c' = nextReal real c)
    (step : ∀ {real n cs es}, expandCommands [] A n (numerals real c :: cs) = some es →
      ∃ e es', es = e :: es' ∧ expandCommands [] A n cs = some es' ∧
        ∀ ds' fs, expandCommands [] S n ds' = some fs → expandCommands [] S n (numerals real c' :: ds') = some (e :: fs)) :
    Follows ds A S c c' where
  check := check
  other := other
  next := next
  step h1 := by
    obtain ⟨e, es', h2, h3, h4⟩ := step h1
    exact ⟨A, S, _, [e], es', h, h2, h3, h4⟩

theorem Alias.refl (A : SortScope) : Alias [] A A := ⟨fun _ => rfl, fun _ _ h => by contradiction, fun _ _ => rfl⟩

theorem follows_self (c : Command) : Follows [] A A c c := by
  refine ⟨id, fun h1 h2 => ⟨h1, h2⟩, fun _ => rfl, fun {real n cs es} h => ?_⟩
  have key : ∀ d : Command, expandCommands [] A n (d :: cs) = some es → ∃ A' n' e es', es = e ++ es' ∧
      expandCommands [] A' n' cs = some es' ∧ ∀ ds' fs, expandCommands [] A' n' ds' = some fs →
        expandCommands [] A n (d :: ds') = some (e ++ fs) := by
    intro d h
    cases d with
    | declareSort x arity =>
      simp only [expandCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨name, h1, h⟩ := h
      split at h <;> try contradiction
      rename_i h2
      split at h
      · rename_i h3
        exact ⟨_, _, [], es, rfl, h, fun ds' fs hf => by simp [expandCommands, h1, h2, h3.1]; exact hf⟩
      · rename_i h3
        split at h <;> try contradiction
        have h4 : arity ≠ 0 := fun h => h3 ⟨h, by simp⟩
        exact ⟨_, _, [], es, rfl, h, fun ds' fs hf => by simp [expandCommands, h1, h2, h4]; exact hf⟩
    | defineSort x params s =>
      simp only [expandCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨name, h1, ps, h2, h⟩ := h
      split at h <;> try contradiction
      rename_i h3
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨body, h4, h⟩ := h
      refine ⟨_, _, [], es, rfl, h, fun ds' fs hf => ?_⟩
      simp only [expandCommands, Option.bind_eq_bind, h1, h2, Option.bind_some, ite_eq_right h3, h4]
      exact hf
    | declareDatatypes block =>
      simp only [expandCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨names, h1, h⟩ := h
      split at h <;> try contradiction
      rename_i h2
      split at h
      · rename_i h3
        simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
        obtain ⟨b, h4, sorts, h5, es', h6, rfl⟩ := h
        refine ⟨_, _, [_], es', rfl, h6, fun ds' fs hf => ?_⟩
        simp only [expandCommands, Option.bind_eq_bind, h1, Option.bind_some, ite_eq_right h2, ite_eq_left h3, h4, h5, hf]
        rfl
      · rename_i h3
        split at h <;> try contradiction
        rename_i h4
        simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
        obtain ⟨es', h6, rfl⟩ := h
        refine ⟨_, _, [_], es', rfl, h6, fun ds' fs hf => ?_⟩
        simp only [expandCommands, Option.bind_eq_bind, h1, Option.bind_some, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, hf]
        rfl
    | _ =>
      simp only [expandCommands, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      first
        | obtain ⟨es', h1, rfl⟩ := h
          exact ⟨_, _, [_], es', rfl, h1, fun ds' fs hf => by simp [expandCommands, hf]⟩
        | obtain ⟨_, h2, es', h1, rfl⟩ := h
          exact ⟨_, _, [_], es', rfl, h1, fun ds' fs hf => by simp [expandCommands, hf, h2]⟩
        | obtain ⟨_, h2, _, h3, es', h1, rfl⟩ := h
          exact ⟨_, _, [_], es', rfl, h1, fun ds' fs hf => by simp [expandCommands, hf, h2, h3]⟩
        | obtain ⟨_, h2, _, h3, _, h4, es', h1, rfl⟩ := h
          exact ⟨_, _, [_], es', rfl, h1, fun ds' fs hf => by simp [expandCommands, hf, h2, h3, h4]⟩
  obtain ⟨A', n', e, es', h1, h2, h3⟩ := key _ h
  exact ⟨A', A', n', e, es', .refl _, h1, h2, h3⟩

theorem command_inline (h : Alias ds A S) {x : Sexp} {c : Command} (hok : okCommand ds x = true) (hc : command x = some c) :
    ∃ c', command (inlineCommand ds x) = some c' ∧ Follows ds A S c c' := by
  unfold okCommand at hok
  split at hok
  · -- `declare-const`
    rename_i y s
    unfold command at hc
    split at hc <;> (try contradiction) <;> rename_i heq <;> simp at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hc
    obtain ⟨a, h1, s', h2, rfl⟩ := hc
    obtain ⟨t, h3, h4⟩ := sort_inline h h2
    refine ⟨.declareConst a t, by simp [inlineCommand, command, h1, h3], follows_one h (by simp) (by simp) (fun _ => rfl) fun h' => ?_⟩
    simp only [numerals, expandCommands, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h' ⊢
    obtain ⟨s1, h5, es', h6, rfl⟩ := h'
    exact ⟨_, _, rfl, h6, fun ds' fs hf => ⟨s1, h4 _ h5, fs, hf, rfl⟩⟩
  · -- `declare-fun`
    rename_i y ss s
    unfold command at hc
    split at hc <;> (try contradiction) <;> rename_i heq <;> simp at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hc
    obtain ⟨a, h1, ss', h7, s', h2, rfl⟩ := hc
    obtain ⟨t, h3, h4⟩ := sort_inline h h2
    obtain ⟨ts, h8, h9⟩ := sorts_inline h h7
    refine ⟨.declareFun a ts t, by simp [inlineCommand, command, h1, h3, h8], follows_one h (by simp) (by simp) (fun _ => rfl) fun h' => ?_⟩
    simp only [numerals, expandCommands, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h' ⊢
    obtain ⟨ss1, h10, s1, h5, es', h6, rfl⟩ := h'
    exact ⟨_, _, rfl, h6, fun ds' fs hf => ⟨ss1, h9 _ h10, s1, h4 _ h5, fs, hf, rfl⟩⟩
  · -- `define-const`
    rename_i y s t
    unfold command at hc
    split at hc <;> (try contradiction) <;> rename_i heq <;> simp at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hc
    obtain ⟨a, h1, s', h2, F, h7, rfl⟩ := hc
    obtain ⟨t', h3, h4⟩ := sort_inline h h2
    obtain ⟨G, h8, h9⟩ := term_inline h hok h7
    refine ⟨.defineFun a [] t' G, by simp [inlineCommand, command, h1, h3, h8], follows_one h (by simp) (by simp) (fun _ => rfl) fun h' => ?_⟩
    simp only [numerals, expandCommands, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h' ⊢
    obtain ⟨vs, h11, s1, h5, F', h10, es', h6, rfl⟩ := h'
    exact ⟨_, _, rfl, h6, fun ds' fs hf => ⟨vs, h11, s1, h4 _ h5, F', h9 _ _ h10, fs, hf, rfl⟩⟩
  · -- `define-fun`
    rename_i y ps s t
    unfold command at hc
    split at hc <;> (try contradiction) <;> rename_i heq <;> simp at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hc
    obtain ⟨a, h1, vs, h12, s', h2, F, h7, rfl⟩ := hc
    obtain ⟨t', h3, h4⟩ := sort_inline h h2
    obtain ⟨G, h8, h9⟩ := term_inline h hok h7
    obtain ⟨ws, h13, h14⟩ := vars_inline h h12
    refine ⟨.defineFun a ws t' G, by
      simp only [inlineCommand, command, h1, h3, h8, h13, Option.bind_eq_bind, Option.bind_some, Option.pure_def], follows_one h (by simp) (by simp) (fun _ => rfl) fun h' => ?_⟩
    simp only [numerals, expandCommands, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h' ⊢
    obtain ⟨vs, h11, s1, h5, F', h10, es', h6, rfl⟩ := h'
    exact ⟨_, _, rfl, h6, fun ds' fs hf => ⟨vs, h14 _ h11, s1, h4 _ h5, F', h9 _ _ h10, fs, hf, rfl⟩⟩
  · -- `assert`
    rename_i t
    obtain ⟨F, h7, rfl⟩ := Option.map_eq_some_iff.mp (show Command.assertion <$> term t = some c from hc)
    obtain ⟨G, h8, h9⟩ := term_inline h hok h7
    refine ⟨.assertion G, by simp [inlineCommand, command, h8], follows_one h (by simp) (by simp) (fun _ => rfl) fun h' => ?_⟩
    simp only [numerals, expandCommands, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h' ⊢
    obtain ⟨F', h10, es', h6, rfl⟩ := h'
    exact ⟨_, _, rfl, h6, fun ds' fs hf => ⟨F', h9 _ _ h10, fs, hf, rfl⟩⟩
  · -- `declare-sort`
    rename_i a y
    split at hok <;> try contradiction
    rename_i x hx
    have hu : x ∉ used ds := by simpa using hok
    unfold command at hc
    split at hc <;> (try contradiction) <;> rename_i heq <;> simp at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hc
    obtain ⟨a', h1, m, h2, rfl⟩ := hc
    unfold symbol at h1
    split at h1 <;> try contradiction
    obtain rfl := Option.some.inj h1
    refine ⟨.declareSort a m, by simp [inlineCommand, command, symbol, hx, h2], by simp, by simp, fun _ => rfl, fun h' => ?_⟩
    simp only [numerals, expandCommands, Option.bind_eq_bind, hx, Option.bind_some] at h' ⊢
    have hl : ds.lookup x = none := by
      by_contra hc
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hc
      exact hu (lookup_used hb).1
    rw [← h.others x hl]
    split at h' <;> try contradiction
    rename_i h3
    split at h'
    · rename_i h4
      exact ⟨_, _, _, [], _, h.declare hu, rfl, h', fun ds' fs hf => by rw [ite_eq_right h3, ite_eq_left h4]; exact hf⟩
    · rename_i h4
      split at h' <;> try contradiction
      rename_i h5
      exact ⟨_, _, _, [], _, h.declare hu, rfl, h', fun ds' fs hf => by
        rw [ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]; exact hf⟩
  · -- The commands that say nothing of the problem
    rename_i w xs _ _ _ _ _ _
    rw [Bool.and_eq_true] at hok
    have hw := hok.1
    simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    have hi : inlineCommand ds (.expr (.atom w :: xs)) = .expr (.atom w :: xs) := by
      unfold inlineCommand
      split <;> rename_i heq <;> first | rfl | (rcases hw with rfl | rfl <;> simp at heq)
    rw [hi]
    refine ⟨c, hc, follows_one h id (fun h1 h2 => ⟨h1, h2⟩) (fun _ => rfl) fun {real n cs es} h' => ?_⟩
    have hk : (∃ k v, c = .setInfo k v) ∨ (∃ k v, c = .setOption k v) := by
      unfold command at hc
      split at hc <;> rename_i heq <;> try contradiction
      all_goals try (rcases hw with rfl | rfl <;> (simp at heq; done))
      all_goals
        split at hc <;> try contradiction
        obtain rfl := Option.some.inj hc
        simp
    rcases hk with ⟨k, v, rfl⟩ | ⟨k, v, rfl⟩ <;>
    · simp only [numerals, expandCommands, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h' ⊢
      obtain ⟨es', h6, rfl⟩ := h'
      exact ⟨_, _, rfl, h6, fun ds' fs hf => ⟨fs, hf, rfl⟩⟩
  · contradiction

theorem problem_step {x : Sexp} {xs : List Sexp} {c : Command} (hc : command x = some c) (h1 : c ≠ .checkSat) (h2 : c ≠ .exit) :
    problem (x :: xs) = (problem xs).map (c :: ·) := by
  rw [ReaderSyntax.problem_command (ReaderSyntax.command_not_assuming hc), hc]
  cases c <;> first | contradiction | rfl

/-- **Noesis reads the same without the defined sorts.** -/
theorem problem_inline {ok : Defs → Sexp → Bool} : ∀ {xs : List Sexp} {ds : Defs} {A S : SortScope} {n : Nat} {real : Bool}
    {xs' : List Sexp} {cs es : List Command}, inlineFile ok ds xs = some xs' → problem xs = some cs → Alias ds A S →
    expandCommands [] A n (readNumerals real cs) = some es →
    ∃ cs', problem xs' = some cs' ∧ expandCommands [] S n (readNumerals real cs') = some es := by
  intro xs
  induction xs with
  | nil => intro ds A S n real xs' cs es _ h; contradiction
  | cons x xs ih =>
    intro ds A S n real xs' cs es hi hp hA he
    -- A command that stays.
    have stays : ∀ {x' : Sexp} {xs'' : List Sexp}, xs' = x' :: xs'' → inlineFile ok ds xs = some xs'' →
        (∀ c, command x = some c → ∃ c', command x' = some c' ∧ Follows ds A S c c') → (∃ c, command x = some c) →
        ∃ cs', problem xs' = some cs' ∧ expandCommands [] S n (readNumerals real cs') = some es := by
      rintro x' xs'' rfl hr hc ⟨c, h1⟩
      have only : ∀ {y : Sexp} {ys : List Sexp} {d : Command}, command y = some d → problem (y :: ys) = (some d).bind fun
          | .checkSat => some [.checkSat]
          | .exit => none
          | c => (problem ys).map (c :: ·) := fun h => h ▸ ReaderSyntax.problem_command (ReaderSyntax.command_not_assuming h)
      obtain ⟨c', h2, hf⟩ := hc c h1
      by_cases h3 : c = .checkSat
      · obtain rfl := hf.check h3
        subst h3
        rw [only h1] at hp
        obtain rfl := Option.some.inj hp
        exact ⟨[.checkSat], only h2, he⟩
      by_cases h4 : c = .exit
      · subst h4
        rw [only h1] at hp
        contradiction
      obtain ⟨h5, h6⟩ := hf.other h3 h4
      rw [problem_step h1 h3 h4] at hp
      obtain ⟨rest, h7, rfl⟩ := Option.map_eq_some_iff.mp hp
      rw [numerals_cons] at he
      obtain ⟨A', S', n', e, es', hA', rfl, h8, h9⟩ := hf.step he
      obtain ⟨cs', h10, h11⟩ := ih hr h7 hA' h8
      refine ⟨c' :: cs', by rw [problem_step h2 h5 h6, h10]; rfl, ?_⟩
      rw [numerals_cons, hf.next]
      exact h9 _ _ h11
    unfold inlineFile at hi
    split at hi
    · contradiction
    · -- `define-sort`
      rename_i a s ys heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      split at hi <;> try contradiction
      rename_i x hx
      split at hi <;> try contradiction
      have hs : symbol a = some a := by simp [symbol, hx]
      cases hs' : sort s with
      | none => simp [problem, command, hs, hs'] at hp
      | some t =>
        rw [problem_step (c := .defineSort a [] t) (by simp [command, hs, hs']) (by simp) (by simp)] at hp
        obtain ⟨rest, h7, rfl⟩ := Option.map_eq_some_iff.mp hp
        simp only [readNumerals, expandCommands, Option.bind_eq_bind, Option.bind_eq_some_iff, List.mapM_nil, hx,
          Option.pure_def, Option.some.injEq] at he
        obtain ⟨_, rfl, _, rfl, he⟩ := he
        split at he <;> try contradiction
        simp only [Option.bind_eq_some_iff, List.map_nil, List.nil_append] at he
        obtain ⟨t', h8, he⟩ := he
        exact ih hi h7 (hA.define hs' h8) he
    · -- `check-sat`
      rename_i heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      obtain rfl := Option.some.inj hi
      obtain rfl : [Command.checkSat] = cs := Option.some.inj hp
      exact ⟨_, rfl, he⟩
    · rename_i heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      split at hi
      · rename_i hd
        obtain rfl := List.isEmpty_iff.mp hd
        obtain ⟨xs'', h1, h2⟩ := Option.map_eq_some_iff.mp hi
        rcases ReaderSyntax.problem_cons hp with ⟨ts, Fs, rfl, hF, rfl⟩ | ⟨c, hc, -⟩
        · -- `check-sat-assuming`
          subst h2
          rw [hA.same rfl] at he
          exact ⟨_, by simp [problem, hF], he⟩
        refine stays h2.symm h1 (fun c hc => ⟨c, hc, ?_⟩) ⟨c, hc⟩
        rw [hA.same rfl]
        exact follows_self c
      · split at hi <;> try contradiction
        rename_i hok
        rw [Bool.and_eq_true] at hok
        obtain ⟨xs'', h1, h2⟩ := Option.map_eq_some_iff.mp hi
        refine stays h2.symm h1 (fun c hc => command_inline hA hok.1 hc) ?_
        rcases ReaderSyntax.problem_cons hp with ⟨ts, Fs, rfl, -⟩ | ⟨c, hc, -⟩
        · simp [okCommand] at hok
        · exact ⟨c, hc⟩

/-- A text that defines no sorts before its `check-sat` stays as it is up to there. -/
theorem problem_same {ok : Defs → Sexp → Bool} : ∀ {xs xs' : List Sexp} {cs : List Command} {real : Bool},
    inlineFile ok [] xs = some xs' → problem xs = some cs → (readNumerals real cs).any Command.bindsSort = false →
    problem xs' = some cs := by
  intro xs
  induction xs with
  | nil => intro xs' cs real _ h; contradiction
  | cons x xs ih =>
    intro xs' cs real hi hp hb
    rcases ReaderSyntax.problem_cons hp with ⟨ts, Fs, rfl, hF, rfl⟩ | ⟨c, h1, -⟩
    · -- `check-sat-assuming`
      simp only [inlineFile, List.isEmpty_nil, ite_true, Sexp.expr.injEq, List.cons.injEq, reduceCtorEq, and_false,
        imp_false, not_false_eq_true, implies_true] at hi
      obtain ⟨xs'', -, rfl⟩ := Option.map_eq_some_iff.mp hi
      simp [problem, hF]
    unfold inlineFile at hi
    split at hi
    · contradiction
    · -- A `define-sort` would be one of the commands.
      rename_i a s ys heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      simp only [command, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h1
      obtain ⟨a', h2, ps, h3, t, h4, rfl⟩ := h1
      rw [problem_step (c := .defineSort a' ps t) (by simp only [command, h2, h3, h4, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]) (by simp) (by simp)] at hp
      obtain ⟨rest, -, rfl⟩ := Option.map_eq_some_iff.mp hp
      simp [readNumerals, Command.bindsSort] at hb
    · obtain rfl := Option.some.inj hi
      rename_i heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      exact hp
    · rename_i heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      rw [ite_eq_left (by rfl)] at hi
      obtain ⟨xs'', h2, rfl⟩ := Option.map_eq_some_iff.mp hi
      by_cases h3 : c = .checkSat
      · subst h3
        rw [ReaderSyntax.problem_command (ReaderSyntax.command_not_assuming h1), h1] at hp ⊢
        exact hp
      by_cases h4 : c = .exit
      · subst h4
        rw [ReaderSyntax.problem_command (ReaderSyntax.command_not_assuming h1), h1] at hp
        contradiction
      rw [problem_step h1 h3 h4] at hp ⊢
      obtain ⟨rest, h7, rfl⟩ := Option.map_eq_some_iff.mp hp
      rw [numerals_cons, List.any_cons, Bool.or_eq_false_iff] at hb
      rw [ih h2 h7 hb.2]
      rfl

/-- **Noesis has the same problem for the text without the defined sorts.** -/
theorem reads_inline [LogosTheories.Dialect] {ok : Defs → Sexp → Bool} {naming : Nat → String → native_String} {real : Bool} {n k : Nat}
    {items : List (String × LogosTheories.Item)} {xs xs' : List Sexp} {cs : List Command} {p : LogosTheories.Problem}
    (hi : inlineFile ok [] xs = some xs') (hx : problem xs = some cs) (hp : ReaderSyntax.ReadsFrom [] naming real [] n k items cs p) :
    ∃ cs', problem xs' = some cs' ∧ ReaderSyntax.ReadsFrom [] naming real [] n k items cs' p := by
  obtain ⟨es, h | ⟨h1, h2, rfl⟩, h3⟩ := hp
  · obtain ⟨cs', h4, h5⟩ := problem_inline hi hx (.refl []) h
    exact ⟨cs', h4, es, .inl h5, h3⟩
  · exact ⟨cs, problem_same hi hx h2, _, .inr ⟨h1, h2, rfl⟩, h3⟩

end Noesis.SortDefinitions
