import EremosAssertions
import EremosBlockCommands

/-!
# Definitions of functions

**After a definition that both read, its name stands for the same.** Without parameters, that is a term.
With parameters, it is a function, whose body Eremos reads where the function is used. `EremosPatterns`
shows that a call then gives the same for both.
-/

namespace Noesis.EremosNodes

set_option autoImplicit false

open Smtm SmtEval
open Eremos (Node Op Srt Builder ReadM Global Item Locals)
open Eremos.Reader (Task run)
open SmtLib (symbolName)
open SmtLib.Syntax (SortScope SortExpr SortedVar Expr)
open EremosNames (Agree SameName NewNames ProperNames checkFresh_ok insert_lookup)
open EremosLexer (ofSexp ofSexps)
open ReaderSyntax
open EremosSyntax
open LogosTheories (Read applyDefined readFunction)

/-- What Eremos sees of the parameter `p`. -/
def IsParam (b : Builder) (t : Eremos.Sexp) (p : String × Srt) : Prop :=
  ∃ srt, t = .list [.symbol p.1, srt] ∧ Eremos.Reader.readSort srt b = .ok (p.2, b)

theorem checkBody_same {x : String} {params : List (String × Srt)} {result : Srt} {body : Eremos.Sexp}
    {b b' : Builder} {u : Unit} (h : Eremos.Reader.checkBody x params result body b = .ok (u, b')) : b = b' := by
  unfold Eremos.Reader.checkBody at h
  obtain ⟨_, _, h1, h2⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := get_ok.mp h1
  generalize StateT.run _ _ = r at h2
  rcases r with (_ | _) | _
  · exact (malformed_ok.mp h2).elim
  · exact (pure_ok.mp h2).2
  · exact (pure_ok.mp h2).2

/-- What Eremos does for a definition. -/
theorem define_parts {x : String} {ps : List Eremos.Sexp} {srt body : Eremos.Sexp} {b b' : Builder} {u : Unit}
    (h : Eremos.Reader.define x ps srt body b = .ok (u, b')) :
    Eremos.Reader.isTheorySymbol x = false ∧ b.globals[x]? = none ∧
      ((ps = [] ∧ srt = .symbol "RegLan" ∧ ∃ e b1, Eremos.Reader.readRegex body b = .ok (e, b1) ∧
          b' = { b1 with globals := b1.globals.insert x (.regex e) }) ∨
        ∃ result, Eremos.Reader.readSort srt b = .ok (result, b) ∧
          ((ps = [] ∧ ∃ i b1, Eremos.Reader.readTerm body result b = .ok (i, b1) ∧
              b' = { b1 with globals := b1.globals.insert x (.term i) }) ∨
            ps ≠ [] ∧ ∃ params, List.Forall₂ (IsParam b) ps params ∧
              b' = { b with
                scopes := b.scopes.push { globals := b.globals, sortNames := b.sortNames }
                globals := b.globals.insert x (.function params result body b.scopes.size) })) := by
  unfold Eremos.Reader.define at h
  obtain ⟨_, b1, h1, h2⟩ := bind_ok.mp h
  clear h
  obtain ⟨rfl, ht, hg⟩ := checkFresh_ok h1
  refine ⟨ht, hg, ?_⟩
  have regular : ∀ {ps : List Eremos.Sexp} {srt : Eremos.Sexp}, (do
      let result ← Eremos.Reader.readSort srt
      if ps.isEmpty then Eremos.Reader.addGlobal x (.term (← Eremos.Reader.readTerm body result))
      else
        let params ← ps.mapM fun
          | .list [.symbol x, srt] => return (x, ← Eremos.Reader.readSort srt)
          | _ => Eremos.Reader.malformed "expected a parameter"
        Eremos.Reader.readBindings.checkDuplicates (params.map (·.1))
        Eremos.Reader.checkBody x params result body
        let scope := (← get).scopes.size
        modify fun b => { b with
          scopes := b.scopes.push { globals := b.globals, sortNames := b.sortNames } }
        Eremos.Reader.addGlobal x (.function params result body scope) : ReadM Unit) b = .ok (u, b') →
      ∃ result, Eremos.Reader.readSort srt b = .ok (result, b) ∧
          ((ps = [] ∧ ∃ i b1, Eremos.Reader.readTerm body result b = .ok (i, b1) ∧
              b' = { b1 with globals := b1.globals.insert x (.term i) }) ∨
            ps ≠ [] ∧ ∃ params, List.Forall₂ (IsParam b) ps params ∧
              b' = { b with
                scopes := b.scopes.push { globals := b.globals, sortNames := b.sortNames }
                globals := b.globals.insert x (.function params result body b.scopes.size) }) := by
    intro ps srt h
    obtain ⟨result, b2, h3, h4⟩ := bind_ok.mp h
    clear h
    obtain ⟨-, rfl⟩ := EremosSorts.form _ h3
    refine ⟨result, h3, ?_⟩
    split at h4
    · rename_i hp
      obtain ⟨i, b2, h5, h6⟩ := bind_ok.mp h4
      exact .inl ⟨by simpa using hp, i, b2, h5, (modify_ok.mp h6).symm⟩
    · rename_i hp
      obtain ⟨params, b2, h5, h6⟩ := bind_ok.mp h4
      clear h4
      obtain ⟨rfl, h7⟩ := EremosBlocks.mapM_same (R := IsParam) (by
        intro t p b b' h
        split at h
        · obtain ⟨T, b2, h1, h2⟩ := bind_ok.mp h
          obtain ⟨-, rfl⟩ := EremosSorts.form _ h1
          obtain ⟨rfl, rfl⟩ := pure_ok.mp h2
          exact ⟨rfl, _, rfl, h1⟩
        · exact (malformed_ok.mp h).elim) h5
      obtain ⟨_, b2, h8, h9⟩ := bind_ok.mp h6
      clear h6
      obtain ⟨rfl, -⟩ := duplicates_ok h8
      obtain ⟨_, b2, h10, h11⟩ := bind_ok.mp h9
      clear h9
      obtain rfl := checkBody_same h10
      obtain ⟨_, _, h12, h13⟩ := bind_ok.mp h11
      clear h11
      obtain ⟨rfl, rfl⟩ := get_ok.mp h12
      obtain ⟨_, b2, h14, h15⟩ := bind_ok.mp h13
      clear h13
      obtain rfl := modify_ok.mp h14
      exact .inr ⟨by simpa using hp, params, h7, (modify_ok.mp h15).symm⟩
  dsimp only at h2
  generalize hq : (srt, ps) = q at h2
  split at h2
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
    obtain ⟨r, b2, h3, h4⟩ := bind_ok.mp h2
    exact .inl ⟨rfl, rfl, r, b2, h3, (modify_ok.mp h4).symm⟩
  · exact .inr (regular h2)

variable {real : Bool} {scope : SortScope} {n : Nat} {items : List (String × LogosTheories.Item)}

/-- **Both read the same parameters.** -/
theorem params_ok {b : Builder} (hr : Agree real scope n items b) : ∀ {xs : List Sexp} {vs vs' : List SortedVar}
    {names : List String} {Ts : List SmtType} {params : List (String × Srt)}, (∀ x ∈ xs, ProperNames x) →
    xs.mapM SmtLib.Syntax.sortedVar = some vs → ExpandsVars scope vs vs' → SmtLib.paramNames vs' = some names →
    (vs'.map (·.2)).mapM LogosTheories.sort = some Ts → List.Forall₂ (IsParam b) (xs.map ofSexp) params →
    names = params.map (·.1) ∧ Ts = params.map (·.2.toSmt) ∧ ∀ p ∈ params, Name p.1
  | [], vs, vs', names, Ts, params, _, h1, h2, h3, h4, h5 => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h1
    subst h1
    cases h2
    cases h5
    simp only [SmtLib.paramNames, Option.some.injEq] at h3
    simp only [List.map_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at h4
    exact ⟨h3.symm, h4.symm, by simp⟩
  | x :: xs, vs, vs', names, Ts, params, hb, h1, h2, h3, h4, h5 => by
    rw [List.map_cons] at h5
    cases h5 with
    | @cons _ p _ params h5 h6 =>
    obtain ⟨srt, h5, h7⟩ := h5
    obtain ⟨us, rfl, hus⟩ := ofSexp_list h5
    obtain ⟨u, us, rfl, hu, hus⟩ := ofSexps_cons hus
    obtain ⟨z, us, rfl, hz, hus⟩ := ofSexps_cons hus
    obtain rfl := ofSexps_nil hus
    obtain ⟨a, rfl, ha⟩ := ofSexp_atom hu (by simp)
    simp only [List.mapM_cons, SmtLib.Syntax.sortedVar, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h1
    obtain ⟨_, ⟨a', ha', S, hS, rfl⟩, vs, hvs, rfl⟩ := h1
    obtain ⟨rfl, hname⟩ := name_ok ha ha'
    cases h2 with
    | @cons _ q _ qs h8 h9 =>
      obtain ⟨a, S'⟩ := q
      obtain ⟨rfl, h8⟩ := h8
      simp only [SmtLib.paramNames, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h3
      obtain ⟨m, hm, ms, hms, rfl⟩ := h3
      obtain rfl := Option.some.inj (hm.symm.trans hname)
      simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h4
      obtain ⟨T, hT, Ts, hTs, rfl⟩ := h4
      subst hz
      obtain ⟨rfl, -⟩ := EremosSorts.readSort_ok z hr.sorts hS h8 (sort_read hT) h7
      obtain ⟨rfl, rfl, h10⟩ := params_ok hr (fun x hx => hb x (.tail _ hx)) hvs h9 hms hTs h6
      refine ⟨rfl, rfl, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ((hb _ (.head _)).mem (.head _)).atom hname
      · exact h10 q hq

/-- **After a definition that both read, the name stands for the same.** -/
theorem define_ok {b b' : Builder} {x : String} {ps : List Sexp} {y z : Sexp} {vs vs' : List SortedVar}
    {s s' : SortExpr} {F F' : Expr} {names : List String} {Ts : List SmtType} {T : SmtType} {item : LogosTheories.Item}
    {u : Unit} (hr : Agree real scope n items b) (hx : Name x) (hvs : ps.mapM SmtLib.Syntax.sortedVar = some vs)
    (hes : ExpandsVars scope vs vs') (hy : SmtLib.Syntax.sort y = some s) (he : Expands scope s s')
    (hz : SmtLib.Syntax.term z = some F) (hF : ExpandsTerm real scope F F') (hbar : ProperNames z)
    (hps : ∀ p ∈ ps, ProperNames p) (hnames : SmtLib.paramNames vs' = some names)
    (hTs : (vs'.map (·.2)).mapM LogosTheories.sort = some Ts) (hT : LogosTheories.sort s' = some T)
    (hi : readFunction items names Ts T F' = some item)
    (h : Eremos.Reader.define x (ps.map ofSexp) (ofSexp y) (ofSexp z) b = .ok (u, b')) :
    Agree real scope n ((x, item) :: items) b' ∧ Grows b.nodes b'.nodes ∧ (ps = [] → b'.scopes = b.scopes) := by
  obtain ⟨ht, hg, h⟩ := define_parts h
  have hnew : items.lookup x = none := hr.known x hx hg
  -- A definition without parameters: what the body stands for.
  have value : ps = [] → ∃ r0 r, LogosTheories.read { items } F' = some r0 ∧ LogosTheories.castRead T r0 = some r ∧
      item = .term r := by
    rintro rfl
    obtain rfl := Option.some.inj hvs
    cases hes
    obtain rfl := Option.some.inj hnames
    obtain rfl := Option.some.inj hTs
    simp only [readFunction, applyDefined, Option.bind_eq_bind, Option.map_eq_some_iff,
      Option.bind_eq_some_iff] at hi
    obtain ⟨r, ⟨rs, h0, r0, h1, h2⟩, rfl⟩ := hi
    obtain rfl := Option.some.inj h0
    exact ⟨r0, r, h1, h2, rfl⟩
  have start : InScope items { items } {} b := ⟨by simp, by simp, fun _ _ => rfl, rfl⟩
  have body : ∀ {r0 : Read} {j : Item} {b1 : Builder}, LogosTheories.read { items } F' = some r0 →
      run [.read (ofSexp z) {}] [] b = .ok (j, b1) → Agree real scope n items b1 ∧ Adds b b1 ∧ Shows b1 j r0 := by
    intro r0 j b1 h1 h2
    obtain ⟨j', b2, h3, hg, hj⟩ := reads_same (bodies_same items _) z hbar hr start ⟨F, F', hz, hF, h1⟩ h2
    rw [run] at h3
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h3
    exact ⟨hg.agree, hg.2, hj⟩
  -- The name stands for what the body stands for.
  have add : ∀ {g : Global} {b1 : Builder} {r : Read}, Agree real scope n items b1 → Adds b b1 → item = .term r →
      SameName real ((x, item) :: items) { b1 with globals := b1.globals.insert x g } x (some (.term r)) g →
      (∀ d c a, g ≠ .constructor d c a) → (∀ ps r t k, g ≠ .function ps r t k) →
      Agree real scope n ((x, item) :: items) { b1 with globals := b1.globals.insert x g } := by
    rintro g b1 r ha had rfl hs hg1 hg2
    refine Agree.add ha (new := [_]) (.single hx ht hg1 ?_ fun y hy => ?_) (fun y g hy => ?_) insert_lookup
      ⟨ha.good.1, ha.good.2, ha.good.3, ha.good.4, ha.good.5⟩ ⟨ha.sorts.1, ha.sorts.2, ha.sorts.3⟩
      rfl rfl rfl rfl rfl (.refl _) fun y ps r t k hy => ?_
    · rw [List.lookup_cons, beq_self_eq_true]
      exact hs
    · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hy]
      rfl
    · rw [List.lookup_cons] at hy
      split at hy
      · rename_i he
        rw [eq_of_beq he]
        exact hnew
      · contradiction
    · rw [List.lookup_cons] at hy
      split at hy
      · exact absurd (Option.some.inj hy) (hg2 _ _ _ _)
      · contradiction
  rcases h with ⟨hp, hy', e, b1, h1, rfl⟩ | ⟨result, h1, ⟨hp, i, b1, h2, rfl⟩ | ⟨hp, params, h2, rfl⟩⟩
  · -- A regular expression.
    obtain ⟨r0, r, h2, h5, rfl⟩ := value (by simpa using hp)
    unfold Eremos.Reader.readRegex at h1
    obtain ⟨j, b2, h3, h4⟩ := bind_ok.mp h1
    obtain ⟨ha, had, hj⟩ := body h2 h3
    cases hj with
    | term => exact (malformed_ok.mp h4).elim
    | regex h6 h7 =>
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h4
    obtain rfl : T = .RegLan := by
      obtain ⟨k, rfl, hk⟩ := EremosSorts.theory_sort hr.sorts hy he hy' (by decide) (by decide)
      simpa [LogosTheories.readSort, hk] using (sort_read hT).symm
    obtain rfl := castRead_self h7 h5
    exact ⟨add ha had rfl (.regex h6 h7) (by simp) (by simp), had.nodes, fun _ => had.scopes⟩
  · obtain rfl : ps = [] := by simpa using hp
    obtain ⟨rfl, -⟩ := EremosSorts.readSort_ok y hr.sorts hy he (sort_read hT) h1
    obtain ⟨r0, r, h3, h4, rfl⟩ := value rfl
    unfold Eremos.Reader.readTerm Eremos.Reader.runTerm at h2
    obtain ⟨i', b2, h5, h6⟩ := bind_ok.mp h2
    obtain ⟨j, b3, h7, h8⟩ := bind_ok.mp h5
    obtain ⟨ha, had, hj⟩ := body h3 h7
    cases hj with
    | regex => exact (malformed_ok.mp h8).elim
    | @term _ srt _ hi2 hsrt =>
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h8
    obtain ⟨_, _, h9, h10⟩ := bind_ok.mp h6
    obtain ⟨rfl, rfl⟩ := get_ok.mp h9
    obtain ⟨hs, h11⟩ := refuse_ok h10
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h11
    obtain rfl : srt = result := by simpa [hi2.sort] using hs
    obtain rfl := castRead_self hsrt h4
    exact ⟨add ha had rfl (.term ⟨_, ⟨hi2.sort, hi2.term⟩, hsrt⟩) (by simp) (by simp), had.nodes, fun _ => had.scopes⟩
  · have hp : ps ≠ [] := by simpa using hp
    obtain ⟨rfl, -⟩ := EremosSorts.readSort_ok y hr.sorts hy he (sort_read hT) h1
    obtain ⟨rfl, rfl, hbars⟩ := params_ok hr hps hvs hes hnames hTs h2
    have hne : params ≠ [] := by
      rintro rfl
      cases h2' : ps.map ofSexp with
      | nil => exact hp (by simpa using h2')
      | cons => rw [h2'] at h2; cases h2
    obtain rfl : item = .function params.length (applyDefined items (params.map (·.1)) (params.map (·.2.toSmt))
        result.toSmt F') := by
      unfold readFunction at hi
      split at hi
      · rename_i h; exact absurd (by simpa using h) hne
      · dsimp only at hi
        split at hi <;> try contradiction
        rw [List.length_map] at hi
        exact (Option.some.inj hi).symm
    refine ⟨Agree.add hr (new := [_]) (.single hx ht (by simp) ?_ fun y hy => ?_) (fun y g hy => ?_) insert_lookup
      ⟨hr.good.1, hr.good.2, hr.good.3, hr.good.4, hr.good.5⟩ ⟨hr.sorts.1, hr.sorts.2, hr.sorts.3⟩
      rfl rfl rfl rfl rfl (.push _ _) fun y ps r t k hy => ?_, .refl _, fun h => absurd h hp⟩
    · rw [List.lookup_cons, beq_self_eq_true]
      refine .function hx hne hbars hz hbar hF (names := ⟨b.globals, b.sortNames⟩) Array.getElem?_push_size
        hr.toSameScope (fun w g hw => ?_) (by simp)
      refine SameName.grow hr.good ?_ ?_ ?_ (fun v i _ hv => ?_) (hr.names w g hw)
      · exact .refl _
      · exact .refl _
      · exact .push _ _
      rw [List.singleton_append, List.lookup_cons]
      split
      · rename_i he
        rw [eq_of_beq he, hnew] at hv
        contradiction
      · exact hv
    · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hy]
      rfl
    · rw [List.lookup_cons] at hy
      split at hy
      · rename_i he
        rw [eq_of_beq he]
        exact hnew
      · contradiction
    · rw [List.lookup_cons] at hy
      split at hy
      · cases hy
        simp
      · contradiction

end Noesis.EremosNodes
