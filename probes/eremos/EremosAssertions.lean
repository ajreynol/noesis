import EremosReader

/-!
# Eremos reads the right terms

**Where Noesis reads a term and Eremos does too, it is the same term.** The proof is by induction
over the text. The same follows for assertions, except for a `distinct` with annotations.
-/

namespace Noesis.EremosNodes

set_option autoImplicit false

open Smtm SmtEval
open Eremos (Node Op Srt Builder ReadM Global Item Locals)
open Eremos.Reader (Task start run)
open SmtLib (symbolName numeralValue literalValue)
open SmtLib.Syntax (SortScope SortedVar Expr)
open EremosNames (Top Within Agree SameName ProperNames)
open EremosLexer (atomOf ofSexp ofSexps ofSexps_eq)
open EremosSorts (atomOf_symbol atomOf_numeral ofSexp_reserved)
open ReaderSyntax
open EremosSyntax
open LogosTheories (Read Scope build)

attribute [local instance] EremosWords.style

variable {real : Bool} {scope : SortScope} {n : Nat} {top : Top} {items : List (String × LogosTheories.Item)}

/-- A term with `:named` gives its name to Eremos, and none to Noesis. -/
theorem Within.named {b : Builder} {s : String} {j : Item} (h : Within real scope n top items b) (hs : Name s)
    (ht : Eremos.Reader.isTheorySymbol s = false) (hc : Eremos.Reader.textConstant? s = none)
    (hg : b.globals[s]? = none) (hj : Valid b j) :
    Within real scope n top items { b with globals := b.globals.insert s (EremosNodes.named j) } := by
  have one : ∀ {x : String} {g : Global}, [(s, EremosNodes.named j)].lookup x = some g → x = s ∧ g = EremosNodes.named j := by
    intro x g hx
    rw [List.lookup_cons] at hx
    split at hx
    · rename_i he
      exact ⟨eq_of_beq he, (Option.some.inj hx).symm⟩
    · contradiction
  have same : SameName real top.items { b with globals := b.globals.insert s (EremosNodes.named j) } s none (EremosNodes.named j) := by
    cases j with
    | term i => exact .named (by simpa [Valid, itemNodes] using hj) hc
    | regex => exact .namedRegex hc
  exact h.add (new := []) (.single hs ht (by cases j <;> simp [EremosNodes.named]) same (by simp))
    (fun x g hx => by rw [(one hx).1]; exact h.known s hs hg)
    EremosNames.insert_lookup ⟨h.good.1, h.good.2, h.good.3, h.good.4, h.good.5⟩
    ⟨h.count, h.sameSorts, h.theorySorts⟩ rfl rfl rfl rfl rfl (.refl _) (fun _ _ _ h => h) (Nat.le_refl _)
    fun x ps r t k hx => by have := (one hx).2; cases j <;> cases this

/-- A quantifier's patterns do not matter to Noesis. -/
theorem split_term {x : Sexp} {t' : Eremos.Sexp} {ps : List (List Eremos.Sexp)} {F : Expr}
    (h : Eremos.Reader.splitPatterns (ofSexp x) = (t', ps)) (hF : SmtLib.Syntax.term x = some F) :
    ∃ y, ofSexp y = t' ∧ SmtLib.Syntax.term y = some F ∧ sizeOf y ≤ sizeOf x ∧ (ProperNames x → ProperNames y) := by
  unfold Eremos.Reader.splitPatterns at h
  split at h
  · rename_i t as hx
    dsimp only at h
    split at h
    · obtain ⟨rfl, -⟩ := Prod.mk.inj h
      exact ⟨x, hx, hF, Nat.le_refl _, id⟩
    · obtain ⟨rfl, -⟩ := Prod.mk.inj h
      obtain ⟨us, rfl, hus⟩ := ofSexp_list hx
      obtain ⟨u, us, rfl, hu, hus⟩ := ofSexps_cons hus
      obtain ⟨y, us, rfl, hy, hus⟩ := ofSexps_cons hus
      obtain rfl := ofSexp_reserved hu
      exact ⟨y, hy, term_note hF, by simp; omega, fun h => h.mem (by simp)⟩
  · obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact ⟨x, rfl, hF, Nat.le_refl _, id⟩

theorem read_quantifier {exist : Bool} {sc : Scope} {vs : List SortedVar} {G : Expr} {r : Read}
    (h : LogosTheories.read sc (if exist then .existsE vs G else .forallE vs G) = some r) :
    ∃ r', LogosTheories.readQuantifier (fun inner => do
        let r ← LogosTheories.read inner G
        if r.sort = .Bool then some (r.notIf exist) else none) sc vs = some r' ∧
          r = r'.notIf exist := by
  cases exist <;> simp only [ite_true, ite_false, Bool.false_eq_true, LogosTheories.read,
    Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at h <;> obtain ⟨r', h1, rfl⟩ := h <;>
    exact ⟨r', h1, rfl⟩

/-- **Where Noesis reads a term and Eremos does too, it is the same term.** -/
theorem reads_same (hw : Bodies real n top) (x : Sexp) (hbar : ProperNames x) : ReadsSame real scope n top items x := by
  induction hz : sizeOf x using Nat.strongRecOn generalizing x with
  | ind k ih =>
  subst hz
  replace ih : ∀ u, sizeOf u < sizeOf x → ProperNames u → ReadsSame real scope n top items u :=
    fun u hu hb => ih _ hu u hb rfl
  intro sc l b tasks done R r ha hs hm h
  obtain ⟨F, F', hF, he, hr⟩ := hm
  obtain ⟨q, b1, h1, h'⟩ := run_read h
  have st := start_ok ha.checking h1
  clear h1 h
  rename' h' => h
  generalize ht : ofSexp x = t at st
  have node {i : Nat} {b1 : Builder} {v : Srt × SmtTerm} {r : Read} (h1 : Gives b b1 i v)
      (h : run tasks (.term i :: done) b1 = .ok R) (hr : Good b1 → Is b1 i v → Shows b1 (.term i) r)
         :
      ∃ i b1, run tasks (i :: done) b1 = .ok R ∧ Goes real scope n top items b b1 ∧ Shows b1 i r :=
    ⟨_, b1, h, h1.1.goes ha, hr h1.1.good h1.2⟩
  cases st with
  | numeral h1 =>
    obtain ⟨a, rfl, hat⟩ := ofSexp_atom ht (by simp)
    obtain ⟨rfl, hc⟩ := term_atom hF
    have hn := numeral_atom hat hc
    have hF' := expands_atom he
    rw [ha.numerals] at h1
    cases real with
    | false =>
      obtain rfl : F' = .atom a := by simpa using hF'
      simp only [LogosTheories.read, LogosTheories.readAtom, hn, Option.some.injEq] at hr
      subst hr
      exact node (mkInt_ok ha.good h1) h fun _ hi => .term hi rfl
    | true =>
      obtain ⟨hn', hs', d, hd, hv⟩ := numeral_point hn
      obtain rfl : F' = .atom (a ++ ".0") := by simpa [hn] using hF'
      obtain ⟨v, t, hv', ht', rfl⟩ := read_literal hn' hs' hr
      cases hd.symm.trans hv'
      cases ht'
      rw [hv]
      exact node (mkReal_ok ha.good h1) h fun _ hi => .term hi rfl
  | @symbol s j _ h1 =>
    obtain ⟨a, rfl, hat⟩ := ofSexp_atom ht (by simp)
    have hn := numeral_none hat (by simp)
    have hname : symbolName a = some s := by
      cases hs : symbolName a with
      | some m => rw [name_eq hat hs]
      | none =>
        obtain ⟨v, hv⟩ := atom_cases hF hn hs
        rcases literal_atom hv with h' | ⟨s, h'⟩ <;> rw [h'] at hat <;> contradiction
    obtain ⟨rfl, -⟩ := term_atom hF
    obtain rfl := expands_other he hn
    simp only [LogosTheories.read, LogosTheories.readAtom, hn, hname] at hr
    obtain ⟨hg, hj⟩ := symbol_shows ha hs (hbar.atom hname) h1 hr
    exact ⟨j, b1, h, hg, hj⟩
  | string h1 h2 =>
    obtain ⟨a, rfl, hat⟩ := ofSexp_atom ht (by simp)
    obtain ⟨rfl, -⟩ := term_atom hF
    obtain rfl := expands_other he (numeral_none hat (by simp))
    obtain ⟨v, t, hv, htm, rfl⟩ := read_literal (numeral_none hat (by simp))
      (symbol_none hat (by simp) (by simp)) hr
    cases v with
    | decimal => rw [(decimal_ok hv).2.2] at hat; contradiction
    | bits => rw [(bits_ok hv).2] at hat; contradiction
    | string cs =>
      obtain ⟨inner, h3, rfl⟩ := string_atom hv
      rw [h3] at hat
      obtain rfl := Eremos.Sexp.string.inj hat
      obtain ⟨rfl, rfl⟩ := text_ok h1
      simp only [LogosTheories.literalTerm] at htm
      split at htm
      · obtain rfl := Option.some.inj htm
        obtain ⟨s, h4⟩ := mkText_ok ha.good h2
        exact node h4 h literal_shows
      · contradiction
  | bits hp h2 =>
    obtain ⟨a, rfl, hat⟩ := ofSexp_atom ht (by simp)
    obtain ⟨rfl, -⟩ := term_atom hF
    obtain rfl := expands_other he (numeral_none hat (by simp))
    obtain ⟨v, t, hv, htm, rfl⟩ := read_literal (numeral_none hat (by simp))
      (symbol_none hat (by simp) (by simp)) hr
    cases v with
    | decimal =>
      rw [(decimal_ok hv).2.2] at hat
      obtain rfl := Eremos.Sexp.other.inj hat
      rw [(decimal_ok hv).1] at hp
      contradiction
    | bits =>
      rw [(bits_ok hv).2] at hat
      obtain rfl := Eremos.Sexp.other.inj hat
      rw [(bits_ok hv).1] at hp
      cases hp
      obtain rfl := Option.some.inj htm
      exact node (mkWord_ok ha.good h2).2.2 h literal_shows
    | string cs =>
      obtain ⟨inner, h3, rfl⟩ := string_atom hv
      rw [h3] at hat
      contradiction
  | decimal hp hq h2 =>
    obtain ⟨a, rfl, hat⟩ := ofSexp_atom ht (by simp)
    obtain ⟨rfl, -⟩ := term_atom hF
    obtain rfl := expands_other he (numeral_none hat (by simp))
    obtain ⟨v, t, hv, htm, rfl⟩ := read_literal (numeral_none hat (by simp))
      (symbol_none hat (by simp) (by simp)) hr
    cases v with
    | decimal =>
      rw [(decimal_ok hv).2.2] at hat
      obtain rfl := Eremos.Sexp.other.inj hat
      rw [(decimal_ok hv).2.1] at hq
      cases hq
      obtain rfl := Option.some.inj htm
      exact node (mkReal_ok ha.good h2) h literal_shows
    | bits =>
      rw [(bits_ok hv).2] at hat
      obtain rfl := Eremos.Sexp.other.inj hat
      rw [(bits_ok hv).1] at hp
      contradiction
    | string cs =>
      obtain ⟨inner, h3, rfl⟩ := string_atom hv
      rw [h3] at hat
      contradiction
  | @word f w m i _ hw h2 =>
    obtain ⟨us, rfl, hus⟩ := ofSexp_list ht
    obtain ⟨u, us, rfl, hu, hus⟩ := ofSexps_cons hus
    obtain ⟨g, us, rfl, hg, hw'⟩ := ofSexps_cons hus
    obtain rfl := ofSexp_reserved hu
    obtain ⟨a, rfl, hat⟩ := ofSexp_atom hg (by simp)
    obtain ⟨is, rfl, hsym, his⟩ := term_index hF
    obtain ⟨-, hname⟩ := name_ok hat hsym
    obtain ⟨es', rfl, hes⟩ := expands_indexed he
    cases hes
    obtain ⟨p, hp, -⟩ := wordName_prefix hw
    have hd : SmtLib.declaredIndexed a is = none := declared_none hname
      (by rintro rfl; have := congrArg String.toList hp; simp at this)
      (by rintro rfl; have := congrArg String.toList hp; simp at this)
    simp only [LogosTheories.read, LogosTheories.readAll, hd, Option.bind_eq_bind, Option.bind_some,
      Option.bind_none, Option.bind_eq_some_iff] at hr
    obtain ⟨g, hg, hr⟩ := hr
    have hi : Indices is [w] := indices_ok his hw'
    obtain rfl := word_builder hname hw hi hg
    obtain ⟨-, -, h3⟩ := mkWord_ok ha.good h2
    refine node h3 h fun hb hi => build_shows (fun M => ?_) hr hb (by simp) hi ?_
    · obtain ⟨m, -, h⟩ := LogosTheories.Dialect.indexedBuilder_agrees hg M
      exact ⟨m, h⟩
    · intro t' h'
      exact (Option.some.inj h').symm
  | char hp h2 =>
    obtain ⟨us, rfl, hus⟩ := ofSexp_list ht
    obtain ⟨u, us, rfl, hu, hus⟩ := ofSexps_cons hus
    obtain ⟨g, us, rfl, hg, hzs⟩ := ofSexps_cons hus
    obtain rfl := ofSexp_reserved hu
    obtain ⟨z, vs, rfl, hz, hnil⟩ := ofSexps_cons hzs
    obtain rfl := ofSexps_nil hnil
    obtain ⟨a, rfl, hat⟩ := ofSexp_atom hg (by simp)
    obtain ⟨e, rfl, hz⟩ := ofSexp_atom hz (by simp)
    obtain ⟨is, rfl, hsym, his⟩ := term_index hF
    obtain ⟨-, hname⟩ := name_ok hat hsym
    obtain ⟨es', rfl, hes⟩ := expands_indexed he
    cases hes
    have hd : SmtLib.declaredIndexed a is = none := declared_none hname (by decide) (by decide)
    simp only [LogosTheories.read, LogosTheories.readAll, hd, Option.bind_eq_bind, Option.bind_some,
      Option.bind_none, Option.bind_eq_some_iff] at hr
    obtain ⟨g, hg, hr⟩ := hr
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at his
    obtain ⟨i, h1, _, rfl, rfl⟩ := his
    obtain ⟨c, hc, rfl⟩ : ∃ c, LogosTheories.charConstant [i] = some c ∧
        LogosTheories.constantTerm (.String [c]) = g := by
      have hg : EremosTerms.indexedBuilder a [i] = some g := hg
      simp only [EremosTerms.indexedBuilder, hname, Option.bind_eq_bind, Option.bind_some] at hg
      exact Option.map_eq_some_iff.mp hg
    obtain rfl := char_index h1 hz hp hc
    obtain ⟨s, h4, h5⟩ := mkText_ok ha.good h2
    refine node ⟨h4, h5⟩ h fun hb hi => build_shows (fun M => ?_) hr hb (by simp) hi ?_
    · obtain ⟨m, -, h⟩ := LogosTheories.Dialect.indexedBuilder_agrees hg M
      exact ⟨m, h⟩
    · intro t' h'
      exact (Option.some.inj h').symm
  | @letE bs body hn =>
    obtain ⟨us, rfl, hus⟩ := ofSexp_list ht
    obtain ⟨u, us, rfl, hu, hus⟩ := ofSexps_cons hus
    obtain ⟨v, us, rfl, hv, hus⟩ := ofSexps_cons hus
    obtain ⟨y, us, rfl, rfl, hnil⟩ := ofSexps_cons hus
    obtain rfl := ofSexps_nil hnil
    obtain rfl := ofSexp_reserved hu
    obtain ⟨ys, rfl, hys⟩ := ofSexp_list hv
    obtain ⟨ds, G, rfl, hds, hG⟩ := term_let hF
    obtain ⟨ds', G', rfl, hds', hG'⟩ := expands_let he
    simp only [LogosTheories.read, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨rs, hrs, hr⟩ := hr
    obtain ⟨zs, h1, h2, h3, h5, h4⟩ :=
      means_let (fun y hy => (hbar.mem (.tail _ (.head _))).mem hy) hys hds hds' hrs
    dsimp only at h
    have : bs.map (fun x => Task.read x.2 l) = (zs.map ofSexp).map (.read · l) := by rw [h1]; simp
    rw [this, List.append_assoc] at h
    obtain ⟨is, b2, h, hg, hi⟩ := reads_shown (fun z hz => ih z (by have := (h4 z hz).1; simp; omega) (h4 z hz).2)
      ha hs h3 h
    have h := run_let h
    have hk : is.reverse.length = (bs.map (·.1)).length := by
      rw [← h2, List.length_reverse, hi.length_eq]; simp
    rw [List.take_left' hk, List.drop_left' hk, List.reverse_reverse, ← h2] at h
    obtain ⟨j, b3, h, hg2, hj⟩ := ih y (by simp; omega) (hbar.mem (by simp)) hg.1 ((hs.adds ha.good hg.2).replace (.inr rfl) h5 hi)
      ⟨G, G', hG, hG', hr⟩ h
    exact ⟨j, b3, h, hg.trans hg2, hj⟩
  | note =>
    obtain ⟨us, rfl, hus⟩ := ofSexp_list ht
    obtain ⟨u, us, rfl, hu, hus⟩ := ofSexps_cons hus
    obtain ⟨y, us, rfl, rfl, hus⟩ := ofSexps_cons hus
    obtain rfl := ofSexp_reserved hu
    exact ih y (by simp; omega) (hbar.mem (by simp)) ha hs ⟨F, F', term_note hF, he, hr⟩ h
  | @named _ as s hl hd hmem hshown =>
    obtain ⟨us, rfl, hus⟩ := ofSexp_list ht
    obtain ⟨u, us, rfl, hu, hus⟩ := ofSexps_cons hus
    obtain ⟨y, us, rfl, rfl, has⟩ := ofSexps_cons hus
    obtain rfl := ofSexp_reserved hu
    obtain ⟨j, b2, h, hg, hj⟩ :=
      ih y (by simp; omega) (hbar.mem (by simp)) ha hs ⟨F, F', term_note hF, he, hr⟩ h
    obtain ⟨h1, h2, h3⟩ := run_name h
    have hname : Name s := by
      rw [← has, ofSexps_eq] at hmem
      obtain ⟨u, hu, hs⟩ := List.mem_map.mp hmem
      obtain ⟨a, rfl, hat⟩ := ofSexp_atom hs (by simp)
      exact (hbar.mem (by simp [hu])).symbol hat
    have hc := hshown (by
      have := hbar.shown
      simp only [ofSexp, ofSexps, EremosNames.hides, EremosNames.hidesAny, Bool.or_eq_false_iff] at this
      exact has ▸ this.2.2)
    refine ⟨_, _, h3, ⟨Within.named hg.1 hname h1 hc h2 (hj.valid hg.1.good), ⟨hg.2.nodes, hg.2.sorts, hg.2.scopes⟩⟩, ?_⟩
    cases hj with
    | term hi hsort => exact .term ⟨hi.sort, hi.term⟩ hsort
    | regex h hs => exact .regex h hs
  | @quantifier exist xs body body' ps l' Ts _ hn hx hp =>
    obtain ⟨us, rfl, hus⟩ := ofSexp_list ht
    obtain ⟨u, us, rfl, hu, hus⟩ := ofSexps_cons hus
    obtain ⟨v, us, rfl, hv, hus⟩ := ofSexps_cons hus
    obtain ⟨y, us, rfl, rfl, hnil⟩ := ofSexps_cons hus
    obtain rfl := ofSexps_nil hnil
    obtain rfl := ofSexp_reserved hu
    obtain ⟨ys, rfl, hys⟩ := ofSexp_list hv
    obtain ⟨vs, G, rfl, hvs, hG⟩ := term_quantifier hF
    obtain ⟨vs', G', rfl, hvs', hG'⟩ := expands_quantifier he
    obtain ⟨r', hr', rfl⟩ := read_quantifier hr
    obtain ⟨sc', r0, h1, hs', hg, hterm, hsort⟩ := binds_same hx
      (fun y hy => (hbar.mem (.tail _ (.head _))).mem hy) hys hvs hvs' ha hs hr'
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
    obtain ⟨r1, h1, h2⟩ := h1
    split at h2 <;> try contradiction
    rename_i hbool
    obtain rfl := Option.some.inj h2
    replace hsort : r'.sort = .Bool := by
      rcases hsort with ⟨h, -⟩ | h
      · exact absurd h hn
      · exact h
    obtain ⟨z, rfl, hz, hzs, hzb⟩ := split_term hp hG
    obtain ⟨-, -, hd'⟩ := binds_goes hx ha (hs.held ha.good)
    dsimp only at h
    rw [List.append_assoc] at h
    obtain ⟨j, b2, h, hg2, hj⟩ := ih z (by simp; omega) (hzb (hbar.mem (by simp))) hg.1 hs'
      ⟨G, G', hz, hG', h1⟩ h
    have hs2 := hs'.adds hg.1.good hg2.2
    have hlen : xs.length ≠ 0 := by simpa using hn
    obtain ⟨is, b3, h3, hg3, hk, hvalid⟩ := reads_all (.inl (by omega)) (fun t _ => reads_any hw t) hg2.1
      (hs2.held hg2.1.good) h
    replace h := h3.rest h
    clear h3
    obtain ⟨a, ts, i, k, b4, b5, rfl, hts, h3, h4, h⟩ :=
      run_quantify (by simpa [List.length_flatten] using hk) h
    rw [List.reverse_reverse] at hts
    have hts := valid_terms hts hvalid
    have hj := hj.after hg2.1.good hg3.2
    cases hj with | @term _ srt _ hi hsrt =>
    have hsb : srt = .bool := by
      rw [hbool] at hsrt
      cases srt <;> first | rfl | (simp [Srt.toSmt] at hsrt)
    subst hsb
    have hg := (hg.trans hg2).trans hg3
    obtain ⟨h5, h6⟩ : After b3 b4 ∧ Is b4 i (.bool, (r1.notIf exist).term) := by
      cases exist with
      | true => exact (mkNot_ok hg.1.good hi h3).2
      | false =>
        obtain ⟨rfl, rfl⟩ := pure_ok.mp h3
        exact ⟨.refl hg.1.good, hi⟩
    obtain ⟨h7, h8⟩ := close_term h5.good h6 (h5.lt hts) h4
    refine ⟨_, b5, h, hg.trans ((h5.trans h7).goes hg.1), .term (s := .bool) ?_ ?_⟩
    · dsimp only at h8
      rw [← hterm] at h8
      cases exist <;> exact h8
    · cases exist <;> exact hsort
  | @as s x srt hsort =>
    obtain ⟨us, rfl, hus⟩ := ofSexp_list ht
    obtain ⟨u, us, rfl, hu, hus⟩ := ofSexps_cons hus
    obtain ⟨v, us, rfl, hv, hus⟩ := ofSexps_cons hus
    obtain ⟨y, us, rfl, rfl, hnil⟩ := ofSexps_cons hus
    obtain rfl := ofSexps_nil hnil
    obtain rfl := ofSexp_reserved hu
    obtain ⟨a, rfl, hat⟩ := ofSexp_atom hv (by simp)
    obtain ⟨s0, rfl, hsym, -⟩ := term_as hF
    obtain ⟨-, hname⟩ := name_ok hat hsym
    obtain ⟨s', es', rfl, -, hes⟩ := expands_qualified he
    cases hes
    dsimp only at h
    -- Eremos reads the name, and then checks the sort.
    obtain ⟨q, b2, h1, h'⟩ := run_read h
    have st := start_ok ha.checking h1
    cases st with | @symbol _ j _ h1 =>
    obtain ⟨-, -, -, h⟩ := run_sort h'
    obtain ⟨hg, hj⟩ := ascribed_shows ha hs hname ((hbar.mem (by simp)).atom hname) h1 hr
    exact ⟨_, _, h, hg, hj⟩
  | @tester f t d c k hg =>
    obtain ⟨us, rfl, hus⟩ := ofSexp_list ht
    obtain ⟨u, us, rfl, hu, hus⟩ := ofSexps_cons hus
    obtain ⟨y, us, rfl, rfl, hnil⟩ := ofSexps_cons hus
    obtain rfl := ofSexps_nil hnil
    obtain ⟨ys, rfl, hys⟩ := ofSexp_list hu
    obtain ⟨v, ys, rfl, hv, hys⟩ := ofSexps_cons hys
    obtain ⟨w, ys, rfl, hw, hys⟩ := ofSexps_cons hys
    obtain ⟨z, ys, rfl, hz, hnil⟩ := ofSexps_cons hys
    obtain rfl := ofSexps_nil hnil
    obtain rfl := ofSexp_reserved hv
    obtain ⟨a, rfl, hat⟩ := ofSexp_atom hw (by simp)
    obtain ⟨e, rfl, hz⟩ := ofSexp_atom hz (by simp)
    obtain ⟨is, G, rfl, hsym, his, hG⟩ := term_indexed hF
    obtain ⟨-, hname⟩ := name_ok hat hsym
    obtain ⟨es', rfl, hes⟩ := expands_indexed he
    cases hes with
    | @cons _ G' _ _ hG' h0 =>
    cases h0
    obtain ⟨rfl, hf⟩ : is = [e] ∧ symbolName e = some f := by
      simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at his
      obtain ⟨i, h1, _, rfl, rfl⟩ := his
      obtain ⟨rfl, h2⟩ := index_symbol h1 hz
      exact ⟨rfl, h2⟩
    have hd : SmtLib.declaredIndexed a [e] = some (SmtLib.testerName f) := by
      simp [SmtLib.declaredIndexed, hname, hf]
    simp only [LogosTheories.read, LogosTheories.readAll, hd, Option.bind_eq_bind, Option.bind_some,
      Option.bind_eq_some_iff, Option.some.injEq] at hr
    obtain ⟨_, ⟨r1, hr1, rfl⟩, hr⟩ := hr
    rw [hs.unbound fun h => testerName_ne h rfl, ha.testers f d c k hg] at hr
    obtain ⟨j, b2, h, hg2, hj⟩ := ih y (by simp; omega) (hbar.mem (by simp)) ha hs ⟨G, G', hG, hG', hr1⟩ h
    obtain ⟨js, i, b3, hj', h3, h⟩ := run_node h
    have hty := hj.typed hg2.1.good
    obtain ⟨i', rfl, rfl⟩ : ∃ i', js = [i'] ∧ j = .term i' := by
      rcases js with _ | ⟨a, _ | ⟨b, js⟩⟩ <;> simp at hj' ⊢
      exact hj'
    cases hj with | term hi hsrt =>
    obtain ⟨h5, h6⟩ := datatype_shows (same_test d c) hg2.1.good (.cons hi .nil) (by simp [sorts, hsrt]) rfl
      (by simpa using hty) hr h3
    exact ⟨_, b3, h, hg2.trans (h5.goes hg2.1), h6⟩
  | @indexed f ns t hf =>
    obtain ⟨us, rfl, hus⟩ := ofSexp_list ht
    obtain ⟨u, us, rfl, hu, hus⟩ := ofSexps_cons hus
    obtain ⟨y, us, rfl, rfl, hnil⟩ := ofSexps_cons hus
    obtain rfl := ofSexps_nil hnil
    obtain ⟨ys, rfl, hys⟩ := ofSexp_list hu
    obtain ⟨v, ys, rfl, hv, hys⟩ := ofSexps_cons hys
    obtain ⟨w, ys, rfl, hw, hns⟩ := ofSexps_cons hys
    obtain rfl := ofSexp_reserved hv
    obtain ⟨a, rfl, hat⟩ := ofSexp_atom hw (by simp)
    obtain ⟨is, G, rfl, hsym, his, hG⟩ := term_indexed hF
    obtain ⟨-, hname⟩ := name_ok hat hsym
    obtain ⟨es', rfl, hes⟩ := expands_indexed he
    cases hes with
    | @cons _ G' _ _ hG' h0 =>
    cases h0
    have hd : SmtLib.declaredIndexed a is = none := declared_none hname
      (by rintro rfl; simp [indexedNames] at hf) (by rintro rfl; simp [indexedNames] at hf)
    simp only [LogosTheories.read, LogosTheories.readAll, hd, Option.bind_eq_bind, Option.bind_some,
      Option.bind_none, Option.bind_eq_some_iff, Option.some.injEq] at hr
    obtain ⟨_, ⟨r1, hr1, rfl⟩, g, hg, hr⟩ := hr
    obtain ⟨j, b2, h, hg2, hj⟩ := ih y (by simp; omega) (hbar.mem (by simp)) ha hs ⟨G, G', hG, hG', hr1⟩ h
    have hty : ∀ r' ∈ [r1], __smtx_typeof r'.term = r'.sort := by
      intro r' hr'
      obtain rfl := List.mem_singleton.mp hr'
      exact hj.typed hg2.1.good
    have hbuilds : ∀ M, ∃ m, LogosTheories.Builds M m g := fun M =>
      let ⟨m, _, h⟩ := LogosTheories.Dialect.indexedBuilder_agrees hg M
      ⟨m, h⟩
    rcases run_indexed h with ⟨i, k, b3, rfl, h3, h⟩ | ⟨e, s, rfl, hloop, h⟩
    · cases hj with | term hi hsrt =>
      obtain ⟨srt', t', h4, h5, h6⟩ := indexed_fits hg2.1.good hi (indices_ok his hns) hname hg h3
      refine ⟨_, b3, h, hg2.trans (h5.goes hg2.1), build_shows hbuilds hr h5.good hty h6 fun t'' h'' => ?_⟩
      exact h4 t'' (by simpa [hsrt] using h'')
    · cases hj with | regex h1 h2 =>
      exact ⟨_, b2, h, hg2, build_item hbuilds hr hg2.1.good hty fun t ht =>
        loop_item hname (indices_ok his hns) hg h1 hloop ht⟩
  | @app s args task hn hl happ =>
    obtain ⟨us, rfl, hus⟩ := ofSexp_list ht
    obtain ⟨u, ys, rfl, hu, rfl⟩ := ofSexps_cons hus
    obtain ⟨a, rfl, hat⟩ := ofSexp_atom hu (by simp)
    obtain ⟨es, rfl, hname, hes⟩ := term_app hat hF
    obtain ⟨es', rfl, hes'⟩ := expands_app he
    simp only [LogosTheories.read, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨rs, hrs, hr⟩ := hr
    simp only [LogosTheories.readApplication, hname, Option.bind_eq_bind, Option.bind_some,
      hs.free s hl] at hr
    dsimp only at h
    rw [List.append_assoc, ofSexps_eq] at h
    obtain ⟨is, b2, h, hg, hi⟩ := reads_shown (fun z hz => ih z (by
      have := List.sizeOf_lt_of_mem hz
      simp; omega) (hbar.mem (.tail _ hz))) ha hs (means_all hes hes' hrs) h
    obtain ⟨j, b3, h, hg2, hj⟩ := applies_shows hw ha hg.2 hg.1 ((hbar.mem (.head _)).atom hname) happ hs.depth (by
      rw [hi.length_eq, ← (means_all hes hes' hrs).length_eq, ofSexps_eq, List.length_map]) hi hr h
    exact ⟨j, b3, h, hg.trans hg2, hj⟩

/-- **The bodies of functions are read alike.** A body uses only functions defined before it. -/
theorem bodies_same (items : List (String × LogosTheories.Item)) (level : Nat) : Bodies real n ⟨items, level⟩ := by
  suffices h : ∀ (k : Nat) (scope : SortScope) (items0 : List (String × LogosTheories.Item)) (x : Sexp), ProperNames x →
      Reads real scope n ⟨items, k⟩ items0 x from fun k _ => h k
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  have hw : Bodies real n ⟨items, k⟩ := ih
  intro scope items0 x hbar l b tasks done R ha hl hi h
  obtain ⟨i, b1, h1, hg, hv⟩ := reads_any hw (ofSexp x) ha hl hi h
  refine ⟨i, b1, h1, hg, hv, fun sc r hs hm => ?_⟩
  have h2 : run [.read (ofSexp x) l] [] b = .ok (i, b1) := by
    have := h1 [] []
    rw [List.append_nil, List.append_nil] at this
    rw [this, List.append_nil, run]
    rfl
  obtain ⟨j, b2, h3, -, hj⟩ := reads_same hw x hbar ha hs hm h2
  rw [run] at h3
  obtain ⟨rfl, rfl⟩ := pure_ok.mp h3
  exact hj

theorem Goes.agree {b b' : Builder} (h : Goes real scope n ⟨items, b.scopes.size⟩ items b b') :
    Agree real scope n items b' := by
  have := h.1
  rwa [← h.2.scopes] at this

/-- `(! (distinct a b c) …)`. If this is a whole assertion, Eremos reads the `distinct` as it does
one inside of a term. Noesis forgets the `!`, so it reads the `distinct` as an assertion. The terms
differ then. -/
def NotedDistinct (x : Sexp) : Prop :=
  ∃ y ys f args, x = .expr (.atom "!" :: y :: ys) ∧ SmtLib.Syntax.term y = some (.app f args) ∧
    symbolName f = some "distinct"

/-- Where a term is an application. -/
theorem app_text {x : Sexp} {f : String} {es : List Expr}
    (h : SmtLib.Syntax.term x = some (.app f es)) :
    (∃ ys, x = .expr (.atom f :: ys) ∧ SmtLib.Syntax.terms ys = some es) ∨
      ∃ y ys, x = .expr (.atom "!" :: y :: ys) ∧ SmtLib.Syntax.term y = some (.app f es) := by
  unfold SmtLib.Syntax.term at h
  split at h
  all_goals first
    | contradiction
    | (split at h
       · first
         | exact .inr ⟨_, _, rfl, h⟩
         | (cases h)
       · contradiction)
    | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
         reduceCtorEq, and_false, exists_false] at h
       done)
    | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
         Expr.app.injEq] at h
       obtain ⟨_, h1, _, h2, rfl, rfl⟩ := h
       obtain rfl := (symbol_ok h1).1
       exact .inl ⟨_, rfl, h2⟩)

theorem app_expanded {f : String} {es' : List Expr} {F : Expr}
    (h : ExpandsTerm real scope F (.app f es')) :
    ∃ es, F = .app f es ∧ es.length = es'.length := by
  cases F with
  | app g es =>
    obtain ⟨es2, h1, h2⟩ := expands_app h
    cases h1
    exact ⟨es, rfl, h2.length_eq⟩
  | atom a => cases expands_atom h
  | indexed => obtain ⟨_, h, -⟩ := expands_indexed h; cases h
  | qualified => obtain ⟨_, _, h, -⟩ := expands_qualified h; cases h
  | letE => obtain ⟨_, _, h, -⟩ := expands_let h; cases h
  | forallE => obtain ⟨_, _, h, -⟩ := expands_quantifier (exist := false) h; cases h
  | existsE => obtain ⟨_, _, h, -⟩ := expands_quantifier (exist := true) h; cases h

theorem readAll_length {sc : Scope} : ∀ {es : List Expr} {rs : List Read}, LogosTheories.readAll sc
    es = some rs →
    rs.length = es.length
  | [], rs, h => by
    simp only [LogosTheories.readAll, Option.some.injEq] at h
    subst h
    rfl
  | e :: es, rs, h => by
    simp only [LogosTheories.readAll, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨r, -, rs, h, rfl⟩ := h
    simp [readAll_length h]

theorem terms_length : ∀ {ys : List Sexp} {es : List Expr}, SmtLib.Syntax.terms ys = some es →
    es.length = ys.length
  | [], rs, h => by
    simp only [SmtLib.Syntax.terms, Option.some.injEq] at h
    subst h
    rfl
  | e :: es, rs, h => by
    simp only [SmtLib.Syntax.terms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨r, -, rs, h, rfl⟩ := h
    simp [terms_length h]

theorem shows_typed {b : Builder} {is : List Item} {rs : List Read}
    (h : List.Forall₂ (Shows b) is rs) (hb : Good b) :
    ∀ a ∈ rs, __smtx_typeof a.term = a.sort := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.typed hb
    · exact ih a ha

/-- **An assertion that both read has the same term.** -/
theorem assertion_same {b b' : Builder} {x : Sexp} {F F' : Expr} {r : Read} {a : Nat}
    (ha : Agree real scope n items b) (hbar : ProperNames x)
    (hd : ¬NotedDistinct x) (hF : SmtLib.Syntax.term x = some F) (he : ExpandsTerm real scope F F')
    (hr : LogosTheories.readAssertion { items } F' = some r)
    (h : Eremos.Reader.readAssertion (ofSexp x) b = .ok (a, b')) :
    Agree real scope n items b' ∧ Adds b b' ∧ a < b'.nodes.size ∧ term b'.nodes a = r.term := by
  have start : InScope items { items } {} b := ⟨by simp, by simp, fun _ _ => rfl, rfl⟩
  have hbodies : Bodies real n ⟨items, b.scopes.size⟩ := bodies_same items _
  have finish {j : Item} {b1 : Builder} (hg : Goes real scope n ⟨items, b.scopes.size⟩ items b b1) (hj : Shows b1 j r)
      (h : (match j with
        | .term i => (pure i : ReadM Nat)
        | .regex _ => Eremos.Reader.malformed "a regular expression where a term is expected") b1 =
            .ok (a, b')) :
      Agree real scope n items b' ∧ Adds b b' ∧ a < b'.nodes.size ∧ term b'.nodes a = r.term := by
    cases hj with
    | term hi =>
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h
      exact ⟨hg.agree, hg.2, hg.1.good.size ▸ hi.lt, hi.term⟩
    | regex => exact (malformed_ok.mp h).elim
  generalize hx : ofSexp x = e at h
  unfold Eremos.Reader.readAssertion at h
  split at h
  · rename_i t u v ts
    obtain ⟨us, rfl, hus⟩ := ofSexp_list hx
    obtain ⟨w, ys, rfl, hw, hys⟩ := ofSexps_cons hus
    obtain ⟨c, rfl, hat⟩ := ofSexp_atom hw (by simp)
    obtain ⟨es, rfl, hname, hes⟩ := term_app hat hF
    obtain ⟨es', rfl, hes'⟩ := expands_app he
    simp only [LogosTheories.readAssertion, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨rs, hrs, hr⟩ := hr
    have hl := ha.known "distinct" (by decide) (ha.theory "distinct" (by decide))
    simp only [LogosTheories.readApplication, hname, Option.bind_eq_bind, Option.bind_some, hl]
      at hr
    simp only [Option.bind_eq_some_iff] at hr
    obtain ⟨g, hg, hr⟩ := hr
    obtain rfl : EremosTerms.distinctTerm 3 = g := Option.some.inj hg
    unfold Eremos.Reader.runTerm at h
    obtain ⟨j, b1, h1, h⟩ := bind_ok.mp h
    rw [← hys, ofSexps_eq] at h1
    have hm := means_all hes hes' hrs
    obtain ⟨is, b2, h1, hg1, hi⟩ := reads_shown (fun y hy => reads_same hbodies y (hbar.mem (.tail _ hy))) ha start hm h1
    obtain ⟨is', i, b3, h2, h3, h5⟩ := run_distinct h1
    have hlen : is.length = ys.length := hi.length_eq.trans hm.length_eq.symm
    rw [List.append_nil, List.take_of_length_le (by simp [hlen]), List.reverse_reverse] at h2
    subst h2
    obtain ⟨xs, hj, hsorts, hterms⟩ := shows_all hi
    rw [List.length_map] at hlen
    have h3le : 3 ≤ is'.length := by
      rw [hlen]
      have := congrArg List.length hys
      rw [ofSexps_eq] at this
      simp at this
      omega
    obtain ⟨s, t', h6, h7, h8⟩ := mkAllDistinct_ok hg1.1.good hj h3le (by decide) h3
    rw [List.append_nil, List.drop_of_length_le (by simp [hlen]), run] at h5
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h5
    refine finish (hg1.trans (h7.goes hg1.1)) (build_shows (fun M => ?_) hr h7.good ?_ h8 ?_) h
    · obtain ⟨m, -, h⟩ := LogosTheories.Dialect.assertedBuilder_agrees (x := "distinct") hg M
      exact ⟨m, h⟩
    · exact shows_typed hi hg1.1.good
    · intro u hu
      rw [← hsorts, ← hterms, h6] at hu
      exact (Option.some.inj hu).symm
  · rename_i hne
    subst hx
    obtain ⟨i, b1, h1, h⟩ := bind_ok.mp h
    unfold Eremos.Reader.runTerm at h1
    obtain ⟨j, b2, h1, h2⟩ := bind_ok.mp h1
    have hr' : LogosTheories.read { items } F' = some r := by
      unfold LogosTheories.readAssertion at hr
      split at hr
      · rename_i f es'
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
        obtain ⟨rs, hrs, hr⟩ := hr
        simp only [LogosTheories.read, hrs, Option.bind_eq_bind, Option.bind_some]
        rw [← hr]
        unfold LogosTheories.readApplication
        cases hname : symbolName f with
        | none => rfl
        | some s =>
          simp only [Option.bind_eq_bind, Option.bind_some]
          cases items.lookup s with
          | some i => rfl
          | none =>
            by_cases hds : s = "distinct"
            · subst hds
              have : rs.length < 3 := by
                obtain ⟨es, rfl, hle⟩ := app_expanded he
                rcases app_text hF with ⟨ys, rfl, hes⟩ | ⟨y, ys, rfl, hy⟩
                · rw [readAll_length hrs, ← hle, terms_length hes]
                  apply Classical.byContradiction
                  intro hlt
                  rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, ys⟩⟩⟩ <;> simp at hlt
                  have hat : atomOf f.toList = .symbol "distinct" := by
                    rcases atomOf_symbol hname with h | ⟨h, rfl⟩
                    · exact h
                    · simp [atomOf, Eremos.Sexp.reservedWords, Lexer.isDigit, Lexer.inRange] at h
                  exact hne (ofSexp y1) (ofSexp y2) (ofSexp y3) (ofSexps ys)
                    (by simp only [ofSexp, ofSexps, hat])
                · exact absurd ⟨y, ys, f, es, rfl, hy, hname⟩ hd
              exact (build_distinct (by omega) (by omega)).trans (build_distinct this (by omega)).symm
            · simp only [LogosTheories.Scope.builder, List.isEmpty_nil, ite_true,
                LogosTheories.Dialect.outerBuilder, LogosTheories.Dialect.assertedBuilder,
                EremosTerms.outerBuilder, EremosTerms.assertedBuilder, ite_eq_right hds]
      · exact hr
    obtain ⟨j', b3, h3, hg, hj⟩ := reads_same hbodies x hbar (done := []) (tasks := []) ha start ⟨F, F', hF, he,
      hr'⟩ h1
    rw [run] at h3
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h3
    obtain ⟨_, _, h4, h5⟩ := bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := get_ok.mp h4
    obtain ⟨-, h6⟩ := refuse_ok h5
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h6
    exact finish hg hj h2

end Noesis.EremosNodes
