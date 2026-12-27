import EremosBlocks
import EremosTasks

/-!
# The declarations of datatypes that Eremos runs

If the names stand for the same things before a declaration of datatypes, then they do after it
(`block_ok`): the datatypes, their constructors, selectors and testers.
-/

namespace Noesis.EremosBlocks

set_option autoImplicit false

open Smtm SmtEval
open EremosNodes EremosNames EremosSorts EremosSyntax
open EremosLexer (atomOf ofSexp ofSexps ofSexps_eq)
open EremosNodes (bind_ok pure_ok malformed_ok unsupported_ok modify_ok get_ok refuse_ok decline_ok)
open Eremos (Srt Builder ReadM Block Global Datatype)
open Eremos.Reader (Declared)
open SmtLib (symbolName)
open SmtLib.Syntax (SortExpr SortScope Command)
open DatatypeSyntax (RawConstructor RawDatatype rawFields rawConstructors rawBlock rawBodies lookup_append)
open ReaderSyntax (Name ReadsFrom)

/-! ## What Eremos keeps -/

/-- `b'` is `b` with the names `gs` and the sorts `ss`. A later one hides an earlier one. -/
structure Gains (gs : List (String × Global)) (ss : List (String × Srt)) (b b' : Builder) : Prop where
  globals : ∀ x : String, b'.globals[x]? = (gs.reverse.lookup x).or b.globals[x]?
  sortNames : ∀ x : String, b'.sortNames[x]? = (ss.reverse.lookup x).or b.sortNames[x]?
  rest : ∃ G N Z, b' = { b with globals := G, sortNames := N, datatypeSizes := Z }

theorem Gains.refl (b : Builder) : Gains [] [] b b := ⟨by simp, by simp, _, _, _, rfl⟩

theorem Gains.trans {gs gs' : List (String × Global)} {ss ss' : List (String × Srt)} {b b1 b' : Builder}
    (h : Gains gs ss b b1) (h' : Gains gs' ss' b1 b') : Gains (gs ++ gs') (ss ++ ss') b b' where
  globals x := by rw [h'.globals, h.globals, List.reverse_append, lookup_append, Option.or_assoc]
  sortNames x := by rw [h'.sortNames, h.sortNames, List.reverse_append, lookup_append, Option.or_assoc]
  rest := by
    obtain ⟨_, _, _, rfl⟩ := h.rest
    obtain ⟨_, _, _, rfl⟩ := h'.rest
    exact ⟨_, _, _, rfl⟩

theorem addGlobal_gains {s : String} {g : Global} {b b' : Builder} {u : Unit}
    (h : Eremos.Reader.addGlobal s g b = .ok (u, b')) : Gains [(s, g)] [] b b' := by
  obtain rfl := modify_ok.mp h
  exact ⟨fun x => insert_lookup x, by simp, _, _, _, rfl⟩

theorem loop_gains {α : Type} {f : α → PUnit → ReadM (ForInStep PUnit)} {gs : α → List (String × Global)}
    {ss : α → List (String × Srt)} (hf : ∀ {x b b' r}, f x ⟨⟩ b = .ok (r, b') →
      r = .yield ⟨⟩ ∧ Gains (gs x) (ss x) b b') : ∀ {xs : List α} {b b' : Builder} {u : PUnit},
    (forIn xs ⟨⟩ f : ReadM PUnit) b = .ok (u, b') → Gains (xs.flatMap gs) (xs.flatMap ss) b b'
  | [], b, b', u, h => by
    obtain ⟨-, rfl⟩ := pure_ok.mp h
    exact .refl b
  | x :: xs, b, b', u, h => by
    rw [List.forIn_cons] at h
    obtain ⟨r, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, h2⟩ := hf h1
    exact h2.trans (loop_gains hf h)

/-- The names of the constructors `cs` of `d` and of their selectors. -/
def globalsOf (d : Datatype) (cs : List Declared) : List (String × Global) :=
  cs.zipIdx.flatMap fun (c, i) => (c.name, .constructor d i c.fields.length) ::
    c.fields.zipIdx.flatMap fun ((f, _), k) => [(f, .selector d i k)]

/-- A datatype of the block, if it has that name. -/
def member (block : Block) (hv : block.validIn block = true) (x : String) : Option Datatype :=
  if hs : block.has x = true then some ⟨x, block, Bool.and_eq_true_iff.mpr ⟨hs, hv⟩⟩ else none

/-- What `declareDatatypes` reads and keeps. -/
structure Declaration (ds : List (String × Eremos.Sexp)) (b b' : Builder) (declared found : List (String × List Declared)) :
    Prop where
  sorts : ∀ x ∈ ds.map (·.1), x ∉ theorySorts ∧ b.sortNames[x]? = none
  reads : List.Forall₂ (fun p d => d.1 = p.1 ∧
    Eremos.Reader.readConstructors (ds.map (·.1)) p.2 b = .ok (d.2, b)) ds declared
  names : ∀ x ∈ declared.flatMap fun d => d.2.flatMap fun c => c.name :: c.fields.map (·.1),
    Eremos.Reader.isTheorySymbol x = false ∧ b.globals[x]? = none
  nodup : (declared.flatMap fun d => d.2.flatMap fun c => c.name :: c.fields.map (·.1)).Nodup
  order : Eremos.Reader.orderBlock declared b = .ok (found, b)
  gains : ∃ hv : (blockOf found).validIn (blockOf found) = true,
    Gains (declared.flatMap fun d => (member _ hv d.1).elim [] (globalsOf · d.2))
      (declared.flatMap fun d => (member _ hv d.1).elim [] fun t => [(d.1, .datatype t)]) b b'

theorem mapM_same {α β : Type} {f : α → ReadM β} {R : Builder → α → β → Prop}
    (hf : ∀ {x y b b'}, f x b = .ok (y, b') → b = b' ∧ R b x y) : ∀ {xs : List α} {ys : List β} {b b' : Builder},
    xs.mapM f b = .ok (ys, b') → b = b' ∧ List.Forall₂ (R b) xs ys
  | [], ys, b, b', h => by
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨rfl, .nil⟩
  | x :: xs, ys, b, b', h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨ys, b2, h2, h⟩ := bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    obtain ⟨rfl, h3⟩ := hf h1
    obtain ⟨rfl, h4⟩ := mapM_same hf h2
    exact ⟨rfl, .cons h3 h4⟩

theorem readConstructors_same {names : List String} {t : Eremos.Sexp} {b b' : Builder} {ds : List Declared}
    (h : Eremos.Reader.readConstructors names t b = .ok (ds, b')) : b = b' := by
  unfold Eremos.Reader.readConstructors at h
  split at h
  · exact (unsupported_ok.mp h).elim
  · exact (malformed_ok.mp h).elim
  · refine (mapM_same (f := constructorPart names) (R := fun _ _ _ => True) (fun h => ⟨?_, trivial⟩) h).1
    unfold constructorPart at h
    split at h
    · obtain ⟨gs, b1, h1, h⟩ := bind_ok.mp h
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h
      refine (mapM_same (R := fun _ _ _ => True) (fun h => ⟨?_, trivial⟩) h1).1
      obtain ⟨_, -, h2⟩ := fieldPart_ok h
      exact readField_same h2
    · exact (malformed_ok.mp h).elim
  · exact (malformed_ok.mp h).elim

theorem fresh_loop {f : String → PUnit → ReadM (ForInStep PUnit)} {P : Builder → String → Prop}
    (hf : ∀ {x b b' r}, f x ⟨⟩ b = .ok (r, b') → r = .yield ⟨⟩ ∧ b = b' ∧ P b x) :
    ∀ {xs : List String} {b b' : Builder} {u : PUnit}, (forIn xs ⟨⟩ f : ReadM PUnit) b = .ok (u, b') →
      b = b' ∧ ∀ x ∈ xs, P b x
  | [], b, b', u, h => ⟨(pure_ok.mp h).2, by simp⟩
  | x :: xs, b, b', u, h => by
    rw [List.forIn_cons] at h
    obtain ⟨r, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, rfl, h2⟩ := hf h1
    obtain ⟨rfl, h3⟩ := fresh_loop hf h
    refine ⟨rfl, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h2
    · exact h3 y hy

theorem declareDatatypes_parts {ds : List (String × Eremos.Sexp)} {b b' : Builder} {u : Unit}
    (h : Eremos.Reader.declareDatatypes ds b = .ok (u, b')) : ∃ declared found, Declaration ds b b' declared found := by
  unfold Eremos.Reader.declareDatatypes at h
  obtain ⟨_, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, -⟩ := duplicates_ok h1
  obtain ⟨_, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, hf⟩ := fresh_loop (P := fun b x => x ∉ theorySorts ∧ b.sortNames[x]? = none) (by
    intro x b b' r h
    obtain ⟨_, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, h2⟩ := checkFreshSort_ok h1
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨rfl, rfl, h2⟩) h1
  obtain ⟨declared, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, hr⟩ := mapM_same (R := fun b p d => d.1 = p.1 ∧
      Eremos.Reader.readConstructors (ds.map (·.1)) p.2 b = .ok (d.2, b)) (by
    intro p d b b' h
    obtain ⟨cs, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    obtain rfl := readConstructors_same h1
    exact ⟨rfl, rfl, h1⟩) h1
  obtain ⟨_, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, hd⟩ := duplicates_ok h1
  obtain ⟨_, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, hn⟩ := fresh_loop (P := fun b x => Eremos.Reader.isTheorySymbol x = false ∧ b.globals[x]? = none) (by
    intro x b b' r h
    obtain ⟨_, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, h2⟩ := checkFresh_ok h1
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨rfl, rfl, h2⟩) h1
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := get_ok.mp h1
  obtain ⟨-, h⟩ := decline_ok h
  obtain ⟨found, b1, h1, h⟩ := bind_ok.mp h
  obtain rfl := (orderBlock_ok h1).1
  dsimp only at h
  split at h
  · rename_i hv0
    have hv : (blockOf found).validIn (blockOf found) = true := hv0
    obtain ⟨_, b1, h2, h⟩ := bind_ok.mp h
    obtain ⟨-, rfl⟩ := pure_ok.mp h
    refine ⟨declared, found, hf, hr, hn, hd, h1, hv, loop_gains ?_ h2⟩
    rintro ⟨x, cs⟩ b b' r h
    dsimp only at h
    split at h
    · rename_i hs
      replace hs : (blockOf found).has x = true := hs
      obtain ⟨_, b1, h2, h⟩ := bind_ok.mp h
      obtain rfl := modify_ok.mp h2
      obtain ⟨_, b1, h3, h⟩ := bind_ok.mp h
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h
      refine ⟨rfl, ?_⟩
      have hm : member _ hv x = some ⟨x, blockOf found, Bool.and_eq_true_iff.mpr ⟨hs, hv⟩⟩ :=
        dite_eq_left hs
      rw [hm]
      -- The constructors, each with its selectors.
      have := loop_gains (gs := fun (c : Declared × Nat) => (c.1.name, .constructor _ c.2 c.1.fields.length) ::
        c.1.fields.zipIdx.flatMap fun f => [(f.1.1, .selector _ c.2 f.2)]) (ss := fun _ => []) (by
          rintro ⟨c, i⟩ b b' r h
          obtain ⟨_, b1, h2, h⟩ := bind_ok.mp h
          obtain ⟨_, b2, h3, h⟩ := bind_ok.mp h
          obtain ⟨rfl, rfl⟩ := pure_ok.mp h
          refine ⟨rfl, (addGlobal_gains h2).trans (ss' := []) ?_⟩
          have := loop_gains (gs := fun (f : (String × Eremos.Field) × Nat) => [(f.1.1, .selector _ i f.2)])
            (ss := fun _ => []) (by
              rintro ⟨⟨f, _⟩, k⟩ b b' r h
              obtain ⟨_, b1, h2, h⟩ := bind_ok.mp h
              obtain ⟨rfl, rfl⟩ := pure_ok.mp h
              exact ⟨rfl, addGlobal_gains h2⟩) h3
          rwa [show (c.fields.zipIdx.flatMap fun _ => ([] : List (String × Srt))) = [] by simp] at this) h3
      rw [show (cs.zipIdx.flatMap fun _ => ([] : List (String × Srt))) = [] by simp] at this
      refine Gains.trans (gs := []) (ss := [_]) (ss' := []) ?_ this
      exact ⟨fun _ => rfl, insert_lookup, _, _, _, rfl⟩
    · rename_i hs
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h
      have hm : member _ hv x = none := dite_eq_right hs
      rw [hm]
      exact ⟨rfl, .refl _⟩
  · exact (unsupported_ok.mp h).elim

/-! ## The names of a block -/

theorem flatMap_zipIdx {α β : Type} (f : α → List β) (xs : List α) (n : Nat) :
    (xs.zipIdx n).flatMap (fun p => f p.1) = xs.flatMap f := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => rw [List.zipIdx_cons, List.flatMap_cons, List.flatMap_cons, ih]

theorem globalsOf_names (d : Datatype) (cs : List Declared) :
    (globalsOf d cs).map (·.1) = cs.flatMap fun c => c.name :: c.fields.map (·.1) := by
  rw [globalsOf, List.map_flatMap, ← flatMap_zipIdx _ cs 0]
  congr 1
  funext ⟨c, i⟩
  simp only [List.map_cons, List.map_flatMap, List.map_nil]
  rw [flatMap_zipIdx (fun f : String × Eremos.Field => [f.1])]
  rw [List.map_eq_flatMap]

theorem mem_globalsOf {d : Datatype} {cs : List Declared} {y : String} {g : Global} :
    (y, g) ∈ globalsOf d cs ↔ ∃ j c, cs[j]? = some c ∧ ((y = c.name ∧ g = .constructor d j c.fields.length) ∨
      ∃ k, (c.fields.map (·.1))[k]? = some y ∧ g = .selector d j k) := by
  simp only [globalsOf, List.mem_flatMap, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨c, j⟩, h1, h2 | ⟨⟨f, k⟩, h2, rfl, rfl⟩⟩
    · exact ⟨j, c, List.mk_mem_zipIdx_iff_getElem?.mp h1, .inl h2⟩
    · refine ⟨j, c, List.mk_mem_zipIdx_iff_getElem?.mp h1, .inr ⟨k, ?_, rfl⟩⟩
      rw [List.getElem?_map, List.mk_mem_zipIdx_iff_getElem?.mp h2]
      rfl
  · rintro ⟨j, c, h1, h2 | ⟨k, h2, rfl⟩⟩
    · exact ⟨(c, j), List.mk_mem_zipIdx_iff_getElem?.mpr h1, .inl h2⟩
    · rw [List.getElem?_map, Option.map_eq_some_iff] at h2
      obtain ⟨f, h2, rfl⟩ := h2
      exact ⟨(c, j), List.mk_mem_zipIdx_iff_getElem?.mpr h1, .inr ⟨(f, k), List.mk_mem_zipIdx_iff_getElem?.mpr h2, rfl, rfl⟩⟩

theorem has_found : ∀ {found : List (String × List Declared)} {d : String × List Declared}, d ∈ found →
    (blockOf found).has d.1 = true
  | e :: found, d, h => by
    change (Block.cons e.1 (constructorsOf e.2) (blockOf found)).has d.1 = true
    simp only [Block.has, Block.find]
    split
    · rfl
    · rename_i hne
      rcases List.mem_cons.mp h with rfl | h
      · simp at hne
      · exact has_found h

/-! ## The same block for Noesis -/

/-- The constructor `c` for Eremos is `c'` for Noesis. -/
structure MatchesConstructor (c : Declared) (c' : SmtLib.Syntax.Constructor) : Prop where
  name : ∀ y, symbolName c'.name = some y → y = c.name
  inferred : c'.inferred = true
  length : c'.fields.length = c.fields.length
  selectors : ∀ ss, SmtLib.paramNames c'.fields = some ss → ss = c.fields.map (·.1)

structure MatchesDatatype (d : String × List Declared) (d' : SmtLib.Syntax.Datatype) : Prop where
  name : ∀ y, symbolName d'.name = some y → y = d.1
  constructors : List.Forall₂ MatchesConstructor d.2 d'.constructors

theorem matches_selectors {scope ms : SortScope} {names : List String} {fs : List (String × Sexp)}
    {gs : List (String × Eremos.Field)} (h1 : List.Forall₂ (SameField scope names) fs gs) :
    ∀ {vs : List SmtLib.Syntax.SortedVar} {ss : List String}, List.Forall₂ (DatatypeSyntax.IsField ms) fs vs →
      SmtLib.paramNames vs = some ss → ss = gs.map (·.1) := by
  induction h1 with
  | nil =>
    intro vs ss h2 h
    cases h2
    exact (Option.some.inj h).symm
  | cons h3 _ ih =>
    intro vs ss h2 h
    cases h2 with
    | @cons _ v _ vs h4 h5 =>
    obtain ⟨y, s⟩ := v
    simp only [SmtLib.paramNames, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨name, h6, ss, h7, rfl⟩ := h
    have h8 : y = _ := h4.1
    rw [h8] at h6
    rw [ih h5 h7, List.map_cons, name_eq h3.1 h6]

theorem matches_block {scope ms : SortScope} {names : List String} {rs : List RawDatatype}
    {ds : List (String × List Declared)} {block : List SmtLib.Syntax.Datatype}
    (h1 : List.Forall₂ (SameDatatype scope names) rs ds) (h2 : List.Forall₂ (DatatypeSyntax.IsDatatype ms) rs block) :
    List.Forall₂ MatchesDatatype ds block := by
  refine DatatypeSyntax.forall_trans (fun d r d' h3 h4 => ⟨fun y hy => name_eq h3.1 (h4.1 ▸ hy), ?_⟩) h1.flip h2
  refine DatatypeSyntax.forall_trans (fun c r c' h5 h6 => ?_) h3.2.flip h4.2.2
  exact ⟨fun y hy => name_eq h5.1 (h6.1 ▸ hy), h6.2.1, h6.2.2.length_eq.symm.trans h5.2.length_eq,
    fun ss hs => matches_selectors h5.2 h6.2.2 hs⟩

theorem same_firsts {α β γ : Type} {R : α × β → α × γ → Prop} (hR : ∀ {x y}, R x y → x.1 = y.1) {xs : List (α × β)}
    {ys : List (α × γ)} (h : List.Forall₂ R xs ys) : xs.map (·.1) = ys.map (·.1) := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, ih, hR h]

theorem same_names {scope : SortScope} {ns names : List String} {rs : List RawDatatype}
    {ds : List (String × List Declared)} (h1 : List.Forall₂ (SameDatatype scope ns) rs ds)
    (h2 : List.Forall₂ (fun r name => symbolName r.1 = some name) rs names) : ds.map (·.1) = names := by
  induction h1 generalizing names with
  | nil => cases h2; rfl
  | cons h _ ih =>
    cases h2 with
    | cons h3 h4 => rw [List.map_cons, ih h4, name_eq h.1 h3]

/-- **After a declaration of datatypes, the names stand for the same.** -/
theorem block_ok {real : Bool} {scope : SortScope} {n k : Nat} {items : List (String × LogosTheories.Item)}
    {b b' : Builder} {x : Sexp} {rs : List RawDatatype} {c : Command} {cs : List Command}
    {p : LogosTheories.Problem} {ds : List (String × Eremos.Sexp)} {declared found : List (String × List Declared)}
    (ha : Agree real scope n items b) (h1 : rawBlock x = some rs) (h2 : SmtLib.Syntax.command x = some c)
    (h : ReadsFrom [] EremosTheories.naming real scope n k items (c :: cs) p) (hd : Declaration ds b b' declared found)
    (hs : List.Forall₂ (SameDatatype scope (ds.map (·.1))) rs declared) (hp : ∀ d ∈ declared, PlainName d.1)
    (hbars : ∀ y ∈ declared.flatMap fun d => d.2.flatMap fun c => c.name :: c.fields.map (·.1), Name y) :
    ∃ scope' items', ReadsFrom [] EremosTheories.naming real scope' n k items' cs p ∧
      Agree real scope' n items' b' ∧ b'.nodes = b.nodes ∧ b'.scopes = b.scopes := by
  obtain ⟨names, block, sorts, new, hn, hI, hb, hi, hnd, hread⟩ := DatatypeSyntax.reads_datatypes h1 h2 h
  clear h2 h
  obtain ⟨-, hi2, hi3⟩ := DatatypeSyntax.items_datatypes hb hi
  obtain ⟨hv, hg⟩ := hd.gains
  have hB := matches_block hs hI
  have hin : ds.map (·.1) = declared.map (·.1) := same_firsts (fun h => h.1.symm) hd.reads
  obtain rfl : ds.map (·.1) = names := hin.trans (same_names hs (DatatypeSyntax.forall_mapM hn))
  -- The datatypes, which have the same sorts.
  have hT : ∀ d ∈ declared, ∃ t, member _ hv d.1 = some t ∧
      ∀ T, LogosTheories.readSort (.datatype d.1 sorts) = some T → T = (Srt.datatype t).toSmt := by
    intro d hd'
    have hf : (blockOf found).has d.1 = true := has_found ((orderBlock_ok hd.order).2.2.mem_iff.mpr hd')
    exact ⟨_, dite_eq_left hf, fun T hT => datatype_ok hs hp (hp d hd') hI hb hd.order hT⟩
  generalize hgs : (declared.flatMap fun d => (member _ hv d.1).elim [] (globalsOf · d.2)) = gs at hg
  generalize hss : (declared.flatMap fun d => (member _ hv d.1).elim [] fun t => [(d.1, Srt.datatype t)]) = ss at hg
  have hkeys : gs.map (·.1) = declared.flatMap fun d => d.2.flatMap fun c => c.name :: c.fields.map (·.1) := by
    rw [← hgs, List.map_flatMap]
    refine List.flatMap_congr fun d hd' => ?_
    obtain ⟨t, ht, -⟩ := hT d hd'
    rw [ht]
    exact globalsOf_names t d.2
  have hmem : ∀ {y g}, (y, g) ∈ gs ↔ ∃ d ∈ declared, ∃ t, member _ hv d.1 = some t ∧ (y, g) ∈ globalsOf t d.2 := by
    intro y g
    rw [← hgs, List.mem_flatMap]
    constructor
    · rintro ⟨d, hd', h⟩
      obtain ⟨t, ht, -⟩ := hT d hd'
      rw [ht] at h
      exact ⟨d, hd', t, ht, h⟩
    · rintro ⟨d, hd', t, ht, h⟩
      exact ⟨d, hd', by rw [ht]; exact h⟩
  have hkey : ∀ {y g}, (y, g) ∈ gs → y ∈ declared.flatMap fun d => d.2.flatMap fun c => c.name :: c.fields.map (·.1) :=
    fun h => hkeys ▸ List.mem_map.mpr ⟨_, h, rfl⟩
  have hl : ∀ {y g}, gs.reverse.lookup y = some g ↔ (y, g) ∈ gs := fun {y g} =>
    ⟨fun h => List.mem_reverse.mp (DatatypeSyntax.mem_lookup h),
      DatatypeSyntax.lookup_mem_reverse (hkeys ▸ hd.nodup)⟩
  have hl' : ∀ {y i}, new.reverse.lookup y = some i ↔ (y, i) ∈ new := fun {y i} =>
    ⟨fun h => List.mem_reverse.mp (DatatypeSyntax.mem_lookup h), DatatypeSyntax.lookup_mem_reverse hnd⟩
  have whole : ∀ {d d' t c c' j T name sel}, d ∈ declared → MatchesDatatype d d' → member _ hv d.1 = some t →
      MatchesConstructor c c' → DatatypeSyntax.Declares sorts d' c' j T name sel →
      T = (Srt.datatype t).toSmt ∧ name = c.name ∧ sel = c.fields.map (·.1) := by
    intro d d' t c c' j T name sel hd' hM ht hC hD
    obtain ⟨x, hx, hT'⟩ := hD.sort
    obtain rfl := hM.name x hx
    obtain ⟨t', ht', h'⟩ := hT d hd'
    cases ht.symm.trans ht'
    exact ⟨h' T (ReaderSyntax.sort_read hT'), hC.name _ hD.name, hC.selectors _ hD.selectors⟩
  -- What Eremos knows, Noesis does too.
  have hE : ∀ {y g}, (y, g) ∈ gs → ∃ i, (y, i) ∈ new ∧ SameName real (new.reverse ++ items) b' y (some i) g ∧ ∀ t j a, g = .constructor t j a →
      (SmtLib.testerName y, LogosTheories.operatorItem (ofDatatype t) 1 (.tester j)) ∈ new := by
    intro y g hy
    obtain ⟨d, hd', t, ht, hy⟩ := hmem.mp hy
    obtain ⟨j, c, hj, hy⟩ := mem_globalsOf.mp hy
    obtain ⟨m, hm⟩ := List.getElem?_of_mem hd'
    obtain ⟨d', hd'', hM⟩ := DatatypeSyntax.forall_get hB hm
    obtain ⟨c', hc', hC⟩ := DatatypeSyntax.forall_get hM.constructors hj
    obtain ⟨T, name, sel, hD, i1, i2, i3⟩ := hi2 d' (List.mem_of_getElem? hd'') c' j hc' hC.inferred
    obtain ⟨rfl, rfl, rfl⟩ := whole hd' hM ht hC hD
    rw [hC.length] at i1
    rcases hy with ⟨rfl, rfl⟩ | ⟨k, hk, rfl⟩
    · refine ⟨_, i1, .constructor _ _ _, ?_⟩
      rintro _ _ _ ⟨⟩
      exact i3
    · exact ⟨_, i2 k y hk, .selector _ _ _, by simp⟩
  -- And what Noesis knows.
  have hN : ∀ {y i}, (y, i) ∈ new → ∃ (t : Datatype) (j : Nat) (c : Declared), (c.name, .constructor t j c.fields.length) ∈ gs ∧
      (y = c.name ∨ (∃ g, (y, g) ∈ gs) ∨ (∃ s, y = SmtLib.updaterName s) ∨
        (∃ z, y = SmtLib.ascribedName c.name z ∧ i = LogosTheories.constructorItem (ofDatatype t) c.fields.length j) ∨
        y = SmtLib.testerName c.name ∧ i = LogosTheories.operatorItem (ofDatatype t) 1 (.tester j)) := by
    intro y i hy
    obtain ⟨d', hd'', c', j, T, name, sel, hD, hy⟩ := hi3 y i hy
    obtain ⟨m, hm⟩ := List.getElem?_of_mem hd''
    obtain ⟨d, hd', hM⟩ := DatatypeSyntax.forall_get hB.flip hm
    replace hd' := List.mem_of_getElem? hd'
    obtain ⟨c, hj, hC⟩ := DatatypeSyntax.forall_get hM.constructors.flip hD.constructor
    obtain ⟨t, ht, -⟩ := hT d hd'
    obtain ⟨rfl, rfl, rfl⟩ := whole hd' hM ht hC hD
    rw [hC.length] at hy
    refine ⟨t, j, c, hmem.mpr ⟨d, hd', t, ht, mem_globalsOf.mpr ⟨j, c, hj, .inl ⟨rfl, rfl⟩⟩⟩, ?_⟩
    refine hy.imp_right (·.imp (fun h => ?_) (·.imp_left fun ⟨_, s, _, h, _⟩ => ⟨s, h⟩))
    obtain ⟨k, hk⟩ := List.getElem?_of_mem h
    exact ⟨_, hmem.mpr ⟨d, hd', t, ht, mem_globalsOf.mpr ⟨j, c, hj, .inr ⟨k, hk, rfl⟩⟩⟩⟩
  have hnew : NewNames real (new.reverse ++ items) b' gs.reverse new.reverse := by
    constructor
    · exact fun x g h => hbars x (hkey (hl.mp h))
    · exact fun x g h => (hd.names x (hkey (hl.mp h))).1
    · intro x g h
      obtain ⟨i, h1, h2, -⟩ := hE (hl.mp h)
      rwa [hl'.mpr h1]
    · intro x hx h
      cases h1 : new.reverse.lookup x with
      | none => rfl
      | some i =>
        exfalso
        obtain ⟨t, j, c, h2, rfl | ⟨g, h3⟩ | ⟨s, rfl⟩ | ⟨z, rfl, -⟩ | ⟨rfl, -⟩⟩ := hN (hl'.mp h1)
        · rw [hl.mpr h2] at h; contradiction
        · rw [hl.mpr h3] at h; contradiction
        · exact ReaderSyntax.name_updater hx rfl
        · exact ReaderSyntax.name_ascribed hx rfl
        · exact ReaderSyntax.testerName_ne hx rfl
    · intro x d c arity h
      obtain ⟨i, -, -, h1⟩ := hE (hl.mp h)
      exact hl'.mpr (h1 _ _ _ rfl)
    · intro x item h
      obtain ⟨t, j, c, h2, h3 | ⟨g, h3⟩ | ⟨s, h3⟩ | ⟨z, h3, -⟩ | ⟨h3, -⟩⟩ := hN (hl'.mp h)
      · exact absurd h3 (ReaderSyntax.testerName_ne (hbars _ (hkey h2)))
      · exact absurd rfl (ReaderSyntax.testerName_ne (hbars _ (hkey h3)))
      · exact (ReaderSyntax.tester_other h3).elim
      · exact (ReaderSyntax.tester_ascribed h3).elim
      · obtain rfl := ReaderSyntax.tester_inj h3
        exact ⟨_, hl.mpr h2⟩
    · intro x y item hx h
      obtain ⟨t, j, c, h2, h3 | ⟨g, h3⟩ | ⟨s, h3⟩ | ⟨z, h3, rfl⟩ | ⟨h3, -⟩⟩ := hN (hl'.mp h)
      · exact absurd h3.symm (ReaderSyntax.name_ascribed (hbars _ (hkey h2)))
      · exact absurd rfl (ReaderSyntax.name_ascribed (hbars _ (hkey h3)))
      · exact (ReaderSyntax.ascribed_updater h3).elim
      · obtain rfl := ReaderSyntax.ascribed_inj hx (hbars _ (hkey h2)) h3
        exact ⟨t, j, _, hl.mpr h2, rfl⟩
      · exact (ReaderSyntax.tester_ascribed h3.symm).elim
  -- The names of the sorts.
  have hsort : ∀ d ∈ declared, ∀ t, member _ hv d.1 = some t → ss.reverse.lookup d.1 = some (.datatype t) := by
    intro d hd' t ht
    have h1 : (d.1, Srt.datatype t) ∈ ss := by
      rw [← hss]
      exact List.mem_flatMap.mpr ⟨d, hd', by rw [ht]; exact .head _⟩
    cases h2 : ss.reverse.lookup d.1 with
    | none =>
      rw [List.lookup_eq_none_iff] at h2
      simpa using h2 _ (List.mem_reverse.mpr h1)
    | some v =>
      have h3 := List.mem_reverse.mp (DatatypeSyntax.mem_lookup h2)
      rw [← hss, List.mem_flatMap] at h3
      obtain ⟨e, he, h3⟩ := h3
      obtain ⟨t', ht', -⟩ := hT e he
      rw [ht'] at h3
      simp only [Option.elim_some, List.mem_singleton, Prod.mk.injEq] at h3
      obtain ⟨h4, rfl⟩ := h3
      rw [h4, ht'] at ht
      cases ht
      rfl
  obtain ⟨G, N, Z, rfl⟩ := hg.rest
  refine ⟨_, _, hread, Agree.add ha hnew (fun x g h => ha.known x (hbars x (hkey (hl.mp h)))
      (hd.names x (hkey (hl.mp h))).2) hg.globals
    ⟨ha.good.1, ha.good.2, ha.good.3, ha.good.4, ha.good.5⟩ ⟨ha.sorts.count, fun y => ?_, fun y hy => ?_⟩
    rfl rfl rfl rfl rfl (.refl _) (fun x ps r t k h => ?_), rfl, rfl⟩
  · rw [lookup_defines, hg.sortNames y]
    split
    · rename_i hy
      rw [hin] at hy
      obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hy
      obtain ⟨t, ht, h⟩ := hT d hd'
      rw [hsort d hd' t ht]
      exact .defined _ _ h
    · rename_i hy
      have none : ss.reverse.lookup y = none := by
        refine DatatypeSyntax.lookup_none fun h => ?_
        obtain ⟨⟨z, v⟩, h1, rfl⟩ := List.mem_map.mp h
        have h3 := List.mem_reverse.mp h1
        rw [← hss, List.mem_flatMap] at h3
        obtain ⟨e, he, h3⟩ := h3
        obtain ⟨t', ht', -⟩ := hT e he
        rw [ht'] at h3
        simp only [Option.elim_some, List.mem_singleton, Prod.mk.injEq] at h3
        exact hy (hin ▸ List.mem_map.mpr ⟨e, he, h3.1.symm⟩)
      rw [none]
      exact ha.sorts.names y
  · rw [lookup_defines, ite_eq_right fun h => (hd.sorts y h).1 hy]
    exact ha.sorts.theory y hy
  · obtain ⟨_, _, _, _, h1⟩ := hmem.mp (hl.mp h)
    obtain ⟨_, _, _, ⟨-, h2⟩ | ⟨_, -, h2⟩⟩ := mem_globalsOf.mp h1 <;> cases h2

/-! ## From the text to the block -/

theorem mem_right {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, .head _, h⟩
    · obtain ⟨x, hx, h⟩ := ih y hy
      exact ⟨x, .tail _ hx, h⟩

/-- Eremos sees the name and the constructors of `r` as `d`. -/
def SameEntry (r : String × Sexp) (d : String × Eremos.Sexp) : Prop :=
  atomOf r.1.toList = .symbol d.1 ∧ d.2 = ofSexp r.2

/-- `d` is the datatype that the name and the constructors `r` declare. -/
def IsRaw (r : String × Sexp) (d : RawDatatype) : Prop :=
  d.1 = r.1 ∧ ∃ xs, r.2 = .expr xs ∧ rawConstructors xs = some d.2

theorem reads_rows {scope : SortScope} {n : Nat} {names : List String} {b : Builder} (hs : SortNames scope n b)
    (hn : ∀ x ∈ names, x ∉ theorySorts ∧ b.sortNames[x]? = none) (hp : ∀ x ∈ names, PlainName x)
    {raws : List (String × Sexp)} {ds : List (String × Eremos.Sexp)} (h1 : List.Forall₂ SameEntry raws ds) :
    ∀ {declared : List (String × List Declared)}, List.Forall₂ (fun p d => d.1 = p.1 ∧
      Eremos.Reader.readConstructors names p.2 b = .ok (d.2, b)) ds declared →
    ∃ rs, List.Forall₂ IsRaw raws rs ∧ List.Forall₂ (SameDatatype scope names) rs declared := by
  induction h1 with
  | nil => intro declared h; cases h; exact ⟨[], .nil, .nil⟩
  | @cons r d _ _ h _ ih =>
    intro declared h2
    cases h2 with
    | cons h3 h4 =>
      obtain ⟨rs, h5, h6⟩ := ih h4
      obtain ⟨h3, h7⟩ := h3
      rw [h.2] at h7
      obtain ⟨xs, cs, h8, h9, h10, -⟩ := readConstructors_ok hs hn hp h7
      exact ⟨(r.1, cs) :: rs, .cons ⟨rfl, xs, h8, h9⟩ h5, .cons ⟨by rw [h3]; exact h.1, h10⟩ h6⟩

theorem fields_bars : ∀ {xs : List Sexp} {fs : List (String × Sexp)}, rawFields xs = some fs → (∀ x ∈ xs, ProperNames x) →
    ∀ f ∈ fs, ∀ s, atomOf f.1.toList = .symbol s → Name s
  | [], fs, h, _ => by
    obtain rfl := Option.some.inj h
    simp
  | x :: xs, fs, h, hb => by
    unfold rawFields at h
    split at h
    · contradiction
    · rename_i s y ys he
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨fs, h1, rfl⟩ := Option.map_eq_some_iff.mp h
      intro f hf t ht
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ((hb _ (.head _)).mem (.head _)).symbol ht
      · exact fields_bars h1 (fun x hx => hb x (.tail _ hx)) f hf t ht
    · contradiction

theorem constructors_bars : ∀ {xs : List Sexp} {cs : List RawConstructor}, rawConstructors xs = some cs →
    (∀ x ∈ xs, ProperNames x) → ∀ c ∈ cs, (∀ s, atomOf c.1.toList = .symbol s → Name s) ∧
      ∀ f ∈ c.2, ∀ s, atomOf f.1.toList = .symbol s → Name s
  | [], cs, h, _ => by
    obtain rfl := Option.some.inj h
    simp
  | x :: xs, cs, h, hb => by
    unfold rawConstructors at h
    split at h
    · contradiction
    · rename_i s ys zs he
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨fs, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨cs, h2, rfl⟩ := Option.map_eq_some_iff.mp h
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨fun t ht => ((hb _ (.head _)).mem (.head _)).symbol ht,
          fields_bars h1 fun x hx => (hb _ (.head _)).mem (.tail _ hx)⟩
      · exact constructors_bars h2 (fun x hx => hb x (.tail _ hx)) c hc
    · contradiction

/-- **After Eremos has declared the datatypes of `x`, the names stand for the same.** -/
theorem datatypes_ok {real : Bool} {scope : SortScope} {n k : Nat} {items : List (String × LogosTheories.Item)}
    {b b' : Builder} {x : Sexp} {c : Command} {cs : List Command} {p : LogosTheories.Problem}
    {raws : List (String × Sexp)} {ds : List (String × Eremos.Sexp)} {u : Unit}
    (ha : Agree real scope n items b) (hx : ∀ rs, List.Forall₂ IsRaw raws rs → rawBlock x = some rs)
    (hc : SmtLib.Syntax.command x = some c) (h : ReadsFrom [] EremosTheories.naming real scope n k items (c :: cs) p)
    (hr : List.Forall₂ SameEntry raws ds) (hp : ∀ d ∈ ds, PlainName d.1) (hb : ∀ r ∈ raws, ProperNames r.2)
    (hd : Eremos.Reader.declareDatatypes ds b = .ok (u, b')) :
    ∃ scope' items', ReadsFrom [] EremosTheories.naming real scope' n k items' cs p ∧
      Agree real scope' n items' b' ∧ b'.nodes = b.nodes ∧ b'.scopes = b.scopes := by
  obtain ⟨declared, found, hd⟩ := declareDatatypes_parts hd
  have hp' : ∀ y ∈ ds.map (·.1), PlainName y := by
    intro y hy
    obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hy
    exact hp d hd'
  obtain ⟨rs, h1, h2⟩ := reads_rows ha.sorts hd.sorts hp' hr hd.reads
  have hin : ds.map (·.1) = declared.map (·.1) := same_firsts (fun h => h.1.symm) hd.reads
  refine block_ok ha (hx rs h1) hc h hd h2 (fun d hd' => hp' _ (hin ▸ List.mem_map.mpr ⟨d, hd', rfl⟩)) ?_
  intro y hy
  obtain ⟨d, hd', hy⟩ := List.mem_flatMap.mp hy
  obtain ⟨e, he, hy⟩ := List.mem_flatMap.mp hy
  obtain ⟨r, hr', h3⟩ := mem_right h2 d hd'
  obtain ⟨r', hr'', h4⟩ := mem_right h1 r hr'
  obtain ⟨-, xs, h5, h6⟩ := h4
  obtain ⟨c', hc', h7⟩ := mem_right h3.2 e he
  have h8 := constructors_bars h6 (fun x hx => (h5 ▸ hb r' hr'').mem hx) c' hc'
  rcases List.mem_cons.mp hy with rfl | hy
  · exact h8.1 _ h7.1
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
    obtain ⟨f', hf', h9⟩ := mem_right h7.2 f hf
    exact h8.2 f' hf' _ h9.1

/-- Only `0` is a numeral with the value zero. -/
theorem numeral_zero {a : String} (h : SmtLib.numeralValue a = some 0) : a = "0" := by
  have pos : ∀ (cs : List Char) (m : Nat), 0 < m → 0 < cs.foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) m := by
    intro cs
    induction cs with
    | nil => exact fun _ h => h
    | cons c cs ih => exact fun m h => ih (10 * m + (c.toNat - '0'.toNat)) (by omega)
  unfold SmtLib.numeralValue at h
  split at h
  · rename_i hl
    exact String.toList_injective (hl.trans (by decide))
  · split at h
    · rename_i c cs _ _ hc
      exfalso
      have h1 := Option.some.inj h
      rw [List.foldl_cons] at h1
      refine absurd h1 (Nat.ne_of_gt (pos cs _ ?_))
      have h2 : '0'.toNat ≤ c.toNat := by
        have := hc.1
        simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1
      have h3 : c.toNat ≠ '0'.toNat := fun h => hc.2.1 (Char.toNat_inj.mp h)
      omega
    · contradiction
  · contradiction

/-- The names in front of a `declare-datatypes`. -/
theorem heads_ok {F : Sexp × Sexp → Option SmtLib.Syntax.Datatype}
    (hF : ∀ {h y d}, F (h, y) = some d → ∃ a m k, h = .expr [.atom a, .atom m] ∧ SmtLib.numeralValue m = some k ∧
      d.name = a ∧ ∃ name, symbolName a = some name) : ∀ {hs ys : List Sexp} {block : List SmtLib.Syntax.Datatype}
    {names : List String}, hs.length = ys.length → List.Forall₂ (fun p d => F p = some d) (hs.zip ys) block →
    List.Forall₂ (fun t name => t = .list [.symbol name, .numeral 0]) (hs.map ofSexp) names →
    (∀ d ∈ block, ∀ name, symbolName d.name = some name → PlainName name) →
    ∃ raws : List (String × Sexp), hs = raws.map (fun r => .expr [.atom r.1, .atom "0"]) ∧ ys = raws.map (·.2) ∧
      List.Forall₂ SameEntry raws (names.zip (ys.map ofSexp)) ∧ ∀ d ∈ names.zip (ys.map ofSexp), PlainName d.1
  | [], [], _, _, _, _, h3, _ => by
    cases h3
    exact ⟨[], rfl, rfl, .nil, by simp⟩
  | h :: hs, y :: ys, _, _, hl, h2, h3, hp => by
    rw [List.zip_cons_cons] at h2
    rw [List.map_cons] at h3
    cases h2 with
    | cons h4 h5 =>
    cases h3 with
    | @cons _ name _ names h6 h7 =>
    obtain ⟨raws, rfl, rfl, h8, h9⟩ := heads_ok hF (Nat.succ.inj hl) h5 h7 fun d hd => hp d (.tail _ hd)
    obtain ⟨a, m, k, rfl, hm, hd, name', hn⟩ := hF h4
    simp only [ofSexp, ofSexps, atomOf_numeral hm, Eremos.Sexp.list.injEq, List.cons.injEq,
      Eremos.Sexp.numeral.injEq, and_true] at h6
    obtain ⟨h6, rfl⟩ := h6
    obtain rfl := numeral_zero hm
    refine ⟨(a, y) :: raws, rfl, rfl, .cons ⟨h6, rfl⟩ h8, fun d hd' => ?_⟩
    rcases List.mem_cons.mp hd' with rfl | hd'
    · have := hp _ (.head _) name' (hd ▸ hn)
      rwa [name_eq h6 hn] at this
    · exact h9 d hd'

theorem raw_bodies {raws : List (String × Sexp)} {rs : List RawDatatype} (h : List.Forall₂ IsRaw raws rs) :
    rawBodies (raws.map fun r => .expr [.atom r.1, .atom "0"]) (raws.map (·.2)) = some rs := by
  induction h with
  | nil => rfl
  | @cons r d _ _ h _ ih =>
    obtain ⟨h1, xs, h2, h3⟩ := h
    rw [List.map_cons, List.map_cons, h2, rawBodies, h3, ih, ← h1]
    rfl

end Noesis.EremosBlocks
