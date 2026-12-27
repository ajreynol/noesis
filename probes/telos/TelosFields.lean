import TelosBinds
import DatatypeSyntax

/-!
# The fields of a block of datatypes

While Telos reads the fields of a block, the names of its datatypes are references. So they are for
Noesis. Both have the same sort for each datatype of the block.
-/

namespace Noesis.TelosFields

set_option autoImplicit false

open Smtm SmtEval Eo
open SmtLib (symbolName)
open SmtLib.Syntax (SortScope SortExpr)
open ReaderSyntax DatatypeSyntax
open LogosTheories (datatypeName)
open Telos (Node Op Kind TypeNode DtDecl)
open Telos.Frontend (unquote)
open Telos.Frontend.Elab (M Entry canon sourceName)
open TelosState TelosNodes TelosNames TelosDeclarations TelosBlocks TelosBinds

attribute [local instance] TelosTheories.style

variable {W : Whole} {E : Env W} {scope : SortScope}

/-- The name of a symbol. -/
def nameOf (a : String) : String := (symbolName a).getD ""

/-- A name of the block's datatypes that Telos and Noesis write in the same way. -/
structure Same (a : String) : Prop where
  symbol : symbolName a = some (nameOf a)
  name : Name (nameOf a)
  spelling : unquote a = unquote ("|" ++ nameOf a ++ "|")

/-- The name of a datatype, as a sort. -/
structure SortName (a : String) : Prop extends Same a where
  sort : nameOf a ∉ theorySorts
  source : datatypeName (nameOf a) = native_string_lit (sourceName (unquote a))
  free : __eo_to_smt_reserved_datatype_name (native_string_lit (sourceName (unquote a))) = false

theorem Same.canon {a : String} (h : Same a) : canon (unquote a) = key (nameOf a) := by
  rw [h.spelling]; rfl

/-- An atom that stands for a sort is `Bool`, or is written as Telos writes names. -/
def okRef : Sexp → Bool
  | .atom a => a == "Bool" || (symbolName a).isSome && decide (Name (nameOf a)) && unquote a == unquote ("|" ++ nameOf a ++ "|")
  | _ => true

theorem okRef_ok {a : String} (h : okRef (.atom a) = true) : a = "Bool" ∨ Same a := by
  simp only [okRef, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine h.imp_right ?_
  rintro ⟨⟨h1, h2⟩, h3⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h1
  exact ⟨by simp [nameOf, hx], h2, h3⟩

/-- How Telos's terms write the name of a datatype. -/
def nm (x : String) : native_String := native_string_lit (sourceName x)

/-- The names of the datatypes `B`. -/
abbrev sortNames (B : List RawDatatype) : List String := B.map fun d => nameOf d.1

abbrev telosNames (B : List RawDatatype) : List String := B.map fun d => unquote d.1

/-- The entries that are in scope in a block. -/
def refEntries (B : List RawDatatype) : List (String × Entry) :=
  B.map fun d => (nameOf d.1, .sort (.typeRef (sourceName (unquote d.1))))

variable {B : List RawDatatype}

theorem refs_bindings (hB : ∀ d ∈ B, SortName d.1) :
    (refsIn (telosNames B)).bindings = (keyed (refEntries B)).foldl (fun g d => g.insert d.1 (id d.2)) {} := by
  have : ∀ (B : List RawDatatype) (l : Telos.Frontend.Elab.Scope), (∀ d ∈ B, SortName d.1) →
      ((telosNames B).foldl (fun m n => m.insert (Telos.Frontend.Elab.canon n) (.sort (.typeRef (sourceName n)))) l).bindings =
        (keyed (refEntries B)).foldl (fun g d => g.insert d.1 (id d.2)) l.bindings := by
    intro B
    induction B with
    | nil => exact fun _ _ => rfl
    | cons d B ih =>
      intro l h
      rw [telosNames, List.map_cons, List.foldl_cons, ih _ fun c hc => h c (.tail _ hc)]
      unfold Telos.Frontend.Elab.Scope.insert refEntries keyed
      rw [List.map_cons, List.map_cons, List.foldl_cons, (h d (.head _)).canon]
      rfl
  exact this B {} hB

/-- What a name of a sort is for Telos in a block. -/
def inBlock (E : Env W) (B : List RawDatatype) (k : String) : Option Entry :=
  ((refsIn (telosNames B)).bindings.find? k).filter Entry.isSort <|> sortOf E k

theorem finds_block : Finds E (refsIn (telosNames B)) (inBlock E B) := by
  intro a
  unfold Telos.Frontend.Elab.sortEntry
  dsimp only
  refine (yields_globalEntries _).bind fun es hes => yields_pure ?_
  rw [hes]
  rfl

theorem find_ref (hB : ∀ d ∈ B, SortName d.1) (hd : (sortNames B).Nodup) :
    (∀ d ∈ B, inBlock E B (key (nameOf d.1)) = some (.sort (.typeRef (sourceName (unquote d.1))))) ∧
      ∀ k, (∀ d ∈ B, k ≠ key (nameOf d.1)) → inBlock E B k = sortOf E k := by
  have hn : ∀ d ∈ refEntries B, Name d.1 := by
    intro d h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact (hB c hc).name
  have hd' : ((refEntries B).map (·.1)).Nodup := by
    rw [refEntries, List.map_map]
    exact hd
  obtain ⟨h1, h2⟩ := find_all id (keyed (refEntries B)) {} (keyed_nodup hn hd')
  refine ⟨fun d h => ?_, fun k hk => ?_⟩
  · unfold inBlock
    rw [refs_bindings hB, h1 (key (nameOf d.1), .sort (.typeRef (sourceName (unquote d.1))))
      (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨d, h, rfl⟩, rfl⟩)]
    rfl
  · unfold inBlock
    rw [refs_bindings hB, h2 k, find_empty]
    · rfl
    · intro h
      obtain ⟨c, h3, h4⟩ := List.mem_map.mp h
      obtain ⟨b, h5, rfl⟩ := List.mem_map.mp h3
      obtain ⟨d, h6, rfl⟩ := List.mem_map.mp h5
      exact hk d h6 h4.symm

theorem lookup_defines (names : List String) (sort : String → SortExpr) (scope : SortScope) (x : String) :
    (defines names sort ++ scope).lookup x = if x ∈ names then some (.defined [] (sort x)) else scope.lookup x := by
  induction names with
  | nil => rfl
  | cons y names ih =>
    rw [defines, List.map_cons, List.cons_append, List.lookup_cons]
    by_cases h : x = y
    · subst h
      rw [beq_self_eq_true, ite_eq_left (List.mem_cons_self)]
    · rw [beq_eq_false_iff_ne.mpr h]
      refine ih.trans ?_
      simp [h]

/-- In a block, the names of sorts mean the same for both. -/
theorem agree_block (hs : SortsAgree W (sortOf E) scope) (hB : ∀ d ∈ B, SortName d.1) (hd : (sortNames B).Nodup) :
    SortsAgree W (inBlock E B) (defines (sortNames B) .member ++ scope) := by
  obtain ⟨h1, h2⟩ := find_ref (E := E) hB hd
  have hbool : "Bool" ∉ sortNames B := by
    intro h
    obtain ⟨d, hd, h⟩ := List.mem_map.mp h
    exact (hB d hd).sort (h ▸ by decide)
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · rw [lookup_defines]
    by_cases h : x ∈ sortNames B
    · rw [ite_eq_left h]
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
      refine .inl ⟨_, h1 d hd, fun T hT => ?_⟩
      obtain rfl := Option.some.inj hT
      exact ⟨by rw [TypeNode.asTy, (hB d hd).source], .typeRef (hB d hd).free⟩
    · rw [ite_eq_right h, h2 (key x)]
      · exact hs.sorts x hx
      · intro d hd he
        exact h (key_inj hx (hB d hd).name he ▸ List.mem_map.mpr ⟨d, hd, rfl⟩)
  · rw [lookup_defines, ite_eq_right hbool]
    exact hs.bool.1
  · rw [h2 "Bool"]
    · exact hs.bool.2
    · intro d hd he
      exact hbool (key_bool (hB d hd).name he.symm ▸ List.mem_map.mpr ⟨d, hd, rfl⟩)

/-- A block in which the theorem covers the sort of each field. -/
def FieldsOk (B : List RawDatatype) : Prop := ∀ d ∈ B, ∀ c ∈ d.2, ∀ f ∈ c.2, okSort f.2 = true ∧ okRef f.2 = true

theorem nm_inj {x y : String} (h : nm x = nm y) : x = y := by
  have h1 : sourceName x = sourceName y := by
    unfold nm native_string_lit at h
    have : Function.Injective Char.toNat := fun a b h => Char.toNat_inj.mp h
    exact String.toList_inj.mp (List.map_injective_iff.mpr this h)
  unfold sourceName at h1
  have dot : ∀ z : String, ("." ++ z).startsWith "." = true := by
    intro z
    rw [String.startsWith_string_iff, String.toList_append]
    exact List.prefix_append _ _
  split at h1 <;> split at h1
  · exact String.append_right_inj "." |>.mp h1
  · rename_i h2 h3
    exact absurd (h1 ▸ dot x) h3
  · rename_i h2 h3
    exact absurd (h1.symm ▸ dot y) h2
  · exact h1

/-- What Telos and Noesis see of a field. -/
theorem refers (hs : SortsAgree W (sortOf E) scope) (hc : ∀ x s, scope.lookup x = some (.defined [] s) → ∃ y block, s = .datatype y block)
    (hB : ∀ d ∈ B, SortName d.1) (hd : (sortNames B).Nodup) {f : String × Sexp} {T : SmtType}
    (h : FieldReads (defines (sortNames B) .member ++ scope) f T) (hok : okSort f.2 = true) (hr : okRef f.2 = true) :
    Refers (telosNames B) nm (refOf (telosNames B) (conv f.2)) T := by
  obtain ⟨s, s', h1, h2, h3⟩ := h
  obtain ⟨_, y⟩ := f
  dsimp only at h1 hok hr ⊢
  cases y with
  | atom a =>
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp (show SortExpr.name <$> SmtLib.Syntax.symbol a = some s from h1)
    rcases okRef_ok hr with rfl | ha
    · -- No datatype has the name `Bool`.
      have hs' := agree_block hs hB hd
      have hm : "Bool" ∉ telosNames B := by
        intro hm
        obtain ⟨d, hd, he⟩ := List.mem_map.mp hm
        have h4 := key_bool (hB d hd).name (by rw [← (hB d hd).canon, he]; decide +kernel)
        exact (hB d hd).sort (h4 ▸ by decide)
      obtain ⟨rfl, -⟩ := symbol_ok hb
      simp only [SortExpr.expand, show symbolName "Bool" = some "Bool" by decide +kernel, Option.bind_eq_bind,
        Option.bind_some, hs'.bool.1] at h2
      obtain rfl := Option.some.inj h2
      rw [conv, unquote_plain (by decide), refOf, ite_eq_right (by simpa using hm)]
      refine .other fun x hT => ?_
      subst hT
      unfold LogosTheories.readSort at h3
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h3
      obtain ⟨z, -, h3⟩ := h3
      split at h3 <;> simp at h3
    obtain ⟨rfl, -⟩ := symbol_ok hb
    simp only [SortExpr.expand, ha.symbol, Option.bind_eq_bind, Option.bind_some, lookup_defines] at h2
    rw [conv, refOf]
    by_cases hx : nameOf b ∈ sortNames B
    · obtain ⟨d, hd, he⟩ := List.mem_map.mp hx
      have hu : unquote b = unquote d.1 := by rw [ha.spelling, (hB d hd).spelling, he]
      have hm : unquote b ∈ telosNames B := hu ▸ List.mem_map.mpr ⟨d, hd, rfl⟩
      rw [ite_eq_left hx] at h2
      obtain rfl := Option.some.inj h2
      obtain rfl := Option.some.inj h3
      rw [ite_eq_left (by simpa using hm), ← he, (hB d hd).source, ← hu]
      exact .ref hm
    · have hm : unquote b ∉ telosNames B := by
        intro hm
        obtain ⟨d, hd, he⟩ := List.mem_map.mp hm
        refine hx (key_inj ha.name (hB d hd).name ?_ ▸ List.mem_map.mpr ⟨d, hd, rfl⟩)
        rw [← ha.canon, ← (hB d hd).canon, he]
      rw [ite_eq_right (by simpa using hm)]
      refine .other fun x hT => ?_
      subst hT
      rw [ite_eq_right hx] at h2
      have h4 := hs.sorts _ ha.name
      cases hl : scope.lookup (nameOf b) with
      | none =>
        rw [hl] at h2
        obtain rfl := Option.some.inj h2
        unfold LogosTheories.readSort at h3
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h3
        obtain ⟨z, -, h3⟩ := h3
        split at h3 <;> simp at h3
      | some d =>
        rw [hl] at h2 h4
        cases d with
        | declared n =>
          obtain rfl := Option.some.inj h2
          simp [LogosTheories.readSort] at h3
        | defined ps t =>
          cases ps with
          | nil =>
            obtain rfl := Option.some.inj h2
            obtain ⟨y, block, rfl⟩ := hc _ _ hl
            obtain ⟨rows, -, h3⟩ := read_datatype h3
            contradiction
          | cons => exact h4.elim
        | instances =>
          obtain ⟨⟨is, -, rfl⟩, -⟩ := h4
          obtain ⟨i, -, -, -, rfl⟩ := find_instance h2
          rcases instance_read h3 with ⟨_, h5⟩ | ⟨_, _, h5⟩ <;> cases h5
  | expr ys =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      cases y with
      | expr => contradiction
      | atom g =>
        rcases expr_sort (agree_block hs hB hd) h1 (.inl h2) h3 hok with ⟨y, is, rfl, -, -, rfl⟩ | ⟨h5, -⟩
        · rw [conv_expr (by rw [unquote_plain (by decide)]; decide +kernel)]
          refine .other fun x hT => ?_
          subst hT
          unfold LogosTheories.readSort at h3
          split at h3 <;> try contradiction
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h3
          obtain ⟨_, -, h3⟩ := h3
          split at h3 <;> simp at h3
        · rw [h5.head]
          refine .other fun x hT => ?_
          subst hT
          obtain ⟨ss, ss', -, -, ⟨h6, -⟩ | h6⟩ := h5.parts
          · generalize unquote g = k at h6
            cases h6
          · rcases h6.read with ⟨_, h6⟩ | ⟨_, _, h6⟩ <;> cases h6

end Noesis.TelosFields
