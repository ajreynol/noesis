import DatatypeSyntax
import TelosFunctions
import TelosLexer
import TelosLiterals
import TelosTypes

/-!
# The names and sorts that Telos reads

Telos looks a name up in its canonical spelling, `key`. Different names have different keys, so a
sort that Noesis reads is the same sort for Telos.
-/

namespace Noesis.TelosNames

set_option autoImplicit false

open Smtm SmtEval
open SmtLib (symbolName numeralValue)
open SmtLib.Syntax (SortExpr SortScope)
open ReaderSyntax
open Telos (Node TypeNode)
open Telos.Frontend (unquote sexpText)
open Telos.Frontend.Elab (M Entry canon varName)
open TelosState TelosLiterals
open TelosTables (Keeps)
open TelosInstances (Made)

/-! ## Names -/

/-- The spelling under which Telos keeps the symbol `x`. -/
def key (x : String) : String := canon (unquote ("|" ++ x ++ "|"))

theorem inner_bars (x : String) : ((("|" ++ x ++ "|").drop 1).dropEnd 1).toString = x := by
  change (((("|" ++ x ++ "|").drop 1).dropEnd 1).copy) = _
  rw [← String.ofList_toList (s := ((("|" ++ x ++ "|").drop 1).dropEnd 1).copy),
    String.Slice.toList_copy_dropEnd, String.toList_copy_drop]
  simp

theorem unquote_bars (x : String) : unquote ("|" ++ x ++ "|") = x ∨ unquote ("|" ++ x ++ "|") = "|" ++ x ++ "|" := by
  unfold unquote
  rw [inner_bars]
  dsimp only
  split
  · split
    · exact .inl rfl
    · exact .inr rfl
  · exact .inr rfl

theorem canon_cases (a : String) : canon a = a ∨ (a = "let" ∧ canon a = "|let|") ∨
    ∃ x, a = "|" ++ x ++ "|" ∧ canon a = x := by
  unfold canon
  by_cases h : a = "let"
  · subst h
    exact .inr (.inl ⟨rfl, rfl⟩)
  · by_cases hb : (a.startsWith "|" && a.endsWith "|") = true
    · simp only [beq_iff_eq, h, ite_false, hb, ite_true]
      split
      · rename_i hs
        right; right
        simp only [Bool.and_eq_true, String.startsWith_string_iff, String.endsWith_eq_endsWith_toSlice,
          String.Slice.endsWith_string_iff, String.copy_toSlice] at hb
        obtain ⟨⟨t, h1⟩, h2⟩ := hb
        have h1 : a.toList = '|' :: t := h1.symm
        rcases List.eq_nil_or_concat t with rfl | ⟨l, z, rfl⟩
        · have : ((a.drop 1).dropEnd 1).toString = "" := by
            change ((a.drop 1).dropEnd 1).copy = _
            rw [← String.ofList_toList (s := ((a.drop 1).dropEnd 1).copy),
              String.Slice.toList_copy_dropEnd, String.toList_copy_drop, h1]
            rfl
          rw [this] at hs
          exact absurd hs (by decide)
        · obtain ⟨u, h3⟩ := h2
          rw [h1, List.concat_eq_append, ← List.cons_append] at h3
          have hz : ['|'] = [z] := (List.append_inj' h3 rfl).2
          obtain rfl := (List.cons.inj hz).1
          have ha : a = "|" ++ String.ofList l ++ "|" := by
            apply String.toList_injective
            rw [h1]
            simp
          exact ⟨String.ofList l, ha, by rw [ha, inner_bars]; rfl⟩
      · exact .inl rfl
    · left
      simp only [beq_iff_eq, h, ite_false, hb]
      rfl

theorem key_cases {x : String} (hx : Name x) : key x = x ∨ key x = "|" ++ x ++ "|" := by
  unfold key
  have bars : ∀ {y}, x = "|" ++ y ++ "|" → False := by
    rintro y rfl
    exact hx (by simp)
  rcases unquote_bars x with h | h <;> rw [h]
  · rcases canon_cases x with h | ⟨rfl, h⟩ | ⟨y, h, -⟩
    · exact .inl h
    · exact .inr h
    · exact (bars h).elim
  · rcases canon_cases ("|" ++ x ++ "|") with h | ⟨h, -⟩ | ⟨y, h, h'⟩
    · exact .inr h
    · have := congrArg String.toList h
      simp at this
    · have := congrArg String.toList h
      simp at this
      exact .inl (h'.trans (String.toList_injective this).symm)

theorem key_inj {x y : String} (hx : Name x) (hy : Name y) (h : key x = key y) : x = y := by
  have bars : ∀ {x y : String}, Name x → x = "|" ++ y ++ "|" → False := by
    rintro x y hx rfl
    exact hx (by simp)
  rcases key_cases hx with h1 | h1 <;> rcases key_cases hy with h2 | h2 <;> rw [h1, h2] at h
  · exact h
  · exact (bars hx h).elim
  · exact (bars hy h.symm).elim
  · have := congrArg String.toList h
    exact String.toList_injective (by simpa using this)

/-- Telos reads the symbol `a` as the name that Noesis reads. Few symbols are not so, such as
`Bool` and `-5`, which Telos does not take as a symbol without bars. -/
def okName (a : String) : Bool :=
  match symbolName a with
  | none => true
  | some x => decide (Name x) && canon (unquote a) == key x && varName (unquote a) == x &&
      (unquote a == x || unquote a == "|" ++ x ++ "|")

structure NameOk (a x : String) : Prop where
  name : Name x
  canon : canon (unquote a) = key x
  var : varName (unquote a) = x
  text : unquote a = x ∨ unquote a = "|" ++ x ++ "|"

theorem okName_ok {a x : String} (h : okName a = true) (hx : symbolName a = some x) : NameOk a x := by
  unfold okName at h
  rw [hx] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- A name without bars around it is the name. -/
theorem NameOk.eq {a x y : String} (h : NameOk a x) (ha : unquote a = y) (hy : y.toList.head? ≠ some '|') :
    x = y := by
  rcases h.text with h | h
  · exact h.symm.trans ha
  · rw [ha] at h
    rw [h] at hy
    simp at hy

/-! ## The S-expressions that Telos reads -/

/-- `(and p)` is `p` for Telos. -/
def dropUnit : List Telos.Sexp → Telos.Sexp
  | [.atom op, t] => if ["and", "or", "+", "*"].contains op then t else .expr [.atom op, t]
  | xs => .expr xs

mutual

/-- What Telos makes of an S-expression before it reads it. -/
def conv : Sexp → Telos.Sexp
  | .atom a => .atom (unquote a)
  | .expr xs => dropUnit (convs xs)

def convs : List Sexp → List Telos.Sexp
  | [] => []
  | x :: xs => conv x :: convs xs

end

theorem convs_eq : ∀ xs, convs xs = xs.map conv
  | [] => rfl
  | x :: xs => by rw [convs, convs_eq xs, List.map_cons]

theorem conv_expr {f : String} {xs : List Sexp} (hf : ["and", "or", "+", "*"].contains (unquote f) = false) :
    conv (.expr (.atom f :: xs)) = .expr (.atom (unquote f) :: xs.map conv) := by
  rw [conv, convs, convs_eq, conv]
  rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩
  · rfl
  · change (if _ then _ else _) = _
    rw [hf]; rfl
  · rfl

/-! ## Sorts -/

variable {W : Whole}

/-- The first sort that `k` stands for among the declarations. -/
def sortOf (E : Env W) (k : String) : Option Entry := (entries E.globals E.commands k).find? Entry.isSort

/-- The sorts that have a meaning without a declaration. -/
def theorySorts : List String :=
  ["Bool", "Int", "Real", "String", "RegLan", "UnitTuple", "BitVec", "Array", "Seq", "Set", "Tuple", "->",
    "Char"]

/-- Those of them that take no arguments. -/
def atomSorts : List String := ["Bool", "Int", "Real", "String", "RegLan", "UnitTuple", "Char"]

theorem not_atom {x : String} (h : x ∉ theorySorts) : x ∉ atomSorts := fun h1 => h (by
  revert h1
  simp only [atomSorts, theorySorts, List.mem_cons, List.not_mem_nil, or_false]
  tauto)

/-- A sort without a datatype that has a name that Logos keeps for tuples. -/
inductive Plain : TypeNode → Prop
  | boolean : Plain .boolean
  | integer : Plain .integer
  | real : Plain .real
  | string : Plain .string
  | regExp : Plain .regExp
  | unitTuple : Plain .unitTuple
  | sort {n : Nat} : Plain (.sort n)
  | bitVector {w : Int} : 0 ≤ w → Plain (.bitVector w)
  | array {i e : TypeNode} : Plain i → Plain e → Plain (.array i e)
  | sequence {e : TypeNode} : Plain e → Plain (.sequence e)
  | set {e : TypeNode} : Plain e → Plain (.set e)
  | function {a r : TypeNode} : Plain a → Plain r → Plain (.function a r)
  | tuple {a r : TypeNode} : Plain a → Plain r → r.isTuple = true → Plain (.tuple a r)
  | datatype {s : String} {d : Telos.DtDecl} : __eo_to_smt_reserved_datatype_name (native_string_lit s) = false →
      TelosTypes.ProperDecl d → Plain (.datatype s d)
  | typeRef {s : String} : __eo_to_smt_reserved_datatype_name (native_string_lit s) = false → Plain (.typeRef s)

theorem Plain.proper {T : TypeNode} (h : Plain T) : TelosTypes.Proper T := by
  induction h with
  | boolean | integer | real | string | regExp | unitTuple | sort => trivial
  | bitVector h => exact h
  | array _ _ h1 h2 | function _ _ h1 h2 => exact ⟨h1, h2⟩
  | sequence _ h | set _ h => exact h
  | tuple _ _ h h1 h2 => exact ⟨h1, h2, h⟩
  | datatype h h1 => exact ⟨TelosTypes.user_name h, h1⟩
  | typeRef h => exact TelosTypes.user_name h

/-- `T` is the sort that Noesis reads for `s`, if there is one. -/
def IsSort (T : TypeNode) (s : SortExpr) : Prop :=
  ∀ T', LogosTheories.readSort s = some T' → T.asTy = T' ∧ Plain T

/-- The entry is that of the sort symbol `x`, which takes sorts or is declared with others that do. -/
inductive Makes (W : Whole) (x : String) : Entry → Prop
  | sort {T : TypeNode} (h : Made W.final (key x) [] T) : Makes W x (.sort T)
  | declared {id n : Nat} {d : String × List TypeNode} (h : W.final.sorts[id - 1]? = some d) (hx : canon d.1 = key x) :
      Makes W x (.sortCons id n)
  | datatype {t k : Nat} {tpl : Telos.Frontend.Elab.Template} {m : Telos.Frontend.Elab.Member}
      (h : W.final.templates[t]? = some tpl) (hm : tpl.members[k]? = some m) (hx : canon m.name = key x) :
      Makes W x (.ptype t k)

theorem Makes.isSort {x : String} {e : Entry} (h : Makes W x e) : e.isSort = true := by cases h <;> rfl

/-- A sort symbol of the text stands for the same sort for both. Telos finds it with `g`. It may
still have to see the declarations of some, which it then refuses to read. -/
structure SortsAgree (W : Whole) (g : String → Option Entry) (scope : SortScope) : Prop where
  sorts : ∀ x, Name x → match scope.lookup x with
    | none => g (key x) = none
    | some (.declared n) => g (key x) = some (.sort (.sort (n + 1))) ∨ g (key x) = none ∧ x ∉ atomSorts
    | some (.defined [] s) => (∃ T, g (key x) = some (.sort T) ∧ IsSort T s) ∨ g (key x) = none ∧ x ∉ atomSorts
    | some (.defined (_ :: _) _) => False
    | some (.instances mine) => (∃ is, W.listed = some is ∧ mine = is.filter (·.symbol = x)) ∧
        ((∃ e, g (key x) = some e ∧ Makes W x e) ∨ g (key x) = none ∧ x ∉ theorySorts)
  bool : scope.lookup "Bool" = none ∧ g "Bool" = none

/-- The local names in scope stand for terms. -/
def Terms (l : Telos.Frontend.Elab.Scope) : Prop :=
  ∀ k e, l.bindings.find? k = some e → ∃ n, e = .term n

/-- `g` is how Telos finds the sort of a name. -/
def Finds (E : Env W) (l : Telos.Frontend.Elab.Scope) (g : String → Option Entry) : Prop :=
  ∀ a, Yields E (Telos.Frontend.Elab.sortEntry E.commands l a) (· = g (canon a))

variable {E : Env W} {scope : SortScope} {g : String → Option Entry}

theorem yields_globalEntries (k : String) :
    Yields E (Telos.Frontend.Elab.globalEntries E.commands k) (· = entries E.globals E.commands k) := by
  unfold Telos.Frontend.Elab.globalEntries entries
  refine Yields.bind (yields_get (P := fun s => s.globals = E.globals) fun s hs => hs.globals) fun s hs => ?_
  rw [hs]
  cases E.globals.find? k with
  | none => exact yields_pure rfl
  | some ds => exact yields_pure rfl

theorem symbolName_name {a x : String} (ha : Name a) (h : symbolName a = some x) : x = a := by
  unfold symbolName at h
  split at h
  · rename_i hl
    exact absurd (by rw [hl]; simp) ha
  · split at h
    · contradiction
    · exact (Option.some.inj h).symm
  · contradiction

theorem Proper.plain {T : TypeNode} (h : TelosInstances.Proper T ∧ T.valid = true) : Plain T := by
  obtain ⟨h, hv⟩ := h
  cases T <;> first
    | contradiction
    | exact .sort
    | exact .datatype h (TelosTypes.valid_proper _ hv).2

/-- What Telos made of the sorts `As` is what Noesis finds in the list. -/
theorem made_sort {x : String} {is : List SmtLib.Syntax.Instance} (hl : W.listed = some is) (hx : Name x)
    {i : SmtLib.Syntax.Instance} (hi : i ∈ is) (hs : i.symbol = x) {As : List TypeNode} {T : TypeNode}
    (hm : Made W.final (key x) As T) (ha : i.args.mapM LogosTheories.readSort = some (As.map TypeNode.asTy)) :
    IsSort T i.sort := by
  obtain ⟨h1, j, hj, h2, h3, h4, h5⟩ := (W.fits is hl).listed _ _ _ hm
  subst hs
  obtain rfl := (W.fits is hl).once i hi j hj (key_inj hx h2 h3) (ha.trans h4.symm)
  exact fun T' hT => ⟨Option.some.inj (h5.symm.trans hT), Proper.plain h1⟩

theorem find_instance {is : List SmtLib.Syntax.Instance} {x : String} {args : List SortExpr} {s : SortExpr}
    (h : ((is.filter (·.symbol = x)).find? (·.args = args)).map (·.sort) = some s) :
    ∃ i ∈ is, i.symbol = x ∧ i.args = args ∧ i.sort = s := by
  obtain ⟨i, h1, h2⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨h3, h4⟩ := List.mem_filter.mp (List.mem_of_find?_eq_some h1)
  exact ⟨i, h3, of_decide_eq_true h4, by simpa using List.find?_some h1, h2⟩

theorem instance_sort (i : SmtLib.Syntax.Instance) : (∃ n, i.sort = .declared n) ∨ ∃ y block, i.sort = .datatype y block := by
  unfold SmtLib.Syntax.Instance.sort
  split
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, _, rfl⟩

theorem instance_read {i : SmtLib.Syntax.Instance} {T : SmtType} (h : LogosTheories.readSort i.sort = some T) :
    (∃ n, T = .USort n) ∨ ∃ x d, T = .Datatype x d := by
  rcases instance_sort i with ⟨n, h1⟩ | ⟨y, block, h1⟩ <;> rw [h1] at h
  · exact .inl ⟨_, (Option.some.inj h).symm⟩
  · obtain ⟨rows, -, rfl⟩ := DatatypeSyntax.read_datatype h
    exact .inr ⟨_, _, rfl⟩

/-- With a list of instances, nothing is said of the numbers of sorts. So `x` keeps the tables right if it only
adds sorts to them. -/
theorem good_quiet {α : Type} {is : List SmtLib.Syntax.Instance} (hl : W.listed = some is) {x : M α}
    (hq : TelosTables.Quiet x) {s : Telos.Frontend.Elab.State} (hs : Good E s) :
    match x s with | .ok _ s' | .error _ s' => Good E s' := by
  have h1 := hq.run s
  split <;> rename_i he <;> rw [he] at h1
  all_goals
    exact ⟨h1.globals.trans hs.globals, h1.commands.trans hs.commands, h1.real.trans hs.real, h1.input.trans hs.input,
      fun h => by rw [hl] at h; contradiction,
      by rw [h1.interned]; exact hs.interned, by rw [h1.bvars]; exact hs.bvars, by rw [h1.expansions]; exact hs.expansions⟩

theorem yields_sortInstance {is : List SmtLib.Syntax.Instance} (hl : W.listed = some is) (id : Nat) (As : List TypeNode) :
    Yields E (Telos.Frontend.Elab.sortInstance id As) fun T => W.final.sortInsts[(id, As)]? = some T := by
  intro s hs
  have h1 := good_quiet hl (TelosTables.quiet_sortInstance id As) hs
  have h2 := TelosTables.sortInstance_run id As s
  split <;> rename_i he <;> rw [he] at h1 h2
  · exact fun hb => ⟨h1, hb.applied _ _ h2.2.1⟩
  · exact fun _ => h1

theorem yields_instanceOf {is : List SmtLib.Syntax.Instance} (hl : W.listed = some is) (nest t k : Nat) (As : List TypeNode) :
    Yields E (Telos.Frontend.Elab.instanceOf nest t k As) fun T => W.final.instances[(t, k, As)]? = some T := by
  intro s hs
  have h1 := good_quiet hl ((TelosTables.quiet_nested nest).2 t k As) hs
  have h2 := TelosTables.gives_instanceOf nest t k As s
  unfold TelosTables.Gives at h2
  split <;> rename_i he <;> rw [he] at h1 h2
  · exact fun hb => ⟨h1, hb.instances _ _ h2⟩
  · exact fun _ => h1

/-- What the name of a sort expands to. -/
theorem expand_name {a x : String} {s' : SortExpr} (hx : symbolName a = some x) (hn : Name x)
    (hs : SortsAgree W g scope) (h : Expands scope (.name a) s') :
    ((∃ e, g (key x) = some e ∧ (∀ T, e = .sort T → IsSort T s') ∧
      ∀ t k, e = .ptype t k → ∃ is, W.listed = some is ∧ ∀ T, W.final.instances[(t, k, ([] : List TypeNode))]? = some T → IsSort T s') ∨
        g (key x) = none ∧ x ∉ atomSorts) ∨
      g (key x) = none ∧ ∃ b, s' = .name b ∧ ∀ y, symbolName b = some y → y = x := by
  rcases h with h | ⟨rfl, rfl⟩
  · simp only [SortExpr.expand, hx, Option.bind_eq_bind, Option.bind_some] at h
    have := hs.sorts x hn
    cases hl : scope.lookup x with
    | none =>
      rw [hl] at h this
      exact .inr ⟨this, x, (Option.some.inj h).symm, fun y hy => symbolName_name hn hy⟩
    | some d =>
      rw [hl] at h this
      cases d with
      | declared n =>
        obtain rfl := Option.some.inj h
        refine .inl (this.imp_left fun h => ⟨_, h, fun T hT T' hT' => ?_, fun _ _ h => by cases h⟩)
        obtain rfl := Entry.sort.inj hT
        exact ⟨Option.some.inj hT', .sort⟩
      | defined ps s =>
        cases ps with
        | nil =>
          obtain rfl := Option.some.inj h
          rcases this with ⟨T, h1, h2⟩ | h1
          · exact .inl (.inl ⟨_, h1, fun T' hT => Entry.sort.inj hT ▸ h2, fun _ _ h => by cases h⟩)
          · exact .inl (.inr h1)
        | cons => exact this.elim
      | instances mine =>
        obtain ⟨⟨is, hw, rfl⟩, h1⟩ := this
        obtain ⟨i, hi, h2, h3, rfl⟩ := find_instance h
        refine .inl ((h1.imp_right (And.imp_right not_atom)).imp_left fun ⟨e, h4, h5⟩ => ⟨e, h4, fun T hT => ?_, fun t k hT => ⟨is, hw, fun T h6 => ?_⟩⟩) <;> subst hT
        · cases h5 with
          | sort h6 => exact made_sort hw hn hi h2 h6 (by rw [h3]; rfl)
        · cases h5 with
          | datatype h7 h8 h9 => exact made_sort hw hn hi h2 (.datatype h6 h7 h8 h9) (by rw [h3]; rfl)
  · exact .inr ⟨hs.sorts x hn, a, rfl, fun y hy => Option.some.inj (hy.symm.trans hx)⟩

/-- Functions are not values here. -/
def otherSort (f : String) : Bool := symbolName f == some "->"

/-- Telos gives these a meaning before a sort, without a look at what is declared. -/
def units : List String := ["_", "and", "or", "+", "*"]

mutual

/-- A sort that the theorem covers. -/
def okSort : Sexp → Bool
  | .atom a => a == "Bool" || okName a
  | .expr (.atom f :: xs) =>
    f == "_" || (okName f && symbolName f == some (unquote f) && !otherSort f && !units.contains (unquote f) && okSorts xs)
  | _ => false

def okSorts : List Sexp → Bool
  | [] => true
  | x :: xs => okSort x && okSorts xs

end

theorem find_sort {l : Telos.Frontend.Elab.Scope} (hl : Terms l) (a : String) :
    Yields E (Telos.Frontend.Elab.sortEntry E.commands l a) (· = sortOf E (canon a)) := by
  unfold Telos.Frontend.Elab.sortEntry
  dsimp only
  refine (yields_globalEntries _).bind fun es hes => yields_pure ?_
  have : (l.bindings.find? (canon a)).filter Entry.isSort = none := by
    cases h : l.bindings.find? (canon a) with
    | none => rfl
    | some e =>
      obtain ⟨n, rfl⟩ := hl _ _ h
      rfl
  rw [this, hes]
  rfl

theorem unquote_plain {a : String} (h : a.toList.head? ≠ some '|') : unquote a = a := by
  unfold unquote
  split
  · rename_i hb
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    cases hl : a.toList with
    | nil =>
      have : a.length = 0 := by rw [← String.length_toList, hl]; rfl
      rw [this] at hb
      simp at hb
    | cons c cs =>
      have := hb.1.2
      rw [front_eq hl] at this
      rw [hl, this] at h
      simp at h
  · rfl

theorem canon_plain {a : String} (h : a.toList.head? ≠ some '|') (hn : a ≠ "let") : canon a = a := by
  rcases canon_cases a with h1 | ⟨h1, -⟩ | ⟨x, rfl, -⟩
  · exact h1
  · exact absurd h1 hn
  · simp at h

theorem yields_atomSort (hs : SortsAgree W g scope) {nest : Nat} {l : Telos.Frontend.Elab.Scope} (hl : Finds E l g)
    {a : String} {s' : SortExpr} {T' : SmtType} {n : String}
    (hn : symbolName a = some n) (he : Expands scope (.name a) s')
    (hr : LogosTheories.readSort s' = some T') (hok : okSort (.atom a) = true) :
    Yields E (Telos.Frontend.Elab.readSortIn nest E.commands l (.atom (unquote a))) (fun T => T.asTy = T' ∧ Plain T) := by
  rw [okSort, Bool.or_eq_true, beq_iff_eq] at hok
  rw [Telos.Frontend.Elab.readSortIn.eq_def]
  dsimp only
  refine (hl _).bind fun e h => ?_
  rcases hok with rfl | hok
  · -- Telos never declares `Bool`.
    obtain rfl := symbolName_name (by decide) hn
    rw [unquote_plain (by decide)] at h ⊢
    rw [canon_plain (by decide) (by decide), hs.bool.2] at h
    subst h
    have : LogosTheories.readSort s' = some .Bool := by
      rcases he with he | ⟨-, rfl⟩
      · simp only [SortExpr.expand, hn, hs.bool.1, Option.bind_eq_bind, Option.bind_some,
          Option.some.injEq] at he
        subst he
        simp only [LogosTheories.readSort, hn, Option.bind_eq_bind, Option.bind_some]
      · simp only [LogosTheories.readSort, hn, Option.bind_eq_bind, Option.bind_some]
    rw [this] at hr
    exact yields_pure ⟨Option.some.inj hr, .boolean⟩
  · have ha := okName_ok hok hn
    rw [ha.canon] at h
    rcases expand_name hn ha.name hs he with (⟨e, hsort, h1, h3⟩ | ⟨hsort, h2⟩) | ⟨hsort, c, rfl, h2⟩
    · rw [h, hsort]
      cases e with
      | sort T => exact yields_pure (h1 T rfl _ hr)
      | ptype t k =>
        obtain ⟨is, h4, h5⟩ := h3 t k rfl
        refine (yields_get (P := fun _ => True) fun _ _ => trivial).bind fun s _ => yields_ite (fun _ => ?_) fun _ => yields_throw
        exact (yields_instanceOf h4 nest t k []).mono fun T hT => h5 T hT _ hr
      | _ => exact yields_throw
    · rw [h, hsort]
      · split
        all_goals first
          | contradiction
          | exact yields_throw
          | (rename_i h5
             exact absurd (ha.eq h5 (by decide)) (by rintro rfl; exact h2 (by decide)))
    · rw [h, hsort]
      have key : ∀ {y : String}, unquote a = y → y.toList.head? ≠ some '|' → symbolName c = some y := by
        intro y h3 h4
        obtain rfl := ha.eq h3 h4
        simp only [LogosTheories.readSort, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
        obtain ⟨z, hz, -⟩ := hr
        rw [hz, h2 z hz]
      split
      all_goals first
        | contradiction
        | exact yields_throw
        | (rename_i h5
           have h6 := key h5 (by decide)
           simp only [LogosTheories.readSort, h6, Option.bind_eq_bind, Option.bind_some] at hr
           exact yields_pure ⟨Option.some.inj hr, by constructor⟩)

theorem yields_width {nest : Nat} {l : Telos.Frontend.Elab.Scope} {x : String} {is : List String} {T' : SmtType}
    (hx : SmtLib.Syntax.symbol x = some x) (hr : LogosTheories.readSort (.indexed x is) = some T') :
    Yields E (Telos.Frontend.Elab.readSortIn nest E.commands l (conv (.expr (.atom "_" :: .atom x :: is.map .atom))))
      (fun T => T.asTy = T' ∧ Plain T) := by
  unfold LogosTheories.readSort at hr
  split at hr <;> try contradiction
  rename_i w h
  obtain ⟨rfl, rfl⟩ := SortExpr.indexed.inj h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
  obtain ⟨n, hn, hr⟩ := hr
  split at hr
  · contradiction
  obtain rfl := Option.some.inj hr
  obtain ⟨c, cs, hl, hd, rfl⟩ := numeral_digits hn
  have hu : unquote w = w := unquote_plain (by
    rw [hl]
    rintro h
    obtain rfl := Option.some.inj h
    exact absurd (hd '|' (by simp)) (by decide))
  have : conv (.expr (.atom "_" :: .atom "BitVec" :: [w].map .atom)) =
      .expr [.atom "_", .atom "BitVec", .atom w] := by
    rw [List.map_cons, List.map_nil, conv, convs, convs, convs, convs, conv, conv, conv, hu,
      unquote_plain (by decide), unquote_plain (by decide)]
    rfl
  rw [this, Telos.Frontend.Elab.readSortIn]
  have ha : w = String.ofList (c :: cs) := by rw [← hl, String.ofList_toList]
  rw [ha, TelosLiterals.toInt_digits (by simp) hd]
  exact yields_pure ⟨rfl, .bitVector (Int.natCast_nonneg _)⟩

/-- Expanding each of the sorts. -/
theorem expands_list : ∀ {ss ss' : List SortExpr}, ExpandsAll scope ss ss' →
    List.Forall₂ (Expands scope) ss ss'
  | [], ss', h => by
    rcases h with h | ⟨-, rfl⟩
    · obtain rfl := Option.some.inj h
      exact .nil
    · exact .nil
  | s :: ss, ss', h => by
    rcases h with h | ⟨h, rfl⟩
    · simp only [SortExpr.expandAll, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨s', h1, ss1, h2, rfl⟩ := h
      exact .cons (.inl h1) (expands_list (.inl h2))
    · exact .cons (.inr ⟨h, rfl⟩) (expands_list (.inr ⟨h, rfl⟩))

theorem sorts_list : ∀ {xs : List Sexp} {ss : List SortExpr}, SmtLib.Syntax.sorts xs = some ss →
    List.Forall₂ (fun x s => SmtLib.Syntax.sort x = some s) xs ss
  | [], ss, h => by
    obtain rfl := Option.some.inj h
    exact .nil
  | x :: xs, ss, h => by
    simp only [SmtLib.Syntax.sorts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨s, h1, ss1, h2, rfl⟩ := h
    exact .cons h1 (sorts_list h2)

/-- The sorts with arguments that are read here. -/
inductive Built : String → List SortExpr → SmtType → Prop
  | array {i e I J} : LogosTheories.readSort i = some I → LogosTheories.readSort e = some J →
      Built "Array" [i, e] (.Map I J)
  | seq {e J} : LogosTheories.readSort e = some J → Built "Seq" [e] (.Seq J)
  | set {e J} : LogosTheories.readSort e = some J → Built "Set" [e] (.Set J)
  | tuple {ss Ts} : ss.mapM LogosTheories.readSort = some Ts →
      Built "Tuple" ss (.Datatype LogosTheories.tupleName (LogosTheories.tupleBlock Ts))

theorem readSorts_each : ∀ ss : List SortExpr,
    LogosTheories.readSort.readSorts ss = ss.mapM LogosTheories.readSort
  | [] => rfl
  | s :: ss => by
    rw [LogosTheories.readSort.readSorts, List.mapM_cons, readSorts_each ss]

theorem built {f : String} {ss : List SortExpr} {T : SmtType}
    (h : LogosTheories.readSort (.app f ss) = some T) (h1 : f ≠ "->") : Built f ss T := by
  unfold LogosTheories.readSort at h
  split at h <;> try contradiction
  all_goals
    rename_i hf
    obtain ⟨rfl, rfl⟩ := SortExpr.app.inj hf
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  · exact absurd rfl h1
  · obtain ⟨I, h3, J, h4, rfl⟩ := h
    exact .array h3 h4
  · obtain ⟨J, h4, rfl⟩ := h
    exact .seq h4
  · obtain ⟨J, h4, rfl⟩ := h
    exact .set h4
  · obtain ⟨Ts, h4, rfl⟩ := h
    exact .tuple (by rw [← readSorts_each, h4])

theorem okSorts_mem : ∀ {xs : List Sexp}, okSorts xs = true → ∀ x ∈ xs, okSort x = true
  | [], _, x, hx => by simp at hx
  | y :: ys, h, x, hx => by
    rw [okSorts, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact okSorts_mem h.2 x hx

/-- A sort that the symbol `x` of the text makes of the sorts `ss`. -/
def IsMade (W : Whole) (g : String → Option Entry) (x : String) (ss : List SortExpr) (T' : SmtType) : Prop :=
  ∃ is, W.listed = some is ∧ (∃ i ∈ is, i.symbol = x ∧ i.args = ss ∧ LogosTheories.readSort i.sort = some T') ∧
    ((∃ e, g (key x) = some e ∧ Makes W x e) ∨ g (key x) = none ∧ x ∉ theorySorts)

theorem IsMade.read {g : String → Option Entry} {x : String} {ss : List SortExpr} {T : SmtType} (h : IsMade W g x ss T) :
    (∃ n, T = .USort n) ∨ ∃ x d, T = .Datatype x d :=
  let ⟨_, _, ⟨_, _, _, _, h1⟩, _⟩ := h
  instance_read h1

/-- What a sort with arguments is, for both. -/
structure AppSort (W : Whole) (g : String → Option Entry) (scope : SortScope) (f : String) (xs : List Sexp) (T' : SmtType) :
    Prop where
  name : NameOk f (unquote f)
  parts : ∃ ss ss', List.Forall₂ (fun x s => SmtLib.Syntax.sort x = some s) xs ss ∧
    List.Forall₂ (Expands scope) ss ss' ∧
      (Built (unquote f) ss' T' ∧ g (canon (unquote f)) = none ∨ IsMade W g (unquote f) ss' T')
  unit : units.contains (unquote f) = false
  some : xs ≠ []

theorem app_sort {f : String} {xs : List Sexp} {ss : List SortExpr} {s' : SortExpr} {T' : SmtType}
    (hs : SortsAgree W g scope) (hf : SmtLib.Syntax.symbol f = some f) (hx : SmtLib.Syntax.sorts xs = some ss)
    (hxs : xs ≠ [])
    (he : Expands scope (.app f ss) s') (hr : LogosTheories.readSort s' = some T')
    (hn : okName f = true) (hu : symbolName f = some (unquote f)) (ho : otherSort f = false)
    (hd : units.contains (unquote f) = false) : AppSort W g scope f xs T' := by
  have ha := okName_ok hn hu
  unfold otherSort at ho
  rw [hu] at ho
  simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq] at ho
  have hsort := hs.sorts _ ha.name
  rcases he with he | ⟨rfl, rfl⟩
  · simp only [SortExpr.expand, hu, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at he
    obtain ⟨ss', h1, he⟩ := he
    cases hl : scope.lookup (unquote f) with
    | some d =>
      rw [hl] at he hsort
      cases d with
      | declared n => contradiction
      | defined ps s =>
        cases ps with
        | nil =>
          dsimp only at he
          split at he <;> try contradiction
          rename_i h2
          have h3 := (sorts_list hx).length_eq.trans (expands_list (.inl h1)).length_eq
          exact absurd (List.length_eq_zero_iff.mp (h3.trans h2.symm)) hxs
        | cons => exact hsort.elim
      | instances mine =>
        obtain ⟨⟨is, h2, rfl⟩, h3⟩ := hsort
        obtain ⟨i, h4, h5, h6, rfl⟩ := find_instance he
        exact ⟨ha, ⟨ss, ss', sorts_list hx, expands_list (.inl h1), .inr ⟨is, h2, ⟨i, h4, h5, h6, hr⟩, h3⟩⟩, hd, hxs⟩
    | none =>
      rw [hl] at he hsort
      obtain rfl := Option.some.inj he
      have : SortExpr.apply (unquote f) ss' = .app (unquote f) ss' := by
        unfold SortExpr.apply
        split
        · rw [ite_eq_right ho]
        · rfl
      rw [this] at hr
      exact ⟨ha, ⟨ss, ss', sorts_list hx, expands_list (.inl h1), .inl ⟨built hr ho, by rw [ha.canon]; exact hsort⟩⟩, hd, hxs⟩
  · have h1 : ∀ {y : String}, y.toList.head? ≠ some '|' → f = y → unquote f = y := by
      rintro y h rfl
      exact unquote_plain h
    have hb := built hr fun h => ho (h1 (by decide) h)
    have : unquote f = f := by cases hb <;> exact unquote_plain (by decide)
    exact ⟨ha, ⟨ss, ss, sorts_list hx, expands_list (.inr ⟨rfl, rfl⟩), .inl ⟨by rw [this]; exact hb, by rw [ha.canon]; exact hsort⟩⟩, hd, hxs⟩

theorem indices : ∀ {xs : List Sexp} {is : List String}, xs.mapM SmtLib.Syntax.index = some is →
    xs = is.map .atom
  | [], is, h => by
    obtain rfl := Option.some.inj h
    rfl
  | x :: xs, is, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨i, h1, js, h2, rfl⟩ := h
    rw [List.map_cons, ← indices h2]
    unfold SmtLib.Syntax.index at h1
    split at h1
    · split at h1
      · rw [Option.some.inj h1]
      · contradiction
    · contradiction

/-- `and`, `or`, `+` and `*` are not sorts. -/
theorem AppSort.head {f : String} {xs : List Sexp} {T' : SmtType} (h : AppSort W g scope f xs T') :
    conv (.expr (.atom f :: xs)) = .expr (.atom (unquote f) :: xs.map conv) :=
  conv_expr (by have := h.unit; simp only [units, List.contains_cons, Bool.or_eq_false_iff] at this ⊢; exact this.2)

theorem expr_sort {f : String} {xs : List Sexp} {s s' : SortExpr} {T' : SmtType} (hs : SortsAgree W g scope)
    (hx : SmtLib.Syntax.sort (.expr (.atom f :: xs)) = some s) (he : Expands scope s s')
    (hr : LogosTheories.readSort s' = some T') (hok : okSort (.expr (.atom f :: xs)) = true) :
    (∃ x is, f = "_" ∧ xs = .atom x :: is.map .atom ∧ SmtLib.Syntax.symbol x = some x ∧ s' = .indexed x is) ∨
      AppSort W g scope f xs T' ∧ okSorts xs = true := by
  unfold SmtLib.Syntax.sort at hx
  split at hx
  · rename_i h; exact absurd h (by simp)
  · rename_i x i is h
    obtain ⟨h1, rfl⟩ := List.cons.inj (Sexp.expr.inj h)
    obtain rfl := Sexp.atom.inj h1
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
    obtain ⟨y, h2, js, h3, rfl⟩ := hx
    obtain ⟨rfl, -⟩ := symbol_ok h2
    refine .inl ⟨y, js, rfl, ?_, h2, ?_⟩
    · rw [indices h3]
    · rcases he with he | ⟨-, rfl⟩
      · exact (Option.some.inj he).symm
      · rfl
  · rename_i g a args hne h
    obtain ⟨h1, rfl⟩ := List.cons.inj (Sexp.expr.inj h)
    obtain rfl := Sexp.atom.inj h1
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
    obtain ⟨y, h2, ss, h3, rfl⟩ := hx
    obtain ⟨rfl, n, hn⟩ := symbol_ok h2
    simp only [okSort, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
    rcases hok with rfl | ⟨⟨⟨⟨h4, h5⟩, h6⟩, h8⟩, h7⟩
    · exact absurd hn (by rw [show symbolName "_" = none by decide +kernel]; simp)
    · exact .inr ⟨app_sort hs h2 h3 (by simp) he hr h4 h5 h6 h8, h7⟩
  · contradiction

/-- The sorts that the text defines are its datatypes. -/
def Closed (scope : SortScope) : Prop :=
  ∀ x s, scope.lookup x = some (.defined [] s) → (∃ y block, s = .datatype y block) ∨ ∃ y, s = .member y

/-- The text of a sort is not `Real`. -/
def notReal : Sexp → Bool
  | .atom a => symbolName a != some "Real"
  | .expr _ => true

/-- No sort that the theorem covers is one of functions, and only `Real` is that of the reals. -/
theorem sort_shape {x : Sexp} {s s' : SortExpr} {T' : SmtType} (hs : SortsAgree W g scope) (hc : Closed scope)
    (hx : SmtLib.Syntax.sort x = some s) (he : Expands scope s s') (hr : LogosTheories.readSort s' = some T')
    (hok : okSort x = true) : (∀ A B, T' ≠ .FunType A B) ∧ (notReal x = true → T' ≠ .Real) := by
  cases x with
  | expr xs =>
    obtain ⟨f, ys, rfl⟩ : ∃ f ys, xs = .atom f :: ys := by
      unfold SmtLib.Syntax.sort at hx
      split at hx <;> first | contradiction | exact ⟨_, _, Sexp.expr.inj ‹_›⟩
    rcases expr_sort hs hx he hr hok with ⟨y, is, rfl, rfl, -, rfl⟩ | ⟨h, -⟩
    · unfold LogosTheories.readSort at hr
      split at hr <;> try contradiction
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
      obtain ⟨_, -, hr⟩ := hr
      split at hr <;> try contradiction
      obtain rfl := Option.some.inj hr
      simp
    · obtain ⟨_, _, -, -, ⟨h4, -⟩ | h4⟩ := h.parts
      · generalize unquote f = g at h4
        cases h4 <;> simp
      · rcases h4.read with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  | atom a =>
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp (show SortExpr.name <$> SmtLib.Syntax.symbol a = some s from hx)
    obtain ⟨rfl, n, hn⟩ := symbol_ok hb
    have hname : Name n := by
      rw [okSort, Bool.or_eq_true, beq_iff_eq] at hok
      rcases hok with rfl | hok
      · obtain rfl := symbolName_name (by decide) hn
        decide
      · exact (okName_ok hok hn).name
    have name : ∀ {c}, (∀ z, symbolName c = some z → z = n) → LogosTheories.readSort (.name c) = some T' →
        (∀ A B, T' ≠ .FunType A B) ∧ (notReal (.atom b) = true → T' ≠ .Real) := by
      intro c hc h
      simp only [LogosTheories.readSort, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨z, hz, h⟩ := h
      obtain rfl := hc z hz
      split at h <;> first
        | contradiction
        | (obtain rfl := Option.some.inj h; simp [notReal, hn])
    have made : ∀ {t}, ((∃ k, t = .declared k) ∨ (∃ y block, t = .datatype y block) ∨ ∃ y, t = .member y) →
        LogosTheories.readSort t = some T' → (∀ A B, T' ≠ .FunType A B) ∧ (notReal (.atom b) = true → T' ≠ .Real) := by
      rintro t (⟨k, rfl⟩ | ⟨y, block, rfl⟩ | ⟨y, rfl⟩) h
      · obtain rfl := Option.some.inj h
        simp
      · unfold LogosTheories.readSort at h
        dsimp only at h
        split at h <;> try contradiction
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
        obtain ⟨_, -, rfl⟩ := h
        simp
      · obtain rfl := Option.some.inj h
        simp
    rcases he with he | ⟨-, rfl⟩
    · have hsort := hs.sorts n hname
      simp only [SortExpr.expand, hn, Option.bind_eq_bind, Option.bind_some] at he
      cases hl : scope.lookup n with
      | none =>
        rw [hl] at he
        obtain rfl := Option.some.inj he
        exact name (fun z hz => symbolName_name hname hz) hr
      | some d =>
        rw [hl] at he hsort
        cases d with
        | declared k =>
          obtain rfl := Option.some.inj he
          exact made (.inl ⟨k, rfl⟩) hr
        | defined ps t =>
          cases ps with
          | nil =>
            obtain rfl := Option.some.inj he
            exact made (.inr (hc _ _ hl)) hr
          | cons => exact hsort.elim
        | instances mine =>
          obtain ⟨⟨is, -, rfl⟩, -⟩ := hsort
          obtain ⟨i, -, -, -, rfl⟩ := find_instance he
          exact made ((instance_sort i).imp_right .inl) hr
    · exact name (fun z hz => Option.some.inj (hz.symm.trans hn)) hr

/-- The argument of `(Seq Char)` is not a sort for Noesis if the text does not declare `Char`. -/
theorem char_sort {x : Sexp} {s s' : SortExpr} {T' : SmtType} (hs : SortsAgree W g scope)
    (hx : SmtLib.Syntax.sort x = some s) (he : Expands scope s s') (hr : LogosTheories.readSort s' = some T')
    (hok : okSort x = true) (hc : conv x = .atom "Char") : g (canon "Char") ≠ none := by
  intro hn
  cases x with
  | expr xs =>
    obtain ⟨f, ys, rfl⟩ : ∃ f ys, xs = .atom f :: ys := by
      unfold SmtLib.Syntax.sort at hx
      split at hx <;> first | contradiction | exact ⟨_, _, Sexp.expr.inj ‹_›⟩
    rcases expr_sort hs hx he hr hok with ⟨y, is, rfl, rfl, h1, h2⟩ | ⟨h, -⟩
    · rw [conv_expr (by rw [unquote_plain (by decide)]; decide +kernel)] at hc
      contradiction
    · rw [h.head] at hc
      contradiction
  | atom a =>
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp (show SortExpr.name <$> SmtLib.Syntax.symbol a = some s from hx)
    obtain ⟨rfl, n, hn'⟩ := symbol_ok hb
    rw [conv] at hc
    have hu : unquote b = "Char" := Telos.Sexp.atom.inj hc
    rw [okSort, Bool.or_eq_true, beq_iff_eq] at hok
    rcases hok with rfl | hok
    · rw [unquote_plain (by decide)] at hu
      exact absurd hu (by decide)
    · have ha := okName_ok hok hn'
      rw [← hu, ha.canon] at hn
      obtain rfl := ha.eq hu (by decide)
      rcases expand_name hn' ha.name hs he with (⟨e, hsort, -⟩ | ⟨-, hsort⟩) | ⟨h1, c, rfl, h2⟩
      · rw [hn] at hsort
        contradiction
      · exact hsort (by decide)
      · simp only [LogosTheories.readSort, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
        obtain ⟨z, hz, hr⟩ := hr
        obtain rfl := h2 z hz
        contradiction

theorem yields_one {α β : Type} {u : α} {f : α → M β} {P : β → Prop} (hu : Yields E (f u) P)
    (hk : ∀ x, Keeps (f x) := by keeps) :
    Yields E ([u].attach.mapM fun x => f x.1) (fun ts => ∃ t, ts = [t] ∧ P t) := by
  have : ([u].attach.mapM fun x => f x.1) = [u].mapM f := by simp
  rw [this, List.mapM_cons]
  exact hu.bind (fun t ht => (yields_pure (P := (· = [])) rfl).bind fun ts hts => yields_pure ⟨t, by rw [hts], ht⟩)
    fun _ => by keeps [hk _]

theorem yields_two {α β : Type} {u v : α} {f : α → M β} {P Q : β → Prop} (hu : Yields E (f u) P)
    (hv : Yields E (f v) Q) (hk : ∀ x, Keeps (f x) := by keeps) :
    Yields E ([u, v].attach.mapM fun x => f x.1) (fun ts => ∃ t t', ts = [t, t'] ∧ P t ∧ Q t') := by
  have : ([u, v].attach.mapM fun x => f x.1) = [u, v].mapM f := by simp
  rw [this, List.mapM_cons, List.mapM_cons]
  exact hu.bind (fun t ht => (hv.bind fun t' ht' => (yields_pure (P := (· = [])) rfl).bind
    fun ts hts => yields_pure (P := fun ts => ∃ t', ts = [t'] ∧ Q t') ⟨t', by rw [hts], ht'⟩).bind
      fun ts hts => yields_pure (by obtain ⟨t', rfl, h⟩ := hts; exact ⟨t, t', rfl, ht, h⟩)) fun _ => by keeps [hk _]

/-! ## Sorts that a symbol makes of others -/

theorem yields_args {ys : List Telos.Sexp} {f : Telos.Sexp → M TypeNode} {Us : List SmtType}
    (h : List.Forall₂ (fun y U => Yields E (f y) fun T => T.asTy = U ∧ Plain T) ys Us)
    (hk : ∀ y, Keeps (f y) := by keeps) :
    Yields E (ys.attach.mapM fun x => f x.1) fun Ts => Ts.map TypeNode.asTy = Us ∧ ∀ T ∈ Ts, Plain T := by
  have : (ys.attach.mapM fun x => f x.1) = ys.mapM f := by simp
  rw [this]
  clear this
  induction h with
  | nil => exact yields_pure ⟨rfl, by simp⟩
  | cons h _ ih =>
    rw [List.mapM_cons]
    exact h.bind (fun T hT => ih.bind fun Ts hTs => yields_pure
      ⟨by rw [List.map_cons, hT.1, hTs.1], List.forall_mem_cons.mpr ⟨hT.2, hTs.2⟩⟩) fun _ => by keeps

theorem read_each {P : Sexp → SmtType → Prop} {xs : List Sexp} {ss ss' : List SortExpr} {Us : List SmtType}
    (h1 : List.Forall₂ (fun x s => SmtLib.Syntax.sort x = some s) xs ss) (h2 : List.Forall₂ (Expands scope) ss ss')
    (h3 : ss'.mapM LogosTheories.readSort = some Us) (h : ∀ x ∈ xs, ∀ {s s' U}, SmtLib.Syntax.sort x = some s →
      Expands scope s s' → LogosTheories.readSort s' = some U → P x U) : List.Forall₂ P xs Us := by
  induction h1 generalizing ss' Us with
  | nil =>
    cases h2
    obtain rfl := Option.some.inj h3
    exact .nil
  | cons h4 _ ih =>
    cases h2 with
    | cons h5 h6 =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h3
      obtain ⟨U, h7, Us', h8, rfl⟩ := h3
      exact .cons (h _ (.head _) h4 h5 h7) (ih h6 h8 fun x hx => h x (.tail _ hx))

theorem tuple_plain : ∀ {Ts : List TypeNode}, (∀ T ∈ Ts, Plain T) → Plain (TypeNode.mkTuple Ts)
  | [], _ => .unitTuple
  | T :: Ts, h =>
    .tuple (h T (.head _)) (tuple_plain fun U hU => h U (.tail _ hU)) (TelosTuples.tuple_isTuple Ts)

/-- **Telos makes the sort of the list.** -/
theorem yields_made {nest : Nat} {l : Telos.Frontend.Elab.Scope} (hl : Finds E l g) {f : String} (hf : NameOk f (unquote f))
    (hu : units.contains (unquote f) = false) {y : Telos.Sexp} {ys : List Telos.Sexp} {ss : List SortExpr} {T' : SmtType} (hm : IsMade W g (unquote f) ss T')
    (h : ∀ Us, ss.mapM LogosTheories.readSort = some Us →
      List.Forall₂ (fun y U => Yields E (Telos.Frontend.Elab.readSortIn nest E.commands l y) fun T => T.asTy = U ∧ Plain T)
        (y :: ys) Us) :
    Yields E (Telos.Frontend.Elab.readSortIn nest E.commands l (.expr (.atom (unquote f) :: y :: ys)))
      fun T => T.asTy = T' ∧ Plain T := by
  obtain ⟨is, h1, ⟨i, h2, h3, h4, h5⟩, h6⟩ := hm
  obtain ⟨Us, h7⟩ := ((W.fits is h1).reads i h2).1
  have hargs := yields_args (h Us (h4 ▸ h7))
  have made : ∀ {As : List TypeNode} {T : TypeNode}, As.map TypeNode.asTy = Us → Made W.final (key (unquote f)) As T →
      T.asTy = T' ∧ Plain T :=
    fun hA hT => made_sort h1 hf.name h2 h3 hT (by rw [h7, hA]) T' h5
  rw [Telos.Frontend.Elab.readSortIn.eq_def]
  split
  · contradiction
  · rename_i heq
    have : unquote f = "_" := Telos.Sexp.atom.inj (List.cons.inj (Telos.Sexp.expr.inj heq)).1
    rw [this] at hu
    exact absurd hu (by decide)
  · rename_i heq
    obtain ⟨h8, h9⟩ := List.cons.inj (Telos.Sexp.expr.inj heq)
    obtain rfl := Telos.Sexp.atom.inj h8
    obtain ⟨rfl, rfl⟩ := List.cons.inj h9
    refine (hl _).bind fun e he => ?_
    rw [hf.canon] at he
    rcases h6 with ⟨e', h10, h11⟩ | ⟨h10, h11⟩
    · obtain rfl := he.trans h10
      cases h11 with
      | sort => exact yields_throw
      | declared h12 h13 =>
        refine yields_ite (fun _ => fun _ hs _ => hs) fun _ => ?_
        exact hargs.bind fun As hA => (yields_sortInstance h1 _ As).mono fun T hT => made hA.1 (.applied hT h12 h13)
      | datatype h12 h13 h14 =>
        refine (yields_get (P := fun _ => True) fun _ _ => trivial).bind fun s _ => ?_
        refine yields_ite (fun _ => fun _ hs _ => hs) fun _ => ?_
        exact hargs.bind fun As hA => (yields_instanceOf h1 nest _ _ As).mono fun T hT => made hA.1 (.datatype hT h12 h13 h14)
    · obtain rfl := he.trans h10
      have h12 : ∀ {z : String}, z ∈ theorySorts → unquote f ≠ z := fun hz h => h11 (h ▸ hz)
      dsimp only
      refine (hl _).bind fun c _ => yields_ite (fun h => ?_) fun _ => yields_ite (fun _ => fun _ hs _ => hs) fun h => ?_
      · simp [h12 (z := "Seq") (by decide)] at h
      · refine absurd ?_ h
        split
        all_goals first
          | exact absurd ‹_› (h12 (by decide))
          | rfl
  · rename_i _ h8
    exact (h8 _ _ _ rfl).elim

theorem yields_sortIn (hs : SortsAgree W g scope) {nest : Nat} {l : Telos.Frontend.Elab.Scope} (hl : Finds E l g) :
    ∀ (x : Sexp) {s s' : SortExpr} {T' : SmtType}, SmtLib.Syntax.sort x = some s → Expands scope s s' →
      LogosTheories.readSort s' = some T' → okSort x = true →
      Yields E (Telos.Frontend.Elab.readSortIn nest E.commands l (conv x)) (fun T => T.asTy = T' ∧ Plain T)
  | .atom a, s, s', T', hx, he, hr, hok => by
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp (show SortExpr.name <$> SmtLib.Syntax.symbol a = some s from hx)
    obtain ⟨rfl, n, hn⟩ := symbol_ok hb
    exact yields_atomSort hs hl hn he hr hok
  | .expr [], s, s', T', hx, he, hr, hok => by contradiction
  | .expr (.expr _ :: _), s, s', T', hx, he, hr, hok => by contradiction
  | .expr (.atom f :: xs), s, s', T', hx, he, hr, hok => by
    rcases expr_sort hs hx he hr hok with ⟨y, is, rfl, rfl, h1, rfl⟩ | ⟨h, hxs⟩
    · exact yields_width h1 hr
    · rw [h.head]
      obtain ⟨ss, ss', h1, h2, h3⟩ := h.parts
      have harg : ∀ x ∈ xs, ∀ {s s' T'}, SmtLib.Syntax.sort x = some s → Expands scope s s' →
          LogosTheories.readSort s' = some T' →
          Yields E (Telos.Frontend.Elab.readSortIn nest E.commands l (conv x)) (fun T => T.asTy = T' ∧ Plain T) :=
        fun x hx _ _ _ h1 h2 h3 => yields_sortIn hs hl x h1 h2 h3 (okSorts_mem hxs x hx)
      rcases h3 with ⟨h3, hentry⟩ | h3
      swap
      · cases xs with
        | nil => exact absurd rfl h.some
        | cons x xs =>
          rw [List.map_cons]
          refine yields_made hl h.name h.unit h3 fun Us hUs => ?_
          rw [← List.map_cons, List.forall₂_map_left_iff]
          exact read_each h1 h2 hUs harg
      generalize unquote f = k at h3 hentry ⊢
      cases h3 with
      | array h4 h5 =>
        obtain _ | ⟨h6, _ | ⟨h7, ⟨⟩⟩⟩ := h2
        obtain _ | ⟨h8, _ | ⟨h9, ⟨⟩⟩⟩ := h1
        rw [List.map_cons, List.map_cons, List.map_nil, Telos.Frontend.Elab.readSortIn]
        dsimp only
        refine (hl _).bind fun e he => ?_
        rw [he, hentry]
        refine (hl _).bind fun c hc => ?_
        refine yields_ite (fun h => absurd h (by simp)) fun _ => yields_ite (fun h => absurd h (by simp)) fun _ => ?_
        refine (yields_two (harg _ (by simp) h8 h6 h4) (harg _ (by simp) h9 h7 h5)).bind fun ts hts => ?_
        obtain ⟨t, t', rfl, ⟨rfl, hp⟩, rfl, hp'⟩ := hts
        exact yields_pure ⟨rfl, .array hp hp'⟩
      | seq h4 =>
        obtain _ | ⟨h6, ⟨⟩⟩ := h2
        obtain _ | ⟨h8, ⟨⟩⟩ := h1
        rename_i x
        have h7 := yields_one (harg x (by simp) h8 h6 h4)
        rw [List.map_cons, List.map_nil]
        by_cases h12 : conv x = .atom "Char"
        · rw [h12] at h7 ⊢
          rw [Telos.Frontend.Elab.readSortIn]
          dsimp only
          refine (hl _).bind fun e he => ?_
          rw [he, hentry]
          refine (hl _).bind fun c hc => ?_
          refine yields_ite (fun h => ?_) fun _ => yields_ite (fun h => absurd h (by simp)) fun _ => ?_
          · simp only [Bool.and_eq_true] at h
            have h11 := h.2
            rw [hc, Option.isNone_iff_eq_none] at h11
            exact absurd h11 (char_sort hs h8 h6 h4 (okSorts_mem hxs _ (by simp)) h12)
          · refine h7.bind fun ts hts => ?_
            obtain ⟨t, rfl, rfl, hp⟩ := hts
            exact yields_pure ⟨rfl, .sequence hp⟩
        · rw [Telos.Frontend.Elab.readSortIn]
          · dsimp only
            refine (hl _).bind fun e he => ?_
            rw [he, hentry]
            refine (hl _).bind fun c hc => ?_
            refine yields_ite (fun h => absurd h (by simp)) fun _ =>
              yields_ite (fun h => absurd h (by simp)) fun _ => ?_
            refine h7.bind fun ts hts => ?_
            obtain ⟨t, rfl, rfl, hp⟩ := hts
            exact yields_pure ⟨rfl, .sequence hp⟩
          · exact h12
          · simp
      | set h4 =>
        obtain _ | ⟨h6, ⟨⟩⟩ := h2
        obtain _ | ⟨h8, ⟨⟩⟩ := h1
        rw [List.map_cons, List.map_nil, Telos.Frontend.Elab.readSortIn]
        dsimp only
        refine (hl _).bind fun e he => ?_
        rw [he, hentry]
        refine (hl _).bind fun c hc => ?_
        refine yields_ite (fun h => absurd h (by simp)) fun _ => yields_ite (fun h => absurd h (by simp)) fun _ => ?_
        refine (yields_one (harg _ (by simp) h8 h6 h4)).bind fun ts hts => ?_
        obtain ⟨t, rfl, rfl, hp⟩ := hts
        exact yields_pure ⟨rfl, .set hp⟩
      | tuple h4 =>
        have h5 := read_each h1 h2 h4 harg
        cases xs with
        | nil => exact absurd rfl h.some
        | cons x xs =>
        rw [List.map_cons, Telos.Frontend.Elab.readSortIn]
        dsimp only
        refine (hl _).bind fun e he => ?_
        rw [he, hentry]
        refine (hl _).bind fun c hc => ?_
        refine yields_ite (fun h => absurd h (by simp)) fun _ => yields_ite (fun h => absurd h (by simp)) fun _ => ?_
        rw [← List.map_cons]
        refine (yields_args (List.forall₂_map_left_iff.mpr h5)).bind fun ts hts => ?_
        exact yields_pure ⟨(TelosTuples.tuple_sort ts).trans (by rw [TelosNodes.Sorts, hts.1]), tuple_plain hts.2⟩
termination_by x => sizeOf x

theorem yields_readSort (hs : SortsAgree W (sortOf E) scope) {nest : Nat} {l : Telos.Frontend.Elab.Scope} (hl : Terms l)
    (x : Sexp) {s s' : SortExpr} {T' : SmtType} (hx : SmtLib.Syntax.sort x = some s) (he : Expands scope s s')
    (hr : LogosTheories.readSort s' = some T') (hok : okSort x = true) :
    Yields E (Telos.Frontend.Elab.readSortIn nest E.commands l (conv x)) (fun T => T.asTy = T') :=
  (yields_sortIn hs (find_sort hl) x hx he hr hok).mono fun _ h => h.1

/-- `scope'` has the sorts of `scope`, and ones declared after them. -/
structure Later (W : Whole) (scope scope' : SortScope) : Prop where
  old : ∀ x d, scope.lookup x = some d → scope'.lookup x = some d
  new : ∀ x, scope.lookup x = none → scope'.lookup x = none ∨
    ((∃ n, scope'.lookup x = some (.declared n)) ∨ ∃ s, scope'.lookup x = some (.defined [] s)) ∧ x ∉ atomSorts ∨
      (∃ is, W.listed = some is ∧ scope'.lookup x = some (.instances (is.filter (·.symbol = x)))) ∧ x ∉ theorySorts

theorem Later.refl (scope : SortScope) : Later W scope scope := ⟨fun _ _ h => h, fun _ h => .inl h⟩

theorem Later.trans {a b c : SortScope} (h1 : Later W a b) (h2 : Later W b c) : Later W a c where
  old x d h := h2.old x d (h1.old x d h)
  new x h := by
    rcases h1.new x h with h | ⟨h, h3⟩ | ⟨⟨is, h4, h⟩, h3⟩
    · exact h2.new x h
    · exact .inr (.inl ⟨h.imp (fun ⟨n, h⟩ => ⟨n, h2.old _ _ h⟩) fun ⟨s, h⟩ => ⟨s, h2.old _ _ h⟩, h3⟩)
    · exact .inr (.inr ⟨⟨is, h4, h2.old _ _ h⟩, h3⟩)

/-- What Telos reads before a declaration has the same meaning after it. -/
theorem SortsAgree.later {scope' : SortScope} (hs : SortsAgree W g scope) (h : Later W scope scope') :
    SortsAgree W g scope' where
  sorts x hx := by
    have := hs.sorts x hx
    cases hl : scope.lookup x with
    | some d => rwa [h.old _ _ hl, ← hl]
    | none =>
      rw [hl] at this
      rcases h.new x hl with h1 | ⟨⟨n, h1⟩ | ⟨s, h1⟩, h2⟩ | ⟨⟨is, h3, h1⟩, h2⟩ <;> rw [h1]
      · exact this
      · exact .inr ⟨this, h2⟩
      · exact .inr ⟨this, h2⟩
      · exact ⟨⟨is, h3, rfl⟩, .inr ⟨this, h2⟩⟩
  bool := ⟨(h.new _ hs.bool.1).resolve_right fun h => h.elim (fun h => h.2 (by decide)) fun h => h.2 (by decide), hs.bool.2⟩

end Noesis.TelosNames
