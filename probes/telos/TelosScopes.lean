import TelosQuantifiers

/-!
# The scopes of a term

`okTerm` accepts the terms that the comparison of the two readers covers: those with constants,
declared symbols, operators, `let` and quantifiers. `Inside` relates what the two know of the names
in such a term, and holds inside `let` and quantifiers too.
-/

namespace Noesis.TelosScopes

set_option autoImplicit false

open Smtm SmtEval Eo
open SmtLib (symbolName)
open SmtLib.Syntax (SortScope SortExpr Expr SortedVar)
open ReaderSyntax
open LogosTheories (Read Item build)
open Telos (Node Op Kind TypeNode)
open Telos.Frontend (unquote sexpText)
open Telos.Frontend.Elab (M Entry canon varName readTerm)
open TelosState TelosNodes TelosTable TelosApply TelosFunctions TelosTyping TelosNames TelosAtoms
open TelosApplications TelosConstants TelosQuantifiers

attribute [local instance] TelosTheories.style

/-! ## The terms that the theorem covers -/

/-- A name that a term binds. -/
def okBind (a : String) : Bool :=
  match symbolName a with
  | none => false
  | some x => okName a && (Telos.Frontend.Elab.literal (key x)).isNone && (look (key x)).isEmpty &&
      !["forall", "exists", "and", "or", "+", "*"].contains (key x)

mutual

/-- Whether two S-expressions are equal. -/
def same : Telos.Sexp → Telos.Sexp → Bool
  | .atom a, .atom b => a == b
  | .expr xs, .expr ys => sames xs ys
  | _, _ => false

def sames : List Telos.Sexp → List Telos.Sexp → Bool
  | [], [] => true
  | x :: xs, y :: ys => same x y && sames xs ys
  | _, _ => false

end

mutual

theorem same_eq : ∀ {x y : Telos.Sexp}, same x y = true → x = y
  | .atom a, .atom b, h => by rw [same, beq_iff_eq] at h; rw [h]
  | .expr xs, .expr ys, h => by rw [same] at h; rw [sames_eq h]
  | .atom _, .expr _, h => by simp [same] at h
  | .expr _, .atom _, h => by simp [same] at h

theorem sames_eq : ∀ {xs ys : List Telos.Sexp}, sames xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    rw [sames, Bool.and_eq_true] at h
    rw [same_eq h.1, sames_eq h.2]
  | [], _ :: _, h => by simp [sames] at h
  | _ :: _, [], h => by simp [sames] at h

end

/-- The text of the sort can only be read as this sort. -/
def clear (s : Sexp) : Bool :=
  match Telos.readSexps (sexpText (conv s)) with
  | .ok xs => sames xs [conv s]
  | .error _ => false

/-- The names in `bound` and those of the variables. No variable has the name of another. -/
def okVars (bound : List String) : List Sexp → Option (List String)
  | [] => some bound
  | .expr [.atom a, s] :: vs =>
    match symbolName a with
    | some x => if okBind a && !bound.contains x && okSort s && clear s then okVars (x :: bound) vs else none
    | none => none
  | _ => none

/-- `(_ bv5 32)` and `(_ char #x41)`. -/
def okConstant : List Sexp → Bool
  | [.atom f, .atom i] =>
    match symbolName f with
    | some x => canon (unquote f) == x && !indexedNames.contains x &&
        !["divisible", "tuple.select", "tuple.update", "is", "update"].contains x && unquote i == i
    | none => false
  | _ => false

def okIndexed (f : String) : Bool :=
  match symbolName f with
  | some x => canon (unquote f) == x && indexedNames.contains x
  | none => false

/-- `(_ is C)` -/
def okTester (f : String) : List Sexp → Bool
  | [.atom c] => symbolName f == some "is" && canon (unquote f) == "is" && (symbolName c).isSome && okName c
  | _ => false

/-- Words that Telos reads in a way of their own at the start of a term. -/
def specials : List String := ["_", "as", "let", "forall", "exists", "lambda", "!"]

mutual

/-- A term that the theorem covers. `bound` has the names of the enclosing quantifiers. -/
def okTerm (bound : List String) : Sexp → Bool
  | .atom a => (symbolName a).isNone || okSymbol a
  | .expr (.atom h :: args) =>
    if h = "let" then okLet bound args
    else if h = "forall" ∨ h = "exists" then okQuantifier bound args
    else if h = "_" then okConstant args
    else !specials.contains (unquote h) && okSymbol h && okTerms bound args
  | .expr (.expr (.atom u :: .atom f :: is) :: args) =>
    u == "_" && (okIndexed f || okTester f is) && okTerms bound args
  | _ => false

def okTerms (bound : List String) : List Sexp → Bool
  | [] => true
  | x :: xs => okTerm bound x && okTerms bound xs

def okLet (bound : List String) : List Sexp → Bool
  | [.expr bs, t] => okBindings bound bs && okTerm bound t
  | _ => false

def okBindings (bound : List String) : List Sexp → Bool
  | [] => true
  | .expr [.atom a, t] :: bs => okBind a && okTerm bound t && okBindings bound bs
  | _ => false

def okQuantifier (bound : List String) : List Sexp → Bool
  | [.expr vs, t] =>
    match okVars bound vs with
    | some bound' => okTerm bound' t
    | none => false
  | _ => false

end

theorem clear_inj {s t : Sexp} (hs : clear s = true) (ht : clear t = true)
    (h : sexpText (conv s) = sexpText (conv t)) : conv s = conv t := by
  unfold clear at hs ht
  rw [h] at hs
  split at ht
  · rename_i xs hx
    rw [hx] at hs
    exact (List.cons.inj ((sames_eq hs).symm.trans (sames_eq ht))).1
  · contradiction

/-! ## Variables -/

variable {E : Env} {scope : SortScope} {sc : LogosTheories.Scope} {l : Telos.Frontend.Elab.Scope}
  {bound : List String}

/-- Telos keeps the variables of quantifiers by their name and the text of their sort. The variable
kept is right for that text now, and after more sorts are declared. -/
def Cached (scope : SortScope) (k : String × String) (n : Node) : Prop :=
  ∃ T, n = .boundVar k.1 T ∧ ∀ scope', Later scope scope' → ∀ x s s' T', clear x = true → okSort x = true →
    k.2 = sexpText (conv x) → SmtLib.Syntax.sort x = some s → Expands scope' s s' →
      LogosTheories.readSort s' = some T' → T.asTy = T'

theorem Cached.later {scope' : SortScope} {k : String × String} {n : Node} (h : Cached scope k n)
    (hl : Later scope scope') : Cached scope' k n :=
  let ⟨T, h1, h2⟩ := h
  ⟨T, h1, fun s' hs => h2 s' (hl.trans hs)⟩

theorem yields_all {α ι : Type} {x : M α} {P : ι → α → Prop} (h0 : Yields E x fun _ => True)
    (h : ∀ i, Yields E x (P i)) : Yields E x (fun a => ∀ i, P i a) := by
  intro s hs
  have h1 := h0 s hs
  split <;> rename_i he <;> rw [he] at h1
  · refine ⟨h1.1, fun i => ?_⟩
    exact ((h i).ok hs he).2
  · exact h1

theorem lit_inj {x y : String} (h : native_string_lit x = native_string_lit y) : x = y := by
  apply String.toList_injective
  refine List.map_injective_iff.mpr ?_ h
  intro c d hcd
  exact Char.ext (UInt32.toNat_inj.mp hcd)

theorem okBind_ok {a : String} (h : okBind a = true) : ∃ x, symbolName a = some x ∧ NameOk a x ∧
    Telos.Frontend.Elab.literal (key x) = none ∧ look (key x) = [] ∧
      key x ∉ ["forall", "exists", "and", "or", "+", "*"] := by
  unfold okBind at h
  split at h
  · contradiction
  · rename_i x hx
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff, Bool.not_eq_true'] at h
    exact ⟨x, hx, okName_ok h.1.1.1 hx, h.1.1.2, h.1.2, by simpa using h.2⟩

/-- The scopes of a term, with what quantifiers need. -/
structure Inside (E : Env) (scope : SortScope) (sc : LogosTheories.Scope) (l : Telos.Frontend.Elab.Scope)
    (bound : List String) : Prop extends InScope E scope sc l bound where
  cached : ∀ k n, E.bvars k n ↔ Cached scope k n
  words : ∀ w ∈ ["forall", "exists"], meanings E l w = []

/-- What a scope means does not depend on what Telos keeps for `let` and definitions. -/
theorem Inside.congr {l' : Telos.Frontend.Elab.Scope} (h : Inside E scope sc l bound) (h1 : l'.bindings = l.bindings)
    (h2 : l'.binders = l.binders) : Inside E scope sc l' bound := by
  have hm : ∀ k, meanings E l' k = meanings E l k := fun k => by unfold meanings; rw [h1]
  exact {
    sorts := h.sorts
    items := fun x hx => by rw [hm]; exact h.items x hx
    names := fun k hk => h.names k (by rwa [hm] at hk)
    operators := h.operators
    testers := h.testers
    terms := fun k e he => h.terms k e (by rwa [h1] at he)
    binders := fun v hv => h.binders v (by rwa [h2] at hv)
    vars := h.vars
    cached := h.cached
    words := fun w hw => by rw [hm]; exact h.words w hw }

theorem meanings_insert (k k' : String) (e : Entry) :
    meanings E (l.insert k e) k' = if k = k' then [e] else meanings E l k' := by
  unfold meanings Telos.Frontend.Elab.Scope.insert
  dsimp only
  rw [find_insert]
  by_cases h : k = k'
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- The name of a tester is not a name. -/
theorem testerName_ne {x y : String} (hx : Name x) : SmtLib.testerName y ≠ x := by
  rintro rfl
  exact hx (by simp [SmtLib.testerName])

/-- Bring a name into scope for both. -/
theorem Inside.insert {a x : String} {i : Item} {n : Node} {sc' : LogosTheories.Scope} (h : Inside E scope sc l bound)
    (ha : NameOk a x) (hl : Telos.Frontend.Elab.literal (key x) = none) (ho : look (key x) = [])
    (hw : key x ∉ ["forall", "exists", "and", "or", "+", "*"]) (hi : Stands [.term n] (some i))
    (hs : sc'.items = (x, i) :: sc.items) (hv : ∀ v ∈ sc'.binders, ∃ x ∈ bound, v.1 = native_string_lit x) :
    Inside E scope sc' (l.insert (key x) (.term n)) bound where
  sorts := h.sorts
  items y hy := by
    rw [meanings_insert, hs, List.lookup_cons]
    by_cases hxy : y = x
    · subst hxy
      rw [ite_eq_left rfl, beq_self_eq_true]
      exact hi
    · rw [ite_eq_right fun hk => hxy (key_inj ha.name hy hk).symm, beq_eq_false_iff_ne.mpr hxy]
      exact h.items y hy
  names k hk := by
    rw [meanings_insert] at hk
    split at hk
    · rename_i hx; rw [← hx, hl]; rfl
    · exact h.names k hk
  operators y hy' hy := by
    rw [hs, List.lookup_cons] at hy
    by_cases hxy : y = x
    · subst hxy; exact ho
    · rw [beq_eq_false_iff_ne.mpr hxy] at hy
      exact h.operators y hy' hy
  testers y hy j hj := by
    rw [hs, List.lookup_cons, beq_eq_false_iff_ne.mpr (testerName_ne ha.name)] at hj
    exact h.testers y hy j hj
  terms k e he := by
    unfold Telos.Frontend.Elab.Scope.insert at he
    dsimp only at he
    rw [find_insert] at he
    split at he
    · obtain rfl := Option.some.inj he; rfl
    · exact h.terms k e he
  binders := h.binders
  vars := hv
  cached := h.cached
  words w hw' := by
    rw [meanings_insert, ite_eq_right]
    · exact h.words w hw'
    · rintro rfl
      exact hw (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw' ⊢; tauto)

theorem Inside.letE {a x : String} {n : Node} {r : Read} (h : Inside E scope sc l bound) (ha : NameOk a x)
    (hl : Telos.Frontend.Elab.literal (key x) = none) (ho : look (key x) = [])
    (hw : key x ∉ ["forall", "exists", "and", "or", "+", "*"]) (hn : Shows n r) (fs : List LogosTheories.Variable) :
    Inside E scope { sc with items := (x, .term r) :: sc.items, replaced := fs } (l.insertLet (key x) n) bound := by
  refine (h.insert ha hl ho hw (i := .term r) (n := n) (sc' :=
    { sc with items := (x, .term r) :: sc.items, replaced := fs }) (.inl ⟨n, rfl, hn⟩) rfl h.vars).congr ?_ ?_ <;>
  · unfold Telos.Frontend.Elab.Scope.insertLet
    dsimp only
    split <;> rfl

theorem var_shows {x : String} {T : TypeNode} (fs : List LogosTheories.Variable) :
    Shows (.boundVar x T) ⟨.Var (native_string_lit x) T.asTy, T.asTy, fs, 1⟩ := by
  intro U hU
  have hv : T.valid = true ∧ U = T := by
    rw [Node.checkedType, Node.checkType.eq_def] at hU
    dsimp only at hU
    split at hU
    · exact ⟨‹_›, (Option.some.inj hU).symm⟩
    · contradiction
  obtain ⟨hv, rfl⟩ := hv
  refine ⟨⟨?_, by simp⟩, rfl⟩
  rw [Node.toSmt, Node.toEo]
  change SmtTerm.Var _ (__eo_to_smt_type U.toEo) = _
  rw [(toEo_valid hv).2]

theorem Inside.bind {a x : String} {T : TypeNode} {v : native_String} {sc' : LogosTheories.Scope}
    (h : Inside E scope sc l bound) (ha : NameOk a x)
    (hl : Telos.Frontend.Elab.literal (key x) = none) (ho : look (key x) = [])
    (hw : key x ∉ ["forall", "exists", "and", "or", "+", "*"]) (hx : x ∉ bound)
    (hb : sc.bind x T.asTy = some (v, sc')) : v = native_string_lit x ∧
      Inside E scope sc' { l.insert (key x) (.term (.boundVar x T)) with
        binders := l.binders.insert ⟨.boundVar x T⟩ } (x :: bound) := by
  have hf : sc.variableFor x T.asTy = (native_string_lit x, T.asTy) := by
    unfold LogosTheories.Scope.variableFor
    rw [ite_eq_right (by decide)]
    have : sc.binders.contains (native_string_lit x, T.asTy) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      obtain ⟨y, hy, he⟩ := h.vars _ (by simpa using hc)
      exact hx (lit_inj he ▸ hy)
    dsimp only
    rw [this, Bool.false_and, ite_eq_right (by simp)]
  unfold LogosTheories.Scope.bind at hb
  rw [hf] at hb
  dsimp only at hb
  split at hb <;> try contradiction
  obtain ⟨rfl, hsc⟩ := Prod.mk.inj (Option.some.inj hb)
  refine ⟨rfl, ?_⟩
  have h1 : Inside E scope sc l (x :: bound) := { h with
    binders := fun v hv => let ⟨y, hy, h⟩ := h.binders v hv; ⟨y, List.mem_cons_of_mem _ hy, h⟩
    vars := fun v hv => let ⟨y, hy, h⟩ := h.vars v hv; ⟨y, List.mem_cons_of_mem _ hy, h⟩ }
  have hst : Stands [.term (.boundVar x T)] (some (.value ⟨.Var (native_string_lit x) T.asTy, T.asTy,
      [(native_string_lit x, T.asTy)], 1⟩)) :=
    ⟨.boundVar x T, rfl, ⟨x, T, .inr rfl⟩, var_shows _⟩
  have hvs : ∀ v ∈ (native_string_lit x, T.asTy) :: sc.binders, ∃ y ∈ x :: bound, v.1 = native_string_lit y := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨x, by simp, rfl⟩
    · exact h1.vars v hv
  have h2 := h1.insert (sc' := sc') ha hl ho hw hst (by rw [← hsc]) (by rw [← hsc]; exact hvs)
  exact { h2 with
    binders := fun v hv => by
      rcases Std.HashSet.mem_insert.mp (Std.HashSet.contains_iff_mem.mp hv) with hv | hv
      · exact ⟨x, by simp, T, (eq_of_beq hv).symm⟩
      · exact h1.binders v (Std.HashSet.contains_iff_mem.mpr hv) }

end Noesis.TelosScopes
