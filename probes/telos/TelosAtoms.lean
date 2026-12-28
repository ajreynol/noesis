import TelosDatatypes
import TelosNames
import TelosClashes

/-!
# The atoms that Telos reads

An atom of a term is a constant, a name that the text declares or binds, or an operator without
arguments. Telos reads each as Noesis does.
-/

namespace Noesis.TelosAtoms

set_option autoImplicit false

open Smtm SmtEval
open SmtLib (symbolName numeralValue literalValue)
open SmtLib.Syntax (SortScope)
open ReaderSyntax
open LogosTheories (Read Item build)
open Telos (Node Op Kind TypeNode)
open Telos.Frontend (unquote)
open Telos.Frontend.Elab (M Entry canon opTable)
attribute [local irreducible] opTable

open TelosState TelosNodes TelosTable TelosApply TelosFunctions TelosTyping TelosClashes TelosDatatypes TelosNames TelosLiterals
open TelosTables (Keeps)

attribute [local instance] TelosTheories.style

/-! ## Constants are not names -/

theorem constant_head {a : String} (h : (numeralValue a).isSome ∨ (literalValue a).isSome) :
    ∃ c cs, a.toList = c :: cs ∧ (c.isDigit = true ∨ c = '"' ∨ c = '#') := by
  rcases h with h | h
  · obtain ⟨n, h⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨c, cs, hl, hd, -⟩ := numeral_digits h
    exact ⟨c, cs, hl, .inl (hd c (by simp))⟩
  · unfold literalValue at h
    split at h
    · rename_i hl; exact ⟨_, _, hl, by simp⟩
    · rename_i hl; exact ⟨_, _, hl, by simp⟩
    · rename_i hl; exact ⟨_, _, hl, by simp⟩
    · dsimp only at h
      split at h
      · split at h
        · rename_i hc
          obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hc.1
          obtain ⟨c, cs, hl, hd, -⟩ := numeral_digits hn
          rw [String.toList_ofList] at hl
          cases ha : a.toList with
          | nil => rw [ha] at hl; simp at hl
          | cons b bs =>
            rw [ha, List.takeWhile_cons] at hl
            split at hl
            · exact ⟨b, bs, rfl, .inl ‹_›⟩
            · contradiction
        · contradiction
      · contradiction

theorem decls_names : (Telos.Frontend.SmtOps.decls.toList.all fun d =>
    d.name.toList.head?.all fun c => !(c.isDigit || c == '"' || c == '#')) = true := by
  decide +kernel

theorem look_constant {a : String} (h : (numeralValue a).isSome ∨ (literalValue a).isSome) : look a = [] := by
  obtain ⟨c, cs, hl, hc⟩ := constant_head h
  rw [look, List.filter_eq_nil_iff]
  intro d hd he
  have := List.all_eq_true.mp decls_names d hd
  rw [eq_of_beq he, hl] at this
  rcases hc with hc | rfl | rfl <;> simp_all

theorem constant_plain {a : String} (h : (numeralValue a).isSome ∨ (literalValue a).isSome) :
    unquote a = a ∧ canon a = a := by
  obtain ⟨c, cs, hl, hc⟩ := constant_head h
  have h1 : a.toList.head? ≠ some '|' := by
    rw [hl]
    rintro h
    obtain rfl := Option.some.inj h
    rcases hc with hc | hc | hc <;> exact absurd hc (by decide)
  refine ⟨unquote_plain h1, canon_plain h1 ?_⟩
  rintro rfl
  obtain ⟨rfl, -⟩ := List.cons.inj hl
  rcases hc with hc | hc | hc <;> exact absurd hc (by decide)

/-! ## Scopes -/

variable {W : Whole}

/-- What Telos has for the canonical name `k`. -/
def meanings (E : Env W) (l : Telos.Frontend.Elab.Scope) (k : String) : List Entry :=
  match l.bindings.find? k with
  | some e => [e]
  | none => entries E.globals E.commands k

/-- What Telos keeps for a constructor or a selector, and how it applies it. -/
inductive Part : Entry → Kind → Telos.Const → Prop
  | constructor (T : TypeNode) (i : Nat) :
      Part (.cons T i (.const (.dtCons T i))) .APPLY_CONSTRUCTOR (.dtCons T i)
  | selector (T : TypeNode) (i j : Nat) :
      Part (.sel T i j (.const (.dtSel T i j))) .APPLY_SELECTOR (.dtSel T i j)

/-- Applied to what stands for `n` arguments, the constructor or selector stands for what `f` gives. -/
def Runs (k : Kind) (c : Telos.Const) (n : Nat) (f : List LogosTheories.Variable → List Read → Option Read) : Prop :=
  ∀ {vs cs rs r}, rs.length = n → List.Forall₂ Shows cs rs → f vs rs = some r → Shows (part k c cs) r

/-- An entry for a constructor or a selector, of a datatype or of all the instances of one with parameters. -/
def isPart : Entry → Bool
  | .cons .. | .sel .. | .pcons .. | .psel .. => true
  | _ => false

/-- An entry for a selector. -/
def isSelector : Entry → Bool
  | .sel .. | .psel .. => true
  | _ => false

theorem sort_part {e : Entry} (h : e.isSort = true) : isPart e = false := by
  cases e <;> first | rfl | contradiction

theorem selector_part {e : Entry} (h : isSelector e = true) : isPart e = true := by
  cases e <;> first | rfl | contradiction

/-- If Telos applies `e` to what stands for `n` arguments, then it gets what stands for what `f` gives. -/
def Acts (W : Whole) (e : Entry) (n : Nat) (f : List LogosTheories.Variable → List Read → Option Read) : Prop :=
  ∀ (E : Env W) (name : String) {vs cs rs r}, rs.length = n → List.Forall₂ Shows cs rs → f vs rs = some r →
    Yields E (Telos.Frontend.Elab.applyEntry name e cs.toArray) (Shows · r)

/-- What Telos makes of the declaration `e` of `C` for the tester `(_ is C)`. -/
def testEntry (args : Array Node) : Entry → M (Option Node)
  | .cons _ _ op => some <$> Telos.Frontend.Elab.mkApp (.node .APPLY_TESTER op) args
  | .pcons t k i => do
    let T ← Telos.Frontend.Elab.instanceOfArg t k args[0]!
    some <$> Telos.Frontend.Elab.mkApp (.node .APPLY_TESTER (← Telos.Frontend.Elab.instOp T i none)) args
  | _ => pure none

/-- What Telos makes of the declaration `e` of `s` for `(_ update s)`. -/
def updateEntry (args : Array Node) : Entry → M (Option Node)
  | .sel _ _ _ op => some <$> Telos.Frontend.Elab.mkApp (.node .APPLY_UPDATER op) args
  | .psel t k i j => do
    let T ← Telos.Frontend.Elab.instanceOfArg t k args[0]!
    some <$> Telos.Frontend.Elab.mkApp (.node .APPLY_UPDATER (← Telos.Frontend.Elab.instOp T i (some j))) args
  | _ => pure none

/-- What has the name of a declared symbol as an index: `(_ is C)` for a constructor and `(_ update s)` for a
selector. -/
inductive Use
  | tester
  | updater

def Use.word : Use → String
  | .tester => "is"
  | .updater => "update"

def Use.arity : Use → Nat
  | .tester => 1
  | .updater => 2

/-- The name that Noesis has for it. -/
def Use.name : Use → String → String
  | .tester => SmtLib.testerName
  | .updater => SmtLib.updaterName

theorem use_ne {u : Use} {x y : String} (hx : Name x) : u.name y ≠ x := by
  cases u
  · exact testerName_ne hx
  · exact (name_updater hx).symm

theorem use_ascribed {u : Use} {x y z : String} (h : u.name x = SmtLib.ascribedName y z) : False := by
  cases u
  · exact tester_ascribed h
  · exact ascribed_updater h.symm

/-- What Telos makes of the declaration `e` of the index. -/
def Use.entry (args : Array Node) : Use → Entry → M (Option Node)
  | .tester => testEntry args
  | .updater => updateEntry args

/-! ### Definitions with parameters

Telos keeps the text of the body, and reads it where the function is applied: after the commands
before the definition, and with the variables of the enclosing quantifiers still bound. -/

/-- The scope of the body of a definition that is applied to `ns` in the scope `l`. -/
def bodyScope (ps : List (String × Bool)) (l : Telos.Frontend.Elab.Scope) (ns : List Node) : Telos.Frontend.Elab.Scope :=
  (ps.zip ns).foldl (fun m p => m.insertArg p.1.1 p.2) { binders := l.binders, quantifier := l.quantifier }

/-- What Telos does for a definition that is applied to `ns`, which have the sorts of the parameters. -/
def expansion (u : Nat) (ps : List (String × Bool)) (re : Bool) (b : Telos.Sexp) (l : Telos.Frontend.Elab.Scope)
    (ns : List Node) : M Node := do
  let n ← Telos.Frontend.Elab.readTerm u (bodyScope ps l ns) b
  if re then Telos.Frontend.toReal Telos.Frontend.Elab.intern n else pure n

/-- The arguments, with those that must be reals as reals. -/
def castParams (ps : List (String × Bool)) (ns : List Node) : List Node :=
  (ns.zip ps).map fun p => if p.2.2 then realNode p.1 else p.1

/-- The tables have the same about the first `u` commands. -/
structure Same (u : Nat) (E E' : Env W) : Prop where
  real : E'.real = E.real
  entries : ∀ v ≤ u, ∀ k, entries E'.globals v k = entries E.globals v k
  bvars : ∀ v ≤ u, ∀ x s n, E'.bvars (x, s, v) n ↔ E.bvars (x, s, v) n
  expansions : ∀ v < u, ∀ ns n, E'.expansions v ns n ↔ E.expansions v ns n

theorem Same.refl (u : Nat) (E : Env W) : Same u E E := ⟨rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => .rfl, fun _ _ _ _ => .rfl⟩

theorem Same.trans {u : Nat} {E E' E'' : Env W} (h : Same u E E') (h' : Same u E' E'') : Same u E E'' where
  real := h'.real.trans h.real
  entries v hv k := (h'.entries v hv k).trans (h.entries v hv k)
  bvars v hv x s n := (h'.bvars v hv x s n).trans (h.bvars v hv x s n)
  expansions v hv ns n := (h'.expansions v hv ns n).trans (h.expansions v hv ns n)

theorem Same.less {u v : Nat} {E E' : Env W} (h : Same u E E') (hv : v ≤ u) : Same v E E' where
  real := h.real
  entries w hw := h.entries w (hw.trans hv)
  bvars w hw := h.bvars w (hw.trans hv)
  expansions w hw := h.expansions w (Nat.lt_of_lt_of_le hw hv)

/-- No variable of `vs` has a name in `names`. -/
def Apart (names : List String) (vs : List LogosTheories.Variable) : Prop :=
  ∃ bound : List String, (∀ x ∈ bound, x ∉ names) ∧ ∀ v ∈ vs, ∃ x ∈ bound, v.1 = native_string_lit x

/-- The same for the variables that Telos has in scope. -/
def ApartKeys (names : List String) (vs : Std.HashSet Telos.Key) : Prop :=
  ∃ bound : List String, (∀ x ∈ bound, x ∉ names) ∧ ∀ v, vs.contains v = true → ∃ x ∈ bound, ∃ T, v = ⟨.boundVar x T⟩

/-- The definition of a function with parameters is the same for both. `f` is what Noesis has for it,
and `names` has the names of the variables that its body binds. -/
structure Macro (E : Env W) (u : Nat) (ps : List (String × Bool)) (re : Bool) (b : Telos.Sexp) (k : Nat)
    (f : List LogosTheories.Variable → List Read → Option Read) (names : List String) : Prop where
  before : u < E.commands
  length : ps.length = k
  /-- `g` takes arguments of the sorts of the parameters. -/
  reads : ∃ g : List LogosTheories.Variable → List Read → Option Read,
    (∀ vs rs r, f vs rs = some r → ∃ rs', g vs rs' = some r ∧
      ∀ ns, List.Forall₂ Shows ns rs → List.Forall₂ Shows (castParams ps ns) rs') ∧
    (∀ ks n, E.expansions u ks n ↔ ∀ ns vs rs r, ks = (ns.map Telos.Key.mk).toArray → Apart names vs →
      List.Forall₂ Shows ns rs → g vs rs = some r → Shows n r) ∧
    ∀ E', Same u E E' → ∀ l ns vs rs r, ApartKeys names l.binders → Apart names vs → List.Forall₂ Shows ns rs →
      g vs rs = some r → Yields E' (expansion u ps re b l ns) (Shows · r)

/-- What later commands bring does not change a definition. -/
theorem Macro.later {E E' : Env W} {u : Nat} {ps : List (String × Bool)} {re : Bool} {b : Telos.Sexp} {k : Nat}
    {f : List LogosTheories.Variable → List Read → Option Read} {names : List String} (h : Macro E u ps re b k f names)
    (hs : Same E.commands E E') (hc : E.commands ≤ E'.commands) : Macro E' u ps re b k f names where
  before := Nat.lt_of_lt_of_le h.before hc
  length := h.length
  reads := by
    obtain ⟨g, h1, h2, h3⟩ := h.reads
    exact ⟨g, h1, fun ks n => (hs.expansions u h.before ks n).trans (h2 ks n), fun E'' h' =>
      h3 E'' ((hs.less (Nat.le_of_lt h.before)).trans h')⟩

/-- Telos and Noesis have the same for a name. Telos may also have a sort of that name. -/
def Stands (W : Whole) (es : List Entry) : Option Item → Prop
  | none => ∀ e ∈ es, e.isSort = true
  | some (.value r) => ∃ n, es = [.term n] ∧ (Symbol n ∨ ∀ A B, r.sort ≠ .FunType A B) ∧ Shows n r
  | some (.term r) => ∃ n, es = [.term n] ∧ Shows n r
  | some (.function n f) => (∃ e, es = [e] ∧ isSelector e = true ∧ Acts W e n f) ∨ ∃ u ps re b, es = [.macro u ps re b]
  | some (.constructor v n f) => ∃ e, es = [e] ∧ isPart e = true ∧ Acts W e n f ∧ ∀ r, v = some r →
      ∀ (E : Env W) name, Yields E (Telos.Frontend.Elab.applyEntry name e #[]) (Shows · r)

/-- Applied to at least `k` arguments that have types and that Noesis's `i` takes, `e` is a node with a type. -/
def Ready (W : Whole) (k : Nat) (e : Entry) (i : Item) : Prop :=
  ∀ (E : Env W) (name : String) {vs cs rs r}, rs ≠ [] → k ≤ cs.length → List.Forall₂ Shows cs rs → (∀ c ∈ cs, Typed c) →
    i.applyTo vs rs = some r → Yields E (Telos.Frontend.Elab.applyEntry name e cs.toArray) (Telos.Frontend.Elab.isReading · = true)

/-- `e` is what Telos has for `x`, and `i` what Noesis has. They can have the name of an operator: where that has a
reading with a type, so has `e`. In a text with datatypes `(is C x)` is a tester, so there `is` takes one argument. -/
def Clash (W : Whole) (x : String) (e : Entry) (i : Item) : Prop :=
  ∃ k, clashes (key x) k = true ∧ Ready W k e i ∧
    (key x = "is" → W.flat = true ∨ ∀ vs rs r, i.applyTo vs rs = some r → rs.length ≤ 1)

theorem ready_function {k : Nat} {y : String} {F : TypeNode} {r : Read} (hF : Takes k F) (hv : F.valid = true)
    (h : Shows (.var y F) r) : Ready W k (.term (.var y F)) (.value r) := by
  intro E name vs cs rs r' hn hk hcs ht hr
  have hne : cs ≠ [] := by
    rintro rfl
    cases hcs
    exact hn rfl
  unfold Telos.Frontend.Elab.applyEntry
  dsimp only
  exact yields_ite (fun h => absurd (by simpa using h) hne) fun _ => (yields_mkApp _ _).mono fun _ hm =>
    hm ▸ declared_reading hF hv h hcs ht hr hne hk

/-- `(_ is C)` is the tester of the constructor that Telos has for `C`, and `(_ update s)` the updater of the selector
that it has for `s`. -/
def Serves (W : Whole) (u : Use) (es : List Entry) (i : Item) : Prop :=
  ∃ e f, es = [e] ∧ i = .function u.arity f ∧ ∀ (E : Env W) {vs cs rs r}, rs.length = u.arity → List.Forall₂ Shows cs rs →
    f vs rs = some r → Yields E (u.entry cs.toArray e) fun o => ∃ n, o = some n ∧ Shows n r

/-- The operator `op` of a constructor, applied to what stands for some arguments, stands for what Noesis's `i`
gives for them. -/
def Constructs (op : Node) (i : Item) : Prop :=
  ∀ vs cs rs r, List.Forall₂ Shows cs rs → i.applyTo vs rs = some r → Shows (.app (.node .APPLY_CONSTRUCTOR op) cs.toArray) r

theorem constructs_build {op : Node} {g : SmtLib.DatatypeOp → LogosTheories.Builder} {n j : Nat}
    (h : ∀ {cs rs k r}, List.Forall₂ Shows cs rs → build (g (.constructor j)) rs k = some r →
      Shows (.app (.node .APPLY_CONSTRUCTOR op) cs.toArray) r) : Constructs op (LogosTheories.constructorItem g n j) := by
  intro vs cs rs r hcs hr
  unfold LogosTheories.constructorItem at hr
  split at hr
  · rename_i r' h1
    split at h1 <;> try contradiction
    cases rs with
    | nil => exact h hcs (h1.trans hr)
    | cons => contradiction
  · simp only [LogosTheories.operatorItem, LogosTheories.Item.applyTo] at hr
    split at hr <;> try contradiction
    exact h hcs hr

theorem constructs_item {s : String} {d : Telos.DtDecl} (n j : Nat) : Constructs (.const (.dtCons (.datatype s d) j))
    (LogosTheories.constructorItem (LogosTheories.datatypeTerm (TypeNode.datatype s d).asTy) n j) :=
  constructs_build fun hcs hr => constructor_shows hcs hr

/-- Noesis's `i` is the constructor that Telos has for `(as C S)`, where `S` is the datatype or the instance with
the name `y`. -/
def Ascribes (W : Whole) (y : String) (es : List Entry) (i : Item) : Prop :=
  ∃ e, es = [e] ∧ ∀ (E : Env W) T block, LogosTheories.readSort (.datatype y block) = some T.asTy → match e with
    | .cons T' _ op => T' = T → Constructs op i
    | .pcons _ _ j => Yields E (Telos.Frontend.Elab.instOp T j none) (Constructs · i)
    | _ => True

/-- The names that a quantifier may not bind. -/
structure Bound where
  /-- Those that the definitions of the text bind. -/
  fixed : List String
  /-- Those of the enclosing quantifiers. -/
  vars : List String := []
  /-- Whether a quantifier may bind the name of an enclosing one. That is so where no name stands for
  a term, which could have that variable. -/
  again : Bool := false

instance : Coe (List String) Bound := ⟨fun names => { fixed := names }⟩

/-- Those outside of any quantifier, where the definitions of the text bind the names `taken`. -/
def outer (taken : List String) : Bound := { fixed := taken, again := true }

def Bound.all (b : Bound) : List String := b.vars ++ b.fixed

def Bound.allows (b : Bound) (x : String) : Bool := !b.fixed.contains x && (b.again || !b.vars.contains x)

/-- The names inside a quantifier of `x`. -/
def Bound.bind (b : Bound) (x : String) : Bound := { b with vars := x :: b.vars }

/-- The names inside a `let`. -/
def Bound.close (b : Bound) : Bound := { b with again := false }

/-- The scopes that the two read a term in. `bound` has the names that the enclosing quantifiers
bind. -/
structure InScope (E : Env W) (scope : SortScope) (sc : LogosTheories.Scope) (l : Telos.Frontend.Elab.Scope)
    (bound : Bound) : Prop where
  sorts : SortsAgree W (sortOf E) scope
  items : ∀ x, Name x → Stands W (meanings E l (key x)) (sc.items.lookup x)
  names : ∀ k, meanings E l k ≠ [] → (Telos.Frontend.Elab.literal k).isNone
  operators : ∀ x, Name x → ∀ i, sc.items.lookup x = some i →
    look (key x) = [] ∨ ∃ e, meanings E l (key x) = [e] ∧ Clash W x e i
  parts : W.flat = true → ∀ k, ∀ e ∈ entries E.globals E.commands k, isPart e = false
  uses : ∀ u x, Name x → ∀ i, sc.items.lookup (Use.name u x) = some i →
    Serves W u (entries E.globals E.commands (key x)) i
  ascribed : ∀ x, Name x → ∀ y i, sc.items.lookup (SmtLib.ascribedName x y) = some i →
    Ascribes W y (entries E.globals E.commands (key x)) i
  /-- The sorts of the declared datatypes have a meaning. -/
  readable : ∀ x s, scope.lookup x = some (.defined [] s) → ∃ T, LogosTheories.readSort s = some T
  terms : Terms l
  binders : ∀ v, l.binders.contains v = true → ∃ x ∈ bound.all, ∃ T, v = ⟨.boundVar x T⟩
  vars : ∀ v ∈ sc.binders, ∃ x ∈ bound.all, v.1 = native_string_lit x
  again : bound.again = true → l.args = [] ∧ l.lets = [] ∧ sc.replaced = []
  macros : ∀ x, Name x → ∀ u ps re b, meanings E l (key x) = [.macro u ps re b] → ∃ k f names,
    sc.items.lookup x = some (.function k f) ∧ Macro E u ps re b k f names ∧ (∀ y ∈ names, y ∈ bound.fixed) ∧
      Apart names sc.binders ∧ ApartKeys names l.binders

variable {E : Env W} {scope : SortScope} {sc : LogosTheories.Scope} {l : Telos.Frontend.Elab.Scope}
  {bound : Bound}

theorem yields_lookup (a : String) :
    Yields E (Telos.Frontend.Elab.lookup E.commands l a) (· = meanings E l (canon a)) := by
  unfold Telos.Frontend.Elab.lookup meanings
  dsimp only
  cases l.bindings.find? (canon a) with
  | some e => exact yields_pure rfl
  | none => exact yields_globalEntries _

theorem yields_fail {α β : Type} {e : String} {f : α → M β} {P : β → Prop} :
    Yields E (throw e >>= f) P :=
  fun _ hs _ => hs

/-- The entries that can be terms, as a list of terms. -/
theorem yields_filterMapM {α β : Type} {f : α → M (Option β)} {P : β → Prop} : ∀ {xs : List α},
    (∀ x ∈ xs, Yields E (f x) (fun o => ∀ b, o = some b → P b)) → (hk : ∀ x, Keeps (f x) := by keeps) →
      Yields E (xs.filterMapM f) (fun ys => ∀ y ∈ ys, P y)
  | [], _, _ => by rw [List.filterMapM_nil]; exact yields_pure (by simp)
  | x :: xs, h, hk => by
    rw [List.filterMapM_cons]
    refine (h x (by simp)).bind (fun o ho => ?_) fun _ => by keeps [hk _]
    have ih := yields_filterMapM (xs := xs) (fun y hy => h y (by simp [hy])) hk
    cases o with
    | none => exact ih
    | some b =>
      exact ih.bind fun ys hys => yields_pure fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ho _ rfl
        · exact hys y hy

theorem filterMapM_none {α β : Type} {f : α → M (Option β)} : ∀ {xs : List α},
    (∀ x ∈ xs, f x = pure none) → xs.filterMapM f = pure []
  | [], _ => List.filterMapM_nil
  | x :: xs, h => by
    rw [List.filterMapM_cons, h x (by simp), pure_bind]
    exact filterMapM_none fun y hy => h y (by simp [hy])

theorem yields_filterOne {α β : Type} {f : α → M (Option β)} {x : α} {P : β → Prop}
    (h : Yields E (f x) fun o => ∃ b, o = some b ∧ P b) : Yields E ([x].filterMapM f) fun ys => ∃ b, ys = [b] ∧ P b := by
  rw [List.filterMapM_cons, List.filterMapM_nil]
  refine h.bind fun o ho => ?_
  obtain ⟨b, rfl, hb⟩ := ho
  exact yields_pure ⟨b, rfl, hb⟩

/-- Telos applies a constructor or a selector to its arguments, and casts none. -/
theorem yields_part {e : Entry} {k : Kind} {c : Telos.Const} (h : Part e k c) (name : String) (cs : List Node)
    (cast : Bool) : Yields E (Telos.Frontend.Elab.applyEntry name e cs.toArray cast) (· = part k c cs) := by
  cases h with
  | constructor => exact yields_mkApp _ _
  | selector =>
    unfold Telos.Frontend.Elab.applyEntry
    dsimp only
    exact yields_ite (fun _ => yields_fail) fun _ => yields_mkApp _ _

theorem Part.isPart {e : Entry} {k : Kind} {c : Telos.Const} (h : Part e k c) : isPart e = true := by cases h <;> rfl

theorem Part.acts {e : Entry} {k : Kind} {c : Telos.Const} {n : Nat}
    {f : List LogosTheories.Variable → List Read → Option Read} (h : Part e k c) (hr : Runs k c n f) : Acts W e n f :=
  fun _ name _ cs _ _ h1 h2 h3 => (yields_part h name cs true).mono fun _ hm => hm ▸ hr h1 h2 h3

/-- An operator that takes arguments has no reading without them. -/
theorem yields_noAtom {name x : String} {k : Nat} (h : clashes x k = true) :
    Yields E (match opTable[x]? with
      | some ds =>
        let ds := ds.filter (·.indexArity == 0)
        match ds.find? (fun d => d.arity == Telos.Frontend.SmtOps.Arity.exact 0) <|> ds[0]? with
        | some d => some <$> Telos.Frontend.Elab.opApp E.commands name d #[] (pure []) #[]
        | none => pure none
      | none => pure none) (· = none) := by
  rcases clashes_ok h with rfl | ⟨⟨g, hg⟩, h1, -⟩
  · rw [opTable_look, look_is]
    exact yields_pure rfl
  · refine (yields_opAtom E.commands name x (builder_plain hg)).mono fun o ho => ?_
    cases o with
    | none => rfl
    | some n =>
      have := ho n rfl
      rw [opNode_least h1 (by simp)] at this
      contradiction

theorem yields_atom_some {a : String} {e : Entry} {P : Node → Prop} (h : meanings E l (canon a) = [e])
    (he : (∃ n, e = .term n ∧ P n) ∨ isPart e = true ∧ Yields E (Telos.Frontend.Elab.applyEntry a e #[]) P)
    (ho : look (canon a) = [] ∨ ∃ k, clashes (canon a) k = true) :
    Yields E (Telos.Frontend.Elab.atom E.commands l a) P := by
  unfold Telos.Frontend.Elab.atom
  refine (yields_lookup a).bind fun es hes => ?_
  rw [hes, h]
  dsimp only [List.head?_cons]
  split
  · rename_i hm
    obtain rfl := Option.some.inj hm
    rcases he with ⟨n, he, -⟩ | ⟨he, -⟩ <;> contradiction
  refine Yields.bind (P := fun ns => ∃ n, ns = [n] ∧ P n) (yields_filterOne ?_) fun bound hb => ?_
  · rcases he with ⟨n, rfl, hn⟩ | ⟨he, h1⟩
    · exact yields_pure ⟨n, rfl, hn⟩
    · cases e <;> first | contradiction | exact Yields.map (h1.mono fun m hm => ⟨m, rfl, hm⟩)
  obtain ⟨n, rfl, hn⟩ := hb
  refine yields_ite (fun _ => yields_fail) fun _ => ?_
  refine Yields.bind (P := (· = none)) ?_ fun op hop => ?_
  · refine Yields.tryCatch ?_ fun e => yields_pure rfl
    rcases ho with ho | ⟨k, hk⟩
    · rw [opTable_look, ho]
      exact yields_pure rfl
    · exact yields_noAtom hk
  · rw [hop]
    exact yields_pure hn

theorem yields_atom_none {a x : String} (h : ∀ e ∈ meanings E l (canon a), e.isSort = true) (hx : canon a = x)
    (hp : ∀ d ∈ look x, isPlain d = true) :
    Yields E (Telos.Frontend.Elab.atom E.commands l a) (fun n => opNode x [] = some n ∨
      ∃ m, Telos.Frontend.Elab.literal a = some m ∧ n = if E.real then realNode m else m) := by
  unfold Telos.Frontend.Elab.atom
  refine (yields_lookup a).bind fun es hes => ?_
  rw [← hes] at h
  rw [filterMapM_none (xs := es)]
  · dsimp only
    split
    · exact yields_fail
    · refine (yields_pure (P := (· = [])) rfl).bind fun bound hb => ?_
      subst hb
      refine yields_ite (fun _ => yields_fail) fun _ => ?_
      refine Yields.bind (P := fun o => ∀ n, o = some n → opNode x [] = some n) ?_ fun op hop => ?_
      · refine Yields.tryCatch ?_ fun e => ?_
        · have := yields_opAtom (E := E) E.commands a x hp
          rw [hx]
          generalize opTable[x]? = o at this ⊢
          exact this
        · exact yields_throw
      · cases op with
        | some n => exact yields_pure (.inl (hop n rfl))
        | none =>
          dsimp only [Option.toList_none, List.append_nil]
          change Yields E (match Telos.Frontend.Elab.literal a with | some n => _ | _ => _) _
          split
          · rename_i m hm
            refine Yields.bind (yields_get (P := fun s => s.realNumerals = E.real) fun s hs => hs.real) fun s hs => ?_
            rw [hs]
            refine yields_ite (fun hr => (yields_toReal m).mono fun n hn => ?_) fun hr =>
              (yields_intern m).mono fun n hn => ?_
            · exact .inr ⟨m, hm, by rw [hn, ite_eq_left hr]⟩
            · exact .inr ⟨m, hm, by rw [hn, ite_eq_right hr]⟩
          · exact yields_throw
  · intro e he
    have := h e he
    cases e <;> first | rfl | contradiction

/-! ## Atoms -/

/-- A symbol of a term that the theorem covers: one that the text declares or binds, or an operator. -/
def okSymbol (a : String) : Bool :=
  match symbolName a with
  | none => false
  | some x => okName a && (Telos.Frontend.Elab.literal (unquote a)).isNone &&
      (key x == x || (look x).isEmpty)

theorem okSymbol_ok {a x : String} (h : okSymbol a = true) (hx : symbolName a = some x) :
    NameOk a x ∧ (key x = x ∨ look x = []) ∧ Telos.Frontend.Elab.literal (unquote a) = none := by
  unfold okSymbol at h
  rw [hx] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff,
    Option.isNone_iff_eq_none] at h
  exact ⟨okName_ok h.1.1 hx, h.2, h.1.2⟩

theorem builders_look : ∀ x ∈ LogosTheories.builders.map (·.1), look x ≠ [] := by
  decide +kernel

/-- An operator that Noesis reads has its own name for Telos. -/
theorem builder_key {a x : String} {g : LogosTheories.Builder} (h : okSymbol a = true)
    (hx : symbolName a = some x) (hg : TelosTheories.builder x = some g) :
    canon (unquote a) = x ∧ ∀ d ∈ look x, isPlain d = true := by
  obtain ⟨h1, h3, -⟩ := okSymbol_ok h hx
  obtain ⟨g', h4, -⟩ := Option.map_eq_some_iff.mp hg
  have := h3.resolve_right (builders_look x (List.mem_map.mpr ⟨_, mem_of_lookup h4, rfl⟩))
  exact ⟨h1.canon.trans this, builder_plain hg⟩

theorem builder_builds {x : String} {g : LogosTheories.Builder} (h : TelosTheories.builder x = some g)
    (M : SmtModel) : ∃ m, LogosTheories.Builds M m g :=
  let ⟨m, _, h⟩ := LogosTheories.Dialect.builder_agrees h M
  ⟨m, h⟩

theorem const_shows {c : Telos.Const} {t : SmtTerm} (h : (Node.const c).toSmt = t)
    (hc : ∀ i, t = .Numeral i → c = .integer i) (f : List LogosTheories.Variable) (k : Nat) :
    Shows (.const c) ⟨t, __smtx_typeof t, f, k⟩ := by
  intro T hT
  exact ⟨⟨h, fun i hi => by rw [hc i hi]⟩, (typeof_toSmt hT).symm.trans (congrArg _ h)⟩

theorem literal_real {v : SmtLib.Literal} {t : SmtTerm} (h : LogosTheories.literalTerm v = some t) (i : Int) :
    t ≠ .Numeral i := by
  cases v <;> simp only [LogosTheories.literalTerm] at h
  · obtain rfl := Option.some.inj h; simp
  · obtain rfl := Option.some.inj h; simp
  · split at h
    · obtain rfl := Option.some.inj h; simp
    · contradiction

/-- A constant that is not an integer stays as it is. -/
theorem realNode_const {c : Telos.Const} {v : SmtLib.Literal} {t : SmtTerm}
    (h : LogosTheories.literalTerm v = some t) (hc : (Node.const c).toSmt = t) : realNode (.const c) = .const c := by
  unfold realNode
  split
  · rfl
  · rename_i hi
    have := typeof_toSmt (n := .const c) (T := .integer) (by simpa using hi)
    rw [hc] at this
    exfalso
    cases v <;> simp only [LogosTheories.literalTerm] at h
    · obtain rfl := Option.some.inj h
      simp [__smtx_typeof, TypeNode.asTy] at this
    · obtain rfl := Option.some.inj h
      simp only [__smtx_typeof, TypeNode.asTy] at this
      generalize native_and _ _ = b at this
      cases b <;> simp [native_ite] at this
    · split at h
      · obtain rfl := Option.some.inj h
        simp only [__smtx_typeof, TypeNode.asTy] at this
        generalize native_string_valid _ = b at this
        cases b <;> simp [native_ite] at this
      · contradiction

theorem realNode_integer (i : Int) : realNode (.const (.integer i)) = .const (.rational i) := by
  have : (Node.const (.integer i)).checkedType = some .integer := by
    rw [Node.checkedType, Node.checkType.eq_def]
    rfl
  unfold realNode
  rw [this]
  rfl

/-- A name that is not a symbol of the text. -/
theorem meanings_constant (hs : InScope E scope sc l bound) {a : String} {n : Node}
    (h : Telos.Frontend.Elab.literal a = some n) : meanings E l a = [] := by
  by_cases hm : meanings E l a = []
  · exact hm
  · have := hs.names a hm
    rw [h] at this
    contradiction

theorem yields_symbol (hs : InScope E scope sc l bound) {a x : String} {r : Read} (hx : symbolName a = some x)
    (hok : okSymbol a = true) (h : LogosTheories.readAtom sc a = some r) (hn : numeralValue a = none) :
    Yields E (Telos.Frontend.Elab.atom E.commands l (unquote a)) (Shows · r) := by
  obtain ⟨ha, -, hlit⟩ := okSymbol_ok hok hx
  simp only [LogosTheories.readAtom, hn, hx] at h
  have hi := hs.items x ha.name
  have ho := hs.operators x ha.name
  rw [← ha.canon] at hi ho
  cases hl : sc.items.lookup x with
  | some i =>
    rw [hl] at h hi
    replace ho : look (canon (unquote a)) = [] ∨ ∃ k, clashes (canon (unquote a)) k = true :=
      (ho i hl).imp_right fun ⟨_, _, k, hk, _⟩ => ⟨k, by rw [ha.canon]; exact hk⟩
    cases i with
    | value r' =>
      obtain rfl := Option.some.inj h
      obtain ⟨n, h1, -, h2⟩ := hi
      exact yields_atom_some h1 (.inl ⟨n, rfl, h2⟩) ho
    | term r' =>
      obtain rfl := Option.some.inj h
      obtain ⟨n, h1, h2⟩ := hi
      exact yields_atom_some h1 (.inl ⟨n, rfl, h2⟩) ho
    | constructor v n f =>
      obtain ⟨e, h1, h3, -, h2⟩ := hi
      exact yields_atom_some h1 (.inr ⟨h3, h2 r h E _⟩) ho
    | function => contradiction
  | none =>
    rw [hl] at h hi
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, h⟩ := h
    obtain ⟨h1, h2⟩ := builder_key hok hx hg
    refine (yields_atom_none hi h1 h2).mono fun n hn => ?_
    rcases hn with hn | ⟨m, hm, -⟩
    · exact build_shows (builder_builds hg) (operators_right hg)
        (fun h1 h2 => typed_op hg h1 h2) .nil hn h
    · rw [hlit] at hm
      contradiction

/-- **Telos reads an atom as Noesis does.** -/
theorem yields_atom (hs : InScope E scope sc l bound) {a : String} {r : Read}
    (hr : Means E.real scope sc (.atom a) r) (hok : (symbolName a).isSome → okSymbol a = true) :
    Yields E (Telos.Frontend.Elab.atom E.commands l (unquote a)) (Shows · r) := by
  obtain ⟨F, F', h1, h2, h3⟩ := hr
  obtain ⟨rfl, hc⟩ := term_atom h1
  obtain rfl := expands_atom h2
  have constant : (numeralValue a).isSome ∨ (literalValue a).isSome → Telos.Frontend.Elab.literal a ≠ none →
      Yields E (Telos.Frontend.Elab.atom E.commands l (unquote a)) (fun n =>
        ∃ m, Telos.Frontend.Elab.literal a = some m ∧ n = if E.real then realNode m else m) := by
    intro hc hl
    obtain ⟨h4, h5⟩ := constant_plain hc
    rw [h4]
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hl
    have := yields_atom_none (E := E) (l := l) (a := a) (by rw [h5, meanings_constant hs hm]; simp) h5
      (by rw [look_constant hc]; simp)
    refine this.mono fun n hn => hn.resolve_left fun hn => ?_
    unfold opNode at hn
    rw [look_constant hc] at hn
    contradiction
  cases hn : numeralValue a with
  | some n =>
    refine (constant (.inl (by rw [hn]; rfl)) (by rw [numeral_ok hn]; simp)).mono fun m hm => ?_
    obtain ⟨m', h4, rfl⟩ := hm
    rw [numeral_ok hn] at h4
    obtain rfl := Option.some.inj h4
    cases hreal : E.real with
    | false =>
      simp only [hreal, hn, LogosTheories.read, LogosTheories.readAtom, Bool.false_eq_true, false_and, ite_false,
        Option.some.injEq] at h3 ⊢
      subst h3
      have h5 : (Node.const (.integer n)).toSmt = .Numeral n := by simp only [Node.toSmt, Node.toEo, Telos.Const.toEo]; rfl
      exact const_shows h5 (fun i hi => by rw [SmtTerm.Numeral.inj hi]) _ _
    | true =>
      obtain ⟨h5, h6, d, h7, h8⟩ := numeral_point hn
      simp only [hreal, hn, Option.isSome_some, and_self, ite_true] at h3
      obtain ⟨v, t, h9, h10, rfl⟩ := read_literal h5 h6 h3
      rw [h7] at h9
      obtain rfl := Option.some.inj h9
      obtain rfl := Option.some.inj h10
      have h11 : (Node.const (.rational ((n : Int) : Rat))).toSmt = .Rational (mkRat d (10 ^ 1)) := by
        rw [h8]
        simp only [Node.toSmt, Node.toEo, Telos.Const.toEo]
        rfl
      rw [ite_eq_left rfl, realNode_integer]
      exact const_shows h11 (by simp) _ _
  | none =>
    simp only [hn, Option.isSome_none, Bool.false_eq_true, and_false, ite_false] at h3
    cases hx : symbolName a with
    | some x => exact yields_symbol hs hx (hok (by rw [hx]; rfl)) h3 hn
    | none =>
      obtain ⟨v, t, h4, h5, rfl⟩ := read_literal hn hx h3
      obtain ⟨c, h7, h8, h9⟩ := literal_ok h4 h5
      refine (constant (.inr (by rw [h4]; rfl)) (by rw [h7]; simp)).mono fun m hm => ?_
      obtain ⟨m', h6, rfl⟩ := hm
      rw [h7] at h6
      obtain rfl := Option.some.inj h6
      rw [realNode_const h5 h9, ite_self]
      exact const_shows h9 (fun i hi => absurd hi (literal_real h5 i)) _ _

end Noesis.TelosAtoms
