import TelosBlockCommands
import TelosDefinitions

/-!
# Telos reads the right assertions

`readInputs` reads the declarations and the assertions of a script in turn. The assertions that it
gives have the terms that Noesis reads.
-/

namespace Noesis.TelosInputs

set_option autoImplicit false

open Smtm SmtEval Eo
open SmtLib (symbolName)
open SmtLib.Syntax (SortScope SortExpr Expr SortedVar)
open ReaderSyntax
open LogosTheories (Read Item build)
open Telos (Node Op Kind TypeNode)
open Telos.Frontend (unquote sexpText)
open Telos.Frontend.Elab (Input M Entry canon varName readTerm)
open TelosState TelosNodes TelosTable TelosApply TelosFunctions TelosTyping TelosNames TelosAtoms
open TelosApplications TelosConstants TelosQuantifiers TelosScopes TelosVariables TelosTerms TelosDeclarations TelosCommands
open DatatypeSyntax TelosBinds TelosFields TelosSorts TelosBlockCommands TelosDefinitions

attribute [local instance] TelosTheories.style

variable {E E' : Env} {scope : SortScope} {items : List (String × Item)} {real : Bool} {n : Nat} {seen taken : List String}


variable {α β : Type}

/-! ## Commands in turn -/

/-- If `x` succeeds, then what it gives and some `E'`, whose tables it leaves, are related. -/
def Reach (E : Env) (x : M α) (R : Env → α → Prop) : Prop :=
  ∀ s, Good E s → match x s with
    | .ok a s' => ∃ E', Good E' s' ∧ R E' a
    | .error .. => True

theorem Reach.bind {x : M α} {f : α → M β} {R : Env → α → Prop} {Q : Env → β → Prop} (h : Reach E x R)
    (hf : ∀ E' a, R E' a → Reach E' (f a) Q) : Reach E (x >>= f) Q := by
  intro s hs
  have h1 := h s hs
  change match EStateM.bind x f s with | .ok a s' => _ | .error .. => _
  unfold EStateM.bind
  split <;> rename_i he
  · split at he <;> rename_i hx <;> rw [hx] at h1
    · obtain ⟨E', h2, h3⟩ := h1
      have := hf _ _ h3 _ h2
      rwa [he] at this
    · cases he
  · trivial

theorem Reach.mono {x : M α} {R Q : Env → α → Prop} (h : Reach E x R) (hq : ∀ E' a, R E' a → Q E' a) : Reach E x Q := by
  intro s hs
  have := h s hs
  split <;> rename_i he <;> rw [he] at this
  · obtain ⟨E', h1, h2⟩ := this
    exact ⟨E', h1, hq _ _ h2⟩
  · trivial

theorem reach_pure {a : α} {R : Env → α → Prop} (h : R E a) : Reach E (pure a) R := fun _ hs => ⟨E, hs, h⟩

theorem reach_throw {e : String} {R : Env → α → Prop} : Reach E (throw e) R := fun _ _ => trivial

theorem reach_modify {f : Telos.Frontend.Elab.State → Telos.Frontend.Elab.State} (h : ∀ s, Good E s → Good E (f s)) :
    Reach E (modify f) fun E' _ => E' = E := fun s hs => ⟨E, h s hs, rfl⟩

theorem _root_.Noesis.TelosDeclarations.Steps.reach {T : Env → Prop} {x : M α} {P : α → Prop} (h : Steps E T x P)
    (hf : String → M α) (ht : ∀ e s, ∃ e' s', hf e s = .error e' s') : Reach E (tryCatch x hf) fun E' a => T E' ∧ P a := by
  intro s hs
  have h1 := h s hs
  change match EStateM.tryCatch x hf s with | .ok a s' => _ | .error .. => _
  unfold EStateM.tryCatch
  cases hx : x s with
  | ok a s1 =>
    rw [hx] at h1
    obtain ⟨E', h2, h3, h4⟩ := h1
    exact ⟨E', h3, h2, h4⟩
  | error e s1 =>
    dsimp only
    obtain ⟨e', s', h2⟩ := ht e (EStateM.Backtrackable.restore s1 (EStateM.Backtrackable.save s))
    rw [h2]
    trivial

theorem _root_.Noesis.TelosState.Yields.reach {x : M α} {P : α → Prop} (h : Yields E x P) :
    Reach E x fun E' a => E' = E ∧ P a := by
  intro s hs
  have := h s hs
  split <;> rename_i he <;> rw [he] at this
  · exact ⟨E, this.1, rfl, this.2⟩
  · trivial

abbrev Out := Array (Except String Node)

def endItem : M PUnit := modify fun s =>
  { s with itemLets := s.itemLets.push s.letValues, letValues := #[], before := #[] }

/-- One round of Telos's loop over the inputs. -/
def step (i : Input) (out : Out) : M (ForInStep Out) :=
  match i with
  | .cmd s =>
    let rest : PUnit → M (ForInStep Out) := fun _ => do
      let n ← tryCatch (Telos.Frontend.Elab.command s) fun e =>
        let src := sexpText s
        let src := if src.length ≤ 200 then src else (src.take 200).toString ++ "…"
        throw s!"failed to parse command {src}: {e}"
      match n with
      | some n => do
        endItem
        pure (.yield (out.push (.ok n)))
      | _ => pure (.yield out)
    match Telos.Frontend.Elab.checkAtoms s with
    | .error e => do
      let r ← throw e
      rest r
    | _ => rest ⟨⟩
  | .term t => do
    let read : PUnit → M (PUnit × Out) := fun _ => do
      let n ← readTerm (← get).commands {} t
      pure (⟨⟩, out.push (.ok n))
    let p ← tryCatch (match Telos.Frontend.Elab.checkAtoms t with
      | .error e => do
        let r ← throw e
        read r
      | _ => read ⟨⟩) fun e => pure (⟨⟩, out.push (.error e))
    endItem
    pure (.yield p.2)

theorem readInputs_eq (inputs : Array Input) :
    Telos.Frontend.Elab.readInputs inputs = forIn inputs.toList #[] step := by
  unfold Telos.Frontend.Elab.readInputs
  dsimp only
  rw [← Array.forIn_toList]
  have h : ∀ f : Input → Out → M (ForInStep Out), f = step →
      (forIn inputs.toList #[] f >>= fun out => pure out) = forIn inputs.toList #[] step := by
    rintro _ rfl
    exact bind_pure _
  refine h _ ?_
  funext i out
  cases i <;> rfl

theorem reach_endItem : Reach E endItem fun E' _ => E' = E :=
  reach_modify fun _ hs => ⟨hs.globals, hs.commands, hs.real, hs.input, hs.sorts, hs.interned, hs.bvars, hs.expansions⟩

theorem step_cmd {T : Env → Prop} {s : Telos.Sexp} {P : Option Node → Prop} (h : Steps E T (Telos.Frontend.Elab.command s) P)
    (out : Out) : Reach E (step (.cmd s) out) fun E' r => T E' ∧ ∃ o, P o ∧
      r = .yield (match o with | some n => out.push (.ok n) | none => out) := by
  unfold step
  dsimp only
  split
  · exact reach_throw.bind (R := fun _ _ => False) fun _ _ h => h.elim
  · refine (h.reach _ fun e s => ⟨_, _, rfl⟩).bind fun E' o ho => ?_
    cases o with
    | some n =>
      refine reach_endItem.bind fun E'' _ he => ?_
      subst he
      exact reach_pure ⟨ho.1, _, ho.2, rfl⟩
    | none => exact reach_pure ⟨ho.1, _, ho.2, rfl⟩

theorem step_term {t : Telos.Sexp} {P : Node → Prop} (hc : E.now = E.commands)
    (h : Yields E (readTerm E.commands {} t) P) (out : Out) :
    Reach E (step (.term t) out) fun E' r => E' = E ∧ ∃ x : Except String Node, (∀ n, x = .ok n → P n) ∧
      r = .yield (out.push x) := by
  unfold step
  dsimp only
  have hread : Yields E (do
      let n ← readTerm (← get).commands {} t
      pure (⟨⟩, out.push (.ok n)) : M (PUnit × Out)) (fun p => ∃ x : Except String Node, (∀ n, x = .ok n → P n) ∧
        p.2 = out.push x) := by
    refine (yields_get (P := fun s => s.commands = E.commands) fun s hs => hs.commands.trans hc).bind fun s hs => ?_
    rw [hs]
    exact h.bind fun n hn => yields_pure ⟨.ok n, fun m hm => by cases hm; exact hn, rfl⟩
  refine (Yields.reach (P := fun p => ∃ x : Except String Node, (∀ n, x = .ok n → P n) ∧ p.2 = out.push x) ?_).bind
    fun E' p hp => ?_
  · refine Yields.tryCatch ?_ fun e => yields_pure ⟨.error e, (fun n hn => by cases hn), rfl⟩
    split
    · exact yields_fail
    · exact hread
  · obtain ⟨rfl, x, hx, hp⟩ := hp
    refine reach_endItem.bind fun E'' _ he => ?_
    exact reach_pure ⟨he, x, hx, by rw [hp]⟩

/-! ## The scripts that the theorem covers -/

/-- What Telos rewrites in a term does not occur here. -/
def still : Sexp → Bool
  | .atom a => unquote a == a && a != "as" && !a.startsWith "is-"
  | .expr xs => stillAll xs
where
  stillAll : List Sexp → Bool
    | [] => true
    | x :: xs => still x && stillAll xs

/-- `(! t …)` occurs only as the body of a quantifier, `(as c S)` only for a sequence or set without
elements, `(is-C t)` not at all, and what is not a name does not become one. Telos rewrites the first
three elsewhere before it reads a term. -/
def clean : Sexp → Bool
  | .atom _ => true
  | .expr xs => (cleanHead xs && cleanAll xs) || cleanNotes xs
where
  cleanHead : List Sexp → Bool
    | [] => true
    | .atom h :: ys => (h == "as" && ascribed ys) || (unquote h != "as" && unquote h != "!" && !h.startsWith "is-")
    | .expr ys :: _ => match conv (.expr ys) with | .atom _ => false | _ => true
  ascribed : List Sexp → Bool
    | [.atom f, .expr ys] => empties.contains f && still (.expr ys)
    | _ => false
  cleanNotes : List Sexp → Bool
    | [.atom q, .expr (.expr v :: vs), .expr (.atom "!" :: t :: as)] =>
      (q == "forall" || q == "exists") && clean (.expr (.expr v :: vs)) && clean t && cleanAll as
    | _ => false
  cleanAll : List Sexp → Bool
    | [] => true
    | x :: xs => clean x && cleanAll xs

/-- A command before the `check-sat` that the theorem covers, the names declared after it, and those
that the bodies of the definitions with parameters bind. -/
def okCommand (seen taken : List String) : Sexp → Option (List String × List String)
  | .expr [.atom "declare-const", .atom a, y] =>
    if okSort y && clean y then (okNew seen a).map fun x => (x :: seen, taken) else none
  | .expr [.atom "declare-fun", .atom a, .expr ys, y] =>
    if okSorts ys && okSort y && clean (.expr ys) && clean y && same (conv (.expr ys)) (.expr (ys.map conv)) then
      (okNew seen a).map fun x => (x :: seen, taken) else none
  | .expr [.atom "define-const", .atom a, y, t] | .expr [.atom "define-fun", .atom a, .expr [], y, t] =>
    if okSort y && okResult y && okTerm taken t && clean y && clean t then
      (okNew seen a).map fun x => (x :: seen, taken) else none
  | .expr [.atom "define-fun", .atom a, .expr (q :: qs), y, t] =>
    if okParams (q :: qs) && okSort y && okResult y && okTerm taken t && clean (.expr (q :: qs)) && clean y && clean t then
      (okNew seen a).map fun x => (x :: seen, quantified t ++ taken) else none
  | .expr [.atom "declare-sort", .atom a, .atom "0"] =>
    (okNew seen a).bind fun x => if theorySorts.contains x then none else some (x :: seen, taken)
  | .expr [.atom "declare-datatype", .atom a, .expr cs] =>
    match rawConstructors cs with
    | some cs' =>
      if same (conv (.expr cs)) (bodySexp (toTelos (a, cs'))) && clean (.expr cs) then
        (okBlock seen [(a, cs')]).map (·, taken) else none
    | none => none
  | .expr [.atom "declare-datatypes", .expr ds, .expr bodies] =>
    match rawBodies ds bodies with
    | some B =>
      if same (conv (.expr ds)) (.expr ((telosNames B).map fun x => .expr [.atom x, .atom "0"])) &&
          same (conv (.expr bodies)) (.expr ((B.map toTelos).map bodySexp)) && clean (.expr ds) && clean (.expr bodies) then
        (okBlock seen B).map (·, taken)
      else none
    | none => none
  | .expr [.atom "set-logic", .atom l] =>
    if seen.isEmpty && SmtLib.Syntax.realLogic l == telosReal (unquote l) then some (seen, taken) else none
  | .expr (.atom "set-option" :: _) | .expr (.atom "set-info" :: _) => some (seen, taken)
  | .expr [.atom "assert", y] => if okTerm taken y && clean y then some (seen, taken) else none
  | _ => none

/-- The commands before the `check-sat` are covered. There may be any after it. -/
def okFile (seen taken : List String) : List Sexp → Bool
  | [] => false
  | .expr [.atom "check-sat"] :: _ => true
  | x :: xs => match okCommand seen taken x with
    | some (seen', taken') => okFile seen' taken' xs
    | none => false

/-- The commands before the `check-sat`. -/
def before : List Sexp → List Sexp
  | [] => []
  | .expr [.atom "check-sat"] :: _ => []
  | x :: xs => x :: before xs

/-- The commands that `okCommand` accepts. -/
inductive Covered (seen taken : List String) : Sexp → List String → List String → Prop
  | const {a x : String} {y : Sexp} (h : okNew seen a = some x) (h1 : okSort y = true) (h2 : clean y = true) :
      Covered seen taken (.expr [.atom "declare-const", .atom a, y]) (x :: seen) taken
  | func {a x : String} {ys : List Sexp} {y : Sexp} (h : okNew seen a = some x) (h1 : okSorts ys = true)
      (h2 : okSort y = true) (h3 : clean (.expr ys) = true) (h4 : clean y = true)
      (h5 : conv (.expr ys) = .expr (ys.map conv)) :
      Covered seen taken (.expr [.atom "declare-fun", .atom a, .expr ys, y]) (x :: seen) taken
  | defConst {a x : String} {y t : Sexp} (h : okNew seen a = some x) (h1 : okSort y = true) (h2 : okResult y = true)
      (h3 : okTerm taken t = true) (h4 : clean y = true) (h5 : clean t = true) :
      Covered seen taken (.expr [.atom "define-const", .atom a, y, t]) (x :: seen) taken
  | define {a x : String} {y t : Sexp} (h : okNew seen a = some x) (h1 : okSort y = true) (h2 : okResult y = true)
      (h3 : okTerm taken t = true) (h4 : clean y = true) (h5 : clean t = true) :
      Covered seen taken (.expr [.atom "define-fun", .atom a, .expr [], y, t]) (x :: seen) taken
  | defineFun {a x : String} {q : Sexp} {qs : List Sexp} {y t : Sexp} (h : okNew seen a = some x)
      (h0 : okParams (q :: qs) = true) (h1 : okSort y = true) (h2 : okResult y = true) (h3 : okTerm taken t = true)
      (h4 : clean (.expr (q :: qs)) = true) (h5 : clean y = true) (h6 : clean t = true) :
      Covered seen taken (.expr [.atom "define-fun", .atom a, .expr (q :: qs), y, t]) (x :: seen) (quantified t ++ taken)
  | sort {a x : String} (h : okNew seen a = some x) (h1 : x ∉ theorySorts) :
      Covered seen taken (.expr [.atom "declare-sort", .atom a, .atom "0"]) (x :: seen) taken
  | datatype {a : String} {cs : List Sexp} {cs' : List RawConstructor} (h : BlockOk seen [(a, cs')])
      (h1 : rawConstructors cs = some cs') (h2 : conv (.expr cs) = bodySexp (toTelos (a, cs')))
      (h3 : clean (.expr cs) = true) :
      Covered seen taken (.expr [.atom "declare-datatype", .atom a, .expr cs]) (blockNames [(a, cs')] ++ seen) taken
  | datatypes {ds bodies : List Sexp} {B : List RawDatatype} (h : BlockOk seen B) (h1 : rawBodies ds bodies = some B)
      (h2 : conv (.expr ds) = .expr ((telosNames B).map fun x => .expr [.atom x, .atom "0"]))
      (h3 : conv (.expr bodies) = .expr ((B.map toTelos).map bodySexp)) (h4 : clean (.expr ds) = true)
      (h5 : clean (.expr bodies) = true) :
      Covered seen taken (.expr [.atom "declare-datatypes", .expr ds, .expr bodies]) (blockNames B ++ seen) taken
  | logic {l : String} (h : SmtLib.Syntax.realLogic l = telosReal (unquote l)) (h1 : seen = []) :
      Covered seen taken (.expr [.atom "set-logic", .atom l]) seen taken
  | option {c : String} {xs : List Sexp} (h : c = "set-option" ∨ c = "set-info") :
      Covered seen taken (.expr (.atom c :: xs)) seen taken
  | assertion {y : Sexp} (h1 : okTerm taken y = true) (h2 : clean y = true) :
      Covered seen taken (.expr [.atom "assert", y]) seen taken

theorem okCommand_ok {x : Sexp} {seen' taken' : List String} (h : okCommand seen taken x = some (seen', taken')) :
    Covered seen taken x seen' taken' := by
  unfold okCommand at h
  split at h
  · split at h <;> try contradiction
    rename_i hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact .const hx hok.1 hok.2
  · split at h <;> try contradiction
    rename_i hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact .func hx hok.1.1.1.1 hok.1.1.1.2 hok.1.1.2 hok.1.2 (same_eq hok.2)
  · split at h <;> try contradiction
    rename_i hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact .defConst hx hok.1.1.1.1 hok.1.1.1.2 hok.1.1.2 hok.1.2 hok.2
  · split at h <;> try contradiction
    rename_i hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact .define hx hok.1.1.1.1 hok.1.1.1.2 hok.1.1.2 hok.1.2 hok.2
  · split at h <;> try contradiction
    rename_i hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact .defineFun hx hok.1.1.1.1.1.1 hok.1.1.1.1.1.2 hok.1.1.1.1.2 hok.1.1.1.2 hok.1.1.2 hok.1.2 hok.2
  · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> try contradiction
    rename_i hok
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact .sort hx (by simpa using hok)
  · split at h <;> try contradiction
    rename_i cs' h1
    split at h <;> try contradiction
    rename_i hok
    rw [Bool.and_eq_true] at hok
    obtain ⟨_, h0, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨hB, rfl⟩ := okBlock_ok h0
    exact .datatype hB h1 (same_eq hok.1) hok.2
  · split at h <;> try contradiction
    rename_i B h1
    split at h <;> try contradiction
    rename_i hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨_, h0, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨hB, rfl⟩ := okBlock_ok h0
    exact .datatypes hB h1 (same_eq hok.1.1.1) (same_eq hok.1.1.2) hok.1.2 hok.2
  · split at h <;> try contradiction
    rename_i hok
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hok
    exact .logic hok.2 hok.1
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact .option (.inl rfl)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact .option (.inr rfl)
  · split at h <;> try contradiction
    rename_i hok
    rw [Bool.and_eq_true] at hok
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact .assertion hok.1 hok.2
  · contradiction

/-! ## The inputs of a script, and what is read -/

/-- The commands that Telos's reader is given. -/
def declaring : List String :=
  ["declare-const", "declare-fun", "define-fun", "declare-sort", "declare-datatype", "declare-datatypes", "set-logic"]

/-- What Telos's reader is given for a command. -/
def inputOf : Sexp → List Input
  | .expr [.atom "define-const", a, y, t] => [.cmd (.expr [.atom "define-fun", conv a, .expr [], conv y, conv t])]
  | .expr [.atom "assert", y] => [.term (conv y)]
  | .expr (.atom c :: xs) =>
    if declaring.contains c then [.cmd (conv (.expr (.atom c :: xs)))]
    else []
  | _ => []

/-- What of a command is an item for Telos. -/
def kindOf : Sexp → List Telos.Frontend.ItemKind
  | .expr (.atom c :: _) =>
    if c = "assert" then [.assert] else if c = "declare-const" ∨ c = "declare-fun" then [.decl] else []
  | _ => []

/-- The assertions among what was read have the terms `ts`. -/
inductive Right : List Telos.Frontend.ItemKind → List (Except String Node) → List SmtTerm → Prop
  | nil : Right [] [] []
  | decl {ks rs ts r} : Right ks rs ts → Right (.decl :: ks) (r :: rs) ts
  | assertion {ks rs ts r} {q : Read} : (∀ n, r = .ok n → Shows n q) → Right ks rs ts →
      Right (.assert :: ks) (r :: rs) (q.term :: ts)

theorem conv_command {c : String} (xs : List Sexp) (h : c ∈ declaring) :
    inputOf (.expr (.atom c :: xs)) = [.cmd (.expr (.atom c :: xs.map conv))] := by
  have hc : (c ≠ "assert" ∧ c ≠ "define-const") ∧ unquote c = c ∧ ["and", "or", "+", "*"].contains c = false := by
    simp only [declaring, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, unquote_plain (by decide), by decide +kernel⟩
  unfold inputOf
  split
  · rename_i heq
    exact absurd (Sexp.atom.inj (List.cons.inj (Sexp.expr.inj heq)).1) hc.1.2
  · rename_i heq
    exact absurd (Sexp.atom.inj (List.cons.inj (Sexp.expr.inj heq)).1) hc.1.1
  · rename_i heq
    obtain ⟨h1, rfl⟩ := List.cons.inj (Sexp.expr.inj heq)
    obtain rfl := Sexp.atom.inj h1
    rw [ite_eq_left (by simpa using h), conv_expr (by rw [hc.2.1]; exact hc.2.2), hc.2.1]
  · rename_i h2
    exact absurd rfl (h2 _ _)

theorem option_nothing {c : String} (xs : List Sexp) (h : c = "set-option" ∨ c = "set-info") :
    inputOf (.expr (.atom c :: xs)) = [] ∧ kindOf (.expr (.atom c :: xs)) = [] := by
  have hc : (c ≠ "assert" ∧ c ≠ "define-const") ∧ c ∉ declaring := by
    rcases h with rfl | rfl <;> exact ⟨by decide, by decide⟩
  constructor
  · unfold inputOf
    split
    · rename_i heq
      exact absurd (Sexp.atom.inj (List.cons.inj (Sexp.expr.inj heq)).1) hc.1.2
    · rename_i heq
      exact absurd (Sexp.atom.inj (List.cons.inj (Sexp.expr.inj heq)).1) hc.1.1
    · rename_i heq
      obtain ⟨h1, -⟩ := List.cons.inj (Sexp.expr.inj heq)
      obtain rfl := Sexp.atom.inj h1
      rw [ite_eq_right (by simpa using hc.2)]
    · rfl
  · rcases h with rfl | rfl <;> simp [kindOf]

theorem option_command {c : String} {xs : List Sexp} {d : SmtLib.Syntax.Command} (h : c = "set-option" ∨ c = "set-info")
    (hd : SmtLib.Syntax.command (.expr (.atom c :: xs)) = some d) :
    (∃ k v, d = .setInfo k v) ∨ ∃ k v, d = .setOption k v := by
  unfold SmtLib.Syntax.command at hd
  split at hd <;> rename_i heq <;> simp only [Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq] at heq
  all_goals try (rcases h with rfl | rfl <;> simp at heq <;> done)
  · split at hd <;> try contradiction
    exact .inl ⟨_, _, (Option.some.inj hd).symm⟩
  · split at hd <;> try contradiction
    exact .inl ⟨_, _, (Option.some.inj hd).symm⟩
  · split at hd <;> try contradiction
    exact .inr ⟨_, _, (Option.some.inj hd).symm⟩
  · contradiction

theorem asserted_read (sc : LogosTheories.Scope) (F : Expr) : LogosTheories.readAssertion sc F = LogosTheories.read sc F := by
  cases F <;> try rfl
  rw [LogosTheories.read, TelosTheories.scope_builder]
  rfl

/-- The rounds of the loop after the first. -/
theorem reach_loop {i : Input} {is : List Input} {out : Out} {R : Env → ForInStep Out → Prop} {Q : Env → Out → Prop}
    (h : Reach E (step i out) R) (hf : ∀ E' r, R E' r → ∃ out', r = .yield out' ∧ Reach E' (forIn is out' step) Q) :
    Reach E (forIn ([i] ++ is) out step) Q := by
  rw [List.singleton_append, List.forIn_cons]
  refine h.bind fun E' r hr => ?_
  obtain ⟨out', rfl, h'⟩ := hf E' r hr
  exact h'

/-- What there is before a definition without parameters, and after it. -/
theorem define_read {E : Env} {real : Bool} {scope : SortScope} {n k : Nat} {items : List (String × Item)}
    {p : LogosTheories.Problem} {rest : List SmtLib.Syntax.Command} {a x : String} {y t : Sexp} {s : SortExpr} {F : Expr}
    (hy : SmtLib.Syntax.sort y = some s) (hF : SmtLib.Syntax.term t = some F)
    (hp : ReadsFrom TelosTheories.naming real scope n k items (.defineFun a [] s F :: rest) p)
    (ht : Top E real scope n items seen taken) (h : okNew seen a = some x) (h1 : okSort y = true) (h2 : okResult y = true)
    (h3 : okTerm taken t = true) : ∃ i, ReadsFrom TelosTheories.naming real scope n k ((x, i) :: items) rest p ∧
      Steps E (fun E' => Top E' real scope n ((x, i) :: items) (x :: seen) taken) (Telos.Frontend.Elab.command
        (.expr [.atom "define-fun", .atom (unquote a), .expr [], conv y, conv t])) (· = none) := by
  obtain ⟨h4, h5, -, h7⟩ := okNew_ok h
  obtain ⟨params', s', F', name, names, Ts, T, i, hps, he, hF', hname, hnames, hTs, hT, hi, hp'⟩ := reads_defineFun hp
  cases hps
  obtain rfl := Option.some.inj (h5.symm.trans hname)
  obtain rfl : [] = names := Option.some.inj hnames
  obtain rfl : [] = Ts := Option.some.inj hTs
  exact ⟨i, hp', moves_define ht h4 h5 h7 h1 h2 h3 hy he hT hF hF' hi⟩

/-- **Telos reads the assertions as Noesis does.** -/
theorem reads_inputs : ∀ {xs : List Sexp} {cs : List SmtLib.Syntax.Command} {seen taken : List String} {E : Env} {real : Bool}
    {scope : SortScope} {n k : Nat} {items : List (String × Item)} {p : LogosTheories.Problem},
    okFile seen taken xs = true → SmtLib.Syntax.problem xs = some cs →
    ReadsFrom TelosTheories.naming real scope n k items cs p → Top E real scope n items seen taken →
    ∀ out : Out, Reach E (forIn ((before xs).flatMap inputOf) out step) fun _ out' =>
      ∃ rs, out'.toList = out.toList ++ rs ∧ Right ((before xs).flatMap kindOf) rs p.assertions := by
  intro xs
  induction xs with
  | nil => intro cs seen taken E real scope n k items p h; contradiction
  | cons x xs ih =>
    intro cs seen taken E real scope n k items p hok hx hp ht out
    unfold okFile at hok
    split at hok
    · contradiction
    · -- `check-sat`
      rename_i heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      obtain rfl : cs = [.checkSat] := by simpa [SmtLib.Syntax.problem, SmtLib.Syntax.command] using hx.symm
      have hp' : p.assertions = [] := by
        obtain ⟨cs', hcs, hp⟩ := hp
        obtain rfl : cs' = [.checkSat] := by
          rcases hcs with h | ⟨-, -, rfl⟩
          · simpa [SmtLib.Syntax.readNumerals, SmtLib.Syntax.expandCommands] using h.symm
          · rfl
        obtain rfl := Option.some.inj hp
        rfl
      rw [before, hp']
      exact reach_pure ⟨[], by simp, .nil⟩
    · rename_i hne heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      split at hok <;> try contradiction
      rename_i seen' taken' hc
      obtain ⟨c, hxc, ⟨rfl, rfl⟩ | ⟨-, rest, hrest, rfl⟩⟩ := problem_cons hx
      · obtain rfl := command_check hxc
        exact (hne rfl).elim
      rw [before.eq_3 _ _ hne, List.flatMap_cons, List.flatMap_cons]
      have next : ∀ {E' real' scope' n' k' items' p'}, ReadsFrom TelosTheories.naming real' scope' n' k' items' rest p' →
          Top E' real' scope' n' items' seen' taken' → ∀ out : Out, Reach E' (forIn ((before xs).flatMap inputOf) out step) fun _ out' =>
            ∃ rs, out'.toList = out.toList ++ rs ∧ Right ((before xs).flatMap kindOf) rs p'.assertions :=
        fun hp ht => ih hok hrest hp ht
      cases okCommand_ok hc with
      | const h h1 h2 =>
        rename_i a x y
        obtain ⟨h4, h5, h6, h7⟩ := okNew_ok h
        simp only [SmtLib.Syntax.command, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hxc
        obtain ⟨a', ha, s, hy, rfl⟩ := hxc
        obtain ⟨rfl, -⟩ := symbol_ok ha
        obtain ⟨s', T, name, c, item, p', he, hT, hname, hd, hp', heq⟩ := reads_const hp
        obtain rfl := Option.some.inj (h5.symm.trans hname)
        rw [conv_command _ (by simp [declaring]), ← heq]
        refine reach_loop (step_cmd (moves_const ht h4 h5 h6 h7 h1 hy he hT hd) out) ?_
        rintro E' r ⟨ht', o, ⟨m, rfl⟩, rfl⟩
        refine ⟨_, rfl, (next hp' ht' _).mono ?_⟩
        rintro _ out' ⟨rs, h8, h9⟩
        exact ⟨.ok m :: rs, by simp [h8], .decl h9⟩
      | func h h1 h2 h3 h4 h5 =>
        rename_i a x ys y
        obtain ⟨h6, h7, h8, h9⟩ := okNew_ok h
        simp only [SmtLib.Syntax.command, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hxc
        obtain ⟨a', ha, ss, hys, s, hy, rfl⟩ := hxc
        obtain ⟨rfl, -⟩ := symbol_ok ha
        obtain ⟨ss', s', Ts, T, name, c, item, p', hes, he, hTs, hT, hname, hd, hp', heq⟩ := reads_fun hp
        obtain rfl := Option.some.inj (h7.symm.trans hname)
        rw [conv_command _ (by simp [declaring]), ← heq, List.map_cons, List.map_cons, List.map_cons, List.map_nil, h5]
        refine reach_loop (step_cmd (moves_fun ht h6 h7 h8 h9 h1 h2 hys hes hTs hy he hT hd) out) ?_
        rintro E' r ⟨ht', o, ⟨m, rfl⟩, rfl⟩
        refine ⟨_, rfl, (next hp' ht' _).mono ?_⟩
        rintro _ out' ⟨rs, h8, h9⟩
        exact ⟨.ok m :: rs, by simp [h8], .decl h9⟩
      | defConst h h1 h2 h3 h4 h5 =>
        rename_i a x y t
        simp only [SmtLib.Syntax.command, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hxc
        obtain ⟨a', ha, s, hy, F, hF, rfl⟩ := hxc
        obtain ⟨rfl, -⟩ := symbol_ok ha
        obtain ⟨i, hp', hm⟩ := define_read hy hF hp ht h h1 h2 h3
        rw [show inputOf (.expr [.atom "define-const", .atom a', y, t]) =
          [.cmd (.expr [.atom "define-fun", conv (.atom a'), .expr [], conv y, conv t])] from rfl, conv]
        refine reach_loop (step_cmd hm out) ?_
        rintro E' r ⟨ht', o, rfl, rfl⟩
        exact ⟨_, rfl, next hp' ht' _⟩
      | define h h1 h2 h3 h4 h5 =>
        rename_i a x y t
        simp only [SmtLib.Syntax.command, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq, List.mapM_nil] at hxc
        obtain ⟨a', ha, _, rfl, s, hy, F, hF, rfl⟩ := hxc
        obtain ⟨rfl, -⟩ := symbol_ok ha
        obtain ⟨i, hp', hm⟩ := define_read hy hF hp ht h h1 h2 h3
        rw [conv_command _ (by simp [declaring]), List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
          conv, show conv (.expr []) = .expr [] from rfl]
        refine reach_loop (step_cmd hm out) ?_
        rintro E' r ⟨ht', o, rfl, rfl⟩
        exact ⟨_, rfl, next hp' ht' _⟩
      | defineFun h h0 h1 h2 h3 h4 h5 h6 =>
        rename_i a x q qs y t
        simp only [SmtLib.Syntax.command, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hxc
        obtain ⟨a', ha, vars, hv, s, hy, F, hF, rfl⟩ := hxc
        obtain ⟨rfl, -⟩ := symbol_ok ha
        obtain ⟨h7, h8, -, h9⟩ := okNew_ok h
        obtain ⟨params', s', F', name, names, Ts, T, i, hps, he, hF', hname, hnames, hTs, hT, hi, hp'⟩ := reads_defineFun hp
        obtain rfl := Option.some.inj (h8.symm.trans hname)
        rw [conv_command _ (by simp [declaring]), List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
          conv, conv_list (okParams_mem h0)]
        refine reach_loop (step_cmd (moves_macro ht h7 h8 h9 h0 h1 h2 h3 hv hps hnames hTs hy he hT hF hF' hi) out) ?_
        rintro E' r ⟨ht', o, rfl, rfl⟩
        exact ⟨_, rfl, next hp' ht' _⟩
      | sort h h1 =>
        rename_i a x
        obtain ⟨h4, h5, h6, h7⟩ := okNew_ok h
        simp only [SmtLib.Syntax.command, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hxc
        obtain ⟨a', ha, arity, hm, rfl⟩ := hxc
        obtain ⟨rfl, -⟩ := symbol_ok ha
        obtain rfl : arity = 0 := by
          have : SmtLib.numeralValue "0" = some 0 := by decide +kernel
          exact Option.some.inj (hm.symm.trans this)
        obtain ⟨name, hname, hp'⟩ := reads_sort hp rfl
        obtain rfl := Option.some.inj (h5.symm.trans hname)
        rw [conv_command _ (by simp [declaring])]
        have hz : conv (.atom "0") = .atom "0" := by rw [conv, unquote_plain (by decide)]
        rw [List.map_cons, List.map_cons, List.map_nil, hz]
        refine reach_loop (step_cmd (moves_sort ht h4 h5 h7 h1) out) ?_
        rintro E' r ⟨ht', o, rfl, rfl⟩
        exact ⟨_, rfl, next hp' ht' _⟩
      | datatype hB h1 h2 h3 =>
        rename_i a cs' rs
        obtain ⟨sorts, new, hr, hp'⟩ := block_read hB (by rw [rawBlock, h1]; rfl) hxc hp
        rw [conv_command _ (by simp [declaring]), List.map_cons, List.map_cons, List.map_nil, conv, h2]
        refine reach_loop (step_cmd (moves_datatype ht hB hr) out) ?_
        rintro E' r ⟨ht', o, rfl, rfl⟩
        exact ⟨_, rfl, next hp' ht' _⟩
      | datatypes hB h1 h2 h3 h4 h5 =>
        rename_i ds bodies B
        obtain ⟨sorts, new, hr, hp'⟩ := block_read hB (by rw [rawBlock]; exact h1) hxc hp
        rw [conv_command _ (by simp [declaring]), List.map_cons, List.map_cons, List.map_nil, h2, h3]
        refine reach_loop (step_cmd (moves_datatypes ht hB hr) out) ?_
        rintro E' r ⟨ht', o, rfl, rfl⟩
        exact ⟨_, rfl, next hp' ht' _⟩
      | logic h h1 =>
        rename_i l
        subst h1
        obtain ⟨l', hl, rfl⟩ := Option.map_eq_some_iff.mp (show SmtLib.Syntax.Command.setLogic <$> SmtLib.Syntax.symbol l = some c from hxc)
        obtain ⟨rfl, -⟩ := symbol_ok hl
        have hp' := reads_skip rfl rfl (fun _ => rfl) (fun _ => rfl) hp
        rw [conv_command _ (by simp [declaring]), List.map_cons, List.map_nil, conv]
        refine reach_loop (step_cmd (moves_logic ht (unquote l')) out) ?_
        rintro E' r ⟨ht', o, rfl, rfl⟩
        exact ⟨_, rfl, next hp' (h ▸ ht') _⟩
      | option h =>
        rename_i c' xs'
        obtain ⟨h1, h2⟩ := option_nothing xs' h
        rw [h1, h2]
        rcases option_command h hxc with ⟨k, v, rfl⟩ | ⟨k, v, rfl⟩ <;>
          exact next (reads_skip rfl rfl (fun _ => rfl) (fun _ => rfl) hp) ht out
      | assertion h1 h2 =>
        rename_i y
        obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.mp (show SmtLib.Syntax.Command.assertion <$> SmtLib.Syntax.term y = some c from hxc)
        obtain ⟨F', q, p', he, hq, hs, hp', heq⟩ := reads_assertion hp
        rw [asserted_read] at hq
        have hy := yields_term ht.inside h1 ⟨F, F', hF, ht.real ▸ he, hq⟩
        rw [heq]
        refine reach_loop (i := .term (conv y)) (step_term ht.now hy out) ?_
        rintro E' r ⟨rfl, z, hz, rfl⟩
        refine ⟨_, rfl, (next hp' ht _).mono ?_⟩
        rintro _ out' ⟨rs, h8, h9⟩
        exact ⟨z :: rs, by simp [h8], .assertion hz h9⟩

/-! ## What comes after the `check-sat` -/

theorem run_bind {x : M α} {f : α → M β} {s s' : Telos.Frontend.Elab.State} {b : β} (h : (x >>= f) s = .ok b s') :
    ∃ a s1, x s = .ok a s1 ∧ f a s1 = .ok b s' := by
  change EStateM.bind x f s = _ at h
  unfold EStateM.bind at h
  split at h
  · exact ⟨_, _, ‹_›, h⟩
  · contradiction

theorem run_catch {x : M α} {f : String → M α} {s s' : Telos.Frontend.Elab.State} {a : α} (h : tryCatch x f s = .ok a s') :
    x s = .ok a s' ∨ ∃ e s1, f e s1 = .ok a s' := by
  change EStateM.tryCatch x f s = _ at h
  unfold EStateM.tryCatch at h
  dsimp only at h
  cases hx : x s with
  | ok a1 s1 => rw [hx] at h; exact .inl h
  | error e s1 => rw [hx] at h; exact .inr ⟨_, _, h⟩

/-- A round only adds to what was read. -/
theorem step_adds {i : Input} {out : Out} {s s' : Telos.Frontend.Elab.State} {r : ForInStep Out} (h : step i out s = .ok r s') :
    ∃ l, r = .yield (out ++ l) := by
  unfold step at h
  cases i <;> dsimp only at h <;> generalize Telos.Frontend.Elab.checkAtoms _ = c at h
  · cases c
    · obtain ⟨_, _, h1, -⟩ := run_bind h
      cases h1
    · obtain ⟨n, _, -, h⟩ := run_bind h
      rcases n with _ | n
      · cases h
        exact ⟨#[], by simp⟩
      · obtain ⟨_, _, -, h⟩ := run_bind h
        cases h
        exact ⟨#[.ok n], by simp⟩
  · obtain ⟨p, _, h1, h⟩ := run_bind h
    obtain ⟨_, _, -, h⟩ := run_bind h
    cases h
    rcases run_catch h1 with h1 | ⟨e, _, h1⟩
    · cases c
      · obtain ⟨_, _, h2, -⟩ := run_bind h1
        cases h2
      · obtain ⟨_, _, -, h1⟩ := run_bind h1
        obtain ⟨n, _, -, h1⟩ := run_bind h1
        cases h1
        exact ⟨#[.ok n], by simp⟩
    · cases h1
      exact ⟨#[.error e], by simp⟩

theorem loop_adds : ∀ {is : List Input} {out out' : Out} {s s' : Telos.Frontend.Elab.State}, forIn is out step s = .ok out' s' →
    ∃ l, out'.toList = out.toList ++ l
  | [], out, out', s, s', h => by
    cases h
    exact ⟨[], by simp⟩
  | i :: is, out, out', s, s', h => by
    rw [List.forIn_cons] at h
    obtain ⟨r, s1, hr, h⟩ := run_bind h
    obtain ⟨l, rfl⟩ := step_adds hr
    obtain ⟨l', h'⟩ := loop_adds h
    exact ⟨l.toList ++ l', by simp [h']⟩

/-- Telos has read the first inputs when it comes to the others, and keeps what it read. -/
theorem loop_split : ∀ {is js : List Input} {out out' : Out} {s s' : Telos.Frontend.Elab.State},
    forIn (is ++ js) out step s = .ok out' s' → ∃ out1 s1 l, forIn is out step s = .ok out1 s1 ∧ out'.toList = out1.toList ++ l
  | [], js, out, out', s, s', h => by
    obtain ⟨l, hl⟩ := loop_adds h
    exact ⟨out, s, l, rfl, hl⟩
  | i :: is, js, out, out', s, s', h => by
    rw [List.cons_append, List.forIn_cons] at h
    obtain ⟨r, s1, hr, h⟩ := run_bind h
    obtain ⟨l, rfl⟩ := step_adds hr
    obtain ⟨out1, s2, l', h1, h2⟩ := loop_split h
    refine ⟨out1, s2, l', ?_, h2⟩
    rw [List.forIn_cons]
    change EStateM.bind (step i out) _ s = _
    unfold EStateM.bind
    rw [hr]
    exact h1

end Noesis.TelosInputs
