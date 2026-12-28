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
      !["forall", "exists", "seq.empty", "set.empty", "and", "or", "+", "*"].contains (key x)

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

/-- The names in `bound` and those of the variables. -/
def okVars (bound : Bound) : List Sexp → Option Bound
  | [] => some bound
  | .expr [.atom a, s] :: vs =>
    match symbolName a with
    | some x => if okBind a && bound.allows x && okSort s && clear s then okVars (bound.bind x) vs else none
    | none => none
  | _ => none

/-- `(_ bv5 32)` and `(_ char #x41)`. -/
def okConstant : List Sexp → Bool
  | [.atom f, .atom i] =>
    match symbolName f with
    | some x => canon (unquote f) == x && !indexedNames.contains x &&
        !["divisible", "is", "update"].contains x && unquote i == i
    | none => false
  | _ => false

def okIndexed (f : String) : Bool :=
  match symbolName f with
  | some x => canon (unquote f) == x && indexedNames.contains x
  | none => false

/-- `(_ divisible n)`. Telos reads it by the word, and takes `n` for an argument. -/
def okDivisible (f : String) : List Sexp → Bool
  | [.atom i] => unquote f == "divisible" && symbolName f == some "divisible" && okName f && (SmtLib.numeralValue i).isSome
  | _ => false

/-- `(_ is C)` and `(_ update s)` -/
def okUse (f : String) : List Sexp → Bool
  | [.atom c] =>
    match symbolName f with
    | some x => canon (unquote f) == x && (x == "is" || x == "update") && (symbolName c).isSome && okName c
    | none => false
  | _ => false

/-- The sequence and the set without elements. -/
def empties : List String := ["seq.empty", "set.empty"]

/-- `(as seq.empty (Seq T))` and `(as set.empty (Set T))`. -/
def okEmpty : List Sexp → Bool
  | [.atom f, .expr ys] => empties.contains f && key f == f && okSort (.expr ys)
  | _ => false

/-- `(as c S)` for the constructor `c` of the datatype `S`. -/
def okAscribed : List Sexp → Bool
  | [.atom f, y] =>
    match symbolName f with
    | some x => okName f && !empties.contains x && okSort y
    | none => false
  | _ => false

/-- Words that Telos reads in a way of their own at the start of a term. -/
def specials : List String := ["_", "as", "let", "forall", "exists", "lambda", "!"]

mutual

/-- A term that the theorem covers. `bound` has the names of the enclosing quantifiers. -/
def okTerm (bound : Bound) : Sexp → Bool
  | .atom a => (symbolName a).isNone || okSymbol a
  | .expr (.atom h :: args) =>
    if h = "let" then okLet bound args
    else if h = "forall" ∨ h = "exists" then okQuantifier bound args
    else if h = "_" then okConstant args
    else if h = "as" then okEmpty args || okAscribed args
    else !specials.contains (unquote h) && okSymbol h && okTerms bound args
  | .expr (.expr (.atom u :: .atom f :: is) :: args) =>
    (u == "_" && (okIndexed f || okUse f is || okDivisible f is) || u == "as" && okAscribed (.atom f :: is)) && okTerms bound args
  | _ => false

def okTerms (bound : Bound) : List Sexp → Bool
  | [] => true
  | x :: xs => okTerm bound x && okTerms bound xs

def okLet (bound : Bound) : List Sexp → Bool
  | [.expr bs, t] => okBindings bound bs && okTerm bound.close t
  | _ => false

def okBindings (bound : Bound) : List Sexp → Bool
  | [] => true
  | .expr [.atom a, t] :: bs => okBind a && okTerm bound t && okBindings bound bs
  | _ => false

def okQuantifier (bound : Bound) : List Sexp → Bool
  | [.expr vs, .expr (.atom "!" :: t :: as)] =>
    match okVars bound vs with
    | some bound' => okTerm bound' t && okNotes bound' as
    | none => false
  | [.expr vs, t] =>
    match okVars bound vs with
    | some bound' => okTerm bound' t
    | none => false
  | _ => false

/-- Annotations of the body of a quantifier. Both read the terms in them. -/
def okNotes (bound : Bound) : List Sexp → Bool
  | [] => true
  | .atom k :: .expr ps :: as =>
    (if k = ":pattern" then same (conv (.expr ps)) (.expr (ps.map conv)) && okTerms bound ps
      else k == ":no-pattern" && okTerm bound (.expr ps)) && okNotes bound as
  | .atom k :: .atom a :: as =>
    (if k = ":no-pattern" then okTerm bound (.atom a)
      else [":qid", ":skolemid", ":weight"].contains k && ![":pattern", ":no-pattern"].contains a) && okNotes bound as
  | _ => false

end

mutual

/-- The names of the variables that the quantifiers of a term bind. -/
def quantified : Sexp → List String
  | .atom _ => []
  | .expr xs => binds xs ++ quantifiedAll xs

def quantifiedAll : List Sexp → List String
  | [] => []
  | x :: xs => quantified x ++ quantifiedAll xs

/-- Those of the quantifier that has the parts `xs`, if it is one. -/
def binds : List Sexp → List String
  | [.atom h, .expr vs, _] => if h = "forall" ∨ h = "exists" then vs.filterMap fun
      | .expr [.atom a, _] => symbolName a
      | _ => none
    else []
  | _ => []

end

theorem quantified_mem {xs : List Sexp} {x : Sexp} (hx : x ∈ xs) : ∀ y ∈ quantified x, y ∈ quantified (.expr xs) := by
  have : ∀ {xs : List Sexp}, x ∈ xs → ∀ y ∈ quantified x, y ∈ quantifiedAll xs := by
    intro xs hx y hy
    induction xs with
    | nil => simp at hx
    | cons z xs ih =>
      rw [quantifiedAll, List.mem_append]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inl hy
      · exact .inr (ih hx)
  intro y hy
  rw [quantified, List.mem_append]
  exact .inr (this hx y hy)

theorem allows_closed {b : Bound} (hb : b.again = false) (x : String) : b.allows x = true ↔ x ∉ b.all := by
  simp [Bound.allows, Bound.all, hb, and_comm]

theorem allows_fixed {b : Bound} {x : String} (h : b.allows x = true) : x ∉ b.fixed := by
  simp only [Bound.allows, Bool.and_eq_true, Bool.not_eq_true'] at h
  simpa using h.1

theorem okVars_keeps : ∀ {vs : List Sexp} {b b' : Bound}, okVars b vs = some b' → b'.again = b.again ∧ ∀ y ∈ b.all, y ∈ b'.all
  | [], b, b', h => by obtain rfl := Option.some.inj h; exact ⟨rfl, fun _ h => h⟩
  | w :: ws, b, b', h => by
    unfold okVars at h
    split at h
    · contradiction
    · rename_i heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      split at h <;> try contradiction
      split at h <;> try contradiction
      have ⟨h1, h2⟩ := okVars_keeps h
      exact ⟨h1, fun y hy => h2 y (List.mem_cons_of_mem _ hy)⟩
    · contradiction

theorem okVars_more : ∀ {vs : List Sexp} {bound bound' more : Bound}, bound.again = false → more.again = false →
    okVars bound vs = some bound' →
    (∀ y ∈ more.all, y ∈ bound.all ∨ ∀ a s, .expr [.atom a, s] ∈ vs → symbolName a ≠ some y) →
    ∃ more', okVars more vs = some more' ∧ ∀ y ∈ more'.all, y ∈ bound'.all ∨ y ∈ more.all
  | [], bound, bound', more, _, _, h, _ => ⟨more, rfl, fun _ h => .inr h⟩
  | v :: vs, bound, bound', more, hb, hb', h, hm => by
    unfold okVars at h ⊢
    split at h
    · contradiction
    · rename_i a s vs' heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      split at h <;> try contradiction
      rename_i x hx
      split at h <;> try contradiction
      rename_i hok
      simp only [Bool.and_eq_true] at hok
      have hn : more.allows x = true := by
        rw [allows_closed hb']
        intro hc
        rcases hm x hc with h1 | h1
        · exact (allows_closed hb x).mp hok.1.1.2 h1
        · exact h1 a s (by simp) hx
      have hok' : (okBind a && more.allows x && okSort s && clear s) = true := by
        simp only [Bool.and_eq_true]
        exact ⟨⟨⟨hok.1.1.1, hn⟩, hok.1.2⟩, hok.2⟩
      obtain ⟨more', h2, h3⟩ := okVars_more (more := more.bind x) (bound := bound.bind x) hb hb' h (by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact .inl List.mem_cons_self
        · rcases hm y hy with h1 | h1
          · exact .inl (List.mem_cons_of_mem _ h1)
          · exact .inr fun a s ha => h1 a s (List.mem_cons_of_mem _ ha))
      refine ⟨more', by rw [hok']; exact h2, fun y hy => ?_⟩
      rcases h3 y hy with h4 | h4
      · exact .inl h4
      · rcases List.mem_cons.mp h4 with rfl | h4
        · exact .inl ((okVars_keeps h).2 _ List.mem_cons_self)
        · exact .inr h4
    · contradiction

/-- A term that is covered stays so where more names are bound, if it binds none of them. -/
def More (t : Sexp) : Prop := ∀ {bound more : Bound}, bound.again = false → more.again = false → okTerm bound t = true →
  (∀ y ∈ more.all, y ∈ bound.all ∨ y ∉ quantified t) → okTerm more t = true

section

variable {bound more : Bound} (hb : bound.again = false) (hb' : more.again = false)
include hb hb'

theorem okTerms_more : ∀ {xs : List Sexp}, (∀ x ∈ xs, More x) → okTerms bound xs = true →
    (∀ y ∈ more.all, y ∈ bound.all ∨ ∀ x ∈ xs, y ∉ quantified x) → okTerms more xs = true
  | [], _, _, _ => rfl
  | x :: xs, h, hok, hm => by
    rw [okTerms, Bool.and_eq_true] at hok ⊢
    exact ⟨h x (by simp) hb hb' hok.1 fun y hy => (hm y hy).imp_right fun h => h x (by simp),
      okTerms_more (fun x hx => h x (by simp [hx])) hok.2 fun y hy => (hm y hy).imp_right fun h x hx => h x (by simp [hx])⟩

theorem okBindings_more : ∀ {bs : List Sexp},
    (∀ b ∈ bs, ∀ a t, b = .expr [a, t] → More t) → okBindings bound bs = true →
    (∀ y ∈ more.all, y ∈ bound.all ∨ ∀ b ∈ bs, y ∉ quantified b) → okBindings more bs = true
  | [], _, _, _ => rfl
  | b :: bs, h, hok, hm => by
    unfold okBindings at hok
    split at hok
    · contradiction
    · rename_i a t bs' heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      simp only [Bool.and_eq_true] at hok
      rw [okBindings]
      simp only [Bool.and_eq_true]
      exact ⟨⟨hok.1.1, h _ List.mem_cons_self (.atom a) t rfl hb hb' hok.1.2 fun y hy => (hm y hy).imp_right fun h1 h2 =>
        h1 (.expr [.atom a, t]) List.mem_cons_self (quantified_mem (List.mem_cons_of_mem _ List.mem_cons_self) y h2)⟩, okBindings_more (fun b hc => h b (by simp [hc])) hok.2
          fun y hy => (hm y hy).imp_right fun h b hc => h b (by simp [hc])⟩
    · contradiction

theorem okNotes_more : ∀ {as : List Sexp}, (∀ x, sizeOf x < sizeOf as → More x) → okNotes bound as = true →
    (∀ y ∈ more.all, y ∈ bound.all ∨ ∀ x ∈ as, y ∉ quantified x) → okNotes more as = true
  | [], _, _, _ => rfl
  | [_], _, hok, _ => by simp [okNotes] at hok
  | a :: v :: as, h, hok, hm => by
    have hrest : okNotes bound as = true → okNotes more as = true := fun hok =>
      okNotes_more (fun x hx => h x (by simp only [List.cons.sizeOf_spec]; omega)) hok
        fun y hy => (hm y hy).imp_right fun h x hx => h x (by simp [hx])
    have hv : okTerm bound v = true → okTerm more v = true := fun hok =>
      h v (by simp only [List.cons.sizeOf_spec]; omega) hb hb' hok fun y hy => (hm y hy).imp_right fun h => h v (by simp)
    unfold okNotes at hok
    split at hok
    · contradiction
    · rename_i k ps as' heq
      obtain ⟨rfl, h1⟩ := List.cons.inj heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj h1
      rw [Bool.and_eq_true] at hok
      rw [okNotes, Bool.and_eq_true]
      refine ⟨?_, hrest hok.2⟩
      have hok := hok.1
      split at hok
      · rename_i hk
        rw [ite_eq_left hk]
        rw [Bool.and_eq_true] at hok ⊢
        refine ⟨hok.1, okTerms_more hb hb' (fun x hx => h x ?_) hok.2 fun y hy => (hm y hy).imp_right fun h x hx h' =>
          h (.expr ps) (by simp) (quantified_mem hx y h')⟩
        have := List.sizeOf_lt_of_mem hx
        simp only [List.cons.sizeOf_spec, Sexp.expr.sizeOf_spec]
        omega
      · rename_i hk
        rw [ite_eq_right hk]
        rw [Bool.and_eq_true] at hok ⊢
        exact ⟨hok.1, hv hok.2⟩
    · rename_i k a as' heq
      obtain ⟨rfl, h1⟩ := List.cons.inj heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj h1
      rw [Bool.and_eq_true] at hok
      rw [okNotes, Bool.and_eq_true]
      refine ⟨?_, hrest hok.2⟩
      have hok := hok.1
      split at hok
      · rename_i hk
        rw [ite_eq_left hk]
        exact hv hok
      · rename_i hk
        rw [ite_eq_right hk]
        exact hok
    · contradiction

end

theorem okTerm_below : ∀ (n : Nat) (t : Sexp), sizeOf t < n → More t
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, t, hn => by
    have ih := okTerm_below n
    intro hb hb' hok hm
    rename_i bound more
    rcases t with a | (_ | ⟨h | ys, xs⟩)
    · rw [okTerm] at hok ⊢
      exact hok
    · simp [okTerm] at hok
    · have hsize : ∀ x ∈ xs, sizeOf x < n := by
        intro x hx
        have := List.sizeOf_lt_of_mem hx
        simp only [Sexp.expr.sizeOf_spec, List.cons.sizeOf_spec] at hn
        omega
      have hin : ∀ y ∈ more.all, y ∈ bound.all ∨ ∀ x ∈ xs, y ∉ quantified x := fun y hy => (hm y hy).imp_right fun h x hx h' =>
        h (quantified_mem (by simp [hx]) y h')
      rw [okTerm] at hok ⊢
      split
      · rename_i h1
        rw [ite_eq_left h1] at hok
        unfold okLet at hok
        split at hok <;> try contradiction
        rename_i bs t
        rw [Bool.and_eq_true] at hok
        rw [okLet, Bool.and_eq_true]
        refine ⟨okBindings_more hb hb' (fun b hc a t h => ih t ?_) hok.1 fun y hy => (hin y hy).imp_right fun h b hc h' =>
          h _ (by simp) (quantified_mem hc y h'), ih t (hsize _ (by simp)) rfl rfl hok.2 fun y hy => (hin y hy).imp_right
            fun h => h _ (by simp)⟩
        have h2 := hsize _ List.mem_cons_self
        have h3 := List.sizeOf_lt_of_mem hc
        subst h
        simp only [Sexp.expr.sizeOf_spec, List.cons.sizeOf_spec] at h2 h3
        omega
      · rename_i h1
        rw [ite_eq_right h1] at hok
        split
        · rename_i h2
          rw [ite_eq_left h2] at hok
          have hvars : ∀ {vs : List Sexp} {t : Sexp} {bound'}, xs = [.expr vs, t] → okVars bound vs = some bound' →
              ∃ more', okVars more vs = some more' ∧ ∀ y ∈ more'.all, y ∈ bound'.all ∨ y ∉ quantified t := by
            rintro vs t bound' rfl hv
            obtain ⟨more', h3, h4⟩ := okVars_more hb hb' hv fun y hy => (hm y hy).imp_right fun h a s ha hs => h (by
              rw [quantified, binds, ite_eq_left h2, List.mem_append]
              exact .inl (List.mem_filterMap.mpr ⟨_, ha, hs⟩))
            refine ⟨more', h3, fun y hy => ?_⟩
            rcases h4 y hy with h5 | h5
            · exact .inl h5
            · rcases hin y h5 with h6 | h6
              · exact .inl ((okVars_keeps hv).2 y h6)
              · exact .inr (h6 _ (by simp))
          unfold okQuantifier at hok
          split at hok <;> try contradiction
          · -- With annotations.
            rename_i vs t as
            split at hok <;> try contradiction
            rename_i bound' hv
            obtain ⟨more', h3, h4⟩ := hvars rfl hv
            rw [Bool.and_eq_true] at hok
            rw [okQuantifier, h3]
            have hs := hsize (.expr (.atom "!" :: t :: as)) (by simp)
            simp only [Sexp.expr.sizeOf_spec, List.cons.sizeOf_spec] at hs
            have hb := (okVars_keeps hv).1.trans hb
            have hb' := (okVars_keeps h3).1.trans hb'
            exact Bool.and_eq_true_iff.mpr ⟨ih t (by omega) hb hb' hok.1 fun y hy => (h4 y hy).imp_right fun h5 h6 =>
              h5 (quantified_mem (by simp) y h6), okNotes_more hb hb' (fun x hx => ih x (by omega)) hok.2 fun y hy =>
                (h4 y hy).imp_right fun h5 x hx h6 => h5 (quantified_mem (by simp [hx]) y h6)⟩
          · rename_i vs t hne
            split at hok <;> try contradiction
            rename_i bound' hv
            obtain ⟨more', h3, h4⟩ := hvars rfl hv
            rw [okQuantifier, h3]
            · exact ih t (hsize _ (by simp)) ((okVars_keeps hv).1.trans hb) ((okVars_keeps h3).1.trans hb') hok h4
            · exact hne
        · rename_i h2
          rw [ite_eq_right h2] at hok
          split
          · rename_i h3
            rwa [ite_eq_left h3] at hok
          · rename_i h3
            rw [ite_eq_right h3] at hok
            split
            · rename_i h4
              rwa [ite_eq_left h4] at hok
            rename_i h4
            rw [ite_eq_right h4] at hok
            rw [Bool.and_eq_true] at hok ⊢
            exact ⟨hok.1, okTerms_more hb hb' (fun x hx => ih x (hsize x hx)) hok.2 hin⟩
    · have hin : ∀ y ∈ more.all, y ∈ bound.all ∨ ∀ x ∈ xs, y ∉ quantified x := fun y hy => (hm y hy).imp_right fun h x hx h' =>
        h (quantified_mem (by simp [hx]) y h')
      have hsize : ∀ x ∈ xs, sizeOf x < n := by
        intro x hx
        have := List.sizeOf_lt_of_mem hx
        simp only [Sexp.expr.sizeOf_spec, List.cons.sizeOf_spec] at hn
        omega
      unfold okTerm at hok ⊢
      split at hok <;> try contradiction
      · rename_i heq; simp at heq
      · rename_i u f is args heq
        obtain ⟨h1, rfl⟩ := List.cons.inj (Sexp.expr.inj heq)
        obtain rfl := Sexp.expr.inj h1
        rw [Bool.and_eq_true] at hok ⊢
        exact ⟨hok.1, okTerms_more hb hb' (fun x hx => ih x (hsize x hx)) hok.2 hin⟩

theorem okTerm_more (t : Sexp) : More t := okTerm_below _ t (Nat.lt_succ_self _)

theorem okTerms_mem {bound : Bound} : ∀ {xs : List Sexp}, okTerms bound xs = true → ∀ x ∈ xs, okTerm bound x = true
  | [], _, x, hx => by simp at hx
  | y :: ys, h, x, hx => by
    rw [okTerms, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact okTerms_mem h.2 x hx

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

variable {W : Whole} {E : Env W} {scope : SortScope} {sc : LogosTheories.Scope} {l : Telos.Frontend.Elab.Scope}
  {bound : Bound}

/-- Telos keeps the variables of quantifiers by their name and the text of their sort. The variable
kept is right for that text now, and after more sorts are declared. -/
def Cached (W : Whole) (scope : SortScope) (k : String × String) (n : Node) : Prop :=
  ∃ T, n = .boundVar k.1 T ∧ ∀ scope', Later W scope scope' → ∀ x s s' T', clear x = true → okSort x = true →
    k.2 = sexpText (conv x) → SmtLib.Syntax.sort x = some s → Expands scope' s s' →
      LogosTheories.readSort s' = some T' → T.asTy = T'

theorem Cached.later {scope' : SortScope} {k : String × String} {n : Node} (h : Cached W scope k n)
    (hl : Later W scope scope') : Cached W scope' k n :=
  let ⟨T, h1, h2⟩ := h
  ⟨T, h1, fun s' hs => h2 s' (hl.trans hs)⟩

theorem lit_inj {x y : String} (h : native_string_lit x = native_string_lit y) : x = y := by
  apply String.toList_injective
  refine List.map_injective_iff.mpr ?_ h
  intro c d hcd
  exact Char.ext (UInt32.toNat_inj.mp hcd)

theorem okBind_ok {a : String} (h : okBind a = true) : ∃ x, symbolName a = some x ∧ NameOk a x ∧
    Telos.Frontend.Elab.literal (key x) = none ∧ look (key x) = [] ∧
      key x ∉ ["forall", "exists", "seq.empty", "set.empty", "and", "or", "+", "*"] := by
  unfold okBind at h
  split at h
  · contradiction
  · rename_i x hx
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff, Bool.not_eq_true'] at h
    exact ⟨x, hx, okName_ok h.1.1.1 hx, h.1.1.2, h.1.2, by simpa using h.2⟩

theorem word_reserved {w : String} (h : w ∈ ["forall", "exists", "seq.empty", "set.empty"]) :
    w ∈ ["forall", "exists", "seq.empty", "set.empty", "and", "or", "+", "*"] :=
  List.mem_append_left ["and", "or", "+", "*"] h

/-- The scopes of a term, with what quantifiers need. -/
structure Inside (E : Env W) (scope : SortScope) (sc : LogosTheories.Scope) (l : Telos.Frontend.Elab.Scope)
    (bound : Bound) : Prop extends InScope E scope sc l bound where
  cached : ∀ x s n, E.bvars (x, s, E.commands) n ↔ Cached W scope (x, s) n
  words : ∀ w ∈ ["forall", "exists", "seq.empty", "set.empty"], meanings E l w = []

/-- What a scope means does not depend on what Telos keeps for `let` and definitions. -/
theorem Inside.congr {l' : Telos.Frontend.Elab.Scope} (h : Inside E scope sc l bound) (h1 : l'.bindings = l.bindings)
    (h2 : l'.binders = l.binders) (h3 : bound.again = true → l'.args = l.args ∧ l'.lets = l.lets) :
    Inside E scope sc l' bound := by
  have hm : ∀ k, meanings E l' k = meanings E l k := fun k => by unfold meanings; rw [h1]
  exact {
    sorts := h.sorts
    items := fun x hx => by rw [hm]; exact h.items x hx
    names := fun k hk => h.names k (by rwa [hm] at hk)
    operators := fun x hx i hi => by rw [hm]; exact h.operators x hx i hi
    parts := h.parts
    uses := h.uses
    ascribed := h.ascribed
    readable := h.readable
    terms := fun k e he => h.terms k e (by rwa [h1] at he)
    binders := fun v hv => h.binders v (by rwa [h2] at hv)
    vars := h.vars
    again := fun ha => by rw [(h3 ha).1, (h3 ha).2]; exact h.again ha
    macros := fun x hx u ps re b he => by rw [h2]; exact h.macros x hx u ps re b (by rwa [hm] at he)
    cached := h.cached
    words := fun w hw => by rw [hm]; exact h.words w hw }

theorem _root_.Noesis.TelosAtoms.Same.meanings {E E' : Env W} (h : Same E.commands E E') (l : Telos.Frontend.Elab.Scope) (k : String) :
    meanings (E'.view E.commands) l k = meanings E l k := by
  unfold TelosAtoms.meanings
  rw [show entries (E'.view E.commands).globals (E'.view E.commands).commands k = entries E.globals E.commands k from
    h.entries _ (Nat.le_refl _) k]

/-- What a scope means for a text stays so after later commands. -/
theorem Inside.view {E' : Env W} (h : Inside E scope sc l bound) (hs : Same E.commands E E') :
    Inside (E'.view E.commands) scope sc l bound := by
  have hm := hs.meanings l
  have hsort : sortOf (E'.view E.commands) = sortOf E := by
    funext k
    unfold sortOf
    rw [show entries (E'.view E.commands).globals (E'.view E.commands).commands k = entries E.globals E.commands k from
      hs.entries _ (Nat.le_refl _) k]
  exact {
    sorts := hsort ▸ h.sorts
    items := fun x hx => by rw [hm]; exact h.items x hx
    names := fun k hk => h.names k (by rwa [hm] at hk)
    operators := fun x hx i hi => by rw [hm]; exact h.operators x hx i hi
    parts := fun hf k e he => by
      rw [show entries (E'.view E.commands).globals (E'.view E.commands).commands k = entries E.globals E.commands k from
        hs.entries _ (Nat.le_refl _) k] at he
      exact h.parts hf k e he
    uses := fun u x hx i hi => by
      rw [show entries (E'.view E.commands).globals (E'.view E.commands).commands (key x) =
        entries E.globals E.commands (key x) from hs.entries _ (Nat.le_refl _) _]
      exact h.uses u x hx i hi
    ascribed := fun x hx y i hi => by
      rw [show entries (E'.view E.commands).globals (E'.view E.commands).commands (key x) =
        entries E.globals E.commands (key x) from hs.entries _ (Nat.le_refl _) _]
      exact h.ascribed x hx y i hi
    readable := h.readable
    terms := h.terms
    binders := h.binders
    vars := h.vars
    again := h.again
    macros := fun x hx u ps re b he => by
      obtain ⟨k, f, names, h1, h2, h3⟩ := h.macros x hx u ps re b (by rwa [hm] at he)
      refine ⟨k, f, names, h1, h2.later (E' := E'.view E.commands) ?_ (Nat.le_refl _), h3⟩
      exact ⟨hs.real, hs.entries, hs.bvars, hs.expansions⟩
    cached := fun x s n => (hs.bvars _ (Nat.le_refl _) x s n).trans (h.cached x s n)
    words := fun w hw => by rw [hm]; exact h.words w hw }

theorem meanings_insert (k k' : String) (e : Entry) :
    meanings E (l.insert k e) k' = if k = k' then [e] else meanings E l k' := by
  unfold meanings Telos.Frontend.Elab.Scope.insert
  dsimp only
  rw [find_insert]
  by_cases h : k = k'
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

theorem lookup_new {γ : Type} {x y : String} {c : γ} {cs : List (String × γ)} (h : y ≠ x) :
    ((x, c) :: cs).lookup y = cs.lookup y := by
  rw [List.lookup_cons, beq_eq_false_iff_ne.mpr h]

/-- Bring a name into scope for both. -/
theorem Inside.insert {a x : String} {i : Item} {n : Node} {sc' : LogosTheories.Scope} (h : Inside E scope sc l bound)
    (ha : NameOk a x) (hl : Telos.Frontend.Elab.literal (key x) = none) (ho : look (key x) = [])
    (hw : key x ∉ ["forall", "exists", "seq.empty", "set.empty", "and", "or", "+", "*"]) (hi : Stands W [.term n] (some i))
    (hs : sc'.items = (x, i) :: sc.items) (hv : sc'.binders = sc.binders)
    (hr : bound.again = true → sc'.replaced = sc.replaced) :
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
  operators y hy' j hy := by
    rw [hs, List.lookup_cons] at hy
    by_cases hxy : y = x
    · subst hxy; exact .inl ho
    · rw [beq_eq_false_iff_ne.mpr hxy] at hy
      rw [meanings_insert, ite_eq_right fun hk => hxy (key_inj ha.name hy' hk).symm]
      exact h.operators y hy' j hy
  parts := h.parts
  uses u y hy j hj := by
    rw [hs, List.lookup_cons, beq_eq_false_iff_ne.mpr (use_ne ha.name)] at hj
    exact h.uses u y hy j hj
  ascribed y hy z j hj := by
    rw [hs, List.lookup_cons, beq_eq_false_iff_ne.mpr (name_ascribed ha.name).symm] at hj
    exact h.ascribed y hy z j hj
  readable := h.readable
  terms k e he := by
    unfold Telos.Frontend.Elab.Scope.insert at he
    dsimp only at he
    rw [find_insert] at he
    split at he
    · exact ⟨n, (Option.some.inj he).symm⟩
    · exact h.terms k e he
  binders := h.binders
  vars := hv ▸ h.vars
  again ha := by rw [hr ha]; exact h.again ha
  macros y hy u ps re b he := by
    rw [meanings_insert] at he
    split at he
    · simp at he
    · rename_i hk
      rw [hv, hs, lookup_new (fun h => hk (by rw [h]))]
      exact h.macros y hy u ps re b he
  cached := h.cached
  words w hw' := by
    rw [meanings_insert, ite_eq_right]
    · exact h.words w hw'
    · rintro rfl
      exact hw (word_reserved hw')

/-- Bring a variable into scope for both. -/
theorem Inside.binder {x : String} {T : TypeNode} {U : SmtType} {sc' : LogosTheories.Scope} {l' : Telos.Frontend.Elab.Scope}
    (h : Inside E scope sc l bound) (hx : x ∉ bound.fixed) (hi : sc'.items = sc.items)
    (hs : sc'.binders = (native_string_lit x, U) :: sc.binders) (h1 : l'.bindings = l.bindings)
    (h2 : l'.binders = l.binders.insert ⟨.boundVar x T⟩) (h3 : l'.args = l.args) (h3' : l'.lets = l.lets)
    (hr : sc'.replaced = sc.replaced) : Inside E scope sc' l' (bound.bind x) := by
  have hm : ∀ k, meanings E l' k = meanings E l k := fun k => by unfold meanings; rw [h1]
  have hkeys : ∀ v, l'.binders.contains v = true → v = ⟨.boundVar x T⟩ ∨ l.binders.contains v = true := by
    intro v hv
    rw [h2] at hv
    rcases Std.HashSet.mem_insert.mp (Std.HashSet.contains_iff_mem.mp hv) with hv | hv
    · exact .inl (eq_of_beq hv).symm
    · exact .inr (Std.HashSet.contains_iff_mem.mpr hv)
  exact {
    sorts := h.sorts
    items := fun y hy => by rw [hm, hi]; exact h.items y hy
    names := fun k hk => h.names k (by rwa [hm] at hk)
    operators := fun y hy j h' => by rw [hm]; exact h.operators y hy j (by rwa [hi] at h')
    parts := h.parts
    uses := hi ▸ h.uses
    ascribed := hi ▸ h.ascribed
    readable := h.readable
    terms := fun k e he => h.terms k e (by rwa [h1] at he)
    binders := fun v hv => by
      rcases hkeys v hv with rfl | hv
      · exact ⟨x, List.mem_cons_self, T, rfl⟩
      · obtain ⟨y, hy, h3⟩ := h.binders v hv
        exact ⟨y, List.mem_cons_of_mem _ hy, h3⟩
    vars := fun v hv => by
      rw [hs] at hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨x, List.mem_cons_self, rfl⟩
      · obtain ⟨y, hy, h3⟩ := h.vars v hv
        exact ⟨y, List.mem_cons_of_mem _ hy, h3⟩
    again := fun ha => by rw [h3, h3', hr]; exact h.again ha
    macros := fun y hy u ps re b he => by
      obtain ⟨k, f, names, h3, h4, h5, ⟨B, h6, h7⟩, ⟨B', h8, h9⟩⟩ := h.macros y hy u ps re b (by rwa [hm] at he)
      have hn : x ∉ names := fun h => hx (h5 x h)
      refine ⟨k, f, names, hi ▸ h3, h4, h5, ⟨x :: B, ?_, fun v hv => ?_⟩,
        ⟨x :: B', ?_, fun v hv => ?_⟩⟩
      · simpa using ⟨hn, h6⟩
      · rw [hs] at hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨x, by simp, rfl⟩
        · obtain ⟨z, hz, h⟩ := h7 v hv
          exact ⟨z, List.mem_cons_of_mem _ hz, h⟩
      · simpa using ⟨hn, h8⟩
      · rcases hkeys v hv with rfl | hv
        · exact ⟨x, by simp, T, rfl⟩
        · obtain ⟨z, hz, h⟩ := h9 v hv
          exact ⟨z, List.mem_cons_of_mem _ hz, h⟩
    cached := h.cached
    words := fun w hw => by rw [hm]; exact h.words w hw }

theorem Inside.close (h : Inside E scope sc l bound) : Inside E scope sc l bound.close where
  sorts := h.sorts
  items := h.items
  names := h.names
  operators := h.operators
  parts := h.parts
  uses := h.uses
  ascribed := h.ascribed
  readable := h.readable
  terms := h.terms
  binders := h.binders
  vars := h.vars
  again ha := by contradiction
  macros := h.macros
  cached := h.cached
  words := h.words

/-- Outside of any quantifier no term has a variable. -/
theorem Inside.outer {items : List (String × Item)} {taken : List String}
    (h : Inside E scope { items } {} (taken : Bound)) : Inside E scope { items } {} (outer taken) where
  sorts := h.sorts
  items := h.items
  names := h.names
  operators := h.operators
  parts := h.parts
  uses := h.uses
  ascribed := h.ascribed
  readable := h.readable
  terms := h.terms
  binders := h.binders
  vars := h.vars
  again _ := ⟨rfl, rfl, rfl⟩
  macros := h.macros
  cached := h.cached
  words := h.words

theorem Inside.letE {a x : String} {n : Node} {r : Read} (hb : bound.again = false) (h : Inside E scope sc l bound) (ha : NameOk a x)
    (hl : Telos.Frontend.Elab.literal (key x) = none) (ho : look (key x) = [])
    (hw : key x ∉ ["forall", "exists", "seq.empty", "set.empty", "and", "or", "+", "*"]) (hn : Shows n r) (fs : List LogosTheories.Variable) :
    Inside E scope { sc with items := (x, .term r) :: sc.items, replaced := fs } (l.insertLet (key x) n) bound := by
  refine (h.insert ha hl ho hw (i := .term r) (n := n) (sc' :=
    { sc with items := (x, .term r) :: sc.items, replaced := fs }) ⟨n, rfl, hn⟩ rfl rfl
      (by simp [hb])).congr ?_ ?_ (by simp [hb]) <;>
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
    (hw : key x ∉ ["forall", "exists", "seq.empty", "set.empty", "and", "or", "+", "*"]) (hx : bound.allows x = true)
    (hb : sc.bind x T.asTy = some (v, sc')) : v = native_string_lit x ∧
      Inside E scope sc' { l.insert (key x) (.term (.boundVar x T)) with
        binders := l.binders.insert ⟨.boundVar x T⟩ } (bound.bind x) := by
  have hf : sc.variableFor x T.asTy = (native_string_lit x, T.asTy) := by
    unfold LogosTheories.Scope.variableFor
    rw [ite_eq_right (by decide)]
    have : (sc.binders.contains (native_string_lit x, T.asTy) && sc.replaced.contains (native_string_lit x, T.asTy)) = false := by
      cases ha : bound.again with
      | true => rw [(h.again ha).2.2]; simp
      | false =>
        rw [Bool.and_eq_false_iff]
        refine .inl (Bool.eq_false_iff.mpr fun hc => ?_)
        obtain ⟨y, hy, he⟩ := h.vars _ (by simpa using hc)
        exact (allows_closed ha x).mp hx (lit_inj he ▸ hy)
    dsimp only
    rw [this, ite_eq_right (by simp)]
  unfold LogosTheories.Scope.bind at hb
  rw [hf] at hb
  dsimp only at hb
  split at hb <;> try contradiction
  obtain ⟨rfl, hsc⟩ := Prod.mk.inj (Option.some.inj hb)
  refine ⟨rfl, ?_⟩
  have hst : Stands W [.term (.boundVar x T)] (some (.value ⟨.Var (native_string_lit x) T.asTy, T.asTy,
      [(native_string_lit x, T.asTy)], 1⟩)) :=
    ⟨.boundVar x T, rfl, .inl ⟨x, T, .inr rfl⟩, var_shows _⟩
  have h2 := h.insert (sc' := { sc with items := sc'.items }) ha hl ho hw hst (by rw [← hsc]) rfl fun _ => rfl
  exact h2.binder (allows_fixed hx) rfl (by rw [← hsc]) rfl rfl rfl rfl (by rw [← hsc]; exact ite_eq_left rfl)

end Noesis.TelosScopes
