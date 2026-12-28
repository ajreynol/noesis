import TelosVariables
import TelosTesters
import TelosAscriptions

/-!
# Telos reads the right terms

`yields_term` compares Telos's reader of terms with Noesis's, for the terms that `okTerm` accepts.
-/

namespace Noesis.TelosTerms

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
open TelosTables (Keeps)
open TelosApplications TelosTesters TelosConstants TelosQuantifiers TelosScopes TelosVariables

attribute [local instance] TelosTheories.style

variable {W : Whole} {E : Env W} {scope : SortScope} {sc : LogosTheories.Scope} {l : Telos.Frontend.Elab.Scope}
  {bound : Bound}

/-! ## The shape of a term -/

theorem term_app {f : String} {xs : List Sexp} {F : Expr} (hf : f ∉ ["let", "forall", "exists", "!", "_", "as"])
    (h : SmtLib.Syntax.term (.expr (.atom f :: xs)) = some F) :
    ∃ es, F = .app f es ∧ xs ≠ [] ∧ SmtLib.Syntax.symbol f = some f ∧ SmtLib.Syntax.terms xs = some es := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hf
  unfold SmtLib.Syntax.term at h
  split at h <;> rename_i heq <;> simp only [Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq, reduceCtorEq,
    false_and] at heq
  · exact absurd heq.1 hf.1
  · exact absurd heq.1 hf.2.1
  · exact absurd heq.1 hf.2.2.1
  · exact absurd heq.1 hf.2.2.2.1
  · exact absurd heq.1 hf.2.2.2.2.1
  · exact absurd heq.1 hf.2.2.2.2.2
  · obtain ⟨rfl, rfl⟩ := heq
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨g, h1, es, h2, rfl⟩ := h
    obtain ⟨rfl, -⟩ := symbol_ok h1
    exact ⟨es, rfl, by simp, h1, h2⟩
  · contradiction

theorem term_indexedApp {f : String} {is xs : List Sexp} {F : Expr}
    (h : SmtLib.Syntax.term (.expr (.expr (.atom "_" :: .atom f :: is) :: xs)) = some F) :
    ∃ js es, F = .indexed f js es ∧ SmtLib.Syntax.symbol f = some f ∧ is.mapM SmtLib.Syntax.index = some js ∧
      SmtLib.Syntax.terms xs = some es := by
  unfold SmtLib.Syntax.term at h
  split at h <;> rename_i heq <;> simp only [Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq, reduceCtorEq,
    false_and, String.reduceEq] at heq
  · obtain ⟨⟨-, rfl, rfl⟩, rfl⟩ := heq
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨g, h1, js, h2, es, h3, rfl⟩ := h
    obtain ⟨rfl, -⟩ := symbol_ok h1
    exact ⟨js, es, rfl, h1, h2, h3⟩
  · contradiction

theorem term_asApp {f : String} {y : Sexp} {xs : List Sexp} {F : Expr}
    (h : SmtLib.Syntax.term (.expr (.expr [.atom "as", .atom f, y] :: xs)) = some F) :
    ∃ s es, F = .qualified f s es ∧ SmtLib.Syntax.sort y = some s ∧ SmtLib.Syntax.terms xs = some es := by
  unfold SmtLib.Syntax.term at h
  split at h <;> rename_i heq <;> simp only [Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq, reduceCtorEq,
    false_and, String.reduceEq] at heq
  · obtain ⟨⟨-, rfl, rfl, -⟩, rfl⟩ := heq
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨g, h1, s, h2, es, h3, rfl⟩ := h
    obtain ⟨rfl, -⟩ := symbol_ok h1
    exact ⟨s, es, rfl, h2, h3⟩
  · contradiction

/-- `(and p)` is `p`, and nothing else changes but the spelling of names. -/
theorem conv_cases (h : String) (xs : List Sexp) :
    (∃ t, xs = [t] ∧ ["and", "or", "+", "*"].contains (unquote h) = true ∧ conv (.expr (.atom h :: xs)) = conv t) ∨
      conv (.expr (.atom h :: xs)) = .expr (.atom (unquote h) :: xs.map conv) := by
  by_cases hf : ["and", "or", "+", "*"].contains (unquote h) = true
  · rw [conv, convs, convs_eq, conv]
    rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩
    · exact .inr rfl
    · refine .inl ⟨x, rfl, hf, ?_⟩
      change (if _ then _ else _) = _
      rw [hf]; rfl
    · exact .inr rfl
  · exact .inr (conv_expr (by simpa using hf))

theorem conv_indexed (f : String) (is xs : List Sexp) : conv (.expr (.expr (.atom "_" :: .atom f :: is) :: xs)) =
    .expr (.expr (.atom "_" :: .atom (unquote f) :: is.map conv) :: xs.map conv) := by
  rw [conv, convs, convs_eq, conv_expr (by rw [unquote_plain (by decide)]; decide +kernel),
    unquote_plain (by decide), List.map_cons, conv]
  unfold dropUnit
  split
  · rename_i heq; simp at heq
  · rfl

theorem conv_ascribed (f : String) (y : Sexp) (xs : List Sexp) : conv (.expr (.expr [.atom "as", .atom f, y] :: xs)) =
    .expr (.expr [.atom "as", .atom (unquote f), conv y] :: xs.map conv) := by
  rw [conv, convs, convs_eq, conv_expr (by rw [unquote_plain (by decide)]; decide +kernel),
    unquote_plain (by decide), List.map_cons, conv]
  unfold dropUnit
  split
  · rename_i heq; simp at heq
  · rfl

theorem okAscribed_ok {xs : List Sexp} (h : okAscribed xs = true) : ∃ f y x, xs = [.atom f, y] ∧ symbolName f = some x ∧
    okName f = true ∧ x ∉ empties ∧ okSort y = true := by
  unfold okAscribed at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i x hx
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  exact ⟨_, _, x, rfl, hx, h.1.1, h.1.2, h.2⟩

theorem conv_note (t : Sexp) (as : List Sexp) :
    conv (.expr (.atom "!" :: t :: as)) = .expr (.atom "!" :: conv t :: as.map conv) := by
  rw [conv_expr (by rw [unquote_plain (by decide)]; decide +kernel), unquote_plain (by decide), List.map_cons]

/-- Telos sees no annotation in a term that the theorem covers. -/
theorem conv_plain : ∀ (x : Sexp) {bound : Bound}, okTerm bound x = true → ∀ t ts, conv x ≠ .expr (.atom "!" :: t :: ts)
  | .atom a, _, _, _, _ => by rw [conv]; simp
  | .expr [], _, h, _, _ => by simp [okTerm] at h
  | .expr (.expr ys :: xs), bound, h, t, ts => by
    unfold okTerm at h
    split at h <;> try contradiction
    · rename_i heq; simp at heq
    · rename_i u f is args heq
      obtain ⟨h1, rfl⟩ := List.cons.inj (Sexp.expr.inj heq)
      obtain rfl := Sexp.expr.inj h1
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, -⟩ | ⟨rfl, h⟩, -⟩ := h
      · rw [conv_indexed]
        simp
      · obtain ⟨_, y, _, h1, -⟩ := okAscribed_ok h
        obtain ⟨h1, rfl⟩ := List.cons.inj h1
        rw [conv_ascribed]
        simp
  | .expr (.atom h :: xs), bound, hok, t, ts => by
    rw [okTerm] at hok
    have word : ∀ w ∈ ["let", "forall", "exists", "_", "as"], unquote w = w ∧ w ≠ "!" ∧
        ["and", "or", "+", "*"].contains w = false := by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> exact ⟨unquote_plain (by decide), by decide, by decide +kernel⟩
    rcases conv_cases h xs with ⟨y, rfl, h1, h2⟩ | h2 <;> rw [h2]
    · split at hok
      · subst_vars; have := word "let" (by simp); rw [this.1, this.2.2] at h1; contradiction
      split at hok
      · rename_i h3
        rcases h3 with rfl | rfl
        · have := word "forall" (by simp); rw [this.1, this.2.2] at h1; contradiction
        · have := word "exists" (by simp); rw [this.1, this.2.2] at h1; contradiction
      split at hok
      · subst_vars; have := word "_" (by simp); rw [this.1, this.2.2] at h1; contradiction
      split at hok
      · subst_vars; have := word "as" (by simp); rw [this.1, this.2.2] at h1; contradiction
      simp only [Bool.and_eq_true, okTerms] at hok
      exact conv_plain y hok.2.1 t ts
    · intro he
      have he : unquote h = "!" := Telos.Sexp.atom.inj (List.cons.inj (Telos.Sexp.expr.inj he)).1
      split at hok
      · subst_vars; have := word "let" (by simp); rw [this.1] at he; exact this.2.1 he
      split at hok
      · rename_i h3
        rcases h3 with rfl | rfl
        · have := word "forall" (by simp); rw [this.1] at he; exact this.2.1 he
        · have := word "exists" (by simp); rw [this.1] at he; exact this.2.1 he
      split at hok
      · subst_vars; have := word "_" (by simp); rw [this.1] at he; exact this.2.1 he
      split at hok
      · subst_vars; have := word "as" (by simp); rw [this.1] at he; exact this.2.1 he
      rw [he] at hok
      simp [specials] at hok
termination_by x => sizeOf x

/-- Telos reads a term as Noesis does. -/
def Agrees (E : Env W) (scope : SortScope) (x : Sexp) : Prop :=
  ∀ {sc l bound r}, Inside E scope sc l bound → okTerm bound x = true → Means E.real scope sc x r →
    Yields E (readTerm E.commands l (conv x)) (Shows · r)

theorem unit_none {a x : String} (ha : NameOk a x)
    (h : key x ∉ ["forall", "exists", "seq.empty", "set.empty", "and", "or", "+", "*"]) :
    ["and", "or", "+", "*"].contains (unquote a) = false := by
  rw [Bool.eq_false_iff]
  intro hc
  apply h
  rw [← ha.canon]
  simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
  rcases hc with hc | hc | hc | hc <;> rw [hc, canon_plain (by decide) (by decide)] <;> simp

/-- A list whose elements are lists. -/
theorem conv_list {xs : List Sexp} (h : ∀ x ∈ xs, ∃ a t, x = .expr [.atom a, t] ∧ okBind a = true) :
    conv (.expr xs) = .expr (xs.map conv) := by
  rw [conv, convs_eq]
  cases xs with
  | nil => rfl
  | cons x xs =>
    obtain ⟨a, t, rfl, hb⟩ := h x (by simp)
    obtain ⟨x, -, ha, -, -, hw⟩ := okBind_ok hb
    rw [List.map_cons, conv_expr (unit_none ha hw)]
    unfold dropUnit
    split
    · rename_i heq; simp at heq
    · rfl

theorem okBindings_mem : ∀ {bs : List Sexp}, okBindings bound bs = true → ∀ b ∈ bs, ∃ a t, b = .expr [.atom a, t] ∧
    okBind a = true ∧ okTerm bound t = true
  | [], _, b, hb => by simp at hb
  | c :: cs, h, b, hb => by
    unfold okBindings at h
    split at h
    · rename_i heq; contradiction
    · rename_i a t bs heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      simp only [Bool.and_eq_true] at h
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨a, t, rfl, h.1.1, h.1.2⟩
      · exact okBindings_mem h.2 b hb
    · contradiction

/-- What is known in the loop over the bindings. -/
structure LetLoop (E : Env W) (scope : SortScope) (sc final : LogosTheories.Scope) (bound : Bound) (bs : List Sexp)
    (rest : List Telos.Sexp) (st : Telos.Frontend.Elab.Scope) : Prop where
  parts : ∃ (cs : List Sexp) (es es' : List (String × Expr)) (rs : List (String × Read)) (sc' : LogosTheories.Scope),
    rest = cs.map conv ∧ (∀ c ∈ cs, c ∈ bs) ∧ SmtLib.Syntax.bindings cs = some es ∧
      ExpandsBindings E.real scope es es' ∧ LogosTheories.readBindings sc es' = some rs ∧
      Inside E scope sc' st bound.close ∧ sc'.replace .term rs = final

theorem yields_let (hs : Inside E scope sc l bound) {bs : List Sexp} {y : Sexp} {r : Read}
    (hb : ∀ b ∈ bs, ∀ a t, b = .expr [a, t] → Agrees E scope t) (hy : Agrees E scope y)
    (hok : okLet bound [.expr bs, y] = true) (hr : Means E.real scope sc (.expr [.atom "let", .expr bs, y]) r) :
    Yields E (readTerm E.commands l (conv (.expr [.atom "let", .expr bs, y]))) (Shows · r) := by
  obtain ⟨F, F', h1, h2, h3⟩ := hr
  obtain ⟨es, G, rfl, h4, h5⟩ := term_let h1
  obtain ⟨es', G', rfl, h6, h7⟩ := expands_let h2
  simp only [LogosTheories.read, Option.bind_eq_bind, Option.bind_eq_some_iff] at h3
  obtain ⟨rs, h8, h9⟩ := h3
  rw [okLet, Bool.and_eq_true] at hok
  have hmem := okBindings_mem hok.1
  rw [conv_expr (by rw [unquote_plain (by decide)]; decide +kernel), unquote_plain (by decide), List.map_cons,
    List.map_cons, List.map_nil, conv_list fun b hb => let ⟨a, t, h1, h2, _⟩ := hmem b hb; ⟨a, t, h1, h2⟩, readTerm]
  rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_left (by simp)]
  dsimp only
  refine (yields_loop (I := fun rest st => LetLoop E scope sc (sc.replace .term rs) bound bs rest st.1) ?_ ?_).bind fun st hst => ?_
  · exact ⟨bs, es, es', rs, sc, rfl, fun _ h => h, h4, h6, h8, hs.close, rfl⟩
  · rintro v rest st hv ⟨cs, es1, es1', rs1, sc', h10, h11, h12, h13, h14, h15, h16⟩
    cases cs with
    | nil => contradiction
    | cons c cs =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h10
      obtain ⟨a, t, rfl, h17, h18⟩ := hmem c (h11 c (by simp))
      obtain ⟨x, hx, ha, hlit, hlook, hwords⟩ := okBind_ok h17
      have ht : Agrees E scope t := hb (.expr [.atom a, t]) (h11 _ (by simp)) (.atom a) t rfl
      revert hv
      rw [conv_expr (unit_none ha hwords), List.map_cons, List.map_nil]
      intro hv
      dsimp only
      refine (yields_name _).bind fun z hz => ?_
      subst hz
      rw [ha.canon]
      simp only [SmtLib.Syntax.bindings, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h12
      obtain ⟨a', h19, e, h20, es2, h21, rfl⟩ := h12
      obtain ⟨rfl, -⟩ := symbol_ok h19
      obtain _ | @⟨_, ⟨a', e'⟩, _, es2', ⟨h22, h23⟩, h24⟩ := h13
      obtain rfl : a' = _ := h22.symm
      simp only [LogosTheories.readBindings, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h14
      obtain ⟨x', h25, r1, h26, rs2, h27, rfl⟩ := h14
      obtain rfl := Option.some.inj (hx.symm.trans h25)
      have hstep : ∀ q : List String, Yields E (do
          let v ← readTerm E.commands l (conv t)
          modify fun s => { s with letValues := (s.letValues ++ s.before).push v, before := #[] }
          pure (ForInStep.yield (st.1.insertLet (key x) v, q)))
          (fun s => ∃ b', s = ForInStep.yield b' ∧
            LetLoop E scope sc (sc.replace Item.term rs) bound bs (cs.map conv) b'.1) := by
        intro q
        refine (ht hs h18 ⟨e, e', h20, h23, h26⟩).bind fun v hv => ?_
        refine Yields.bind (P := fun _ => True) (yields_modify (fun s h => ⟨h.globals, h.commands, h.real, h.input,
          h.sorts, h.interned, h.bvars, h.expansions⟩) trivial) fun _ _ => ?_
        exact yields_pure ⟨_, rfl, cs, es2, es2', rs2, _, rfl, fun c hc => h11 c (by simp [hc]), h21, h24, h27,
          h15.letE rfl ha hlit hlook hwords hv _, h16⟩
      refine yields_ite (fun _ => yields_fail) fun _ => ?_
      exact hstep _
  · obtain ⟨cs, es1, es1', rs1, sc', h10, -, h11, h12, h13, h14, h15⟩ := hst
    obtain rfl : cs = [] := by simpa using h10.symm
    obtain rfl := Option.some.inj h11
    cases h12
    obtain rfl := Option.some.inj h13
    obtain rfl : sc' = _ := h15
    exact hy h14 hok.2 ⟨G, G', h5, h7, h9⟩

theorem okVars_mem : ∀ {vs : List Sexp} {bound bound' : Bound}, okVars bound vs = some bound' →
    ∀ v ∈ vs, ∃ a t, v = .expr [.atom a, t] ∧ okBind a = true
  | [], _, _, _, v, hv => by simp at hv
  | w :: ws, bound, bound', h, v, hv => by
    unfold okVars at h
    split at h
    · contradiction
    · rename_i a s ws' heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      split at h <;> try contradiction
      split at h <;> try contradiction
      rename_i hok
      simp only [Bool.and_eq_true] at hok
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨a, s, rfl, hok.1.1.1⟩
      · exact okVars_mem h v hv
    · contradiction

/-- The head of an application is none of the words of the grammar. -/
theorem app_head {h : String} (hh : unquote h ∉ specials) : h ∉ ["let", "forall", "exists", "!", "_", "as"] := by
  intro hm
  have hq : unquote h = h := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> exact unquote_plain (by decide)
  rw [hq] at hh
  simp only [specials, List.mem_cons, List.not_mem_nil, or_false] at hm hh
  tauto

theorem all_mem {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) : ∀ x ∈ xs, ∃ y, R x y := by
  induction h with
  | nil => simp
  | cons h1 _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, h1⟩
    · exact ih x hx

theorem yields_quantifier (hs : Inside E scope sc l bound) {exist : Bool} {vs : List Sexp} {y : Sexp} {r : Read}
    (hy : ∀ x, sizeOf x ≤ sizeOf y → Agrees E scope x) (hok : okQuantifier bound [.expr vs, y] = true)
    (hr : Means E.real scope sc (.expr [.atom (if exist then "exists" else "forall"), .expr vs, y]) r) :
    Yields E (readTerm E.commands l (conv (.expr [.atom (if exist then "exists" else "forall"), .expr vs, y])))
      (Shows · r) := by
  obtain ⟨F, F', h1, h2, h3⟩ := hr
  obtain ⟨vars, G, rfl, h4, h5⟩ := term_quantifier h1
  obtain ⟨vars', G', rfl, h6, h7⟩ := expands_quantifier h2
  -- The body without its annotations, and the terms in these.
  obtain ⟨bound', hv, hbody⟩ : ∃ bound', okVars bound vs = some bound' ∧ (okTerm bound' y = true ∨ ∃ t as,
      y = .expr (.atom "!" :: t :: as) ∧ okTerm bound' t = true ∧ okNotes bound' as = true) := by
    unfold okQuantifier at hok
    split at hok <;> try contradiction
    · rename_i heq
      simp only [List.cons.injEq, Sexp.expr.injEq, and_true] at heq
      obtain ⟨rfl, rfl⟩ := heq
      split at hok <;> try contradiction
      rw [Bool.and_eq_true] at hok
      exact ⟨_, ‹_›, .inr ⟨_, _, rfl, hok⟩⟩
    · rename_i heq
      simp only [List.cons.injEq, Sexp.expr.injEq, and_true] at heq
      obtain ⟨rfl, rfl⟩ := heq
      split at hok <;> try contradiction
      exact ⟨_, ‹_›, .inl hok⟩
  obtain ⟨r', h8, rfl⟩ : ∃ r', LogosTheories.readQuantifier (fun inner => do
      let r ← LogosTheories.read inner G'
      if r.sort = .Bool then some (r.notIf (!exist)) else none) sc vars' = some r' ∧ r = r'.notIf (!exist) := by
    cases exist <;> simp only [ite_true, ite_false, Bool.false_eq_true, LogosTheories.read, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at h3 <;> obtain ⟨r', h8, rfl⟩ := h3 <;> exact ⟨r', h8, rfl⟩
  generalize hq : (if exist then "exists" else "forall") = q at *
  have hword : q ∈ ["forall", "exists"] ∧ unquote q = q ∧ canon q = q ∧
      ["and", "or", "+", "*"].contains q = false ∧ (q == "forall") = !exist ∧ q ≠ "_" ∧ q ≠ "as" ∧ q ≠ "let" := by
    subst hq
    cases exist <;> exact ⟨by simp, unquote_plain (by decide), canon_plain (by decide) (by decide), by decide +kernel,
      by decide +kernel, by decide, by decide, by decide⟩
  obtain ⟨hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8⟩ := hword
  rw [conv_expr (by rw [hq2]; exact hq4), hq2, List.map_cons, List.map_cons, List.map_nil,
    conv_list (okVars_mem hv), readTerm]
  rw [ite_eq_right (by simpa using hq6), ite_eq_right (by simpa using hq7), ite_eq_right (by simpa using hq8),
    ite_eq_left (by simpa using hq1)]
  dsimp only
  refine (yields_lookup q).bind fun es hes => ?_
  rw [hq3, hs.words q (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1 ⊢; tauto)] at hes
  subst hes
  rw [ite_eq_right (by simp), hq5]
  refine yields_quant (univ := !exist) hs.sorts hs.terms ⟨vs, vars, vars', sc, bound, [], r', rfl, hs, rfl, h4, h6, hv, h8, rfl,
    fun _ => rfl, fun h => absurd rfl h⟩ (fun hne sc' l' r1 h9 h10 hz => ?_) fun t' ts ht sc' l' r1 h9 h10 => ?_
  all_goals
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h10
    obtain ⟨rb, h11, h12⟩ := h10
    split at h12 <;> try contradiction
  · rcases hbody with hok | ⟨t, as, rfl, -⟩
    · exact (hy y (Nat.le_refl _) h9 hok ⟨G, G', h5, h7, h11⟩).mono fun n hn => ⟨rb, hn, ‹_›, (Option.some.inj h12).symm⟩
    · exact absurd (conv_note t as) (hne _ _)
  · rcases hbody with hok | ⟨t, as, rfl, hok, hn⟩
    · exact absurd ht (conv_plain y hok _ _)
    · rw [conv_note] at ht
      simp only [Telos.Sexp.expr.injEq, List.cons.injEq, true_and] at ht
      obtain ⟨rfl, rfl⟩ := ht
      have hsize : sizeOf t ≤ sizeOf (Sexp.expr (.atom "!" :: t :: as)) := by
        simp only [Sexp.expr.sizeOf_spec, List.cons.sizeOf_spec]
        omega
      obtain ⟨hm, rs, hrs⟩ : Means E.real scope sc' t rb ∧ _ := means_note ⟨G, G', h5, h7, h11⟩
      refine ⟨fun hz => (hy t hsize h9 hok hm).mono fun n hn => ⟨rb, hn, ‹_›, (Option.some.inj h12).symm⟩, fun hz => ?_⟩
      refine yields_annotation _ _ fun u hu _ => ?_
      obtain ⟨p, hp, rfl, h13, h14⟩ := asked_noted hn u hu
      obtain ⟨rp, h15⟩ := all_mem hrs p hp
      have hsize : sizeOf p ≤ sizeOf (Sexp.expr (.atom "!" :: t :: as)) := by
        simp only [Sexp.expr.sizeOf_spec, List.cons.sizeOf_spec]
        omega
      exact (hy p hsize h9 h13 h15).mono fun _ _ => trivial

/-! ## Applications -/

theorem build_one {T : SmtType → Bool} {one : SmtType → SmtTerm → SmtTerm} {f : LogosTheories.Builder} {rt r : Read}
    {k : Nat} (h : build (LogosTheories.orOneTerm T one f) [rt] k = some r) : r.term = rt.term ∧ r.sort = rt.sort := by
  simp only [build, List.map_cons, List.map_nil, LogosTheories.orOneTerm, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨t, h1, h2⟩ := h
  split at h1 <;> try contradiction
  rename_i hT
  obtain rfl := Option.some.inj h1
  split at h2 <;> try contradiction
  rename_i hs
  simp only [ite_true, Option.bind_some,
    show LogosTheories.Style.dropsUnits = true from rfl] at h2 hs
  split at h2 <;> try contradiction
  obtain rfl := Option.some.inj h2
  exact ⟨rfl, (List.cons.inj hs).1⟩

theorem unit_shows {x : String} {g : LogosTheories.Builder} {rt r : Read} {k : Nat}
    (hx : x ∈ ["and", "or", "+", "*"]) (hg : LogosTheories.Dialect.builder x = some g) (hr : build g [rt] k = some r) :
    r.term = rt.term ∧ r.sort = rt.sort := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> obtain rfl := Option.some.inj hg <;> exact build_one hr

/-- Arguments that Telos reads as Noesis does. -/
theorem agree_all {Q : Telos.Sexp → Prop} {xs : List Sexp} (h : ∀ x ∈ xs, Agrees E scope x) (hs : Inside E scope sc l bound)
    (hok : okTerms bound xs = true) {rs : List Read} (hr : List.Forall₂ (Means E.real scope sc) xs rs) :
    List.Forall₂ (fun t r => Q t → Yields E (readTerm E.commands l t) (Shows · r)) (xs.map conv) rs := by
  induction hr with
  | nil => exact .nil
  | cons h1 _ ih =>
    rw [okTerms, Bool.and_eq_true] at hok
    exact .cons (fun _ => h _ (by simp) hs hok.1 h1) (ih (fun x hx => h x (by simp [hx])) hok.2)

theorem yields_application (hs : Inside E scope sc l bound) {h : String} {xs : List Sexp} {r : Read}
    (hxs : ∀ x ∈ xs, Agrees E scope x) (hw : h ∉ ["let", "forall", "exists", "_", "as"])
    (hok : okTerm bound (.expr (.atom h :: xs)) = true) (hr : Means E.real scope sc (.expr (.atom h :: xs)) r) :
    Yields E (readTerm E.commands l (conv (.expr (.atom h :: xs)))) (Shows · r) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
  obtain ⟨hw1, hw2, hw3, hw4, hw5⟩ := hw
  rw [okTerm, ite_eq_right hw1, ite_eq_right (by simp [hw2, hw3]), ite_eq_right hw4, ite_eq_right hw5] at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨hs1, hs2⟩, hs3⟩ := hok
  have hh : unquote h ∉ specials := by simpa using hs1
  have hne := app_head hh
  obtain ⟨F, F', h1, h2, h3⟩ := hr
  obtain ⟨es, rfl, hn, -, h4⟩ := term_app hne h1
  obtain ⟨es', rfl, h5⟩ := expands_app h2
  simp only [LogosTheories.read, Option.bind_eq_bind, Option.bind_eq_some_iff] at h3
  obtain ⟨rs, h6, h7⟩ := h3
  rw [TelosTheories.scope_builder] at h7
  have hm := means_all h4 h5 h6
  have hall := fun Q => agree_all (Q := Q) hxs hs hs3 hm
  obtain ⟨x, hx⟩ : ∃ x, symbolName h = some x := by
    unfold LogosTheories.readApplication at h7
    cases hx : symbolName h with
    | none => rw [hx] at h7; contradiction
    | some x => exact ⟨x, rfl⟩
  rcases conv_cases h xs with ⟨t, rfl, h8, h9⟩ | h9 <;> rw [h9]
  · obtain _ | @⟨_, rt, _, _, h10, h11⟩ := hall fun _ => True
    cases h11
    -- The operator is that of the theory.
    have h12 : unquote h ∈ ["and", "or", "+", "*"] := by simpa using h8
    have hname := (okSymbol_ok hs2 hx).1.eq rfl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h12
      rcases h12 with h12 | h12 | h12 | h12 <;> rw [h12] <;> decide)
    subst hname
    have hplain : key (unquote h) = unquote h := by
      rw [← (okSymbol_ok hs2 hx).1.canon]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h12
      rcases h12 with h12 | h12 | h12 | h12 <;> rw [h12] <;> exact canon_plain (by decide) (by decide)
    have hnone : sc.items.lookup (unquote h) = none := by
      by_contra hc
      obtain ⟨i, hc⟩ := Option.ne_none_iff_exists'.mp hc
      have := (hs.operators _ (okSymbol_ok hs2 hx).1.name i hc).resolve_right fun ⟨_, _, _, hk, _⟩ =>
        TelosClashes.clashes_words hk (by rwa [hplain])
      rw [hplain] at this
      revert this
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h12
      rcases h12 with h12 | h12 | h12 | h12 <;> rw [h12] <;> decide +kernel
    simp only [LogosTheories.readApplication, hx, Option.bind_eq_bind, Option.bind_some, hnone,
      Option.bind_eq_some_iff] at h7
    obtain ⟨g, h13, h14⟩ := h7
    obtain ⟨h15, h16⟩ := unit_shows h12 h13 h14
    exact (h10 trivial).mono fun n hn T hT => by rw [h15, h16]; exact hn T hT
  · simp only [specials, List.mem_cons, List.not_mem_nil, or_false, not_or] at hh
    obtain ⟨hh1, hh2, hh3, hh4, hh5, hh6, hh7⟩ := hh
    rw [readTerm.eq_def]
    dsimp only
    rw [ite_eq_right (by simpa using hh1), ite_eq_right (by simpa using hh2), ite_eq_right (by simpa using hh3),
      ite_eq_right (by simp [hh4, hh5]), ite_eq_right (by simpa using hh6), ite_eq_right (by simpa using hh7)]
    refine yields_apply hs.toInScope hx hs2 h7 ?_ (fun _ _ _ _ => rfl) (hall _)
    rintro rfl
    cases hm
    exact hn rfl

theorem indices_atoms : ∀ {is : List Sexp} {js : List String}, is.mapM SmtLib.Syntax.index = some js →
    is.map conv = js.map fun i => .atom (unquote i)
  | [], js, h => by obtain rfl := Option.some.inj h; rfl
  | i :: is, js, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨j, h1, js', h2, rfl⟩ := h
    rw [List.map_cons, List.map_cons, indices_atoms h2]
    unfold SmtLib.Syntax.index at h1
    split at h1 <;> try contradiction
    split at h1 <;> try contradiction
    obtain rfl := Option.some.inj h1
    rw [conv]

theorem yields_family (hs : Inside E scope sc l bound) {f : String} {is xs : List Sexp} {r : Read}
    (hxs : ∀ x ∈ xs, Agrees E scope x) (hok : okIndexed f = true) (hok' : okTerms bound xs = true)
    (hr : Means E.real scope sc (.expr (.expr (.atom "_" :: .atom f :: is) :: xs)) r) :
    Yields E (readTerm E.commands l (conv (.expr (.expr (.atom "_" :: .atom f :: is) :: xs)))) (Shows · r) := by
  unfold okIndexed at hok
  split at hok <;> try contradiction
  rename_i x hx
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hok
  obtain ⟨hc, hw⟩ := hok
  obtain ⟨F, F', h1, h2, h3⟩ := hr
  obtain ⟨js, es, rfl, -, h4, h5⟩ := term_indexedApp h1
  obtain ⟨es', rfl, h6⟩ := expands_indexed h2
  have hd : ∀ w ∈ ["is", "update"], x ≠ w :=
    (by decide : ∀ x ∈ indexedNames, ∀ w ∈ ["is", "update"], x ≠ w) x hw
  simp only [LogosTheories.read, Option.bind_eq_bind, Option.bind_eq_some_iff,
    declared_none hx (hd "is" (by simp)) (hd "update" (by simp)), Option.bind_none] at h3
  obtain ⟨rs, h7, g, h8, h9⟩ := h3
  rw [conv_indexed, indices_atoms h4, readTerm.eq_def]
  dsimp only
  have hall := fun Q => agree_all (Q := Q) hxs hs hok' (means_all h5 h6 h7)
  have key := @yields_indexed _ E l (xs.map conv) rs f x js r hx hc hw g _ h8 h9
  exact @key (fun locals t _ => readTerm E.commands locals t) (fun upto' _ scope body => readTerm upto' scope body) (hall _)
      fun _ _ _ => TelosTables.keeps_readTerm _ _ _

/-- `((_ divisible n) x)`. Telos reads `(divisible n x)` instead. The name `divisible` is not declared, as Telos has an
operator with that name that Noesis does not read. -/
theorem yields_divides (hs : Inside E scope sc l bound) {f : String} {is xs : List Sexp} {r : Read}
    (hxs : ∀ x ∈ xs, Agrees E scope x) (hok : okDivisible f is = true) (hok' : okTerms bound xs = true)
    (hr : Means E.real scope sc (.expr (.expr (.atom "_" :: .atom f :: is) :: xs)) r) :
    Yields E (readTerm E.commands l (conv (.expr (.expr (.atom "_" :: .atom f :: is) :: xs)))) (Shows · r) := by
  unfold okDivisible at hok
  split at hok <;> try contradiction
  rename_i i
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hu, hf⟩, hname⟩, hi⟩ := hok
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hi
  have hc : canon "divisible" = "divisible" := canon_plain (by decide) (by decide)
  obtain ⟨F, F', h1, h2, h3⟩ := hr
  obtain ⟨js, es, rfl, -, h4, h5⟩ := term_indexedApp h1
  obtain ⟨es', rfl, h6⟩ := expands_indexed h2
  obtain rfl : js = [i] := by
    simp only [List.mapM_cons, List.mapM_nil, SmtLib.Syntax.index, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h4
    obtain ⟨j, h6, _, rfl, rfl⟩ := h4
    split at h6 <;> try contradiction
    rw [Option.some.inj h6]
  simp only [LogosTheories.read, Option.bind_eq_bind, Option.bind_eq_some_iff,
    declared_none hf (by decide) (by decide), Option.bind_none] at h3
  obtain ⟨rs, h7, g, h8, h9⟩ := h3
  have hg : LogosTheories.Dialect.indexedBuilder "divisible" [i] = some g := by
    rw [← h8]
    change LogosTheories.indexedTerm _ _ = LogosTheories.indexedTerm _ _
    unfold LogosTheories.indexedTerm
    rw [hf, show symbolName "divisible" = some "divisible" by decide +kernel]
  have hns : LogosTheories.numerals [i] = some [(n : Int)] := by
    simp [LogosTheories.numerals, hn]
  have hsorts : ∀ e ∈ meanings E l "divisible", e.isSort = true := by
    have hkey : key "divisible" = "divisible" := by
      rw [← (okName_ok hname hf).canon, hu, hc]
    have hname := (okName_ok hname hf).name
    have hnone : sc.items.lookup "divisible" = none := by
      by_contra hc
      obtain ⟨i, hc⟩ := Option.ne_none_iff_exists'.mp hc
      rcases hs.operators _ hname i hc with h | ⟨_, _, _, hk, _⟩
      · rw [hkey, look_divisible] at h
        contradiction
      · rw [hkey] at hk
        rcases TelosClashes.clashes_ok hk with h | ⟨⟨g, hg⟩, -⟩
        · contradiction
        · obtain ⟨g', h1, -⟩ := Option.map_eq_some_iff.mp hg
          exact (by decide +kernel : "divisible" ∉ LogosTheories.builders.map (·.1))
            (List.mem_map.mpr ⟨_, mem_of_lookup h1, rfl⟩)
    have := hs.items _ hname
    rwa [hkey, hnone] at this
  have hall := fun Q => agree_all (Q := Q) hxs hs hok' (means_all h5 h6 h7)
  rw [conv_indexed, hu, List.map_cons, List.map_nil, conv, readTerm.eq_def]
  dsimp only
  refine @yields_reread _ E l (xs.map conv) _ _ (fun locals t _ => readTerm E.commands locals t)
    (fun upto' _ scope body => readTerm upto' scope body) fun _ => ?_
  rw [readTerm.eq_def]
  dsimp only
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide)]
  refine yields_divisible hsorts hg hns h9 (fun _ => ?_) (hall _) (fun _ _ _ => TelosTables.keeps_readTerm _ _ _)
    fun _ _ _ _ => TelosTables.keeps_readTerm _ _ _
  rw [(constant_plain (.inl hi)).1, readTerm.eq_def]
  exact yields_index hs.toInScope hn

theorem indexed_use {u : Use} {f : String} {is : List String} (hf : symbolName f = some u.word) :
    LogosTheories.Dialect.indexedBuilder f is = none := by
  change LogosTheories.indexedTerm f is = none
  unfold LogosTheories.indexedTerm
  rw [hf]
  cases u
  · change (LogosTheories.bvConstant "is" is).map _ = none
    rw [bv_none (by decide)]
    rfl
  · change (LogosTheories.bvConstant "update" is).map _ = none
    rw [bv_none (by decide)]
    rfl

/-- `((_ is C) x)` and `((_ update s) x y)` -/
theorem yields_named (hs : Inside E scope sc l bound) {f : String} {is xs : List Sexp} {r : Read}
    (hxs : ∀ x ∈ xs, Agrees E scope x) (hok : okUse f is = true) (hok' : okTerms bound xs = true)
    (hr : Means E.real scope sc (.expr (.expr (.atom "_" :: .atom f :: is) :: xs)) r) :
    Yields E (readTerm E.commands l (conv (.expr (.expr (.atom "_" :: .atom f :: is) :: xs)))) (Shows · r) := by
  unfold okUse at hok
  split at hok <;> try contradiction
  rename_i c
  split at hok <;> try contradiction
  rename_i x hf
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hcanon, hx⟩, hc⟩, hname⟩ := hok
  obtain ⟨u, rfl⟩ : ∃ u : Use, x = u.word := hx.elim (fun h => ⟨.tester, h⟩) fun h => ⟨.updater, h⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hc
  have hn := okName_ok hname hy
  obtain ⟨F, F', h1, h2, h3⟩ := hr
  obtain ⟨js, es, rfl, -, h4, h5⟩ := term_indexedApp h1
  obtain ⟨es', rfl, h6⟩ := expands_indexed h2
  obtain rfl : js = [c] := by
    simp only [List.mapM_cons, List.mapM_nil, SmtLib.Syntax.index, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h4
    obtain ⟨j, h6, _, rfl, rfl⟩ := h4
    split at h6 <;> try contradiction
    rw [Option.some.inj h6]
  have hd : SmtLib.declaredIndexed f [c] = some (u.name y) := by
    simp only [SmtLib.declaredIndexed, hf, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    cases u <;> rfl
  simp only [LogosTheories.read, Option.bind_eq_bind, Option.bind_eq_some_iff, hd, Option.bind_some] at h3
  obtain ⟨rs, h7, h8⟩ := h3
  cases hl : sc.items.lookup (u.name y) with
  | none =>
    rw [hl] at h8
    simp only [indexed_use hf, Option.bind_eq_some_iff] at h8
    obtain ⟨g, h9, -⟩ := h8
    contradiction
  | some i =>
    rw [hl] at h8
    rw [conv_indexed, readTerm.eq_def]
    dsimp only
    have hall := fun Q => agree_all (Q := Q) hxs hs hok' (means_all h5 h6 h7)
    have key := @yields_use _ E l (xs.map conv) rs u f c y ([Sexp.atom c].map conv) i r sc.binders hcanon hn
      (by rw [List.map_cons, List.map_nil, conv]) (hs.uses u y hn.name i hl) h8
    exact @key (fun locals t _ => readTerm E.commands locals t) (fun upto' _ scope body => readTerm upto' scope body) (hall _)
      fun _ _ _ => TelosTables.keeps_readTerm _ _ _

theorem yields_constant {xs : List Sexp} {r : Read} (hok : okConstant xs = true)
    (hr : Means E.real scope sc (.expr (.atom "_" :: xs)) r) :
    Yields E (readTerm E.commands l (conv (.expr (.atom "_" :: xs)))) (Shows · r) := by
  unfold okConstant at hok
  split at hok <;> try contradiction
  rename_i f i
  split at hok <;> try contradiction
  rename_i x hx
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hok
  obtain ⟨⟨⟨hc, hw⟩, hd⟩, hi⟩ := hok
  obtain ⟨F, F', h1, h2, h3⟩ := hr
  obtain ⟨js, rfl, -, h4⟩ := term_index h1
  obtain ⟨es', rfl, h5⟩ := expands_indexed h2
  cases h5
  obtain rfl : js = [i] := by
    simp only [List.mapM_cons, List.mapM_nil, SmtLib.Syntax.index, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h4
    obtain ⟨j, h6, _, rfl, rfl⟩ := h4
    split at h6 <;> try contradiction
    rw [Option.some.inj h6]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  simp only [LogosTheories.read, LogosTheories.readAll, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
    declared_none hx hd.2.1 hd.2.2, Option.bind_none] at h3
  obtain ⟨g, h8, h9⟩ := h3
  rw [conv_expr (by rw [unquote_plain (by decide)]; decide +kernel), unquote_plain (by decide), List.map_cons,
    List.map_cons, List.map_nil, conv, conv, hi, readTerm.eq_def]
  dsimp only
  rw [ite_eq_left (by simp), hc]
  rcases constant_ok hx hw hd.1 h8 h9 with ⟨e, h10⟩ | ⟨n, h10, h11⟩ <;> rw [h10]
  · exact yields_throw
  · exact (yields_intern n).mono fun m hm => hm ▸ h11

/-- Nobody declares `seq.empty` or `set.empty`. -/
theorem empty_free (hs : Inside E scope sc l bound) {f : String} (hf : f ∈ empties) (hk : key f = f) :
    symbolName f = some f ∧ canon f = f ∧ unquote f = f ∧ sc.items.lookup f = none ∧ meanings E l f = [] := by
  have hw : symbolName f = some f ∧ Name f ∧ canon f = f ∧ unquote f = f ∧ meanings E l f = [] := by
    simp only [empties, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> exact ⟨by decide +kernel, by decide, canon_plain (by decide) (by decide),
      unquote_plain (by decide), hs.words _ (by simp)⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hw
  refine ⟨h1, h3, h4, ?_, h5⟩
  have h6 := hs.items f h2
  rw [hk, h5] at h6
  cases h7 : sc.items.lookup f with
  | none => rfl
  | some i =>
    rw [h7] at h6
    cases i <;> simp [Stands] at h6

/-- The term without elements that Telos has for a sort. -/
theorem shows_empty {c : Telos.Const} {t : SmtTerm} {k : Nat} {r : Read} (h1 : ∀ T, (Node.const c).checkedType = some T → (Node.const c).toSmt = t)
    (h2 : ∀ j, t ≠ .Numeral j) (h3 : build (LogosTheories.constantTerm t) [] k = some r) : Shows (.const c) r := by
  intro T hT
  obtain ⟨h4, h5⟩ := TelosConstants.build_constant h3
  exact ⟨⟨(h1 T hT).trans h4.symm, fun j hj => absurd (h4.symm.trans hj) (h2 j)⟩,
    (typeof_toSmt hT).symm.trans ((congrArg _ (h1 T hT)).trans h5.symm)⟩

/-- Such a term has a sort only if the sort is one that Telos allows. -/
theorem empty_valid {c : Telos.Const} {S T : TypeNode} (hc : (∃ e, c = .emptySeq e ∧ S = .sequence e) ∨ ∃ e, c = .emptySet e ∧ S = .set e)
    (hT : (Node.const c).checkedType = some T) : S.valid = true := by
  by_contra hv
  rcases hc with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ <;>
    simp [Node.checkedType, Node.checkType, Node.Checked.constant, hv, Node.Checked.type?] at hT

theorem yields_empty (hs : Inside E scope sc l bound) {xs : List Sexp} {r : Read} (hok : okEmpty xs = true)
    (hr : Means E.real scope sc (.expr (.atom "as" :: xs)) r) :
    Yields E (readTerm E.commands l (conv (.expr (.atom "as" :: xs)))) (Shows · r) := by
  unfold okEmpty at hok
  split at hok <;> try contradiction
  rename_i f ys
  rw [Bool.and_eq_true, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hok
  obtain ⟨⟨hf, hk⟩, hok⟩ := hok
  obtain ⟨h1, h2, h3, h4, h5⟩ := empty_free hs hf hk
  obtain ⟨F, F', h6, h7, h8⟩ := hr
  obtain ⟨s, rfl, -, h9⟩ := term_as h6
  obtain ⟨s', es', rfl, h10, h11⟩ := expands_qualified h7
  cases h11
  simp only [LogosTheories.read, LogosTheories.readAll, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
    h1, h4] at h8
  obtain ⟨T, h12, g, h13, h14⟩ := h8
  rw [conv_expr (by rw [unquote_plain (by decide)]; decide +kernel), unquote_plain (by decide), List.map_cons,
    List.map_cons, List.map_nil, conv, h3, readTerm.eq_def]
  dsimp only
  rw [ite_eq_right (by simp), ite_eq_left (by simp)]
  unfold Telos.Frontend.Elab.ascribe
  refine (yields_lookup f).bind fun es hes => ?_
  rw [h2, h5] at hes
  subst hes
  rw [h2]
  change LogosTheories.qualifiedTerm f T = some g at h13
  unfold LogosTheories.qualifiedTerm at h13
  rw [h1] at h13
  rw [ite_eq_right (by simp)]
  have hread : Yields E (Telos.Frontend.Elab.readSort E.commands l (conv (.expr ys))) fun F => F.asTy = T :=
    yields_readSort hs.sorts hs.terms _ h9 h10 (sort_read h12) hok
  simp only [empties, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · refine hread.bind fun F hF => ?_
    subst hF
    split
    · obtain rfl := Option.some.inj h13
      exact (yields_intern _).mono fun n hn => hn ▸ shows_empty (t := .String [])
        (fun _ _ => by simp only [Node.toSmt, Node.toEo, Telos.Const.toEo]; rfl) (by simp) h14
    · rename_i e
      obtain rfl := Option.some.inj h13
      have he : LogosTheories.emptySeqTerm (.Seq e.asTy) = .seq_empty e.asTy := by
        have := e.asTy_ne_char
        generalize e.asTy = E at this
        cases E <;> first | rfl | exact absurd rfl this
      refine (yields_intern _).mono fun n hn => hn ▸ shows_empty (fun T hT => ?_) ?_ h14
      · have hv := empty_valid (.inl ⟨_, rfl, rfl⟩) hT
        simp only [Node.toSmt, Node.toEo, Telos.Const.toEo]
        change __eo_to_smt_seq_empty (__eo_to_smt_type (TypeNode.sequence e).toEo) = _
        rw [(TelosTable.toEo_valid hv).2]
        exact he.symm
      · intro j
        change LogosTheories.emptySeqTerm (.Seq e.asTy) ≠ _
        rw [he]
        simp
    · exact yields_throw
  · refine hread.bind fun F hF => ?_
    subst hF
    split
    · rename_i e
      obtain rfl := Option.some.inj h13
      refine (yields_intern _).mono fun n hn => hn ▸ shows_empty (fun T hT => ?_) (by simp [TypeNode.asTy, LogosTheories.emptySetTerm]) h14
      have hv := empty_valid (.inr ⟨_, rfl, rfl⟩) hT
      simp only [Node.toSmt, Node.toEo, Telos.Const.toEo]
      change __eo_to_smt_set_empty (__eo_to_smt_type (TypeNode.set e).toEo) = _
      rw [(TelosTable.toEo_valid hv).2]
      rfl
    · exact yields_throw

/-- `(as c S)` -/
theorem yields_as (hs : Inside E scope sc l bound) {xs : List Sexp} {r : Read} (hok : okAscribed xs = true)
    (hr : Means E.real scope sc (.expr (.atom "as" :: xs)) r) :
    Yields E (readTerm E.commands l (conv (.expr (.atom "as" :: xs)))) (Shows · r) := by
  obtain ⟨f, y, x, rfl, hx, hf, hw, hy⟩ := okAscribed_ok hok
  obtain ⟨F, F', h1, h2, h3⟩ := hr
  obtain ⟨s, rfl, -, h4⟩ := term_as h1
  obtain ⟨s', es', rfl, h5, h6⟩ := expands_qualified h2
  cases h6
  rw [conv_expr (by rw [unquote_plain (by decide)]; decide +kernel), unquote_plain (by decide), List.map_cons,
    List.map_cons, List.map_nil, conv, readTerm.eq_def]
  dsimp only
  rw [ite_eq_right (by simp), ite_eq_left (by simp)]
  exact TelosAscriptions.yields_ascribe hs.toInScope hx (okName_ok hf hx) hw h4 hy h5 h3

/-- `((as c S) x …)` -/
theorem yields_asApp (hs : Inside E scope sc l bound) {f : String} {is xs : List Sexp} {r : Read}
    (hxs : ∀ x ∈ xs, Agrees E scope x) (hok : okAscribed (.atom f :: is) = true) (hok' : okTerms bound xs = true)
    (hr : Means E.real scope sc (.expr (.expr (.atom "as" :: .atom f :: is) :: xs)) r) :
    Yields E (readTerm E.commands l (conv (.expr (.expr (.atom "as" :: .atom f :: is) :: xs)))) (Shows · r) := by
  obtain ⟨_, y, x, h, hx, hf, hw, hy⟩ := okAscribed_ok hok
  obtain ⟨h', rfl⟩ := List.cons.inj h
  obtain rfl := Sexp.atom.inj h'
  obtain ⟨F, F', h1, h2, h3⟩ := hr
  obtain ⟨s, es, rfl, h4, h5⟩ := term_asApp h1
  obtain ⟨s', es', rfl, h6, h7⟩ := expands_qualified h2
  have h8 := h3
  simp only [LogosTheories.read, Option.bind_eq_bind, Option.bind_eq_some_iff] at h8
  obtain ⟨rs, h8, -⟩ := h8
  rw [conv_ascribed, readTerm.eq_def]
  dsimp only
  have hall := fun Q => agree_all (Q := Q) hxs hs hok' (means_all h5 h7 h8)
  exact TelosAscriptions.yields_applied hs.toInScope hx (okName_ok hf hx) hw h4 hy h6 h8 h3
    (read := fun locals t _ => readTerm E.commands locals t) (expand := fun upto' _ scope body => readTerm upto' scope body) (hall _)
    fun _ _ _ => TelosTables.keeps_readTerm _ _ _

theorem agrees_below {E : Env W} {scope : SortScope} : ∀ (n : Nat) (x : Sexp), sizeOf x < n → Agrees E scope x
  | 0, x, hn => absurd hn (by omega)
  | n + 1, x, hn => by
    have ih : ∀ x, sizeOf x < n → Agrees E scope x := agrees_below n
    intro hs hok hr
    rename_i sc l bound r
    rcases x with a | (_ | ⟨h | ys, xs⟩)
    · rw [conv, readTerm.eq_def]
      dsimp only
      refine yields_atom hs.toInScope hr fun ha => ?_
      rw [okTerm] at hok
      cases h : symbolName a <;> simp_all
    · simp [okTerm] at hok
    · have hsize : ∀ x ∈ xs, sizeOf x < n := by
        intro x hx
        have := List.sizeOf_lt_of_mem hx
        simp only [Sexp.expr.sizeOf_spec, List.cons.sizeOf_spec] at hn
        omega
      by_cases h1 : h ∈ ["let", "forall", "exists", "_", "as"]
      · rw [okTerm] at hok
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl
        · rw [ite_eq_left rfl] at hok
          have hok' := hok
          unfold okLet at hok
          split at hok <;> try contradiction
          refine yields_let hs (fun b hb a t h => ih t ?_) (ih _ (hsize _ (by simp))) hok' hr
          have h2 := hsize _ List.mem_cons_self
          have h3 := List.sizeOf_lt_of_mem hb
          subst h
          simp only [Sexp.expr.sizeOf_spec, List.cons.sizeOf_spec] at h2 h3
          omega
        · rw [ite_eq_right (by decide), ite_eq_left (by simp)] at hok
          have hok' := hok
          unfold okQuantifier at hok
          split at hok <;> try contradiction
          · exact yields_quantifier (exist := false) hs (fun x hx => ih x (Nat.lt_of_le_of_lt hx (hsize _ (by simp)))) hok' hr
          · exact yields_quantifier (exist := false) hs (fun x hx => ih x (Nat.lt_of_le_of_lt hx (hsize _ (by simp)))) hok' hr
        · rw [ite_eq_right (by decide), ite_eq_left (by simp)] at hok
          have hok' := hok
          unfold okQuantifier at hok
          split at hok <;> try contradiction
          · exact yields_quantifier (exist := true) hs (fun x hx => ih x (Nat.lt_of_le_of_lt hx (hsize _ (by simp)))) hok' hr
          · exact yields_quantifier (exist := true) hs (fun x hx => ih x (Nat.lt_of_le_of_lt hx (hsize _ (by simp)))) hok' hr
        · rw [ite_eq_right (by decide), ite_eq_right (by simp), ite_eq_left rfl] at hok
          exact yields_constant hok hr
        · rw [ite_eq_right (by decide), ite_eq_right (by simp), ite_eq_right (by decide), ite_eq_left rfl] at hok
          rcases Bool.or_eq_true_iff.mp hok with hok | hok
          · exact yields_empty hs hok hr
          · exact yields_as hs hok hr
      · exact yields_application hs (fun x hx => ih x (hsize x hx)) h1 hok hr
    · unfold okTerm at hok
      split at hok <;> try contradiction
      · rename_i heq; simp at heq
      · rename_i u f is args heq
        obtain ⟨h1, rfl⟩ := List.cons.inj (Sexp.expr.inj heq)
        obtain rfl := Sexp.expr.inj h1
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
        obtain ⟨h2, h3⟩ := hok
        have hargs : ∀ x ∈ xs, Agrees E scope x := fun x hx => ih x (by
          have := List.sizeOf_lt_of_mem hx
          simp only [Sexp.expr.sizeOf_spec, List.cons.sizeOf_spec] at hn
          omega)
        rcases h2 with ⟨rfl, (h2 | h2) | h2⟩ | ⟨rfl, h2⟩
        · exact yields_family hs hargs h2 h3 hr
        · exact yields_named hs hargs h2 h3 hr
        · exact yields_divides hs hargs h2 h3 hr
        · exact yields_asApp hs hargs h2 h3 hr

/-- **Telos reads a term as Noesis does**: if Telos accepts it, then the two have the same SMT
term and the same sort. -/
theorem yields_term (hs : Inside E scope sc l bound) {x : Sexp} {r : Read} (hok : okTerm bound x = true)
    (hr : Means E.real scope sc x r) : Yields E (readTerm E.commands l (conv x)) (Shows · r) :=
  agrees_below _ x (Nat.lt_succ_self _) hs hok hr

end Noesis.TelosTerms
