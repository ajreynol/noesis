import Noesis.Proof.BoolIntExpr

/-!
# Transferring models and refutations to Boolean and integer problems

Use the typed cvc5 reader with the restrictions of the Boolean and integer
model. An accepted script has one query and no positive-arity declarations.
Its assertions have values for every sorted assignment of its constants.
-/

namespace Noesis.Cvc5.Reference

open SmtLib.BoolInt
open SmtLib.Syntax (Command)
open Eunoia (Scope Query)

/-- The reference theorem currently covers constants and ground operations. -/
def allowed : Command → Bool
  | .declareConst .. | .declareFun _ [] _ | .checkSat | .setInfo .. => true
  | .assertion s => supported s
  | _ => false

/-- The grammar stops at the first query. Only an optional exit may follow. -/
def readText (text : String) : Option Script := do
  let xs ← Lexer.readText .problem text
  let cmds ← SmtLib.Syntax.problem xs
  let tail := xs.drop cmds.length
  if tail ≠ [] ∧ tail ≠ [.expr [.atom "exit"]] then none else
  let .setLogic name :: rest := cmds | none
  let logic ← readLogic name
  if rest.all allowed then readCommands logic [] rest else none

/-- An allowed script declares and defines no sorts, and has integers. -/
private theorem resolve_allowed {name : String} {logic : Logic} {cs : List Command}
    (hl : readLogic name = some logic) (h : cs.all allowed) :
    SmtLib.Syntax.resolve (.setLogic name :: cs) = some (.setLogic name :: cs) := by
  have hr : SmtLib.Syntax.realLogic name = false := by
    unfold readLogic at hl
    split at hl <;> first | contradiction | decide +kernel
  have hn : SmtLib.Syntax.readNumerals false cs = cs := by
    clear hl hr
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      obtain ⟨hc, h⟩ := Bool.and_eq_true_iff.mp h
      cases c <;> simp_all [allowed, SmtLib.Syntax.readNumerals,
        SmtLib.Syntax.Expr.numerals_false]
  have : cs.any SmtLib.Syntax.Command.bindsSort = false := by
    rw [List.any_eq_false]
    intro c hc
    have ha := List.all_eq_true.mp h c hc
    cases c <;> simp_all [allowed, SmtLib.Syntax.Command.bindsSort]
  simp [SmtLib.Syntax.resolve, SmtLib.Syntax.readNumerals, hr, hn, SmtLib.Syntax.expandSorts,
    SmtLib.Syntax.Command.bindsSort, this]

private theorem parse_script_tail {xs cs} (h : SmtLib.Syntax.problem xs = some cs)
    {tail : List Command} (ht : (xs.drop cs.length).mapM SmtLib.Syntax.command = some tail) :
    xs.mapM SmtLib.Syntax.command = some (cs ++ tail) := by
  induction xs generalizing cs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [SmtLib.Syntax.problem, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, h⟩ := h
    rw [List.mapM_cons, hc]
    split at h
    · cases h
      simp only [List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero] at ht
      rw [ht]; rfl
    · contradiction
    · simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨rest, hr, rfl⟩ := h
      rw [ih hr (by simpa only [List.length_cons, List.drop_succ_cons] using ht)]
      rfl

private theorem append_exit {logic cs env p} (ha : cs.all allowed = true)
    (h : readCommands logic env cs = some p) :
    readCommands logic env (cs ++ [.exit]) = some p := by
  induction cs generalizing env p with
  | nil => contradiction
  | cons c cs ih =>
    have ht := (Bool.and_eq_true_iff.mp ha).2
    cases c with
    | checkSat =>
      rw [readCommands.eq_def] at h
      split at h <;> simp_all only [List.cons.injEq, reduceCtorEq, false_and, true_and, allowed,
        List.all_cons, Bool.false_and]
      subst cs
      exact h
    | declareConst x s | declareFun x _ s =>
      simp only [List.cons_append, readCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨d, hd, t, ht', hp⟩ := h
      exact ⟨d, hd, t, ih ht ht', hp⟩
    | assertion s =>
      simp only [List.cons_append, readCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨t, he, hp⟩ := h
      refine ⟨t, he, ?_⟩
      split at hp <;> simp_all only [↓reduceIte, reduceCtorEq, Option.bind_eq_some_iff]
      obtain ⟨p, hp, heq⟩ := hp
      exact ⟨p, ih trivial hp, heq⟩
    | setInfo key val =>
      rw [readCommands.eq_def] at h
      split at h <;> simp_all only [List.cons.injEq, reduceCtorEq, false_and]
      split at h <;> try contradiction
      rename_i hstatus
      simp only [List.cons_append, readCommands, hstatus, ↓reduceIte]
      exact ih trivial h
    | _ => simp [allowed] at ha

/-- The fragment check preserves the result of the full typed script reader. -/
theorem readText_typed {text p} (h : readText text = some p) : Cvc5.readText text = some p := by
  simp only [readText, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨xs, hx, cs, hcs, h⟩ := h
  split at h
  · contradiction
  rename_i htail
  have tails : xs.drop cs.length = [] ∨ xs.drop cs.length = [.expr [.atom "exit"]] := by
    by_cases h : xs.drop cs.length = []
    · exact .inl h
    · exact .inr (Classical.byContradiction fun hn => htail ⟨h, hn⟩)
  split at h <;> try contradiction
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨logic, hl, h⟩ := h
  split at h <;> try contradiction
  rename_i ha
  simp only [Cvc5.readText, hx, Option.bind_some, readScript]
  rcases tails with he | he
  · rw [parse_script_tail hcs (tail := []) (by rw [he]; rfl), List.append_nil]
    simp [hl, h]
  · rw [parse_script_tail hcs (tail := [.exit]) (by rw [he]; rfl)]
    simp [hl, append_exit ha h]

variable {A : Algebra α} {e : Value → α}

private theorem decl {logic env x s d} (h : declare logic env x [] s = some d) :
    SmtLib.symbolName x = some d.name ∧ env.lookup d.name = none ∧ d.domain = [] ∧
    ∃ ty : Ty, smt.sort s = some ty ∧ ∀ v : Value, v.ty = ty ↔ d.range = base v := by
  simp only [declare, Option.bind_eq_bind, Option.bind_eq_some_iff, List.mapM_nil] at h
  obtain ⟨name, hn, dom, hd, range, hs, h⟩ := h
  cases hd
  split at h
  · contradiction
  · rename_i guard
    cases h
    have fresh : env.lookup name = none := by
      cases he : env.lookup name with
      | none => rfl
      | some _ => simp [he] at guard
    refine ⟨readSymbol_sound hn, fresh, rfl, ?_⟩
    unfold readSort at hs
    split at hs <;> cases hs
    all_goals refine ⟨_, rfl, ?_⟩; intro v; cases v <;> simp [Value.ty, base]

/-- A name fresh in the typed reader is also fresh in the source environment. -/
private def Fresh (env : Env) (ρ : SmtLib.Env smt) : Prop :=
  ∀ x, env.lookup x = none → ρ x = none

private theorem Fresh.bind {env ρ} (hf : Fresh env ρ) (d : Decl) (v : Value) :
    Fresh ((d.name, .global d) :: env) (ρ.bind d.name (.val v)) := by
  intro x hx
  by_cases h : x = d.name
  · simp [List.lookup, h] at hx
  · apply Eq.trans _ (hf x (by simpa [List.lookup, beq_eq_false_iff_ne.mpr h] using hx))
    simp [SmtLib.Env.bind, h]

/-- Every declaration has its advertised sort. Every source assertion and
the corresponding typed tree have the same Boolean value. -/
structure Agreement (A : Algebra α) (e : Value → α) (I : String → Value)
    (p : Script) (r : SmtLib.Reading smt) : Prop where
  constants : ∀ d ∈ p.declarations, d.domain = [] ∧ d.range = base (I d.name)
  assertions : ∃ bs : List Bool,
    r.assertions = bs.map (fun b => some (Value.bool b)) ∧
    p.assertions.map (interpret A) = bs.map (fun b => e (.bool b))

/-- Declarations introduce fresh constants with no arguments. -/
private structure Decls (env : Env) (ds : List Decl) : Prop where
  fresh : ∀ d ∈ ds, env.lookup d.name = none
  distinct : (ds.map Decl.name).Nodup
  ground : ∀ d ∈ ds, d.domain = []

private theorem Decls.cons {env : Env} {ds} {d : Decl} (hf : env.lookup d.name = none) (hd : d.domain = [])
    (tail : Decls ((d.name, .global d) :: env) ds) : Decls env (d :: ds) := by
  have neq : ∀ c ∈ ds, c.name ≠ d.name := by
    intro c hc he
    have h := tail.fresh c hc
    simp [List.lookup, he] at h
  constructor
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hf
    · simpa [List.lookup, beq_eq_false_iff_ne.mpr (neq c hc)] using tail.fresh c hc
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, tail.distinct⟩
    intro hm
    obtain ⟨c, hc, he⟩ := List.mem_map.mp hm
    exact neq c hc he
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hd
    · exact tail.ground c hc

private def Typed (I : String → Value) (p : Script) : Prop :=
  ∀ d ∈ p.declarations, d.range = base (I d.name)

private def Reads (A : Algebra α) (e : Value → α) (I : String → Value)
    (ok : Prop) (env : Env) (p : Script) (m : Option (SmtLib.Reading smt)) : Prop :=
  Decls env p.declarations ∧
    ∃ r, m = some r ∧ (Typed I p → r.sorted) ∧ (ok → r.sorted → Agreement A e I p r)

private theorem commands (H : Operations A e) (I : String → Value) {logic : Logic} :
    ∀ cs {env ρ p} (ok : Prop), List.all cs allowed = true →
    readCommands logic env cs = some p → Fresh env ρ → (ok → EnvRel A e env ρ) →
    (∀ d ∈ p.declarations, A.atom d.name = e (I d.name)) →
    Reads A e I ok env p (SmtLib.meaning smt I ρ cs)
  | [], _, _, _, _, _, h, _, _, _ => by contradiction
  | .checkSat :: rest, _, _, _, _, _, h, _, _, _ => by
    rw [readCommands.eq_def] at h
    split at h <;> try (exfalso; simp_all only [List.cons.injEq, reduceCtorEq, false_and]; done)
    all_goals
      cases h
      exact ⟨⟨by simp, by simp, by simp⟩, _, rfl, fun _ => trivial,
        fun _ _ => ⟨by simp, [], rfl, rfl⟩⟩
  | .declareConst x s :: rest, env, ρ, p, ok, ha, h, hf, hr, hc
  | .declareFun x [] s :: rest, env, ρ, p, ok, ha, h, hf, hr, hc => by
    simp only [readCommands, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨d, hd, p, hp, rfl⟩ := h
    obtain ⟨hn, henv, hdom, ty, hs, hty⟩ := decl hd
    have hρ := hf _ henv
    obtain ⟨hds, r, hm, hsorted', hagree⟩ := commands H I rest (ok ∧ (I d.name).ty = ty)
      (Bool.and_eq_true_iff.mp ha).2 hp (hf.bind d (I d.name))
      (fun h => (hr h.1).bind ⟨hdom, (hty _).mp h.2, hc d (by simp)⟩)
      (fun d' hm => hc d' (List.mem_cons_of_mem _ hm))
    refine ⟨hds.cons henv hdom, { r with sorted := (I d.name).ty = ty ∧ r.sorted }, ?_, ?_, ?_⟩
    · simp only [SmtLib.meaning, hn, Option.bind_eq_bind, Option.bind_some, hρ, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, SmtLib.sorts, hs, hm]
      rfl
    · intro htyped
      exact ⟨(hty _).mpr (htyped d (by simp)),
        hsorted' (fun c hc => htyped c (List.mem_cons_of_mem _ hc))⟩
    · rintro hok ⟨ht, hs⟩
      have htail := hagree ⟨hok, ht⟩ hs
      refine ⟨?_, htail.assertions⟩
      intro d' hd'
      rcases List.mem_cons.mp hd' with rfl | hm
      · exact ⟨hdom, (hty _).mp ht⟩
      · exact htail.constants _ hm
  | .assertion s :: rest, env, ρ, p, ok, ha, h, hf, hr, hc => by
    simp only [readCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨t, ht, h⟩ := h
    split at h
    · contradiction
    rename_i hb
    simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨p, hp, rfl⟩ := h
    obtain ⟨hs, ha⟩ := Bool.and_eq_true_iff.mp ha
    obtain ⟨hds, r, hm, hsorted', hagree⟩ := commands H I rest ok ha hp hf hr hc
    refine ⟨hds, { r with assertions := SmtLib.denote smt ρ s :: r.assertions }, ?_, hsorted', ?_⟩
    · simp only [SmtLib.meaning, hm]; rfl
    · intro hok hsorted
      have htail := hagree hok hsorted
      obtain ⟨bs, hrs, hts⟩ := htail.assertions
      refine ⟨htail.constants, ?_⟩
      obtain ⟨v, hv, hsort, he⟩ := expr H (hr hok) s hs ht
      cases v with
      | int => exact False.elim (hb (by rw [hsort]; rfl))
      | bool b => exact ⟨b :: bs, by simp [hv, hrs]; rfl, by simp [he, hts]⟩
  | .setInfo key val :: rest, env, ρ, p, ok, ha, h, hf, hr, hc => by
    have htail : readCommands logic env rest = some p := by
      rw [readCommands.eq_def] at h
      split at h <;> simp_all only [List.cons.injEq, reduceCtorEq, false_and]
      split at h <;> first | assumption | contradiction
    simp only [SmtLib.meaning]
    exact commands H I rest ok (Bool.and_eq_true_iff.mp ha).2 htail hf hr hc
  | .declareFun _ (_ :: _) _ :: _, _, _, _, _, ha, _, _, _, _
  | .declareSort .. :: _, _, _, _, _, ha, _, _, _, _
  | .defineSort .. :: _, _, _, _, _, ha, _, _, _, _
  | .defineFun .. :: _, _, _, _, _, ha, _, _, _, _
  | .setLogic _ :: _, _, _, _, _, ha, _, _, _, _
  | .setOption .. :: _, _, _, _, _, ha, _, _, _, _
  | .exit :: _, _, _, _, _, ha, _, _, _, _ => by simp [allowed] at ha

private theorem readText_spec {text p} (h : readText text = some p) :
    ∃ xs, Lexer.Reads .problem text.toList xs ∧
      ∀ (I : String → Value) (A : Algebra α) (e : Value → α), Operations A e →
      (∀ d ∈ p.declarations, A.atom d.name = e (I d.name)) →
      Decls [] p.declarations ∧ ∃ r, SmtLib.problemMeaning smt I .empty xs = some r ∧
        (Typed I p → r.sorted) ∧ (r.sorted → Agreement A e I p r) := by
  simp only [readText, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨xs, hx, cs, hcs, h⟩ := h
  split at h
  · contradiction
  split at h <;> try contradiction
  rename_i name rest _
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨logic, hl, h⟩ := h
  split at h <;> try contradiction
  rename_i ha
  refine ⟨xs, Lexer.readText_iff.mp hx, ?_⟩
  intro I A e H hc
  obtain ⟨hd, r, hr, hs, he⟩ := commands H I rest True ha h
    (ρ := .empty) (fun _ _ => rfl) (fun _ _ => True.intro) hc
  refine ⟨hd, r, ?_, hs, he trivial⟩
  simp only [SmtLib.problemMeaning, hcs, Option.bind_some, resolve_allowed hl ha]
  exact hr

/-- Every source assertion is defined and agrees with its typed tree under
every sorted interpretation. -/
theorem readText_agrees {text p} (h : readText text = some p) :
    ∃ xs, Lexer.Reads .problem text.toList xs ∧
      ∀ (I : String → Value) (A : Algebra α) (e : Value → α), Operations A e →
      (∀ d ∈ p.declarations, A.atom d.name = e (I d.name)) →
      ∃ r, SmtLib.problemMeaning smt I .empty xs = some r ∧
        (r.sorted → Agreement A e I p r) := by
  obtain ⟨xs, hx, H⟩ := readText_spec (α := α) h
  refine ⟨xs, hx, ?_⟩
  intro I A e ops hc
  obtain ⟨_, r, hr, _, ha⟩ := H I A e ops hc
  exact ⟨r, hr, ha⟩

/-- The interface to a particular proof checker. It suffices to embed ground
values and prove the primitive equations with the declared constants in scope. -/
structure Embedding (N : Model) (sig : Scope) (q : Query) where
  encode : Value → N.Val
  truth : encode (.bool true) = N.true
  sorted : ∀ v, ∃ s, N.sort (base v).cpc = some s ∧ N.inSort s (encode v)
  ops : ∀ J, Operations (semantics N sig (N.interp q.consts J)) (some ∘ encode)

private theorem lower_declarations {sig p q} (hl : lowerScript sig p = some q) :
    q.consts = p.declarations.map (fun d => (d.name, d.cpcType)) := by
  unfold lowerScript at hl
  split at hl <;> try contradiction
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
  obtain ⟨_, _, hl⟩ := hl
  split at hl <;> cases hl
  rfl

private theorem truth : smt.true = Value.bool true := by
  simp [SmtLib.Structure.true, smt]

/-- Declared names are distinct and each type is a Boolean or integer sort. -/
structure Ground (q : Query) : Prop where
  distinct : (q.consts.map Prod.fst).Nodup
  types : ∀ c ∈ q.consts, ∃ s : BaseSort, c.2 = s.cpc

private theorem atom_of_lower {N sig p q} (B : Embedding N sig q)
    (hl : lowerScript sig p = some q) (I : String → Value) :
    ∀ d ∈ p.declarations,
      (semantics N sig (N.interp q.consts (B.encode ∘ I))).atom d.name =
        some (B.encode (I d.name)) := by
  intro d hd
  have hm : d.name ∈ q.consts.map Prod.fst := by
    rw [lower_declarations hl, List.map_map]
    exact List.mem_map_of_mem hd
  simp [semantics, Model.constValue, Model.interp, hm]

/-- No assumption about a satisfying assignment is needed for the shape of
the declarations. The reader checks freshness even for unused names. -/
theorem ground_of_lower {sig text p q} (hp : readText text = some p)
    (hl : lowerScript sig p = some q) : Ground q := by
  -- The declaration invariant is independent of values. Project it from
  -- the reader proof using the one-element algebra.
  let A : Algebra Unit := ⟨fun _ => (), fun _ => (), fun _ _ => ()⟩
  have ops : Operations A (fun _ => ()) := by constructor <;> intros <;> rfl
  obtain ⟨_, _, hagree⟩ := readText_spec (α := Unit) hp
  have hd := (hagree (fun _ => .bool true) A _ ops (fun _ _ => rfl)).1
  constructor
  · rw [lower_declarations hl, List.map_map]
    exact hd.distinct
  · intro c hc
    rw [lower_declarations hl] at hc
    obtain ⟨d, hm, rfl⟩ := List.mem_map.mp hc
    exact ⟨d.range, by simp [Decl.cpcType, hd.ground d hm]⟩

/-- A satisfying assignment for the lowered assertions gives a model of
the problem text when its constants and truth values can be decoded. -/
theorem satisfiableText_of_model {N sig text p q} (B : Embedding N sig q)
    (hp : readText text = some p) (hl : lowerScript sig p = some q)
    (hfalse : B.encode (.bool false) ≠ N.true)
    (I : String → Value) (ht : ∀ c ∈ q.consts, c.2 = (base (I c.1)).cpc)
    (hall : ∀ t ∈ q.formulas,
      Model.value N sig (N.interp q.consts (B.encode ∘ I)) .empty t = some N.true) :
    SmtLib.SatisfiableText smt text := by
  obtain ⟨xs, hx, hagree⟩ := readText_spec (α := Option N.Val) hp
  obtain ⟨hd, r, hr, hsorted, ha⟩ :=
    hagree I _ _ (B.ops (B.encode ∘ I)) (atom_of_lower B hl I)
  have hs : r.sorted := by
    apply hsorted
    intro d hm
    have h := ht (d.name, d.cpcType) (by rw [lower_declarations hl]; exact List.mem_map_of_mem hm)
    simp only [Decl.cpcType, hd.ground d hm, List.foldr_nil] at h
    have hinj (a b : BaseSort) : a.cpc = b.cpc → a = b := by
      cases a <;> cases b <;> decide
    exact hinj _ _ h
  refine ⟨xs, hx, I, r, hr, hs, ?_⟩
  obtain ⟨bs, hb, he⟩ := (ha hs).assertions
  rw [hb]
  intro v hv
  obtain ⟨b, hm, rfl⟩ := List.mem_map.mp hv
  cases b with
  | true => exact congrArg some truth.symm
  | false =>
    have hmem := List.mem_map_of_mem (f := fun b => some (B.encode (.bool b))) hm
    have hvals := (lowerScript_sound N sig (N.interp q.consts (B.encode ∘ I)) hl).trans he
    simp only [Function.comp_apply] at hvals
    rw [← hvals] at hmem
    obtain ⟨t, htm, heq⟩ := List.mem_map.mp hmem
    exact False.elim (hfalse (Option.some.inj (heq.symm.trans (hall t htm))))

/-- A refutation of the lowered assertions refutes the original text. -/
theorem unsatisfiableText_of_refuted {N sig text p q} (B : Embedding N sig q)
    (hp : readText text = some p) (hl : lowerScript sig p = some q)
    (href : Model.RefutedTerms N sig q.consts q.formulas) :
    SmtLib.UnsatisfiableText smt text := by
  obtain ⟨xs, hx, hagree⟩ := readText_agrees (α := Option N.Val) hp
  have hc := lower_declarations hl
  let J (I : String → Value) := B.encode ∘ I
  let A (I : String → Value) := semantics N sig (N.interp q.consts (J I))
  have hconst := atom_of_lower B hl
  refine ⟨xs, hx, ?_, ?_⟩
  · intro I
    obtain ⟨r, hr, ha⟩ := hagree I _ _ (B.ops (J I)) (hconst I)
    refine ⟨r, hr, ?_⟩
    intro hs v hv
    obtain ⟨bs, hb, _⟩ := (ha hs).assertions
    rw [hb] at hv
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
    rfl
  · rintro ⟨I, r, hr, hs, hall⟩
    obtain ⟨r', hr', ha⟩ := hagree I _ _ (B.ops (J I)) (hconst I)
    obtain rfl := Option.some.inj (hr'.symm.trans hr)
    have H := ha hs
    apply href.2.2
    refine ⟨J I, ?_, ?_⟩
    · intro c hm
      rw [hc] at hm
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
      obtain ⟨hdom, hrange⟩ := H.constants d hd
      simp only [Decl.cpcType, hdom, List.foldr_nil, hrange]
      exact B.sorted (I d.name)
    · intro t ht
      obtain ⟨bs, hb, he⟩ := H.assertions
      have hm := List.mem_map_of_mem (f := Model.value N sig (N.interp q.consts (J I)) .empty) ht
      rw [lowerScript_sound N sig _ hl] at hm
      change _ ∈ p.assertions.map (interpret (A I)) at hm
      rw [he] at hm
      obtain ⟨b, hmem, hv⟩ := List.mem_map.mp hm
      rw [hb] at hall
      have hv' := hall _ (List.mem_map_of_mem hmem)
      rw [truth] at hv'
      have heq : Value.bool b = Value.bool true := Option.some.inj hv'
      rw [← hv]
      change some (B.encode (.bool b)) = _
      rw [heq, B.truth]

end Noesis.Cvc5.Reference
