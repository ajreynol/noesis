import TelosNames

/-!
# Operators applied to terms that Telos and Noesis read alike

A node that Telos gives a type has arguments with types, so what is proved of an operator with
well-typed arguments holds.
-/

namespace Noesis.TelosTyping

set_option autoImplicit false

open Smtm SmtEval
open LogosTheories (Read build Builder Builds)
open Telos (Node Op Kind TypeNode)
open Telos.Frontend
open TelosState TelosNodes TelosOperators TelosTable TelosApply TelosFunctions

attribute [local instance] TelosTheories.style

def Typed (n : Node) : Prop := ∃ T, n.checkedType = some T

theorem typed_real {c : Node} (h : Typed (realNode c)) : Typed c := by
  unfold realNode at h
  split at h
  · exact h
  · rename_i hc
    exact ⟨.integer, by simpa using hc⟩

theorem mapM_typed {cs : List Node} {Ts : List TypeNode} (h : cs.mapM Node.checkedType = some Ts) :
    ∀ c ∈ cs, Typed c := by
  intro c hc
  obtain ⟨hl, h⟩ := List.forall₂_iff_get.mp (mapM_types h)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  exact ⟨_, h i hi (hl ▸ hi)⟩

theorem typed_app {k : Kind} (hk : Applies k) {cs : List Node} (h : Typed (.app (.kind k) cs.toArray)) :
    ∀ c ∈ cs, Typed c := by
  obtain ⟨T, h⟩ := h
  rw [type_app hk] at h
  obtain ⟨Ts, h1, -⟩ := Option.bind_eq_some_iff.mp h
  exact mapM_typed h1

theorem typed_reals {cs ds : List Node} (hd : List.Forall₂ (fun c d => d = c ∨ d = realNode c) cs ds)
    (h : ∀ d ∈ ds, Typed d) : ∀ c ∈ cs, Typed c := by
  induction hd with
  | nil => simp
  | cons h1 _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · have := h _ List.mem_cons_self
      rcases h1 with rfl | rfl
      · exact this
      · exact typed_real this
    · exact ih (fun d hd => h d (List.mem_cons_of_mem _ hd)) c hc

theorem castNode_ite (cs : List Node) : ∃ ds, castNode (.kind .ITE) cs.toArray = .app (.kind .ITE) ds.toArray ∧
    List.Forall₂ (fun c d => d = c ∨ d = realNode c) cs ds := by
  have same : List.Forall₂ (fun c d => d = c ∨ d = realNode c) cs cs :=
    List.forall₂_same.mpr fun _ _ => .inl rfl
  rcases cs with _ | ⟨c, _ | ⟨t, _ | ⟨e, _ | ⟨f, cs⟩⟩⟩⟩
  · exact ⟨_, rfl, same⟩
  · exact ⟨_, rfl, same⟩
  · exact ⟨_, rfl, same⟩
  · by_cases h : ((isReal t && isInt e) || (isInt t && isReal e)) = true
    · exact ⟨[c, realNode t, realNode e], ite_eq_left h, .cons (.inl rfl) (.cons (.inr rfl) (.cons (.inr rfl) .nil))⟩
    · exact ⟨_, ite_eq_right h, same⟩
  · exact ⟨_, rfl, same⟩

/-- Telos applies the operator to the arguments, or to some of them as reals. -/
theorem castNode_form (k : Kind) (cs : List Node) : (∃ c, cs = [c] ∧ castNode (.kind k) cs.toArray = c) ∨
    ∃ ds, castNode (.kind k) cs.toArray = .app (.kind k) ds.toArray ∧
      List.Forall₂ (fun c d => d = c ∨ d = realNode c) cs ds := by
  have same : List.Forall₂ (fun c d => d = c ∨ d = realNode c) cs cs :=
    List.forall₂_same.mpr fun _ _ => .inl rfl
  have reals : List.Forall₂ (fun c d => d = c ∨ d = realNode c) cs (cs.map realNode) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun _ _ => .inr rfl)
  have at' : ∀ Ts, List.Forall₂ (fun c d => d = c ∨ d = realNode c) cs (realAt Ts cs.toArray).toList := by
    intro Ts
    refine List.forall₂_iff_get.mpr ⟨by simp [realAt], fun i h1 h2 => ?_⟩
    simp only [realAt, List.get_eq_getElem, Array.getElem_toList, Array.getElem_map, Array.getElem_zipIdx]
    split
    · exact .inr (by simp)
    · exact .inl (by simp)
  have same' : ∃ ds, Node.app (.kind k) cs.toArray = .app (.kind k) ds.toArray ∧
      List.Forall₂ (fun c d => d = c ∨ d = realNode c) cs ds := ⟨cs, rfl, same⟩
  have reals' : ∃ ds, Node.app (.kind k) (cs.toArray.map realNode) = .app (.kind k) ds.toArray ∧
      List.Forall₂ (fun c d => d = c ∨ d = realNode c) cs ds := ⟨_, by simp, reals⟩
  have at'' : ∀ Ts, ∃ ds, Node.app (.kind k) (realAt Ts cs.toArray) = .app (.kind k) ds.toArray ∧
      List.Forall₂ (fun c d => d = c ∨ d = realNode c) cs ds := fun Ts => ⟨_, by simp, at' Ts⟩
  unfold castNode
  dsimp only
  split
  · split
    · rename_i h
      split
      · left
        obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp (show cs.length = 1 by simpa using h)
        exact ⟨c, rfl, rfl⟩
      · exact .inr same'
    · exact .inr same'
  · right; split
    · exact reals'
    · exact same'
  all_goals first
    | exact .inr same'
    | (right; split; · exact reals'
       · exact same')
    | exact .inr (castNode_ite cs)
    | (right
       split
       · split
         · split
           · exact at'' _
           · exact same'
         · exact same'
       · exact same')

theorem typed_cast {k : Kind} (hk : Applies k) {cs : List Node} (h : Typed (castNode (.kind k) cs.toArray)) :
    ∀ c ∈ cs, Typed c := by
  rcases castNode_form k cs with ⟨c, rfl, h1⟩ | ⟨ds, h1, h2⟩ <;> rw [h1] at h
  · simpa using h
  · exact typed_reals h2 (typed_app hk h)

theorem typed_nest {k : Kind} (hk : Applies k) : ∀ {cs : List Node}, Typed (TelosTuples.nestNode k cs) → ∀ c ∈ cs, Typed c
  | [], _, _, hc => by simp at hc
  | c :: cs, h, d, hd => by
    have h1 := typed_cast (cs := [c, TelosTuples.nestNode k cs]) hk h
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h1 _ (by simp)
    · exact typed_nest hk (h1 _ (by simp)) d hd

theorem typed_combine {k : Kind} (hk : Applies k) {ar : Telos.Frontend.SmtOps.Arity} {cs : List Node} {n : Node}
    (hn : combine ar k cs = some n) (h : Typed n) : ∀ c ∈ cs, Typed c := by
  unfold combine at hn
  have hm : ∀ cs : List Node, Typed (castNode (.kind k) cs.toArray) → ∀ c ∈ cs, Typed c := fun _ => typed_cast hk
  change combineWith (fun cs => castNode (.kind k) cs.toArray) ar cs = some n at hn
  generalize hmk : (fun cs : List Node => castNode (.kind k) cs.toArray) = mk at hn
  replace hm : ∀ cs, Typed (mk cs) → ∀ c ∈ cs, Typed c := by subst hmk; exact hm
  clear hmk
  have left : ∀ (cs : List Node) (a : Node), Typed (cs.foldl (fun a b => mk [a, b]) a) → Typed a ∧ ∀ c ∈ cs, Typed c := by
    intro cs
    induction cs with
    | nil => exact fun a h => ⟨h, by simp⟩
    | cons b cs ih =>
      intro a h
      obtain ⟨h1, h2⟩ := ih _ h
      have := hm _ h1
      exact ⟨this a (by simp), by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact this c (by simp)
        · exact h2 c hc⟩
  have right : ∀ (cs : List Node) (n : Node), LogosTheories.rightAssoc (fun a b => mk [a, b]) cs = some n →
      Typed n → ∀ c ∈ cs, Typed c := by
    intro cs
    induction cs with
    | nil => intro n h; contradiction
    | cons a cs ih =>
      intro n hn h
      rcases cs with _ | ⟨b, _ | ⟨c, cs⟩⟩
      · contradiction
      · obtain rfl := Option.some.inj hn
        exact hm _ h
      · obtain ⟨m, h1, rfl⟩ := Option.map_eq_some_iff.mp hn
        have h2 := hm _ h
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact h2 d (by simp)
        · exact ih m h1 (h2 m (by simp)) d hd
  have links : ∀ (cs : List Node) (a b : Node),
      (∀ d ∈ (a :: b :: cs).zipWith (fun a b => mk [a, b]) (b :: cs), Typed d) → ∀ c ∈ a :: b :: cs, Typed c := by
    intro cs
    induction cs with
    | nil => intro a b h; exact hm [a, b] (h _ (by simp))
    | cons c cs ih =>
      intro a b h d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hm [d, b] (h _ (by simp)) d (by simp)
      · exact ih b c (fun e he => h e (by rw [List.zipWith_cons_cons]; exact List.mem_cons_of_mem _ he)) d hd
  unfold combineWith at hn
  split at hn
  · split at hn
    · obtain rfl := Option.some.inj hn; exact hm _ h
    · contradiction
  · split at hn
    · contradiction
    · obtain rfl := Option.some.inj hn; exact hm _ h
  · split at hn
    · contradiction
    · obtain rfl := Option.some.inj hn; exact hm _ h
  · rcases cs with _ | ⟨a, _ | ⟨b, cs⟩⟩
    · contradiction
    · contradiction
    · obtain rfl := Option.some.inj hn
      obtain ⟨h1, h2⟩ := left _ _ h
      have := hm _ h1
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · exact this c (by simp)
      · exact this c (by simp)
      · exact h2 c hc
  · exact right _ _ hn h
  · split at hn
    · obtain rfl := Option.some.inj hn; exact hm _ h
    · obtain rfl := Option.some.inj hn
      exact links _ _ _ (typed_app ⟨by simp, by simp, by simp⟩ h)
    · contradiction

/-- Whether the declaration is not of a quantifier. -/
def applies (d : SmtOps.Decl) : Bool :=
  match d.head with
  | .kind k | .nested k => !(k == .BOUND_VAR_LIST || k == .FORALL || k == .EXISTS)
  | _ => true

theorem builders_apply : ∀ x ∈ LogosTheories.builders.map (·.1), (look x).all applies = true := by
  decide +kernel

theorem builder_apply {x : String} {g : Builder} (h : TelosTheories.builder x = some g) :
    ∀ d ∈ look x, applies d = true := by
  obtain ⟨g', h1, -⟩ := Option.map_eq_some_iff.mp h
  exact List.all_eq_true.mp (builders_apply x (List.mem_map.mpr ⟨_, mem_of_lookup h1, rfl⟩))

theorem mem_resolve {ds : List SmtOps.Decl} {i m : Nat} {d : SmtOps.Decl}
    (h : Telos.Frontend.Elab.resolveOp ds.toArray i m = some d) : d ∈ ds := by
  unfold Telos.Frontend.Elab.resolveOp at h
  dsimp only at h
  rcases orElse_some h with h | h <;>
    exact List.mem_toArray.mp (Array.mem_filter.mp (Array.mem_of_find?_eq_some h)).1

theorem typed_op {x : String} {g : Builder} (hx : TelosTheories.builder x = some g) {cs : List Node} {n : Node} (hn : opNode x cs = some n) (h : Typed n) :
    ∀ c ∈ cs, Typed c := by
  obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.mp hn
  have hd := builder_apply hx d (mem_resolve h1)
  unfold applies at hd
  unfold headNode at h2
  split at h2
  · split at h2
    · rename_i h3
      obtain rfl : cs = [] := by simpa using h3
      simp
    · contradiction
  · rename_i k hk
    rw [hk] at hd
    exact typed_combine (by simpa [Applies, and_assoc] using hd) h2 h
  · rename_i k hk
    rw [hk] at hd
    split at h2 <;> try contradiction
    obtain rfl := Option.some.inj h2
    exact typed_nest (by simpa [Applies, and_assoc] using hd) h
  · contradiction

open TelosTuples (indexNode type_index) in
theorem typed_index {k : Kind} {is : List Int} {m : Nat} {cs : List Node} {n : Node} (hn : indexNode k is m cs = some n)
    (h : Typed n) : ∀ c ∈ cs, Typed c := by
  unfold indexNode at hn
  split at hn <;> try contradiction
  obtain rfl := Option.some.inj hn
  obtain ⟨T, h⟩ := h
  rw [type_index] at h
  obtain ⟨Ts, h1, -⟩ := Option.bind_eq_some_iff.mp h
  exact mapM_typed h1

/-- Nodes that stand for what Noesis has read, if they all have types. -/
theorem shows_args {cs : List Node} {rs : List Read} (h : List.Forall₂ Shows cs rs)
    (ht : ∀ c ∈ cs, Typed c) : ∃ Ts, List.Forall₂ Arg cs Ts ∧ Sorts Ts = rs.map (·.sort) ∧
      Terms cs = rs.map (·.term) ∧ LogosTheories.sortsOf (rs.map (·.term)) = rs.map (·.sort) := by
  induction h with
  | nil => exact ⟨[], .nil, rfl, rfl, rfl⟩
  | cons h _ ih =>
    obtain ⟨Ts, h1, h2, h3, h4⟩ := ih fun c hc => ht c (List.mem_cons_of_mem _ hc)
    obtain ⟨T, hT⟩ := ht _ List.mem_cons_self
    obtain ⟨h5, h6⟩ := h T hT
    refine ⟨T :: Ts, .cons ⟨hT, fun i hi => h5.numeral i (h5.term.symm.trans hi)⟩ h1, ?_, ?_, ?_⟩
    · rw [Sorts, List.map_cons, List.map_cons, h6, ← h2]
    · rw [Terms, List.map_cons, List.map_cons, h5.term, ← h3]
    · rw [LogosTheories.sortsOf, List.map_cons, List.map_cons, List.map_cons, ← h6, ← typeof_toSmt hT, h5.term]
      exact congrArg _ h4

/-- **A well-typed application is what Noesis builds.** -/
theorem build_shows {g : Builder} {f : List Node → Option Node} (hg : ∀ M, ∃ m, Builds M m g) (hf : Right g f)
    (ht : ∀ {cs n}, f cs = some n → Typed n → ∀ c ∈ cs, Typed c) {cs : List Node} {rs : List Read} {k : Nat}
    {n : Node} {r : Read} (hcs : List.Forall₂ Shows cs rs) (hn : f cs = some n) (hr : build g rs k = some r) :
    Shows n r := by
  intro T hT
  obtain ⟨Ts, h1, h2, h3, h4⟩ := shows_args hcs (ht hn ⟨T, hT⟩)
  obtain ⟨m, hb⟩ := hg default
  simp only [build, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
  obtain ⟨u, hu, hr⟩ := hr
  split at hr <;> try contradiction
  rename_i hsample
  simp only [Option.bind_eq_some_iff] at hr
  obtain ⟨u', hu', hr⟩ := hr
  split at hr <;> try contradiction
  obtain rfl := Option.some.inj hr
  have hv := hf h1 hn hT (by rw [h2, h3]; exact hu)
  refine ⟨hv, ?_⟩
  rw [← h4] at hu hu' hsample
  obtain ⟨v, hv', hs⟩ := hb.sort hsample.symm hu
  rw [hu'] at hv'
  obtain rfl := Option.some.inj hv'
  exact (typeof_toSmt hT).symm.trans ((congrArg _ hv.term).trans hs.symm)

end Noesis.TelosTyping
