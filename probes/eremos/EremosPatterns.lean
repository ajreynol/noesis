import EremosCalls
import EremosSyntax
import EremosOperatorFrames
import EremosExpressions

/-!
# Reading any term

Whatever term Eremos reads, the names still agree with Noesis's afterwards, and only nodes are
added. We need this for the patterns of quantifiers, which are no part of an assertion.

Eremos reads the body of a function anew for each call, and remembers what it gives. We show that this is
right where the names in the body stand for the same, which the functions defined earlier are used for.
-/

namespace Noesis.EremosNodes

set_option autoImplicit false

open Smtm SmtEval
open Eremos (Node Op Srt Builder ReadM Global Item Locals)
open Eremos.Reader (Task start run)
open SmtLib.Syntax (SortScope)
open EremosNames (Top Within Shown shown_back CallOk CallsOk SameName ProperNames)

open EremosLexer (ofSexp)
open ReaderSyntax
open DatatypeSyntax (castTerm_self)
open LogosTheories (Read Scope applyDefined)

/-! ## Terms that only Eremos reads -/

/-- The nodes that an item stands for exist. -/
def Valid (b : Builder) (j : Item) : Prop := ∀ i ∈ itemNodes j, i < b.nodes.size

/-- The nodes that names in scope stand for exist. -/
def Held (l : Locals) (b : Builder) : Prop :=
  ∀ (x : String) (j : Item), l.names[x]? = some j → Valid b j

theorem Valid.adds {b b' : Builder} {j : Item} (h : Valid b j) (ha : Adds b b') : Valid b' j :=
  fun i hi => Nat.lt_of_lt_of_le (h i hi) ha.nodes.size

theorem Held.adds {l : Locals} {b b' : Builder} (h : Held l b) (ha : Adds b b') : Held l b' :=
  fun x j hj => (h x j hj).adds ha

theorem Held.insert {l : Locals} {b : Builder} {x : String} {j : Item} {d : Nat} (h : Held l b)
    (hj : Valid b j) :
    Held { names := l.names.insert x j, depth := d } b := by
  intro y k hk
  simp only [Std.TreeMap.getElem?_insert] at hk
  split at hk
  · obtain rfl := Option.some.inj hk
    exact hj
  · exact h y k hk

theorem Held.bind {b : Builder} : ∀ {names : List String} {is : List Item} {l : Locals}, Held l b →
    (∀ i ∈ is, Valid b i) → Held (Locals.bind l names is) b
  | [], _, _, h, _ => h
  | _ :: _, [], _, h, _ => h
  | x :: names, i :: is, l, h, hi =>
    Held.bind (l := { names := l.names.insert x i, depth := l.depth }) (h.insert (hi i (by simp)))
      fun j hj => hi j (by simp [hj])

/-! ## Terms that both read -/

theorem Shows.after {b b' : Builder} {j : Item} {r : Read} (h : Shows b j r) (hb : Good b)
    (ha : Adds b b') :
    Shows b' j r := by
  cases h with
  | term hi hs => exact .term (Has.adds hi hb ha) hs
  | regex h hs => exact .regex h hs

theorem Shows.typed {b : Builder} {j : Item} {r : Read} (h : Shows b j r) (hb : Good b) :
    __smtx_typeof r.term = r.sort := by
  cases h with
  | term hi hs =>
    have := hb.typeof hi.sort
    rw [hi.term] at this
    rw [this, hs]
  | regex h hs => rw [EremosTexts.regex?_sort h, hs]

theorem Shows.valid {b : Builder} {j : Item} {r : Read} (h : Shows b j r) (hb : Good b) :
    Valid b j := by
  cases h with
  | term hi => simpa [Valid, itemNodes] using hb.size ▸ hi.lt
  | regex => simp [Valid, itemNodes]

/-- What is in scope at a term, for Noesis and for Eremos. `items` is what the file declares. -/
structure InScope (items : List (String × LogosTheories.Item)) (sc : Scope) (l : Locals)
    (b : Builder) : Prop where
  bound : ∀ (x : String) (j : Item), l.names[x]? = some j →
    ∃ r, (sc.items.lookup x = some (.value r) ∨ sc.items.lookup x = some (.term r)) ∧ Shows b j r
  bars : ∀ (x : String) (j : Item), l.names[x]? = some j → Name x
  free : ∀ (x : String), l.names[x]? = none → sc.items.lookup x = items.lookup x
  depth : sc.binders.length = l.depth

/-- What is not a name is never bound. -/
theorem InScope.unbound {items : List (String × LogosTheories.Item)} {sc : Scope} {l : Locals}
    {b : Builder} (h : InScope items sc l b) {x : String} (hx : ¬Name x) :
    sc.items.lookup x = items.lookup x := by
  refine h.free x ?_
  cases hl : l.names[x]? with
  | none => rfl
  | some j => exact absurd (h.bars x j hl) hx

theorem InScope.adds {items : List (String × LogosTheories.Item)} {sc : Scope} {l : Locals}
    {b b' : Builder}
    (h : InScope items sc l b) (hb : Good b) (ha : Adds b b') : InScope items sc l b' where
  bound x j hj := by
    obtain ⟨r, hr, hs⟩ := h.bound x j hj
    exact ⟨r, hr, hs.after hb ha⟩
  bars := h.bars
  free := h.free
  depth := h.depth

theorem InScope.held {items : List (String × LogosTheories.Item)} {sc : Scope} {l : Locals}
    {b : Builder}
    (h : InScope items sc l b) (hb : Good b) : Held l b := fun x j hj =>
  let ⟨_, _, hs⟩ := h.bound x j hj
  hs.valid hb

variable {real : Bool} {scope : SortScope} {n : Nat} {top : Top} {items : List (String × LogosTheories.Item)}

theorem InScope.replace {b : Builder} {item : Read → LogosTheories.Item} (hitem : item = .value ∨ item = .term) :
    ∀ {rs : List (String × Read)} {is : List Item} {sc : Scope} {l : Locals},
    InScope items sc l b → (∀ p ∈ rs, Name p.1) → List.Forall₂ (Shows b) is (rs.map (·.2)) →
    InScope items (sc.replace item rs) (Locals.bind l (rs.map (·.1)) is) b
  | [], [], sc, l, h, _, _ => h
  | (x, r) :: rs, i :: is, sc, l, h, hn, .cons hi his => by
    refine InScope.replace hitem (rs := rs) (is := is) (l := { names := l.names.insert x i, depth :=
      l.depth }) ?_ (fun p hp => hn p (.tail _ hp)) his
    constructor
    · intro y j hj
      simp only [Std.TreeMap.getElem?_insert] at hj
      by_cases hy : x = y
      · subst hy
        simp only [Std.ReflCmp.compare_self, ite_true, Option.some.injEq] at hj
        subst hj
        exact ⟨r, by rcases hitem with rfl | rfl <;> simp, hi⟩
      · rw [ite_eq_right (by simpa using hy)] at hj
        obtain ⟨r', hr', hs⟩ := h.bound y j hj
        have : (y == x) = false := by simpa using Ne.symm hy
        exact ⟨r', by simpa [List.lookup_cons, this] using hr', hs⟩
    · intro y j hj
      simp only [Std.TreeMap.getElem?_insert] at hj
      split at hj
      · rename_i hxy
        obtain rfl : x = y := by simpa using hxy
        exact hn (x, r) (.head _)
      · exact h.bars y j hj
    · intro y hy
      simp only [Std.TreeMap.getElem?_insert] at hy
      split at hy
      · contradiction
      · rename_i hxy
        have : (y == x) = false := by simpa using fun e : y = x => hxy (by simp [e])
        simpa [List.lookup_cons, this] using h.free y hy
    · exact h.depth

/-! ## Names in scope -/

/-- Something is bound, so Eremos does not read a `:named`. -/
def Inner (l : Locals) : Prop := l.depth ≠ 0 ∨ l.names.isEmpty = false

theorem insert_all : ∀ (xs : List (String × Item)) (t : Std.TreeMap String Item),
    t.insertMany xs = xs.foldl (fun t x => t.insert x.1 x.2) t
  | [], _ => Std.TreeMap.insertMany_nil
  | (x, i) :: xs, t => by rw [Std.TreeMap.insertMany_cons, insert_all, List.foldl_cons]

theorem insert_some : ∀ (xs : List (String × Item)) (t : Std.TreeMap String Item), t.isEmpty = false →
    (xs.foldl (fun t x => t.insert x.1 x.2) t).isEmpty = false
  | [], _, h => h
  | x :: xs, t, _ => insert_some xs _ (by simp)

theorem Inner.bind {l : Locals} (h : Inner l) (names : List String) (is : List Item) :
    Inner (Locals.bind l names is) := h.imp id (insert_some _ _)

theorem called_eq (params : List (String × Srt)) (js : List Nat) (d : Nat) :
    called params js d = Locals.bind { depth := d } (params.map (·.1)) (js.map .term) := by
  unfold called Locals.bind
  rw [Std.TreeMap.ofList_eq_insertMany_empty, insert_all]

theorem called_inner {params : List (String × Srt)} {js : List Nat} {d : Nat} (hp : params ≠ [])
    (hk : js.length = params.length) : Inner (called params js d) := by
  rw [called_eq]
  rcases params with _ | ⟨p, params⟩
  · contradiction
  rcases js with _ | ⟨j, js⟩
  · simp at hk
  refine .inr ?_
  simp only [Locals.bind, List.map_cons, List.zip_cons_cons, List.foldl_cons]
  exact insert_some _ _ (by simp)

/-! ## Calls -/

/-- Where Eremos reads `x`, the result is the same whatever else is left to do. If Noesis reads `x` too, then
it is the same term. -/
def Reads (real : Bool) (scope : SortScope) (n : Nat) (top : Top) (items : List (String × LogosTheories.Item))
    (x : Sexp) : Prop :=
  ∀ {l : Locals} {b : Builder} {tasks : List Task} {done : List Item} {R : Item × Builder},
    Within real scope n top items b → Held l b → Inner l → run (.read (ofSexp x) l :: tasks) done b = .ok R →
    ∃ i b1, Does [.read (ofSexp x) l] [] b [i] b1 ∧ Goes real scope n top items b b1 ∧ Valid b1 i ∧
      ∀ (sc : Scope) (r : Read), InScope items sc l b → Means real scope sc x r → Shows b1 i r

/-- What we need of the bodies of the functions that were defined before. -/
def Bodies (real : Bool) (n : Nat) (top : Top) : Prop :=
  ∀ k < top.level, ∀ (scope : SortScope) (items : List (String × LogosTheories.Item)) (x : Sexp),
    ProperNames x → Reads real scope n ⟨top.items, k⟩ items x

theorem castRead_self {T : SmtType} {r r' : Read} (hs : r.sort = T) (h : LogosTheories.castRead T r = some r') :
    r' = r := by
  subst hs
  unfold LogosTheories.castRead at h
  split at h <;> try contradiction
  rw [castTerm_self] at h
  exact (Option.some.inj h).symm

theorem castReads_self : ∀ {Ts : List SmtType} {rs rs' : List Read}, rs.map (·.sort) = Ts →
    LogosTheories.castReads Ts rs = some rs' → rs' = rs
  | [], [], _, _, h => (Option.some.inj h).symm
  | T :: Ts, r :: rs, rs', hs, h => by
    simp only [LogosTheories.castReads, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨r1, h1, rs1, h2, rfl⟩ := h
    rw [List.map_cons, List.cons.injEq] at hs
    rw [castRead_self hs.1 h1, castReads_self hs.2 h2]
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp at h

theorem shown_shows {b : Builder} {js : List Nat} {rs : List Read} (h : List.Forall₂ (Shows b) (js.map .term) rs) :
    List.Forall₂ (Shown b) js rs := by
  rw [List.forall₂_map_left_iff] at h
  exact h.imp fun j r h => by cases h with | term hi hs => exact ⟨_, hi, hs⟩

theorem shows_shown {b : Builder} {js : List Nat} {rs : List Read} (h : List.Forall₂ (Shown b) js rs) :
    List.Forall₂ (Shows b) (js.map .term) rs := by
  rw [List.forall₂_map_left_iff]
  exact h.imp fun j r ⟨s, hi, hs⟩ => .term hi hs

/-- Arguments that Eremos takes have the sorts of the parameters. -/
theorem sorts_shown {b : Builder} {params : List (String × Srt)} {js : List Nat}
    (h : List.Forall₂ (fun p a => b.sorts[a]? = some p.2) params js) :
    ∀ {rs : List Read}, List.Forall₂ (Shown b) js rs → rs.map (·.sort) = params.map (·.2.toSmt) := by
  induction h with
  | nil => intro rs h; cases h; rfl
  | cons h1 _ ih =>
    intro rs h
    cases h with
    | cons h2 h3 =>
      obtain ⟨s, h2, h4⟩ := h2
      obtain rfl := Option.some.inj (h1.symm.trans h2.sort)
      rw [List.map_cons, List.map_cons, h4, ih h3]

theorem valid_terms {b : Builder} {is : List Item} {js : List Nat} (h : is = js.map .term)
    (hv : ∀ i ∈ is, Valid b i) :
    ∀ j ∈ js, j < b.nodes.size := fun j hj => hv (.term j) (by rw [h]; exact List.mem_map_of_mem hj)
      j (by simp [itemNodes])

theorem Held.empty (d : Nat) (b : Builder) : Held { depth := d } b := fun x j h => by simp at h

/-- **A call gives what the function gives,** whether Eremos reads the body or remembers what it gave. -/
theorem call_goes {b : Builder} {f : String} {params : List (String × Srt)} {result : Srt} {body : Eremos.Sexp}
    {k d : Nat} {is done : List Item} {tasks : List Task} {R : Item × Builder} {o : Option LogosTheories.Item}
    (hw : Bodies real n top) (ha : Within real scope n top items b)
    (hn : SameName real top.items b f o (.function params result body k)) (hl : k < top.level)
    (hk : is.length = params.length) (hv : ∀ i ∈ is, Valid b i)
    (h : run (.call f params result body k d :: tasks) (is.reverse ++ done) b = .ok R) :
    ∃ i b1, Does [.call f params result body k d] is.reverse b [i] b1 ∧ Goes real scope n top items b b1 ∧
      Valid b1 i ∧ ∀ (m : Nat) (F : List LogosTheories.Variable → List Read → Option Read)
        (binders : List LogosTheories.Variable) (rs : List Read) (r : Read), o = some (.function m F) →
          binders.length = d → List.Forall₂ (Shows b) is rs → F binders rs = some r → Shows b1 i r := by
  cases hn with
  | @function _ scope0 items0 names _ _ y F0 F' _ hx hne hps hy hbar he hs' hs hn' ht =>
  obtain ⟨js, rfl, hsorts, h'⟩ := run_call hk hs' h
  have hj := valid_terms rfl hv
  rcases h' with ⟨i, hc, hd⟩ | hgo
  · obtain ⟨-, m, F, hF, hok⟩ := ha.calls _ _ _ _ hc
    cases hF.symm.trans ht
    refine ⟨.term i, b, hd, ⟨ha, .refl b⟩, by simpa [Valid, itemNodes] using hok.node, ?_⟩
    intro m' F' binders rs r hF' hb hrs hr
    cases hF'
    obtain ⟨s, hi, hs⟩ := hok.shown binders rs r hb (shown_shows hrs) hr
    exact .term hi hs
  have hin : Within real scope0 n ⟨top.items, k⟩ items0 (entered b names) := {
    hs with
    good := ⟨ha.good.1, ha.good.2, ha.good.3, ha.good.4, ha.good.5⟩
    count := ha.count
    names := fun z g hz => (hn' z g hz).grow (b' := entered b names) ha.good (.refl _) (.refl _) (.refl _) fun _ _ _ h => h
    calls := ha.calls.grow (b' := entered b names) ha.good (.refl _) (.refl _) rfl fun _ _ _ h => h
    checking := ha.checking
    numerals := ha.numerals }
  have hjk : js.length = params.length := by simpa using hk
  obtain ⟨j, b1, hd1, hg1, hv1, hshow⟩ := hw k hl scope0 items0 y hbar (l := called params js d) hin
    (by rw [called_eq]; exact (Held.empty d _).bind fun i hi => hv i hi) (called_inner hne hjk)
    ((hgo tasks done).symm.trans h)
  obtain ⟨i, rfl, hsort, hd2⟩ := run_return (hd1.rest ((hgo tasks done).symm.trans h))
  have key : ∀ (binders : List LogosTheories.Variable) (rs : List Read) (r : Read), binders.length = d →
      List.Forall₂ (Shown b) js rs → applyDefined items0 (params.map (·.1)) (params.map (·.2.toSmt)) result.toSmt F'
        binders rs = some r → Shown b1 i r := by
    intro binders rs r hb hrs hr
    simp only [applyDefined, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨rs', hr1, r0, hr2, hr3⟩ := hr
    obtain rfl := castReads_self (sorts_shown hsorts hrs) hr1
    have hl2 : (params.map (·.1)).length = rs'.length := by rw [List.length_map, ← hrs.length_eq, hjk]
    have hz1 : ((params.map (·.1)).zip rs').map (·.1) = params.map (·.1) := by
      rw [List.map_fst_zip]; omega
    have hz2 : ((params.map (·.1)).zip rs').map (·.2) = rs' := by
      rw [List.map_snd_zip]; omega
    have hsc : InScope items0 (Scope.replace { items := items0, binders } .value ((params.map (·.1)).zip rs'))
        (called params js d) (entered b names) := by
      have := InScope.replace (item := .value) (.inl rfl) (rs := (params.map (·.1)).zip rs') (is := js.map .term)
        (sc := { items := items0, binders }) (l := { depth := d }) (items := items0) (b := entered b names)
        ⟨by simp, by simp, fun _ _ => rfl, hb⟩
        (fun p hp => by
          obtain ⟨q, hq, h⟩ := List.mem_map.mp (List.of_mem_zip hp).1
          exact h ▸ hps q hq)
        (by
          rw [hz2]
          exact shows_shown (hrs.imp fun _ _ h => h.grow (b' := entered b names) ha.good (.refl _) (.refl _)))
      rwa [hz1, ← called_eq] at this
    have h0 := hshow _ r0 hsc ⟨F0, F', hy, he, hr2⟩
    cases h0 with | term h1 h2 =>
    obtain rfl := Option.some.inj (hsort.symm.trans h1.sort)
    rw [castRead_self h2 hr3]
    exact ⟨_, h1, h2⟩
  have hi : i < b1.nodes.size := by simpa [Valid, itemNodes] using hv1
  refine ⟨.term i, _, fun tasks done => (hgo tasks done).trans ((hd1 _ done).trans (hd2 tasks done)), ⟨?_, ?_⟩, ?_, ?_⟩
  · exact {
      ha.toSameScope with
      good := ⟨hg1.1.good.1, hg1.1.good.2, hg1.1.good.3, hg1.1.good.4, hg1.1.good.5⟩
      count := hg1.1.count
      names := fun x g hz => (ha.names x g hz).grow
        (b' := returned b1 ⟨b.globals, b.sortNames⟩ f js d i) ha.good hg1.2.nodes hg1.2.sorts
        (by show Grows b.scopes b1.scopes; rw [hg1.2.scopes]; exact .refl _) fun _ _ _ h => h
      calls := by
        intro f' args' d' i' hc
        simp only [returned, Std.HashMap.getElem?_insert] at hc
        split at hc
        · rename_i heq
          cases eq_of_beq heq
          cases hc
          refine ⟨hx, _, _, ht, fun a ha' => Nat.lt_of_lt_of_le (hj a ha') hg1.2.nodes.size, hi, ?_⟩
          intro binders rs r hb hrs hr
          exact (key binders rs r hb (shown_back hrs ha.good hg1.2.nodes hg1.2.sorts hj) hr).grow hg1.1.good
            (.refl _) (.refl _)
        · obtain ⟨h1, m, F, h2, h3⟩ := hg1.1.calls _ _ _ _ hc
          exact ⟨h1, m, F, h2, h3.grow hg1.1.good (.refl _) (.refl _)⟩
      checking := hg1.1.checking
      numerals := hg1.1.numerals }
  · exact ⟨hg1.2.nodes, hg1.2.sorts, hg1.2.scopes⟩
  · simpa [Valid, itemNodes, returned] using hi
  · intro m F binders rs r hF hb hrs hr
    cases hF
    obtain ⟨s, h1, h2⟩ := key binders rs r hb (shown_shows hrs) hr
    exact .term ⟨h1.sort, h1.term⟩ h2

/-! ## Terms -/

/-- After the task, `i` is what `t` stands for, whatever else is left to do. -/
def ReadsAny (real : Bool) (scope : SortScope) (n : Nat) (top : Top) (items : List (String × LogosTheories.Item))
    (t : Eremos.Sexp) : Prop :=
  ∀ {l : Locals} {b : Builder} {tasks : List Task} {done : List Item} {R : Item × Builder},
    Within real scope n top items b → Held l b → Inner l → run (.read t l :: tasks) done b = .ok R →
    ∃ i b1, Does [.read t l] [] b [i] b1 ∧ Goes real scope n top items b b1 ∧ Valid b1 i

theorem reads_all {l : Locals} {tasks : List Task} {R : Item × Builder} (hd : Inner l) :
    ∀ {ts : List Eremos.Sexp} {b : Builder} {done : List Item}, (∀ t ∈ ts, ReadsAny real scope n top items t) →
    Within real scope n top items b → Held l b → run (ts.map (.read · l) ++ tasks) done b = .ok R →
    ∃ (is : List Item) (b1 : Builder), Does (ts.map (.read · l)) [] b is.reverse b1 ∧
      Goes real scope n top items b b1 ∧ is.length = ts.length ∧ ∀ i ∈ is, Valid b1 i
  | [], b, done, _, ha, _, h => ⟨[], b, .refl, ⟨ha, .refl b⟩, rfl, by simp⟩
  | t :: ts, b, done, ht, ha, hl, h => by
    obtain ⟨i, b1, h1, hg, hi⟩ := ht t (by simp) ha hl hd h
    obtain ⟨is, b2, h2, hg2, hn, his⟩ := reads_all hd (fun t h => ht t (by simp [h])) hg.1
      (hl.adds hg.2) (h1.rest h)
    refine ⟨i :: is, b2, ?_, hg.trans hg2, by simp [hn], ?_⟩
    · rw [List.reverse_cons]
      exact h1.trans (h2.frame [i])
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hi.adds hg2.2
    · exact his j hj

theorem stands_goes {b b' : Builder} {l : Locals} {s : String} {i : Item}
    (ha : Within real scope n top items b) (hl : Held l b)
    (h : Stands b l s i b') : Goes real scope n top items b b' ∧ Valid b' i := by
  have new {op : Op} {name : String} {i : Nat} {b' : Builder} (h : Eremos.Reader.mk op [] name b =
    .ok (i, b')) :
      Goes real scope n top items b b' ∧ Valid b' (.term i) := by
    obtain ⟨h1, h2⟩ := (Keeps.mk (args := [])).after ha.good (by simp) h
    exact ⟨h1.goes ha, h2⟩
  cases h with
  | bound h => exact ⟨⟨ha, .refl b⟩, hl s i h⟩
  | const _ _ hm | constructor _ _ hm => exact new hm
  | term _ h => exact ⟨⟨ha, .refl b⟩, by simpa [Valid, itemNodes] using ha.nodes _ _ h⟩
  | expression => exact ⟨⟨ha, .refl b⟩, by simp [Valid, itemNodes]⟩
  | bool _ _ _ hm => exact new hm
  | regex => exact ⟨⟨ha, .refl b⟩, by simp [Valid, itemNodes]⟩

/-- A defined function stands for the same when there are more nodes. -/
theorem Within.function {b0 b : Builder} {s : String} {params : List (String × Srt)} {result : Srt} {body : Eremos.Sexp}
    {k : Nat} (ha0 : Within real scope n top items b0) (h0 : Adds b0 b)
    (h : b0.globals[s]? = some (.function params result body k)) :
    SameName real top.items b s (items.lookup s) (.function params result body k) ∧ k < top.level :=
  ⟨(ha0.names s _ h).grow ha0.good h0.nodes h0.sorts (h0.scopes ▸ .refl _) fun _ _ _ h => h, ha0.below s _ _ _ _ h⟩

theorem text_after {x : String} {is : List Item} {j : Item} {b b1 : Builder} (hb : Good b)
    (hv : ∀ i ∈ is, Valid b i) (h : Eremos.Reader.applyTextOperator x is b = .ok (j, b1)) :
    After b b1 ∧ Valid b1 j :=
  (keeps_textOperator (args := is.flatMap itemNodes) (fun i hi =>
    List.mem_flatMap.mpr ⟨_, hi, by simp [itemNodes]⟩)).after hb (fun i hi =>
      let ⟨k, hk, hi⟩ := List.mem_flatMap.mp hi
      hv k hk i hi) h

/-- Apply a function or an operator to terms that have been read. -/
theorem applies_goes {b0 b : Builder} {s : String} {d k : Nat} {task : Task} {tasks : List Task}
    {is done : List Item} {R : Item × Builder} (hw : Bodies real n top) (ha0 : Within real scope n top items b0)
    (h0 : Adds b0 b) (ha : Within real scope n top items b) (ht : Applies b0 s d k task) (hk : is.length = k)
    (hv : ∀ i ∈ is, Valid b i) (h : run (task :: tasks) (is.reverse ++ done) b = .ok R) :
    ∃ i b1, Does [task] is.reverse b [i] b1 ∧ Goes real scope n top items b b1 ∧ Valid b1 i := by
  have htake : ((is.reverse ++ done).take k).reverse = is := by
    rw [List.take_left' (by simpa using hk), List.reverse_reverse]
  have text {x : String} {i : Item} {b1 : Builder} (h : Eremos.Reader.applyTextOperator x is b = .ok
    (i, b1)) :
      Goes real scope n top items b b1 ∧ Valid b1 i := by
    obtain ⟨h1, h2⟩ := text_after ha.good hv h
    exact ⟨h1.goes ha, h2⟩
  have node {op : Op} {name : String} (h : run (.node op name k :: tasks) (is.reverse ++ done) b = .ok R) :
      ∃ i b1, Does [.node op name k] is.reverse b [i] b1 ∧ Goes real scope n top items b b1 ∧ Valid b1 i := by
    obtain ⟨js, i, b1, hj, h1, -⟩ := run_node h
    rw [htake] at hj
    subst hj
    obtain ⟨h2, h3⟩ := (Keeps.mk (args := [])).after ha.good (by simp) h1
    exact ⟨_, b1, does_node (by simpa using hk) h1, h2.goes ha, h3⟩
  cases ht with
  | declared _ hn | selector _ hn | tester _ _ hn =>
    subst hn
    exact node h
  | constructor => exact node h
  | text =>
    obtain ⟨i, b1, h1, -⟩ := run_text h
    rw [htake] at h1
    exact ⟨i, b1, does_text hk h1, text h1⟩
  | distinct =>
    obtain ⟨js, i, b1, hj, h1, -⟩ := run_distinct h
    rw [htake] at hj
    obtain ⟨h2, h3⟩ := (keeps_mixedDistinct (args := js) fun _ h => h).after ha.good
      (valid_terms hj hv) h1
    subst hj
    exact ⟨_, b1, does_distinct (by simpa using hk) h1, h2.goes ha, h3⟩
  | operator =>
    rcases run_operator h with ⟨js, i, b1, hj, h1, -⟩ | ⟨⟨r, hr⟩, i, b1, h1, -⟩
    · rw [htake] at hj
      obtain ⟨h2, h3⟩ := (keeps_operator (args := js) fun _ h => h).after ha.good
        (valid_terms hj hv) h1
      subst hj
      exact ⟨_, b1, does_operator (by simpa using hk) h1, h2.goes ha, h3⟩
    · rw [htake] at h1
      exact ⟨i, b1, does_operator_text hk ⟨r, by rw [← htake]; simpa using hr⟩ h1, text h1⟩
  | call hg hn =>
    subst hn
    obtain ⟨h1, h2⟩ := Within.function ha0 h0 hg
    obtain ⟨i, b1, h3, h4, h5, -⟩ := call_goes hw ha h1 h2 hk hv h
    exact ⟨i, b1, h3, h4, h5⟩

/-- The variables of a quantifier are nodes. -/
theorem binds_goes {xs : List Eremos.Sexp} {l l' : Locals} {b b' : Builder} {Ts : List Srt}
    (h : Binds xs l b l' Ts b')
    (ha : Within real scope n top items b) (hl : Held l b) : Goes real scope n top items b b' ∧ Held l' b' ∧
       l'.depth = l.depth + xs.length := by
  induction h with
  | nil => exact ⟨⟨ha, .refl _⟩, hl, rfl⟩
  | cons hs hm h ih =>
    obtain ⟨h1, h2⟩ := (Keeps.mk (args := [])).after ha.good (by simp) hm
    have hg := h1.goes ha
    obtain ⟨hg2, hl2, hd⟩ := ih hg.1 ((hl.adds hg.2).insert h2)
    exact ⟨hg.trans hg2, hl2, by rw [hd]; simp; omega⟩

theorem split_go (as : List Eremos.Sexp) : ∀ p ∈ (Eremos.Reader.splitPatterns.go as).flatten,
    sizeOf p < sizeOf as := by
  induction hz : sizeOf as using Nat.strongRecOn generalizing as with
  | ind k ih =>
  subst hz
  intro p hp
  unfold Eremos.Reader.splitPatterns.go at hp
  split at hp
  · rw [List.flatten_cons] at hp
    rcases List.mem_append.mp hp with hp | hp
    · have := List.sizeOf_lt_of_mem hp
      simp; omega
    · have := ih _ (by simp; omega) _ rfl p hp
      simp; omega
  · have := ih _ (by simp) _ rfl p hp
    simp; omega
  · simp at hp

theorem split_size {t t' : Eremos.Sexp} {ps : List (List Eremos.Sexp)}
    (h : Eremos.Reader.splitPatterns t = (t', ps)) :
    sizeOf t' ≤ sizeOf t ∧ ∀ p ∈ ps.flatten, sizeOf p < sizeOf t := by
  unfold Eremos.Reader.splitPatterns at h
  split at h
  · dsimp only at h
    split at h
    · cases h
      exact ⟨Nat.le_refl _, by simp⟩
    · cases h
      refine ⟨by simp; omega, fun p hp => ?_⟩
      have := split_go _ p hp
      simp; omega
  · cases h
    exact ⟨Nat.le_refl _, by simp⟩

theorem keeps_parse {args : List Nat} : ∀ (cs : List Char) (done : List Nat) (skip : Nat),
    Keeps args noNode (Eremos.Reader.parseText.go cs done skip)
  | [], _, _ => by unfold Eremos.Reader.parseText.go; exact .pure (by simp)
  | _ :: cs, _, k + 1 => by unfold Eremos.Reader.parseText.go; exact keeps_parse cs _ k
  | c :: cs, done, 0 => by
    unfold Eremos.Reader.parseText.go
    dsimp only
    split
    · exact keeps_parse cs _ _
    · split
      · exact keeps_parse cs _ _
      · exact .decline

/-- **Whatever Eremos reads, the names agree afterwards,** and the result does not depend on what else is
left to do. -/
theorem reads_any (hw : Bodies real n top) (t : Eremos.Sexp) : ReadsAny real scope n top items t := by
  induction hz : sizeOf t using Nat.strongRecOn generalizing t with
  | ind k ih =>
  subst hz
  replace ih : ∀ u, sizeOf u < sizeOf t → ReadsAny real scope n top items u := fun u hu => ih _ hu u rfl
  intro l b tasks done R ha hl hd h
  obtain ⟨r, b1, h1, h⟩ := run_read h
  have node {m : ReadM Nat} {i : Nat} {b1 : Builder} (hm : Keeps [] oneNode m)
    (h1 : m b = .ok (i, b1)) (h0 : start t l b = .ok (.inl (.term i), b1)) :
      ∃ i b1, Does [.read t l] [] b [i] b1 ∧ Goes real scope n top items b b1 ∧ Valid b1 i := by
    obtain ⟨h1, h2⟩ := hm.after ha.good (by simp) h1
    exact ⟨_, b1, .now h0, h1.goes ha, h2⟩
  cases start_ok ha.checking h1 with
  | numeral h2 =>
    split at h2
    · exact node keeps_real h2 h1
    · exact node keeps_int h2 h1
  | symbol h2 => exact ⟨_, b1, .now h1, stands_goes ha hl h2⟩
  | string h0 h2 =>
    obtain ⟨h3, -⟩ := (keeps_parse (args := []) _ _ _).after ha.good (by simp) h0
    obtain ⟨h4, h5⟩ := (keeps_text (args := [])).after h3.good (by simp) h2
    exact ⟨_, b1, .now h1, (h3.trans h4).goes ha, h5⟩
  | bits _ hm => exact node keeps_word hm h1
  | decimal _ _ hm => exact node keeps_real hm h1
  | word _ hm => exact node keeps_word hm h1
  | char _ hm => exact node keeps_text hm h1
  | @letE bs body hn =>
    have hm : bs.map (fun x => Task.read x.2 l) = (bs.map (·.2)).map (.read · l) := by simp
    dsimp only at h
    rw [hm, List.append_assoc] at h
    rw [hm] at h1
    obtain ⟨is, b1, h2, hg, hk, hv⟩ := reads_all hd (fun t ht => ih t (by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      have := List.sizeOf_lt_of_mem (List.mem_map_of_mem (f := binding) hx)
      simp [binding] at this ⊢; omega)) ha hl h
    have h := run_let (h2.rest h)
    have hk' : is.reverse.length = (bs.map (·.1)).length := by simp [hk]
    rw [List.take_left' hk', List.drop_left' hk', List.reverse_reverse] at h
    obtain ⟨i, b2, h3, hg2, hv2⟩ := ih body (by simp; omega) hg.1 ((hl.adds hg.2).bind hv) (hd.bind _ _) h
    exact ⟨i, b2, .later h1 (h2.trans (does_let (by simpa using hk') h3)), hg.trans hg2, hv2⟩
  | note =>
    obtain ⟨i, b2, h2, h3⟩ := ih _ (by simp; omega) ha hl hd h
    exact ⟨i, b2, .later h1 h2, h3⟩
  | named hl' hd' =>
    rcases hd with hd | hd
    · exact absurd hd' hd
    · rw [hl'] at hd
      contradiction
  | @quantifier exist xs body body' ps l' Ts _ hn hx hp =>
    obtain ⟨hs1, hs2⟩ := split_size hp
    obtain ⟨hg, hl', hd'⟩ := binds_goes hx ha hl
    have hlen : xs.length ≠ 0 := by simpa using hn
    dsimp only at h
    rw [List.append_assoc] at h
    obtain ⟨is, b2, h2, hg2, hk, hv⟩ := reads_all (.inl (by omega)) (fun t ht => ih t (by
      rcases List.mem_cons.mp ht with rfl | ht
      · simp; omega
      · have := hs2 t ht
        simp; omega)) hg.1 hl' h
    have h := h2.rest h
    rcases is with _ | ⟨j, is⟩
    · simp at hk
    rw [List.reverse_cons] at h h2
    rw [List.append_assoc] at h
    have hk' : is.length = (ps.map (·.length)).sum := by simpa [List.length_flatten] using hk
    obtain ⟨a, ts, i, k, b3, b4, rfl, ht, h3, h4, -⟩ := run_quantify (by simpa using hk') h
    rw [List.reverse_reverse] at ht
    have hts := valid_terms ht fun i hi => hv i (by simp [hi])
    have hva := hv (.term a) (by simp) a (by simp [itemNodes])
    have hg := hg.trans hg2
    obtain ⟨h5, hi⟩ : After b2 b3 ∧ i < b3.nodes.size := by
      cases exist with
      | true =>
        obtain ⟨h5, h6⟩ := (keeps_not (args := [])).after hg.1.good (by simp) h3
        exact ⟨h5, h6 i (by simp)⟩
      | false =>
        obtain ⟨rfl, rfl⟩ := pure_ok.mp h3
        exact ⟨.refl hg.1.good, hva⟩
    obtain ⟨h6, hk2⟩ := close_after h5.good hi (h5.lt hts) h4
    subst ht
    exact ⟨_, b4, .later h1 (h2.trans (does_quantify (by simpa using hk') h3 h4)),
      hg.trans ((h5.trans h6).goes hg.1), by simpa [Valid, itemNodes] using hk2⟩
  | as =>
    obtain ⟨i, b1, h2, hg, hv⟩ := ih _ (by simp; omega) ha hl hd h
    obtain ⟨i, rfl, hs, -⟩ := run_sort (h2.rest h)
    exact ⟨_, b1, .later h1 (h2.trans (does_sort hs)), hg, hv⟩
  | tester =>
    obtain ⟨i, b1, h2, hg, hv⟩ := ih _ (by simp; omega) ha hl hd h
    obtain ⟨js, k, b2, hj, h3, -⟩ := run_node (h2.rest h)
    obtain ⟨h4, h5⟩ := (Keeps.mk (args := [])).after hg.1.good (by simp) h3
    have hj : [i] = js.map .term := by simpa using hj
    have h6 := does_node (k := 1) (by simpa using (congrArg List.length hj).symm) h3
    rw [← hj] at h6
    exact ⟨_, b2, .later h1 (h2.trans h6), hg.trans (h4.goes hg.1), h5⟩
  | indexed =>
    obtain ⟨i, b1, h2, hg, hv⟩ := ih _ (by simp; omega) ha hl hd h
    rcases run_indexed (h2.rest h) with ⟨i, k, b2, rfl, h3, -⟩ | ⟨r, s, rfl, -⟩
    · obtain ⟨h4, h5⟩ := (keeps_indexed (args := [i]) (by simp)).after hg.1.good hv h3
      exact ⟨_, b2, .later h1 (h2.trans (does_indexed h3)), hg.trans (h4.goes hg.1), h5⟩
    · obtain ⟨s, h3⟩ := does_loop (h2.rest h)
      exact ⟨_, b1, .later h1 (h2.trans h3), hg, by simp [Valid, itemNodes]⟩
  | app hn _ ht =>
    dsimp only at h
    rw [List.append_assoc] at h
    obtain ⟨is, b1, h2, hg, hk, hv⟩ := reads_all hd (fun t ht => ih t (by
      have := List.sizeOf_lt_of_mem ht
      simp; omega)) ha hl h
    obtain ⟨i, b2, h3, hg2, hv2⟩ := applies_goes hw ha hg.2 hg.1 ht hk hv (h2.rest h)
    exact ⟨i, b2, .later h1 (h2.trans h3), hg.trans hg2, hv2⟩

end Noesis.EremosNodes
