import EremosTasks
import EremosOperatorFrames
import EremosTextFrames

/-!
# Reading any term

Whatever term Eremos reads, the names still agree with Noesis's afterwards, and only nodes are
added. We need this for the patterns of quantifiers, which Noesis skips.
-/

namespace Noesis.EremosNodes

set_option autoImplicit false

open Smtm SmtEval
open Eremos (Node Op Srt Builder ReadM Global Item Locals)
open Eremos.Reader (Task start run)
open SmtLib.Syntax (SortScope)
open EremosNames (Agree SameName)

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

variable {real : Bool} {scope : SortScope} {n : Nat} {items : List (String × LogosTheories.Item)}

/-- After the task, `i` is what `t` stands for, and what else is left to do has not changed. -/
def ReadsAny (real : Bool) (scope : SortScope) (n : Nat) (items : List (String × LogosTheories.Item))
    (t : Eremos.Sexp) : Prop :=
  ∀ {l : Locals} {b : Builder} {tasks : List Task} {done : List Item} {R : Item × Builder},
    Agree real scope n items b →
    Held l b → l.depth ≠ 0 → run (.read t l :: tasks) done b = .ok R →
    ∃ i b1, run tasks (i :: done) b1 = .ok R ∧ Goes real scope n items b b1 ∧ Valid b1 i

theorem reads_all {l : Locals} {tasks : List Task} {R : Item × Builder} (hd : l.depth ≠ 0) :
    ∀ {ts : List Eremos.Sexp} {b : Builder} {done : List Item}, (∀ t ∈ ts, ReadsAny real scope n items t)
      →
    Agree real scope n items b → Held l b → run (ts.map (.read · l) ++ tasks) done b = .ok R →
    ∃ (is : List Item) (b1 : Builder), run tasks (is.reverse ++ done) b1 = .ok R ∧
      Goes real scope n items b b1 ∧ is.length = ts.length ∧
      ∀ i ∈ is, Valid b1 i
  | [], b, done, _, ha, _, h => ⟨[], b, h, ⟨ha, .refl b⟩, rfl, by simp⟩
  | t :: ts, b, done, ht, ha, hl, h => by
    obtain ⟨i, b1, h, hg, hi⟩ := ht t (by simp) ha hl hd h
    obtain ⟨is, b2, h, hg2, hn, his⟩ := reads_all hd (fun t h => ht t (by simp [h])) hg.1
      (hl.adds hg.2) h
    refine ⟨i :: is, b2, by simpa using h, hg.trans hg2, by simp [hn], ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hi.adds hg2.2
    · exact his j hj

theorem stands_goes {b b' : Builder} {l : Locals} {s : String} {i : Item}
    (ha : Agree real scope n items b) (hl : Held l b)
    (h : Stands b l s i b') : Goes real scope n items b b' ∧ Valid b' i := by
  have new {op : Op} {name : String} {i : Nat} {b' : Builder} (h : Eremos.Reader.mk op [] name b =
    .ok (i, b')) :
      Goes real scope n items b b' ∧ Valid b' (.term i) := by
    obtain ⟨h1, h2⟩ := (Keeps.mk (args := [])).after ha.good (by simp) h
    exact ⟨h1.goes ha, h2⟩
  cases h with
  | bound h => exact ⟨⟨ha, .refl b⟩, hl s i h⟩
  | const _ _ hm | constructor _ _ hm => exact new hm
  | term _ h => exact ⟨⟨ha, .refl b⟩, by simpa [Valid, itemNodes] using ha.nodes _ _ h⟩
  | bool _ _ _ hm => exact new hm
  | regex => exact ⟨⟨ha, .refl b⟩, by simp [Valid, itemNodes]⟩

theorem valid_terms {b : Builder} {is : List Item} {js : List Nat} (h : is = js.map .term)
    (hv : ∀ i ∈ is, Valid b i) :
    ∀ j ∈ js, j < b.nodes.size := fun j hj => hv (.term j) (by rw [h]; exact List.mem_map_of_mem hj)
      j (by simp [itemNodes])

/-- Apply a function or an operator to terms that have been read. -/
theorem applies_goes {b0 b : Builder} {s : String} {d k : Nat} {task : Task} {tasks : List Task}
    {is done : List Item}
    {R : Item × Builder} (ha : Agree real scope n items b) (ht : Applies b0 s d k task)
      (hk : is.length = k)
    (hv : ∀ i ∈ is, Valid b i) (h : run (task :: tasks) (is.reverse ++ done) b = .ok R) :
    ∃ i b1, run tasks (i :: done) b1 = .ok R ∧ Goes real scope n items b b1 ∧ Valid b1 i := by
  have htake : ((is.reverse ++ done).take k).reverse = is := by
    rw [List.take_left' (by simpa using hk), List.reverse_reverse]
  have hdrop : (is.reverse ++ done).drop k = done := List.drop_left' (by simpa using hk)
  have hv' : ∀ (args : List Nat), (∀ i ∈ args, i ∈ is.flatMap itemNodes) → ∀ i ∈ args,
    i < b.nodes.size := by
    intro args h i hi
    obtain ⟨j, hj, hi⟩ := List.mem_flatMap.mp (h i hi)
    exact hv j hj i hi
  have text {x : String} {i : Item} {b1 : Builder} (h : Eremos.Reader.applyTextOperator x is b = .ok
    (i, b1)) :
      Goes real scope n items b b1 ∧ Valid b1 i := by
    obtain ⟨h1, h2⟩ := (keeps_textOperator (args := is.flatMap itemNodes) (fun i hi =>
      List.mem_flatMap.mpr ⟨_, hi, by simp [itemNodes]⟩)).after ha.good (hv' _ fun _ h => h) h
    exact ⟨h1.goes ha, h2⟩
  have node {op : Op} {name : String} (h : run (.node op name k :: tasks) (is.reverse ++ done) b = .ok R) :
      ∃ i b1, run tasks (i :: done) b1 = .ok R ∧ Goes real scope n items b b1 ∧ Valid b1 i := by
    obtain ⟨js, i, b1, hj, h1, h⟩ := run_node h
    rw [hdrop] at h
    obtain ⟨h1, h2⟩ := (Keeps.mk (args := [])).after ha.good (by simp) h1
    exact ⟨_, b1, h, h1.goes ha, h2⟩
  cases ht with
  | declared _ hn | selector _ hn | tester _ _ hn =>
    subst hn
    exact node h
  | constructor => exact node h
  | text =>
    obtain ⟨i, b1, h1, h⟩ := run_text h
    rw [htake] at h1
    rw [hdrop] at h
    exact ⟨i, b1, h, text h1⟩
  | distinct =>
    obtain ⟨js, i, b1, hj, h1, h⟩ := run_distinct h
    rw [htake] at hj
    rw [hdrop] at h
    obtain ⟨h1, h2⟩ := (keeps_mixedDistinct (args := js) fun _ h => h).after ha.good
      (valid_terms hj hv) h1
    exact ⟨_, b1, h, h1.goes ha, h2⟩
  | operator =>
    rcases run_operator h with ⟨js, i, b1, hj, h1, h⟩ | ⟨-, i, b1, h1, h⟩
    · rw [htake] at hj
      rw [hdrop] at h
      obtain ⟨h1, h2⟩ := (keeps_operator (args := js) fun _ h => h).after ha.good
        (valid_terms hj hv) h1
      exact ⟨_, b1, h, h1.goes ha, h2⟩
    · rw [htake] at h1
      rw [hdrop] at h
      exact ⟨i, b1, h, text h1⟩

/-- The variables of a quantifier are nodes. -/
theorem binds_goes {xs : List Eremos.Sexp} {l l' : Locals} {b b' : Builder} {Ts : List Srt}
    (h : Binds xs l b l' Ts b')
    (ha : Agree real scope n items b) (hl : Held l b) : Goes real scope n items b b' ∧ Held l' b' ∧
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

theorem reads_any (t : Eremos.Sexp) : ReadsAny real scope n items t := by
  induction hz : sizeOf t using Nat.strongRecOn generalizing t with
  | ind k ih =>
  subst hz
  replace ih : ∀ u, sizeOf u < sizeOf t → ReadsAny real scope n items u := fun u hu => ih _ hu u rfl
  intro l b tasks done R ha hl hd h
  obtain ⟨r, b1, h1, h⟩ := run_read h
  have node {m : ReadM Nat} {i : Nat} {b1 : Builder} (hm : Keeps [] oneNode m)
    (h1 : m b = .ok (i, b1))
      (h : run tasks (.term i :: done) b1 = .ok R) :
      ∃ i b1, run tasks (i :: done) b1 = .ok R ∧ Goes real scope n items b b1 ∧ Valid b1 i := by
    obtain ⟨h1, h2⟩ := hm.after ha.good (by simp) h1
    exact ⟨_, b1, h, h1.goes ha, h2⟩
  cases start_ok (Agree.simple ha) h1 with
  | numeral h1 =>
    split at h1
    · exact node keeps_real h1 h
    · exact node keeps_int h1 h
  | symbol h1 => exact ⟨_, b1, h, stands_goes ha hl h1⟩
  | string h0 h2 =>
    obtain ⟨h3, -⟩ := (keeps_parse (args := []) _ _ _).after ha.good (by simp) h0
    obtain ⟨h4, h5⟩ := (keeps_text (args := [])).after h3.good (by simp) h2
    exact ⟨_, b1, h, (h3.trans h4).goes ha, h5⟩
  | bits _ hm => exact node keeps_word hm h
  | decimal _ _ hm => exact node keeps_real hm h
  | word _ hm => exact node keeps_word hm h
  | char hm => exact node keeps_text hm h
  | @letE bs body hn =>
    have : bs.map (fun x => Task.read x.2 l) = (bs.map (·.2)).map (.read · l) := by simp
    dsimp only at h
    rw [this, List.append_assoc] at h
    obtain ⟨is, b1, h, hg, hk, hv⟩ := reads_all hd (fun t ht => ih t (by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      have := List.sizeOf_lt_of_mem (List.mem_map_of_mem (f := binding) hx)
      simp [binding] at this ⊢; omega)) ha hl h
    have h := run_let h
    have hk : is.reverse.length = (bs.map (·.1)).length := by simp [hk]
    rw [List.take_left' hk, List.drop_left' hk, List.reverse_reverse] at h
    obtain ⟨i, b2, h, hg2, hv2⟩ := ih body (by simp; omega) hg.1 ((hl.adds hg.2).bind hv) hd h
    exact ⟨i, b2, h, hg.trans hg2, hv2⟩
  | note => exact ih _ (by simp; omega) ha hl hd h
  | named _ hd' _ => exact absurd hd' hd
  | @quantifier exist xs body body' ps l' Ts _ hn hx hp =>
    obtain ⟨hs1, hs2⟩ := split_size hp
    obtain ⟨hg, hl', hd'⟩ := binds_goes hx ha hl
    dsimp only at h
    rw [List.append_assoc] at h
    obtain ⟨is, b2, h, hg2, hk, hv⟩ := reads_all (by omega) (fun t ht => ih t (by
      rcases List.mem_cons.mp ht with rfl | ht
      · simp; omega
      · have := hs2 t ht
        simp; omega)) hg.1 hl' h
    rcases is with _ | ⟨j, is⟩
    · simp at hk
    rw [List.reverse_cons, List.append_assoc] at h
    obtain ⟨a, ts, i, k, b3, b4, rfl, ht, h1, h2, h⟩ :=
      run_quantify (by simpa [List.length_flatten] using hk) h
    rw [List.reverse_reverse] at ht
    have hts := valid_terms ht fun i hi => hv i (by simp [hi])
    have hva := hv (.term a) (by simp) a (by simp [itemNodes])
    have hg := hg.trans hg2
    obtain ⟨h3, hi⟩ : After b2 b3 ∧ i < b3.nodes.size := by
      cases exist with
      | true =>
        obtain ⟨h3, h4⟩ := (keeps_not (args := [])).after hg.1.good (by simp) h1
        exact ⟨h3, h4 i (by simp)⟩
      | false =>
        obtain ⟨rfl, rfl⟩ := pure_ok.mp h1
        exact ⟨.refl hg.1.good, hva⟩
    obtain ⟨h4, hk⟩ := close_after h3.good hi (h3.lt hts) h2
    exact ⟨_, b4, h, hg.trans ((h3.trans h4).goes hg.1), by simpa [Valid, itemNodes] using hk⟩
  | as =>
    obtain ⟨i, b1, h, hg, hv⟩ := ih _ (by simp; omega) ha hl hd h
    obtain ⟨i, rfl, -, h⟩ := run_sort h
    exact ⟨_, b1, h, hg, hv⟩
  | tester =>
    obtain ⟨i, b1, h, hg, hv⟩ := ih _ (by simp; omega) ha hl hd h
    obtain ⟨js, k, b2, -, h1, h⟩ := run_node h
    obtain ⟨h1, h2⟩ := (Keeps.mk (args := [])).after hg.1.good (by simp) h1
    exact ⟨_, b2, h, hg.trans (h1.goes hg.1), h2⟩
  | indexed =>
    obtain ⟨i, b1, h, hg, hv⟩ := ih _ (by simp; omega) ha hl hd h
    rcases run_indexed h with ⟨i, k, b2, rfl, h1, h⟩ | ⟨r, s, rfl, h2⟩
    · obtain ⟨h1, h2⟩ := (keeps_indexed (args := [i]) (by simp)).after hg.1.good hv h1
      exact ⟨_, b2, h, hg.trans (h1.goes hg.1), h2⟩
    · exact ⟨_, b1, h2, hg, by simp [Valid, itemNodes]⟩
  | app hn _ ht =>
    dsimp only at h
    rw [List.append_assoc] at h
    obtain ⟨is, b1, h, hg, hk, hv⟩ := reads_all hd (fun t ht => ih t (by
      have := List.sizeOf_lt_of_mem ht
      simp; omega)) ha hl h
    obtain ⟨i, b2, h, hg2, hv2⟩ := applies_goes hg.1 ht hk hv h
    exact ⟨i, b2, h, hg.trans hg2, hv2⟩

end Noesis.EremosNodes
