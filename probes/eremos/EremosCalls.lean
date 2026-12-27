import EremosTasks

/-!
# What a task does by itself

Eremos keeps what calls of functions gave, and uses it again in other places. So we need to know that
what it reads there does not depend on what else is left to do.
-/

namespace Noesis.EremosNodes

set_option autoImplicit false

open Smtm SmtEval
open Eremos (Node Op Srt Builder ReadM Global Item Locals)
open Eremos.Reader (Task start run)

/-- The tasks `ts` take the results `ds` and leave `es`, whatever else there is. The last result comes
first. -/
def Does (ts : List Task) (ds : List Item) (b : Builder) (es : List Item) (b' : Builder) : Prop :=
  ∀ (tasks : List Task) (done : List Item), run (ts ++ tasks) (ds ++ done) b = run tasks (es ++ done) b'

variable {b b' b1 b2 : Builder} {ts us tasks : List Task} {ds es fs done : List Item} {R : Item × Builder}

theorem bind_run {α β : Type} {m : ReadM α} {f : α → ReadM β} {a : α} (h : m b = .ok (a, b')) :
    (m >>= f) b = f a b' := by
  simp [bind, StateT.bind, h, Except.bind]

theorem Does.refl : Does [] ds b ds b := fun _ _ => rfl

theorem Does.trans (h : Does ts ds b es b1) (h' : Does us es b1 fs b2) : Does (ts ++ us) ds b fs b2 :=
  fun tasks done => by rw [List.append_assoc, h, h']

theorem Does.frame (h : Does ts ds b es b1) (cs : List Item) : Does ts (ds ++ cs) b (es ++ cs) b1 :=
  fun tasks done => by rw [List.append_assoc, h, List.append_assoc]

/-- The rest of a run. -/
theorem Does.rest (h : Does ts ds b es b1) (hr : run (ts ++ tasks) (ds ++ done) b = .ok R) :
    run tasks (es ++ done) b1 = .ok R := (h tasks done).symm.trans hr

theorem Does.now {t : Eremos.Sexp} {l : Locals} {i : Item} (h : start t l b = .ok (.inl i, b')) :
    Does [.read t l] [] b [i] b' := fun tasks done => by
  rw [List.nil_append, List.singleton_append, run, bind_run h]
  rfl

theorem Does.later {t : Eremos.Sexp} {l : Locals} {new : List Task} (h : start t l b = .ok (.inr new, b1))
    (h' : Does new [] b1 es b') : Does [.read t l] [] b es b' := fun tasks done => by
  rw [List.nil_append, List.singleton_append, run, bind_run h]
  exact h' tasks done

theorem popArgs_run {is : List Nat} {k : Nat} (hk : is.length = k) (done : List Item) (b : Builder) :
    Eremos.Reader.popArgs k ((is.map Item.term).reverse ++ done) b = .ok ((is, done), b) := by
  have h1 : (((is.map Item.term).reverse ++ done).take k).reverse = is.map .term := by
    rw [List.take_left' (by simpa using hk), List.reverse_reverse]
  have h2 : ((is.map Item.term).reverse ++ done).drop k = done := List.drop_left' (by simpa using hk)
  have h3 : ∀ is : List Nat, ((is.map Item.term).mapM (m := ReadM) fun
      | .term i => pure i
      | .regex _ => Eremos.Reader.malformed "a regular expression where a term is expected") b =
        .ok (is, b) := by
    intro is
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.map_cons, List.mapM_cons, bind_run (a := i) (b' := b) rfl, bind_run ih]
      rfl
  unfold Eremos.Reader.popArgs Eremos.Reader.popItems
  simp only [h1, h2]
  exact bind_run (h3 is)

theorem popArg_run (i : Nat) (done : List Item) (b : Builder) :
    Eremos.Reader.popArgs 1 (.term i :: done) b = .ok (([i], done), b) :=
  popArgs_run (is := [i]) rfl done b

theorem does_node {op : Op} {name : String} {js : List Nat} {k i : Nat} (hk : js.length = k)
    (h : Eremos.Reader.mk op js name b = .ok (i, b')) :
    Does [.node op name k] (js.map .term).reverse b [.term i] b' := fun tasks done => by
  rw [List.singleton_append, run, bind_run (popArgs_run hk done b)]
  dsimp only
  rw [bind_run h]
  rfl

theorem does_distinct {js : List Nat} {k i : Nat} (hk : js.length = k)
    (h : (Eremos.Reader.mixed js "distinct" >>= Eremos.Reader.mkAllDistinct) b = .ok (i, b')) :
    Does [.distinct k] (js.map .term).reverse b [.term i] b' := fun tasks done => by
  obtain ⟨as, b1, h1, h2⟩ := bind_ok.mp h
  rw [List.singleton_append, run, bind_run (popArgs_run hk done b)]
  dsimp only
  rw [bind_run h1, bind_run h2]
  rfl

theorem does_operator {x : String} {js : List Nat} {k i : Nat} (hk : js.length = k)
    (h : Eremos.Reader.applyOperator x js b = .ok (i, b')) :
    Does [.operator x k] (js.map .term).reverse b [.term i] b' := fun tasks done => by
  rw [List.singleton_append, run, ite_eq_right, bind_run (popArgs_run hk done b)]
  · dsimp only
    rw [bind_run h]
    rfl
  · rw [List.take_left' (by simpa using hk)]
    simp

theorem does_text {x : String} {is : List Item} {k : Nat} {i : Item} (hk : is.length = k)
    (h : Eremos.Reader.applyTextOperator x is b = .ok (i, b')) :
    Does [.textOperator x k] is.reverse b [i] b' := fun tasks done => by
  rw [List.singleton_append, run]
  unfold Eremos.Reader.popItems
  dsimp only
  rw [List.take_left' (by simpa using hk), List.reverse_reverse, List.drop_left' (by simpa using hk), bind_run h]
  rfl

theorem does_operator_text {x : String} {is : List Item} {k : Nat} {i : Item} (hk : is.length = k)
    (hr : ∃ r, .regex r ∈ is) (h : Eremos.Reader.applyTextOperator x is b = .ok (i, b')) :
    Does [.operator x k] is.reverse b [i] b' := fun tasks done => by
  rw [List.singleton_append, run, ite_eq_left]
  · unfold Eremos.Reader.popItems
    dsimp only
    rw [List.take_left' (by simpa using hk), List.reverse_reverse, List.drop_left' (by simpa using hk), bind_run h]
    rfl
  · obtain ⟨r, hr⟩ := hr
    rw [List.take_left' (by simpa using hk)]
    exact List.any_eq_true.mpr ⟨_, List.mem_reverse.mpr hr, rfl⟩

theorem does_indexed {x : String} {ns : List Nat} {i k : Nat}
    (h : Eremos.Reader.applyIndexed x ns i b = .ok (k, b')) :
    Does [.indexed x ns] [.term i] b [.term k] b' := fun tasks done => by
  rw [List.singleton_append, List.singleton_append, run]
  · rw [bind_run (popArg_run i done b)]
    dsimp only
    rw [List.headD_cons, bind_run h]
    rfl
  · intro r _ _ h; cases h
  · intro r _ _ _ h; cases h

/-- An operator with indices, applied to a regular expression. -/
theorem does_loop {x : String} {ns : List Nat} {r : Eremos.Regex}
    (h : run (.indexed x ns :: tasks) (.regex r :: done) b = .ok R) :
    ∃ s, Does [.indexed x ns] [.regex r] b [.regex s] b := by
  by_cases h1 : x = "re.^" ∧ ∃ n, ns = [n]
  · obtain ⟨rfl, n, rfl⟩ := h1
    exact ⟨.loop n n r, fun tasks done => by rw [List.singleton_append, List.singleton_append, run]; rfl⟩
  by_cases h2 : x = "re.loop" ∧ ∃ m n, ns = [m, n]
  · obtain ⟨rfl, m, n, rfl⟩ := h2
    exact ⟨.loop m n r, fun tasks done => by rw [List.singleton_append, List.singleton_append, run]; rfl⟩
  rw [run] at h
  · obtain ⟨⟨is, rest⟩, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, hi, rfl⟩ := popArgs_ok h1
    rcases is with _ | ⟨a, is⟩ <;> simp at hi
  · intro _ _ n _ hx hn; exact h1 ⟨hx, n, hn⟩
  · intro _ _ m n _ hx hn; exact h2 ⟨hx, m, n, hn⟩

theorem does_sort {srt : Srt} {i : Nat} (h : b.sorts[i]? = some srt) :
    Does [.sort srt] [.term i] b [.term i] b := fun tasks done => by
  rw [List.singleton_append, List.singleton_append, run, bind_run (popArg_run i done b)]
  dsimp only
  rw [bind_run (get_ok.mpr ⟨rfl, rfl⟩), List.headD_cons, ite_eq_right (by simp [h])]

theorem does_let {names : List String} {body : Eremos.Sexp} {l : Locals} {is : List Item}
    (hk : is.length = names.length) (h : Does [.read body (Locals.bind l names is)] [] b es b') :
    Does [.bind names body l] is.reverse b es b' := fun tasks done => by
  rw [List.singleton_append, run]
  unfold Eremos.Reader.popItems
  dsimp only
  rw [List.take_left' (by simpa using hk), List.reverse_reverse, List.drop_left' (by simpa using hk)]
  exact h tasks done

theorem does_quantify {exist : Bool} {depth : Nat} {Ts : List Srt} {ks ps : List Nat} {a i k : Nat}
    (hk : ps.length = ks.sum)
    (h1 : (if exist then Eremos.Reader.mkNot a (quantifierName exist) else pure a) b = .ok (i, b1))
    (h2 : close exist depth Ts ks ps i b1 = .ok (k, b')) :
    Does [.quantify exist depth Ts ks] ((ps.map .term).reverse ++ [.term a]) b [.term k] b' := fun tasks done => by
  rw [List.singleton_append, List.append_assoc, run, bind_run (popArgs_run hk _ b)]
  dsimp only
  rw [List.singleton_append, bind_run (popArg_run a done b)]
  obtain ⟨i', b3, h3, h2⟩ := bind_ok.mp h2
  obtain ⟨us, b4, h4, h2⟩ := bind_ok.mp h2
  cases exist with
  | true =>
    refine (bind_run h1).trans ?_
    refine (bind_run h3).trans ?_
    refine (bind_run h4).trans ?_
    exact bind_run h2
  | false =>
    refine (bind_run h1).trans ?_
    refine (bind_run h3).trans ?_
    refine (bind_run h4).trans ?_
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h2
    rfl

/-! ## Calls of defined functions -/

/-- The parameters of a function stand for its arguments. -/
def called (params : List (String × Srt)) (args : List Nat) (depth : Nat) : Locals :=
  { names := .ofList ((params.map (·.1)).zip (args.map Item.term)), depth }

/-- Names stand for what they did where a function was defined. -/
def entered (b : Builder) (names : Eremos.Names) : Builder :=
  { b with globals := names.globals, sortNames := names.sortNames }

/-- Names stand again for what they did before the call, which is kept. -/
def returned (b : Builder) (names : Eremos.Names) (f : String) (args : List Nat) (depth i : Nat) : Builder :=
  { b with globals := names.globals, sortNames := names.sortNames, calls := b.calls.insert (f, args, depth) i }

theorem sorted_args {m : String} : ∀ {params : List (String × Srt)} {js : List Nat} {s : List Nat},
    js.length = params.length →
    (forIn params js fun (x : String × Srt) (s : List Nat) =>
      match Std.Stream.next? s with
      | none => (pure (ForInStep.done s) : ReadM _)
      | some (a, s') => match x with
        | (_, srt) => if (b.sorts[a]? != some srt) = true then do
            Eremos.Reader.malformed m
            pure (ForInStep.yield s')
          else pure (ForInStep.yield s')) b = .ok (s, b') →
      b = b' ∧ List.Forall₂ (fun p a => b.sorts[a]? = some p.2) params js
  | [], [], s, _, h => ⟨(pure_ok.mp h).2, .nil⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp at h
  | (x, srt) :: params, a :: js, s, hl, h => by
    rw [List.forIn_cons] at h
    obtain ⟨s1, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨hs, h1⟩ := refuse_ok (f := fun _ => pure (ForInStep.yield js)) h1
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h1
    obtain ⟨h2, h3⟩ := sorted_args (by simpa using hl) h
    exact ⟨h2, .cons (by simpa using hs) h3⟩

/-- A call that Eremos has read before gives the same again. Otherwise it reads the function's body. -/
theorem run_call {f : String} {params : List (String × Srt)} {result : Srt} {body : Eremos.Sexp} {k d : Nat}
    {is : List Item} {names : Eremos.Names} (hk : is.length = params.length) (hs : b.scopes[k]? = some names)
    (h : run (.call f params result body k d :: tasks) (is.reverse ++ done) b = .ok R) :
    ∃ js, is = js.map .term ∧ List.Forall₂ (fun p a => b.sorts[a]? = some p.2) params js ∧
      ((∃ i, b.calls[(f, js, d)]? = some i ∧ Does [.call f params result body k d] is.reverse b [.term i] b) ∨
        ∀ tasks done, run (.call f params result body k d :: tasks) (is.reverse ++ done) b =
          run (.read body (called params js d) :: .return f js d result ⟨b.globals, b.sortNames⟩ :: tasks) done
            (entered b names)) := by
  rw [run] at h
  obtain ⟨⟨js, rest⟩, b1, h1, h5⟩ := bind_ok.mp h
  clear h
  obtain ⟨rfl, hj, -⟩ := popArgs_ok h1
  rw [List.take_left' (by simpa using hk), List.reverse_reverse] at hj
  subst hj
  have hk : js.length = params.length := by simpa using hk
  clear h1
  dsimp only at h5
  obtain ⟨_, _, h4, h6⟩ := bind_ok.mp h5
  clear h5
  obtain ⟨rfl, rfl⟩ := get_ok.mp h4
  obtain ⟨s, b2, h2, -⟩ := bind_ok.mp h6
  clear h6
  obtain ⟨rfl, h3⟩ := sorted_args hk h2
  have go : ∀ tasks done, run (.call f params result body k d :: tasks) ((js.map Item.term).reverse ++ done) b =
      (match b.calls[(f, js, d)]? with
        | some i => run tasks (.term i :: done)
        | none => do
          let names ← Eremos.Reader.enter k
          run (.read body (called params js d) :: .return f js d result names :: tasks) done) b := by
    intro tasks done
    rw [run, bind_run (popArgs_run hk done b)]
    dsimp only
    rw [bind_run (get_ok.mpr ⟨rfl, rfl⟩), bind_run h2]
    cases b.calls[(f, js, d)]? <;> rfl
  refine ⟨js, rfl, h3, ?_⟩
  cases hc : b.calls[(f, js, d)]? with
  | some i => exact .inl ⟨i, rfl, fun tasks done => by rw [List.singleton_append, go, hc]; rfl⟩
  | none =>
    refine .inr fun tasks done => ?_
    rw [go, hc]
    refine bind_run (a := (⟨b.globals, b.sortNames⟩ : Eremos.Names)) ?_
    simp only [Eremos.Reader.enter, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, hs, Option.getD_some]
    rfl

/-- The end of a call. -/
theorem run_return {f : String} {js : List Nat} {d : Nat} {result : Srt} {names : Eremos.Names} {j : Item}
    (h : run (.return f js d result names :: tasks) (j :: done) b = .ok R) :
    ∃ i, j = .term i ∧ b.sorts[i]? = some result ∧
      Does [.return f js d result names] [j] b [.term i] (returned b names f js d i) := by
  rw [run] at h
  obtain ⟨_, b1, h1, h⟩ := bind_ok.mp h
  obtain rfl := modify_ok.mp h1
  obtain ⟨⟨is, rest⟩, b2, h2, h⟩ := bind_ok.mp h
  obtain ⟨rfl, hi, rfl⟩ := popArgs_ok h2
  obtain ⟨i, rfl, rfl⟩ : ∃ i, j = .term i ∧ is = [i] := by
    rcases is with _ | ⟨a, _ | ⟨c, is⟩⟩ <;> simp at hi
    exact ⟨a, hi, rfl⟩
  dsimp only at h
  obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := get_ok.mp h3
  obtain ⟨hs, -⟩ := refuse_ok h
  have hs : b.sorts[i]? = some result := by simpa using hs
  refine ⟨i, rfl, hs, fun tasks done => ?_⟩
  rw [List.singleton_append, List.singleton_append, run, bind_run (a := ()) (modify_ok.mpr rfl),
    bind_run (popArg_run i done _)]
  dsimp only
  rw [bind_run (get_ok.mpr ⟨rfl, rfl⟩), ite_eq_right (by simp [hs])]
  exact bind_run (a := ()) (modify_ok.mpr rfl)

end Noesis.EremosNodes
