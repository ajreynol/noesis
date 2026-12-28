import TelosInstances

/-!
# The state of Telos's reader

Telos reads terms in a monad whose state has the declarations so far, and tables of what it has
built. Here we say what a computation gives if the tables are right, and that they stay so
(`Yields`). This is for the tables of instances that Telos has at the end of the text (`Whole`), which have
all of the earlier ones. Then sharing nodes changes nothing (`yields_intern`), and an application is a function
of its arguments (`yields_mkApp`).
-/

namespace Noesis.TelosState

set_option autoImplicit false

open Telos (Node Op Kind Key TypeNode)
open Telos.Frontend (NameMap NameKey)
open Telos.Frontend.Elab (M State Entry Globals)
open TelosTables

/-! ## Names -/

theorem compare_uint64 (a b : UInt64) :
    (if a < b then Ordering.lt else if b < a then .gt else .eq) = compare a b := by
  simp only [compare, compareOfLessAndEq]
  split
  · rfl
  · rename_i h1
    split <;> split
    · rename_i h2 h3; subst h3; exact absurd h2 h1
    · rfl
    · rfl
    · rename_i h2 h3
      exact absurd (UInt64.le_antisymm (UInt64.not_lt.mp h2) (UInt64.not_lt.mp h1)) h3

theorem cmp_eq (a b : NameKey) :
    NameKey.cmp a b = (compare a.hash b.hash).then (compare a.name b.name) := by
  rw [NameKey.cmp, ← compare_uint64]
  split
  · rfl
  · split <;> rfl

instance : Std.TransCmp NameKey.cmp := by
  have : NameKey.cmp = compareLex (compareOn NameKey.hash) (compareOn NameKey.name) := by
    funext a b
    rw [cmp_eq]; rfl
  rw [this]
  infer_instance

theorem cmp_of (x y : String) : NameKey.cmp (.of x) (.of y) = .eq ↔ x = y := by
  rw [cmp_eq]
  constructor
  · intro h
    have := (Ordering.then_eq_eq.mp h).2
    exact Std.LawfulEqCmp.eq_of_compare this
  · rintro rfl
    simp [NameKey.of]

variable {α : Type}

theorem find_insert (m : NameMap α) (x y : String) (a : α) :
    (m.insert x a).find? y = if x = y then some a else m.find? y := by
  simp only [NameMap.find?, NameMap.insert, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
    cmp_of]

theorem find_empty (x : String) : ({} : NameMap α).find? x = none := by
  simp [NameMap.find?]

/-! ## The state -/

/-- The declarations of `k` in the first `upto` commands. -/
def entries (g : Globals) (upto : Nat) (k : String) : List Entry :=
  match g.find? k with
  | none => []
  | some ds =>
    match ds.find? (·.1 < upto) with
    | some (_, es) => es
    | none => []

/-- What is known of the whole text: Telos's tables at its end, and the list of instances that Noesis was
given, if the text has sorts with parameters. If `flat` is true, then the only sorts that the text declares are
ones without arguments, and it has no datatypes. -/
structure Whole where
  final : State
  listed : Option (List SmtLib.Syntax.Instance)
  flat : Bool
  apart : flat = true → listed = none
  fits : ∀ is, listed = some is → TelosInstances.Fit is final

variable {W : Whole}

/-- What is in the tables stays there until the end of the text. -/
def Below (W : Whole) (s : State) : Prop := Grows s W.final

theorem _root_.Noesis.TelosTables.Holds.below {x : M α} (h : Keeps x) {s : State} : match x s with
    | .ok _ s' | .error _ s' => Below W s' → Below W s := by
  have := h.run s
  split <;> rename_i he <;> rw [he] at this <;> exact fun hb => this.trans hb

/-- The run of `x` in a run of `x` and then `f`. -/
theorem ran {β : Type} {x : M α} {f : α → M β} (hk : ∀ a, Keeps (f a)) {s s' : State} {b : β}
    (h : EStateM.bind x f s = .ok b s') (hb : Below W s') : ∃ a s1, x s = .ok a s1 ∧ f a s1 = .ok b s' ∧ Below W s1 := by
  unfold EStateM.bind at h
  split at h
  · rename_i a s1 hx
    have := (hk a).below (W := W) (s := s1)
    rw [h] at this
    exact ⟨a, s1, hx, h, this hb⟩
  · cases h

/-- What does not change while Telos reads a term. -/
structure Env (W : Whole) where
  globals : Globals
  /-- How many commands there are before the text that is read. The body of a definition is read
  where it is used, but as after the commands before the definition. -/
  commands : Nat
  /-- How many commands Telos has read. -/
  now : Nat
  real : Bool
  /-- How many sorts there are, in a text without parameters. -/
  sorts : Nat
  /-- The variables that a name and the text of a sort may stand for, after so many commands. -/
  bvars : String × String × Nat → Node → Prop
  /-- What the definition with so many commands before it may stand for, applied to these terms. -/
  expansions : Nat → Array Key → Node → Prop

/-- The tables are right. -/
structure Good (E : Env W) (s : State) : Prop where
  globals : s.globals = E.globals
  commands : s.commands = E.now
  real : s.realNumerals = E.real
  input : s.cvc5Output = false
  /-- With parameters, the numbers of the sorts are those in the list. -/
  sorts : W.listed = none → s.sorts.size = E.sorts
  interned : ∀ (n m : Node), s.interned[(⟨n⟩ : Key)]? = some m → m = n
  bvars : ∀ (k : String × String × Nat) (n : Node), s.bvars[k]? = some n → E.bvars k n
  expansions : ∀ (q u : Nat) (ns : Array Key) (n : Node), s.expansions[(q, u, ns)]? = some n → E.expansions u ns n

/-- What a computation gives, if the tables are right. They stay so. -/
def Yields (E : Env W) (x : M α) (P : α → Prop) : Prop :=
  ∀ s, Good E s → match x s with
    | .ok a s' => Below W s' → Good E s' ∧ P a
    | .error _ s' => Below W s' → Good E s'

variable {E : Env W} {β : Type}

theorem Yields.ok {x : M α} {P : α → Prop} {s s' : State} {a : α} (h : Yields E x P)
    (hs : Good E s) (he : x s = .ok a s') (hb : Below W s') : Good E s' ∧ P a := by
  have := h s hs
  rw [he] at this
  exact this hb

theorem Yields.mono {x : M α} {P Q : α → Prop} (h : Yields E x P) (hpq : ∀ a, P a → Q a) :
    Yields E x Q := by
  intro s hs
  have := h s hs
  split <;> rename_i he <;> rw [he] at this
  · exact fun hb => ⟨(this hb).1, hpq _ (this hb).2⟩
  · exact this

theorem yields_pure {a : α} {P : α → Prop} (h : P a) : Yields E (pure a) P := fun _ hs _ => ⟨hs, h⟩

theorem yields_throw {e : String} {P : α → Prop} : Yields E (throw e) P := fun _ hs _ => hs

theorem yields_get {P : State → Prop} (h : ∀ s, Good E s → P s) : Yields E get P :=
  fun s hs _ => ⟨hs, h s hs⟩

theorem yields_modify {f : State → State} {P : PUnit → Prop} (h : ∀ s, Good E s → Good E (f s))
    (hp : P ⟨⟩) : Yields E (modify f) P := fun s hs _ => ⟨h s hs, hp⟩

theorem yields_modifyGet {f : State → α × State} {P : α → Prop}
    (h : ∀ s, Good E s → Good E (f s).2 ∧ P (f s).1) : Yields E (modifyGet f) P :=
  fun s hs _ => h s hs

/-- What `x` gives is right if the tables after it stay until the end. They do, as `f` keeps them. -/
theorem Yields.and {x : M α} {P Q : α → Prop} (h : Yields E x P) (h' : Yields E x Q) : Yields E x fun a => P a ∧ Q a := by
  intro s hs
  have h1 := h s hs
  have h2 := h' s hs
  split <;> rename_i he <;> rw [he] at h1 h2
  · exact fun hb => ⟨(h1 hb).1, (h1 hb).2, (h2 hb).2⟩
  · exact h1

theorem Yields.bind {x : M α} {f : α → M β} {P : α → Prop} {Q : β → Prop} (h : Yields E x P)
    (hf : ∀ a, P a → Yields E (f a) Q) (hk : ∀ a, Keeps (f a) := by keeps) : Yields E (x >>= f) Q := by
  intro s hs
  have h1 := h s hs
  change match EStateM.bind x f s with | .ok a s' => _ | .error _ s' => _
  unfold EStateM.bind
  cases hx : x s with
  | error e s1 => rw [hx] at h1; exact h1
  | ok a s1 =>
    rw [hx] at h1
    have h2 := (hk a).below (W := W) (s := s1)
    dsimp only at h1 ⊢
    split <;> rename_i he <;> rw [he] at h2 <;> intro hb <;>
      (have h3 := h1 (h2 hb); have := hf _ h3.2 _ h3.1; rw [he] at this; exact this hb)

theorem Yields.map {x : M α} {f : α → β} {Q : β → Prop} (h : Yields E x fun a => Q (f a)) :
    Yields E (f <$> x) Q := by
  rw [← bind_pure_comp]
  exact h.bind fun a ha => yields_pure ha

theorem Yields.tryCatch {x : M α} {f : String → M α} {P : α → Prop} (h : Yields E x P)
    (hf : ∀ e, Yields E (f e) P) (hk : ∀ e, Keeps (f e) := by keeps) : Yields E (tryCatch x f) P := by
  intro s hs
  have h1 := h s hs
  change match EStateM.tryCatch x f s with | .ok a s' => _ | .error _ s' => _
  unfold EStateM.tryCatch
  cases hx : x s with
  | ok a s1 => rw [hx] at h1; exact h1
  | error e s1 =>
    rw [hx] at h1
    have h2 := (hk e).below (W := W) (s := s1)
    have h3 := hf e s1
    dsimp only at h1 ⊢
    change match f e s1 with | .ok a s' => _ | .error _ s' => _
    split <;> rename_i he <;> rw [he] at h2 h3 <;> exact fun hb => h3 (h1 (h2 hb)) hb

theorem yields_ite {c : Prop} [Decidable c] {x y : M α} {P : α → Prop} (hx : c → Yields E x P)
    (hy : ¬c → Yields E y P) : Yields E (if c then x else y) P := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem yields_all {ι : Type} {x : M α} {P : ι → α → Prop} (h0 : Yields E x fun _ => True)
    (h : ∀ i, Yields E x (P i)) : Yields E x (fun a => ∀ i, P i a) := by
  intro s hs
  have h1 := h0 s hs
  split <;> rename_i he <;> rw [he] at h1
  · exact fun hb => ⟨(h1 hb).1, fun i => ((h i).ok hs he hb).2⟩
  · exact h1

/-- The tables, for a text with only the first `u` commands before it. -/
def Env.view (E : Env W) (u : Nat) : Env W := { E with commands := u }

theorem good_view {u : Nat} {s : State} : Good (E.view u) s ↔ Good E s := by
  constructor <;> intro h <;>
    exact ⟨h.globals, h.commands, h.real, h.input, h.sorts, h.interned, h.bvars, h.expansions⟩

theorem Yields.view {u : Nat} {x : M α} {P : α → Prop} (h : Yields (E.view u) x P) : Yields E x P := by
  intro s hs
  have := h s (good_view.mpr hs)
  split <;> rename_i he <;> rw [he] at this
  · exact fun hb => (this hb).imp_left good_view.mp
  · exact fun hb => good_view.mp (this hb)

/-- A loop that reads one thing after another. -/
theorem yields_mapM {γ : Type} {f : γ → M β} {R : γ → β → Prop} : ∀ {xs : List γ},
    (∀ x ∈ xs, Yields E (f x) (R x)) → (hk : ∀ x, Keeps (f x) := by keeps) → Yields E (xs.mapM f) (List.Forall₂ R xs)
  | [], _, _ => by rw [List.mapM_nil]; exact yields_pure .nil
  | x :: xs, h, hk => by
    rw [List.mapM_cons]
    exact (h x (by simp)).bind (fun y hy =>
      (yields_mapM (fun z hz => h z (by simp [hz])) hk).bind fun ys hys => yields_pure (.cons hy hys))
      fun _ => (holds_mapM fun x _ => hk x).bind fun _ => holds_pure _

/-! ## Applications -/

theorem yields_intern (n : Node) : Yields E (Telos.Frontend.Elab.intern n) (· = n) := by
  unfold Telos.Frontend.Elab.intern
  refine Yields.bind (P := fun m : Std.HashMap Key Node => ∀ (n k : Node), m[(⟨n⟩ : Key)]? = some k → k = n)
    (yields_modifyGet fun s hs => ⟨?_, hs.interned⟩) fun m hm => ?_
  · exact { hs with interned := by simp }
  cases he : m[(⟨n⟩ : Key)]? with
  | some k =>
    obtain rfl := hm _ _ he
    refine Yields.bind (P := fun _ => True) (yields_modify (fun s hs => ?_) trivial)
      fun _ _ => yields_pure rfl
    exact { hs with interned := hm }
  | none =>
    refine Yields.bind (P := fun _ => True) (yields_modify (fun s hs => ?_) trivial)
      fun _ _ => yields_pure rfl
    refine { hs with interned := fun a b hab => ?_ }
    change (m.insert ⟨n⟩ n)[(⟨a⟩ : Key)]? = some b at hab
    rw [Std.HashMap.getElem?_insert] at hab
    split at hab
    · rename_i hk
      have := congrArg Key.node (eq_of_beq hk)
      exact (Option.some.inj hab).symm.trans this
    · exact hm _ _ hab

/-- `n`, cast to a real if it is an integer. -/
def realNode (n : Node) : Node :=
  if n.checkedType != some .integer then n else
  match n with
  | .const (.integer i) => .const (.rational i)
  | n => .app (.kind .TO_REAL) #[n]

theorem yields_toReal (n : Node) :
    Yields E (Telos.Frontend.toReal Telos.Frontend.Elab.intern n) (· = realNode n) := by
  unfold Telos.Frontend.toReal realNode
  split
  · exact yields_pure rfl
  · cases n with
    | const c => cases c <;> exact yields_intern _
    | _ => exact yields_intern _

theorem forall₂_map {γ : Type} {f : γ → β} {xs : List γ} {ys : List β}
    (h : List.Forall₂ (fun x y => y = f x) xs ys) : ys = xs.map f := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, ← h, ← ih]

theorem yields_mapArray {γ : Type} {f : γ → M β} {g : γ → β} {xs : Array γ}
    (h : ∀ x, Yields E (f x) (· = g x)) (hk : ∀ x, Keeps (f x) := by keeps) : Yields E (xs.mapM f) (· = xs.map g) := by
  rw [Array.mapM_eq_mapM_toList]
  refine ((yields_mapM (R := fun x y => y = g x) (fun x _ => h x) hk).mono fun ys hys => ?_).map
  rw [forall₂_map hys, ← Array.toList_map, Array.toArray_toList]

/-- The arguments `cs`, cast where the sort in `Ts` is `Real`. -/
def realAt (Ts : List TypeNode) (cs : Array Node) : Array Node :=
  (cs.zipIdx.map fun (c, i) => if Ts[i]? == some .real then realNode c else c)

theorem yields_castArgs (Ts : List TypeNode) (cs : Array Node) :
    Yields E (Telos.Frontend.castArgs Telos.Frontend.Elab.intern Ts cs) (· = realAt Ts cs) := by
  unfold Telos.Frontend.castArgs realAt
  refine yields_mapArray fun (c, i) => ?_
  dsimp only
  split
  · exact yields_toReal c
  · exact yields_pure rfl

def isReal (c : Node) : Bool := c.checkedType == some .real
def isInt (c : Node) : Bool := c.checkedType == some .integer

/-- The application of `op` to `cs`, with Telos's casts. -/
def castNode (op : Op) (cs : Array Node) : Node :=
  match op with
  | .kind k => match k with
    | .TO_REAL => if h : cs.size = 1 then if isReal cs[0] then cs[0] else .app op cs else .app op cs
    | .DIVISION => if cs.any isInt then .app op (cs.map realNode) else .app op cs
    | .ADD | .SUB | .MULT | .LT | .LEQ | .GT | .GEQ | .EQUAL | .DISTINCT =>
      if cs.any isInt && cs.any isReal then .app op (cs.map realNode) else .app op cs
    | .ITE => match cs with
      | #[c, t, e] =>
        if (isReal t && isInt e) || (isInt t && isReal e) then .app op #[c, realNode t, realNode e]
        else .app op cs
      | _ => .app op cs
    | .SELECT | .STORE => if h : 0 < cs.size then
        if cs.any isInt then
          match cs[0].checkedType with
          | some (.array i e) => .app op (realAt [.array i e, i, e] cs)
          | _ => .app op cs
        else .app op cs
      else .app op cs
    | _ => .app op cs
  | .node .APPLY_UF f => if cs.any isInt then
      match f.checkedType with
      | some T => .app op (realAt (Telos.Frontend.argSorts T) cs)
      | none => .app op cs
    else .app op cs
  | _ => .app op cs

theorem yields_castApp (op : Op) (cs : Array Node) :
    Yields E (Telos.Frontend.castApp Telos.Frontend.Elab.intern op cs) (· = castNode op cs) := by
  have all : ∀ op', Yields E (cs.mapM (Telos.Frontend.toReal Telos.Frontend.Elab.intern) >>= fun cs =>
      Telos.Frontend.Elab.intern (.app op' cs)) (· = .app op' (cs.map realNode)) := fun op' =>
    (yields_mapArray fun c => yields_toReal c).bind fun _ h => h ▸ yields_intern _
  have at_ : ∀ op' Ts, Yields E (Telos.Frontend.castArgs Telos.Frontend.Elab.intern Ts cs >>= fun cs =>
      Telos.Frontend.Elab.intern (.app op' cs)) (· = .app op' (realAt Ts cs)) := fun op' Ts =>
    (yields_castArgs Ts cs).bind fun _ h => h ▸ yields_intern _
  unfold Telos.Frontend.castApp castNode
  cases op with
  | indexed => exact yields_intern _
  | node k f =>
    cases k <;> try exact yields_intern _
    dsimp only
    change Yields E (if cs.any isInt then _ else _) _
    split
    · cases f.checkedType with
      | some T => exact at_ _ _
      | none => exact yields_intern _
    · exact yields_intern _
  | kind k =>
    cases k <;> try exact yields_intern _
    case TO_REAL =>
      dsimp only
      split
      · change Yields E (if isReal _ then _ else _) _
        split
        · exact yields_pure rfl
        · exact yields_intern _
      · exact yields_intern _
    case DIVISION =>
      change Yields E (if cs.any isInt then _ else _) _
      dsimp only
      split
      · exact all _
      · exact yields_intern _
    case ITE =>
      obtain ⟨l⟩ := cs
      rcases l with _ | ⟨c, _ | ⟨t, _ | ⟨e, _ | _⟩⟩⟩ <;> try exact yields_intern _
      · change Yields E (if (isReal t && isInt e) || (isInt t && isReal e) then _ else _)
          (· = if (isReal t && isInt e) || (isInt t && isReal e) then _ else _)
        split
        · exact (yields_toReal t).bind fun _ h => (yields_toReal e).bind fun _ h' =>
            h ▸ h' ▸ yields_intern _
        · exact yields_intern _
    case SELECT | STORE =>
      dsimp only
      split
      · change Yields E (if cs.any isInt then _ else _) _
        split
        · cases cs[0].checkedType with
          | some T => cases T <;> first | exact at_ _ _ | exact yields_intern _
          | none => exact yields_intern _
        · exact yields_intern _
      · exact yields_intern _
    all_goals
      change Yields E (if cs.any isInt && cs.any isReal then _ else _) _
      dsimp only
      split
      · exact all _
      · exact yields_intern _

theorem yields_mkApp (op : Op) (cs : Array Node) :
    Yields E (Telos.Frontend.Elab.mkApp op cs) (· = castNode op cs) := by
  unfold Telos.Frontend.Elab.mkApp
  refine Yields.bind (yields_get (P := fun s => s.cvc5Output = false) fun s hs => hs.input) fun s hs => ?_
  rw [hs]
  exact yields_castApp op cs

end Noesis.TelosState
