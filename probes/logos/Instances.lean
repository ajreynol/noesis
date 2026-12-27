import Reader
import Cpc.SmtTranslate

/-!
# Finding the instances of a file's sort symbols

`readProblem` needs a list of what `(List Int)` and the like stand for. A checker numbers them
as it reads the file, and orders the datatypes of each block. `findInstances` works out the
same list from the file, and takes the numbers and orders from the checker's terms.

Nothing here is trusted, and nothing is proved. A list that is wrong or not complete makes
`readProblem` fail, or read terms that are not the checker's.
-/

namespace Noesis.LogosTheories.Search

set_option autoImplicit false
-- `BlockOrder` is an instance with no parameters, so it is given wherever it is needed.
set_option linter.concreteInstances false

open Smtm SmtEval
open Eo (Term DatatypeDecl DatatypeCons)
open SmtLib (symbolName)
open SmtLib.Syntax (SortExpr Expr Command Datatype Instance)

variable [BlockOrder]

/-! ## The datatypes in a checker's terms -/

/-- The declarations of the instances in some terms, by the name of the instance. It looks at
`budget` terms at most, because terms can share more parts than there is time for. -/
partial def instancesIn (ts : List Term) (budget : Nat) :
    Array (native_String × SmtDatatypeDecl) :=
  (go ts budget #[])
where
  go : List Term → Nat → Array (native_String × SmtDatatypeDecl) →
      Array (native_String × SmtDatatypeDecl)
    | [], _, found | _, 0, found => found
    | t :: ts, n + 1, found =>
      match t with
      | .Apply a b | .DtcAppType a b | .Var a b => go (a :: b :: ts) n found
      | .UOp1 _ a | .UConst _ a => go (a :: ts) n found
      | .UOp2 _ a b => go (a :: b :: ts) n found
      | .UOp3 _ a b c => go (a :: b :: c :: ts) n found
      | .DatatypeType x d | .DtCons x d _ | .DtSel x d _ _ =>
        if found.any (·.1 = x) then go ts n found
        else
          let found := if native_string_prefix_eq (native_string_lit ".par_") x then
            found.push (x, __eo_to_smt_datatype_decl d) else found.push (x, .nil)
          go (fields d ++ ts) n found
      | _ => go ts n found
  fields : DatatypeDecl → List Term
    | .nil => []
    | .cons _ d ds => constructors d ++ fields ds
  constructors : Eo.Datatype → List Term
    | .null => []
    | .sum c d => arguments c ++ constructors d
  arguments : DatatypeCons → List Term
    | .unit => []
    | .cons T c => T :: arguments c

/-! ## The state of the search -/

/-- What a sort symbol of the file stands for. -/
inductive SortSymbol where
  | sort (s : SortExpr)
  | defined (params : List String) (body : SortExpr)
  /-- A datatype of this block, one with parameters. -/
  | datatype (block : List (String × Datatype))
  /-- Of a `declare-sort`. -/
  | declared

structure State where
  symbols : List (String × SortSymbol) := []
  found : Array Instance := #[]
  /-- The checker's instances that are not found yet. -/
  open_ : List (native_String × SmtDatatypeDecl)
  /-- A number that the checker does not use. -/
  next : Nat
  /-- How many sorts there are of a `declare-sort`, applications included. -/
  sorts : Nat := 0
  /-- The instances that are being built, each for an argument of the one before it. -/
  building : List (String × List SortExpr) := []

abbrev SearchM := StateT State Option

/-- The number `12` and the symbol of `.par_12_List`. -/
def instanceNumber (x : native_String) : Nat :=
  ((x.drop 5).takeWhile fun c => 48 ≤ c && c ≤ 57).foldl (fun n c => 10 * n + (c - 48)) 0

/-- Where a field refers to an instance that is being built. -/
def hole (i : Nat) : SortExpr := .member s!"?{i}"

partial def mapMembers (f : String → SortExpr) : SortExpr → SortExpr
  | .member x => f x
  | .app g args => .app g (args.map (mapMembers f))
  | s => s

partial def holes : SortExpr → List Nat
  | .member x => ((x.drop 1).toNat?).toList
  | .app _ args => args.flatMap holes
  | _ => []

/-- The positions that `i` leads to, itself included. -/
def reachable (edges : Array (List Nat)) (i : Nat) : List Nat :=
  (List.range edges.size).foldl (init := [i]) fun seen _ =>
    (seen ++ seen.flatMap (edges.getD · [])).eraseDups

/-! ## A block of the checker's that has the same fields -/

/-- Whether two sorts are equal, once each hole has a name. Say which. -/
partial def matchSort (mine theirs : SmtType) (names : List (native_String × native_String)) :
    Option (List (native_String × native_String)) :=
  match mine, theirs with
  | .TypeRef x, .TypeRef y =>
    match names.lookup x with
    | some z => if z = y then some names else none
    | none => some ((x, y) :: names)
  | .Map A B, .Map C D | .FunType A B, .FunType C D => do matchSort B D (← matchSort A C names)
  | .Set A, .Set B | .Seq A, .Seq B => matchSort A B names
  | A, B => if A = B then some names else none

def fieldsOf : SmtDatatype → List (List SmtType)
  | .null => []
  | .sum c d => go c :: fieldsOf d
where
  go : SmtDatatypeCons → List SmtType
    | .unit => []
    | .cons T c => T :: go c

def membersOf : SmtDatatypeDecl → List (native_String × SmtDatatype)
  | .nil => []
  | .cons x d ds => (x, d) :: membersOf ds

/-- Give each datatype of the block `mine`, whose fields refer to holes, its name in `theirs`,
starting from the one that is called `x` there. -/
partial def matchBlock (mine : List (Nat × List (List SortExpr))) (first : Nat) (x : native_String)
    (theirs : SmtDatatypeDecl) : Option (List (Nat × native_String)) := do
  let holeName (i : Nat) := datatypeName s!"?{i}"
  let rec go (names : List (native_String × native_String)) (done : List Nat) :
      Option (List (native_String × native_String)) := do
    match mine.find? fun (i, _) => !done.contains i && (names.lookup (holeName i)).isSome with
    | none => some names
    | some (i, fields) =>
      let y ← names.lookup (holeName i)
      let d := fieldsOf (← (membersOf theirs).lookup y)
      let fields ← fields.mapM (·.mapM readSort)
      if fields.map (·.length) ≠ d.map (·.length) then none else
      let names ← (fields.flatten.zip d.flatten).foldlM (init := names) fun names (s, t) =>
        matchSort s t names
      go names (i :: done)
  let names ← go [(holeName first, x)] []
  mine.mapM fun (i, _) => do return (i, ← names.lookup (holeName i))

/-! ## Following the file's sorts -/

/-- Add the instances that a declared block is built from. `fields` has those of each. -/
def addBlock (block : List (Nat × String × List SortExpr × List (List SortExpr))) :
    SearchM Unit := do
  let state ← get
  let mine : List (Nat × List (List SortExpr)) := block.map fun (i, _, _, fields) => (i, fields)
  let some (first, symbol, _) := block.head? | failure
  let candidates := state.open_.filter fun (x, _) =>
    x = native_string_lit s!".par_{instanceNumber x}_{quoted symbol}"
  let best : Option (List (Nat × native_String) × SmtDatatypeDecl) :=
    candidates.findSome? fun (x, d) => (matchBlock mine first x d).map fun names => (names, d)
  -- The numbers and the order of the block.
  let (numbers, order) : List (Nat × Nat) × List Nat := match best with
    | some (names, d) =>
      (names.map fun (i, x) => (i, instanceNumber x),
        (membersOf d).filterMap fun (x, _) => (names.find? (·.2 = x)).map (·.1))
    | none => (mine.zipIdx.map fun ((i, _), k) => (i, state.next + k), mine.map (·.1))
  let name (i : Nat) (symbol : String) : String := s!"{(numbers.lookup i).getD 0}|{symbol}"
  let close : SortExpr → SortExpr := mapMembers fun x =>
    match (x.drop 1).toNat?.bind fun i => block.find? (·.1 = i) with
    | some (i, symbol, _) => .member (name i symbol)
    | none => .member x
  let body := order.filterMap fun i => (block.find? (·.1 = i)).map fun (_, symbol, _, fields) =>
    (name i symbol, fields.map (·.map close))
  let used : List native_String := (best.map fun (names, _) => names.map (·.2)).getD []
  let new := block.map fun (i, symbol, args, _) =>
    ({ symbol, args, number := (numbers.lookup i).getD 0, block := body } : Instance)
  set { state with
    found := state.found ++ new
    open_ := state.open_.filter fun (x, _) => !used.contains x
    next := state.next + block.length }

mutual

/-- A sort expression of the file without its sort symbols, with the sorts that some names
have here. It adds the instances that it needs. -/
partial def resolve (here : List (String × SortExpr)) : SortExpr → SearchM SortExpr
  | .name x => do
    let x ← symbolName x
    match here.lookup x with
    | some s => return s
    | none => applySymbol x []
  | .app f args => do applySymbol (← symbolName f) (← args.mapM (resolve here))
  | s => return s

partial def applySymbol (f : String) (args : List SortExpr) : SearchM SortExpr := do
  match (← get).symbols.lookup f with
  | none => return if args.isEmpty then .name f else .apply f args
  | some (.sort s) => if args.isEmpty then return s else failure
  | some (.defined params body) =>
    if params.length = args.length then resolve (params.zip args) body else failure
  | some symbol =>
    if let some i := (← get).found.find? fun i => i.symbol = f ∧ i.args = args then return i.sort
    if args.any fun s => !(holes s).isEmpty || SortExpr.closeAll [] [s] ≠ [s] then failure
    match symbol with
    | .datatype block => build block f args
    | _ =>
      let number := (← get).sorts
      modify fun s => { s with
        sorts := s.sorts + 1, found := s.found.push { symbol := f, args, number } }
      return .declared number

/-- The instance of `f`, a datatype of `block`, for `args`. Collect the instances of the block
that it needs, and then declare together those that need each other. An instance that is an
argument of another is built first, and must not need the one that is being built. -/
partial def build (block : List (String × Datatype)) (f : String) (args : List SortExpr) :
    SearchM SortExpr := do
  let outer := (← get).building
  if outer.length > 20 || outer.contains (f, args) then failure
  modify fun s => { s with building := (f, args) :: outer }
  let mut keys : Array (String × List SortExpr) := #[(f, args)]
  let mut fields : Array (List (List SortExpr)) := #[]
  while fields.size < keys.size do
    if fields.size > 1000 then failure
    let (x, args) := keys[fields.size]!
    let some d := block.lookup x | failure
    let some params := d.params.mapM symbolName | failure
    if params.length ≠ args.length then failure
    let mut mine : List (List SortExpr) := []
    for c in d.constructors do
      let mut sorts : List SortExpr := []
      for (_, s) in c.fields do
        let (keys', s) ← field block keys (params.zip args) s
        keys := keys'
        sorts := sorts ++ [s]
      mine := mine ++ [sorts]
    fields := fields.push mine
  let edges := fields.map fun cs => (cs.flatten.flatMap holes).eraseDups
  let reach := (Array.range keys.size).map (reachable edges)
  let together (i : Nat) : List Nat := (List.range keys.size).filter fun j =>
    (reach.getD i []).contains j && (reach.getD j []).contains i
  -- Some may have been built meanwhile, for the arguments of others.
  let found := (← get).found
  let mut done : List (Nat × SortExpr) := keys.toList.zipIdx.filterMap fun ((x, args), i) => do
    return (i, (← found.find? fun k => k.symbol = x ∧ k.args = args).sort)
  for _ in [0:keys.size] do
    for i in [0:keys.size] do
      if (done.lookup i).isSome then continue
      let block := together i
      let others := block.flatMap (edges.getD · []) |>.filter (!block.contains ·)
      if others.any fun j => (done.lookup j).isNone then continue
      let known := done
      let close := mapMembers fun x =>
        ((x.drop 1).toNat?.bind (known.lookup ·)).getD (.member x)
      addBlock (block.map fun j => (j, keys[j]!.1, keys[j]!.2, fields[j]!.map (·.map close)))
      for j in block do
        let (x, args) := keys[j]!
        let some k := (← get).found.find? fun k => k.symbol = x ∧ k.args = args | failure
        done := (j, k.sort) :: done
  let some s := done.lookup 0 | failure
  modify fun s => { s with building := outer }
  return s

/-- A field of a datatype of `block`. The instances of the block in it become holes. -/
partial def field (block : List (String × Datatype)) (keys : Array (String × List SortExpr))
    (here : List (String × SortExpr)) : SortExpr →
      SearchM (Array (String × List SortExpr) × SortExpr)
  | .name x => do
    let x ← symbolName x
    if (here.lookup x).isNone && (block.lookup x).isSome then instance_ keys x []
    else return (keys, ← resolve here (.name x))
  | .app f args => do
    let f ← symbolName f
    if (block.lookup f).isSome then return ← instance_ keys f (← args.mapM (resolve here))
    let mut keys := keys
    let mut sorts : List SortExpr := []
    for s in args do
      let (keys', s) ← field block keys here s
      keys := keys'
      sorts := sorts ++ [s]
    return (keys, ← applySymbol f sorts)
  | s => return (keys, s)
where
  instance_ (keys : Array (String × List SortExpr)) (x : String) (args : List SortExpr) :
      SearchM (Array (String × List SortExpr) × SortExpr) := do
    if let some i := (← get).found.find? fun i => i.symbol = x ∧ i.args = args then
      return (keys, i.sort)
    match keys.findIdx? (· = (x, args)) with
    | some i => return (keys, hole i)
    | none => return (keys.push (x, args), hole keys.size)

end

/-! ## Instances that the file does not write -/

/-- A sort of the checker's as a sort expression, if it can be written without `TypeRef`. -/
partial def exprOf (known : List (SmtType × SortExpr)) (T : SmtType) : Option SortExpr :=
  match T with
  | .Bool => some (.name "Bool")
  | .Int => some (.name "Int")
  | .Real => some (.name "Real")
  | .Seq .Char => some (.name "String")
  | .RegLan => some (.name "RegLan")
  | .BitVec w => some (.indexed "BitVec" [toString w])
  | .Map A B => do return .app "Array" [← exprOf known A, ← exprOf known B]
  | .FunType A B => do return .app "->" [← exprOf known A, ← exprOf known B]
  | .Seq A => do return .app "Seq" [← exprOf known A]
  | .Set A => do return .app "Set" [← exprOf known A]
  | .USort (n + 1) => some (.declared n)
  | T@(.Datatype x (.cons y (.sum c .null) .nil)) =>
    if x = tupleName ∧ y = tupleName then do
      let args ← (fieldsOf (.sum c .null)).flatten.mapM (exprOf known)
      return if args.isEmpty then .name "UnitTuple" else .app "Tuple" args
    else known.lookup T
  | T => known.lookup T

/-- What the parameters are if a field declared `s` has the sort `T`. -/
partial def parameters (known : List (SmtType × SortExpr)) (found : Array Instance)
    (params : List String) (σ : List (String × SortExpr)) (s : SortExpr) (T : SmtType) :
    List (String × SortExpr) :=
  let all (ss : List SortExpr) (Ts : List SmtType) :=
    (ss.zip Ts).foldl (fun σ (s, T) => parameters known found params σ s T) σ
  match s, T with
  | .name x, T =>
    match symbolName x with
    | some x =>
      if params.contains x && (σ.lookup x).isNone then
        ((exprOf known T).map fun s => (x, s) :: σ).getD σ
      else σ
    | none => σ
  | .app "Array" [a, b], .Map A B => all [a, b] [A, B]
  | .app "->" [a, b], .FunType A B => all [a, b] [A, B]
  | .app "Seq" [a], .Seq A | .app "Set" [a], .Set A => all [a] [A]
  | .app "Tuple" ss, .Datatype _ (.cons _ d .nil) => all ss (fieldsOf d).flatten
  | .app f ss, .Datatype .. =>
    match (known.lookup T).bind fun s => found.find? fun i => i.sort = s with
    | some i => if some i.symbol = symbolName f then
        (ss.zip i.args).foldl (init := σ) fun σ (s, a) =>
          match s with
          | .name x =>
            let x := (symbolName x).getD x
            if params.contains x && (σ.lookup x).isNone then (x, a) :: σ else σ
          | _ => σ
      else σ
    | none => σ
  | _, _ => σ

/-- A constructor can make an instance that no sort expression of the file mentions, as in
`(pair 1 true)`. Look for those in the checker's terms. -/
partial def inferred : SearchM Unit := do
  let state ← get
  let sorts := state.symbols.filterMap fun | (_, .sort s) => some s | _ => none
  let known := (sorts ++ state.found.toList.map (·.sort)).filterMap fun s => do
    return (← sort s, s)
  for (x, d) in state.open_ do
    for (f, symbol) in state.symbols do
      let .datatype block := symbol | continue
      if x ≠ native_string_lit s!".par_{instanceNumber x}_{quoted f}" then continue
      let some template := block.lookup f | continue
      let some params := template.params.mapM symbolName | continue
      let some theirs := ((membersOf d).lookup x).map fieldsOf | continue
      let fields := template.constructors.map fun c => c.fields.map (·.2)
      let σ := (fields.flatten.zip theirs.flatten).foldl (init := []) fun σ (s, T) =>
        parameters known state.found params σ s T
      let some args := params.mapM (σ.lookup ·) | continue
      if state.found.any fun i => i.symbol = f ∧ i.args = args then continue
      if let some (_, state) := (applySymbol f args).run state then
        set state
        return ← inferred

/-! ## The commands -/

/-- The sort expressions in a term, in the order written. -/
partial def sortsOfExpr : Expr → List SortExpr
  | .atom _ => []
  | .app _ args | .indexed _ _ args => args.flatMap sortsOfExpr
  | .qualified _ s args => s :: args.flatMap sortsOfExpr
  | .letE bs body => bs.flatMap (sortsOfExpr ·.2) ++ sortsOfExpr body
  | .forallE vars body | .existsE vars body => vars.map (·.2) ++ sortsOfExpr body
  | .note body ps => sortsOfExpr body ++ ps.flatMap sortsOfExpr

def need (ss : List SortExpr) : SearchM Unit := do for s in ss do discard <| resolve [] s

def symbolNames (xs : List String) : Option (List String) := xs.mapM symbolName

def follow (numbered : Bool) : Command → SearchM Unit
  | .declareConst _ s => need [s]
  | .declareFun _ args s => need (args ++ [s])
  | .declareSort x arity => do
    let x ← symbolName x
    let n := (← get).sorts
    if numbered then
      modify fun s => { s with symbols := (x, .declared) :: s.symbols }
      -- The symbol itself has a number too.
      if arity = 0 then discard <| applySymbol x [] else modify fun s => { s with sorts := n + 1 }
    else
      modify fun s => { s with symbols := (x, .sort (.declared n)) :: s.symbols, sorts := n + 1 }
  | .defineSort x params body => do
    let x ← symbolName x
    let params ← symbolNames params
    if params.isEmpty then
      let s ← resolve [] body
      modify fun st => { st with symbols := (x, .sort s) :: st.symbols }
    else modify fun st => { st with symbols := (x, .defined params body) :: st.symbols }
  | .declareDatatypes block => do
    let names ← symbolNames (block.map (·.name))
    if block.all (·.params.isEmpty) then
      let here := names.map fun x => (x, SortExpr.member x)
      let block ← block.mapM fun d => do
        return { d with constructors := ← d.constructors.mapM fun c => do
          return { c with fields := ← c.fields.mapM fun (x, s) => do
            return (x, ← resolve here s) } }
      let sorts ← SmtLib.Syntax.blockSorts block
      modify fun st => { st with
        symbols := names.map (fun x => (x, .sort (.datatype x sorts))) ++ st.symbols }
    else
      let block := names.zip block
      modify fun st => { st with
        symbols := names.map (fun x => (x, .datatype block)) ++ st.symbols }
      for (x, d) in block do if d.params.isEmpty then discard <| applySymbol x []
  | .defineFun _ params s body => need (params.map (·.2) ++ [s] ++ sortsOfExpr body)
  | .assertion e => need (sortsOfExpr e)
  | _ => return

/-- The instances that the first query of a file needs, as a checker that read the terms `ts`
from it numbers them. -/
def findInstances (text : String) (ts : List Term) : List Instance :=
  let commands := (Lexer.readText .problem text).bind SmtLib.Syntax.problem |>.getD []
  let generic := commands.any fun
    | .declareDatatypes block => block.any fun d => !d.params.isEmpty
    | _ => false
  -- With a list, it has every declared sort. So a theorem about a checker need not count them.
  let numbered := generic || commands.any fun | .declareSort _ n => n != 0 | _ => false
  if !numbered then [] else
  let open_ := if generic then
    ((instancesIn ts maxSize).toList.filter fun (_, d) => !(d matches .nil)).mergeSort
      fun a b => instanceNumber a.1 ≤ instanceNumber b.1
  else []
  let next := open_.foldl (fun n (x, _) => max n (instanceNumber x + 1)) 1
  let search : SearchM Unit := do
    for c in commands do follow numbered c
    inferred
  ((search.run { open_, next }).map fun (_, s) => s.found.toList).getD []

end Noesis.LogosTheories.Search
