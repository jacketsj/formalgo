import Engine.NativeRealControllerProof
import Engine.NativeRealFoldCompiler

/-! The scalar controller frontend recognizes a weak comparison of an
indexed reduction, an early scalar result, or a bounded iteration of a
two-coordinate scalar state whose step is another such comparison.
The instruction-level combinators are generic; this module only recognizes
and reifies that source form. -/

namespace Engine.NativeReal.ControllerQuote
open Lean Meta Formalgo

abbrev E := Lean.Expr

/-- Read a source record field, possibly selecting a known finite coordinate. -/
partial def fieldPath (source term : E) : MetaM Bool := do
  let term := term.consumeMData
  if term == source then return true
  if let .proj _ _ base := term then return ← fieldPath source base
  if let some name := term.getAppFn.constName? then
    if let some info := (← getEnv).getProjectionFnInfo? name then
      if term.getAppNumArgs == info.numParams + 1 then
        return ← fieldPath source term.appArg!
  if term.isApp && !term.appArg!.hasFVar then
    let ty ← whnf (← inferType term.appFn!)
    if ty.isForall && (← whnf ty.bindingDomain!).isAppOfArity ``Fin 1 then
      return ← fieldPath source term.appFn!
  return false

/-- A scalar input may be a real field or the exact real representation
of a natural-valued field (possibly through a rational cast). -/
partial def scalarField (source term : E) : MetaM Bool := do
  if ← fieldPath source term then return true
  let some name := term.getAppFn.constName? | return false
  if [``Rat.cast, ``Nat.cast, ``NatCast.natCast, ``RatCast.ratCast].contains name then
    return ← scalarField source term.appArg!
  return false

private def heads : List Name :=
  [``ite, ``dite, ``List.foldr, ``Nat.iterate, ``Prod.mk,
    ``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv]

/-- Reduce fixed finite-index transports and known branches, preserving
the data-dependent branch and traversal heads. -/
partial def expose (term : E) : MetaM E := do
  let t ← MachineKit.Control.Quote.expose term heads
  if t.isAppOfArity ``dite 5 || t.isAppOfArity ``ite 5 then
    let args := t.getAppArgs
    let condition := args[1]!
    if !condition.hasFVar then
      try
        let h ← mkDecideProof condition
        return ← expose (if t.isAppOf ``dite then mkApp args[3]! h else args[3]!)
      catch _ => pure ()
  return t

structure FoldShape where
  indexType : E
  n : E
  step : E
  seed : E
  order : E

private def foldShape (source term : E) : MetaM FoldShape := do
  let t ← expose term
  unless t.isAppOfArity ``List.foldr 5 do
    throwError "controller expects an indexed right fold, found {t}"
  let args := t.getAppArgs
  let indexType ← whnf args[0]!
  unless indexType.isAppOfArity ``Fin 1 do
    throwError "controller expects a finite index family"
  let n := indexType.appArg!
  unless !n.hasFVar || (← fieldPath source n) do
    throwError "controller dimension must be a declared natural field or constant"
  unless ← fieldPath source args[4]! do
    throwError "controller order must be an input index list"
  return ⟨indexType, n, args[2]!, args[3]!, args[4]!⟩

structure CompareShape where
  fold : FoldShape
  threshold : E
  yes : E
  no : E

def compareShape (source term : E) : MetaM CompareShape := do
  let t ← expose term
  unless t.isAppOfArity ``ite 5 do throwError "controller expects a scalar comparison, found {t}"
  let args := t.getAppArgs
  let p := args[1]!
  unless p.isAppOfArity ``Eq 3 && p.appArg!.isConstOf ``Bool.true do
    throwError "controller expects decide of a weak inequality"
  let d := p.appFn!.appArg!
  unless d.isAppOfArity ``decide 2 do throwError "controller expects a decidable scalar comparison"
  let le := d.appFn!.appArg!
  unless le.isAppOfArity ``LE.le 4 do throwError "controller expects a weak scalar inequality"
  return ⟨← foldShape source le.appFn!.appArg!, le.appArg!, args[3]!, args[4]!⟩

structure Shape where
  outer : CompareShape
  step : E
  count : E
  initialPair : E
  projectRight : Bool

/-- Select the result coordinate of a bounded scalar-pair iteration. -/
def shape (source term : E) : MetaM Shape := do
  let outer ← compareShape source term
  let late ← expose outer.no
  let some (right, pair) := MachineKit.Control.Quote.part? late |
    throwError "controller expects one result coordinate of the iteration"
  let loop ← expose pair
  unless loop.isAppOfArity ``Nat.iterate 4 do
    throwError "controller expects a bounded pair iteration, found {loop}"
  let args := loop.getAppArgs
  unless ← isDefEq args[0]! (← mkAppM ``Prod #[mkConst ``Real, mkConst ``Real]) do
    throwError "controller iteration must carry a pair of real scalars"
  unless ← fieldPath source args[2]! do
    throwError "controller iteration count must be a natural input field"
  return ⟨outer, args[1]!, args[2]!, args[3]!, right⟩

/-- Extract the two scalar components without opening a scalar operation. -/
def pairParts (term : E) : MetaM (E × E) := do
  let term ← expose term
  if term.isAppOfArity ``Prod.mk 4 then return (term.appFn!.appArg!, term.appArg!)
  return (← mkAppM ``Prod.fst #[term], ← mkAppM ``Prod.snd #[term])

inductive Tree where
  | lit (v : E)
  | acc
  | pair (right : Bool)
  | temporary (right : Bool)
  | param (i : Nat)
  | row (i : Nat)
  | app (op : Name) (a b : Tree)

structure Fields where
  params : Array E := #[]
  rows : Array E := #[]

private def select (v : E) (row : Bool) : StateT Fields MetaM Nat := do
  let s ← get
  let a := if row then s.rows else s.params
  if let some i := a.idxOf? v then return i
  set (if row then { s with rows := a.push v } else { s with params := a.push v })
  return a.size

open private Quote.op? from Engine.NativeRealFoldQuote

/-- Reify a scalar expression while retaining only source selections in
the view. Pair state becomes mutable scalar registers. -/
partial def parseScalar (source : E) (index acc pair : Option E) (term : E) :
    StateT Fields MetaM Tree := do
  let t := (← zetaReduce term.headBeta).consumeMData
  unless ← isDefEq (← inferType t) (mkConst ``Real) do
    throwError "controller scalar expression must be real, got {t}"
  if acc == some t then return .acc
  if let some (right, p) := MachineKit.Control.Quote.part? t then
    if pair == some p then return .pair right
  if !t.hasFVar then return .lit t
  if let some name := t.getAppFn.constName? then
    if let some op := Quote.op? name then
      return .app op (← parseScalar source index acc pair t.appFn!.appArg!)
        (← parseScalar source index acc pair t.appArg!)
  if t.isApp && index == some t.appArg! && (← fieldPath source t.appFn!) then
    return .row (← select t.appFn! true)
  if ← scalarField source t then return .param (← select t false)
  let reduced ← expose t
  if reduced != t then return ← parseScalar source index acc pair reduced
  throwError "controller cannot lower input-dependent scalar expression {t}"

def parseFold (source : E) (pair : Option E) (f : FoldShape) : StateT Fields MetaM Tree := do
  -- The binders are opened inside MetaM and disappear from the reified tree.
  let state ← get
  let (tree, state') ← withLocalDeclD `entry f.indexType fun i => do
    withLocalDeclD `accumulator (mkConst ``Real) fun s =>
      (parseScalar source (some i) (some s) pair (mkApp2 f.step i s)).run state
  set state'
  return tree

structure PlanTrees where
  firstSeed : Tree
  firstFold : Tree
  firstThreshold : Tree
  early : Tree
  initLeft : Tree
  initRight : Tree
  loopSeed : Tree
  loopFold : Tree
  loopThreshold : Tree
  yesLeft : Tree
  yesRight : Tree
  noLeft : Tree
  noRight : Tree

/-- The two reductions must share their read-only table and selected index
list. State parameters and accumulator values may change between calls. -/
def parseShape (source : E) (s : Shape) : MetaM (PlanTrees × Fields) := do
  withLocalDeclD `pair (← mkAppM ``Prod #[mkConst ``Real, mkConst ``Real]) fun p => do
    let inner ← compareShape source (mkApp s.step p)
    unless ← isDefEq inner.fold.order s.outer.fold.order do
      throwError "controller reductions must share the same index list"
    let (il, ir) ← pairParts s.initialPair
    let (yl, yr) ← pairParts inner.yes
    let (nl, nr) ← pairParts inner.no
    let collect : StateT Fields MetaM PlanTrees := do
      let parse (v : E) := parseScalar source none none none v
      let inStep (v : E) := parseScalar source none none (some p) v
      return {
        firstSeed := ← parse s.outer.fold.seed
        firstFold := ← parseFold source none s.outer.fold
        firstThreshold := ← parse s.outer.threshold
        early := ← parse s.outer.yes
        initLeft := ← parse il
        initRight := ← parse ir
        loopSeed := ← inStep inner.fold.seed
        loopFold := ← parseFold source (some p) inner.fold
        loopThreshold := ← inStep inner.threshold
        yesLeft := ← inStep yl
        yesRight := ← inStep yr
        noLeft := ← inStep nl
        noRight := ← inStep nr }
    collect.run {}

end Engine.NativeReal.ControllerQuote
