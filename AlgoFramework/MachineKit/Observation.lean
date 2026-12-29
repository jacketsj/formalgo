import MachineKit.ReadOnlyFold
import MachineKit.QuoteValue
import MachineKit.Packing

/-! Compute shared fixed-size observations before consuming the input.
A plan explicitly returns the old state together with the answer, so
later computations can read the same arrays. -/
namespace MachineKit.Control.Quote.Observation
open Lean Meta Engine

-- A reduction over an existing field may be retained. A fresh
-- producer has to be scheduled before its consumer can read it.
private partial def stored (t : Expr) : Bool :=
  match part? t with
  | some (_,p) => stored p
  | none => t.isFVar

-- A retained result may have any number of fields. The representation
-- decides whether they are all copyable. A result with an owned buffer
-- must go through ordinary producer and destination planning instead.
private partial def fixedFields (t : Expr) : Bool :=
  t.isConstOf ``Nat || t.isConstOf ``PUnit ||
    (t.isAppOfArity ``Prod 2 && fixedFields t.appFn!.appArg! && fixedFields t.appArg!)

def canRetain (e : Expr) : MetaM Bool := do
  let t ← whnf (← inferType e)
  if fixedFields t then return true
  if t.isAppOf ``List || t.isForall || t.isSort then return false
  let some p ← observing? (Packing.ofType t) | return false
  return fixedFields (← shape (← inferType p.domain).appArg!)

private def traversal? (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let type ← whnf (← inferType e)
  if type.isForall || type.isSort || type.isAppOf ``List then return none
  let t ← expose e (``List.foldl :: primitives)
  unless t.isAppOfArity ``List.foldl 5 do return none
  unless ← canRetain t do return none
  let xs ← expose t.appArg! ([``List.range, ``List.reverse, ``List.foldl, ``List.map,
    ``List.filter, ``List.filterMap, ``Nat.iterate, ``IndexView.items] ++ primitives)
  unless xs.isAppOfArity ``List.range 1 || stored xs ||
      (xs.isAppOfArity ``List.reverse 2 && stored xs.appArg!) do return none
  return some (xs,t.appFn!.appFn!.appArg!,t.appFn!.appArg!)

/-- Locate a reduction free of the enclosing indices. Do not move
work out of a conditional branch, which might never be taken. -/
partial def find? (x e : Expr) : MetaM (Option Expr) := do
  if !e.containsFVar x.fvarId! || e == x then return none
  if !e.hasLooseBVars && e.isApp then
    if (← traversal? e).isSome then
      -- Account for shared parameters before using their dependent reductions.
      for arg in e.getAppArgs do
        if let some v ← find? x arg then return some v
      return some e
  if e.isAppOfArity ``ite 5 then return ← find? x e.getAppArgs[1]!
  match e with
  | .lam _ _ b _ | .proj _ _ b | .mdata _ b => find? x b
  | .letE _ _ a b _ => do
    if let some v ← find? x a then return some v
    find? x b
  | _ => do
    for arg in e.getAppArgs do
      if let some v ← find? x arg then return some v
    return none

private def retain {X S T : Type} {f : X → S} {g : X × S → T}
    (a : Algorithm (fun x => (x, f x))) (b : Algorithm (fun z => (z, g z))) :
    Algorithm (fun x => (x, g (x, f x))) :=
  (a.thenDo b).map fun z => (z.1.1, z.2)

private def replace (x e op z : Expr) : MetaM Expr := do
  let y ← mkAppM ``Prod.snd #[z]
  let s ← mkAppM ``Prod.fst #[z]
  let rest := e.replace fun part => if part == op then some y else none
  return (rest.replaceFVar x s).headBeta

private partial def derive (x e : Expr) : MetaM Expr := do
  let bind := fun y => mkLambdaFVars #[x] y
  let save := fun body op => do
    let producer ← derive x op
    let state ← mkAppM ``Prod #[← inferType x, ← inferType op]
    return ← withLocalDeclD `saved state fun z => do
      let next ← derive z (← replace x body op z)
      mkAppM ``retain #[producer,next]
  if let some (xs,step,seed) ← traversal? e then
    -- A named reduction can close over prior reductions. Expose its
    -- applied arguments so the computations independent of the current
    -- index can be retained outside the loop.
    let step ← Core.betaReduce step
    let unfolded ← mkAppM ``List.foldl #[step,seed,xs]
    for arg in #[xs,seed,step] do
      if let some op ← find? x arg then
        return ← save unfolded op
    unless xs.isAppOf ``List.range do
      let reverse := xs.isAppOf ``List.reverse
      let values := if reverse then xs.appArg! else xs
      let rule := if reverse then ``observeReverse else ``observeList
      return ← mkAppM rule #[← bind values, ← bind step, ← bind seed]
    let args := #[← bind xs.appArg!, ← bind step, ← bind seed]
    let plan ← mkAppM ``Algorithm.observeRange args
    let goal := (← whnf (← inferType plan)).bindingDomain!.appArg!
    return ← withLocalDeclD `item goal.bindingDomain! fun z => do
      let call := (mkApp goal z).headBeta.appArg!.headBeta
      if (← find? z call).isNone then
        return ← mkAppM ``Algorithm.observeRangeAction args
      return mkApp plan (← derive z call)
  if let some op ← find? x e then
    return ← save e op
  mkAppM ``Algorithm.act #[← bind (← mkAppM ``Prod.mk #[x,e])]

/-- Supply an observation once to the rest of the mathematical function. -/
def stage (x body op : Expr) (recurse : Expr → MetaM Expr) : MetaM Expr := do
  let producer ← derive x op
  let state ← mkAppM ``Prod #[← inferType x, ← inferType op]
  withLocalDeclD `saved state fun z => do
    let rest ← replace x body op z
    let last ← recurse (← mkLambdaFVars #[z] rest)
    mkAppM ``Algorithm.thenDo #[producer,last]

end MachineKit.Control.Quote.Observation
