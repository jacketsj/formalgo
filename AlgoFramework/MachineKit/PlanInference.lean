import Engine.ConditionalCost
import MachineKit.TailIteration
import Engine.IterationDomain
import MachineKit.FiniteIteration
import MachineKit.PackedStep
import MachineKit.PrefixTraversal
import Engine.IterationPlan
import Engine.MapCalls
import Engine.RectanglePlan
import Engine.ScanCalls
import MachineKit.ReservePlan
import MachineKit.IndexInputs
import MachineKit.InputSubstitution
import MachineKit.AllocationRules
import MachineKit.Capture
import MachineKit.Destination
import MachineKit.Observation

/-! Infer deterministic plans for ordinary expressions. Both direct
function proofs and subroutine calls use the same implementation rules. -/
namespace MachineKit.Control.Quote
open Lean Meta Engine

def functionTypes (f : Expr) : MetaM (Expr × Expr) := do
  let t ← whnf (← inferType f)
  unless t.isForall && !t.bindingBody!.hasLooseBVars do
    throwError "expected a function between two fixed types, found {t}"
  return (t.bindingDomain!, t.bindingBody!)

private def pair (x y : Expr) : MetaM Expr := mkAppM ``Prod.mk #[x,y]

private def prepare (op x input : Expr) : MetaM Expr := do
  if input == x then return op
  mkAppM ``Algorithm.prepare #[op,← mkLambdaFVars #[x] input]

def planHeads (rules : List Plans.Rule) : List Name :=
  rules.map Plans.Rule.head ++
  [``bindValue, ``Decidable.decide, ``List.foldl, ``List.map, ``List.range,
   ``Function.comp, ``Finset.sum, ``Nat.iterate, ``Kernel.scanResult, ``IndexView.items,
   ``Rectangle.tabulate, ``Rectangle.replace, ``Coordinates.materialize,
   ``Rectangle.materialize, ``Signed.pos, ``Signed.neg]

/-- Find an entire traversal inside a larger expression such as a
projection, comparison, tuple, or final arithmetic formula. Stop at a
binder because its variables belong to a different call. -/
private partial def subcall? (rules : List Plans.Rule) (x term : Expr) : MetaM (Option Expr) := do
  if term.hasLooseBVars || !term.containsFVar x.fvarId! || term == x then return none
  let view ← expose term (planHeads rules ++ primitives)
  if !(Plans.eligible rules view).isEmpty then return some term
  -- The witness for a decision depends on the predicate. Stage the
  -- data in that predicate once and let abstractResult reindex the
  -- witness. Unfolding decide would expose a dependent recursor here.
  if view.isAppOfArity ``Decidable.decide 2 then
    return ← subcall? rules x view.appFn!.appArg!
  if view.isAppOfArity ``bindValue 4 || view.isAppOfArity ``List.foldl 5 ||
      view.isAppOfArity ``List.map 4 ||
      view.isAppOfArity ``Kernel.scanResult 6 || view.isAppOfArity ``Nat.iterate 4 ||
      view.isAppOfArity ``Rectangle.tabulate 4 then
    return some term
  -- A named product can initialize several independent fields with
  -- traversals. Plan the constructor as a unit so substitution still
  -- refers to the exact expression in the caller.
  if view.isAppOf ``Prod.mk && !term.isAppOf ``Prod.mk then
    for field in #[view.appFn!.appArg!,view.appArg!] do
      if (← subcall? rules x field).isSome then return some term
  -- A priced operation inside a branch must run only when that branch
  -- is selected. Let the consumer receive the whole conditional result.
  if view.isAppOfArity ``ite 5 then
    let args := view.getAppArgs
    for arg in #[args[1]!,args[3]!,args[4]!] do
      if (← subcall? rules x arg).isSome then return some term
    return none
  if let .proj _ _ v := term then return ← subcall? rules x v
  for arg in term.getAppArgs do
    if let some v ← subcall? rules x arg then return some v
  return none

/-- Replace a staged result in the whole consumer, including the
decision procedures used by dependent conditionals. A projection or
an alias may have been reduced in the proposition but not in its
instance. Check the round trip after every such repair. -/
private def abstractResult (body op y : Expr) : MetaM Expr := do
  let rest := body.replace fun e => if e == op then some y else none
  let adjusted ← Meta.transform rest (pre := fun e =>
    if e.containsFVar y.fvarId! then pure .continue else pure (.done e))
    (post := fun t => do
      let i := if t.isAppOfArity ``Decidable.decide 2 then 0 else 1
      if i == 1 && !t.isAppOfArity ``ite 5 && !t.isAppOfArity ``dite 5 then
        return .continue
      let args := t.getAppArgs
      let p := args[i]!
      unless p.containsFVar y.fvarId! do return .continue
      let goal := mkApp (mkConst ``Decidable) p
      if ← isDefEq (← inferType args[i+1]!) goal then return .continue
      let dec ← synthInstance goal
      return .done (mkAppN t.getAppFn (args.set! (i+1) dec)))
  if adjusted != rest then
    unless ← isDefEq (adjusted.replaceFVar y op) body do
      throwError "the consumer of {op} changed during abstraction"
  return adjusted

private def unfoldPacking (t : Expr) : MetaM Expr := do
  let mut laws : SimpTheorems := {}
  for name in [``Domain.prod, ``Domain.comp, ``Domain.id, ``Domain.conjugate] do
    laws ← laws.addDeclToUnfold name
  let ctx ← Simp.mkContext {failIfUnchanged := false} #[laws]
  return (← dsimp t ctx).1

private def throughIteration? (x body op : Expr) (recurse : Expr → MetaM Expr) :
    MetaM (Option Expr) := do
  let t ← expose op ([``Nat.iterate, ``List.foldl, ``List.map, ``List.range,
    ``Kernel.scanResult, ``Rectangle.tabulate, ``List.replicate] ++ primitives)
  unless t.isAppOfArity ``Nat.iterate 4 do return none
  if let some outer ← Families.indexed? x body op t then
    let fn := (← whnf (← inferType outer)).bindingDomain!.appArg!
    let result := mkApp outer (← recurse fn)
    check result
    return some result
  let d ← Packing.ofType (← inferType op)
  -- A list representation is already handled by the local update pass.
  -- Conjugating the whole transition would map the encoding over every
  -- entry on every tick, including entries the transition never reads.
  if d.plain || (d.domain.find? (·.isConstOf ``Domain.list)).isSome then return none
  let part := fun e => mkLambdaFVars #[x] e
  let use ← withLocalDeclD `state (← inferType op) fun y => do
    mkLambdaFVars #[x,y] (← abstractResult body op y)
  if Packing.variant d.domain then
    let idX ← mkAppM ``Domain.id #[← inferType x]
    let idY ← mkAppM ``Domain.id #[← inferType body]
    let input ← mkAppM ``Domain.prod #[idX,d.domain]
    let step ← part t.appFn!.appFn!.appArg!
    let seed ← part t.appArg!
    let (start,first) ← Packing.transport idX d.domain seed
    let (move,next) ← Packing.transport input d.domain (← Packing.uncurried input step)
    let (read,last) ← Packing.transport input idY (← Packing.uncurried input use)
    let proof ← mkAppM ``Domain.iterateEncoded #[d.domain,step,seed,← part t.appFn!.appArg!,use,
        start,move,read,first,next,last]
    let fn := (← whnf (← inferType proof)).bindingDomain!.appArg!
    let result := mkApp proof (← recurse (← Core.betaReduce fn))
    check result
    return some result
  let plan ← mkAppM ``Domain.iteratePlan #[d.domain, ← part t.appFn!.appFn!.appArg!,
    ← part t.appArg!, ← part t.appFn!.appArg!, use]
  let fn := (← whnf (← inferType plan)).bindingDomain!.appArg!
  -- Remove administrative projections before discovering calls. Otherwise
  -- every field projection syntactically contains every initializer.
  let plain ← unfoldPacking fn
  let result := mkApp plan (← recurse plain)
  check result
  return some result

private def continuation (x body op : Expr) (recurse : Expr → MetaM Expr) : MetaM Expr := do
  if let some plan ← throughIteration? x body op recurse then return plan
  withLocalDeclD `value (← inferType op) fun y => do
    let rest ← abstractResult body op y
    let finish ← mkLambdaFVars #[y] rest
    if !rest.containsFVar x.fvarId! then
      let run ← recurse (← mkLambdaFVars #[x] op)
      return ← mkAppM ``Algorithm.thenDo #[run,← recurse finish]
    -- The consumer also depends on the caller. Carry its free fields
    -- beside the producer, without capturing the producer's whole input.
    -- Look through named constructors before capturing the caller.
    -- A new table may only need the length of an existing one.
    let producer ← expose op ([``Prod.mk, ``List.set, ``List.replicate, ``List.foldl,
      ``List.map, ``Nat.iterate] ++ primitives)
    let (start,a) ← capture x (if producer.isAppOf ``Prod.mk then producer else op)
    let (consume,b) ← capture x finish
    let hold ← mkAppM ``Algorithm.first #[← recurse start,← inferType b]
    let run ← prepare hold x (← pair a b)
    let F := (← inferType run).appArg!
    let (_,B) ← functionTypes F
    withLocalDeclD `both B fun z => do
      let result := mkApp2 consume (← mkAppM ``Prod.snd #[z]) (← mkAppM ``Prod.fst #[z])
      let last ← recurse (← mkLambdaFVars #[z] result)
      mkAppM ``Algorithm.thenDo #[run,last]

-- A branch or loop body may create and discard its own temporary
-- sequences. Plan them while the price of one invocation is in scope.
private def arrangeLocal (a : Expr) : MetaM Expr := do
  if a.isAppOf ``Algorithm.act then return a
  return (← observing? (Buffers.prepareCall a true)).getD a

/-- The outer plan's type describes the entire mathematical function for
one invocation. Obtain an independent implementation of that function.
For a simple action, retain the cheaper primitive traversal. -/
private def nested? (outer : Expr) (recurse : Expr → MetaM Expr) : MetaM (Option Expr) := do
  let arg := (← whnf (← inferType outer)).bindingDomain!
  unless arg.isAppOf ``Algorithm do throwError "expected a body plan, found {arg}"
  let inner ← recurse arg.appArg!
  if inner.isAppOf ``Algorithm.act then return none
  let result := mkApp outer (← arrangeLocal inner)
  check result
  return some result

/-- Package a nested body with only the context it actually reads.
The accumulator is separate from this context. Keeping the entire
caller here could turn each destructive update into a copy. -/
private def loopPlan? (kind : Name) (x domain seed update : Expr)
    (recurse : Expr → MetaM Expr) : MetaM (Option Expr) := do
  let (step,env) ← if update.containsFVar x.fvarId! then capture x update
    else pure (Lean.mkLambda `unit .default (mkConst ``Nat) update, mkNatLit 0)
  let some outer ← observing? (mkAppM kind #[step]) | return none
  let some body ← nested? outer recurse | return none
  return some (← prepare body x (← pair (← pair domain env) seed))

/-- A guard may be a named mathematical predicate. Expose its logical
connectives so that a call in an operand can be staged, even when the
indexing operation was hidden inside the definition. -/
private partial def exposeTest (p : Expr) : MetaM Expr := do
  let t ← expose p [``LT.lt, ``Nat.lt, ``LE.le, ``Nat.le, ``Eq, ``Ne, ``And, ``Or, ``Not]
  if t.isAppOfArity ``Not 1 then
    return mkApp t.appFn! (← exposeTest t.appArg!)
  if t.isAppOfArity ``And 2 || t.isAppOfArity ``Or 2 then
    return mkApp2 t.appFn!.appFn! (← exposeTest t.appFn!.appArg!) (← exposeTest t.appArg!)
  return t

-- Cross any number of named record projections. Retain the innermost
-- producer as a single term so repeated consumers share it.
private partial def pathToIteration? (t : Expr) (heads : List Name) : MetaM (Option Expr) := do
  let exposed ← expose t heads
  if exposed.isAppOf ``Nat.iterate then return some t
  let some (_,field) := part? exposed | return none
  let some inner ← pathToIteration? field heads | return none
  return some (exposed.replace fun e => if e == field then some inner else none)

-- A named accessor may hide the projection from an iteration, for
-- example when passing the same vector to two different consumers.
-- Reveal only projections along a path to the producer. Other named
-- functions retain their public names and implementation rules.
private partial def revealResult (x t : Expr) (heads : List Name) : MetaM Expr := do
  unless t.isApp && t.containsFVar x.fvarId! do return t
  if t.isAppOf ``Nat.iterate || t.isAppOf ``ite then return t
  if (part? t).isSome then return (← pathToIteration? t heads).getD t
  if let some c := t.getAppFn.constName? then
    if !heads.contains c then
      let A ← whnf (← inferType t)
      if A.isForall || A.isAppOf ``Prod || A.isAppOf ``List then
        if let some p ← pathToIteration? t heads then return p
  let args ← t.getAppArgs.mapM fun a => revealResult x a heads
  return mkAppN t.getAppFn args

/-- Keep the environment and a conditional result together. Staging
the conditional separately would force its producer and consumer to
own the same fields twice. Evaluating only the selected continuation
retains the original lazy branch semantics. -/
private theorem branchAcross {A B : Type} (k : A → B) (p : Prop)
    [Decidable p] (a b : A) : (if p then k a else k b) = k (if p then a else b) := by
  split <;> rfl

private def branchPlan? (x body op : Expr) (recurse : Expr → MetaM Expr) :
    MetaM (Option Expr) := do
  let choice ← expose op (``ite :: primitives)
  unless choice.isAppOfArity ``ite 5 do return none
  let args := choice.getAppArgs
  let k ← withLocalDeclD `branch (← inferType op) fun y => do
    mkLambdaFVars #[y] (← abstractResult body op y)
  let eq ← mkAppOptM ``branchAcross
    #[none,none,some k,some args[1]!,some args[2]!,some args[3]!,some args[4]!]
  let branch := (← inferType eq).appFn!.appArg!
  let result ← recurse (← mkLambdaFVars #[x] branch)
  return some (← mkAppM ``Algorithm.congr #[result,← mkLambdaFVars #[x] eq])

-- A completed value inside a product is an input to the consumer.
-- Process it before destination selection can expose the consumer's
-- map or fold. Never search through an unapplied function or branch.
private partial def sharedField? (t : Expr) : Option Expr := do
  let t := t.consumeMData.headBeta
  if t.isAppOfArity ``bindValue 4 then return t
  if t.isAppOfArity ``Prod.mk 4 then
    return ← sharedField? t.appFn!.appArg! <|> sharedField? t.appArg!
  none

/-- Infer a compositional plan for a mathematical expression. Unknown
leaves are submitted to the checked constant-work expression compiler.
A leaf receives no assumed unit-cost implementation. -/
private partial def planWith (rules : List Plans.Rule) (f : Expr) : MetaM Expr := do
  let recurse := planWith rules
  let (A,_) ← functionTypes f
  withLocalDeclD `input A fun x => do
    let arg := mkApp f x
    let body ← if f.isAppOf ``Domain.conjugate then unfoldPacking arg else pure arg
    if let some h ← TailIteration.translate? body (planHeads rules ++ primitives) then
      let program ← mkLambdaFVars #[x] (← inferType h).appArg!
      let eq ← mkLambdaFVars #[x] (← mkEqSymm h)
      return ← mkAppM ``Algorithm.congr #[← recurse program,eq]
    let t ← expose body (planHeads rules ++ primitives)
    let chain := fun op xs => do
      if xs == x then return op
      let earlier ← recurse (← mkLambdaFVars #[x] xs)
      mkAppM ``Algorithm.thenDo #[earlier, op]
    if let some captured ← resultUsing? x t then
      return (← observing? (Buffers.prepareCall captured)).getD captured
    if let some (a, whole) ← Plans.select? rules x t then
      let ready := (← observing? (Buffers.prepareCall a)).getD a
      if whole then return ready
      return ← chain ready t.appArg!
    if t.isAppOfArity ``bindValue 4 then
      let op := t.appFn!.appArg!
      let rest := (mkApp t.appArg! op).headBeta
      if ← Observation.canRetain op then
        if let some shared ← observing? (Observation.stage x rest op recurse) then return shared
      return ← continuation x rest op recurse
    -- One projected result can hide the same common producer as a
    -- product of observations. Recover it before planning the view.
    let observed := t.isAppOf ``Prod.mk || t.isAppOf ``Coordinates.materialize ||
      t.isAppOf ``Rectangle.materialize || t.isAppOf ``Signed.pos || t.isAppOf ``Signed.neg
    let t ← if observed then revealResult x t (planHeads rules ++ primitives) else pure t
    if t.isAppOf ``Prod.mk then
      if let some op := sharedField? t then return ← continuation x t op recurse
    let t ← if t.isAppOf ``Prod.mk then Destination.exposeFields t else pure t
    let t ← Plans.exposeCosts rules (planHeads rules ++ primitives) x t
    -- A later stage can inspect several fields of a completed
    -- iteration. Bind the producer once, before staging observations
    -- of its result.
    if t.isAppOf ``Prod.mk then
      if let some op ← subcall? rules x t then
        if op != t && (← whnf (← inferType op)).isAppOf ``Prod then
          if let some branch ← branchPlan? x t op recurse then return branch
          return ← continuation x t op recurse
    -- Inspect a result and its subexpressions before entering any
    -- new index binder. Reused scalar reductions are computed once.
    if t.isAppOf ``Prod.mk || t.isAppOf ``List.map || t.isAppOf ``List.set then
      if let some shared ← observing? (do
        let some op ← Observation.find? x t | failure
        let result ← Observation.stage x t op recurse
        check result
        return result) then return shared
    if let some a ← Families.snapshot? x t recurse then return a
    if let some a ← Destination.plan? f x t recurse then return a
    if let some a ← Destination.extend? x t recurse then return a
    if t.isAppOfArity ``ite 5 then
      let args := t.getAppArgs
      if let some op ← subcall? rules x args[1]! then return ← continuation x t op recurse
      -- Exposing an alias can also expose a call in its decision procedure.
      -- Reconstruct it with the exposed predicate so both refer to one value.
      if let some staged ← observing? (do
          let test ← exposeTest args[1]!
          if test == args[1]! then failure
          let some op ← subcall? rules x test | failure
          let branch ← mkAppM ``ite #[test,args[3]!,args[4]!]
          continuation x branch op recurse) then
        return staged
      let left ← recurse (← mkLambdaFVars #[x] args[3]!)
      let right ← recurse (← mkLambdaFVars #[x] args[4]!)
      if !(left.isAppOf ``Algorithm.act && right.isAppOf ``Algorithm.act) then
        let test ← mkLambdaFVars #[x] args[1]!
        let dec ← mkLambdaFVars #[x] args[2]!
        return ← mkAppOptM ``Algorithm.choose
          #[none,none,none,none,some test,some dec,
            some (← arrangeLocal left),some (← arrangeLocal right)]
      return ← mkAppM ``Algorithm.act #[f]
    if t.isAppOf ``List.foldl then
      let update := t.appFn!.appFn!.appArg!
      -- A scalar reduction over fixed fields belongs outside the loop.
      -- Moving only expressions free of the loop binder preserves state.
      if let some op ← Observation.find? x update then
        if let some z ← observing? (Observation.stage x t op recurse) then return z
      let seed := t.appFn!.appArg!
      let xs := t.appArg!
      let range ← expose xs (planHeads rules)
      -- Consume a producer before allocating the consumer's accumulator.
      -- Otherwise two local initializers with the same expression could
      -- be shared even though both clients modify them independently.
      unless range.isAppOf ``List.range || range.isAppOf ``IndexView.items do
        if let some op ← subcall? rules x xs then return ← continuation x t op recurse
      if let some op ← subcall? rules x seed then
        -- Build a product of initial values as one computation. Two
        -- equal initializers in different positions may subsequently
        -- evolve independently. Sharing is valid for the inputs.
        if seed.isAppOf ``Prod.mk then return ← continuation x t seed recurse
        return ← continuation x t op recurse
      if range.isAppOf ``IndexView.items then
        let v := range.appFn!.appArg!
        -- Capture only the data used by the observation and the reducer.
        -- The accumulator can itself be a linear resource in the caller.
        let obs ← pair range.appArg! update
        if obs.containsFVar x.fvarId! && !v.containsFVar x.fvarId! then
          let (closed,env) ← capture x obs
          return ← withLocalDeclD `env (← inferType env) fun z => do
            let input ← mkLambdaFVars #[z] (← mkAppM ``Prod.fst #[mkApp closed z])
            let step ← mkLambdaFVars #[z] (← mkAppM ``Prod.snd #[mkApp closed z])
            let view ← mkAppM ``IndexView.precompose #[v,input]
            let op ← mkAppM ``IndexView.foldWith #[view,step]
            prepare op x (← pair env seed)
        let input ← mkLambdaFVars #[x] range.appArg!
        let view ← mkAppM ``IndexView.precompose #[v,input]
        let op ← mkAppM ``IndexView.foldWith #[view,← mkLambdaFVars #[x] update]
        return ← prepare op x (← pair x seed)
      if range.isAppOf ``List.range then
        -- An indexed sum applies a supplied function under the range
        -- binder. Expose its body before finding calls that use the index.
        -- Otherwise only the argument of a beta redex gets inspected and
        -- a nested reduction can be mistaken for a scalar operation.
        let update ← Core.betaReduce update
        if let some plan ← loopPlan? ``Algorithm.rangeWith x range.appArg! seed update recurse then
          return plan
        if update.containsFVar x.fvarId! then
          let (step,env) ← capture x update
          let op ← mkAppM ``Algorithm.rangeFoldWith #[step]
          return ← prepare op x (← pair range.appArg! (← pair env seed))
        let op ← mkAppM ``Algorithm.rangeFold #[update]
        return ← prepare op x (← pair range.appArg! seed)
      if let some plan ← loopPlan? ``Algorithm.traverseWith x xs seed update recurse then
        return plan
      if update.containsFVar x.fvarId! then
        let (step,env) ← capture x update
        let op ← mkAppM ``Algorithm.foldWith #[step]
        return ← prepare op x (← pair xs (← pair env seed))
      if !seed.containsFVar x.fvarId! then
        return ← chain (← mkAppM ``Algorithm.fold #[update,seed]) xs
      return ← prepare (← mkAppM ``Algorithm.foldFrom #[update]) x (← pair xs seed)
    if t.isAppOf ``Rectangle.tabulate then
      -- All three expressions may close over the input. The cell operation
      -- is itself a client of the ordinary subroutine planner.
      let dims := t.appFn!
      let args ← #[dims.appFn!.appArg!, dims.appArg!, t.appArg!].mapM
        (fun e => mkLambdaFVars #[x] e)
      let outer ← mkAppM ``Algorithm.rectangle args
      if let some inner ← nested? outer recurse then return inner
      return ← mkAppM ``Algorithm.rectangleAction args
    if t.isAppOf ``List.map then
      let update := t.appFn!.appArg!
      let xs := t.appArg!
      let range ← expose xs (planHeads rules)
      if range.isAppOf ``List.range then
        let args := #[← mkLambdaFVars #[x] range.appArg!,← mkLambdaFVars #[x] update]
        if let some outer ← observing? (mkAppM ``Algorithm.tabulate args) then
          if let some inner ← nested? outer recurse then return inner
          return ← mkAppM ``Algorithm.tabulateAction args
      if let some op ← subcall? rules x xs then return ← continuation x t op recurse
      if update.containsFVar x.fvarId! then
        let (step,env) ← capture x update
        let outer ← mkAppM ``Algorithm.mapCaptured #[step]
        let op ← (← nested? outer recurse).getDM (mkAppM ``Algorithm.mapWith #[step])
        return ← prepare op x (← pair xs env)
      let outer ← mkAppM ``Algorithm.mapItems #[update]
      let op ← (← nested? outer recurse).getDM (mkAppM ``Algorithm.listMap #[update])
      return ← chain op xs
    if t.isAppOf ``Kernel.scanResult then
      let update := t.appFn!.appFn!.appArg!
      let xs := t.appFn!.appArg!
      for arg in #[xs,t.appArg!] do
        if let some op ← subcall? rules x arg then return ← continuation x t op recurse
      let (closed,env) ← if update.containsFVar x.fvarId! then capture x update
        else pure (Lean.mkLambda `unit .default (mkConst ``Nat) update, mkNatLit 0)
      if let some outer ← observing? (mkAppM ``Algorithm.scanCaptured #[closed]) then
        if let some op ← nested? outer recurse then
          return ← prepare op x (← pair xs (← pair env t.appArg!))
      if update.containsFVar x.fvarId! then
        let (step,env) ← capture x update
        let op ← mkAppM ``Algorithm.scanWith #[step]
        return ← prepare op x (← pair xs (← pair env t.appArg!))
      return ← prepare (← mkAppM ``Algorithm.scan #[update]) x (← pair xs t.appArg!)
    if t.isAppOf ``Nat.iterate then
      -- Allocate individual fields of a named tuple as if the caller
      -- had written the constructor in the loop expression.
      let seed ← expose t.appArg!
        ([``Prod.mk, ``List.foldl, ``Nat.iterate, ``List.map] ++ primitives)
      let t := if seed.isAppOf ``Prod.mk then mkApp t.appFn! seed else t
      let update := t.appFn!.appFn!.appArg!
      let n := t.appFn!.appArg!
      -- An autonomous step consumes the whole initialized state. Build it
      -- as one product so its fields may share read-only input data.
      if !update.containsFVar x.fvarId! && (← subcall? rules x t.appArg!).isSome then
        let start ← recurse (← mkLambdaFVars #[x] (← pair n t.appArg!))
        let next ← mkAppM ``Algorithm.repeatCalls #[update,← arrangeLocal (← recurse update)]
        return ← mkAppM ``Algorithm.thenDo #[start,next]
      for a in #[n, t.appArg!] do
        if let some op ← subcall? rules x a then return ← continuation x t op recurse
      if !update.containsFVar x.fvarId! then
        let inner ← recurse update
        if !inner.isAppOf ``Algorithm.act then
          let plan ← mkAppM ``Algorithm.repeatCalls #[update,← arrangeLocal inner]
          return ← prepare plan x (← pair n t.appArg!)
      if let some plan ← loopPlan? ``Algorithm.repeatWith x n t.appArg! update recurse then
        return plan
      if update.containsFVar x.fvarId! then
        let (step,env) ← capture x update
        let op ← mkAppM ``Algorithm.iterateWith #[step]
        return ← prepare op x (← pair n (← pair env t.appArg!))
      return ← prepare (← mkAppM ``Algorithm.iterate #[update]) x (← pair n t.appArg!)
    if t.isAppOf ``Function.comp && t.appArg! == x then
      return ← mkAppM ``Algorithm.thenDo
        #[← recurse t.appFn!.appArg!, ← recurse t.appFn!.appFn!.appArg!]
    if let some op ← subcall? rules x t then
      if op != t then return ← continuation x t op recurse
    mkAppM ``Algorithm.act #[(← Destination.reset? x t).getD f]

/-- Select the available implementation rules at this build site. -/
def plan (f : Expr) : MetaM Expr := do planWith (← Plans.rules) f

end MachineKit.Control.Quote
