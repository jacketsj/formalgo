import Engine.Domain
import MachineKit.QuoteValue
import Lean.LabelAttribute

/-! An input presentation is selected by its source type. Equations for
observing that presentation are registered separately. All rewritten
functions carry a proof that they answer the original mathematical
question on every valid encoding. -/
register_label_attr source_domain
register_label_attr source_observation
register_label_attr source_size
register_label_attr source_canonical
register_label_attr charge_atom

namespace MachineKit.Control.Quote

/-- Keep a producer at its first point of use while transforming the
observations made by a consumer. This binder is definitionally application. -/
def bindValue {A : Type} {B : Sort _} (a : A) (next : A → B) : B := next a

end MachineKit.Control.Quote

namespace MachineKit.Control.Quote.Input
open Lean Meta Engine

private def matchDomain (A : Expr) (name : Name) : MetaM (Option Expr) :=
  withNewMCtxDepth do
    let candidate ← mkConstWithFreshMVarLevels name
    let (params,binders,result) ← forallMetaTelescope (← inferType candidate)
    unless result.isAppOf ``Domain do throwError "{name} must return a Domain"
    unless ← isDefEq result.appFn!.appArg! A do return none
    for param in params, binder in binders do
      if binder.isInstImplicit && !(← param.mvarId!.isAssigned) then
        let some inst ← synthInstance? (← instantiateMVars (← inferType param)) | return none
        param.mvarId!.assign inst
    let d ← instantiateMVars (mkAppN candidate params)
    if d.hasMVar then throwError "cannot infer the presentation {name} for {A}"
    return some d

/-- Product fields can choose their representations independently. -/
partial def domain? (A : Expr) : MetaM (Option Expr) := do
  let mut matches' := #[]
  for name in ← labelled `source_domain do
    if let some d ← matchDomain A name then matches' := matches'.push (name,d)
  if let #[(_,d)] := matches' then return some d
  unless matches'.isEmpty do
    throwError "ambiguous input representations for {A}: {matches'.map Prod.fst}"
  let t ← whnf A
  if t.isAppOf ``Prod then
    let X := t.appFn!.appArg!
    let Y := t.appArg!
    let a ← domain? X
    let b ← domain? Y
    if a.isNone && b.isNone then return none
    let first ← a.getDM (mkAppM ``Domain.id #[X])
    let last ← b.getDM (mkAppM ``Domain.id #[Y])
    return some (← mkAppM ``Domain.prod #[first,last])
  return none

def identities (attributeName : Name) (initial : SimpTheorems := {}) : MetaM SimpTheorems := do
  let mut laws := initial
  for n in [``Domain.list, ``Domain.prod, ``Domain.comp, ``Domain.id] do
    laws ← laws.addDeclToUnfold n
  for n in ← labelled `source_domain do laws ← laws.addDeclToUnfold n
  for n in ← labelled attributeName do laws ← laws.addConst n
  return laws

/-- Open named observations in data positions before substituting the
decoded input. A consumer such as a fold may take the observation itself
as an argument. Keep labels from implementation selection opaque. -/
private partial def revealInput (cache : IO.Ref (Std.HashMap Expr Expr))
    (e : Expr) (stop : List Name) : MetaM Expr := do
  if !e.hasFVar || e.hasLooseBVars || e.isLambda then return e
  let reveal := fun (v : Expr) => do
    if let some t := (← cache.get)[v]? then return t
    let t ← revealInput cache v stop
    cache.modify (·.insert v t)
    return t
  let heads := [``bindValue, ``List.foldl, ``List.map, ``List.range,
    ``List.replicate, ``List.flatten,
    ``List.headD, ``List.tail, ``List.nil, ``List.cons, ``List.append, ``HAppend.hAppend,
    ``GetElem?.getElem?, ``Option.isSome, ``Option.isNone, ``Bool.and, ``Bool.or,
    ``Bool.not, ``Decidable.decide, ``dite,
    ``Option.none, ``Option.some, ``Option.map, ``List.filterMap, ``List.filter, ``List.reverse,
    ``Sum.inl, ``Sum.inr, ``Domain.decode, ``Domain.encode,
    ``Nat.iterate, ``Eq, ``Ne, ``Not, ``LT.lt, ``LE.le, ``And, ``Or]
  let t ← expose e (heads ++ stop ++ primitives)
  if let some (snd,pair) := part? t then
    if pair.isFVar then return t
    return ← mkAppM (if snd then ``Prod.snd else ``Prod.fst) #[← reveal pair]
  if !t.isApp || t.isAppOf ``Domain.encode || t.isAppOf ``Domain.decode then return t
  let iteration := t.isAppOf ``bindValue || t.isAppOf ``Nat.iterate || t.isAppOf ``List.foldl ||
    t.isAppOf ``List.map || t.isAppOf ``List.filterMap || t.isAppOf ``Option.map
  let condition := t.isAppOf ``ite || t.isAppOf ``dite || t.isAppOf ``Decidable.decide
  let mut args := t.getAppArgs
  let info ← getFunInfoNArgs t.getAppFn args.size
  for i in [:args.size] do
    let p := info.paramInfo[i]!
    if p.isInstance || p.isDecInst then continue
    if condition && p.isProp then
      args := args.set! i (← reveal args[i]!)
    else if p.isExplicit && !p.isProp then
      let arg := args[i]!
      -- A captured observation can occur under the binder of a loop
      -- step. Open just the arguments of this combinator, keeping any
      -- registered producer below it available to the plan selector.
      if iteration && arg.hasFVar && (← whnf (← inferType arg)).isForall then
        let b ← forallTelescopeReducing (← inferType arg) fun xs _ =>
          do mkLambdaFVars xs (← reveal (mkAppN arg xs))
        args := args.set! i b
      else
        args := args.set! i (← reveal arg)
  -- An opened predicate may now contain visible input projections.
  -- Use the same syntax in its instance before substituting fields.
  if condition then
    let i := if t.isAppOf ``Decidable.decide then 0 else 1
    if args[i]! != t.getAppArgs[i]! then
      if let some inst ← synthInstance? (mkApp (mkConst ``Decidable) args[i]!) then
        if ← isDefEq inst args[i+1]! then args := args.set! (i+1) inst
  return mkAppN t.getAppFn args

/-- Each view of a caller field is opened once, even if many terms
in a guard use it. Cache entries stay local to this expression. -/
def reveal (e : Expr) (stop : List Name) : MetaM Expr := do
  revealInput (← IO.mkRef {}) e stop

/-- Evaluate public observations through the domain before planning any
traversals. The resulting function is on the represented input type. -/
def observe (d f : Expr) (stop : List Name) : MetaM (Expr × Expr) := do
  let X := (← inferType d).appArg!
  let ctx ← Simp.mkContext {failIfUnchanged := false} #[← identities `source_observation]
  withLocalDeclD `input X fun x => do
    -- Discover observations on the abstract input. Distribute the
    -- decoder once, after repeated references have been identified.
    let A := (← inferType d).appFn!.appArg!
    let decoded ← mkAppM ``Domain.decode #[d,x]
    let body ← withLocalDeclD `original A fun a => do
      let e ← reveal (mkApp f a) stop
      return e.replaceFVar a decoded
    let (r,_) ← simp body ctx
    return (← mkLambdaFVars #[x] r.expr, ← mkLambdaFVars #[x] (← r.getProof))

end MachineKit.Control.Quote.Input
