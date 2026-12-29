import Engine.DomainControl
import Engine.DomainTraversal
import Engine.DomainService
import MachineKit.PackedStep
import MachineKit.ObservedTime
import MachineKit.IndexInputs
import MachineKit.CanonicalTime

/-! Eliminate record boundaries before storage is assigned. A region can
use a named state even if its caller and its returned value are scalars.
The result is an exact representation theorem for the whole region. -/
namespace MachineKit.Control.Quote.Packing
open Lean Meta Engine

private def ops : List Name :=
  [``Kernel.call, ``Kernel.act, ``Kernel.thenDo, ``Kernel.branch, ``Kernel.loop,
   ``Kernel.first, ``Kernel.second, ``Kernel.fold, ``Kernel.scan,
   ``Kernel.serve, ``Kernel.batch, ``Kernel.allocate, ``Kernel.allocateRows, ``Kernel.localArray]

private def traversal (A B : Expr) (isBatch : Bool) (step : Expr) : MetaM Expr := do
  let s ← ofType A.appArg!
  let a ← ofType A.appFn!.appArg!.appArg!
  let b ← ofType B.appFn!.appArg!.appArg!
  if !isBatch && [s,a,b].any (fun x => variant x.domain) then
    let input ← mkAppM ``Domain.prod #[s.domain,a.domain]
    let output ← mkAppM ``Domain.prod #[s.domain,b.domain]
    let (g,h) ← transport input output (← uncurried input step)
    let op := match a.plain,b.plain with
      | true,true => ``Kernel.Recode.scanStateStep
      | false,true => ``Kernel.Recode.scanInputStep
      | true,false => ``Kernel.Recode.scanOutputStep
      | false,false => ``Kernel.Recode.scanStep
    let mut args := #[s.domain]
    if !a.plain then args := args.push a.domain
    if !b.plain then args := args.push b.domain
    return ← mkAppM op (args ++ #[step,g,h])
  let op := match isBatch,a.plain,b.plain with
    | false,true,true => ``Kernel.Recode.viaScanState
    | false,false,true => ``Kernel.Recode.viaScanInput
    | false,true,false => ``Kernel.Recode.viaScanOutput
    | false,false,false => ``Kernel.Recode.viaScan
    | true,true,true => ``Kernel.Recode.viaBatchState
    | true,false,true => ``Kernel.Recode.viaBatchInput
    | true,true,false => ``Kernel.Recode.viaBatchOutput
    | true,false,false => ``Kernel.Recode.viaBatch
  let mut args := #[s.domain]
  if !a.plain then args := args.push a.domain
  if !b.plain then args := args.push b.domain
  mkAppM op (args.push step)

private def keep (p : Expr) (proof : Option Expr) : MetaM Expr := do
  if let some h := proof then return h
  mkAppM ``Kernel.Recode.refl #[p]

private def test (a g : Expr) : MetaM (Array Expr) := do
  let (q,h) ← transport a (← mkAppM ``Domain.id #[mkSort .zero]) g
  let A := (← inferType a).appFn!.appArg!
  let eq ← withLocalDeclD `source A fun x => do
    mkLambdaFVars #[x] (← mkAppM ``iff_of_eq #[mkApp h x])
  return #[g,q,eq]

private def repriced (a time : Expr) : MetaM (Expr × Expr) :=
  canonicalPrice a time

/-- Skip a component that uses no transformed types, including at every
internal cut. This leaves registered implementations of its operations intact. -/
partial def region? (p : Expr) : MetaM (Option Expr) := do
  let t ← expose p ops
  let ty ← whnf (← inferType p)
  let A ← shape ty.appFn!.appArg!
  let B ← shape ty.appArg!
  let a ← ofType A
  let b ← ofType B
  let direct := a.plain && b.plain
  -- Keep the service boundary available to the storage planner. The
  -- observation of a complete conversation commutes with the same
  -- representation that translates its individual requests.
  if t.isAppOf ``Kernel.serve then
    let batch ← mkAppM ``Kernel.batch #[t.appFn!.appArg!]
    let some body ← region? batch | return none
    let state ← ofType (← inferType t.appArg!)
    return some (← mkAppM ``Kernel.Recode.viaServe
      #[state.domain,a.domain,b.domain,t.appArg!,body])
  if t.isAppOf ``Kernel.thenDo || t.isAppOf ``Kernel.branch then
    let left := t.appFn!.appArg!
    let right := t.appArg!
    let l ← region? left
    let r ← region? right
    if direct && l.isNone && r.isNone then return none
    let first ← keep left l
    let last ← keep right r
    if t.isAppOf ``Kernel.thenDo then
      return some (← mkAppM ``Kernel.Recode.thenDo #[first,last])
    if variant a.domain || (← presented a.domain) then
      let args ← test a.domain t.appFn!.appFn!.appArg!
      -- A guard may ignore every field whose representation changed.
      -- It cannot then determine the encoding from the comparison alone.
      return some (← mkAppOptM ``Kernel.Recode.branch
        (#[none,none,none,none,some (← a.forward),some (← b.forward),none,none] ++
          args.map some ++ #[none,none,some first,some last]))
    return some (← mkAppM ``Kernel.Recode.viaBranch
      #[a.domain,b.domain,t.appFn!.appFn!.appArg!,first,last])
  if t.isAppOf ``Kernel.first || t.isAppOf ``Kernel.second then
    let inner ← region? t.appFn!.appArg!
    if direct && inner.isNone then return none
    let held ← ofType t.appArg!
    let op := if t.isAppOf ``Kernel.first then ``Kernel.Recode.first else ``Kernel.Recode.second
    return some (← mkAppM op #[← keep t.appFn!.appArg! inner,← held.forward])
  if t.isAppOf ``Kernel.loop || t.isAppOf ``Kernel.localArray || t.isAppOf ``Kernel.batch then
    let inner ← region? t.appArg!
    if direct && inner.isNone then return none
    let body ← keep t.appArg! inner
    if t.isAppOf ``Kernel.loop then
      if variant a.domain || (← presented a.domain) then
        let args ← test a.domain t.appFn!.appArg!
        return some (← mkAppOptM ``Kernel.Recode.loop
          (#[none,none,some (← a.forward),none,none] ++ args.map some ++ #[some body]))
      return some (← mkAppM ``Kernel.Recode.viaLoop #[a.domain,t.appFn!.appArg!,body])
    if t.isAppOf ``Kernel.batch then return some (← traversal A B true body)
    return some (← mkAppM ``Kernel.Recode.viaLocal
      #[a.domain,b.domain,t.appFn!.appFn!.appArg!,t.appFn!.appArg!,body])
  if direct then return none
  if t.isAppOf ``Kernel.call then
    let f := t.appFn!.appArg!
    let (g,same) ← transport a.domain b.domain f
    let (price,agree) ← repriced a.domain t.appArg!
    return some (← mkAppM ``Kernel.Recode.call
      #[a.domain,b.domain,f,t.appArg!,g,price,same,agree])
  if t.isAppOf ``Kernel.act then
    if variant a.domain || variant b.domain || (← presented a.domain) ||
        (← presented b.domain) then
      let (g,h) ← transport a.domain b.domain t.appArg!
      return some (← mkAppM ``Kernel.Recode.action #[← a.forward,← b.forward,t.appArg!,g,h])
    return some (← mkAppM ``Kernel.Recode.viaAct #[a.domain,b.domain,t.appArg!])
  if t.isAppOf ``Kernel.fold then
    let s ← ofType A.appArg!
    let item ← ofType A.appFn!.appArg!.appArg!
    if variant s.domain || variant item.domain then
      let input ← mkAppM ``Domain.prod #[s.domain,item.domain]
      let (g,h) ← transport input s.domain (← uncurried input t.appArg!)
      if item.plain then
        return some (← mkAppM ``Kernel.Recode.foldStateStep #[s.domain,t.appArg!,g,h])
      return some (← mkAppM ``Kernel.Recode.foldStep #[s.domain,item.domain,t.appArg!,g,h])
    if item.plain then
      return some (← mkAppM ``Kernel.Recode.viaFoldState #[s.domain,t.appArg!])
    return some (← mkAppM ``Kernel.Recode.viaFold #[s.domain,item.domain,t.appArg!])
  if t.isAppOf ``Kernel.scan then return some (← traversal A B false t.appArg!)
  if t.isAppOf ``Kernel.allocate then
    return some (← mkAppM ``Kernel.Recode.viaAllocate
      #[a.domain,t.appFn!.appArg!,t.appArg!])
  if t.isAppOf ``Kernel.allocateRows then
    let row ← ofType t.appFn!.appFn!.appArg!
    if !row.plain then
      let Y := (← inferType row.domain).appArg!
      let base ← mkAppOptM ``Inhabited.default #[some Y,none]
      let initial ← mkAppOptM ``Inhabited.default
        #[some t.appFn!.appFn!.appArg!,some t.appFn!.appArg!]
      let encoded ← mkAppM ``Domain.encode #[row.domain,initial]
      unless ← withTransparency .all (isDefEq encoded base) do
        throwError "the default value of {← inferType initial} needs explicit initialization"
      let eq ← mkExpectedTypeHint (← mkEqRefl base) (← mkEq encoded base)
      return some (← mkAppM ``Kernel.Recode.viaAllocatePacked
        #[a.domain,row.domain,t.appArg!,eq])
    return some (← mkAppM ``Kernel.Recode.viaAllocateRows
      #[a.domain,t.appFn!.appFn!.appArg!,t.appArg!])
  throwError "no record representation law for {p}"

private theorem retarget {A B X Y : Type} {a : A → X} {b : B → Y}
    {p : Kernel A B} {q r : Kernel X Y} (h : Kernel.Recode a b p q) (eq : q = r) :
    Kernel.Recode a b p r := eq ▸ h

/-- A re-encoding of the same list does not traverse it. Normalize the
two directions of the representation together, keeping only equations
that commute with element operations. No client simp rules are used. -/
private def cancel (proof : Expr) : MetaM Expr := do
  let target := (← inferType proof).appArg!
  let mut laws : SimpTheorems := {}
  for n in [``Domain.list, ``Domain.id, ``Domain.prod, ``Domain.comp] do
    laws ← laws.addDeclToUnfold n
  for n in [``List.map_map, ``List.map_id, ``List.map_id', ``Function.comp_def,
            ``Prod.mk.eta, ``List.map_set, ``List.length_map,
            ``List.getElem?_map, ``Option.getD_map] do
    laws ← laws.addConst n
  let ctx ← Simp.mkContext {failIfUnchanged := false} #[laws]
  let (result,_) ← simp target ctx
  if result.expr == target then return proof
  mkAppM ``retarget #[proof,← result.getProof]

/-- A compiler continuation receives a proof on the represented state.
Public data are recovered using the same domains in the certificate. -/
def lower? (p proof time : Expr) (on : Bool) (next : Expr → MetaM Expr) :
    MetaM (Option Expr) := do
  let some packed ← region? p | return none
  let h ← cancel packed
  let ty ← whnf (← inferType p)
  let a ← ofType ty.appFn!.appArg!
  let b ← ofType ty.appArg!
  if a.plain && b.plain then
    let op := if on then ``Kernel.Recode.insideOn else ``Kernel.Recode.inside
    return some (← next (← mkAppM op #[h,proof]))
  if (← presented a.domain) || variant a.domain then
    let (price,agree) ← repriced a.domain time
    let op := if on then ``Kernel.Recode.observedOn else ``Kernel.Recode.observed
    let cert ← next (← mkAppM op #[a.domain,b.domain,h,proof,price,agree])
    if on then
      let original := (← inferType proof).appFn!.appFn!.appArg!
      return some (← mkAppM ``Portable.Certificate.observedTimeOn
        #[original,a.domain,b.domain,time,price,agree,cert])
    return some (← mkAppM ``Portable.Certificate.observedTime
      #[a.domain,b.domain,time,price,agree,cert])
  let op := if on then ``Kernel.Recode.representOn else ``Kernel.Recode.represent
  let adapted ← mkAppM op #[a.domain,b.domain,h,proof]
  let ty ← inferType proof
  let cert ← next adapted
  if on then
    let original := ty.appFn!.appFn!.appArg!
    return some (← mkAppM ``Portable.Certificate.representedTimeOn
      #[original,a.domain,b.domain,time,cert])
  return some (← mkAppM ``Portable.Certificate.representedTime
    #[a.domain,b.domain,time,cert])

end MachineKit.Control.Quote.Packing
