import Engine.Promise
import MachineKit.QuoteOrder
import MachineKit.Packing

/-! A closed input code must return an input on every stream. A proof
about a promise can use any inhabitant for that unused decoder case.
Try a declared inhabitant first, then check simple structural defaults
against the definition of the promise. Never assume that it is inhabited. -/
namespace MachineKit.Control.Quote
open Lean Meta Engine

private theorem sameFallback {A : Type} (a : A) (i : Nat) :
    ([a][i]?).getD a = a := by cases i <;> simp

private partial def defaults (t : Expr) : MetaM (Array Expr) := do
  let u ← whnf t
  if u.isAppOf ``Prod then
    let left ← defaults u.appFn!.appArg!
    let right ← defaults u.appArg!
    let mut out := #[]
    for a in left do
      for b in right do
        out := out.push (← mkAppM ``Prod.mk #[a,b])
        if out.size == 16 then return out
    return out
  if u.isAppOf ``List then
    let A := u.appArg!
    let nil ← mkListLit A []
    if let some d ← (observing? <| mkAppOptM ``default #[some A, none]) then
      return #[nil, ← mkListLit A [← whnf d]]
    return #[nil]
  if u.isConstOf ``Nat then return #[mkNatLit 0, mkNatLit 1]
  -- Named data records transport the same candidates as their fields.
  -- The promise is still checked against the original source value.
  if let some n := u.getAppFn.constName? then
    if isStructure (← getEnv) n then
      if let some (fields,d) ← observing? (Packing.splitRecord u n) then
        let values ← defaults fields
        return ← values.mapM fun v => do whnf (← mkAppM ``Domain.decode #[d,v])
  if let some d ← (observing? <| mkAppOptM ``default #[some u, none]) then return #[d]
  return #[]

/-- Unfold the mathematical definitions reachable from the promise.
Keep the ambient arithmetic, list primitives and library instances at
their normal simplification interface. -/
private def promiseContext (valid : Expr) : MetaM Simp.Context := do
  let env ← getEnv
  let mut laws ← (← getSimpTheorems).addConst ``sameFallback
  let mut work := valid.getUsedConstants
  let mut seen : NameSet := {}
  let mut count := 0
  while let some n := work.back? do
    work := work.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some i := env.getModuleIdxFor? n then
      let root := env.header.moduleNames[i.toNat]!.getRoot
      if [`Init, `Lean, `Std, `Mathlib, `Batteries, `Qq].contains root then continue
    let some (.defnInfo d) := env.find? n | continue
    if (env.getProjectionFnInfo? n).isSome then continue
    laws ← laws.addDeclToUnfold n
    work := work ++ d.value.getUsedConstants
    count := count + 1
    if count ≥ 40 then break
  Simp.mkContext {failIfUnchanged := false} #[laws] (← getSimpCongrTheorems)

/-- Supply proof-only data for the domain, preserving the original
representation and public running time. -/
def closePromise (proof : Expr) : MetaM Expr := do
  let type ← inferType proof
  unless type.isAppOf ``Kernel.RunsFor do return proof
  let h ← mkAppM ``Kernel.RunsFor.onDomain #[proof]
  let ih ← inferType h
  if let some inst ← synthInstance? ih.bindingDomain! then return mkApp h inst
  let valid := type.appFn!.appFn!.appArg!
  let A := (← whnf (← inferType valid)).bindingDomain!
  let ctx ← promiseContext valid
  for x in ← defaults A do
    let (r,_) ← simp (mkApp valid x) ctx
    unless r.expr.isConstOf ``True do continue
    let hx ← mkAppM ``of_eq_true #[← r.getProof]
    let sample ← mkAppOptM ``Subtype.mk #[some A,some valid,some x,some hx]
    let h ← mkAppM ``Kernel.RunsFor.onSample #[proof,sample]
    check h
    return h
  throwError "provide an instance of Nonempty (Subtype {valid}) or apply .onSample to a valid input"

@[certificate_compiler Engine.Kernel.RunsFor]
def certificatePromise : Frontend := fun proof => do
  Portable.fromProof (← closePromise proof)

end MachineKit.Control.Quote
