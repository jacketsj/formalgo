import Engine.KernelProduct
import Engine.Projection
import MachineKit.Expansion
import Lean.LabelAttribute

/-! A library can implement a new operation by proving an equality or
a bounded expansion into previously supported operations. Registrations
are local to imports. A declaration is never selected by its goal alone. -/
register_label_attr kernel_expansion
register_label_attr kernel_projection

namespace MachineKit.Control.Quote
open Lean Meta

private def sourceOf (t : Expr) : MetaM Expr := do
  if t.isAppOf ``Engine.Kernel.Projection then return t.appFn!.appFn!.appArg!
  if t.isAppOf ``Engine.Kernel.Expansion then return t.appFn!.appFn!.appArg!
  if t.isAppOf ``Eq && t.appFn!.appFn!.appArg!.isAppOf ``Engine.Kernel then
    return t.appFn!.appArg!
  throwError "an expansion should prove Kernel.Expansion or equality of kernels"

abbrev Rules := NameMap (List Name)

def rulesFor (attr : Name) : MetaM Rules := do
  let mut found : Rules := {}
  for name in ← labelled attr do
    let key ← forallTelescope (← getConstInfo name).type fun _ t => do
      let some head := (← sourceOf t).getAppFn.constName? |
        throwError "expansion {name} does not name an operation"
      return head
    found := found.insert key (name :: found.getD key [])
  return found

def rules : MetaM Rules := rulesFor `kernel_expansion

private def matchExpansion (p : Expr) (name : Name) : MetaM (Option Expr) :=
  withNewMCtxDepth do
    let proof ← mkConstWithFreshMVarLevels name
    let (xs, binders, t) ← forallMetaTelescope (← inferType proof)
    let pat ← sourceOf t
    unless ← isDefEq pat p do return none
    for x in xs, binder in binders do
      if binder.isInstImplicit && !(← x.mvarId!.isAssigned) then
        let ty ← instantiateMVars (← inferType x)
        let some instanceProof ← synthInstance? ty | return none
        x.mvarId!.assign instanceProof
    let h ← instantiateMVars (mkAppN proof xs)
    if h.hasMVar then throwError "cannot infer the parameters of {name} from {p}"
    if t.isAppOf ``Eq then
      return some (← mkAppM ``Engine.Kernel.Expansion.ofEq #[h])
    return some h

/-- Look only among the explicit implementations of this operation. -/
def expansion? (p : Expr) (entries : List Name) : MetaM (Option Expr) := do
  -- Prefer a rule on the actual syntax. Two distinct constructors may
  -- have definitionally equal semantics at a particular argument.
  let collect : MetaM (Array (Name × Expr)) := do
    let mut results := #[]
    for name in entries do
      if let some h ← matchExpansion p name then results := results.push (name, h)
    return results
  let direct ← withReducible collect
  let results ← if direct.isEmpty then collect else pure direct
  if results.isEmpty then return none
  let #[(_,h)] := results | throwError "ambiguous expansions for {p}: {results.map Prod.fst}"
  return some h

def expand (p : Expr) (entries : List Name) : MetaM Expr := do
  let some h ← expansion? p entries | throwError "no registered expansion accepts {p}"
  return h

end MachineKit.Control.Quote
