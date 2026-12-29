import MachineKit.Reshape
import MachineKit.QuoteCases
import MachineKit.QuoteProjection
import Engine.ProjectionControl

/-! Carry private storage across a whole computation, using one view of
the state at each control boundary. Each inferred transformation proves
a Kernel.Projection. The ordinary pass compiler checks the transformed
program independently, including the cost of every realignment. -/
namespace MachineKit.Control.Quote
open Lean Meta Engine

def controls : List Name :=
  [``Kernel.act, ``Kernel.thenDo, ``Kernel.branch, ``Kernel.loop,
   ``Kernel.allocate, ``Kernel.allocateRows, ``Kernel.localArray, ``Kernel.scope]

/-- Expand inside an enclosing product before applying its own laws. -/
partial def nextExpansion (registry : Rules) (src : Expr)
    (entries : List Name) : MetaM Expr := do
  if src.isAppOf ``Kernel.first || src.isAppOf ``Kernel.second then
    let p ← expose src.appFn!.appArg! (controls ++ registry.toList.map Prod.fst)
    if let some key := p.getAppFn.constName? then
      if let some inner := registry.find? key then
        let h ← nextExpansion registry p inner
        let op := if src.isAppOf ``Kernel.first then ``Kernel.Expansion.first
          else ``Kernel.Expansion.second
        return ← mkAppM op #[h,src.appArg!]
    -- Keep the exposed operation as the input to rule matching.
    return ← expand (mkApp2 src.appFn!.appFn! p src.appArg!) entries
  expand src entries

namespace Storage

private structure Catalog where
  regular : Rules
  projections : Rules
  heads : List Name

private partial def projected? (catalog : Catalog) (src : Expr) : MetaM (Option Expr) := do
  if src.isAppOf ``Kernel.first || src.isAppOf ``Kernel.second then
    let inner ← expose src.appFn!.appArg! catalog.heads
    let some h ← projected? catalog inner | return none
    let op := if src.isAppOf ``Kernel.first then ``Kernel.Projection.first
      else ``Kernel.Projection.second
    return some (← mkAppM op #[h,src.appArg!])
  let some key := src.getAppFn.constName? | return none
  let some candidates := catalog.projections.find? key | return none
  expansion? src candidates

private theorem localStep {A B X Y : Type} (read : X → A) (out : Y → B)
    (len init : A → Nat) {p : Kernel (A × List Nat) (B × List Nat)}
    {q : Kernel (X × List Nat) (Y × List Nat)} {c : Nat}
    (h : Kernel.Projection (fun x => (read x.1, x.2)) (fun y => (out y.1, y.2)) p q c) :
    Kernel.Projection read out (Kernel.localArray len init p)
      (Kernel.localArray (fun x => len (read x)) (fun x => init (read x)) q) (max 1 c) :=
  Kernel.Projection.localArray len init h

private def hold (read : Expr) : MetaM Expr := do
  let X := (← whnf (← inferType read)).bindingDomain!
  let pair := mkApp2 (mkConst ``Prod [0,0]) X (mkApp (mkConst ``List [0]) (mkConst ``Nat))
  withLocalDeclD `s pair fun s => do
    let data := mkApp read (← mkAppM ``Prod.fst #[s])
    mkLambdaFVars #[s] (← mkAppM ``Prod.mk #[data,← mkAppM ``Prod.snd #[s]])

private partial def place (catalog : Catalog) (read p : Expr) (path : List Expr) :
    MetaM Expr := do
  profileitM Exception "QuoteStorage.place" (← getOptions) do
    let src ← expose p catalog.heads
    if path.contains src then throwError "cyclic storage expansion of {src}"
    let recurse := fun input part => place catalog input part (src :: path)
    if src.isAppOf ``Kernel.act then
      -- A visible choice of representation is cheaper to analyze once
      -- per branch than once per projection of its unevaluated result.
      if let some h ← splitVisible? src.appArg! then
        let impl := (← inferType h).appFn!.appArg!
        return ← mkAppM ``Kernel.Projection.afterExpansion #[h,← recurse read impl]
      if let some direct ← observing? (action read src.appArg!) then return direct
      let split ← expandAction? src.appArg!
      if let some split := split then
        let impl := (← inferType split).appFn!.appArg!
        return ← mkAppM ``Kernel.Projection.afterExpansion #[split,← recurse read impl]
      return ← action read src.appArg!
    if src.isAppOf ``Kernel.thenDo then
      let l ← recurse read src.appFn!.appArg!
      let r ← recurse (← observer l) src.appArg!
      return ← mkAppM ``Kernel.Projection.thenDo #[l,r]
    if src.isAppOf ``Kernel.branch then
      let l ← recurse read src.appFn!.appArg!
      let r ← recurse read src.appArg!
      let test := src.appFn!.appFn!.appArg!
      if let some joined ← observing? (align r (← observer l) false) then
        return ← mkAppM ``Kernel.Projection.branch #[l, joined, test]
      if let some joined ← observing? (align l (← observer r) false) then
        return ← mkAppM ``Kernel.Projection.branch #[joined, r, test]
      let common ← compact (← observer l)
      return ← mkAppM ``Kernel.Projection.branch #[← align l common, ← align r common, test]
    if src.isAppOf ``Kernel.loop then
      let body ← align (← recurse read src.appArg!) read
      return ← mkAppM ``Kernel.Projection.loop #[body,src.appFn!.appArg!]
    if src.isAppOf ``Kernel.allocate then
      return ← mkAppM ``Kernel.Projection.allocate #[read,src.appFn!.appArg!,src.appArg!]
    if src.isAppOf ``Kernel.allocateRows then
      return ← mkAppM ``Kernel.Projection.allocateRows #[read,src.appFn!.appFn!.appArg!,src.appArg!]
    if src.isAppOf ``Kernel.localArray then
      let ty ← whnf (← inferType p)
      let out ← if ← isDefEq ty.appArg! ty.appFn!.appArg! then pure read
        else mkAppOptM ``id #[some ty.appArg!]
      let body ← align (← recurse (← hold read) src.appArg!) (← hold out)
      return ← mkAppM ``localStep
        #[read,out,src.appFn!.appFn!.appArg!,src.appFn!.appArg!,body]
    let some key := src.getAppFn.constName? | throwError "expected a kernel operation, got {p}"
    if let some entries := catalog.regular.find? key then
      if let some h ← observing? (nextExpansion catalog.regular src entries) then
        let impl := (← inferType h).appFn!.appArg!
        return ← mkAppM ``Kernel.Projection.afterExpansion #[h, ← recurse read impl]
    if let some h ← projected? catalog src then
      let impl := (← inferType h).appFn!.appArg!
      return ← mkAppM ``Kernel.Projection.afterProjection #[h, ← recurse read impl]
    throwError "no registered representation for {p}"

/-- No storage is hidden at entry. The final observer can expose an
arbitrary part of the resulting state without allocating another copy. -/
def plan (p : Expr) : MetaM Expr := do
  profileitM Exception "QuoteStorage.plan" (← getOptions) do
    let regular ← rules
    let projections ← rulesFor `kernel_projection
    let heads := controls ++ regular.toList.map Prod.fst ++ projections.toList.map Prod.fst
    let A ← shape (← whnf (← inferType p)).appFn!.appArg!
    let read ← mkAppOptM ``id #[some A]
    place ⟨regular, projections, heads⟩ read p []

end Storage
end MachineKit.Control.Quote
