import Engine.CapacityService
import MachineKit.Capacity
import Engine.AdaptiveStorage
import Engine.AdaptiveRows
import Engine.BatchOutput
import MachineKit.KernelRules
import Engine.ScopeProduct
import MachineKit.ReservePlan
import MachineKit.QuoteRecords

/-! Synthesize a bounded survey for a service whose size is known only
along its trajectory. The construction depends on the service interface
and its compositional implementation, independently of the specification. -/

attribute [kernel_projection] Engine.Scratch.collect

namespace MachineKit.Control.Quote.Buffers
open Lean Meta Engine

private partial def clocked (p : Expr) : MetaM Expr := do
  let src ← expose p ops
  if src.isAppOf ``Kernel.act then return ← mkAppM ``Kernel.Fuel.act #[src.appArg!]
  if src.isAppOf ``Kernel.thenDo then
    return ← mkAppM ``Kernel.Fuel.thenDo
      #[← clocked src.appFn!.appArg!, ← clocked src.appArg!]
  if src.isAppOf ``Kernel.loop then
    return ← mkAppM ``Kernel.Fuel.loop #[← clocked src.appArg!, src.appFn!.appArg!]
  if src.isAppOf ``Kernel.branch then
    return ← mkAppM ``Kernel.Fuel.branch
      #[← clocked src.appFn!.appArg!, ← clocked src.appArg!, src.appFn!.appFn!.appArg!]
  if src.isAppOf ``Kernel.first || src.isAppOf ``Kernel.second then
    let law := if src.isAppOf ``Kernel.first then ``Kernel.Fuel.first else ``Kernel.Fuel.second
    return ← mkAppM law #[← clocked src.appFn!.appArg!, src.appArg!]
  throwError "no bounded implementation of {src}"

private def provision (A start : Expr) : MetaM (Expr × Expr) := do
  let seed ← withLocalDeclD `input A fun x => do
    mkLambdaFVars #[x] (← mkAppM ``Prod.mk #[x,start])
  let some (init,first) ← prepare? seed | throwError "no private storage in the service"
  let shape ← withLocalDeclD `input A fun x => do mkLambdaFVars #[x] (← mkEqRefl (mkApp seed x))
  let setup ← mkAppM ``Scratch.ofProvision #[init,first,start,shape]
  return (setup, ← destination first)

/-- A fixed number of fresh cells per request admits one pass, even
if an operation performs an unbounded number of read-only steps. -/
def fixed (service : Expr) : MetaM Expr := do
  let op := service.appFn!.appArg!
  let xs ← whnf (← whnf (← inferType service)).appFn!.appArg!
  let (setup,view) ← provision xs service.appArg!
  let input ← mkAppM ``Reserve.prod #[view.appArg!,← mkAppM ``Reserve.same #[xs.appArg!]]
  let step ← capacity (← region input op)
  mkAppM ``Scratch.fixed #[setup,step]

/-- Specialize the dynamic provision theorem to a closed stream. -/
def adaptive (p : Expr) : MetaM Expr := do
  let service ← expose p (``Kernel.serve :: ops)
  unless service.isAppOf ``Kernel.serve do throwError "expected a service, found {service}"
  let op := service.appFn!.appArg!
  let start := service.appArg!
  let A := (← whnf (← inferType p)).appFn!.appArg!
  let (setup,view) ← provision A start
  let clock ← clocked op
  let bounded := (← inferType clock).appFn!.appArg!
  let viewAndFuel ← mkAppM ``Reserve.prod #[view,← mkAppM ``Reserve.same #[mkConst ``Nat]]
  let survey ← region viewAndFuel (← mkAppM ``Kernel.survey #[bounded])
  let actual ← region view (← mkAppM ``Kernel.batch #[op])
  mkAppM ``Scratch.adaptive #[setup,clock,survey,actual]

/-- Produce the answers in the bounded pass itself. Allocate the reply
table once and restrict the capacity analysis to one request. -/
def adaptiveRows (p : Expr) : MetaM Expr := do
  let service ← expose p (``Kernel.serve :: ops)
  unless service.isAppOf ``Kernel.serve do throwError "expected a service, found {service}"
  let op := service.appFn!.appArg!
  let start := service.appArg!
  let ty ← whnf (← inferType p)
  let xs ← whnf ty.appFn!.appArg!
  let ys ← whnf ty.appArg!
  let (setup, view) ← provision (← mkAppM ``Prod #[xs,ys]) start
  let clock ← clocked op
  let bounded := (← inferType clock).appFn!.appArg!
  let state := view.appArg!
  let request ← mkAppM ``Reserve.prod #[state,← mkAppM ``Reserve.same #[xs.appArg!]]
  let input ← mkAppM ``Reserve.prod #[request,← mkAppM ``Reserve.same #[mkConst ``Nat]]
  let step ← region input bounded
  mkAppM ``Scratch.adaptiveRows #[setup,clock,step]

private theorem applyExpansionOn {A B X : Type} {d : Domain A X} {p q : Kernel X B}
    {factor : Nat} {time : X → Nat} {goal : A → B → Prop}
    (expansion : Kernel.Expansion p q factor) (h : p.SolvesOn d goal time) :
    q.SolvesOn d goal (fun x => factor * (time x + 1)) :=
  fun x => (expansion.meets (h x)).weaken (fun _ h => h)
    (Nat.mul_le_mul_left factor (Nat.le_succ _))

private theorem applyExpansion {A B : Type} {p q : Kernel A B} {factor : Nat}
    {time : A → Nat} {goal : A → B → Prop}
    (expansion : Kernel.Expansion p q factor) (h : p.Solves goal time) :
    q.Solves goal (fun x => factor * (time x + 1)) :=
  applyExpansionOn (d := Domain.id A) expansion h

def measured? (h : Expr) (lower : Expr → MetaM Expr) : MetaM (Option Expr) := do
  let ty ← inferType h
  let onDomain := ty.isAppOf ``Kernel.SolvesOn
  let p := (if onDomain then ty.appFn! else ty).appFn!.appFn!.appArg!
  let service ← expose p (``Kernel.serve :: ops)
  unless service.isAppOf ``Kernel.serve do return none
  let applyPlan := fun (exp : Expr) => do
    let rule := if onDomain then ``applyExpansionOn else ``applyExpansion
    let priced ← mkAppM rule #[exp,h]
    -- A supplied operation may have private sum types invisible at the
    -- public endpoints. Translate them on the actual storage plan.
    let physical := (← inferType exp).appFn!.appArg!
    let cost := (← inferType priced).appArg!
    let result ← match ← Packing.lower? physical priced cost onDomain lower with
      | some packed => pure packed
      | none => lower priced
    Work.uniform result ty (← inferType exp).appArg!
  let saved ← saveState
  try
    return some (← applyPlan (← fixed service))
  catch fixedError =>
    if (← getOptions).getBool `trace.MachineKit.plan then
      let why ← fixedError.toMessageData.toString
      dbg_trace s!"fixed storage plan failed ({why.take 1200})"
    saved.restore
    -- A batch can keep its reply area across independently metered
    -- operations. Fall back to measuring the whole service only when
    -- the operation cannot be represented in that form.
    try
      return some (← applyPlan (← adaptiveRows service))
    catch rowError =>
      if (← getOptions).getBool `trace.MachineKit.plan then
        let why ← rowError.toMessageData.toString
        dbg_trace s!"per-operation storage plan failed ({why.take 1200})"
      saved.restore
      return some (← applyPlan (← adaptive service))

end MachineKit.Control.Quote.Buffers
