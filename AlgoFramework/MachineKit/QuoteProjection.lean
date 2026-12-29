import Engine.Presentation
import MachineKit.KernelRules
import MachineKit.QuoteValue
import MachineKit.Entry

/-! A representation may retain private storage between calls. Push
result projections to the public boundary, through any association of
sequential composition. Register alternative private representations
separately from storage-preserving expansions. -/
attribute [kernel_projection] Engine.Kernel.batch_collectRows Engine.Kernel.scan_collectRows

namespace MachineKit.Control.Quote
open Lean Meta Engine

/-- Reassociate an observation with its producer. Prefer a storage-preserving
expansion when one exists for the given types. -/
private partial def terminal? (regular projections : Rules) (p : Expr) :
    MetaM (Option Expr) := do
  let stop := [``Kernel.thenDo, ``Kernel.act] ++ projections.toList.map Prod.fst
  let src ← expose p stop
  if src.isAppOf ``Kernel.thenDo then
    let r := src.appFn!.appArg!
    let s := src.appArg!
    let last ← expose s stop
    if last.isAppOf ``Kernel.act then
      let h ← match ← terminal? regular projections r with
        | some h => pure h
        | none => mkAppM ``Kernel.Projection.refl #[r]
      return some (← mkAppM ``Kernel.Projection.map #[h,last.appArg!])
    if let some h ← terminal? regular projections s then
      let left ← mkAppM ``Kernel.Projection.refl #[r]
      return some (← mkAppM ``Kernel.Projection.thenDo #[left,h])
    return none
  let some key := src.getAppFn.constName? | return none
  let some candidates := projections.find? key | return none
  if let some entries := regular.find? key then
    if (← expansion? src entries).isSome then return none
  expansion? src candidates

def terminal (p : Expr) : MetaM (Option Expr) := do
  terminal? (← rules) (← rulesFor `kernel_projection) p

/-- After the preferred implementation fails, allow a separate
representation even when input and output have the same type. -/
def alternativeTerminal (p : Expr) (prior : Option Expr) : MetaM (Option Expr) := do
  let some other ← terminal? {} (← rulesFor `kernel_projection) p | return none
  if some other == prior then return none
  return some other

/-- A constant multiple of the source work, plus the observation, has
the same asymptotic budget including input and the final constant. -/
theorem absorb {A B : Type} [Formalgo.Code A Nat] [Formalgo.Code B Nat]
    {p : Formalgo.Lib.IR.Prog} {spec : Formalgo.IOSpec A B} (budget : A → Nat) (c : Nat)
    (h : Portable.Certificate p spec (total (fun x => c * budget x + 1))) :
    Portable.Certificate p spec (total budget) := by
  apply h.bound
  refine ⟨c + 2, fun x => ?_⟩
  dsimp only [total]
  rw [Nat.add_mul, Nat.mul_add c, Nat.mul_add c]
  omega

end MachineKit.Control.Quote
