import BlockFlow.Ipm.Nonlinear.Words.Runtime.Program
import BlockFlow.Ipm.Nonlinear.Words.Runtime.PriceClock

/-! # Source charges for reset, capped execution and final verification

The price charge uses the actual predictor plan. The two outstanding
providers supply their own charges. The residual scan is skipped on
stopped buffers. Failed attempts pay before the next reset. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Impl.Finite

variable {S : SaddleSystem} {z : Mutable} {n : ℕ}

open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Rbcd.SaddleSystem
variable {D K : ℕ} {t : Trial S D K}

open Engine.Independent Engine.Stochastic

structure Charges where
  block : Mutable → ℕ → ℕ
  residuals : Mutable → ℕ

namespace Program
variable (p : Program) (c : Charges)

def fees : HandlerFees :=
  installedFees p.table p.grid c.block

def checkCost (y : Mutable) : ℕ :=
  if p.layout.stop ≤ y.1.2.2 then 1
  else 1+c.residuals y+Check.boolPlan.cost (p.threshold,p.residuals y)

def chargedAttempt (g : Fin K → Draw D) : Option Mutable × ℕ :=
  let f := handlers p.table p.grid p.block
  let out := f.chargedRun (p.fees c) p.p p.q (List.ofFn g) p.layout
    (Reset.reset p.initial) p.fuel
  let base := Reset.plan.cost p.initial + out.2 + 3
  match out.1 with
  | none => (none,base)
  | some y => (if p.test y then some y else none,base+p.checkCost c y)

def charged : List (Fin K → Draw D) → Option Mutable × ℕ
  | [] => (none,1)
  | g :: gs =>
    let out := p.chargedAttempt c g
    match out.1 with
    | some y => (some y,out.2+2)
    | none =>
      let rest := charged gs
      (rest.1,out.2+2+rest.2)

theorem chargedAttempt_eq (g : Fin K → Draw D) :
    (p.chargedAttempt c g).1 =
      ((handlers p.table p.grid p.block).attempt p.layout p.p p.q p.initial
        p.fuel p.test g).map Subtype.val := by
  unfold chargedAttempt Handlers.attempt
  dsimp only
  rw [Handlers.chargedRun_eq]
  split <;> simp_all

theorem charged_eq (gs : List (Fin K → Draw D)) :
    (p.charged c gs).1 = p.execute gs := by
  unfold execute Handlers.run
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [charged,Process.retry_run_cons]
    dsimp only
    rw [chargedAttempt_eq,ih]
    cases (handlers p.table p.grid p.block).attempt p.layout p.p p.q p.initial p.fuel p.test g <;> rfl

end Program
end BlockFlow.Ipm.Nonlinear.Words.Runtime
