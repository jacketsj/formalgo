import Engine.MeteredBranch
import BlockFlow.Impl.CMGGame.LocalRunWords
import BlockFlow.Impl.CMGGame.LocalRepairWords
import MachineKit.Retain

/-! # One compact node with exact sign reservation

Prepare local geometry and weights once. The zero-volume leaf
consumes no signs. Every other branch reserves its full public
local tape before running the bounded game, even if balance
terminates early, and then selects the final balance or repair. -/
namespace BlockFlow.Impl.CMGGame.LocalNodeWords
open Engine Engine.RationalWords MachineKit.Control
open LocalSetupWords

abbrev Tape := List Nat × Nat
abbrev Input := LocalSetupWords.Input × Tape
abbrev Output := LocalRepairWords.Output × Tape
abbrev Prepared := LocalSeedWords.Output × Tape

def setupPlan : Algorithm (fun x : Input => (LocalSetupWords.output x.1,x.2)) := (⟨LocalSetupWords.plan.kernel,LocalSetupWords.work,LocalSetupWords.solves⟩ : Algorithm LocalSetupWords.output).first Tape

def seedPlan : Algorithm (fun z : LocalSetupWords.Output × Tape => (LocalSeedWords.output z.1,z.2)) := (⟨LocalSeedWords.plan.kernel,LocalSeedWords.work,LocalSeedWords.solves⟩ : Algorithm LocalSeedWords.output).first Tape

def prepared (x : Input) : Prepared := (LocalSeedWords.output (LocalSetupWords.output x.1),x.2)
def preparePlan : Algorithm prepared := setupPlan.thenDo seedPlan

def zero (x : Prepared) := x.1.2.1=0
instance (x : Prepared) : Decidable (zero x) := inferInstanceAs (Decidable (_ = _))
def leaf (x : Prepared) : Output := ((0,0,LocalFlagsWords.removed (LocalRoundWords.flags x.1.1)),x.2)

def frame (x : Prepared) : LocalRunWords.State := LocalRunWords.frame x

def run (x : Prepared) := LocalRunWords.output (frame x)
def runPlan : Algorithm run := (⟨LocalRunWords.controller,LocalRunWords.work,LocalRunWords.solves⟩ : Algorithm LocalRunWords.output).prepare frame

def next (x : LocalRunWords.State) : Nat := LocalRunWords.base x+LocalRunWords.n x*T (LocalRunWords.controls x)

def finishPrepare (x : LocalRunWords.State) : LocalRunWords.Massed := LocalRunWords.massStage x
def massPlan := LocalRunWords.massPlan

def bad (z : LocalRunWords.Massed) : Prop := LocalRoundWords.status (LocalRunWords.state (LocalRunWords.restore z))≠1
instance (z : LocalRunWords.Massed) : Decidable (bad z) := inferInstanceAs (Decidable (_ ≠ _))
def balanced (z : LocalRunWords.Massed) : Prop :=
  LocalFlagsWords.balanced (T (LocalRunWords.controls (LocalRunWords.restore z))) (LocalRunWords.total (LocalRunWords.restore z)) z.1.2
instance (z : LocalRunWords.Massed) : Decidable (balanced z) := inferInstanceAs (Decidable (LocalFlagsWords.balanced ..))

def finishNormal (z : LocalRunWords.Massed) : Output :=
  let x := LocalRunWords.restore z
  ((if bad z then 0 else 1,1,LocalFlagsWords.removed z.1.1),LocalRunWords.tape x,next x)
def repairPrepare (z : LocalRunWords.Massed) : LocalRepairWords.Input × Tape :=
  let x := LocalRunWords.restore z
  ((LocalRunWords.state x,LocalRunWords.controls x),LocalRunWords.tape x,next x)
def repair (z : LocalRunWords.Massed) : Output := (LocalRepairWords.output (repairPrepare z).1,(repairPrepare z).2)
def repairPlan : Algorithm repair := ((⟨LocalRepairWords.plan.kernel,LocalRepairWords.work,LocalRepairWords.solves⟩ : Algorithm LocalRepairWords.output).first Tape).prepare repairPrepare

def stop (z : LocalRunWords.Massed) : Prop := bad z ∨ balanced z
instance (z : LocalRunWords.Massed) : Decidable (stop z) := inferInstanceAs (Decidable (_ ∨ _))
def finish (z : LocalRunWords.Massed) : Output := if stop z then finishNormal z else repair z
def finishPlan : Algorithm finish := Algorithm.branchMetered stop (Algorithm.act finishNormal) repairPlan

def nonzero (x : Prepared) : Output := finish (finishPrepare (run x))
def nonzeroPlan : Algorithm nonzero := (runPlan.thenDo massPlan).thenDo finishPlan

def output (x : Input) : Output := if zero (prepared x) then leaf (prepared x) else nonzero (prepared x)
def plan : Algorithm output := preparePlan.thenDo (Algorithm.branchMetered zero (Algorithm.act leaf) nonzeroPlan)

def nonzeroWork (x : Prepared) := LocalRunWords.work (frame x)+LocalFlagsWords.massWork (LocalRoundWords.flags (LocalRunWords.state (run x)))+
  (if stop (finishPrepare (run x)) then 1 else 1+LocalRepairWords.work (repairPrepare (finishPrepare (run x))).1)+4
def work (x : Input) := LocalSetupWords.work x.1+LocalSeedWords.work (LocalSetupWords.output x.1)+
  (if zero (prepared x) then 1 else nonzeroWork (prepared x))+1

-- Sketch: Only a positive-volume node invokes the game and at
-- most one repair. Every invoked region pays its actual meter.
theorem solves : plan.kernel.Solves (fun x y => y=output x) work := by
  apply plan.correct.bound
  intro x
  change LocalSetupWords.work x.1+LocalSeedWords.work (LocalSetupWords.output x.1)+
    (1+(if zero (prepared x) then 1 else (1+LocalRunWords.work (frame (prepared x)))+(1+LocalFlagsWords.massWork (LocalRoundWords.flags (LocalRunWords.state (run (prepared x)))))+
      (1+(if stop (finishPrepare (run (prepared x))) then 1 else 1+LocalRepairWords.work (repairPrepare (finishPrepare (run (prepared x)))).1))))≤_
  unfold work nonzeroWork
  split <;> omega

end BlockFlow.Impl.CMGGame.LocalNodeWords
