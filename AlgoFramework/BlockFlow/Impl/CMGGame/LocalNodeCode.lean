import BlockFlow.Impl.CMGGame.LocalNodeWords
import BlockFlow.Impl.CMGGame.LocalSeedGrowth
import BlockFlow.Impl.CMGGame.LocalRepairGrowth
import BlockFlow.Impl.CMGGame.LocalRunCode
import MachineKit.MobileGrowth

/-! Compose the checked local setup, seed, rounded countdown and
optional repair into a single physical compact-node program. The
actual branch meters remain separate, with polynomial metric growth
used only for the final machine word bound. -/
namespace BlockFlow.Impl.CMGGame.LocalNodeWords
open Engine Engine.RationalWords MachineKit.Control
open LocalSetupWords
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000
noncomputable def setupCode := LocalSetupWords.code.first Tape
noncomputable def setupTree : InvariantProgram setupPlan.kernel := InvariantProgram.retain LocalSetupWords.code LocalSetupWords.tree Tape
noncomputable def seedTree : InvariantProgram seedPlan.kernel := InvariantProgram.retain LocalSeedWords.code LocalSeedWords.tree Tape
noncomputable def prepareTree : InvariantProgram preparePlan.kernel := .thenDo setupTree seedTree
noncomputable def prepareCode := compile_invariant_region(prepareTree)
noncomputable def frameTree : InvariantProgram (Kernel.act frame) := .infer _
noncomputable def frameCode := compile_invariant_region(frameTree)
noncomputable def runTree : InvariantProgram runPlan.kernel := .thenDo (.cached frameCode frameTree) (.cached LocalRunWords.code LocalRunWords.tree)
noncomputable def runCode := compile_invariant_region(runTree)
noncomputable def repairPrepTree : InvariantProgram (Kernel.act repairPrepare) := .infer _
noncomputable def repairPrepCode := compile_invariant_region(repairPrepTree)
noncomputable def repairTree : InvariantProgram repairPlan.kernel := .thenDo (.cached repairPrepCode repairPrepTree) (InvariantProgram.retain LocalRepairWords.code LocalRepairWords.tree Tape)
noncomputable def finishTree : InvariantProgram finishPlan.kernel := .branch stop (.infer _) repairTree
noncomputable def nonzeroTree : InvariantProgram nonzeroPlan.kernel := .thenDo (.thenDo runTree (.cached LocalRunWords.massCode LocalRunWords.massTree)) finishTree
noncomputable def tree : InvariantProgram plan.kernel := .thenDo prepareTree (.branch zero (.infer _) nonzeroTree)
noncomputable def code := compile_invariant_region(tree)

def preparePrice (x : Input) := LocalSetupWords.work x.1+LocalSeedWords.work (LocalSetupWords.output x.1)
theorem prepares : preparePlan.kernel.Solves (fun x y => y=prepared x) preparePrice := preparePlan.correct
instance : Growth preparePrice := by
  letI : Growth (fun x : Input => LocalSetupWords.work x.1) := Growth.fst _
  letI : Growth (fun z : LocalSetupWords.Output × Tape => LocalSeedWords.work z.1) := Growth.fst _
  have hs : setupPlan.kernel.Solves (fun x y => y=(LocalSetupWords.output x.1,x.2)) (fun x : Input => LocalSetupWords.work x.1) := setupPlan.correct
  letI : Growth (fun x : Input => LocalSeedWords.work (LocalSetupWords.output x.1)) := setupCode.nextGrowth hs (fun z => LocalSeedWords.work z.1)
  unfold preparePrice; infer_instance

def runPrice (x : Prepared) := 1+LocalRunWords.work (frame x)
theorem runs : runPlan.kernel.Solves (fun x y => y=run x) runPrice := runPlan.correct
instance : Growth runPrice := by
  have hs : (Kernel.act frame).Solves (fun x y => y=frame x) (fun _ => 1) := (Algorithm.act frame).correct
  letI : Growth (fun x : Prepared => LocalRunWords.work (frame x)) := frameCode.nextGrowth hs LocalRunWords.work
  unfold runPrice; infer_instance

def repairPrice (z : LocalRunWords.Massed) := 1+LocalRepairWords.work (repairPrepare z).1
instance : Growth repairPrice := by
  letI : Growth (fun z : LocalRepairWords.Input × Tape => LocalRepairWords.work z.1) := Growth.fst _
  have hs : (Kernel.act repairPrepare).Solves (fun x y => y=repairPrepare x) (fun _ => 1) := (Algorithm.act repairPrepare).correct
  letI : Growth (fun z : LocalRunWords.Massed => LocalRepairWords.work (repairPrepare z).1) := repairPrepCode.nextGrowth hs (fun z => LocalRepairWords.work z.1)
  unfold repairPrice; infer_instance

instance : Growth nonzeroWork := by
  letI : Growth (fun x : LocalRunWords.State => repairPrice (finishPrepare x)) := LocalRunWords.massCode.nextGrowth LocalRunWords.masses repairPrice
  letI : Growth (fun x : Prepared => repairPrice (finishPrepare (run x))) := runCode.nextGrowth runs (fun x : LocalRunWords.State => repairPrice (finishPrepare x))
  letI : Growth (fun x : Prepared => LocalRunWords.massPrice (run x)) := runCode.nextGrowth runs LocalRunWords.massPrice
  letI : Growth (fun x : Prepared => runPrice x+LocalRunWords.massPrice (run x)) := Growth.add
  letI : Growth (fun x : Prepared => runPrice x+LocalRunWords.massPrice (run x)+repairPrice (finishPrepare (run x))) := Growth.add
  letI : Growth (fun x : Prepared => runPrice x+LocalRunWords.massPrice (run x)+repairPrice (finishPrepare (run x))+5) := Growth.add
  refine Growth.of_le (g := fun x : Prepared => runPrice x+LocalRunWords.massPrice (run x)+repairPrice (finishPrepare (run x))+5) ?_
  intro x; unfold runPrice LocalRunWords.massPrice repairPrice nonzeroWork; split <;> omega
instance : Growth work := by
  letI : Growth (fun x : Input => nonzeroWork (prepared x)) := prepareCode.nextGrowth prepares nonzeroWork
  letI : Growth (fun x : Input => preparePrice x+nonzeroWork (prepared x)) := Growth.add
  letI : Growth (fun x : Input => preparePrice x+nonzeroWork (prepared x)+2) := Growth.add
  refine Growth.of_le (g := fun x : Input => preparePrice x+nonzeroWork (prepared x)+2) ?_
  intro x; unfold preparePrice work; split <;> omega

build_word compiled from (Mobile.certificate code solves)
end BlockFlow.Impl.CMGGame.LocalNodeWords
