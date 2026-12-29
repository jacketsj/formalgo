import BlockFlow.Impl.CMGGame.LocalGuardRound
import BlockFlow.Impl.CMGGame.LocalFairGrowth
import MachineKit.MobileGrowth

/-! Growth across fixed three-region rounds. Actual fees retain the
sparse matching, selection and fair call meters. Only the compiled
range envelopes are composed. -/
namespace BlockFlow.Impl.CMGGame.LocalGuardRound
open Engine Engine.RationalWords MachineKit.Control
open LocalCommitWords BlockFlow.Impl.CMGPrep
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000

noncomputable def columnsCode := compile_invariant_region(LocalCommitWords.columnsTree)
noncomputable def assembleTree : InvariantProgram (Kernel.act LocalCommitWords.assemble) := .infer _
noncomputable def assembleCode := compile_invariant_region(assembleTree)
def columnsPrice (x : LocalCommitWords.Input) := 9*n x+3*m x+16

theorem cols : columnsPlan.kernel.Solves (fun x y => y=columns x) columnsPrice := by
  apply columnsPlan.correct.bound; intro x
  change (n x+1+(2*n x+3))+(n x+1+(2*n x+3))+(n x+1+(2*n x+3))+(m x+1+(2*m x+3))≤_
  unfold columnsPrice; omega
instance : Growth columnsPrice := by unfold columnsPrice n m NaturalCapsWords.n NaturalCapsWords.m NaturalWeightsWords.n NaturalWeightsWords.m caps; infer_instance

instance : Growth frontWork := by
  letI : Growth (fun z : MatchingWords.Input × Held => MatchingWords.work z.1) := Growth.fst _
  have hs : (Kernel.act LocalCommitWords.assemble).Solves (fun x y => y=LocalCommitWords.assemble x) (fun _ => 1) := (Algorithm.act LocalCommitWords.assemble).correct
  letI : Growth (fun z : Columns => MatchingWords.work (LocalCommitWords.assemble z).1) := assembleCode.nextGrowth hs (fun z => MatchingWords.work z.1)
  letI : Growth (fun x : LocalCommitWords.Input => MatchingWords.work (LocalCommitWords.assemble (columns x)).1) := columnsCode.nextGrowth cols (fun z : Columns => MatchingWords.work (LocalCommitWords.assemble z).1)
  letI : Growth (fun x : LocalCommitWords.Input => columnsPrice x+1) := Growth.add
  letI : Growth (fun x : LocalCommitWords.Input => columnsPrice x+1+MatchingWords.work (LocalCommitWords.assemble (columns x)).1) := Growth.add
  refine Growth.of_le (g := fun x : LocalCommitWords.Input => columnsPrice x+1+MatchingWords.work (LocalCommitWords.assemble (columns x)).1) ?_
  intro x; unfold frontWork columnsPrice; omega

instance : Growth commitWork := by
  have he (x : LocalCommitWords.Input) : HistoryReplay.guardedWork (guardPrepare (front x)).1=5*HistoryReplay.stride x.2.1+14 := rfl
  letI : Growth (fun x : LocalCommitWords.Input => 5*HistoryReplay.stride x.2.1+14) := by unfold HistoryReplay.stride; infer_instance
  letI : Growth (fun x : LocalCommitWords.Input => frontWork x+(5*HistoryReplay.stride x.2.1+14)) := Growth.add
  letI : Growth (fun x : LocalCommitWords.Input => frontWork x+(5*HistoryReplay.stride x.2.1+14)+2) := Growth.add
  refine Growth.of_le (g := fun x : LocalCommitWords.Input => frontWork x+(5*HistoryReplay.stride x.2.1+14)+2) ?_
  intro x; unfold commitWork; rw [he]

noncomputable def selectPrepTree : InvariantProgram (Kernel.act LocalRoundWords.selectPrepare) := .infer _
noncomputable def selectPrepCode := compile_invariant_region(selectPrepTree)
noncomputable def selectCode := compile_invariant_region(LocalRoundWords.selectTree)
noncomputable def fairInitTree : InvariantProgram LocalRoundWords.fairInit.kernel := .infer _
noncomputable def fairInitCode := compile_invariant_region(fairInitTree)
noncomputable def fairCode := compile_invariant_region(LocalRoundWords.fairTree)
noncomputable def commitPrepTree : InvariantProgram (Kernel.act LocalRoundWords.commitPrepare) := .infer _
noncomputable def commitPrepCode := compile_invariant_region(commitPrepTree)
abbrev Selected := LocalSelectWords.Output × LocalRoundWords.Static
abbrev Faired := LocalFairWords.Output × LocalRoundWords.SelectSaved

def selectPrice (x : Input) := 1+LocalSelectWords.publicWork (LocalRoundWords.selectPrepare x).1
theorem selects : LocalRoundWords.selectPlan.kernel.Solves (fun x y => y=LocalRoundWords.selectStage x) selectPrice := LocalRoundWords.selectPlan.correct
instance : Growth selectPrice := by
  letI : Growth (fun z : LocalSelectWords.Input × LocalRoundWords.Static => LocalSelectWords.publicWork z.1) := Growth.fst _
  have hs : (Kernel.act LocalRoundWords.selectPrepare).Solves (fun x y => y=LocalRoundWords.selectPrepare x) (fun _ => 1) := (Algorithm.act LocalRoundWords.selectPrepare).correct
  letI : Growth (fun x : Input => LocalSelectWords.publicWork (LocalRoundWords.selectPrepare x).1) := selectPrepCode.nextGrowth hs (fun z => LocalSelectWords.publicWork z.1)
  unfold selectPrice; infer_instance

def fairPrice (z : Selected) := 2+LocalFairWords.work (LocalRoundWords.fairPrepare z).1
theorem fairs : LocalRoundWords.fairPlan.kernel.Solves (fun x y => y=LocalRoundWords.fairStage x) fairPrice := LocalRoundWords.fairPlan.correct
instance : Growth fairPrice := by
  letI : Growth (fun z : LocalFairWords.Input × LocalRoundWords.SelectSaved => LocalFairWords.work z.1) := Growth.fst _
  have hs : LocalRoundWords.fairInit.kernel.Solves (fun z y => y=LocalRoundWords.fairPrepare z) (fun _ => 2) := LocalRoundWords.fairInit.correct
  letI : Growth (fun z : Selected => LocalFairWords.work (LocalRoundWords.fairPrepare z).1) := fairInitCode.nextGrowth hs (fun z => LocalFairWords.work z.1)
  unfold fairPrice; infer_instance

def endPrice (z : Faired) := 1+commitWork (LocalRoundWords.commitPrepare z).1+1
instance : Growth endPrice := by
  letI : Growth (fun z : LocalCommitWords.Input × LocalRoundWords.CommitSaved => commitWork z.1) := Growth.fst _
  have hs : (Kernel.act LocalRoundWords.commitPrepare).Solves (fun z y => y=LocalRoundWords.commitPrepare z) (fun _ => 1) := (Algorithm.act LocalRoundWords.commitPrepare).correct
  letI : Growth (fun z : Faired => commitWork (LocalRoundWords.commitPrepare z).1) := commitPrepCode.nextGrowth hs (fun z => commitWork z.1)
  unfold endPrice; infer_instance

instance : Growth work := by
  letI : Growth (fun z : Selected => endPrice (LocalRoundWords.fairStage z)) := fairCode.nextGrowth fairs endPrice
  letI : Growth (fun x : Input => fairPrice (LocalRoundWords.selectStage x)) := selectCode.nextGrowth selects fairPrice
  letI : Growth (fun x : Input => endPrice (before x)) := selectCode.nextGrowth selects (fun z : Selected => endPrice (LocalRoundWords.fairStage z))
  refine Growth.of_le (g := fun x : Input => selectPrice x+fairPrice (LocalRoundWords.selectStage x)+endPrice (before x)) ?_
  intro x; unfold selectPrice fairPrice endPrice work; omega
end BlockFlow.Impl.CMGGame.LocalGuardRound
