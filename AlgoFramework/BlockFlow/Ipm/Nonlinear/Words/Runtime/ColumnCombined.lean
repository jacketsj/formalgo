import BlockFlow.Ipm.Nonlinear.Words.Runtime.ColumnWords
import BlockFlow.Ipm.Nonlinear.Words.Runtime.BatchWords
import MachineKit.VerifiedRegionWork

/-! # Price corrections followed by cached sparse column leaves
Only the corrected compact item array is passed between the two
scans. The original price table and mutable state move through the
frames exactly once and are read during the cache/leaf fill. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.ColumnWords.Batch
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable

/-- Static price table, old/new block norm, and retained mutable
state. The grid and old block rate base are in the batch input. -/
abbrev Context := PriceTable × Nat × Nat × Mutable
abbrev Input := PatchBatch.Input × Context
abbrev Patched := (PatchBatch.Input × List PatchBatch.Item) × Context
abbrev Frame := ColumnWords.Input × PatchBatch.Input
abbrev Emitted := (ColumnWords.Input × List Updates.ColumnUpdate) × PatchBatch.Input

def reframe (x : Patched) : Frame :=
  ((x.2.1,x.1.1.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2,x.1.2),x.1.1)

def finish (x : Emitted) : Input × List Updates.ColumnUpdate :=
  let a := x.1.1
  ((x.2,a.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1),x.1.2)

def output (x : Input) : List Updates.ColumnUpdate :=
  columnPatches x.2.1 x.1.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (PatchBatch.output x.1)

noncomputable def reframeRegion : VerifiedRegion reframe := verified_action(reframe)
noncomputable def finishRegion : VerifiedRegion finish := verified_action(finish)

noncomputable def region : VerifiedRegion (fun x : Input => (x,output x)) :=
  ((((PatchBatch.region.first Context).thenDo reframeRegion).thenDo
    (ColumnWords.region.first PatchBatch.Input)).thenDo finishRegion).congr (fun _ => rfl)

def work (x : Input) : Nat := PatchBatch.work x.1+3*PatchBatch.count x.1+6

theorem region_cost (x : Input) : region.plan.cost x=work x := by
  change PatchBatch.work x.1+1+ColumnWords.work (x.2.1,x.1.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2,PatchBatch.output x.1)+1=_
  unfold work ColumnWords.work ColumnWords.count PatchBatch.count PatchBatch.output
  simp only [List.length_map]
  omega

theorem word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : Input) (y : Input × List Updates.ColumnUpdate) => y=(x,output x)⟩ (fun x => C*total work x) := by
  obtain ⟨C,h⟩ := region.word
  exact ⟨C,by simpa only [show region.plan.cost=work from funext region_cost] using h⟩
#machine_check word

end BlockFlow.Ipm.Nonlinear.Words.Runtime.ColumnWords.Batch
