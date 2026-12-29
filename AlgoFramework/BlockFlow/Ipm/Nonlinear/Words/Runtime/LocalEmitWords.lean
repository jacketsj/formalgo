import BlockFlow.Ipm.Nonlinear.Words.Runtime.LocalBlock
import BlockFlow.Ipm.Nonlinear.Words.Runtime.MemberWords
import BlockFlow.Ipm.Nonlinear.Words.Runtime.ColumnCombined
import MachineKit.VerifiedRegionWork

/-! # Local block emission from gathered incidence items
The selected member traversal supplies the old/new block norm and
base rate numerators and the primal writes. Move the same retained
state into the sparse price correction and leaf update region. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.LocalEmitWords
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable

abbrev Input := MemberWords.Input × PriceTable × List PatchBatch.Item
abbrev Output := List Update.Entry × Updates.BlockOutput
abbrev Extra := PriceTable × List PatchBatch.Item
abbrev MemberOut := (MemberWords.Input × MemberWords.Result) × Extra
abbrev Rest := List Parts × List Members.Member × List Update.Entry × Nat
abbrev Frame := ColumnWords.Batch.Input × Rest
abbrev ColumnOut := (ColumnWords.Batch.Input × List Updates.ColumnUpdate) × Rest

def reframe (x : MemberOut) : Frame :=
  let a := x.1.1
  let b := x.1.2
  (((a.1,x.2.1.1,b.2.2.2.1,x.2.2),x.2.1,b.2.1,b.2.2.1,a.2.1),a.2.2.1,a.2.2.2,b.1,b.2.2.2.2)

def finish (x : ColumnOut) : Input × Output :=
  let a := x.1.1
  (((a.1.1,a.2.2.2.2,x.2.1,x.2.2.1),a.2.1,a.1.2.2.2),x.2.2.2.1,x.1.2,x.2.2.2.2)

def output (x : Input) : Output :=
  let a := x.1
  let b := MemberWords.output a
  (b.1,blockBatchOutput x.2.1 a.1 x.2.1.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2 a.2.1 x.2.2)

noncomputable def reframeRegion : VerifiedRegion reframe := verified_action(reframe)
noncomputable def finishRegion : VerifiedRegion finish := verified_action(finish)

noncomputable def region : VerifiedRegion (fun x : Input => (x,output x)) :=
  ((((MemberWords.region.first Extra).thenDo reframeRegion).thenDo
    (ColumnWords.Batch.region.first Rest)).thenDo finishRegion).congr (fun _ => rfl)

def batchInput (x : Input) : ColumnWords.Batch.Input :=
  (reframe ((x.1,MemberWords.output x.1),x.2)).1

def work (x : Input) : Nat := MemberWords.work x.1+ColumnWords.Batch.work (batchInput x)+2

theorem region_cost (x : Input) : region.plan.cost x=work x := by
  change MemberWords.work x.1+1+ColumnWords.Batch.region.plan.cost (batchInput x)+1=_
  rw [ColumnWords.Batch.region_cost]
  unfold work
  omega

theorem work_eq (x : Input) : work x = MemberWords.work x.1+
    PatchBatch.work (batchInput x).1+3*x.2.2.length+8 := by
  unfold work ColumnWords.Batch.work PatchBatch.count batchInput reframe
  dsimp only
  omega

theorem batchInput_eq (x : Input) : batchInput x =
    ((x.1.1,x.2.1.1,(MemberWords.output x.1).2.2.2.1,x.2.2),
      x.2.1,(MemberWords.output x.1).2.1,(MemberWords.output x.1).2.2.1,x.1.2.1) := rfl

-- Once the supplied items have been gathered, the region's output
-- is precisely the source LocalBlock.emit with those incidence rows.
theorem output_eq (pt : PriceTable) (n : Nat) (z : Mutable) (ans : List Parts)
    (ms : List Members.Member) (cols : List Incident.Column) :
  output ((n,z,ans,ms),pt,Incident.items n z ans cols)=LocalBlock.emit pt n (ms,cols) z ans := rfl

theorem word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
  ⟨fun (x : Input) (y : Input × Output) => y=(x,output x)⟩ (fun x => C*total work x) := by
  obtain ⟨C,h⟩ := region.word
  exact ⟨C,by simpa only [show region.plan.cost=work from funext region_cost] using h⟩
#machine_check word

end BlockFlow.Ipm.Nonlinear.Words.Runtime.LocalEmitWords
