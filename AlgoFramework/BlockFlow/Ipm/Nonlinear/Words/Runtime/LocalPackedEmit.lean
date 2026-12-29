import BlockFlow.Ipm.Nonlinear.Words.Runtime.LocalEmitWords
import BlockFlow.Ipm.Nonlinear.Words.Runtime.IncidentWords
import MachineKit.VerifiedRegionWork

/-! # Full executable packed local block emission
Gather the incidence items from the retained compact row payload,
then use the existing member and column kernels. The original
answer, state and static tables survive every frame. Only the local
incidence items and corrected columns are temporary. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.LocalEmitWords.Packed
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable

/-- Price table, grid, mutable state, local response words, member
records, and packed incident columns. -/
abbrev Input := PriceTable × Nat × Mutable × List Parts × List Members.Member × IncidentWords.Table
abbrev Extra := PriceTable × List Members.Member
abbrev Gathered := (IncidentWords.Input × List PatchBatch.Item) × Extra
abbrev Frame := LocalEmitWords.Input × IncidentWords.Table
abbrev Emitted := (LocalEmitWords.Input × Output) × IncidentWords.Table

def incidentInput (x : Input) : IncidentWords.Input :=
  (x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.2)

def initialFrame (x : Input) : IncidentWords.Input × Extra :=
  (incidentInput x,x.1,x.2.2.2.2.1)

def reframe (x : Gathered) : Frame :=
  let a := x.1.1
  (((a.1,a.2.1,a.2.2.1,x.2.2),x.2.1,x.1.2),a.2.2.2)

def finish (x : Emitted) : Input × Output :=
  let a := x.1.1
  ((a.2.1,a.1.1,a.1.2.1,a.1.2.2.1,a.1.2.2.2,x.2),x.1.2)

def localInput (x : Input) : LocalEmitWords.Input :=
  (reframe ((incidentInput x,IncidentWords.output (incidentInput x)),(x.1,x.2.2.2.2.1))).1

def output (x : Input) : Output := LocalEmitWords.output (localInput x)

noncomputable def initialRegion : VerifiedRegion initialFrame := verified_action(initialFrame)
noncomputable def reframeRegion : VerifiedRegion reframe := verified_action(reframe)
noncomputable def finishRegion : VerifiedRegion finish := verified_action(finish)

noncomputable def region : VerifiedRegion (fun x : Input => (x,output x)) :=
  ((((initialRegion.thenDo (IncidentWords.region.first Extra)).thenDo reframeRegion).thenDo
    (LocalEmitWords.region.first IncidentWords.Table)).thenDo finishRegion).congr (fun _ => rfl)

def work (x : Input) : Nat := IncidentWords.work (incidentInput x)+LocalEmitWords.work (localInput x)+3

theorem region_cost (x : Input) : region.plan.cost x=work x := by
  change 1+IncidentWords.work (incidentInput x)+1+LocalEmitWords.region.plan.cost (localInput x)+1=_
  rw [LocalEmitWords.region_cost]
  unfold work
  omega

def batch (x : Input) : PatchBatch.Input := (LocalEmitWords.batchInput (localInput x)).1

theorem batch_eq (x : Input) : batch x =
    (x.2.1,x.1.1,Members.base x.2.1 (Members.current x.2.2.1) x.2.2.2.2.1,
      IncidentWords.output (incidentInput x)) := rfl

theorem work_eq (x : Input) : work x = 2*IncidentWords.volume (incidentInput x)+
    16*IncidentWords.count (incidentInput x)+5*x.2.2.2.2.1.length+PatchBatch.work (batch x)+26 := by
  unfold work
  rw [LocalEmitWords.work_eq]
  change IncidentWords.work (incidentInput x)+
      (MemberWords.work (localInput x).1+PatchBatch.work (batch x)+
        3*(IncidentWords.output (incidentInput x)).length+8)+3=_
  unfold IncidentWords.work MemberWords.work MemberWords.count
  change 2*IncidentWords.volume (incidentInput x)+13*IncidentWords.count (incidentInput x)+5+
    (5*x.2.2.2.2.1.length+10+PatchBatch.work (batch x)+3*(IncidentWords.output (incidentInput x)).length+8)+3=_
  have h : (IncidentWords.output (incidentInput x)).length=IncidentWords.count (incidentInput x) := by
    simp [IncidentWords.output]
  rw [h]
  omega

/-- For the exact static packing of the source column rows, the
compiled result agrees with LocalBlock.emit, for any response. -/
theorem output_of (pt : PriceTable) (n : Nat) (z : Mutable) (ans : List Parts)
    (ms : List Members.Member) (cols : List Incident.Column) :
  output (pt,n,z,ans,ms,IncidentWords.tableOf cols)=LocalBlock.emit pt n (ms,cols) z ans := by
  change LocalEmitWords.output ((n,z,ans,ms),pt,IncidentWords.output (n,z,ans,IncidentWords.tableOf cols))=_
  rw [IncidentWords.output_of]
  exact LocalEmitWords.output_eq pt n z ans ms cols

theorem work_of (pt : PriceTable) (n : Nat) (z : Mutable) (ans : List Parts)
    (ms : List Members.Member) (cols : List Incident.Column) :
    work (pt,n,z,ans,ms,IncidentWords.tableOf cols)=
      2*(cols.map (fun c=>c.2.2.length)).sum+16*cols.length+5*ms.length+
        PatchBatch.work (n,pt.1,Members.base n (Members.current z) ms,Incident.items n z ans cols)+26 := by
  rw [work_eq,batch_eq]
  change 2*IncidentWords.volume (n,z,ans,IncidentWords.tableOf cols)+
    16*IncidentWords.count (n,z,ans,IncidentWords.tableOf cols)+5*ms.length+
      PatchBatch.work (n,pt.1,Members.base n (Members.current z) ms,IncidentWords.output (n,z,ans,IncidentWords.tableOf cols))+26=_
  rw [IncidentWords.volume_of,IncidentWords.output_of]
  simp [IncidentWords.count,IncidentWords.tableOf]

theorem word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
  ⟨fun (x : Input) (y : Input × Output) => y=(x,output x)⟩ (fun x => C*total work x) := by
  obtain ⟨C,h⟩ := region.word
  exact ⟨C,by simpa only [show region.plan.cost=work from funext region_cost] using h⟩
#machine_check word

end BlockFlow.Ipm.Nonlinear.Words.Runtime.LocalEmitWords.Packed
