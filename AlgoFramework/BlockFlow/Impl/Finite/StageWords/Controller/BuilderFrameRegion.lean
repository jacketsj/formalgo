import BlockFlow.Impl.Finite.StageWords.Controller.BuilderFrame
import BlockFlow.Impl.Finite.StageWords.Controller.BuilderRowMachine
import MachineKit.VerifiedMoving

/-! Complete independently compiled sparse builder frame.
The original raw point generates each canonical rational row
exactly once. Static singleton memberships and coordinates
are allocated by consecutive fills. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Incidence
open Engine Engine.Library MachineKit.Control

noncomputable def transposePrepCode := compile_invariant_region(InvariantProgram.infer preparePlan.kernel)
def transposePrepFee (x : Input) := 9*x.2.1+9
instance : Growth transposePrepFee := by unfold transposePrepFee; infer_instance
-- Sketch: Both actual row allocations precede their scalar
-- index enumerations and a final constant-size frame action.
theorem transposePrep_cost (x : Input) : preparePlan.cost x ≤ transposePrepFee x := by
  change (x.2.1+1+(2*x.2.1+3))+(2*x.2.1+1+(2*(2*x.2.1)+3))+1 ≤ _
  unfold transposePrepFee
  omega
noncomputable def prepRegion : VerifiedRegion transposeInput :=
  VerifiedRegion.ofBound preparePlan transposePrepCode transposePrepFee transposePrep_cost
noncomputable def transposeRegion : VerifiedRegion FamilyTranspose.output :=
  VerifiedRegion.ofBound FamilyTranspose.plan FamilyTranspose.code FamilyTranspose.work (fun x=>by
    have h := FamilyTranspose.plan_cost x
    unfold FlatRuns.work Compression.work Radix.work Radix.bits FlatRuns.len at h
    change FamilyTranspose.plan.cost x ≤ ((FamilyTranspose.keyBound x).log2+1)*
      (5*((FamilyTranspose.expanded x).2.map (FamilyTranspose.swap x)).length+18)+
      3*((FamilyTranspose.expanded x).2.map (FamilyTranspose.swap x)).length+11+
      (4*((FamilyTranspose.expanded x).2.map (FamilyTranspose.swap x)).length+8)+
      5*((FamilyTranspose.expanded x).2.map (FamilyTranspose.swap x)).length+12+
      16*FamilyTranspose.volume x+14*FamilyTranspose.cutCount x+2*FamilyTranspose.vertexCount x+46 at h
    simpa only [List.length_map,FamilyTranspose.expanded_length,FamilyTranspose.work] using h)
noncomputable def transposeFinish := verified_moving_action(fun z : FamilyTranspose.Input × CSR=>z.2)
noncomputable def region : VerifiedRegion output := (prepRegion.thenDo transposeRegion).thenDo transposeFinish
end BlockFlow.Impl.Finite.Outer.StageWords.Incidence

namespace BlockFlow.Impl.Finite.Outer.StageWords.Frame
open Engine Engine.Library Engine.RationalWords MachineKit.Control
open BlockFlow.Impl.BuildWords
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

noncomputable def vertexRegion : VerifiedRegion (fun x : Boundary.Input=>(x,BuilderRows.vertices x)) :=
  VerifiedRegion.ofPlan BuilderRows.vertexOwned BuilderRows.vertexCode
noncomputable def edgeRegion : VerifiedRegion (fun x : Boundary.Input=>(x,BuilderRows.edges x)) :=
  VerifiedRegion.ofPlan BuilderRows.edgeOwned BuilderRows.edgeCode
noncomputable def groupRegion : VerifiedRegion (fun x : Boundary.Input=>(x,BuilderRows.groups x)) :=
  VerifiedRegion.ofPlan BuilderRows.groupOwned BuilderRows.groupCode
noncomputable def groupsPrep := verified_moving_action(fun z : (Boundary.Input × List BuilderFrame.Edge) × List BuilderFrame.Vertex=>
  (z.1.1,z.1.2,z.2))
noncomputable def rowsFinish := verified_moving_action(fun z : (Boundary.Input × List BuilderFrame.Group) × (List BuilderFrame.Edge × List BuilderFrame.Vertex)=>
  (z.1.1,z.2.2,z.2.1,z.1.2))
noncomputable def rowsRegion : VerifiedRegion (fun x : Boundary.Input=>
    (x,BuilderRows.vertices x,BuilderRows.edges x,BuilderRows.groups x)) :=
  (((vertexRegion.thenDo (edgeRegion.first (List BuilderFrame.Vertex))).thenDo groupsPrep).thenDo
    (groupRegion.first (List BuilderFrame.Edge × List BuilderFrame.Vertex))).thenDo rowsFinish

def incCopy : Algorithm (fun x : Input=>(x.1.1.1.1,x)) :=
  (ClonePlan.plan Input).map (fun z=>(z.1.1.1.1.1,z.2))
def incCopyFee (x : Input) := ClonePlan.work x+1
instance : Growth incCopyFee := by unfold incCopyFee; infer_instance
noncomputable def incCopyCode := compile_moving_region(incCopy.kernel)
noncomputable def incCopyRegion : VerifiedRegion (fun x : Input=>(x.1.1.1.1,x)) :=
  VerifiedRegion.ofBound incCopy incCopyCode incCopyFee (fun _=>le_rfl)
noncomputable def incidenceRegion : VerifiedRegion (fun x : Input=>(inc x,x)) :=
  incCopyRegion.thenDo (Incidence.region.first Input)
noncomputable def rowPrep := verified_moving_action(fun z : Incidence.CSR × Input=>(z.2.1,z.1,z.2.2.1,z.2.2.2))
noncomputable def rowRegion := rowPrep.thenDo (rowsRegion.first Rest)

noncomputable def endsCode := compile_invariant_region(InvariantProgram.infer memberEndsStage.kernel)
noncomputable def idsCode := compile_invariant_region(InvariantProgram.infer memberIdsStage.kernel)
noncomputable def coordsCode := compile_invariant_region(InvariantProgram.infer coordinateStage.kernel)
def endsFee (z : RetainedRows) := 3*Boundary.m z.1.1+4
instance : Growth endsFee := by unfold endsFee Boundary.m; infer_instance
def idsFee (z : EndsFrame) := 3*Boundary.m z.1.1.1+4
instance : Growth idsFee := by unfold idsFee Boundary.m; infer_instance
def coordsFee (z : MemberFrame) := 9*Boundary.m z.1.1.1.1+4
instance : Growth coordsFee := by unfold coordsFee Boundary.m; infer_instance
noncomputable def endsRegion := VerifiedRegion.ofBound memberEndsStage endsCode endsFee (fun x=>by
    change Boundary.m x.1.1+1+(2*Boundary.m x.1.1+3) ≤ endsFee x
    unfold endsFee; omega)
noncomputable def idsRegion := VerifiedRegion.ofBound memberIdsStage idsCode idsFee (fun x=>by
    change Boundary.m x.1.1.1+1+(2*Boundary.m x.1.1.1+3) ≤ idsFee x
    unfold idsFee; omega)
noncomputable def coordsRegion := VerifiedRegion.ofBound coordinateStage coordsCode coordsFee (fun x=>by
    change 3*Boundary.m x.1.1.1.1+1+(2*(3*Boundary.m x.1.1.1.1)+3) ≤ coordsFee x
    unfold coordsFee; omega)
noncomputable def scalarPrep := verified_moving_action(fun z : CoordFrame=>
  ((BuilderRows.frac z.1.1.1.2.2.1.2.2,BuilderRows.frac z.1.1.1.1.1.2.2.2.1),z))
noncomputable def pairCode := compile_invariant_region(InvariantProgram.infer BuilderRows.pairReduce.kernel)
def pairFee (x : BuilderRows.Raw × BuilderRows.Raw) := reduceWork x.1+reduceWork x.2
instance : Growth pairFee := by unfold pairFee reduceWork; infer_instance
noncomputable def pairRegion : VerifiedRegion (fun x : BuilderRows.Raw × BuilderRows.Raw=>(reduce x.1,reduce x.2)) :=
  VerifiedRegion.ofBound BuilderRows.pairReduce pairCode pairFee
    (fun x=>Nat.add_le_add (reducePlan_cost _) (reducePlan_cost _))
noncomputable def scalarRegion := scalarPrep.thenDo (pairRegion.first CoordFrame)
noncomputable def finishRegion := verified_moving_action(fun z : (Words × Words) × CoordFrame=>
      let r := z.2.1.1.1
      let x := r.1.1
      ((Boundary.n x,Boundary.m x,Boundary.m x,r.2.2.2.1.length,Boundary.m x),
        (r.2.2.1.1,((r.2.2.1.2.1,0),1),z.1.1,z.1.2),
        (r.2.1,(z.2.1.1.2,z.2.1.2),r.2.2.2,z.2.2),
        r.1.2.1,r.1.2.2.1,r.1.2.2.2))
/-- Actual physical frame generation from the authoritative
point, stage controls and ordered family. -/
noncomputable def region : VerifiedRegion output :=
  (((((incidenceRegion.thenDo rowRegion).thenDo endsRegion).thenDo idsRegion).thenDo coordsRegion).thenDo
    scalarRegion).thenDo finishRegion

end BlockFlow.Impl.Finite.Outer.StageWords.Frame
