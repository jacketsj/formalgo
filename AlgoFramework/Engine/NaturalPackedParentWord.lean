import Engine.NaturalPackedParentWork
import Engine.NaturalParentRanks
import Engine.NaturalParentEdgesWord
import Engine.NaturalParentGeometry
import Engine.NaturalParentCutWord
import MachineKit.Retain
import MachineKit.MobileSecond

/-! The packed-parent controller keeps all source data resident
through the rank, incidence, geometry, restriction, and clear
regions. The Mobile composition moves only layout handles at
region boundaries. Its word theorem uses the selected-volume
work expression proved for the source plan. -/

namespace Engine.NaturalPackedParent

open Engine Engine.Library MachineKit.Control

private def coarse (x : Input) : Nat :=
  let ev := 2*active x*(incidence x).2.length
  let cv := active x*(memberships x).2.length
  let k := u x*(size x+3)+(size x+3)
  9*ev+((k.log2+1)*(5*cv+18)+((u x).log2+1)*(5*cv+18)+42*cv+14*active x+133)+33*active x+50

-- Sketch: Each requested CSR row is clipped to its physical
-- source payload. The coarse growth witness uses those lengths;
-- the actual work retains the sharper selected-volume counts.
instance : Growth work := by
  haveI : Growth active := by unfold active vertices; infer_instance
  haveI : Growth size := by
    unfold size
    haveI : Growth n := by unfold n; infer_instance
    exact Growth.min
  haveI : Growth u := by unfold u; infer_instance
  haveI : Growth (fun x => (incidence x).2.length) := by unfold incidence; infer_instance
  haveI : Growth (fun x => (memberships x).2.length) := by unfold memberships; infer_instance
  letI : Growth coarse := by
    unfold coarse
    dsimp only
    infer_instance
  exact Growth.of_le (g := coarse) (by
    intro x
    have he := FlatRuns.Expand.volume_le (NaturalParentEdges.expandInput (edgeInput x))
    have he' : NaturalParentEdges.volume (edgeInput x) ≤ 2*active x*(incidence x).2.length := by
      simpa [NaturalParentEdges.volume,FlatRuns.Expand.len,NaturalParentEdges.expandInput,NaturalParentEdges.queries,
        NaturalParentEdges.queryCount,NaturalParentEdges.vertices,NaturalParentEdges.csr,edgeInput,active] using he
    have hc := FlatRuns.Expand.volume_le (NaturalParentCuts.expandInput (cutInput x))
    have hc' : NaturalParentCuts.volume (cutInput x) ≤ active x*(memberships x).2.length := by
      simpa [NaturalParentCuts.volume,FlatRuns.Expand.len,NaturalParentCuts.expandInput,NaturalParentCuts.queries,
        NaturalParentCuts.active,NaturalParentCuts.vertices,NaturalParentCuts.members,cutInput,active] using hc
    unfold work coarse NaturalParentCuts.fullWork NaturalParentCuts.work
    change 9*NaturalParentEdges.volume (edgeInput x)+
      (((u x*(size x+3)+(size x+3)).log2+1)*(5*NaturalParentCuts.volume (cutInput x)+18)+
        ((u x).log2+1)*(5*NaturalParentCuts.volume (cutInput x)+18)+36*NaturalParentCuts.volume (cutInput x)+
        14*active x+100+6*NaturalParentCuts.volume (cutInput x)+33)+33*active x+50 ≤ _
    have h₀ := Nat.mul_le_mul_left (((u x*(size x+3)+(size x+3)).log2)+1)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hc') 18)
    have h₁ := Nat.mul_le_mul_left ((u x).log2+1)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hc') 18)
    dsimp only
    omega)

attribute [charge_atom] work

noncomputable def markTree : InvariantProgram markPlan.kernel :=
  .thenDo (.infer _) (InvariantProgram.retainSecond NaturalParentRanks.markCode NaturalParentRanks.markTree Static)

noncomputable def edgeTree : InvariantProgram edgePlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain NaturalParentEdges.code NaturalParentEdges.tree EdgeSaved)) (.infer _)

noncomputable def geoTree : InvariantProgram geoPlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain NaturalParentGeometry.code NaturalParentGeometry.tree GeoSaved)) (.infer _)

noncomputable def cutTree : InvariantProgram cutPlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain NaturalParentCuts.fullCode NaturalParentCuts.fullTree CutSaved)) (.infer _)

noncomputable def clearTree : InvariantProgram clearPlan.kernel := .infer _

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo markTree edgeTree) geoTree) cutTree) clearTree

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 16384 in
-- Compose the four retained subregions and final clear pass.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end Engine.NaturalPackedParent
