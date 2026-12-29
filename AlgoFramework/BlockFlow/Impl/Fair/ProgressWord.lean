import BlockFlow.Impl.Fair.ProgressCost
import BlockFlow.Impl.Fair.ProgressCode

/-! Uniform word program for extending the three sparse routing views. -/

namespace BlockFlow.Impl.Fair.ProgressWords
open Engine Engine.Library MachineKit.Control

def volume (x : Raw) := FamilyTranspose.volume (prepare x).1

-- Sketch: On arbitrary inputs every query is clamped to the full
-- physical payload. Only this coarse envelope uses their product.
instance volume_growth : Growth volume := by
  let f (x : Raw) := (x.2.1.2.1+1)*(x.1.1.length+x.2.1.1.length)
  haveI : Growth f := by unfold f; infer_instance
  apply Growth.of_le (g := f)
  intro x
  have hu := FlatRuns.Expand.volume_le (FamilyTranspose.expandInput (prepare x).1)
  simp only [FamilyTranspose.expandInput,FamilyTranspose.table,FamilyTranspose.queries,
    FlatRuns.Expand.len,List.length_map,List.length_range,FamilyTranspose.cutCount] at hu
  obtain ⟨_,h,_,hl⟩ := dims x
  refine hu.trans ?_
  rw [h]
  exact Nat.mul_le_mul_left _ hl

instance : Growth prepPrice := by unfold prepPrice; dsimp only; infer_instance

attribute [charge_atom] budget
set_option synthInstance.maxSize 16384 in
set_option synthInstance.maxHeartbeats 2000000 in
-- Resolve polynomial terms for both projected membership tables.
instance : Growth budget := by
  unfold budget SegmentTranspose.work FamilyTranspose.work
    FamilyTranspose.keyBound FamilyTranspose.radix FamilyTranspose.cutCount
    FamilyTranspose.vertexCount
  simp only [(dims _).1,(dims _).2.1,(dims _).2.2.1,← volume.eq_def]
  infer_instance

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.ProgressWords
