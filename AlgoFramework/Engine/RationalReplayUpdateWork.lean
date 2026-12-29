import Engine.RationalReplayUpdatePlan
import Engine.RationalScatterFoldBounds

/-! # Work and live field bounds for a complete replay update

The three indexed scatter regions preserve the coordinate count.
A guarded replacement cannot increase a field above the public
cap; all untouched fields retain the input bound. This controls
the floor batch's input metric as well as each guarded query.
-/

namespace Engine.RationalWords.ReplayUpdate

open Formalgo.Lib.IR

def afterBase (x : Input) : BaseOut := baseStage (deltaStage x)
def afterPack (x : Input) : PackOut := packStage (afterBase x)
def afterEndpoint (x : Input) : EndpointOut := endpointStage (afterPack x)
def afterDiv (x : Input) : DivOut := divStage (afterEndpoint x)
def floorInput (x : Input) : FloorFold.Input := floorPrepare (afterDiv x)

-- Sketch: Delta allocation has the declared record count, and
-- packing emits one record at each of the same indices.
theorem delta_count (x : Input) : (deltaStage x).1.2.length = edges x := by
  unfold deltaStage RowBatch.build
  rw [RowBatch.output_rows]
  · simp [deltaPrepare,RowBatch.allocated]
  · simp [RowBatch.allocated,deltaPrepare]

theorem packed_count (x : Input) : (afterPack x).1.1.length = edges x := by
  simp [afterPack,afterBase,packStage,packPrepare,baseStage,basePrepare,
    deltaStage,RowBatch.build,RowBatch.output,deltaPrepare,ReplayPack.output,ReplayPack.records,RowBatch.allocated]

-- Sketch: Each of the three mutable table scans preserves its
-- input row count exactly, including malformed input lengths.
theorem base_count (x : Input) : (afterBase x).1.2.2.length = (old x).length := by
  unfold afterBase baseStage ZipFold.output
  rw [ScatterFold.output_length]
  rfl

theorem endpoint_count (x : Input) : (afterEndpoint x).1.2.2.length = (old x).length := by
  unfold afterEndpoint endpointStage EndpointFold.output
  rw [ScatterFold.output_length]
  exact base_count x

theorem floor_count (x : Input) : (floorInput x).2.2.length = (old x).length := by
  change (afterDiv x).1.2.2.length = _
  unfold afterDiv divStage ZipFold.output
  rw [ScatterFold.output_length]
  exact endpoint_count x

-- Sketch: Every phase uses the retained public cap and a fixed
---width replacement. Apply the all-path scatter field bound
-- successively to the base, endpoint, and division arrays.
theorem floor_fields (x : Input) (B : Nat) (hc : Guard.cap (cap x) ≤ B)
    (h : ∀ a ∈ old x, WordMetric.Fits B a) :
    ∀ a ∈ (floorInput x).2.2, WordMetric.Fits B a := by
  have hB : ∀ a ∈ (afterBase x).1.2.2, WordMetric.Fits B a := by
    unfold afterBase baseStage ZipFold.output
    apply ScatterFold.output_fields
    · exact hc
    · exact h
  have hE : ∀ a ∈ (afterEndpoint x).1.2.2, WordMetric.Fits B a := by
    unfold afterEndpoint endpointStage EndpointFold.output
    apply ScatterFold.output_fields
    · exact hc
    · exact hB
  change ∀ a ∈ (afterDiv x).1.2.2, WordMetric.Fits B a
  unfold afterDiv divStage ZipFold.output
  apply ScatterFold.output_fields
  · exact hc
  · exact hE

-- Sketch: Read the natural header fields and the old coordinate
-- list from the source code metric.
theorem input_fields {x : Input} {B : Nat} (h : inputMetric x ≤ B) :
    cap x ≤ B ∧ grid x ≤ B ∧ (old x).length ≤ B ∧
      ∀ a ∈ old x, WordMetric.Fits B a := by
  have hf : WordMetric.Fits B x := fun e he => (WordMetric.fits_metric x e he).trans h
  obtain ⟨hcap,h⟩ := (WordMetric.prod_iff _ _ _).mp hf
  obtain ⟨hgrid,h⟩ := (WordMetric.prod_iff _ _ _).mp h
  obtain ⟨_,h⟩ := (WordMetric.prod_iff _ _ _).mp h
  obtain ⟨_,h⟩ := (WordMetric.prod_iff _ _ _).mp h
  obtain ⟨_,h⟩ := (WordMetric.prod_iff _ _ _).mp h
  obtain ⟨hold,_⟩ := (WordMetric.prod_iff _ _ _).mp h
  exact ⟨(WordMetric.nat_iff _ _).mp hcap,(WordMetric.nat_iff _ _).mp hgrid,
    (WordMetric.list_iff _ _).mp hold⟩

-- Sketch: Sum the five indexed stages and one terminal floor
-- batch. Charges use exactly n aligned updates, 2m endpoint
-- updates, and m three-request delta slots.
theorem cost_stages (x : Input) :
    plan.cost x ≤ edges x*(5*Guard.work (cap x,0,zero,zero)+29)+
      2*vertices x*(Guard.work (cap x,0,zero,zero)+4)+28+
      vertices x*(FloorGuard.work (cap x,grid x,zero)+4)+5 := by
  let g := Guard.work (cap x,0,zero,zero)
  have hd := ReplayDelta.work_eq (RowBatch.allocated (deltaPrepare x).1)
  have hp := ReplayPack.plan_cost (packPrepare (afterBase x)).1
  have hcount : (packPrepare (afterBase x)).1.2.2.length = edges x := delta_count x
  change 1 + RowBatch.buildWork ReplayDelta.size ReplayDelta.view (deltaPrepare x).1 +
    (1+ZipFold.work (basePrepare (deltaStage x)).1) +
    (1+ReplayPack.plan.cost (packPrepare (afterBase x)).1) +
    (1+EndpointFold.work (endpointPrepare (afterPack x)).1) +
    (1+ZipFold.work (divPrepare (afterEndpoint x)).1) +
    (1+FloorFold.work (floorInput x)+1) ≤ _
  change RowBatch.work ReplayDelta.size ReplayDelta.view (RowBatch.allocated (deltaPrepare x).1) =
    edges x*(3*g+16)+3 at hd
  rw [RowBatch.buildWork,hd]
  change ReplayPack.plan.cost (packPrepare (afterBase x)).1 ≤
    3*edges x+(packPrepare (afterBase x)).1.2.2.length+10 at hp
  rw [hcount] at hp
  change 1+(edges x+1+(edges x*(3*g+16)+3))+
    (1+(vertices x*(g+4)+3))+(1+ReplayPack.plan.cost (packPrepare (afterBase x)).1)+
    (1+(2*edges x*(g+4)+3))+(1+(vertices x*(g+4)+3))+
    (1+(vertices x*(FloorGuard.work (cap x,grid x,zero)+4)+3)+1) ≤ _
  calc
    _ ≤ 1+(edges x+1+(edges x*(3*g+16)+3))+
        (1+(vertices x*(g+4)+3))+(1+(4*edges x+10))+
        (1+(2*edges x*(g+4)+3))+(1+(vertices x*(g+4)+3))+
        (1+(vertices x*(FloorGuard.work (cap x,grid x,zero)+4)+3)+1) := by gcongr <;> omega
    _ = _ := by unfold g; ring

end Engine.RationalWords.ReplayUpdate
