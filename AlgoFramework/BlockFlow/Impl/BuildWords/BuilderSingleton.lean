import BlockFlow.Impl.BuildWords.BuilderExact
import BlockFlow.Impl.Finite.OuterBuilderRecords

/-! The actual reduced singleton layout identifies its block and
coordinate numbering on every source occurrence. Thus the physical
row table already visits the original serializer's coordinate rows
in exactly the requested block order. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine BlockFlow.Spec
open BlockFlow.Impl.Finite.Serialization
variable {n m L : Nat} (x : IpmIn ℚ n m m L m)

private theorem cut_same (k : Fin L) (e : CutEvents.Event n m) :
    (RecordSpecs.cutEntry x k e).block=(RecordSpecs.cutEntry x k e).coord := by
  unfold RecordSpecs.cutEntry CutEvents.coord CutEvents.block
  cases finSumFinEquiv.symm e.1 <;> rfl

private theorem entry_same (h : x.blockOf=id) (r : RecordSpecs.Entry m m L m)
    (hr : r∈RecordSpecs.entries x) : r.block=r.coord := by
  unfold RecordSpecs.entries at hr
  rcases List.mem_append.mp hr with hr|hr
  · rcases List.mem_append.mp hr with hr|hr
    · obtain ⟨k,_,hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hr
      exact cut_same x k e
    · obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hr
      rfl
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    simp [RecordSpecs.loadEntry,h,l3a_bLoad,l3a_cLoad]

/-- Identity group and inverse maps give the required row relation
without any numerical feasibility or hierarchy quality premise. -/
theorem singleton_rowRelation (h : x.blockOf=id) (hi : x.blockInv=id) : RowRelation x := by
  intro r hr i
  rw [entry_same x h r hr,coordOfBlock_id x hi]
  rfl

end BlockFlow.Impl.BuildWords.BuilderFrame

namespace BlockFlow.MaxFlow.Input
open BlockFlow.Impl BlockFlow.Impl.BuildWords
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Serialization
open Engine Engine.Library BlockFlow.Gen

variable (P : Input)

/-- The actual reduced family input has the required physical row
relation because both group maps are the identity. -/
theorem familyInput_rowRelation {L : Nat} (b : P.Setup) (S a : Nat) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges)
    (rows : Vector (List (Fin (P.n+P.redEdges))) L) :
    BuilderFrame.RowRelation (P.familyInput b S a c q rows) := by
  apply BuilderFrame.singleton_rowRelation
  · unfold familyInput rationalInput rationalIndexPlan
    rw [Layout.indexPlan_value]
    rfl
  · exact P.familyInput_blockInv b S a c q rows

end BlockFlow.MaxFlow.Input
