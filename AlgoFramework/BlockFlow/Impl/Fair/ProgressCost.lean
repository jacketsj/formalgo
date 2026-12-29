import BlockFlow.Impl.Fair.ProgressPlan

/-! # Sparse construction charges

The input arrays bound both selected lengths before any arithmetic.
Keep the actual expansion volume in the transpose charge, including
for an inconsistent table on a failing path.
-/

namespace BlockFlow.Impl.Fair.ProgressWords
open Engine Engine.Library MachineKit.Control

def prepPrice (x : Raw) :=
  let n := x.1.1.length
  let m := x.1.2.length
  15*(n+m)+3*(x.2.1.1.length+x.2.2.1.length)+6*x.2.1.2.1+3*x.2.2.2.1+76

def budget (x : Raw) := prepPrice x + SegmentTranspose.work (prepare x).1

theorem vertex_bound (x : Raw) : (CutIndices.vertices x.1).length ≤ x.1.1.length :=
  (List.length_filter_le _ _).trans (by simp [CutIndices.nodeCount])

theorem edge_bound (x : Raw) : (CutIndices.boundary x.1).length ≤ x.1.2.length :=
  (List.length_filter_le _ _).trans (by simp [CutIndices.edgeCount])

theorem prep_price (x : Raw) : prepPlan.cost x ≤ prepPrice x := by
  let z := extract x
  change CutIndices.plan.cost x.1 + 1 +
    (PrependSegment.plan.cost z.1.1 + PrependSegment.plan.cost z.1.2) +
      (1 + SegmentLayout.csrPlan.cost (PrependSegment.table z.1.1) + 1) ≤ _
  rw [PrependSegment.price,PrependSegment.price,SegmentLayout.csr_price]
  have hc := CutIndices.price x.1
  have hv := vertex_bound x
  have he := edge_bound x
  simp only [CutIndices.work,CutIndices.nodeCount,CutIndices.edgeCount] at hc
  simp only [z,extract,PrependSegment.work,PrependSegment.rows,PrependSegment.size,
    PrependSegment.table,prepPrice]
  omega

theorem solves : program.kernel.Solves (fun x y => y = output x) budget := by
  apply program.correct.bound
  intro x
  change prepPlan.cost x + SegmentTranspose.plan.cost (prepare x).1 ≤ _
  rw [SegmentTranspose.price]
  exact Nat.add_le_add (prep_price x) le_rfl

theorem dims (x : Raw) :
    let y := (prepare x).1
    y.1 = x.1.1.length ∧ y.2.1 = x.2.1.2.1+1 ∧ y.2.2.1.length = x.2.1.2.1+1 ∧
      y.2.2.2.length ≤ x.1.1.length + x.2.1.1.length := by
  simp only [prepare,organize,position,SegmentLayout.csr,List.length_map,List.length_range,
    rearrange,put,extract,PrependSegment.table,PrependSegment.rows,PrependSegment.size]
  exact ⟨trivial,trivial,trivial,Nat.add_le_add_right (vertex_bound x) _⟩

end BlockFlow.Impl.Fair.ProgressWords
