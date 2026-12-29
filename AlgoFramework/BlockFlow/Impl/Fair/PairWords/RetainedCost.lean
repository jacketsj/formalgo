import BlockFlow.Impl.Fair.PairWords.Retained
import BlockFlow.Impl.Fair.PairWords.PackedExact

/-! # Exact cost to preserve original graph and membership tables -/

namespace BlockFlow.Impl.Fair.PairWords.Retained
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen WeightLoop

variable {n m L w l r v : ℕ} {p : Data n m L}

def input (p : Data n m L) : Input :=
  let x := Packed.input p
  (p.E,x.2.2.1,x.1,x.2.1,x.2.2.2.1,x.2.2.2.2.2)

def copyPrice (p : Data n m L) := 7*(m+2*L+p.rows.vertexSize+p.rows.edgeSize)+32

theorem request_eq : request (input p) = Packed.input p := rfl
theorem output_eq :
    output (input p) = (Packed.output (Packed.input p),(Packed.input p).1,(Packed.input p).2.1) :=
  rfl

theorem copy_price : ClonePlan.work (stage (input p)).1 = copyPrice p := by
  have hv := SegmentSums.payload (Buckets.row p.rows.vertices)
  have he := SegmentSums.payload (Buckets.row p.rows.edges)
  rw [DynamicRoute.vertex_count] at hv
  rw [DynamicRoute.edge_count] at he
  simp only [stage,input,Packed.input,Front.sourceInput,Front.data,Data.outer,
    Library.ArcRowsWords.sourceInput,Library.NaturalIncidence.Endpoint.finiteInput,
    ProgressWords.raw,Solve.segments,ClonePlan.work_prod,ClonePlan.work_list,
    ClonePlan.work_nat,List.length_ofFn,hv,he,copyPrice]
  ring

theorem work_le (h : Valid p l w l r v) :
    work (input p) ≤ 1+copyPrice p+1+Packed.budget p l v := by
  rw [work,request_eq,copy_price]
  exact Nat.add_le_add_left (Packed.work_le h) _

end BlockFlow.Impl.Fair.PairWords.Retained
