import BlockFlow.Impl.Fair.StepSource

/-! # The fixed charges in one residual step

Only the route itself depends on the current cut. Every retained
array copy is accounted for, including both sparse payloads.
-/

namespace BlockFlow.Impl.Fair.StepWords
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen WeightLoop

variable {n m L D d w l r : ℕ} (p : Data n m L) (a : IterationData ℚ n m)

namespace Data

def copies := 7*(n+3*m+2*L+p.rows.vertexSize+p.rows.edgeSize)+43

theorem copy_price : ClonePlan.work (splitData (wait (p.probed a))).1 = p.copies := by
  have hv := SegmentSums.payload (Buckets.row p.rows.vertices)
  have he := SegmentSums.payload (Buckets.row p.rows.edges)
  rw [DynamicRoute.vertex_count] at hv
  rw [DynamicRoute.edge_count] at he
  simp only [splitData,wait,probed,input,ResidualBoxWords.input,ProgressWords.raw,
    ProgressWords.input,CMGPrep.EndpointCells.graphEdges,SweepWords.marks,Solve.segments,
    ClonePlan.work_prod,ClonePlan.work_list,ClonePlan.work_nat,List.length_ofFn,List.length_map,
    Vector.length_toList,hv,he,copies]
  ring

def preparation := 1 + (24*(p.W+1)+3*n+78) + 1 + p.copies + 1

theorem prep_price : prepPrice (p.probed a) = p.preparation := by
  rw [prepPrice,target_eq,TargetWords.price,copy_price,preparation]

def advancePrice := 1 + max (24*(p.W+1)+77 + m*(24*(p.W+1)+75))
  (6*n+2*m*(24*(p.W+1)+75)+22)

theorem advance_price :
    AdvanceWords.work (routed (p.request a,p.extra a)).1 = p.advancePrice :=
  AdvanceWords.price p.graph a (p.box a) (p.residual a/2) (p.reply a)

def fixedPrice (route : ℕ) := (m*(120*(p.W+1)+401) + 42) +
  (1 + max 1 (p.preparation + (route + 1 + p.advancePrice + 1)))

end Data

theorem Live.price {p : Data n m L} {a : IterationData ℚ n m}
    (h : Live p a D d w l) (v : Valid p l r) :
    work (p.input a) = p.fixedPrice (DynamicRoute.work (p.request a)) := by
  have hs : ResidualPrep.work (p.input a).1 = m*(120*(p.W+1)+401) + 42 :=
    (h.prep v).price p.graph a.cut
  rw [work,hs,h.test_eq v,finishPrice,h.ready_eq v,Data.prep_price,routePrice,Data.advance_price]
  rfl

end BlockFlow.Impl.Fair.StepWords
