import BlockFlow.MaxFlow.GridWords.Attempt
import BlockFlow.MaxFlow.GridAttemptPlan
import BlockFlow.Gen.GridCertificate.Words.Correct
import BlockFlow.Gen.ForestRoute.Words.RepairCorrect
import BlockFlow.Gen.ForestRoute.Words.GraphIndependent

/-! Exact physical outward attempt correspondence. The all-enabled
primitive DFS discovers the same spanning forest as the source.
The actual repaired signed numerator and both final integer
certificate flags agree with the represented grid attempt. -/

namespace BlockFlow.MaxFlow.GridWords
open Engine Engine.Library Engine.FixedGrid BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRoute BlockFlow.Ipm.Driver

variable (P : BlockFlow.MaxFlow.Input)

/-- Raw canonical source arrays and the explicit routing cap. -/
def source (data : P.ExactGridData) (M : Vector ℤ P.redEdges) (Q : Vector ℤ P.n) (cap : ℕ) : Input :=
  (ArcRowsWords.sourceInput data.graph,data.denom,
    List.ofFn (fun v : Fin P.n => integerParts data.demand[v.val]),
    List.ofFn (fun e : Fin P.redEdges => integerParts data.lower[e.val]),
    List.ofFn (fun e : Fin P.redEdges => integerParts data.upper[e.val]),
    List.ofFn (fun e : Fin P.redEdges => integerParts data.cost[e.val]),
    List.ofFn (fun e : Fin P.redEdges => integerParts M[e.val]),
    List.ofFn (fun v : Fin P.n => integerParts Q[v.val]),cap)

/-- Primitive all-enabled mask is the exact source spanning
traversal input, including its original ordered endpoints. -/
-- Sketch: Its actual mask array contains one at every declared edge.
theorem source_repairInput (data : P.ExactGridData) (M : Vector ℤ P.redEdges) (Q : Vector ℤ P.n) (cap : ℕ) :
    repairInput (source P data M Q cap)=Words.repairInput
      (Discovery.allInput data.graph) M data.demand cap := by
  have hm : List.replicate P.redEdges (1:ℕ)=(Words.sourceGraph (Discovery.allInput data.graph)).2 := by
    unfold Words.sourceGraph
    rw [←List.ofFn_const]
    congr 1
    funext e
    simp [Discovery.allInput,Euler.Input.use]
  change ((ArcRowsWords.sourceInput data.graph,List.replicate P.redEdges 1),
    List.ofFn (fun e : Fin P.redEdges => integerParts M[e.val]),
    List.ofFn (fun v : Fin P.n => integerParts data.demand[v.val]),cap)=_
  rw [hm]
  rfl

-- Sketch: Both original endpoint tables coincide after turning
-- on the spanning mask, so residual and postorder arithmetic
-- are independent of that mask.
theorem source_shifted (data : P.ExactGridData) (M : Vector ℤ P.redEdges) (Q : Vector ℤ P.n) (cap : ℕ)
    (hb : 2*absMass (residualPlan data.graph M data.demand).value≤(cap:ℤ)) :
    IntVectorRep (shifted (source P data M Q cap))
      (BlockFlow.Gen.ForestRoute.repairPlan data.graph (Discovery.spanPlan data.graph).value M data.demand).value := by
  unfold shifted
  rw [source_repairInput,Discovery.spanPlan_value]
  have hg : (Discovery.allInput data.graph).graph=data.graph.graph := rfl
  rw [←repairPlan_graph hg]
  apply Words.repair_output
  simpa only [residualPlan_graph hg] using hb

/-- The physically repaired and lower-shifted flow represents
the exact certificate input returned by the source grid plan. -/
-- Sketch: Apply actual signed array addition to the observed
-- repaired numerator and the retained lower numerator.
theorem source_certificate (data : P.ExactGridData) (M : Vector ℤ P.redEdges) (Q : Vector ℤ P.n) (cap : ℕ)
    (hb : 2*absMass (residualPlan data.graph M data.demand).value≤(cap:ℤ)) :
    BlockFlow.Gen.GridCertificate.Words.Rep (certificate (source P data M Q cap))
      (P.gridAttemptPlan data M Q).value.cert := by
  have hs := source_shifted P data M Q cap hb
  have hL := IntVectorRep.ofVector data.lower
  have hsum := Words.add_output_rep hL hs
  simp only [P.gridAttemptPlan_cert,P.gridCertPlan_value]
  refine ⟨rfl,rfl,?_,IntVectorRep.ofVector _,IntVectorRep.ofVector _,IntVectorRep.ofVector _⟩
  exact hsum

/-- The complete actual physical test returns exactly the
source integer gap, objective, excess and both flags. -/
-- Sketch: The full retained certificate input represents the
-- source, so consume the exact primitive certificate theorem.
theorem source_output (data : P.ExactGridData) (M : Vector ℤ P.redEdges) (Q : Vector ℤ P.n) (cap : ℕ)
    (hb : 2*absMass (residualPlan data.graph M data.demand).value≤(cap:ℤ)) :
    let y := output (source P data M Q cap)
    let a := (P.gridAttemptPlan data M Q).value
    BlockFlow.Gen.GridCertificate.Words.Rep y.1 a.cert ∧
      BlockFlow.Gen.GridCertificate.Words.ResultRep y.2 a.test := by
  have h := source_certificate P data M Q cap hb
  refine ⟨h,?_⟩
  rw [P.gridAttemptPlan_test]
  exact BlockFlow.Gen.GridCertificate.Words.output_rep h

end BlockFlow.MaxFlow.GridWords
