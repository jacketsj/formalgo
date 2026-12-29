import Engine.Library.ForestWords.Repair
import BlockFlow.Gen.ForestRoute.Words.ResidualCorrect
import BlockFlow.Gen.ForestRoute.Words.RouteCorrect
import BlockFlow.Gen.ForestRoute.RepairPlan

/-! Complete physical common-denominator repair agrees with
the source's parent/order forest repair, including arbitrary
represented signed flows. The numerical cap is the explicit
bound on the initial residual mass. -/

namespace BlockFlow.Gen.ForestRoute.Words
open Engine Engine.Library Engine.FixedGrid BlockFlow.Gen.BinaryRounding

variable {n m : ℕ}

/-- Exact signed addition pass on two represented vectors. -/
-- Sketch: Output has the first array's length and decodes the
-- sum of the two source entries at each actual edge index.
theorem add_output_rep {a b : List Parts} {M Z : Vector ℤ m}
    (hM : IntVectorRep a M) (hZ : IntVectorRep b Z) :
    IntVectorRep (ForestWords.Add.output (a,b)) (addCorrectionPlan M Z).value := by
  refine ⟨(ForestWords.Add.output_length (a,b)).trans hM.length,?_⟩
  intro e
  rw [ForestWords.Add.output_entry (a,b) e.val (hM.length ▸ e.isLt)]
  unfold ForestWords.Add.entry
  rw [integer_add,hM.entry e,hZ.entry e]
  exact (congrFun (addCorrectionPlan_value M Z) e).symm

/-- Raw repair input carrying actual graph, signed integer
flow and demand, and the explicit public accumulator cap. -/
def repairInput (x : Euler.Input n m) (M : Vector ℤ m) (D : Vector ℤ n) (cap : ℕ) :
    ForestWords.Repair.Input :=
  (sourceGraph x,List.ofFn (fun e : Fin m => integerParts M[e.val]),
    List.ofFn (fun v : Fin n => integerParts D[v.val]),cap)

/-- Exact physical routed correction from the actual residual
array and the actual discovered parent/postorder table. -/
-- Sketch: The residual computation and forest traversal both
-- have exact source bridges. Apply the raw route simulation
-- directly to the observed residual array.
theorem repair_correction (x : Euler.Input n m) (M : Vector ℤ m) (D : Vector ℤ n) (cap : ℕ)
    (hb : 2*absMass (residualPlan x M D).value≤(cap:ℤ)) :
    IntVectorRep (ForestWords.Repair.correction (repairInput x M D cap))
      (routePlan x (Discovery.represent x) (residualPlan x M D).value).value := by
  let p := Discovery.represent x
  let r := ForestWords.Residual.output (residualInput x M D)
  let d := (residualPlan x M D).value
  let s : RouteState n m := ⟨d,Vector.replicate m 0⟩
  have hs : RouteRep (r,List.replicate m (0,0)) s :=
    ⟨residual_output x M D,IntVectorRep.zeros m⟩
  have hr := (routeFold_rep x p p.vertices _ s hs cap hb).correction
  unfold ForestWords.Repair.correction ForestWords.Repair.routingInput ForestWords.Repair.forest
  change IntVectorRep (ForestWords.Route.output ((ForestWords.graphOutput (sourceGraph x)).2,
    (ArcRowsWords.sourceInput x,(ForestWords.graphOutput (sourceGraph x)).1,cap),r)) _
  rw [graph_output]
  exact hr

/-- End-to-end exact physical forest repair from the actual
original graph and stored numerator vectors. -/
-- Sketch: The routed correction agrees with the source; add
-- it through the actual primitive indexed pass.
theorem repair_output (x : Euler.Input n m) (M : Vector ℤ m) (D : Vector ℤ n) (cap : ℕ)
    (hb : 2*absMass (residualPlan x M D).value≤(cap:ℤ)) :
    IntVectorRep (ForestWords.Repair.output (repairInput x M D cap))
      (repairPlan x (Discovery.represent x) M D).value :=
  add_output_rep (IntVectorRep.ofVector M) (repair_correction x M D cap hb)

end BlockFlow.Gen.ForestRoute.Words
