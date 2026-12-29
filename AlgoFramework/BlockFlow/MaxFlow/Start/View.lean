import BlockFlow.MaxFlow.HierarchyDecision
import BlockFlow.MaxFlow.Start.Cost
import BlockFlow.Impl.Stage.SeedEval
import BlockFlow.Ipm.Driver.Controller

/-!
# The starting frame of a threshold problem

The reduction has one edge per load coordinate, unit coefficients,
unit multiplicity and zero lower bounds. This identifies its lifted
state with the arrays of the half-integral initialization routine.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Ipm.Driver BlockFlow.Ipm.Start BlockFlow.Impl BlockFlow.Impl.Stage

variable (F : ℕ) (hcap : ∀ e, 0 < P.cap e)

-- Sketch: The identity group map leaves precisely the chosen edge in the sum.
theorem reduced_load (f : Fin P.redEdges → ℝ) : (P.reduced F hcap).load f = f := by
  change (fun j : Fin P.redEdges => ∑ e with e = j, (1 : ℝ) * (f e - 0)) = f
  funext j
  have he : Finset.univ.filter (fun e : Fin P.redEdges => e = j) = {j} := by ext; simp
  rw [he]
  simp

-- Sketch: Each group contains its own index.
theorem reduced_size (j : Fin P.redEdges) : (P.reduced F hcap).groupSize j = 1 := by
  change (Finset.univ.filter (fun e : Fin P.redEdges => e = j)).card = 1
  have he : Finset.univ.filter (fun e : Fin P.redEdges => e = j) = {j} := by ext; simp
  rw [he, Finset.card_singleton]

-- Sketch: Insert the reduced coordinate identities into the stage
-- penalties and into the three primal components.
theorem startView_eq (hF : F ≤ P.capSum) :
    startView P.n (P.reduced F hcap).upper (P.start F)
      ((P.reduced F hcap).totalCost (P.start F)) =
    (P.thresholdProblem F hF hcap).initial := by
  let I := P.reduced F hcap
  have hl : I.lower = fun _ => 0 := rfl
  change startView I.n I.upper (P.start F) (I.totalCost (P.start F)) =
    view (startPoint (chosenSchedule I (P.start F) 1 P.decisionScale) (liftStart I (P.start F)))
  have hm : ∀ j, I.groupSize j = 1 := P.reduced_size F hcap
  have hz : I.load (P.start F) = P.start F := P.reduced_load F hcap _
  simp only [view, startPoint, enterStage, Schedule.stage_initial, chosenSchedule,
    startStage, Layout.stage, Layout.point, liftStart, BlockInstance.mult,
    BlockInstance.mkCoord,
    hz, hm, hl, startView, sub_zero, Nat.cast_one, mul_one]
  rfl

end BlockFlow.MaxFlow.Input
