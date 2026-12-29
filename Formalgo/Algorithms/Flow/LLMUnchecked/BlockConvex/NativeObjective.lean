import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Circuits
import BlockFlow.Applications.Circuit.AggregateFlow
import BlockFlow.Ipm.Nonlinear.Native.ObjectiveRun

set_option linter.all false

/-! # A real RAM routine for the objective and all its load derivatives

There is one control graph for all network and circuit sizes. The
flat input contains the four edge columns, workspace and the packed
sum circuit. Its construction is separate from this execution bound.
The load vector is computed from the original flow. -/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow Applications Circuit Gen.Curvature Ipm.Nonlinear.Native
open Engine.NativeReal

/-- Actual real RAM instructions from packed input through the
forward and reverse passes, including all reads and writes. -/
theorem nativeCircuitObjective {n m J K : ℕ} (P : Partition m J K) (N : Network n m)
    (C : ∀ B, BlockCost P.block B) (f : Fin m → ℝ) (hf : N.Interior f) :
    let I := problem P N C
    let c := aggregate C
    let s := 1 + K + ∑ B, (C B).circuit.size
    let input := Objective.source I c f
    let base := Objective.baseAddress I
    input.length ≤ 4*m + 30*s + 6*J + 31 ∧
      ∃ u steps, steps ≤ 31*m + 30*J + 189*s + 7 ∧
        (Objective.code 0).Runs sem (Loads.memory input) u steps ∧
        u.read (Objective.valueCell I c base) = I.objective f ∧
        ∀ j, u.read (Objective.gradientCell I c base j) = costGrad I.totalCost (I.load f) j := by
  intro I c s input base
  have h : I.StrictlyFeasible f := hf
  have hs : c.size = s := aggregate_size C
  obtain ⟨hi,u,w,hw,hr,hv,hg,_⟩ :=
    Objective.native_objective I c f (aggregate_safe C) h.positive
  rw [← hs]
  refine ⟨hi,u,w,hw,hr,hv.trans (aggregate_objective P N C f),?_⟩
  intro j
  exact (hg j).trans (congrFun (aggregate_gradient P N C (I.load f)) j)

end Formalgo.Algorithms.BlockConvexFlow
