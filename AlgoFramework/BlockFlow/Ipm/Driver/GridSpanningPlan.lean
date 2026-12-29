import BlockFlow.Ipm.Driver.GridRoutePlan
import BlockFlow.Ipm.Driver.SpanningExit
import BlockFlow.Gen.ForestRoute.Discovery.Forest

/-!
# L6: grid exit using weight-free forest discovery

The actual grid-numerator plan discovers a spanning forest
and routes the exact integer residual using its represented
postorder. The selected mathematical edge set is needed only
in the proof. The sufficiently sharp precision makes every
spanning forest admissible for the rounded linear exit.
-/

namespace BlockFlow.Ipm.Driver

open Engine Engine.Library BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRoute BlockFlow.Gen.ForestRouting
open BlockFlow.Ipm.Loop BlockFlow.Ipm.Start BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Certificate

variable {I : BlockInstance}

/-- Actual weight-free spanning-forest discovery and integer
grid-numerator construction. -/
def gridSpanningPlan {n m : ℕ} (x : Euler.Input n m) (M : Vector ℤ m)
    (D : Vector ℤ n) (L : Vector ℤ m) : Charged (Vector ℤ m) :=
  (Discovery.spanPlan x).thenDo fun p =>
    (repairPlan x p M D).thenDo (addCorrectionPlan L)

/-- Proof-only selected forest edge set of the actual DFS plan. -/
noncomputable def gridSpanningForest {n m : ℕ} (x : Euler.Input n m) : Finset (Fin m) :=
  Discovery.selectedEdges (Discovery.spanPlan x).value

/-- The exact represented grid-numerator path has linear total
work, including discovery, forest routing and the lower shift. -/
-- Sketch: Compose the full-graph DFS budget and the represented
-- postorder integer repair budget.
theorem gridSpanningPlan_cost {n m : ℕ} (x : Euler.Input n m) (M : Vector ℤ m)
    (D : Vector ℤ n) (L : Vector ℤ m) :
    (gridSpanningPlan x M D L).cost ≤
      m + 1 + Discovery.workBudget n m + 23 * m + 12 * n := by
  let p := (Discovery.spanPlan x).value
  have hp := (Discovery.spanPlan_correct x).1
  have hh := repairPlan_cost_of_rep hp M D
  change (repairPlan x p M D).cost ≤ 17 * m + 12 * n at hh
  have ha := addCorrectionPlan_cost L (repairPlan x p M D).value
  simp only [gridSpanningPlan, Charged.thenDo_cost, Discovery.spanPlan_cost]
  change m + 1 + Discovery.workBudget n m +
    ((repairPlan x p M D).cost + (addCorrectionPlan L (repairPlan x p M D).value).cost) ≤ _
  omega

/-- The actual plan computes the mathematical grid numerator
for its own discovered spanning forest. -/
-- Sketch: Discover a valid postorder and use its supported
-- exact integer repair theorem.
theorem gridSpanningPlan_correct {x : Euler.Input I.n I.m} (hx : storedGraph x = I.G)
    {s : IpmState I} {R : ℝ} {root : Fin I.n} (input : GridExitInput s R root)
    (M : Vector ℤ I.m) (D : Vector ℤ I.n) (L : Vector ℤ I.m)
    (hM : vectorFn M = input.blendNum) (hD : vectorFn D = input.demandNum)
    (hL : vectorFn L = input.lowerNum)
    (hd : ∃ g : Fin I.m → ℝ, I.G.inflow g = I.shiftedDemand) :
    let F := gridSpanningForest x
    IsForest I.G F ∧ Spans I.G F ∧ vectorFn (gridSpanningPlan x M D L).value = input.flowNum F := by
  let F := gridSpanningForest x
  obtain ⟨hp, hf, hspan⟩ := Discovery.spanPlan_correct x
  change IsForest (storedGraph x) F at hf
  change Spans (storedGraph x) F at hspan
  rw [hx] at hf hspan
  refine ⟨hf, hspan, ?_⟩
  exact gridNumeratorPlan_correct hx hp hf hspan input M D L hM hD hL hd

/-- The actual integer numerator returned by the spanning-forest
grid plan defines a strictly feasible exit with the tightened
certificate gap. -/
-- Sketch: The feasible starting flow proves existence of a
-- shifted-demand witness for the integer repair. The actual
-- DFS forest is spanning, so the weight-free exit theorem applies.
theorem LinearProblem.spanning_grid_plan_correct (d : LinearProblem I)
    {k : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε (.objective k) 0 s)
    {x : Euler.Input I.n I.m} (hx : storedGraph x = I.G)
    {root : Fin I.n} (input : GridExitInput s d.R root)
    (M : Vector ℤ I.m) (D : Vector ℤ I.n) (L : Vector ℤ I.m)
    (hM : vectorFn M = input.blendNum) (hD : vectorFn D = input.demandNum)
    (hL : vectorFn L = input.lowerNum) :
    let F := gridSpanningForest x
    let next := input.result F
    vectorFn (gridSpanningPlan x M D L).value = input.flowNum F ∧
      ExitOK (costGrad I.totalCost) d.δ s.st.tau next ∧ Margin (exitMargin d.R) next ∧
      I.objective next.flow - certificateValue I (costGrad I.totalCost) next.flow next.price ≤
        I.nu / s.st.tau + d.δ / 16 := by
  have hd : ∃ g : Fin I.m → ℝ, I.G.inflow g = I.shiftedDemand := by
    refine ⟨I.flowOf (liftStart I d.f0), ?_⟩
    funext v
    have hh := liftStart_onSlice d.feasible (.inl v)
    exact hh
  have ⟨hf, hspan, hnum⟩ := gridSpanningPlan_correct hx input M D L hM hD hL hd
  exact ⟨hnum, d.spanning_grid_exit_correct hs input _ hf hspan⟩

end BlockFlow.Ipm.Driver
