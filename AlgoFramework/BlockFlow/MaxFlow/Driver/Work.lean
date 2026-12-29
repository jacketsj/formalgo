import BlockFlow.MaxFlow.Driver.Threshold

/-!
# Traversal and scalar budgets of one threshold

Preprocessing and each exit check have explicit integer work charges.
The controller's scalar budget takes the maximum of a successful or
unsuccessful improvement and an objective-boundary call. Ticket length
is capped inside the program.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

variable {V T : Type} [Inhabited V]
    (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m) (F : ℕ)
    (u : P.Improver V T)

/-- Scalar work for one initial frame plus the bounded loop. -/
def thresholdFee (ell refine : ℕ) :=
  (P.redEdges * 6 + 5) + (loopLimits ell).fuel *
    stepFee P.n P.redEdges P.redEdges refine (P.roundGridAskBudget ell)

-- Sketch: Branch fees use the refinement bound for the given setup
-- and the uniform bound of the actual grid test.
theorem fromSetup_within (a : P.Setup) {refine hCost : ℕ}
    (hu : ∀ p r f t, (u a p r f t).Within (opFee hCost) refine) (ts : List T) :
    (P.fromSetup orig cap F u a ts).Within (opFee hCost) (P.thresholdFee a.ell refine) := by
  have hf : Fees (P.services orig u a) hCost refine (P.roundGridAskBudget a.ell) :=
    ⟨hu, fun k f => P.checkM_within orig a.data a.ell k f hCost⟩
  exact (P.initialM_within orig cap F a.data hCost).bind fun f => run_within _ hf f ts

-- Sketch: Set the counts from the represented data. Only tickets
-- and service replies are unrestricted in this bound.
theorem thresholdM_within (ho : storedGraph orig = P.G) (hc : vectorFn cap = P.cap)
    {refine hCost : ℕ} (hu : ∀ a, Setup.Rep P F a →
      ∀ p r f t, (u a p r f t).Within (opFee hCost) refine) (ts : List T) :
    (P.thresholdM orig cap F u ts).Within (opFee hCost)
      (P.thresholdFee (scaleBits P.decisionScale) refine) := by
  have ha := P.setupPlan_rep orig cap F ho hc
  have h := P.fromSetup_within orig cap F u _ (hu _ ha) ts
  rw [ha.bits] at h
  exact h

-- Sketch: The prior capacity scan and starting vector computation are
-- both linear in the represented dimensions, plus the denominator bits.
theorem setup_cost :
    (P.setupPlan orig cap F).cost + (P.seedData orig cap F).cost ≤
      3 * P.m + 2 * (P.bitsPlan cap).value + 12 +
        P.gridDataBudget (100 * (P.bitsPlan cap).value) + (44 * P.redEdges + 1) := by
  rw [setupPlan, Charged.thenDo_cost, Charged.map_cost]
  exact Nat.add_le_add (Nat.add_le_add (P.bitsPlan_cost cap).le
    (P.gridDataPlan_cost orig cap F _)) (P.seedData_cost orig cap F)

omit [Inhabited V] in
-- Sketch: Materializing balance, flow and slack costs one pass per
-- column. Bound the reported integer work independently of all replies.
theorem boundary_work (a : P.Setup) (f : Frame V P.n P.redEdges P.redEdges) :
    (P.roundGridDecisionM orig a.data a.ell (P.columns f).value).Ensures
      (fun z => (P.columns f).cost + z.cost ≤
        (2 * P.redEdges + P.n + 2) + P.roundGridDecisionBudget a.ell) := by
  exact (P.roundGridDecisionM_work orig a.data a.ell (P.columns f).value).weaken
    (fun _ h => Nat.add_le_add_left h _)

end BlockFlow.MaxFlow.Input
