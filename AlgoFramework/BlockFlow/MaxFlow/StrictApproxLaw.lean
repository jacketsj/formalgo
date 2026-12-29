import BlockFlow.MaxFlow.DecisionLaw
import BlockFlow.Ipm.Driver.StrictLinearDriver

/-!
# L7: instantiate a decision solve with the linear IPM law

All thresholds use L=1, ε=1, δ=1/4, the uniform decision scale,
and its prescribed retry length. The remaining provider is the
conditional cut oracle for each reduced instance.
-/

namespace BlockFlow.MaxFlow.Input

open BlockFlow.Gen BlockFlow.Ipm.Driver
open scoped ENNReal

variable (P : Input)

/-- Action limit in each decision's IPM solve, independent of the
threshold. -/
noncomputable def decisionActionLimit : ℕ :=
  (8 * scaleBits P.decisionScale + 12 * scaleBits P.decisionScale + 2) *
    (169 * scaleBits P.decisionScale + 1)

/-- The chosen IPM schedule has that uniform number of actions. -/
-- Sketch: Evaluate the action limit at the chosen schedule.
theorem reduced_actionLimit (F : ℕ) (hcap : ∀ e, 0 < P.cap e) :
    actionLimit (chosenSchedule (P.reduced F hcap) (P.start F) 1 P.decisionScale) =
      P.decisionActionLimit := rfl

/-- The L6 strict linear driver is a provider of the threshold
approximation contract under its conditional cut risk guarantee. -/
noncomputable def strictApproxLaw (F : ℕ) (hF : F ≤ P.capSum)
    (hcap : ∀ e, 0 < P.cap e) {q : ℝ} {overlap : ℕ} {cutRisk : ℝ≥0∞}
    (oracle : CutOracle (P.reduced F hcap) q overlap cutRisk) (c : ℕ)
    (hRisk : (P.decisionActionLimit : ℝ≥0∞) * cutRisk ≤
      ENNReal.ofReal ((1 / P.decisionScale ^ c) / 2)) :
    P.ApproxLaw F hcap (ENNReal.ofReal (1 / P.decisionScale ^ c)) := by
  have hf := P.start_strict F hcap
  have hcurv := P.reduced_curvature F hcap
  have hG : (P.reduced F hcap).G.Connected := P.redGraph_connected
  have hm := P.reduced_edges_pos F hcap
  have hw := P.reduced_costGrad F hcap
  have hb := P.reduced_block_bijective F hcap
  have hdata := P.reduced_dataBounds F hF hcap
  have hrisk : (actionLimit (chosenSchedule (P.reduced F hcap) (P.start F) 1
      P.decisionScale) : ℝ≥0∞) * cutRisk ≤ ENNReal.ofReal ((1 / P.decisionScale ^ c) / 2) := by
    rwa [P.reduced_actionLimit]
  exact {
    draw := strictLinearIpmLaw hf hcurv hG hm (by norm_num) le_rfl (by norm_num)
      P.decisionWeight hw hb hdata oracle (chosenRetries P.decisionScale c)
    almost := strictLinearIpmLaw_target hf hcurv hG hm (by norm_num) le_rfl (by norm_num)
      P.decisionWeight hw hb hdata oracle c hrisk
    sound := fun _ =>
      strictLinearIpmLaw_sound hf hcurv hG hm (by norm_num) le_rfl (by norm_num)
        P.decisionWeight hw hb hdata oracle (chosenRetries P.decisionScale c) }

end BlockFlow.MaxFlow.Input
