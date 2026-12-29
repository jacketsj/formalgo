import BlockFlow.Ipm.Nonlinear.Work.Total
import BlockFlow.Ipm.Nonlinear.Work.Precision
import BlockFlow.Ipm.Nonlinear.OracleWork.Reference

/-! # Uniform block-response price on the public solve

The price accounts for the finite arithmetic requests made by the
ellipsoid search after the local data and current right-hand side
have been supplied. The H and gradient costs are explicit.
-/
namespace BlockFlow.Ipm.Nonlinear.Work

open Rbcd BlockSolver Refine Oracle OracleWork Driver Size Gen Spec

variable {I : BlockInstance} (d : Problem I) (a : ℕ)

def precisionFactor (a : ℕ) := (40 * cutDegree a + 1059) * 10

noncomputable def bitBudget := precisionFactor a * scaleBits d.R

theorem bitBudget_pos : 1 ≤ bitBudget d a := by
  have h := scaleBits_pos d.data.two_le
  unfold bitBudget precisionFactor
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

variable {d a}

-- Sketch: The native block dimension bounds the number of local
-- coordinates. Substitute the common precision into the exact
-- interpretation and price of the arithmetic response method.
theorem priced_response (c : Job d a) {k : ℕ} (hk : BlockWidth I k) (hm : k ≤ I.m)
    (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ)
    (i : Fin c.saddle.q) {k' : ℕ} (index : Fiber c.saddle i ≃ Fin k')
    (cost : CostCall ℝ k') (hc : CostSpec c.hyp c.active.ipm.1.tau_pos.le i index cost)
    (hCost T : ℕ) (hH : hCost ≤ bitBudget d a) (hp : ∀ z, (cost z).Within (opFee hCost) T) :
    let m := sourceResponseM c.hyp c.active.ipm.1.tau_pos.le i index cost r v
      (responseBound (initialBound c)) (rootError (initialBound c) k (callPlan c k))
      (blockRadius c k) (blockLip c k)
    m.Within (opFee hCost) (responseFee k (bitBudget d a) T) ∧
      decodeResponse r (evalExact m) = Cap.update c k r v i := by
  have hd : c.saddle.blockDim i ≤ k :=
    system_blockDim_with (eC := Ipm.Saddle.coordNum I) (eP := Ipm.Saddle.cutNum I c.cuts.length)
      (eB := Ipm.Saddle.blockNum I) c.s.y c.s.st c.hyp c.active.ipm.1.tau_pos.le hk i
  have hlocal : k' ≤ k := by
    have he := layout_dim index
    rw [dim_eq] at he
    omega
  have hbits := searchBits_le c (hierarchy_envelope a c) hk hm i
  exact reference_response_priced c.hyp c.active.ipm.1.tau_pos.le i index cost hc
    r v _ _ _ _ k (bitBudget d a) hCost T hk.1 hlocal (bitBudget_pos d a) hbits hH hp

end BlockFlow.Ipm.Nonlinear.Work
