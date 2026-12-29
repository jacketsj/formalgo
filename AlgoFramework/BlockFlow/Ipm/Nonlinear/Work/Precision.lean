import BlockFlow.Ipm.Nonlinear.Work.Radius
import BlockFlow.Ipm.Nonlinear.Size.Bits
import BlockFlow.Rbcd.BlockSolver.Arithmetic.Basis

/-! # Ellipsoid precision for all calls at the chosen hierarchy scale -/
namespace BlockFlow.Ipm.Nonlinear.Work

open Rbcd Rbcd.BlockSolver Driver Gen Refine Size

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap j k : ℕ} (c : Call d q overlap)

noncomputable def searchBits (k : ℕ) (i : Fin c.saddle.q) :=
  bits c.saddle i (responseBound (initialBound c))
    (rootError (initialBound c) k (callPlan c k)) (blockRadius c k) (blockLip c k)

-- Sketch: The same power M covers the padded dimension, search radius,
-- reciprocal tolerances and local slope. The retained ball has radius
-- at least M⁻¹⁰. Translate its inverse to a binary length only at the end.
theorem searchBits_le (e : ParameterEnvelope c j) (hk : BlockWidth I k) (hm : k ≤ I.m)
    (i : Fin c.saddle.q) :
    searchBits c k i ≤ ((40*j+1059)*10) * scaleBits d.R := by
  let x := dyadicScale d.R
  let E := 40*j+1059
  let M := x^E
  have hx : 2 ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hx1 : 1 ≤ x := by linarith
  have hpow (t : ℕ) (ht : t ≤ E) : x ^ t ≤ M := pow_le_pow_right₀ hx1 ht
  have hM : 2 ≤ M := hx.trans (by simpa using hpow 1 (by unfold E; omega))
  have hd : (Fintype.card (Axis c.saddle i) : ℝ) ≤ M := by
    have hd' : c.saddle.blockDim i ≤ k :=
      system_blockDim_with (eC := Ipm.Saddle.coordNum I) (eP := Ipm.Saddle.cutNum I c.cuts.length)
      (eB := Ipm.Saddle.blockNum I) c.s.y c.s.st c.hyp c.active.ipm.1.tau_pos.le hk i
    have he : (I.m : ℝ) ≤ x := d.data.edges_le.trans (le_dyadicScale d.R)
    have hu : (c.saddle.blockDim i : ℝ) ≤ x :=
      le_trans (by exact_mod_cast hd'.trans hm : (c.saddle.blockDim i : ℝ) ≤ I.m) he
    change (dim c.saddle i : ℝ) ≤ _
    rw [dim_eq]
    push_cast
    exact le_trans (by nlinarith : 2 + (c.saddle.blockDim i : ℝ) ≤ x^2)
      (hpow 2 (by unfold E; omega))
  have hR : responseBound (initialBound c) ≤ M :=
    (response_power c e).trans (hpow _ (by unfold E; omega))
  obtain ⟨hr,hl⟩ := block_regularity c e hm
  have hp : 1 / M ≤ blockRadius c k :=
    (one_div_le_one_div_of_le (by unfold x dyadicScale; positivity)
      (hpow _ (by unfold E; omega))).trans hr
  have hL : blockLip c k ≤ M := hl.trans (hpow _ (by unfold E; omega))
  have h0 : 0 ≤ blockLip c k := by
    have hb := blockProgress_nonneg c k
    have ht := d.eps_pos
    have ha := c.hyp.α_pos
    have hL0 := zero_lt_one.trans_le d.curvature.1
    unfold blockLip Local.lip Local.modulus Local.growth baseCost
    positivity
  have hmin := retained_lower hM hd
    (responseBound_nonneg (zero_le_one.trans (initialBound_one c))) hR
    (rootError_lower c e hm) hp h0 hL
  apply scaleBits_le_mul_of_le_power
  rw [pow_mul]
  have hM1 : 1 ≤ M := by linarith
  apply max_le (hR.trans (le_self_pow₀ hM1 (by decide : 10 ≠ 0)))
  simpa [one_div] using one_div_le_one_div_of_le
    (show 0 < 1 / M^10 by positivity) hmin

end BlockFlow.Ipm.Nonlinear.Work
