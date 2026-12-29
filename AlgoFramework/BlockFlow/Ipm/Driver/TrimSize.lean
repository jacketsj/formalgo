import BlockFlow.Ipm.Driver.PointSize
import BlockFlow.Ipm.Driver.TrimChoice

/-!
# L5: a logarithmic trim depth

Paper §3 and §6. The state coordinate bounds control the ratio
between a group flow load and its lifted load, even for an inexact
point. The bisection budget of TrimChoice is therefore O(log R).
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop BlockFlow.Gen.Curvature BlockFlow.Gen Finset

variable {I : BlockInstance}

/-- The total of the group sizes equals the edge count. -/
-- Sketch: The total weight of all lifted coordinates is 3m,
-- of which the flow and slack coordinates each contribute m.
theorem groupSize_sum (I : BlockInstance) : ∑ j, (I.groupSize j : ℝ) = I.m := by
  have h := I.sum_mult
  simp [BlockInstance.Coord, BlockInstance.mult, BlockInstance.nu, Fintype.sum_sum_type] at h
  linarith

/-- At an active state, all group flow loads are at most B¹². -/
-- Sketch: A flow coordinate is at most B¹⁰, its coefficient at most B,
-- and a group has at most m≤B edges.
theorem active_flow_load_upper {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s)
    (j : Fin I.J) :
    I.P (I.flowOf s.X) j ≤ dyadicScale R ^ 12 := by
  let B := dyadicScale R
  have hB := h.mono (le_dyadicScale R)
  have hx := active_point_bounds hf0 hcurv hm h hs
  have hX := hs.ipm.2.1
  have hB0 : 0 ≤ B := by linarith [hB.two_le]
  unfold BlockInstance.P
  calc
    ∑ e with I.group e = j, I.coeff e * I.flowOf s.X e ≤ ∑ _e : Fin I.m, B ^ 11 := by
      apply le_trans (sum_le_sum _)
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => pow_nonneg hB0 _))
      intro e _
      rw [show B ^ 11 = B * B ^ 10 by ring]
      exact mul_le_mul (hB.coeff_le e) (hx (.inl e)).2 (hX (.inl e)).le hB0
    _ = I.m * B ^ 11 := by simp
    _ ≤ B ^ 12 := by
      rw [show B ^ 12 = B * B ^ 11 by ring]
      exact mul_le_mul_of_nonneg_right hB.edges_le (pow_nonneg hB0 _)

/-- The trim depth is at most 75·ceil(log₂ R) at each active state. -/
-- Sketch: The ratio of group flow load to lifted load is ≤B³⁷.
-- Its square contributes at most B⁷⁴ per unit of group size;
-- sum over sizes (m≤B) to bound the depth argument by B⁷⁵.
theorem active_trimDepth_le {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s) :
    trimDepth s ≤ 75 * scaleBits R := by
  let B := dyadicScale R
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hx := active_point_bounds hf0 hcurv hm h hs
  have hratio (j : Fin I.J) : I.P (I.flowOf s.X) j / I.loadOf s.X j ≤ B ^ 37 := by
    have hz : 0 < I.loadOf s.X j := hs.ipm.2.1 (.inr (.inr j))
    rw [div_le_iff₀ hz]
    have hmul := mul_le_mul_of_nonneg_left (hx (.inr (.inr j))).1 (pow_nonneg hB0.le 37)
    have heq : B ^ 37 * (1 / B ^ 25) = B ^ 12 := by field_simp
    rw [heq] at hmul
    exact (active_flow_load_upper hf0 hcurv hm h hs j).trans hmul
  have hratio0 (j : Fin I.J) : 0 ≤ I.P (I.flowOf s.X) j / I.loadOf s.X j := by
    apply div_nonneg _ (hs.ipm.2.1 (.inr (.inr j))).le
    unfold BlockInstance.P
    exact sum_nonneg fun e _ => mul_nonneg (I.coeff_pos e).le (hs.ipm.2.1 (.inl e)).le
  have hsum : ∑ j, (I.groupSize j : ℝ) * (I.P (I.flowOf s.X) j / I.loadOf s.X j) ^ 2 ≤ B ^ 75 := by
    calc
      ∑ j, (I.groupSize j : ℝ) * (I.P (I.flowOf s.X) j / I.loadOf s.X j) ^ 2 ≤
          ∑ j, (I.groupSize j : ℝ) * B ^ 74 := by
        apply sum_le_sum
        intro j _
        rw [show B ^ 74 = (B ^ 37) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hratio0 j) (hratio j) 2)
          (Nat.cast_nonneg _)
      _ = I.m * B ^ 74 := by rw [← sum_mul, groupSize_sum]
      _ ≤ B ^ 75 := by
        rw [show B ^ 75 = B * B ^ 74 by ring]
        exact mul_le_mul_of_nonneg_right hB.edges_le (pow_nonneg hB0.le 74)
  unfold trimDepth scaleBits
  apply Nat.clog_le_of_le_pow
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow, Nat.cast_ofNat]
  change _ ≤ (2 : ℝ) ^ (75 * scaleBits R)
  rw [← dyadicScale_pow]
  exact hsum

end BlockFlow.Ipm.Driver
