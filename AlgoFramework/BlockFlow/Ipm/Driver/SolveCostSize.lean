import BlockFlow.Ipm.Driver.SolveWork
import BlockFlow.Ipm.Driver.FeeSize
import BlockFlow.Ipm.Driver.LeadingWork

/-!
# L4/L5: numerical growth of the represented solver cost

Paper §5.2. The initialization and residual check scan O(U·s)
entries, and the iteration loop costs (3K+1) fees. The bound here
is for the verified solveM budget on represented singleton-block
data. It leaves the separate data builder and point/price
reconstruction work to their implementation contracts.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Algo

/-- Bound the actual sparseSolverCost formula in terms of its
near-linear initial budget U, iteration count K, and logarithmic fee. -/
-- Sketch: N+p+q+1≤3U. Initialization costs ≤152U(s+1);
-- residual checking costs ≤56U(s+1)(hCost+1). Collect these
-- with maxFee_le_scale for the iteration count.
theorem sparseSolveCost_le {S : SaddleSystem} {plan : SolvePlan} {R U : ℝ}
    {k rowMass hCost retries : ℕ} (hR : 2 ≤ R) (hU : 1 ≤ U)
    (hUB : U ≤ dyadicScale R ^ (k + 20))
    (hdim : (S.N : ℝ) + S.p ≤ U) (hdrawdim : (S.p : ℝ) + S.q ≤ U)
    (hQ : S.q ≤ S.N) (hc : TrialCaps plan R k) :
    (sparseSolveCost S plan retries hCost rowMass : ℝ) ≤
      (retries : ℝ) * ((rowMass : ℝ) + 1) * ((hCost : ℝ) + 1) *
        (210 * U + (3 * (plan.K : ℝ) + 1) * (800 * (k : ℝ) + 33000) * scaleBits R) := by
  let s : ℝ := rowMass
  let H : ℝ := (hCost : ℝ) + 1
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hH1 : 1 ≤ H := by unfold H; linarith [Nat.cast_nonneg (α := ℝ) hCost]
  have hH0 : 0 ≤ H := by linarith
  have hN : (S.N : ℝ) ≤ U := by linarith [Nat.cast_nonneg (α := ℝ) S.p]
  have hQr : (S.q : ℝ) ≤ S.N := by exact_mod_cast hQ
  have hscan : (S.N : ℝ) * s ≤ U * s := mul_le_mul_of_nonneg_right hN hs0
  have hinit : 50 * ((S.N : ℝ) + S.p + S.q + 1) + 2 * S.N * s ≤
      152 * U * (s + 1) := by
    nlinarith only [hdim, hN, hQr, hU, hscan, mul_nonneg (show 0 ≤ U by linarith) hs0]
  have hinitH : 50 * ((S.N : ℝ) + S.p + S.q + 1) + 2 * S.N * s ≤
      152 * U * (s + 1) * H := by
    apply hinit.trans
    simpa using mul_le_mul_of_nonneg_left hH1 (show 0 ≤ 152 * U * (s + 1) by positivity)
  have hcheckSize : (S.N : ℝ) + S.p + S.N * s + 1 ≤ 2 * U * (s + 1) := by
    nlinarith only [hdim, hscan, hU, mul_nonneg (show 0 ≤ U by linarith) hs0]
  have hcheckFee : 2 * (hCost : ℝ) + 8 + 20 ≤ 28 * H := by
    unfold H
    linarith [Nat.cast_nonneg (α := ℝ) hCost]
  have hcheck : ((S.N : ℝ) + S.p + S.N * s + 1) * (2 * (hCost : ℝ) + 8 + 20) ≤
      56 * U * (s + 1) * H := calc
    _ ≤ (2 * U * (s + 1)) * (28 * H) :=
      mul_le_mul hcheckSize hcheckFee (by positivity) (by positivity)
    _ = _ := by ring
  have hFee := maxFee_le_scale (hCost := hCost) (rowMass := rowMass) hR hU hUB hdim hdrawdim hc
  have hloop := mul_le_mul_of_nonneg_left hFee (show 0 ≤ 3 * (plan.K : ℝ) + 1 by positivity)
  unfold sparseSolveCost
  push_cast
  change (retries : ℝ) *
    (50 * ((S.N : ℝ) + S.p + S.q + 1) + 2 * S.N * s +
      (3 * (plan.K : ℝ) + 1) *
        (maxFee S.p S.q hCost 8 rowMass S.N plan.nUp plan.nDown plan.nBis : ℝ) +
      ((S.N : ℝ) + S.p + S.N * s + 1) * (2 * (hCost : ℝ) + 8 + 20)) ≤ _
  have hsum : 50 * ((S.N : ℝ) + S.p + S.q + 1) + 2 * S.N * s +
      (3 * (plan.K : ℝ) + 1) *
        (maxFee S.p S.q hCost 8 rowMass S.N plan.nUp plan.nDown plan.nBis : ℝ) +
      ((S.N : ℝ) + S.p + S.N * s + 1) * (2 * (hCost : ℝ) + 8 + 20) ≤
      (s + 1) * H * (210 * U + (3 * (plan.K : ℝ) + 1) *
        (800 * (k : ℝ) + 33000) * scaleBits R) := by
    calc
      _ ≤ 152 * U * (s + 1) * H +
          (3 * (plan.K : ℝ) + 1) * ((800 * (k : ℝ) + 33000) *
            (s + 1) * H * scaleBits R) + 56 * U * (s + 1) * H :=
        add_le_add (add_le_add hinitH hloop) hcheck
      _ ≤ (s + 1) * H * (210 * U + (3 * (plan.K : ℝ) + 1) *
          (800 * (k : ℝ) + 33000) * scaleBits R) := by
        have hnonneg : 0 ≤ U * (s + 1) * H := by positivity
        nlinarith only [hnonneg]
  calc
    _ ≤ (retries : ℝ) * ((s + 1) * H * (210 * U + (3 * (plan.K : ℝ) + 1) *
        (800 * (k : ℝ) + 33000) * scaleBits R)) :=
      mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    _ = _ := by unfold s H; ring

/-- Constant for the full L4 represented solver cost with the chosen
numerical plan, per retry. -/
def solveCostConstant (k : ℕ) : ℝ :=
  2 * (210 * 1244 * ((k : ℝ) + 115) +
    (3 * iterationConstant k + 1) * (800 * (k : ℝ) + 33000))

/-- Substituting the sparse U and K estimates into the solver budget
gives a near-linear operation bound with the expected quality,
overlap, conditioning and logarithmic factors. -/
-- Sketch: Both U and 1 are bounded by the leading K factor
-- size·(overlap+1)²(q+1)L/√ε·bits⁵ up to explicit constants.
-- The remaining outer factor s+1=2(overlap+1) and one log factor
-- give the final power of six.
theorem sparseSolveCost_nearlinear {S : SaddleSystem} {plan : SolvePlan} {R U size q L ε : ℝ}
    {k overlap hCost retries : ℕ} (hR : 2 ≤ R) (hU : 1 ≤ U)
    (hUB : U ≤ dyadicScale R ^ (k + 20))
    (hdim : (S.N : ℝ) + S.p ≤ U) (hdrawdim : (S.p : ℝ) + S.q ≤ U) (hQ : S.q ≤ S.N)
    (hc : TrialCaps plan R k) (hsize : 1 ≤ size) (hq : 0 ≤ q)
    (hL : 1 ≤ L) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hUsharp : U ≤ 1244 * size * ((overlap : ℝ) + 1) * ((k : ℝ) + 115) * scaleBits R)
    (hKsharp : (plan.K : ℝ) ≤ iterationConstant k * size * ((overlap : ℝ) + 1) ^ 2 *
      (q + 1) * (L / Real.sqrt ε) * (scaleBits R : ℝ) ^ 5) :
    (sparseSolveCost S plan retries hCost (2 * overlap + 1) : ℝ) ≤
      solveCostConstant k * retries * ((hCost : ℝ) + 1) * size * ((overlap : ℝ) + 1) ^ 3 *
        (q + 1) * (L / Real.sqrt ε) * (scaleBits R : ℝ) ^ 6 := by
  let b : ℝ := scaleBits R
  let o : ℝ := (overlap : ℝ) + 1
  let H := L / Real.sqrt ε
  let Z := size * o ^ 2 * (q + 1) * H * b ^ 5
  have hb : 1 ≤ b := by dsimp [b]; exact_mod_cast (show 1 ≤ scaleBits R from scaleBits_pos hR)
  have ho : 1 ≤ o := by unfold o; linarith [Nat.cast_nonneg (α := ℝ) overlap]
  have hsqrt := Real.sqrt_le_one.mpr hε1
  have hH : 1 ≤ H := by unfold H; rw [le_div_iff₀ (Real.sqrt_pos.mpr hε), one_mul]; linarith
  have hZ0 : 0 ≤ Z := by unfold Z; positivity
  have hZ1 : 1 ≤ Z := by
    unfold Z
    have ho2 : 1 ≤ o ^ 2 := one_le_pow₀ ho
    have hb5 : 1 ≤ b ^ 5 := one_le_pow₀ hb
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hsize ho2) (by linarith))
        hH) hb5
  have hZsmall : size * o * b ≤ Z := by
    have ho2 : o ≤ o ^ 2 := by simpa using pow_le_pow_right₀ ho (show 1 ≤ 2 by decide)
    have hb5 : b ≤ b ^ 5 := by simpa using pow_le_pow_right₀ hb (show 1 ≤ 5 by decide)
    unfold Z
    calc
      size * o * b ≤ size * o ^ 2 * b :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ho2 (by linarith)) (by linarith)
      _ ≤ size * o ^ 2 * b ^ 5 := mul_le_mul_of_nonneg_left hb5 (by positivity)
      _ ≤ size * o ^ 2 * (q + 1) * H * b ^ 5 := by
        have hh : 1 ≤ (q + 1) * H := one_le_mul_of_one_le_of_one_le (by linarith) hH
        nlinarith [mul_nonneg (show 0 ≤ size * o ^ 2 * b ^ 5 by positivity) (sub_nonneg.mpr hh)]
  have hU' : U ≤ 1244 * ((k : ℝ) + 115) * Z := calc
    _ ≤ 1244 * size * o * ((k : ℝ) + 115) * b := hUsharp
    _ = 1244 * ((k : ℝ) + 115) * (size * o * b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hZsmall (by positivity)
  have hK' : (plan.K : ℝ) ≤ iterationConstant k * Z := calc
    _ ≤ iterationConstant k * size * o ^ 2 * (q + 1) * H * b ^ 5 := hKsharp
    _ = _ := by unfold Z; ring
  have hKsum : 3 * (plan.K : ℝ) + 1 ≤ (3 * iterationConstant k + 1) * Z := by
    nlinarith only [hK', hZ1]
  have hC0 : 0 ≤ iterationConstant k := by unfold iterationConstant; positivity
  have htermU : 210 * U ≤ 210 * 1244 * ((k : ℝ) + 115) * Z * b := calc
    _ ≤ 210 * (1244 * ((k : ℝ) + 115) * Z) := mul_le_mul_of_nonneg_left hU' (by norm_num)
    _ = 210 * 1244 * ((k : ℝ) + 115) * Z := by ring
    _ ≤ _ := by
      simpa using mul_le_mul_of_nonneg_left hb
        (show 0 ≤ 210 * 1244 * ((k : ℝ) + 115) * Z by positivity)
  have htermK : (3 * (plan.K : ℝ) + 1) * (800 * (k : ℝ) + 33000) * b ≤
      (3 * iterationConstant k + 1) * (800 * (k : ℝ) + 33000) * Z * b := by
    calc
      _ ≤ ((3 * iterationConstant k + 1) * Z) * (800 * (k : ℝ) + 33000) * b :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hKsum (by positivity)) (by positivity)
      _ = _ := by ring
  have hcost := sparseSolveCost_le (rowMass := 2 * overlap + 1) (hCost := hCost)
    (retries := retries) hR hU hUB hdim hdrawdim hQ hc
  push_cast at hcost
  calc
    _ ≤ (retries : ℝ) * (2 * (overlap : ℝ) + 1 + 1) * ((hCost : ℝ) + 1) *
        (210 * U + (3 * (plan.K : ℝ) + 1) * (800 * (k : ℝ) + 33000) * b) := hcost
    _ ≤ (retries : ℝ) * (2 * (overlap : ℝ) + 1 + 1) * ((hCost : ℝ) + 1) *
        (210 * 1244 * ((k : ℝ) + 115) * Z * b +
          (3 * iterationConstant k + 1) * (800 * (k : ℝ) + 33000) * Z * b) :=
      mul_le_mul_of_nonneg_left (add_le_add htermU htermK) (by positivity)
    _ = _ := by unfold solveCostConstant Z b o H; ring

end BlockFlow.Ipm.Driver
