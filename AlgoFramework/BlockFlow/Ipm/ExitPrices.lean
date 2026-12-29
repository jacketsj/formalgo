import BlockFlow.Ipm.CenterGap
import BlockFlow.Ipm.Certificate
import BlockFlow.Gen.Curvature

/-!
# A3e2: reduced gradients at the exit (task A3e2; part of C-A3)

Paper §6 "Prices". Linear cost (`costGrad = w`, max-flow case), final stage `c = 0`.
* `grad_bal_eq`: the balance-price differences are `Aᵀy` at the flow minus at the slack plus
  `coeff ·` at the load (elimination; pure algebra).
* `center_reduced`: at the center, `τ g*_e = 1/f*_e − 1/s*_e + coeff_e k_j / z*_j`.
* `reduced_close`: `|g_e − g*_e| ≤ (Σ over the three coordinates of e of |Aᵀ(y − y*)|)/τ`, and
  `|Aᵀ(y − y*)_i| ≤ (3ξ k_i + |X_i res_i|)/X_i` when `X` is `3ξ`-close to the center.
Here `g = reducedGrad (fun _ => w) (y_bal/τ)` (independent of the flow for linear cost).

Frozen (manager-written).
-/

namespace BlockFlow.Ipm.Exit

open BlockFlow BlockFlow.Ipm.CenterGap BlockFlow.Ipm.Certificate

variable {I : BlockInstance}

-- Sketch: unfold `AT`, `Digraph.grad`; ring.
theorem grad_bal_eq (y : I.Row → ℝ) (e : Fin I.m) :
    I.G.grad (fun v => y (.inl v)) e =
      I.AT y (.inl e) - I.AT y (.inr (.inl e)) + I.coeff e * I.AT y (.inr (.inr (I.group e))) := by
  simp only [Digraph.grad, BlockInstance.AT]
  ring

-- Sketch: zero residual at the three coordinates of e (c = 0, gradPsi from its definition):
-- AT ys (flow e) = −1/f*, AT ys (slack e) = −1/s*, AT ys (load j) = τ w_j − k_j/z*_j; then
-- `grad_bal_eq` and `reducedGrad` = coeff·w − grad(ys_bal/τ).
theorem center_reduced (w : Fin I.J → ℝ) (hlin : ∀ z, Gen.Curvature.costGrad I.totalCost z = w)
    (st : I.Stage) (hτ : 0 < st.tau) (hc : ∀ i, st.c i = 0) {Xs : I.Coord → ℝ}
    {ys : I.Row → ℝ} (hres : ∀ i, I.residual (Gen.Curvature.costGrad I.totalCost) st Xs ys i = 0)
    (f : Fin I.m → ℝ) (e : Fin I.m) :
    st.tau * reducedGrad I (fun _ => w) (vertexPrices I ys st.tau) f e =
      1 / I.flowOf Xs e - 1 / I.slackOf Xs e +
        I.coeff e * (I.groupSize (I.group e) : ℝ) / I.loadOf Xs (I.group e) := by
  have hATflow : I.AT ys (.inl e) = -(1 / I.flowOf Xs e) := by
    have h := hres (.inl e)
    simp only [BlockInstance.residual, BlockInstance.gradPsi, hc, zero_sub] at h
    change I.AT ys (.inl e) = -(1 / Xs (.inl e))
    linarith
  have hATslack : I.AT ys (.inr (.inl e)) = -(1 / I.slackOf Xs e) := by
    have h := hres (.inr (.inl e))
    simp only [BlockInstance.residual, BlockInstance.gradPsi, hc, zero_sub] at h
    change I.AT ys (.inr (.inl e)) = -(1 / Xs (.inr (.inl e)))
    linarith
  have hATload : I.AT ys (.inr (.inr (I.group e))) =
      st.tau * w (I.group e) -
        (I.groupSize (I.group e) : ℝ) / I.loadOf Xs (I.group e) := by
    have h := hres (.inr (.inr (I.group e)))
    simp only [BlockInstance.residual, BlockInstance.gradPsi, hc,
      BlockInstance.AT, hlin (I.loadOf Xs)] at h
    change ys (.inr (.inr (I.group e))) =
      st.tau * w (I.group e) -
        (I.groupSize (I.group e) : ℝ) / Xs (.inr (.inr (I.group e)))
    linarith
  have hgy : I.G.grad (fun v => ys (.inl v) / st.tau) e =
      I.G.grad (fun v => ys (.inl v)) e / st.tau := by
    unfold Digraph.grad
    ring
  have hgrad := grad_bal_eq ys e
  have htau_ne : st.tau ≠ 0 := ne_of_gt hτ
  unfold reducedGrad vertexPrices
  change st.tau * (I.coeff e * w (I.group e) -
      I.G.grad (fun v => ys (.inl v) / st.tau) e) = _
  rw [hgy]
  have hcancel : st.tau * (I.G.grad (fun v => ys (.inl v)) e / st.tau) =
      I.G.grad (fun v => ys (.inl v)) e := by
    field_simp [htau_ne]
  calc
    st.tau * (I.coeff e * w (I.group e) -
        I.G.grad (fun v => ys (.inl v)) e / st.tau)
        = st.tau * (I.coeff e * w (I.group e)) -
            st.tau * (I.G.grad (fun v => ys (.inl v)) e / st.tau) := by ring
    _ = st.tau * (I.coeff e * w (I.group e)) -
            I.G.grad (fun v => ys (.inl v)) e := by rw [hcancel]
    _ = 1 / I.flowOf Xs e - 1 / I.slackOf Xs e +
          I.coeff e * (I.groupSize (I.group e) : ℝ) / I.loadOf Xs (I.group e) := by
          rw [hgrad, hATflow, hATslack, hATload]
          ring

-- Sketch: g − g* = −grad(Δ_bal)/τ with Δ = y − ys (reducedGrad is affine in p, w-part cancels);
-- `grad_bal_eq` for Δ (AT linear) and the triangle inequality.
theorem reduced_diff (w : Fin I.J → ℝ) (τ : ℝ) (hτ : 0 < τ) (y ys : I.Row → ℝ)
    (f f' : Fin I.m → ℝ) (e : Fin I.m) :
    |reducedGrad I (fun _ => w) (vertexPrices I y τ) f e -
        reducedGrad I (fun _ => w) (vertexPrices I ys τ) f' e| ≤
      (|I.AT y (.inl e) - I.AT ys (.inl e)| + |I.AT y (.inr (.inl e)) - I.AT ys (.inr (.inl e))| +
        |I.coeff e| * |I.AT y (.inr (.inr (I.group e))) - I.AT ys (.inr (.inr (I.group e)))|) / τ := by
  let A := |I.AT y (.inl e) - I.AT ys (.inl e)|
  let B := |I.AT y (.inr (.inl e)) - I.AT ys (.inr (.inl e))|
  let C := |I.AT y (.inr (.inr (I.group e))) - I.AT ys (.inr (.inr (I.group e)))|
  have hgy : I.G.grad (fun v => y (.inl v) / τ) e =
      I.G.grad (fun v => y (.inl v)) e / τ := by
    unfold Digraph.grad
    ring
  have hgys : I.G.grad (fun v => ys (.inl v) / τ) e =
      I.G.grad (fun v => ys (.inl v)) e / τ := by
    unfold Digraph.grad
    ring
  have hdiff : I.G.grad (fun v => y (.inl v)) e -
      I.G.grad (fun v => ys (.inl v)) e =
      (I.AT y (.inl e) - I.AT ys (.inl e)) -
        (I.AT y (.inr (.inl e)) - I.AT ys (.inr (.inl e))) +
        I.coeff e * (I.AT y (.inr (.inr (I.group e))) -
          I.AT ys (.inr (.inr (I.group e)))) := by
    rw [grad_bal_eq y e, grad_bal_eq ys e]
    ring
  have hmain : reducedGrad I (fun _ => w) (vertexPrices I y τ) f e -
      reducedGrad I (fun _ => w) (vertexPrices I ys τ) f' e =
      -((I.AT y (.inl e) - I.AT ys (.inl e)) -
        (I.AT y (.inr (.inl e)) - I.AT ys (.inr (.inl e))) +
        I.coeff e * (I.AT y (.inr (.inr (I.group e))) -
          I.AT ys (.inr (.inr (I.group e))))) / τ := by
    unfold reducedGrad vertexPrices
    dsimp only
    rw [hgy, hgys]
    have hlhs : I.coeff e * w (I.group e) -
        I.G.grad (fun v => y (.inl v)) e / τ -
        (I.coeff e * w (I.group e) -
          I.G.grad (fun v => ys (.inl v)) e / τ) =
        -(I.G.grad (fun v => y (.inl v)) e -
          I.G.grad (fun v => ys (.inl v)) e) / τ := by
      field_simp [ne_of_gt hτ]
      ring
    rw [hlhs, hdiff]
  have htri : |(I.AT y (.inl e) - I.AT ys (.inl e)) -
      (I.AT y (.inr (.inl e)) - I.AT ys (.inr (.inl e))) +
      I.coeff e * (I.AT y (.inr (.inr (I.group e))) -
        I.AT ys (.inr (.inr (I.group e))))| ≤
      A + B + |I.coeff e| * C := by
    calc
      |(I.AT y (.inl e) - I.AT ys (.inl e)) -
          (I.AT y (.inr (.inl e)) - I.AT ys (.inr (.inl e))) +
          I.coeff e * (I.AT y (.inr (.inr (I.group e))) -
            I.AT ys (.inr (.inr (I.group e))))|
          ≤ |(I.AT y (.inl e) - I.AT ys (.inl e)) -
              (I.AT y (.inr (.inl e)) - I.AT ys (.inr (.inl e)))| +
            |I.coeff e * (I.AT y (.inr (.inr (I.group e))) -
              I.AT ys (.inr (.inr (I.group e))))| := abs_add_le _ _
      _ ≤ (|I.AT y (.inl e) - I.AT ys (.inl e)| +
            |I.AT y (.inr (.inl e)) - I.AT ys (.inr (.inl e))|) +
            |I.coeff e| * |I.AT y (.inr (.inr (I.group e))) -
              I.AT ys (.inr (.inr (I.group e)))| := by
            rw [abs_mul]
            gcongr
            exact abs_sub _ _
      _ = A + B + |I.coeff e| * C := rfl
  rw [hmain]
  have habs : |(-((I.AT y (.inl e) - I.AT ys (.inl e)) -
      (I.AT y (.inr (.inl e)) - I.AT ys (.inr (.inl e))) +
      I.coeff e * (I.AT y (.inr (.inr (I.group e))) -
        I.AT ys (.inr (.inr (I.group e)))))) / τ| =
      |(I.AT y (.inl e) - I.AT ys (.inl e)) -
      (I.AT y (.inr (.inl e)) - I.AT ys (.inr (.inl e))) +
      I.coeff e * (I.AT y (.inr (.inr (I.group e))) -
        I.AT ys (.inr (.inr (I.group e))))| / τ := by
    rw [abs_div, abs_neg, abs_of_pos hτ]
  rw [habs]
  exact div_le_div_of_nonneg_right htri (le_of_lt hτ)

-- Sketch: AT y = gradPsi X − res(X,y), AT ys = gradPsi Xs (zero residual); with c = 0 and linear
-- cost gradPsi_i = (τ w_j on loads) − mult_i/X_i, so the difference is mult_i |1/X_i − 1/Xs_i| =
-- mult_i |Xs_i − X_i|/(X_i Xs_i) ≤ 3ξ mult_i / X_i; plus |res_i| = |X_i res_i| / X_i.
theorem AT_close (w : Fin I.J → ℝ) (hlin : ∀ z, Gen.Curvature.costGrad I.totalCost z = w)
    (st : I.Stage) (hc : ∀ i, st.c i = 0) {Xs X : I.Coord → ℝ} (hXs : I.Pos Xs) (hX : I.Pos X)
    {ys y : I.Row → ℝ} (hres : ∀ i, I.residual (Gen.Curvature.costGrad I.totalCost) st Xs ys i = 0)
    {ξ : ℝ} (hclose : ∀ i, |X i - Xs i| ≤ 3 * ξ * Xs i) (i : I.Coord) :
    |I.AT y i - I.AT ys i| ≤
      (3 * ξ * I.mult i + |X i * I.residual (Gen.Curvature.costGrad I.totalCost) st X y i|) / X i := by
  have hATy : I.AT y i = I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X i -
      I.residual (Gen.Curvature.costGrad I.totalCost) st X y i := by
    unfold BlockInstance.residual
    ring
  have hATys : I.AT ys i = I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs i := by
    have h := hres i
    unfold BlockInstance.residual at h
    linarith
  have hrec_bound : ∀ z zs : ℝ, 0 < z → 0 < zs → |z - zs| ≤ 3 * ξ * zs →
      |-1 / z - (-1 / zs)| ≤ 3 * ξ / z := by
    intro z zs hz hzs hcl
    have heq : -1 / z - (-1 / zs) = (z - zs) / (z * zs) := by
      field_simp [ne_of_gt hz, ne_of_gt hzs]
      ring
    rw [heq, abs_div, abs_mul, abs_of_pos hz, abs_of_pos hzs]
    calc
      |z - zs| / (z * zs) ≤ (3 * ξ * zs) / (z * zs) :=
        div_le_div_of_nonneg_right hcl (le_of_lt (mul_pos hz hzs))
      _ = 3 * ξ / z := by field_simp [ne_of_gt hz, ne_of_gt hzs]
  have hgdiff : |I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X i -
      I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs i| ≤
      3 * ξ * I.mult i / X i := by
    rcases i with e | e | j
    · have hgX : I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X (.inl e) =
          -1 / X (.inl e) := by
        simp [BlockInstance.gradPsi, hc (.inl e), neg_div, one_div]
      have hgXs : I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs (.inl e) =
          -1 / Xs (.inl e) := by
        simp [BlockInstance.gradPsi, hc (.inl e), neg_div, one_div]
      rw [hgX, hgXs]
      have hm : I.mult (.inl e) = 1 := rfl
      rw [hm, mul_one]
      exact hrec_bound (X (.inl e)) (Xs (.inl e)) (hX (.inl e)) (hXs (.inl e)) (hclose (.inl e))
    · have hgX : I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X (.inr (.inl e)) =
          -1 / X (.inr (.inl e)) := by
        simp [BlockInstance.gradPsi, hc (.inr (.inl e)), neg_div, one_div]
      have hgXs : I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs (.inr (.inl e)) =
          -1 / Xs (.inr (.inl e)) := by
        simp [BlockInstance.gradPsi, hc (.inr (.inl e)), neg_div, one_div]
      rw [hgX, hgXs]
      have hm : I.mult (.inr (.inl e)) = 1 := rfl
      rw [hm, mul_one]
      exact hrec_bound (X (.inr (.inl e))) (Xs (.inr (.inl e)))
        (hX (.inr (.inl e))) (hXs (.inr (.inl e))) (hclose (.inr (.inl e)))
    · have hgX : I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X (.inr (.inr j)) =
          st.tau * w j - (I.groupSize j : ℝ) / X (.inr (.inr j)) := by
        unfold BlockInstance.gradPsi
        rw [hlin (I.loadOf X)]
        simp [hc (.inr (.inr j))]
      have hgXs : I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs (.inr (.inr j)) =
          st.tau * w j - (I.groupSize j : ℝ) / Xs (.inr (.inr j)) := by
        unfold BlockInstance.gradPsi
        rw [hlin (I.loadOf Xs)]
        simp [hc (.inr (.inr j))]
      rw [hgX, hgXs]
      have hm : I.mult (.inr (.inr j)) = (I.groupSize j : ℝ) := rfl
      rw [hm]
      have hx := hX (.inr (.inr j))
      have hxs := hXs (.inr (.inr j))
      have heq : (st.tau * w j - (I.groupSize j : ℝ) / X (.inr (.inr j))) -
          (st.tau * w j - (I.groupSize j : ℝ) / Xs (.inr (.inr j))) =
          (I.groupSize j : ℝ) *
            (-1 / X (.inr (.inr j)) - (-1 / Xs (.inr (.inr j)))) := by
        field_simp [ne_of_gt hx, ne_of_gt hxs]
        ring
      rw [heq, abs_mul, abs_of_nonneg (Nat.cast_nonneg (I.groupSize j))]
      have hr := hrec_bound (X (.inr (.inr j))) (Xs (.inr (.inr j))) hx hxs
        (hclose (.inr (.inr j)))
      calc
        (I.groupSize j : ℝ) * |-1 / X (.inr (.inr j)) - (-1 / Xs (.inr (.inr j)))|
            ≤ (I.groupSize j : ℝ) * (3 * ξ / X (.inr (.inr j))) := by
              exact mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)
        _ = 3 * ξ * (I.groupSize j : ℝ) / X (.inr (.inr j)) := by ring
  have hdiffAT : I.AT y i - I.AT ys i =
      (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X i -
        I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs i) -
        I.residual (Gen.Curvature.costGrad I.totalCost) st X y i := by
    rw [hATy, hATys]
    ring
  have habsres : |I.residual (Gen.Curvature.costGrad I.totalCost) st X y i| =
      |X i * I.residual (Gen.Curvature.costGrad I.totalCost) st X y i| / X i := by
    have hx := hX i
    rw [abs_mul, abs_of_pos hx]
    field_simp [ne_of_gt hx]
  rw [hdiffAT]
  calc
    |(I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X i -
        I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs i) -
        I.residual (Gen.Curvature.costGrad I.totalCost) st X y i|
        ≤ |I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X i -
            I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs i| +
          |I.residual (Gen.Curvature.costGrad I.totalCost) st X y i| := abs_sub _ _
    _ ≤ 3 * ξ * I.mult i / X i +
          |I.residual (Gen.Curvature.costGrad I.totalCost) st X y i| := by
        gcongr
    _ = 3 * ξ * I.mult i / X i +
          |X i * I.residual (Gen.Curvature.costGrad I.totalCost) st X y i| / X i := by
        rw [habsres]
    _ = (3 * ξ * I.mult i +
          |X i * I.residual (Gen.Curvature.costGrad I.totalCost) st X y i|) / X i := by
        rw [← add_div]

end BlockFlow.Ipm.Exit
