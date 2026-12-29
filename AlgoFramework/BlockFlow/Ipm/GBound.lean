import BlockFlow.Ipm.NewPoint
import BlockFlow.Ipm.Progress
import BlockFlow.Ipm.Trim

/-!
# A3c-g: G stays O(m) along the IPM (task A3g; part of C-A3)

For any positive `X` with `J(X*, X) ≤ Γ` relative to an exact center `X*` (prices `y*`) whose
cost is at most `2ν + 1` (paper §6 "Center costs", P10ab), and with the infeasibility pairing
`|⟨y*, A X − b'⟩| ≤ Γ`: `G(X) ≤ 3ν + 1 + 3Γ`. (With `ν = 3m`, `Γ ≤ 50m`: `G(X) ≤ 200m`.)

Frozen (manager-written).
-/

namespace BlockFlow.Ipm.Loop

open BlockFlow

variable {I : BlockInstance}

private lemma a3g_bregC_nonneg_of_curv {L : ℝ}
    (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    {v w : Fin I.J → ℝ} (hv : ∀ j, 0 < v j) (hw : ∀ j, 0 < w j) :
    0 ≤ Progress.bregC I (Gen.Curvature.costGrad I.totalCost) v w :=
  Gen.Curvature.bregman_nonneg hcurv v w hv hw

private lemma a3g_barrierPart_le_J {L : ℝ}
    (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    (st : I.Stage) (hτ : 0 < st.tau) {Xs X : I.Coord → ℝ}
    (hXs : I.Pos Xs) (hX : I.Pos X) :
    Progress.barrierPart I Xs X ≤
      I.Jmeas (Gen.Curvature.costGrad I.totalCost) st Xs X := by
  rw [Progress.J_eq (Gen.Curvature.costGrad I.totalCost) st hXs hX]
  have hb1 : 0 ≤ Progress.bregC I (Gen.Curvature.costGrad I.totalCost)
      (I.loadOf X) (I.loadOf Xs) :=
    a3g_bregC_nonneg_of_curv hcurv (v := I.loadOf X) (w := I.loadOf Xs)
      (fun j => hX (.inr (.inr j))) (fun j => hXs (.inr (.inr j)))
  have hb2 : 0 ≤ Progress.bregC I (Gen.Curvature.costGrad I.totalCost)
      (I.loadOf Xs) (I.loadOf X) :=
    a3g_bregC_nonneg_of_curv hcurv (v := I.loadOf Xs) (w := I.loadOf X)
      (fun j => hXs (.inr (.inr j))) (fun j => hX (.inr (.inr j)))
  have hτle : 0 ≤ st.tau := le_of_lt hτ
  nlinarith [mul_nonneg hτle (add_nonneg hb1 hb2)]

private lemma a3g_linear_le_barrier {Xs X : I.Coord → ℝ}
    (hXs : I.Pos Xs) (hX : I.Pos X) :
    (∑ i, I.mult i * (X i / Xs i - 1)) ≤
      Progress.barrierPart I Xs X + I.nu := by
  have hpoint : ∀ i, I.mult i * (X i / Xs i - 1) ≤
      I.mult i * Gen.Barrier.j (X i / Xs i) + I.mult i := by
    intro i
    have ht : 0 < X i / Xs i := div_pos (hX i) (hXs i)
    have hk : 0 ≤ I.mult i := le_of_lt (I.mult_pos i)
    have hscalar : X i / Xs i - 1 ≤ Gen.Barrier.j (X i / Xs i) + 1 := by
      unfold Gen.Barrier.j
      have hpos : 0 < (X i / Xs i)⁻¹ := inv_pos.mpr ht
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hscalar hk]
  calc
    (∑ i, I.mult i * (X i / Xs i - 1))
        ≤ ∑ i, (I.mult i * Gen.Barrier.j (X i / Xs i) + I.mult i) :=
          Finset.sum_le_sum (fun i _ => hpoint i)
    _ = (∑ i, I.mult i * Gen.Barrier.j (X i / Xs i)) + ∑ i, I.mult i := by
          rw [Finset.sum_add_distrib]
    _ = Progress.barrierPart I Xs X + I.nu := by
          rw [I.sum_mult]
          rfl

-- Sketch: `NewPoint.G_expand` (Ipm/NewPoint.lean): G(X) ≤ G(X*) + ⟨y*, AX − b'⟩ + Σ k_i(X_i/X*_i − 1)
-- + J. For every t > 0, t − 1 ≤ j(t) + 1 (j(t) = t + 1/t − 2, so j(t) + 1 − (t − 1) = 1/t > 0);
-- hence Σ k_i(X_i/X*_i − 1) ≤ barrierPart X* X + Σ k_i = barrierPart + ν (`sum_mult` / the
-- definition of ν), and barrierPart ≤ J (`Progress.barrierPart_le_J`, with `IsSubgrad` of the
-- cost gradient from the curvature hypothesis / convexity). Total ≤ (2ν+1) + Γ + (Γ + ν) + Γ.
theorem G_le_of_J {L : ℝ} (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    (st : I.Stage) (hτ : 0 < st.tau) (hc : ∀ i, 0 ≤ st.c i)
    {Xs X : I.Coord → ℝ} {ys : I.Row → ℝ}
    (hXs : I.Pos Xs) (hslice : I.OnSlice Xs) (hX : I.Pos X)
    (hcenter : ∀ i, I.residual (Gen.Curvature.costGrad I.totalCost) st Xs ys i = 0)
    (hGs : I.Gval st Xs ≤ 2 * I.nu + 1) {Γ : ℝ}
    (hJ : I.Jmeas (Gen.Curvature.costGrad I.totalCost) st Xs X ≤ Γ)
    (hfeas : |∑ row, ys row * (I.A X row - I.rhs row)| ≤ Γ) :
    I.Gval st X ≤ 3 * I.nu + 1 + 3 * Γ := by
  have hexp := BlockFlow.Ipm.Saddle.G_expand (I := I) hcurv st hτ hXs hslice hX hcenter
  have hbar : Progress.barrierPart I Xs X ≤ Γ :=
    le_trans (a3g_barrierPart_le_J hcurv st hτ hXs hX) hJ
  have hlin : (∑ i, I.mult i * (X i / Xs i - 1)) ≤ I.nu + Γ := by
    have h := a3g_linear_le_barrier hXs hX
    linarith
  have hpair : (∑ row, ys row * (I.A X row - I.rhs row)) ≤ Γ :=
    (abs_le.mp hfeas).2
  linarith

end BlockFlow.Ipm.Loop
