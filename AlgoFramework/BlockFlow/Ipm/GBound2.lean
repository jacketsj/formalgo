import BlockFlow.Ipm.Pairing

/-!
# A3h2: the G bound at a general center cost (task A3h2; part of C-A3)

`G_le_of_J_pf` (A3h) assumes the center cost `G(X*) ≤ 2ν + 1`, true only in the first phase of
the paper's schedule (c > 0). In the second phase (c = 0, τ doubling) only `G(X*) ≤ τ·OPT + ν`
(≤ 20m/ε before stopping, paper §6) holds. Same proof, general center cost `Gs`.

Frozen (manager-written).
-/

namespace BlockFlow.Ipm.Loop

open BlockFlow

variable {I : BlockInstance}

private lemma a3h2_barrierPart_le_J {L : ℝ}
    (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    (st : I.Stage) (hτ : 0 < st.tau) {Xs X : I.Coord → ℝ}
    (hXs : I.Pos Xs) (hX : I.Pos X) :
    Progress.barrierPart I Xs X ≤
      I.Jmeas (Gen.Curvature.costGrad I.totalCost) st Xs X := by
  rw [Progress.J_eq (Gen.Curvature.costGrad I.totalCost) st hXs hX]
  have hb1 : 0 ≤ Progress.bregC I (Gen.Curvature.costGrad I.totalCost)
      (I.loadOf X) (I.loadOf Xs) :=
    Gen.Curvature.bregman_nonneg hcurv (I.loadOf X) (I.loadOf Xs)
      (fun j => hX (.inr (.inr j))) (fun j => hXs (.inr (.inr j)))
  have hb2 : 0 ≤ Progress.bregC I (Gen.Curvature.costGrad I.totalCost)
      (I.loadOf Xs) (I.loadOf X) :=
    Gen.Curvature.bregman_nonneg hcurv (I.loadOf Xs) (I.loadOf X)
      (fun j => hXs (.inr (.inr j))) (fun j => hX (.inr (.inr j)))
  have hτle : 0 ≤ st.tau := le_of_lt hτ
  nlinarith [mul_nonneg hτle (add_nonneg hb1 hb2)]

private lemma a3h2_linear_le_barrier {Xs X : I.Coord → ℝ}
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

-- Sketch: the proof of `G_le_of_J_pf` (A3h, `Ipm/Pairing.lean`) with `G(Xs) ≤ Gs` in place of
-- `G(Xs) ≤ 2ν + 1`; it shows G(X) ≤ G(Xs) + ν + 2Γ + Pf.
theorem G_le_of_J_gen {L : ℝ} (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    (st : I.Stage) (hτ : 0 < st.tau) (hc : ∀ i, 0 ≤ st.c i)
    {Xs X : I.Coord → ℝ} {ys : I.Row → ℝ}
    (hXs : I.Pos Xs) (hslice : I.OnSlice Xs) (hX : I.Pos X)
    (hcenter : ∀ i, I.residual (Gen.Curvature.costGrad I.totalCost) st Xs ys i = 0)
    {Gs Γ Pf : ℝ} (hGs : I.Gval st Xs ≤ Gs)
    (hJ : I.Jmeas (Gen.Curvature.costGrad I.totalCost) st Xs X ≤ Γ)
    (hfeas : |∑ row, ys row * (I.A X row - I.rhs row)| ≤ Pf) :
    I.Gval st X ≤ Gs + I.nu + 2 * Γ + Pf := by
  have hexp := BlockFlow.Ipm.Saddle.G_expand (I := I) hcurv st hτ hXs hslice hX hcenter
  have hbar : Progress.barrierPart I Xs X ≤ Γ :=
    le_trans (a3h2_barrierPart_le_J hcurv st hτ hXs hX) hJ
  have hlin : (∑ i, I.mult i * (X i / Xs i - 1)) ≤ I.nu + Γ := by
    have h := a3h2_linear_le_barrier hXs hX
    linarith
  have hpair : (∑ row, ys row * (I.A X row - I.rhs row)) ≤ Pf :=
    (abs_le.mp hfeas).2
  linarith

end BlockFlow.Ipm.Loop
