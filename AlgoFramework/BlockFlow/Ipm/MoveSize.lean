import BlockFlow.Ipm.Progress
import BlockFlow.Gen.Curvature

/-!
# Size of a move (paper Lemma 3.3), task P5

Explicit-constant form of paper Lemma 3.3. With `X*, y*` the center and its prices (zero
residual), any positive `X` and prices `y`, and `J(X) ≤ Γ`:
1. `Σ_i |X*_i − X_i| / X_i ≤ Γ + √(ν Γ)`;
2. `Σ_i |X_i (Aᵀ(y* − y))_i| ≤ (Γ + √(ν Γ)) + ‖W e‖₁ + 12 L (√(G(X) Γ) + Γ)`.
With `G(X) = O(m/ε)` and `Γ = O(m)` the second is the paper's `O(L √(mΓ/ε))`.

The cost gradient parameter is the true gradient (`Gen.Curvature.costGrad`) of the total
cost, which satisfies the curvature bound `L`.

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Ipm.MoveSize

open BlockFlow Finset

variable {I : BlockInstance}

private lemma one_le_mult (I : BlockInstance) (i : I.Coord) : 1 ≤ I.mult i := by
  rcases i with e | e | j
  · simp [BlockInstance.mult]
  · simp [BlockInstance.mult]
  · simp only [BlockInstance.mult]
    unfold BlockInstance.groupSize
    rcases I.group_nonempty j with ⟨e, he⟩
    have hmem : e ∈ Finset.univ.filter (fun e : Fin I.m => I.group e = j) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ e, he⟩
    have hpos : 0 < (Finset.univ.filter (fun e : Fin I.m => I.group e = j)).card :=
      Finset.card_pos.mpr ⟨e, hmem⟩
    have h1 : 1 ≤ (Finset.univ.filter (fun e : Fin I.m => I.group e = j)).card :=
      Nat.succ_le_of_lt hpos
    exact_mod_cast h1

private lemma bregC_nonneg_of_curv {L : ℝ}
    (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    {v w : Fin I.J → ℝ} (hv : ∀ j, 0 < v j) (hw : ∀ j, 0 < w j) :
    0 ≤ Progress.bregC I (Gen.Curvature.costGrad I.totalCost) v w := by
  exact Gen.Curvature.bregman_nonneg hcurv v w hv hw

lemma barrierPart_le_J_curv {L : ℝ}
    (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    (st : I.Stage) (hτ : 0 < st.tau) {Xs X : I.Coord → ℝ}
    (hXs : I.Pos Xs) (hX : I.Pos X) :
    Progress.barrierPart I Xs X ≤
      I.Jmeas (Gen.Curvature.costGrad I.totalCost) st Xs X := by
  rw [Progress.J_eq (Gen.Curvature.costGrad I.totalCost) st hXs hX]
  have hb1 : 0 ≤ Progress.bregC I (Gen.Curvature.costGrad I.totalCost)
      (I.loadOf X) (I.loadOf Xs) :=
    bregC_nonneg_of_curv hcurv (v := I.loadOf X) (w := I.loadOf Xs)
      (fun j => hX (.inr (.inr j))) (fun j => hXs (.inr (.inr j)))
  have hb2 : 0 ≤ Progress.bregC I (Gen.Curvature.costGrad I.totalCost)
      (I.loadOf Xs) (I.loadOf X) :=
    bregC_nonneg_of_curv hcurv (v := I.loadOf Xs) (w := I.loadOf X)
      (fun j => hXs (.inr (.inr j))) (fun j => hX (.inr (.inr j)))
  have hτle : 0 ≤ st.tau := le_of_lt hτ
  nlinarith [mul_nonneg hτle (add_nonneg hb1 hb2)]

private lemma tau_breg_le_J_curv {L : ℝ}
    (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    (st : I.Stage) (hτ : 0 < st.tau) {Xs X : I.Coord → ℝ}
    (hXs : I.Pos Xs) (hX : I.Pos X) :
    st.tau * Progress.bregC I (Gen.Curvature.costGrad I.totalCost)
      (I.loadOf X) (I.loadOf Xs) ≤
      I.Jmeas (Gen.Curvature.costGrad I.totalCost) st Xs X := by
  have hB : 0 ≤ Progress.barrierPart I Xs X := Progress.barrierPart_nonneg hXs hX
  have hb2 : 0 ≤ Progress.bregC I (Gen.Curvature.costGrad I.totalCost)
      (I.loadOf Xs) (I.loadOf X) :=
    bregC_nonneg_of_curv hcurv (v := I.loadOf Xs) (w := I.loadOf X)
      (fun j => hXs (.inr (.inr j))) (fun j => hX (.inr (.inr j)))
  have hτle : 0 ≤ st.tau := le_of_lt hτ
  have htb2 := mul_nonneg hτle hb2
  rw [Progress.J_eq (Gen.Curvature.costGrad I.totalCost) st hXs hX]
  linarith

-- Sketch: `mult i ≥ 1` (flows/slacks: 1; loads: groupSize ≥ 1 by `group_nonempty`), so
-- `Σ |Xs − X|/X = Σ |1 − Xs/X| ≤ Σ mult |1 − Xs/X|`, then `Progress.rel_close`. The
-- subgradient hypothesis of `rel_close` (`IsSubgrad`) is not available on the closed orthant
-- from `CurvatureBound`; instead reprove the needed step directly: `barrierPart ≤ J` follows
-- from `Progress.J_eq` plus nonnegativity of the two Bregman terms at the positive loads
-- (convexity of totalCost on the open orthant + `HasFDerivAt` from `ContDiffOn`: tangent line
-- below a convex differentiable function, `ConvexOn` lemmas), then
-- `Gen.Barrier.sum_mul_abs_one_sub_inv_le`.
/-- Paper Lemma 3.3, first bound. -/
theorem rel_move_le {L : ℝ} (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    (st : I.Stage) (hτ : 0 < st.tau) {Xs X : I.Coord → ℝ} (hXs : I.Pos Xs) (hX : I.Pos X)
    {Γ : ℝ} (hJ : I.Jmeas (Gen.Curvature.costGrad I.totalCost) st Xs X ≤ Γ) :
    ∑ i, |Xs i - X i| / X i ≤ Γ + Real.sqrt (I.nu * Γ) := by
  have hbar : ∑ i, I.mult i * Gen.Barrier.j (X i / Xs i) ≤ Γ := by
    have hle := barrierPart_le_J_curv hcurv st hτ hXs hX
    have h' : Progress.barrierPart I Xs X ≤ Γ := le_trans hle hJ
    simpa [Progress.barrierPart] using h'
  have hb := Gen.Barrier.sum_mul_abs_one_sub_inv_le (k := I.mult) (X := X) (Xs := Xs)
    (Γ := Γ) (fun i => le_of_lt (I.mult_pos i)) hX hXs hbar
  rw [I.sum_mult] at hb
  calc
    ∑ i, |Xs i - X i| / X i = ∑ i, |1 - Xs i / X i| := by
      apply Finset.sum_congr rfl
      intro i _
      have hXi : 0 < X i := hX i
      calc
        |Xs i - X i| / X i = |Xs i - X i| / |X i| := by rw [abs_of_pos hXi]
        _ = |(Xs i - X i) / X i| := by rw [abs_div]
        _ = |1 - Xs i / X i| := by
          have hEq : (Xs i - X i) / X i = -(1 - Xs i / X i) := by
            field_simp [ne_of_gt hXi]
            ring
          rw [hEq, abs_neg]
    _ ≤ ∑ i, I.mult i * |1 - Xs i / X i| := by
      apply Finset.sum_le_sum
      intro i _
      have hm := mul_le_mul_of_nonneg_right (one_le_mult I i)
        (abs_nonneg (1 - Xs i / X i))
      simpa using hm
    _ ≤ Γ + Real.sqrt (I.nu * Γ) := hb

-- Sketch: With `gC := costGrad totalCost`: `AT ys = gradPsi gC st Xs` (zero residual at the
-- center) and `AT y = gradPsi gC st X − residual`. So
-- `X_i (AT(ys − y))_i = X_i (gradPsi Xs − gradPsi X)_i + X_i e_i`.
-- Flow/slack coordinates: `X_i (1/X_i − 1/Xs_i) = 1 − X_i/Xs_i` (the c term cancels); load
-- coordinates: `k (1 − X/Xs) + τ X_z (gC(z*) − gC(z))_j`. Sum of `k_i |1 − X_i/Xs_i|`:
-- `Gen.Barrier.sum_mul_abs_one_sub_le` with `barrierPart ≤ J ≤ Γ` (as in `rel_move_le`).
-- Cost part: `τ Σ_j |z_j (gC z − gC z*)_j| ≤ τ·12L(√(C(z) D(z,z*)) + D(z,z*))` by
-- `Gen.Curvature.l1_grad_diff_bound` with x = z = loadOf X, v = z* = loadOf Xs (both positive).
-- `τ D(z,z*) ≤ J ≤ Γ` (J_eq, the other terms ≥ 0) and `τ C(z) ≤ G(X)` (c ≥ 0, X > 0), so
-- `τ √(C D) = √(τC · τD) ≤ √(G(X) Γ)` and `τ D ≤ Γ`. Triangle inequality to combine.
/-- Paper Lemma 3.3, second bound (explicit form). -/
theorem price_move_le {L : ℝ} (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    (st : I.Stage) (hτ : 0 < st.tau) (hc : ∀ i, 0 ≤ st.c i)
    {Xs X : I.Coord → ℝ} (hXs : I.Pos Xs) (hX : I.Pos X)
    {ys y : I.Row → ℝ}
    (hcenter : ∀ i, I.residual (Gen.Curvature.costGrad I.totalCost) st Xs ys i = 0)
    {Γ : ℝ} (hΓ : 0 ≤ Γ) (hJ : I.Jmeas (Gen.Curvature.costGrad I.totalCost) st Xs X ≤ Γ) :
    ∑ i, |X i * (I.AT ys i - I.AT y i)| ≤
      (Γ + Real.sqrt (I.nu * Γ)) +
        I.weightedResidual (Gen.Curvature.costGrad I.totalCost) st X y +
        12 * L * (Real.sqrt (I.Gval st X * Γ) + Γ) := by
  have hbar : ∑ i, I.mult i * Gen.Barrier.j (X i / Xs i) ≤ Γ := by
    have hle := barrierPart_le_J_curv hcurv st hτ hXs hX
    have h' : Progress.barrierPart I Xs X ≤ Γ := le_trans hle hJ
    simpa [Progress.barrierPart] using h'
  have hbar_abs := Gen.Barrier.sum_mul_abs_one_sub_le (k := I.mult) (X := X) (Xs := Xs)
    (Γ := Γ) (fun i => le_of_lt (I.mult_pos i)) hX hXs hbar
  rw [I.sum_mult] at hbar_abs
  have hterm : ∀ i : I.Coord, X i * (I.AT ys i - I.AT y i) =
      X i * (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs i -
        I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X i) +
      X i * I.residual (Gen.Curvature.costGrad I.totalCost) st X y i := by
    intro i
    have hc0 := hcenter i
    unfold BlockInstance.residual at hc0
    have hys : I.AT ys i = I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs i := by
      linarith
    unfold BlockInstance.residual
    rw [hys]
    ring
  have htri : (∑ i, |X i * (I.AT ys i - I.AT y i)|) ≤
      (∑ i, |X i * (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs i -
        I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X i)|) +
      I.weightedResidual (Gen.Curvature.costGrad I.totalCost) st X y := by
    calc
      (∑ i, |X i * (I.AT ys i - I.AT y i)|)
          = ∑ i, |X i * (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs i -
              I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X i) +
              X i * I.residual (Gen.Curvature.costGrad I.totalCost) st X y i| := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hterm i]
      _ ≤ ∑ i, (|X i * (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs i -
              I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X i)| +
              |X i * I.residual (Gen.Curvature.costGrad I.totalCost) st X y i|) :=
            Finset.sum_le_sum fun i _ => abs_add_le _ _
      _ = (∑ i, |X i * (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs i -
              I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X i)|) +
            I.weightedResidual (Gen.Curvature.costGrad I.totalCost) st X y := by
            rw [Finset.sum_add_distrib]
            rfl
  have hflow : ∀ e : Fin I.m,
      |X (.inl e) * (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs (.inl e) -
        I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X (.inl e))|
      = I.mult (.inl e) * |1 - X (.inl e) / Xs (.inl e)| := by
    intro e
    have hX0 : X (.inl e) ≠ 0 := ne_of_gt (hX (.inl e))
    have hXs0 : Xs (.inl e) ≠ 0 := ne_of_gt (hXs (.inl e))
    simp only [BlockInstance.gradPsi, BlockInstance.mult, one_mul]
    congr 1
    field_simp [hX0, hXs0]
    ring
  have hslack : ∀ e : Fin I.m,
      |X (.inr (.inl e)) *
        (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs (.inr (.inl e)) -
         I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X (.inr (.inl e)))| =
      I.mult (.inr (.inl e)) * |1 - X (.inr (.inl e)) / Xs (.inr (.inl e))| := by
    intro e
    have hX0 : X (.inr (.inl e)) ≠ 0 := ne_of_gt (hX (.inr (.inl e)))
    have hXs0 : Xs (.inr (.inl e)) ≠ 0 := ne_of_gt (hXs (.inr (.inl e)))
    simp only [BlockInstance.gradPsi, BlockInstance.mult, one_mul]
    congr 1
    field_simp [hX0, hXs0]
    ring
  have hload_eq : ∀ j : Fin I.J,
      X (.inr (.inr j)) *
        (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs (.inr (.inr j)) -
         I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X (.inr (.inr j))) =
      I.mult (.inr (.inr j)) * (1 - I.loadOf X j / I.loadOf Xs j) +
        st.tau * (I.loadOf X j *
          ((Gen.Curvature.costGrad I.totalCost) (I.loadOf Xs) j -
           (Gen.Curvature.costGrad I.totalCost) (I.loadOf X) j)) := by
    intro j
    have hX0 : X (.inr (.inr j)) ≠ 0 := ne_of_gt (hX (.inr (.inr j)))
    have hXs0 : Xs (.inr (.inr j)) ≠ 0 := ne_of_gt (hXs (.inr (.inr j)))
    simp only [BlockInstance.gradPsi, BlockInstance.mult, BlockInstance.loadOf]
    field_simp [hX0, hXs0]
    ring
  have hload_abs : ∀ j : Fin I.J,
      |X (.inr (.inr j)) *
        (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs (.inr (.inr j)) -
         I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X (.inr (.inr j)))| ≤
      I.mult (.inr (.inr j)) * |1 - I.loadOf X j / I.loadOf Xs j| +
        st.tau * |I.loadOf X j *
          ((Gen.Curvature.costGrad I.totalCost) (I.loadOf Xs) j -
           (Gen.Curvature.costGrad I.totalCost) (I.loadOf X) j)| := by
    intro j
    rw [hload_eq j]
    calc
      |I.mult (.inr (.inr j)) * (1 - I.loadOf X j / I.loadOf Xs j) +
          st.tau * (I.loadOf X j *
            ((Gen.Curvature.costGrad I.totalCost) (I.loadOf Xs) j -
             (Gen.Curvature.costGrad I.totalCost) (I.loadOf X) j))|
          ≤ |I.mult (.inr (.inr j)) * (1 - I.loadOf X j / I.loadOf Xs j)| +
              |st.tau * (I.loadOf X j *
                ((Gen.Curvature.costGrad I.totalCost) (I.loadOf Xs) j -
                 (Gen.Curvature.costGrad I.totalCost) (I.loadOf X) j))| :=
            abs_add_le _ _
      _ = I.mult (.inr (.inr j)) * |1 - I.loadOf X j / I.loadOf Xs j| +
            st.tau * |I.loadOf X j *
              ((Gen.Curvature.costGrad I.totalCost) (I.loadOf Xs) j -
               (Gen.Curvature.costGrad I.totalCost) (I.loadOf X) j)| := by
            rw [abs_mul, abs_mul, abs_of_pos (I.mult_pos _), abs_of_pos hτ]
  have hf_split : (∑ i : I.Coord,
        |X i * (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs i -
          I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X i)|) =
      (∑ e : Fin I.m, |X (.inl e) *
        (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs (.inl e) -
         I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X (.inl e))|) +
      (∑ e : Fin I.m, |X (.inr (.inl e)) *
        (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs (.inr (.inl e)) -
         I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X (.inr (.inl e)))|) +
      (∑ j : Fin I.J, |X (.inr (.inr j)) *
        (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs (.inr (.inr j)) -
         I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X (.inr (.inr j)))|) := by
    rw [Fintype.sum_sum_type]
    rw [Fintype.sum_sum_type]
    ring
  have hg_split : (∑ i : I.Coord, I.mult i * |1 - X i / Xs i|) =
      (∑ e : Fin I.m, I.mult (.inl e) * |1 - X (.inl e) / Xs (.inl e)|) +
      (∑ e : Fin I.m,
        I.mult (.inr (.inl e)) * |1 - X (.inr (.inl e)) / Xs (.inr (.inl e))|) +
      (∑ j : Fin I.J,
        I.mult (.inr (.inr j)) * |1 - X (.inr (.inr j)) / Xs (.inr (.inr j))|) := by
    rw [Fintype.sum_sum_type]
    rw [Fintype.sum_sum_type]
    ring
  have hflow_sum :
      (∑ e : Fin I.m, |X (.inl e) *
        (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs (.inl e) -
         I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X (.inl e))|)
      = ∑ e : Fin I.m, I.mult (.inl e) * |1 - X (.inl e) / Xs (.inl e)| :=
    Finset.sum_congr rfl fun e _ => hflow e
  have hslack_sum :
      (∑ e : Fin I.m, |X (.inr (.inl e)) *
        (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs (.inr (.inl e)) -
         I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X (.inr (.inl e)))|)
      = ∑ e : Fin I.m,
        I.mult (.inr (.inl e)) * |1 - X (.inr (.inl e)) / Xs (.inr (.inl e))| :=
    Finset.sum_congr rfl fun e _ => hslack e
  have hload_sum :
      (∑ j : Fin I.J, |X (.inr (.inr j)) *
        (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs (.inr (.inr j)) -
         I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X (.inr (.inr j)))|)
      ≤ (∑ j : Fin I.J,
          I.mult (.inr (.inr j)) * |1 - X (.inr (.inr j)) / Xs (.inr (.inr j))|) +
        st.tau * ∑ j : Fin I.J, |I.loadOf X j *
          ((Gen.Curvature.costGrad I.totalCost) (I.loadOf Xs) j -
           (Gen.Curvature.costGrad I.totalCost) (I.loadOf X) j)| := by
    have h1 : (∑ j : Fin I.J, |X (.inr (.inr j)) *
        (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs (.inr (.inr j)) -
         I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X (.inr (.inr j)))|)
        ≤ ∑ j : Fin I.J,
          (I.mult (.inr (.inr j)) * |1 - X (.inr (.inr j)) / Xs (.inr (.inr j))| +
            st.tau * |I.loadOf X j *
              ((Gen.Curvature.costGrad I.totalCost) (I.loadOf Xs) j -
               (Gen.Curvature.costGrad I.totalCost) (I.loadOf X) j)|) :=
      Finset.sum_le_sum fun j _ => hload_abs j
    calc
      (∑ j : Fin I.J, |X (.inr (.inr j)) *
        (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs (.inr (.inr j)) -
         I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X (.inr (.inr j)))|)
          ≤ ∑ j : Fin I.J,
            (I.mult (.inr (.inr j)) * |1 - X (.inr (.inr j)) / Xs (.inr (.inr j))| +
              st.tau * |I.loadOf X j *
                ((Gen.Curvature.costGrad I.totalCost) (I.loadOf Xs) j -
                 (Gen.Curvature.costGrad I.totalCost) (I.loadOf X) j)|) := h1
      _ = (∑ j : Fin I.J,
            I.mult (.inr (.inr j)) * |1 - X (.inr (.inr j)) / Xs (.inr (.inr j))|) +
          ∑ j : Fin I.J, st.tau * |I.loadOf X j *
            ((Gen.Curvature.costGrad I.totalCost) (I.loadOf Xs) j -
             (Gen.Curvature.costGrad I.totalCost) (I.loadOf X) j)| :=
          Finset.sum_add_distrib
      _ = (∑ j : Fin I.J,
            I.mult (.inr (.inr j)) * |1 - X (.inr (.inr j)) / Xs (.inr (.inr j))|) +
          st.tau * ∑ j : Fin I.J, |I.loadOf X j *
            ((Gen.Curvature.costGrad I.totalCost) (I.loadOf Xs) j -
             (Gen.Curvature.costGrad I.totalCost) (I.loadOf X) j)| := by
          rw [Finset.mul_sum]
  have hA_bound :
      (∑ i : I.Coord, |X i * (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs i -
        I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X i)|)
      ≤ (∑ i : I.Coord, I.mult i * |1 - X i / Xs i|) +
        st.tau * ∑ j : Fin I.J, |I.loadOf X j *
          ((Gen.Curvature.costGrad I.totalCost) (I.loadOf Xs) j -
           (Gen.Curvature.costGrad I.totalCost) (I.loadOf X) j)| := by
    rw [hg_split]
    rw [hf_split, hflow_sum, hslack_sum]
    linarith [hload_sum]
  have hz : I.loadOf X ∈ Gen.Curvature.posOrthant (J := I.J) :=
    fun j => hX (.inr (.inr j))
  have hzs : I.loadOf Xs ∈ Gen.Curvature.posOrthant (J := I.J) :=
    fun j => hXs (.inr (.inr j))
  have hcost := Gen.Curvature.l1_grad_diff_bound hcurv (I.loadOf X) (I.loadOf Xs) hz hzs
  have hS_eq : (∑ j : Fin I.J, |I.loadOf X j *
        ((Gen.Curvature.costGrad I.totalCost) (I.loadOf Xs) j -
         (Gen.Curvature.costGrad I.totalCost) (I.loadOf X) j)|)
      = ∑ j : Fin I.J, |I.loadOf X j *
        ((Gen.Curvature.costGrad I.totalCost) (I.loadOf X) j -
         (Gen.Curvature.costGrad I.totalCost) (I.loadOf Xs) j)| := by
    apply Finset.sum_congr rfl
    intro j _
    have hneg : I.loadOf X j *
          ((Gen.Curvature.costGrad I.totalCost) (I.loadOf Xs) j -
           (Gen.Curvature.costGrad I.totalCost) (I.loadOf X) j) =
        -(I.loadOf X j *
          ((Gen.Curvature.costGrad I.totalCost) (I.loadOf X) j -
           (Gen.Curvature.costGrad I.totalCost) (I.loadOf Xs) j)) := by ring
    rw [hneg, abs_neg]
  have hcost' :
      (∑ j : Fin I.J, |I.loadOf X j *
        ((Gen.Curvature.costGrad I.totalCost) (I.loadOf Xs) j -
         (Gen.Curvature.costGrad I.totalCost) (I.loadOf X) j)|)
      ≤ 12 * L * (Real.sqrt (I.totalCost (I.loadOf X) *
          Gen.Curvature.bregman I.totalCost (I.loadOf X) (I.loadOf Xs)) +
          Gen.Curvature.bregman I.totalCost (I.loadOf X) (I.loadOf Xs)) := by
    rw [hS_eq]
    exact hcost
  have hD_eq : Gen.Curvature.bregman I.totalCost (I.loadOf X) (I.loadOf Xs) =
      Progress.bregC I (Gen.Curvature.costGrad I.totalCost)
        (I.loadOf X) (I.loadOf Xs) := rfl
  have htauD : st.tau *
      Gen.Curvature.bregman I.totalCost (I.loadOf X) (I.loadOf Xs) ≤ Γ := by
    have h := tau_breg_le_J_curv hcurv st hτ hXs hX
    rw [hD_eq]
    exact le_trans h hJ
  have hD_nonneg : 0 ≤ Gen.Curvature.bregman I.totalCost (I.loadOf X) (I.loadOf Xs) :=
    Gen.Curvature.bregman_nonneg hcurv (I.loadOf X) (I.loadOf Xs) hz hzs
  have hCz_nonneg : 0 ≤ I.totalCost (I.loadOf X) :=
    hcurv.2.2.1 (I.loadOf X) hz
  have hsumc_nonneg : 0 ≤ ∑ i, st.c i * X i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (le_of_lt (hX i))
  have hτCz_le_G : st.tau * I.totalCost (I.loadOf X) ≤ I.Gval st X := by
    unfold BlockInstance.Gval
    linarith
  have hG_nonneg : 0 ≤ I.Gval st X := by
    unfold BlockInstance.Gval
    exact add_nonneg (mul_nonneg (le_of_lt hτ) hCz_nonneg) hsumc_nonneg
  have hsqrt_le : st.tau *
      Real.sqrt (I.totalCost (I.loadOf X) *
        Gen.Curvature.bregman I.totalCost (I.loadOf X) (I.loadOf Xs)) ≤
      Real.sqrt (I.Gval st X * Γ) := by
    have hprod : (st.tau * I.totalCost (I.loadOf X)) *
        (st.tau * Gen.Curvature.bregman I.totalCost (I.loadOf X) (I.loadOf Xs)) ≤
        I.Gval st X * Γ :=
      mul_le_mul hτCz_le_G htauD
        (mul_nonneg (le_of_lt hτ) hD_nonneg) hG_nonneg
    have heq : st.tau *
        Real.sqrt (I.totalCost (I.loadOf X) *
          Gen.Curvature.bregman I.totalCost (I.loadOf X) (I.loadOf Xs))
        = Real.sqrt ((st.tau * I.totalCost (I.loadOf X)) *
          (st.tau * Gen.Curvature.bregman I.totalCost (I.loadOf X) (I.loadOf Xs))) := by
      rw [show (st.tau * I.totalCost (I.loadOf X)) *
          (st.tau * Gen.Curvature.bregman I.totalCost (I.loadOf X) (I.loadOf Xs)) =
          st.tau ^ 2 * (I.totalCost (I.loadOf X) *
            Gen.Curvature.bregman I.totalCost (I.loadOf X) (I.loadOf Xs)) by ring]
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ st.tau ^ 2)]
      rw [Real.sqrt_sq (le_of_lt hτ)]
    rw [heq]
    exact Real.sqrt_le_sqrt hprod
  have hS_bound : st.tau *
      (∑ j : Fin I.J, |I.loadOf X j *
        ((Gen.Curvature.costGrad I.totalCost) (I.loadOf Xs) j -
         (Gen.Curvature.costGrad I.totalCost) (I.loadOf X) j)|)
      ≤ 12 * L * (Real.sqrt (I.Gval st X * Γ) + Γ) := by
    have hτS := mul_le_mul_of_nonneg_left hcost' (le_of_lt hτ)
    have hLnonneg : 0 ≤ L := le_trans zero_le_one hcurv.1
    have hτsum : st.tau *
        (Real.sqrt (I.totalCost (I.loadOf X) *
          Gen.Curvature.bregman I.totalCost (I.loadOf X) (I.loadOf Xs)) +
          Gen.Curvature.bregman I.totalCost (I.loadOf X) (I.loadOf Xs)) ≤
        Real.sqrt (I.Gval st X * Γ) + Γ := by
      calc
        st.tau * (Real.sqrt (I.totalCost (I.loadOf X) *
              Gen.Curvature.bregman I.totalCost (I.loadOf X) (I.loadOf Xs)) +
              Gen.Curvature.bregman I.totalCost (I.loadOf X) (I.loadOf Xs))
            = st.tau * Real.sqrt (I.totalCost (I.loadOf X) *
                Gen.Curvature.bregman I.totalCost (I.loadOf X) (I.loadOf Xs)) +
              st.tau * Gen.Curvature.bregman I.totalCost (I.loadOf X) (I.loadOf Xs) := by
              ring
        _ ≤ Real.sqrt (I.Gval st X * Γ) + Γ := add_le_add hsqrt_le htauD
    calc
      st.tau *
          (∑ j : Fin I.J, |I.loadOf X j *
            ((Gen.Curvature.costGrad I.totalCost) (I.loadOf Xs) j -
             (Gen.Curvature.costGrad I.totalCost) (I.loadOf X) j)|)
          ≤ st.tau * (12 * L * (Real.sqrt (I.totalCost (I.loadOf X) *
              Gen.Curvature.bregman I.totalCost (I.loadOf X) (I.loadOf Xs)) +
              Gen.Curvature.bregman I.totalCost (I.loadOf X) (I.loadOf Xs))) := hτS
      _ = 12 * L * (st.tau * (Real.sqrt (I.totalCost (I.loadOf X) *
              Gen.Curvature.bregman I.totalCost (I.loadOf X) (I.loadOf Xs)) +
              Gen.Curvature.bregman I.totalCost (I.loadOf X) (I.loadOf Xs))) := by ring
      _ ≤ 12 * L * (Real.sqrt (I.Gval st X * Γ) + Γ) :=
          mul_le_mul_of_nonneg_left hτsum (mul_nonneg (by norm_num) hLnonneg)
  have hA_final :
      (∑ i : I.Coord, |X i * (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs i -
        I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X i)|)
      ≤ (Γ + Real.sqrt (I.nu * Γ)) +
        12 * L * (Real.sqrt (I.Gval st X * Γ) + Γ) := by
    linarith [hA_bound, hbar_abs, hS_bound]
  calc
    (∑ i, |X i * (I.AT ys i - I.AT y i)|)
        ≤ (∑ i, |X i * (I.gradPsi (Gen.Curvature.costGrad I.totalCost) st Xs i -
            I.gradPsi (Gen.Curvature.costGrad I.totalCost) st X i)|) +
          I.weightedResidual (Gen.Curvature.costGrad I.totalCost) st X y := htri
    _ ≤ ((Γ + Real.sqrt (I.nu * Γ)) +
          12 * L * (Real.sqrt (I.Gval st X * Γ) + Γ)) +
          I.weightedResidual (Gen.Curvature.costGrad I.totalCost) st X y := by
          linarith [hA_final]
    _ = (Γ + Real.sqrt (I.nu * Γ)) +
          I.weightedResidual (Gen.Curvature.costGrad I.totalCost) st X y +
          12 * L * (Real.sqrt (I.Gval st X * Γ) + Γ) := by ring

end BlockFlow.Ipm.MoveSize
