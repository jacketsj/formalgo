import BlockFlow.Ipm.CenterMoves
import BlockFlow.Ipm.Progress

/-!
# Residuals and objective of the new point (paper §4, proof of Lemma 2.2), task P8b4

For an approximate solution `(r, v)` of the refinement system (all residual coordinates
`≤ η`), with `X' = moved X h r` (`r` in the domain) and `y' = movedPrices … v`:
1. `price_bound`: `|⟨colQ_k, A X' − b'⟩| ≤ h (η + µ |H v_k|)`;
2. `primal_bound`: `|X'_c (∇ψ(X') − Aᵀ y')_c| ≤ (1 + h |r_c|) · αh · (η + µ |H r_c|)`;
3. `G_expand`: `G(X') ≤ G(X*) + ⟨y*, A X' − b'⟩ + Σ k_i (X'_i / X*_i − 1) + J(X')`;
4. `price_pairing_bound`: if `Aᵀ y* = Aᵀ(Σ_k w_k colQ_k)`, then
   `|⟨y*, A X' − b'⟩| ≤ Σ_k |w_k| · |⟨colQ_k, A X' − b'⟩|`.

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Ipm.Saddle

open BlockFlow Finset

variable {I : BlockInstance}

-- Sketch: `priceResidual_eq` (with the domain hypothesis) gives
-- ⟨colQ_k, A X' − b'⟩ / h = priceResidual − µ H(v_k); take absolute values, triangle inequality,
-- multiply by h > 0.
theorem price_bound (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu η : ℝ}
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (hyp : Hyp I X 𝒞 gC h α mu) (hτ : 0 ≤ st.tau)
    (r : Fin (Fintype.card I.Coord) → ℝ) (v : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)) → ℝ)
    (hr : ∀ c, -1 / h < r c)
    (hres : ∀ j, |(system X y st gC 𝒞 hyp hτ).priceResidual r v j| ≤ η)
    (k : Fin 𝒞.length ⊕ Fin I.J) :
    |∑ row, colQ I X 𝒞 k row *
        (I.A (moved I X h (fun d => r (Fintype.equivFin I.Coord d))) row - I.rhs row)| ≤
      h * (η + mu * |H (v (Fintype.equivFin _ k))|) := by
  let E := Fintype.equivFin I.Coord
  let Ep := Fintype.equivFin (Fin 𝒞.length ⊕ Fin I.J)
  let rC : I.Coord → ℝ := fun d => r (E d)
  have hpr := priceResidual_eq (I := I) X y st gC 𝒞 hyp hτ r v k hr
  have hresk := hres (Ep k)
  have hS : (∑ row, colQ I X 𝒞 k row *
      (I.A (moved I X h rC) row - I.rhs row)) =
      h * ((system X y st gC 𝒞 hyp hτ).priceResidual r v (Ep k) -
        mu * H (v (Ep k))) := by
    rw [hpr]
    have hh : h ≠ 0 := hyp.h_pos.ne'
    field_simp [hh]
    ring
  rw [hS, abs_mul, abs_of_pos hyp.h_pos]
  apply mul_le_mul_of_nonneg_left ?_ (le_of_lt hyp.h_pos)
  calc
    |(system X y st gC 𝒞 hyp hτ).priceResidual r v (Ep k) - mu * H (v (Ep k))|
        ≤ |(system X y st gC 𝒞 hyp hτ).priceResidual r v (Ep k)| +
            |mu * H (v (Ep k))| := abs_sub _ _
    _ ≤ η + mu * |H (v (Ep k))| := by
          have hmuabs : |mu * H (v (Ep k))| = mu * |H (v (Ep k))| := by
            rw [abs_mul, abs_of_pos hyp.mu_pos]
          rw [hmuabs]
          exact add_le_add hresk le_rfl

-- Sketch: `primalResidual_eq` gives X_c/(αh)·e'_c = primalResidual − µ H(r_c) with
-- e' = gradPsi(X') − AT y'. X'_c = X_c (1 + h r_c) on the domain (unclamped), so
-- X'_c e'_c = (1 + h r_c)·αh·(primalResidual − µH(r_c)); |1 + h r_c| ≤ 1 + h|r_c|.
theorem primal_bound (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu η : ℝ}
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (hyp : Hyp I X 𝒞 gC h α mu) (hτ : 0 ≤ st.tau)
    (r : Fin (Fintype.card I.Coord) → ℝ) (v : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)) → ℝ)
    (hr : ∀ c, -1 / h < r c)
    (hres : ∀ c, |(system X y st gC 𝒞 hyp hτ).primalResidual r v c| ≤ η) (c : I.Coord) :
    |moved I X h (fun d => r (Fintype.equivFin I.Coord d)) c *
        (I.gradPsi gC st (moved I X h (fun d => r (Fintype.equivFin I.Coord d))) c -
          I.AT (movedPrices I X 𝒞 y α h (fun k => v (Fintype.equivFin _ k))) c)| ≤
      (1 + h * |r (Fintype.equivFin I.Coord c)|) * (α * h) *
        (η + mu * |H (r (Fintype.equivFin I.Coord c))|) := by
  let E := Fintype.equivFin I.Coord
  let rC : I.Coord → ℝ := fun d => r (E d)
  let X' := moved I X h rC
  let y' := movedPrices I X 𝒞 y α h (fun k => v (Fintype.equivFin _ k))
  let R := (system X y st gC 𝒞 hyp hτ).primalResidual r v (E c)
  let e : ℝ := I.gradPsi gC st X' c - I.AT y' c
  have hpr := primalResidual_eq (I := I) X y st gC 𝒞 hyp hτ r v c
  have hresC := hres (E c)
  have hfac : X' c = X c * (1 + h * r (E c)) := by
    dsimp [X']
    unfold moved
    have hfacpos : 0 < 1 + h * r (E c) := by
      have h1 := mul_lt_mul_of_pos_left (hr (E c)) hyp.h_pos
      have hmul : h * (-1 / h) = -1 := by field_simp [hyp.h_pos.ne']
      linarith
    rw [if_pos hfacpos]
  have hh : h ≠ 0 := hyp.h_pos.ne'
  have hα : α ≠ 0 := hyp.α_pos.ne'
  have hXc : X c ≠ 0 := (hyp.pos c).ne'
  have hprod : X' c * e = (1 + h * r (E c)) * (α * h) * (R - mu * H (r (E c))) := by
    dsimp only [e, R, y']
    rw [hfac, hpr]
    field_simp [hh, hα, hXc]
    ring
  change |X' c * e| ≤ (1 + h * |r (E c)|) * (α * h) *
      (η + mu * |H (r (E c))|)
  rw [hprod, abs_mul, abs_mul]
  have hαh : 0 < α * h := mul_pos hyp.α_pos hyp.h_pos
  rw [abs_of_pos hαh]
  have hfacabs : |1 + h * r (E c)| ≤ 1 + h * |r (E c)| := by
    calc
      |1 + h * r (E c)| ≤ |(1 : ℝ)| + |h * r (E c)| := abs_add_le _ _
      _ = 1 + h * |r (E c)| := by
            rw [abs_one, abs_mul, abs_of_pos hyp.h_pos]
  have hR : |R - mu * H (r (E c))| ≤ η + mu * |H (r (E c))| := by
    dsimp [R]
    calc
      |(system X y st gC 𝒞 hyp hτ).primalResidual r v (E c) - mu * H (r (E c))|
          ≤ |(system X y st gC 𝒞 hyp hτ).primalResidual r v (E c)| +
              |mu * H (r (E c))| := abs_sub _ _
      _ ≤ η + mu * |H (r (E c))| := by
            have hmuabs : |mu * H (r (E c))| = mu * |H (r (E c))| := by
              rw [abs_mul, abs_of_pos hyp.mu_pos]
            rw [hmuabs]
            exact add_le_add hresC le_rfl
  have hfac_nonneg : 0 ≤ 1 + h * |r (E c)| := by
    have := abs_nonneg (r (E c))
    nlinarith [hyp.h_pos]
  have h1 : |1 + h * r (E c)| * (α * h) ≤ (1 + h * |r (E c)|) * (α * h) :=
    mul_le_mul_of_nonneg_right hfacabs hαh.le
  exact mul_le_mul h1 hR (abs_nonneg _) (mul_nonneg hfac_nonneg hαh.le)

-- Sketch: G is convex with gradient ∇G(X*) = gradPsi(X*) + k/X* (the barrier part removed) =
-- AT y* + k/X* at the center (zero residual). Write G(X') = G(X*) + ⟨∇G(X*), X' − X*⟩ + D_G(X',X*)
-- (definition of the Bregman gap). ⟨AT y*, X' − X*⟩ = ⟨y*, A X' − A X*⟩ = ⟨y*, A X' − b'⟩
-- (`I.pairing_AT`, X* on the slice); ⟨k/X*, X' − X*⟩ = Σ k(X'/X* − 1). D_G(X',X*) =
-- τ·bregC(z', z*) (the linear part has zero gap) ≤ J(X') by `Progress.J_eq` and nonnegativity of
-- the other terms (barrierPart ≥ 0, bregC(z*, z') ≥ 0 from `Gen.Curvature.bregman_nonneg`).
theorem G_expand {L : ℝ} (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    (st : I.Stage) (hτ : 0 < st.tau) {Xs X' : I.Coord → ℝ} {ys : I.Row → ℝ}
    (hXs : I.Pos Xs) (hslice : I.OnSlice Xs) (hX' : I.Pos X')
    (hcenter : ∀ i, I.residual (Gen.Curvature.costGrad I.totalCost) st Xs ys i = 0) :
    I.Gval st X' ≤ I.Gval st Xs + (∑ row, ys row * (I.A X' row - I.rhs row)) +
      (∑ i, I.mult i * (X' i / Xs i - 1)) +
      I.Jmeas (Gen.Curvature.costGrad I.totalCost) st Xs X' := by
  let gC : (Fin I.J → ℝ) → Fin I.J → ℝ := Gen.Curvature.costGrad I.totalCost
  have hgrad : I.gradPsi gC st Xs = I.AT ys := by
    funext i
    have h := hcenter i
    simp only [BlockInstance.residual] at h
    linarith
  have hAsub : I.A (X' - Xs) = fun row => I.A X' row - I.rhs row := by
    funext row
    have h := congrFun ((BlockFlow.Ipm.Center.ALinear I).map_sub X' Xs) row
    simpa [BlockFlow.Ipm.Center.ALinear, Pi.sub_apply, hslice row] using h
  have hpair : (∑ row, ys row * (I.A X' row - I.rhs row)) =
      ∑ i, I.AT ys i * (X' i - Xs i) := by
    calc
      (∑ row, ys row * (I.A X' row - I.rhs row))
          = ∑ row, ys row * I.A (X' - Xs) row := by rw [hAsub]
      _ = ∑ i, I.AT ys i * (X' - Xs) i := (I.pairing_AT (X' - Xs) ys).symm
  have hcsum : (∑ i, st.c i * (X' i - Xs i)) =
      (∑ i, st.c i * X' i) - ∑ i, st.c i * Xs i := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hgradG_sum : (∑ i, BlockFlow.Ipm.Center.gradG I gC st Xs i * (X' i - Xs i)) =
      (∑ i, st.c i * (X' i - Xs i)) +
        st.tau * ∑ j, gC (I.loadOf Xs) j * (I.loadOf X' j - I.loadOf Xs j) := by
    simp only [Fintype.sum_sum_type, BlockFlow.Ipm.Center.gradG, BlockInstance.loadOf]
    have hload : (∑ x : Fin I.J,
        (st.tau * gC (I.loadOf Xs) x + st.c (.inr (.inr x))) *
          (X' (.inr (.inr x)) - Xs (.inr (.inr x)))) =
        (∑ x : Fin I.J, st.c (.inr (.inr x)) * (X' (.inr (.inr x)) - Xs (.inr (.inr x)))) +
          st.tau * ∑ x : Fin I.J,
            gC (I.loadOf Xs) x * (X' (.inr (.inr x)) - Xs (.inr (.inr x))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hload]
    ring
  have hGdiff : I.Gval st X' - I.Gval st Xs =
      (∑ i, BlockFlow.Ipm.Center.gradG I gC st Xs i * (X' i - Xs i)) +
        st.tau * Progress.bregC I gC (I.loadOf X') (I.loadOf Xs) := by
    calc
      I.Gval st X' - I.Gval st Xs
          = st.tau * (I.totalCost (I.loadOf X') - I.totalCost (I.loadOf Xs)) +
              ((∑ i, st.c i * X' i) - ∑ i, st.c i * Xs i) := by
                unfold BlockInstance.Gval
                ring
      _ = st.tau * (I.totalCost (I.loadOf X') - I.totalCost (I.loadOf Xs)) +
              ∑ i, st.c i * (X' i - Xs i) := by rw [← hcsum]
      _ = (∑ i, BlockFlow.Ipm.Center.gradG I gC st Xs i * (X' i - Xs i)) +
              st.tau * Progress.bregC I gC (I.loadOf X') (I.loadOf Xs) := by
                rw [hgradG_sum]
                unfold Progress.bregC
                ring
  have hgrad_psi : ∀ i : I.Coord, I.gradPsi gC st Xs i =
      BlockFlow.Ipm.Center.gradG I gC st Xs i - I.mult i / Xs i := by
    intro i
    rcases i with e | e | j <;>
      simp [BlockInstance.gradPsi, BlockFlow.Ipm.Center.gradG, BlockInstance.mult]
  have hgrad_split : (∑ i, BlockFlow.Ipm.Center.gradG I gC st Xs i * (X' i - Xs i)) =
      (∑ i, I.gradPsi gC st Xs i * (X' i - Xs i)) +
        ∑ i, I.mult i / Xs i * (X' i - Xs i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hgrad_psi i]
    ring
  have hbarrier : (∑ i, I.mult i / Xs i * (X' i - Xs i)) =
      ∑ i, I.mult i * (X' i / Xs i - 1) := by
    apply Finset.sum_congr rfl
    intro i _
    have hx : Xs i ≠ 0 := (hXs i).ne'
    field_simp [hx]
  have hG_exact : I.Gval st X' =
      I.Gval st Xs + (∑ row, ys row * (I.A X' row - I.rhs row)) +
        (∑ i, I.mult i * (X' i / Xs i - 1)) +
        st.tau * Progress.bregC I gC (I.loadOf X') (I.loadOf Xs) := by
    have h := hGdiff
    rw [hgrad_split] at h
    have hpsi : (∑ i, I.gradPsi gC st Xs i * (X' i - Xs i)) =
        ∑ i, I.AT ys i * (X' i - Xs i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [congrFun hgrad i]
    rw [hpsi, hpair.symm, hbarrier] at h
    linarith
  have hb1 : 0 ≤ Progress.bregC I gC (I.loadOf X') (I.loadOf Xs) :=
    Gen.Curvature.bregman_nonneg hcurv (I.loadOf X') (I.loadOf Xs)
      (fun j => hX' (.inr (.inr j))) (fun j => hXs (.inr (.inr j)))
  have hb2 : 0 ≤ Progress.bregC I gC (I.loadOf Xs) (I.loadOf X') :=
    Gen.Curvature.bregman_nonneg hcurv (I.loadOf Xs) (I.loadOf X')
      (fun j => hXs (.inr (.inr j))) (fun j => hX' (.inr (.inr j)))
  have hB : 0 ≤ Progress.barrierPart I Xs X' :=
    Progress.barrierPart_nonneg (I := I) hXs hX'
  have hJ := Progress.J_eq (I := I) gC st hXs hX'
  have hleJ : st.tau * Progress.bregC I gC (I.loadOf X') (I.loadOf Xs) ≤
      I.Jmeas gC st Xs X' := by
    have hsum : st.tau * Progress.bregC I gC (I.loadOf X') (I.loadOf Xs) ≤
        st.tau * (Progress.bregC I gC (I.loadOf X') (I.loadOf Xs) +
          Progress.bregC I gC (I.loadOf Xs) (I.loadOf X')) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb2) hτ.le
    have h2 : st.tau * (Progress.bregC I gC (I.loadOf X') (I.loadOf Xs) +
          Progress.bregC I gC (I.loadOf Xs) (I.loadOf X')) ≤
        I.Jmeas gC st Xs X' := by
      rw [hJ]
      exact le_add_of_nonneg_left hB
    exact le_trans hsum h2
  rw [hG_exact]
  linarith [hleJ]

-- Sketch: ⟨ys, A X' − b'⟩ = ⟨ys, A(X' − Xs)⟩ = ⟨AT ys, X' − Xs⟩ (`pairing_AT`, slice) =
-- ⟨AT(Σ w_k colQ_k), X' − Xs⟩ = Σ_k w_k ⟨colQ_k, A(X' − Xs)⟩ = Σ_k w_k ⟨colQ_k, A X' − b'⟩; then
-- the triangle inequality.
theorem price_pairing_bound (X : I.Coord → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m))))
    {Xs X' : I.Coord → ℝ} {ys : I.Row → ℝ} (hslice : I.OnSlice Xs)
    (w : Fin 𝒞.length ⊕ Fin I.J → ℝ)
    (hrep : I.AT ys = I.AT (fun row => ∑ k, w k * colQ I X 𝒞 k row)) :
    |∑ row, ys row * (I.A X' row - I.rhs row)| ≤
      ∑ k, |w k| * |∑ row, colQ I X 𝒞 k row * (I.A X' row - I.rhs row)| := by
  have hAsub : I.A (X' - Xs) = fun row => I.A X' row - I.rhs row := by
    funext row
    have h := congrFun ((BlockFlow.Ipm.Center.ALinear I).map_sub X' Xs) row
    simpa [BlockFlow.Ipm.Center.ALinear, Pi.sub_apply, hslice row] using h
  have hstep : (∑ row, ys row * (I.A X' row - I.rhs row)) =
      ∑ k, w k * (∑ row, colQ I X 𝒞 k row * (I.A X' row - I.rhs row)) := by
    calc
      (∑ row, ys row * (I.A X' row - I.rhs row))
          = ∑ row, ys row * I.A (X' - Xs) row := by rw [hAsub]
      _ = ∑ i, I.AT ys i * (X' - Xs) i := (I.pairing_AT (X' - Xs) ys).symm
      _ = ∑ i, I.AT (fun row => ∑ k, w k * colQ I X 𝒞 k row) i * (X' - Xs) i := by
            rw [hrep]
      _ = ∑ row, (∑ k, w k * colQ I X 𝒞 k row) * I.A (X' - Xs) row :=
            I.pairing_AT (X' - Xs) _
      _ = ∑ k, w k * (∑ row, colQ I X 𝒞 k row * (I.A X' row - I.rhs row)) := by
            have hrew : (∑ row, (∑ k, w k * colQ I X 𝒞 k row) *
                I.A (X' - Xs) row) =
                ∑ k, w k * ∑ row, colQ I X 𝒞 k row * I.A (X' - Xs) row := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro k _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro row _
              ring
            rw [hrew, hAsub]
  rw [hstep]
  calc
    |∑ k, w k * (∑ row, colQ I X 𝒞 k row * (I.A X' row - I.rhs row))|
        ≤ ∑ k, |w k * (∑ row, colQ I X 𝒞 k row * (I.A X' row - I.rhs row))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k, |w k| * |∑ row, colQ I X 𝒞 k row * (I.A X' row - I.rhs row)| := by
          apply Finset.sum_congr rfl
          intro k _
          rw [abs_mul]

end BlockFlow.Ipm.Saddle
