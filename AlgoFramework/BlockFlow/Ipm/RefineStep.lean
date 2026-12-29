import BlockFlow.Ipm.LoopState
import BlockFlow.Ipm.Refine
import BlockFlow.Ipm.Infeas
import BlockFlow.Ipm.Pairing
import BlockFlow.Ipm.ResParams
import BlockFlow.Ipm.RefineParams2
import BlockFlow.Ipm.GBound2

/-!
# A3c: one refinement step re-establishes the loop invariant at `Γ/2` (task A3c; C-A3)

Deterministic: if the saddle solve returns `(r, v)` with residuals `≤ η` (what `Passes` of the
solver gives, after reindexing), the moved state `(X', y', st, Γ/2)` satisfies `IpmInv`. The
probability that the solve returns nothing is handled by the loop (`solveVal_none`, P12).
Stage-level facts (center cost, center prices) are hypotheses supplied by the loop.

Parameters: `µ = κ/(αℓ³)`, `ℓ ≥ 100`, `h ∈ [√(Γ/m), 2√(Γ/m)]`, `α ≥ (4+4q)L/√ε`, `η` tiny.

Frozen (manager-written).
-/

namespace BlockFlow.Ipm.Loop

open BlockFlow BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep

variable {I : BlockInstance}

private lemma rstep_wnorm_center_le {L : ℝ}
    (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    (st : I.Stage) (hτ : 0 < st.tau) (hc : ∀ i, 0 ≤ st.c i)
    {ε m Γ : ℝ} (hm : 1 ≤ m) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hnu : I.nu = 3 * m) (hΓ0 : 0 < Γ) (hΓm : Γ ≤ 50 * m)
    {X Xs : I.Coord → ℝ} {ys y : I.Row → ℝ}
    (hX : I.Pos X) (hXs : I.Pos Xs)
    (hcenter : ∀ i, I.residual (Gen.Curvature.costGrad I.totalCost) st Xs ys i = 0)
    (hJ : I.Jmeas (Gen.Curvature.costGrad I.totalCost) st Xs X ≤ Γ)
    (hwres : I.weightedResidual (Gen.Curvature.costGrad I.totalCost) st X y ≤
      12 * Real.sqrt (m * Γ))
    (hG : I.Gval st X ≤ 200 * m / ε) :
    wnorm I X ys ≤ 3100 * L * m / ε := by
  classical
  have hm0 : 0 < m := by linarith
  have hL : 1 ≤ L := hcurv.1
  have hL0 : 0 ≤ L := by linarith
  let Q : ℝ := L * m / ε
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hmQ : m ≤ Q := by
    have hLε : 1 ≤ L / ε := by
      rw [one_le_div hε0]
      exact le_trans hε1 hL
    calc
      m = 1 * m := by ring
      _ ≤ (L / ε) * m := mul_le_mul_of_nonneg_right hLε hm0.le
      _ = Q := by
        dsimp [Q]
        field_simp [hε0.ne']
  have hnQ : I.nu ≤ 3 * Q := by
    rw [hnu]
    nlinarith [hmQ]
  have hsqrtmΓ : Real.sqrt (m * Γ) ≤ 8 * m := by
    have hprod : m * Γ ≤ (8 * m) ^ 2 := by
      have h1 : m * Γ ≤ m * (50 * m) := mul_le_mul_of_nonneg_left hΓm hm0.le
      nlinarith [sq_nonneg m]
    exact (Real.sqrt_le_iff (x := m * Γ) (y := 8 * m)).2 ⟨by positivity, hprod⟩
  have hsqrtmΓQ : Real.sqrt (m * Γ) ≤ 8 * Q := by
    nlinarith [hsqrtmΓ, hmQ]
  have hsqrt3m : Real.sqrt (I.nu * Γ) ≤ 15 * m := by
    rw [hnu]
    have hprod : 3 * m * Γ ≤ (15 * m) ^ 2 := by
      have h1 : m * Γ ≤ m * (50 * m) := mul_le_mul_of_nonneg_left hΓm hm0.le
      nlinarith [sq_nonneg m]
    exact (Real.sqrt_le_iff (x := 3 * m * Γ) (y := 15 * m)).2 ⟨by positivity, hprod⟩
  have hsqrt3mQ : Real.sqrt (I.nu * Γ) ≤ 15 * Q := by
    nlinarith [hsqrt3m, hmQ]
  have hsqrtGΓ : Real.sqrt (I.Gval st X * Γ) ≤ 100 * m / ε := by
    have h1 : I.Gval st X * Γ ≤ (200 * m / ε) * Γ :=
      mul_le_mul_of_nonneg_right hG hΓ0.le
    have h2 : (200 * m / ε) * Γ ≤ (200 * m / ε) * (50 * m) :=
      mul_le_mul_of_nonneg_left hΓm (by positivity)
    have hε2pos : (0 : ℝ) < ε ^ 2 := by positivity
    have hεsq : ε ^ 2 ≤ ε := by
      have := mul_nonneg hε0.le (sub_nonneg.mpr hε1)
      nlinarith
    have h3 : (200 * m / ε) * (50 * m) ≤ (100 * m / ε) ^ 2 := by
      have hrew1 : (200 * m / ε) * (50 * m) = 10000 * m ^ 2 / ε := by
        field_simp [hε0.ne']
        ring
      have hrew2 : (100 * m / ε) ^ 2 = 10000 * m ^ 2 / ε ^ 2 := by
        field_simp [hε0.ne']
        ring
      rw [hrew1, hrew2]
      rw [div_le_div_iff₀ hε0 hε2pos]
      have hc : 0 ≤ 10000 * m ^ 2 := by positivity
      nlinarith
    have hsq : I.Gval st X * Γ ≤ (100 * m / ε) ^ 2 := by linarith
    exact (Real.sqrt_le_iff (x := I.Gval st X * Γ) (y := 100 * m / ε)).2
      ⟨by positivity, hsq⟩
  have htri : wnorm I X ys ≤ wnorm I X y +
      ∑ i, |X i * (I.AT ys i - I.AT y i)| := by
    unfold wnorm
    calc
      (∑ i, |X i * I.AT ys i|)
          = ∑ i, |X i * I.AT y i + X i * (I.AT ys i - I.AT y i)| := by
            apply Finset.sum_congr rfl
            intro i _
            congr 1
            ring
      _ ≤ ∑ i, (|X i * I.AT y i| + |X i * (I.AT ys i - I.AT y i)|) :=
            Finset.sum_le_sum (fun i _ => abs_add_le _ _)
      _ = (∑ i, |X i * I.AT y i|) + ∑ i, |X i * (I.AT ys i - I.AT y i)| := by
            rw [Finset.sum_add_distrib]
  have hw := wnorm_le (I := I) hcurv st hτ.le hc hX y
  have hprice := MoveSize.price_move_le (I := I) (ys := ys) (y := y) hcurv st hτ hc
    hXs hX hcenter hΓ0.le hJ
  have h1 : 5 * L * I.Gval st X ≤ 1000 * Q := by
    have h5L : 0 ≤ 5 * L := by positivity
    have h := mul_le_mul_of_nonneg_left hG h5L
    have heq : 5 * L * (200 * m / ε) = 1000 * Q := by
      dsimp [Q]
      field_simp [hε0.ne']
      ring
    linarith
  have hwresQ' : 12 * Real.sqrt (m * Γ) ≤ 96 * Q := by
    have h := mul_le_mul_of_nonneg_left hsqrtmΓQ (show (0 : ℝ) ≤ 12 by norm_num)
    nlinarith only [h]
  have hwresQ : I.weightedResidual (Gen.Curvature.costGrad I.totalCost) st X y ≤ 96 * Q :=
    le_trans hwres hwresQ'
  have hA : wnorm I X y ≤ 1099 * Q := by linarith only [hw, hnQ, h1, hwresQ]
  have hΓQ : Γ ≤ 50 * Q := by nlinarith [hΓm, hmQ]
  have h12a : 12 * L * Real.sqrt (I.Gval st X * Γ) ≤ 1200 * Q := by
    have h12L : 0 ≤ 12 * L := by positivity
    have h := mul_le_mul_of_nonneg_left hsqrtGΓ h12L
    have heq : 12 * L * (100 * m / ε) = 1200 * Q := by
      dsimp [Q]
      field_simp [hε0.ne']
      ring
    linarith
  have h12b : 12 * L * Γ ≤ 600 * Q := by
    have hLmg : L * m ≤ Q := by
      dsimp [Q]
      rw [le_div_iff₀ hε0]
      have := mul_nonneg (mul_nonneg hL0 hm0.le) (sub_nonneg.mpr hε1)
      nlinarith
    have h12L : 0 ≤ 12 * L := by positivity
    have h := mul_le_mul_of_nonneg_left hΓm h12L
    have hcalc : 12 * L * (50 * m) = 600 * (L * m) := by ring
    linarith [h, hcalc, hLmg]
  have hdiff : (Γ + Real.sqrt (I.nu * Γ)) +
      I.weightedResidual (Gen.Curvature.costGrad I.totalCost) st X y +
      12 * L * (Real.sqrt (I.Gval st X * Γ) + Γ) ≤ 1961 * Q := by
    have h12 : 12 * L * (Real.sqrt (I.Gval st X * Γ) + Γ) ≤ 1800 * Q := by
      rw [mul_add]
      linarith only [h12a, h12b]
    linarith only [hΓQ, hsqrt3mQ, hwresQ, h12]
  calc
    wnorm I X ys
        ≤ wnorm I X y + ∑ i, |X i * (I.AT ys i - I.AT y i)| := htri
    _ ≤ 1099 * Q +
          ((Γ + Real.sqrt (I.nu * Γ)) +
            I.weightedResidual (Gen.Curvature.costGrad I.totalCost) st X y +
            12 * L * (Real.sqrt (I.Gval st X * Γ) + Γ)) :=
          add_le_add hA hprice
    _ ≤ 1099 * Q + 1961 * Q := add_le_add le_rfl hdiff
    _ = 3060 * Q := by ring
    _ ≤ 3100 * Q := by nlinarith only [hQ0]
    _ = 3100 * L * m / ε := by
          dsimp [Q]
          field_simp [hε0.ne']

-- `refine_step_inv34` is the full proof; `refine_step_inv` weakens its cost bound.
-- Sketch (each conjunct of IpmInv):
-- * stage, positivity (`moved` is positive), 0 < Γ/2 ≤ 50m: immediate.
-- * J: for each center Xs (with prices ys from hcen), `refine_explicit` (conclusion 1) then
--   `J_halves` (with wres, G from hinv).
-- * weighted residual: `refine_explicit` (3) + `phi_sums` on r with Φ r ≤ 2ψ₀ + 2η/µ (Np+Br+Bv)
--   ≤ 1200mℓ + 2 (`psi0_le`, `moveBr_le`, `moveBv_le`, hηΦ) + `res_halves`.
-- * G (also the extra conjunct G(X') ≤ 34m/ε, needed when τ doubles): `G_le_of_J_gen` at a
--   center (hGs: G(Xs) ≤ 20m/ε, valid in both phases; J(X') ≤ Γ/10) with Pf from
-- `pairing_bound` (B from
--   `infeas_moved`: |⟨colQ_k, AX' − b⟩| ≤ h(η + µ|H(v_k)|), |H(v_k)| ≤ log₂(1 + |v_k|) ≤ 2ℓ via
--   `phi_sums` on v and hlogN) and wnorm(X, ys) ≤ wnorm(X, y) + Σ|X(Aᵀys − Aᵀy)| ≤ 2900 L m/ε
--   (`wnorm_le`, `price_move_le`, hinv); Pf ≤ m/(10ε) by hηP, κ = 10⁻⁴, ℓ ≥ 100;
--   G(X') ≤ 3ν + 1 + Γ + Pf ≤ 9m + 1 + 50m + m/(10ε) ≤ 200m/ε.
set_option maxHeartbeats 1000000 in
theorem refine_step_inv34 {L : ℝ} (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    (hG : I.G.Connected) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hm : 1 ≤ (I.m : ℝ)) (hnu : I.nu = 3 * I.m) (hk : (Fintype.card I.Coord : ℝ) ≤ 3 * I.m)
    (s : IpmState I) (hok : Center.StageOK I s.st (Gen.Curvature.costGrad I.totalCost))
    (hpos : I.Pos s.X) (hΓ0 : 0 < s.Γ) (hΓm : s.Γ ≤ 50 * I.m)
    (hJ : ∀ Xs, Center.IsCenter I s.st Xs →
      I.Jmeas (Gen.Curvature.costGrad I.totalCost) s.st Xs s.X ≤ s.Γ)
    (hwres : I.weightedResidual (Gen.Curvature.costGrad I.totalCost) s.st s.X s.y ≤
      12 * Real.sqrt (I.m * s.Γ))
    (hGX : I.Gval s.st s.X ≤ 200 * I.m / ε)
    (hτ : 0 < s.st.tau) (hc : ∀ i, 0 ≤ s.st.c i)
    (hPz : ∀ j, I.P (I.flowOf s.X) j ≤ 3 * I.loadOf s.X j)
    (hGs : ∀ Xs, Center.IsCenter I s.st Xs → I.Gval s.st Xs ≤ 20 * I.m / ε)
    (hcen : ∀ Xs, Center.IsCenter I s.st Xs → ∃ ys : I.Row → ℝ,
      ∀ i, I.residual (Gen.Curvature.costGrad I.totalCost) s.st Xs ys i = 0)
    (hex : ∃ Xs, Center.IsCenter I s.st Xs)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {q h α ℓ η : ℝ} (hq : 0 ≤ q)
    (hcover : ∀ u, ({u} : Finset (Fin (I.n + I.m))) ∈ 𝒞)
    (h𝒞 : Gen.CutCoords.CongestionGuarantee (splitGraph I.G) (splitWeights I s.X) 𝒞 q)
    (hyp : Hyp I s.X 𝒞 (Gen.Curvature.costGrad I.totalCost) h α (kappa / (α * ℓ ^ 3)))
    (hh : Real.sqrt (s.Γ / I.m) ≤ h) (hh' : h ≤ 2 * Real.sqrt (s.Γ / I.m))
    (hα : (4 + 4 * q) * L / Real.sqrt ε ≤ α) (hℓ : 100 ≤ ℓ)
    (hlog : Real.logb 2 (1 + 300 * I.m) ≤ ℓ)
    (hlogN : Real.logb 2 (1 + 1300 * I.m * ℓ +
      ((Fintype.card I.Coord : ℝ) + (Fintype.card (Fin 𝒞.length ⊕ Fin I.J) : ℝ))) ≤ 2 * ℓ)
    (hη0 : 0 ≤ η) (hημ : 2 * η ≤ kappa / (α * ℓ ^ 3))
    (hηJ : α * h ^ 2 * η * (((Fintype.card I.Coord : ℝ) +
      (Fintype.card (Fin 𝒞.length ⊕ Fin I.J) : ℝ)) + 300 * I.m) ≤ s.Γ / 20)
    (hηΦ : η * (((Fintype.card I.Coord : ℝ) +
      (Fintype.card (Fin 𝒞.length ⊕ Fin I.J) : ℝ)) + 300 * I.m) ≤ kappa / (α * ℓ ^ 3))
    (hηr : α * h * η * (3 * I.m + h * (1300 * I.m * ℓ)) ≤ Real.sqrt (I.m * s.Γ) / 8)
    (hηP : (4 + 4 * q) * L * η ≤ 1 / 1000000)
    (r : Fin (Fintype.card I.Coord) → ℝ) (v : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)) → ℝ)
    (hr : ∀ c, -1 / h < r c)
    (hres_p : ∀ j, |(system s.X s.y s.st _ 𝒞 hyp hτ.le).priceResidual r v j| ≤ η)
    (hres_d : ∀ c, |(system s.X s.y s.st _ 𝒞 hyp hτ.le).primalResidual r v c| ≤ η) :
    IpmInv I (Gen.Curvature.costGrad I.totalCost) ε
      ⟨moved I s.X h (fun d => r (Fintype.equivFin I.Coord d)),
        movedPrices I s.X 𝒞 s.y α h (fun k => v (Fintype.equivFin _ k)), s.st, s.Γ / 10⟩ ∧
      I.Gval s.st (moved I s.X h (fun d => r (Fintype.equivFin I.Coord d))) ≤ 34 * I.m / ε := by
  classical
  let gC : (Fin I.J → ℝ) → Fin I.J → ℝ := Gen.Curvature.costGrad I.totalCost
  let E := Fintype.equivFin I.Coord
  let Ep := Fintype.equivFin (Fin 𝒞.length ⊕ Fin I.J)
  let rC : I.Coord → ℝ := fun d => r (E d)
  let vP : Fin 𝒞.length ⊕ Fin I.J → ℝ := fun k => v (Ep k)
  let X' : I.Coord → ℝ := moved I s.X h rC
  let y' : I.Row → ℝ := movedPrices I s.X 𝒞 s.y α h vP
  let mR : ℝ := (I.m : ℝ)
  let mu : ℝ := kappa / (α * ℓ ^ 3)
  let Ncoord : ℝ := (Fintype.card I.Coord : ℝ)
  let Nprice : ℝ := (Fintype.card (Fin 𝒞.length ⊕ Fin I.J) : ℝ)
  let Np : ℝ := Ncoord + Nprice
  let Br : ℝ := moveBr I s.Γ h
  let Bv : ℝ := moveBv I s.Γ h α q L
    (I.weightedResidual gC s.st s.X s.y) (I.Gval s.st s.X)
  have hL : 1 ≤ L := hcurv.1
  have hm0 : 0 < mR := by dsimp [mR]; linarith
  have hmR1 : 1 ≤ mR := by simpa [mR] using hm
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hΓm' : s.Γ ≤ 50 * mR := by simpa [mR] using hΓm
  have hΓle : 0 ≤ s.Γ := le_of_lt hΓ0
  have hGv : I.Gval s.st s.X ≤ 200 * mR / ε := by
    simpa [mR] using hGX
  have hPos : I.Pos s.X := hpos
  have hJinv : ∀ Xs, Center.IsCenter I s.st Xs →
      I.Jmeas gC s.st Xs s.X ≤ s.Γ := by
    intro Xs hXs
    simpa [gC] using hJ Xs hXs
  have hτle : 0 ≤ s.st.tau := le_of_lt hτ
  have hα0 : 0 < α := hyp.α_pos
  have hmu0 : 0 < mu := hyp.mu_pos
  have hημ' : 2 * η ≤ mu := by simpa [mu] using hημ
  have hηΦ' : η * (Np + 300 * mR) ≤ mu := by
    simpa [Np, Ncoord, Nprice, mR, mu] using hηΦ
  have hηJ' : α * h ^ 2 * η * (Np + 300 * mR) ≤ s.Γ / 20 := by
    simpa [Np, Ncoord, Nprice, mR] using hηJ
  have hηr' : α * h * η * (3 * mR + h * (1300 * mR * ℓ)) ≤
      Real.sqrt (mR * s.Γ) / 8 := by
    simpa [mR] using hηr
  have hlog' : Real.logb 2 (1 + 300 * mR) ≤ ℓ := by simpa [mR] using hlog
  have hlogN' : Real.logb 2 (1 + 1300 * mR * ℓ + Np) ≤ 2 * ℓ := by
    simpa [Np, Ncoord, Nprice, mR] using hlogN
  have hηP' : (4 + 4 * q) * L * η ≤ 1 / 1000000 := hηP
  -- residual nonnegativity and G nonnegativity
  have hwres_nonneg : 0 ≤ I.weightedResidual gC s.st s.X s.y := by
    unfold BlockInstance.weightedResidual
    exact Finset.sum_nonneg fun i _ => abs_nonneg _
  have hG_nonneg : 0 ≤ I.Gval s.st s.X := by
    rw [BlockInstance.Gval]
    apply add_nonneg
    · exact mul_nonneg hτle (hcurv.2.2.1 (I.loadOf s.X) (fun j => hPos (.inr (.inr j))))
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (le_of_lt (hPos i))
  -- move size bounds
  have hBr_le : Br ≤ 9 * mR := by
    dsimp [Br, mR]
    exact moveBr_le (I := I) hm hnu hΓ0 hΓm' hh
  have hBr_nonneg : 0 ≤ Br := by
    dsimp [Br, moveBr]
    apply div_nonneg
    · have hnu0 : 0 ≤ I.nu := by rw [hnu]; positivity
      exact add_nonneg hΓle (Real.sqrt_nonneg _)
    · exact le_of_lt hyp.h_pos
  have hBv_le : Bv ≤ 290 * mR := by
    dsimp [Bv, mR]
    exact moveBv_le12 (I := I) hm hnu hΓ0 hΓm' hh hq hL hε0 hε1
      hα hwres_nonneg (by simpa [gC, mR] using hwres) hG_nonneg
      (by simpa [mR] using hGv)
  have hBv_nonneg : 0 ≤ Bv := by
    dsimp [Bv, moveBv]
    apply mul_nonneg
    · apply div_nonneg
      · linarith only [hq]
      · exact mul_nonneg hα0.le hyp.h_pos.le
    · have hnu0 : 0 ≤ I.nu := by rw [hnu]; positivity
      have hS0 : 0 ≤ (s.Γ + Real.sqrt (I.nu * s.Γ)) +
          I.weightedResidual gC s.st s.X s.y +
          12 * L * (Real.sqrt (I.Gval s.st s.X * s.Γ) + s.Γ) := by
        apply add_nonneg
        · apply add_nonneg
          · exact add_nonneg hΓle (Real.sqrt_nonneg _)
          · exact hwres_nonneg
        · apply mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hL]))
          exact add_nonneg (Real.sqrt_nonneg _) hΓle
      exact hS0
  have hBrBv : Br + Bv ≤ 300 * mR := by linarith only [hBr_le, hBv_le, hm0]
  have hpsi0_le := psi0_le hBr_nonneg hBv_nonneg hBrBv
    (by simpa [mR] using hm) (by linarith only [hℓ]) hlog'
  -- center for the residual bound
  have hex_save : ∃ Xs, Center.IsCenter I s.st Xs := hex
  obtain ⟨Xs0, hXs0⟩ := hex_save
  obtain ⟨ys0, hys0⟩ := hcen Xs0 hXs0
  have href0 := refine_explicit (I := I) hcurv s.X s.y s.st hτ hc 𝒞 hyp hG hq hcover h𝒞
    hXs0.2.1 hXs0.1 hys0 hΓle (hJinv Xs0 hXs0) r v hr hη0 hημ hres_p hres_d
  dsimp only at href0
  have hnum_le : η * (Np + Br + Bv) ≤ mu := by
    have hle : Np + Br + Bv ≤ Np + 300 * mR := by linarith only [hBrBv]
    have h1 : η * (Np + Br + Bv) ≤ η * (Np + 300 * mR) :=
      mul_le_mul_of_nonneg_left hle hη0
    exact le_trans h1 hηΦ'
  have hfrac_le : η * (Np + Br + Bv) / mu ≤ 1 := by
    rw [div_le_iff₀ hmu0]
    simpa using hnum_le
  have hEtaTerm : 2 * η / mu * (Np + Br + Bv) ≤ 2 := by
    have hrw : 2 * η / mu * (Np + Br + Bv) =
        2 * (η * (Np + Br + Bv) / mu) := by
      ring
    rw [hrw]
    simpa using mul_le_mul_of_nonneg_left hfrac_le (show (0 : ℝ) ≤ 2 by norm_num)
  have h2psi0 : 2 * Rbcd.SaddleSystem.psi0 Br Bv ≤ 1200 * mR * ℓ := by
    have := hpsi0_le; linarith only [this]
  have hPhi_nn : 0 ≤ Phi v := by
    unfold Phi
    exact Finset.sum_nonneg fun _ _ => Phi1_nonneg _
  have hPhi_r_nn : 0 ≤ Phi r := by
    unfold Phi
    exact Finset.sum_nonneg fun _ _ => Phi1_nonneg _
  have hPhi_total : Phi r + Phi v ≤ 1200 * mR * ℓ + 2 := by
    have h := href0.2.1
    -- h has psi0 Br Bv and mu
    have h' : Phi r + Phi v ≤ 2 * Rbcd.SaddleSystem.psi0 Br Bv +
        2 * η / mu * (Np + Br + Bv) := by
      simpa [gC, rC, vP, mu, Np, Ncoord, Nprice, Br, Bv, mR] using h
    linarith only [h', h2psi0, hEtaTerm]
  have hPhi_r_le : Phi r ≤ 1200 * mR * ℓ + 2 := by
    linarith only [hPhi_total, hPhi_nn]
  -- phi_sums on r gives the B1, B2 bounds for res_halves
  have hphi_r := phi_sums r
  have hS1r : ∑ c, |r c| ≤ 1300 * mR * ℓ := by
    have h1 : ∑ c, |r c| ≤ Phi r + Ncoord := by
      simpa [Ncoord] using hphi_r.1
    have hk' : Ncoord ≤ 3 * mR := by simpa [Ncoord, mR] using hk
    -- 1200 m l + 2 + 3m ≤ 1300 m l
    have hml : mR * ℓ ≥ 100 * mR := by nlinarith only [hm0, hℓ]
    linarith only [h1, hPhi_r_le, hk', hm0, hmR1, hℓ1, hml]
  have hS2r : ∑ c, |r c| * (Real.logb 2 (1 + |r c|) + 1) ≤
      7800 * mR * ℓ + 12 * mR := by
    have h1 : ∑ c, |r c| * (Real.logb 2 (1 + |r c|) + 1) ≤
        6 * Phi r + 4 * Ncoord := by
      simpa [Ncoord] using hphi_r.2
    have hk' : Ncoord ≤ 3 * mR := by simpa [Ncoord, mR] using hk
    have hml : mR * ℓ ≥ 100 * mR := by nlinarith only [hm0, hℓ]
    linarith only [h1, hPhi_r_le, hk', hm0, hmR1, hℓ1, hml]
  have hηr_card : α * h * η * ((Fintype.card I.Coord : ℝ) + h * (1300 * mR * ℓ)) ≤
      Real.sqrt (mR * s.Γ) / 8 := by
    have hkR : (Fintype.card I.Coord : ℝ) ≤ 3 * mR := by simpa [mR] using hk
    have hcoef : 0 ≤ α * h * η :=
      mul_nonneg (mul_nonneg hα0.le (le_of_lt hyp.h_pos)) hη0
    have hterm : 0 ≤ h * (1300 * mR * ℓ) := by
      apply mul_nonneg (le_of_lt hyp.h_pos)
      positivity
    have hsum : (Fintype.card I.Coord : ℝ) + h * (1300 * mR * ℓ) ≤
        3 * mR + h * (1300 * mR * ℓ) := by linarith only [hkR, hterm]
    exact le_trans (mul_le_mul_of_nonneg_left hsum hcoef) hηr'
  have hres_half := res_tenth (m := mR) (Γ := s.Γ) (h := h) (α := α) (ℓ := ℓ)
    (η := η) (B1 := 1300 * mR * ℓ) (B2 := 7800 * mR * ℓ + 12 * mR)
    (k := Fintype.card I.Coord) hmR1 hΓ0 hΓm' hh hh' hα0 (by simpa using hℓ)
    hη0 (by simpa [mR] using hk) le_rfl le_rfl r hS1r hS2r hηr_card
  have hWresNew : I.weightedResidual gC s.st X' y' ≤
      Real.sqrt (mR * (s.Γ / 10)) := by
    have hraw := href0.2.2
    have h' : I.weightedResidual gC s.st X' y' ≤
        ∑ c, (1 + h * |r c|) * (α * h) *
          (η + kappa / (α * ℓ ^ 3) * (Real.logb 2 (1 + |r c|) + 1)) := by
      simpa [gC, X', y', rC, vP, E, mu] using hraw
    exact le_trans h' hres_half
  -- J bound for every center, and hence for X'
  have hJhalf : ∀ Xs, Center.IsCenter I s.st Xs →
      I.Jmeas gC s.st Xs X' ≤ s.Γ / 10 := by
    intro Xs hXs
    obtain ⟨ys, hys⟩ := hcen Xs hXs
    have href := refine_explicit (I := I) hcurv s.X s.y s.st hτ hc 𝒞 hyp hG hq hcover h𝒞
      hXs.2.1 hXs.1 hys hΓle (hJinv Xs hXs) r v hr hη0 hημ hres_p hres_d
    dsimp only at href
    have hJb : I.Jmeas gC s.st Xs X' ≤
        α * h ^ 2 * (mu * Rbcd.SaddleSystem.psi0 Br Bv + η * (Np + Br + Bv)) := by
      have h := href.1
      simpa [gC, X', rC, vP, E, mu, Np, Ncoord, Nprice, Br, Bv] using h
    have hJh := J_tenth (I := I) (m := mR) (Γ := s.Γ) (h := h) (α := α) (q := q)
      (L := L) (ε := ε) (wres := I.weightedResidual gC s.st s.X s.y)
      (G := I.Gval s.st s.X) (ℓ := ℓ) (η := η) (Np := Np)
      hmR1 hnu hΓ0 hΓm' hh hh' hq hL hε0 hε1 hα hwres_nonneg
      (by simpa [gC, mR] using hwres) hG_nonneg (by simpa [mR] using hGv)
      hℓ hlog' (by dsimp [Np, Ncoord, Nprice]; positivity) hη0 hηJ'
    have hJh' : α * h ^ 2 * (mu * Rbcd.SaddleSystem.psi0 Br Bv +
        η * (Np + Br + Bv)) ≤ s.Γ / 10 := by
      have h := hJh
      simpa [mu, Np, Ncoord, Nprice, Br, Bv, mR] using h
    exact le_trans hJb hJh'
  have hPosNew : I.Pos X' := by
    intro i
    dsimp [X']
    unfold moved
    apply mul_pos (hPos i)
    split_ifs with hf
    · exact hf
    · norm_num
  have hStage : Center.StageOK I s.st gC := by simpa [gC] using hok
  have hHalfPos : 0 < s.Γ / 10 := by linarith only [hΓ0]
  have hHalfM : s.Γ / 10 ≤ 50 * mR := by linarith only [hΓm', hm0]
  -- G bound
  have hGBoth : I.Gval s.st X' ≤ 200 * mR / ε ∧ I.Gval s.st X' ≤ 34 * mR / ε := by
    obtain ⟨Xs, hXsC⟩ := hex
    obtain ⟨ys, hys⟩ := hcen Xs hXsC
    have hXsPos : I.Pos Xs := hXsC.2.1
    have hslice : I.OnSlice Xs := hXsC.1
    have hNcoord_nonneg : 0 ≤ Ncoord := by
      dsimp [Ncoord]
      exact Nat.cast_nonneg _
    have hh15 : h ≤ 15 := by
      have hdiv : s.Γ / mR ≤ 50 := by
        rw [div_le_iff₀ hm0]
        exact hΓm
      have hs50 : Real.sqrt (s.Γ / mR) ≤ 15 / 2 := by
        rw [Real.sqrt_le_iff]
        constructor
        · norm_num
        · linarith only [hdiv]
      linarith only [hh', hs50]
    have hVsum : ∑ c, |v c| ≤ Phi v + Nprice := by
      simpa [Nprice] using (phi_sums v).1
    have hHv : ∀ k, |H (v k)| ≤ 2 * ℓ + 1 := by
      intro k
      have h_single : |v k| ≤ ∑ c, |v c| := by
        have := Finset.single_le_sum (fun c (_ : c ∈ Finset.univ) => abs_nonneg (v c))
          (Finset.mem_univ k)
        simpa using this
      have hPhiVle : Phi v ≤ 1200 * mR * ℓ + 2 := by
        linarith only [hPhi_total, hPhi_r_nn]
      have hvk : |v k| ≤ 1200 * mR * ℓ + 2 + Nprice := by
        linarith only [h_single, hVsum, hPhiVle]
      have hml : (100 : ℝ) ≤ mR * ℓ := by
        have h1 : (1 : ℝ) * 100 ≤ mR * ℓ :=
          mul_le_mul hmR1 hℓ (by norm_num) (by linarith only [hmR1])
        simpa using h1
      have hbig : 2 ≤ 100 * mR * ℓ + Ncoord := by
        have h100 : (100 : ℝ) ≤ 100 * mR * ℓ := by nlinarith only [hml]
        linarith only [h100, hNcoord_nonneg]
      have hle_arg : 1 + |v k| ≤ 1 + 1300 * mR * ℓ + Np := by
        dsimp [Np, Ncoord, Nprice] at hvk hbig ⊢
        linarith only [hvk, hbig]
      have hlogv : Real.logb 2 (1 + |v k|) ≤ 2 * ℓ := by
        have h2 : (1 : ℝ) < 2 := by norm_num
        have hpos : 0 < 1 + |v k| := by linarith only [abs_nonneg (v k)]
        exact le_trans (Real.logb_le_logb_of_le h2 hpos hle_arg) hlogN'
      have hH := abs_H_le_log (v k)
      linarith only [hH, hlogv]
    let B : ℝ := h * (η + mu * (2 * ℓ + 1))
    have hB : ∀ k, |∑ row, colQ I s.X 𝒞 k row *
        (I.A X' row - I.rhs row)| ≤ B := by
      intro k0
      let kk : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)) := Ep k0
      have hsymm : (Fintype.equivFin (Fin 𝒞.length ⊕ Fin I.J)).symm kk = k0 := by
        dsimp [kk, Ep]
        exact Equiv.symm_apply_apply _ _
      have hinf := infeas_moved s.X s.y s.st gC 𝒞 hyp hτle r v hr kk
      rw [hsymm] at hinf
      have hinf' : (∑ row, colQ I s.X 𝒞 k0 row * (I.A X' row - I.rhs row)) =
          h * ((system s.X s.y s.st gC 𝒞 hyp hτle).priceResidual r v kk -
            mu * H (v kk)) := by
        simpa [X', rC, mu] using hinf
      have hres_k := hres_p kk
      have hH_k := hHv kk
      have hmu0' : 0 ≤ mu := le_of_lt hmu0
      calc
        |∑ row, colQ I s.X 𝒞 k0 row * (I.A X' row - I.rhs row)|
            = |h * ((system s.X s.y s.st gC 𝒞 hyp hτle).priceResidual r v kk -
                mu * H (v kk))| := by rw [hinf']
        _ = h * |(system s.X s.y s.st gC 𝒞 hyp hτle).priceResidual r v kk -
                mu * H (v kk)| := by
              rw [abs_mul, abs_of_pos hyp.h_pos]
        _ ≤ h * (η + mu * (2 * ℓ + 1)) := by
              apply mul_le_mul_of_nonneg_left _ hyp.h_pos.le
              have habs : |(system s.X s.y s.st gC 𝒞 hyp hτle).priceResidual r v kk -
                    mu * H (v kk)| ≤
                  |(system s.X s.y s.st gC 𝒞 hyp hτle).priceResidual r v kk| +
                    |mu * H (v kk)| := by
                simpa [sub_eq_add_neg] using
                  abs_add_le ((system s.X s.y s.st gC 𝒞 hyp hτle).priceResidual r v kk)
                    (-(mu * H (v kk)))
              have hmulabs : |mu * H (v kk)| = mu * |H (v kk)| := by
                rw [abs_mul, abs_of_pos hmu0]
              have hHmul : mu * |H (v kk)| ≤ mu * (2 * ℓ + 1) :=
                mul_le_mul_of_nonneg_left hH_k hmu0'
              linarith only [hres_k, habs, hmulabs, hHmul]
        _ = B := rfl
    have hwnorm : wnorm I s.X ys ≤ 3100 * L * mR / ε :=
      rstep_wnorm_center_le (I := I) (m := mR) (Γ := s.Γ) (ε := ε)
        (X := s.X) (Xs := Xs) (ys := ys) (y := s.y)
        hcurv s.st hτ hc hmR1 hε0 hε1 (by simpa [mR] using hnu)
        hΓ0 hΓm hPos hXsPos hys (hJinv Xs hXsC)
        (by simpa [gC, mR] using hwres) hGv
    have hpair := pairing_bound (I := I) hG hPos hPz hq hcover h𝒞 hslice X' hB ys
    have h4q : 0 ≤ (4 + 4 * q) := by linarith only [hq]
    have hwn_nn : 0 ≤ wnorm I s.X ys := by
      unfold wnorm
      exact Finset.sum_nonneg fun i _ => abs_nonneg _
    have hℓpos : 0 < ℓ := by linarith only [hℓ]
    have hCnn : 0 ≤ 15 * (η + mu * (2 * ℓ + 1)) := by
      apply mul_nonneg (by norm_num)
      exact add_nonneg hη0 (mul_nonneg hmu0.le (by linarith only [hℓ1]))
    have hB_le : B ≤ 15 * (η + mu * (2 * ℓ + 1)) := by
      dsimp [B]
      apply mul_le_mul_of_nonneg_right hh15
      exact add_nonneg hη0 (mul_nonneg hmu0.le (by linarith only [hℓ1]))
    have hsqrtε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
    have hα_rel : (4 + 4 * q) * L / α ≤ Real.sqrt ε := by
      have h := (div_le_iff₀ hsqrtε_pos).1 hα
      rw [div_le_iff₀ hα0]
      nlinarith only [h]
    have hsqrtε_le_one : Real.sqrt ε ≤ 1 := by
      rw [Real.sqrt_le_one]
      exact hε1
    have hfrac : (2 * ℓ + 1) / ℓ ^ 3 ≤ 1 / 100 := by
      rw [div_le_iff₀ (pow_pos hℓpos 3)]
      have hℓ2 : (100 : ℝ) ≤ ℓ * ℓ := by nlinarith only [hℓ]
      have hℓ3 : (100 : ℝ) * (ℓ * ℓ) ≤ ℓ ^ 3 := by
        have h1 := mul_le_mul_of_nonneg_right hℓ (sq_nonneg ℓ)
        nlinarith only [h1]
      have hquad : 100 * (2 * ℓ + 1) ≤ 100 * (ℓ * ℓ) := by nlinarith only [hℓ]
      nlinarith only [hℓ3, hquad]
    have hkern_le : kappa * ((2 * ℓ + 1) / ℓ ^ 3) ≤ 1 / 1000000 := by
      unfold kappa
      nlinarith only [hfrac]
    have hbr2 : (4 + 4 * q) * L * mu * (2 * ℓ + 1) ≤ 1 / 1000000 := by
      have hEq : (4 + 4 * q) * L * mu * (2 * ℓ + 1) =
          ((4 + 4 * q) * L / α) * (kappa * ((2 * ℓ + 1) / ℓ ^ 3)) := by
        dsimp [mu]
        unfold kappa
        field_simp [hα0.ne', hℓpos.ne']
      have hcoef_nn : 0 ≤ (4 + 4 * q) * L / α := by
        exact div_nonneg (mul_nonneg h4q (by linarith only [hL])) hα0.le
      have hkern_nn : 0 ≤ kappa * ((2 * ℓ + 1) / ℓ ^ 3) := by
        have hκ0 : 0 ≤ kappa := by unfold kappa; norm_num
        exact mul_nonneg hκ0
          (div_nonneg (by linarith only [hℓ1]) (pow_pos hℓpos 3).le)
      calc
        (4 + 4 * q) * L * mu * (2 * ℓ + 1)
            = ((4 + 4 * q) * L / α) * (kappa * ((2 * ℓ + 1) / ℓ ^ 3)) := hEq
        _ ≤ Real.sqrt ε * (1 / 1000000) :=
              mul_le_mul hα_rel hkern_le hkern_nn (Real.sqrt_nonneg ε)
        _ ≤ 1 * (1 / 1000000) := by gcongr
        _ = 1 / 1000000 := by norm_num
    have hbr1 : (4 + 4 * q) * L * η ≤ 1 / 1000000 := hηP'
    have hbrsum : (4 + 4 * q) * L * η +
        (4 + 4 * q) * L * mu * (2 * ℓ + 1) ≤ 1 / 500000 := by
      linarith only [hbr1, hbr2]
    have hfactor :
        (4 + 4 * q) * (3100 * L * mR / ε) * (15 * (η + mu * (2 * ℓ + 1)))
          = (46500 * (mR / ε)) *
              ((4 + 4 * q) * L * η + (4 + 4 * q) * L * mu * (2 * ℓ + 1)) := by
      field_simp [hε0.ne']
      ring
    have hmε0 : 0 ≤ mR / ε := div_nonneg hm0.le hε0.le
    have hcoef_le :
        (4 + 4 * q) * (3100 * L * mR / ε) * (15 * (η + mu * (2 * ℓ + 1))) ≤
          mR / ε := by
      rw [hfactor]
      calc
        (46500 * (mR / ε)) *
            ((4 + 4 * q) * L * η + (4 + 4 * q) * L * mu * (2 * ℓ + 1))
            ≤ (46500 * (mR / ε)) * (1 / 500000) := by
              exact mul_le_mul_of_nonneg_left hbrsum
                (mul_nonneg (by norm_num) hmε0)
        _ ≤ 1 * (mR / ε) := by
              have hcoef : (46500 : ℝ) * (1 / 500000 : ℝ) ≤ 1 := by norm_num
              have hQ := mul_le_mul_of_nonneg_right hcoef hmε0
              simpa [mul_assoc, mul_left_comm, mul_comm] using hQ
        _ = mR / ε := by ring
    have hPf : |∑ row, ys row * (I.A X' row - I.rhs row)| ≤ mR / ε := by
      calc
        |∑ row, ys row * (I.A X' row - I.rhs row)|
            ≤ (4 + 4 * q) * wnorm I s.X ys * B := hpair
        _ ≤ (4 + 4 * q) * wnorm I s.X ys * (15 * (η + mu * (2 * ℓ + 1))) := by
              exact mul_le_mul_of_nonneg_left hB_le (mul_nonneg h4q hwn_nn)
        _ ≤ (4 + 4 * q) * (3100 * L * mR / ε) * (15 * (η + mu * (2 * ℓ + 1))) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hwnorm h4q) hCnn
        _ ≤ mR / ε := hcoef_le
    have hGpf := G_le_of_J_gen (I := I) (Gs := 20 * mR / ε)
      hcurv s.st hτ hc hXsPos hslice hPosNew hys
      (by simpa [mR] using hGs Xs hXsC) (hJhalf Xs hXsC) hPf
    have hInvε : 1 ≤ 1 / ε := by
      rw [one_le_div hε0]
      exact hε1
    have hm_le_mε : mR ≤ mR / ε := by
      calc
        mR = 1 * mR := by ring
        _ ≤ (1 / ε) * mR := mul_le_mul_of_nonneg_right hInvε hm0.le
        _ = mR / ε := by ring
    have h1_le : 1 ≤ mR / ε := by
      calc
        1 = 1 * 1 := by ring
        _ ≤ mR * (1 / ε) :=
              mul_le_mul hmR1 hInvε (by norm_num) (by linarith only [hmR1])
        _ = mR / ε := by ring
    have hGNew34 : I.Gval s.st X' ≤ 34 * mR / ε := by
      have hnuR : I.nu = 3 * mR := by simpa [mR] using hnu
      have h2Γ : 2 * (s.Γ / 10) = s.Γ / 5 := by ring
      have h50 : s.Γ ≤ 50 * (mR / ε) := by linarith only [hΓm, hm_le_mε]
      have hrew34 : 34 * mR / ε = 34 * (mR / ε) := by ring
      have hrew20 : 20 * mR / ε = 20 * (mR / ε) := by ring
      have h13 : 13 * mR ≤ 13 * (mR / ε) := by linarith only [hm_le_mε]
      have h13le : 13 * (mR / ε) ≤ 19 * (mR / ε) := by
        have : 0 ≤ mR / ε := div_nonneg hm0.le hε0.le
        linarith only [this]
      rw [hnuR, h2Γ, hrew20] at hGpf
      rw [hrew34]
      linarith only [hGpf, h50, h13, h13le]
    have hGNew200 : I.Gval s.st X' ≤ 200 * mR / ε := by
      have hle : 34 * mR / ε ≤ 200 * mR / ε := by
        have hmε0 : 0 ≤ mR / ε := div_nonneg hm0.le hε0.le
        have hrw : 34 * mR / ε = 34 * (mR / ε) := by ring
        have hrw2 : 200 * mR / ε = 200 * (mR / ε) := by ring
        rw [hrw, hrw2]
        linarith only [hmε0]
      linarith only [hGNew34, hle]
    exact ⟨hGNew200, hGNew34⟩
  refine ⟨⟨hStage, hPosNew, hHalfPos, hHalfM, ?_, hGBoth.1, hJhalf⟩, ?_⟩
  · have hnn : 0 ≤ Real.sqrt (mR * (s.Γ / 10)) := Real.sqrt_nonneg _
    have h' : I.weightedResidual gC s.st X' y' ≤ 2 * Real.sqrt (mR * (s.Γ / 10)) := by
      linarith
    simpa [gC, X', y', mR] using h'
  · simpa [gC, X', mR] using hGBoth.2

/-- One refinement step re-establishes the loop invariant at a smaller `Γ`. -/
theorem refine_step_inv {L : ℝ} (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    (hG : I.G.Connected) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hm : 1 ≤ (I.m : ℝ)) (hnu : I.nu = 3 * I.m) (hk : (Fintype.card I.Coord : ℝ) ≤ 3 * I.m)
    (s : IpmState I) (hok : Center.StageOK I s.st (Gen.Curvature.costGrad I.totalCost))
    (hpos : I.Pos s.X) (hΓ0 : 0 < s.Γ) (hΓm : s.Γ ≤ 50 * I.m)
    (hJ : ∀ Xs, Center.IsCenter I s.st Xs →
      I.Jmeas (Gen.Curvature.costGrad I.totalCost) s.st Xs s.X ≤ s.Γ)
    (hwres : I.weightedResidual (Gen.Curvature.costGrad I.totalCost) s.st s.X s.y ≤
      12 * Real.sqrt (I.m * s.Γ))
    (hGX : I.Gval s.st s.X ≤ 200 * I.m / ε)
    (hτ : 0 < s.st.tau) (hc : ∀ i, 0 ≤ s.st.c i)
    (hPz : ∀ j, I.P (I.flowOf s.X) j ≤ 3 * I.loadOf s.X j)
    (hGs : ∀ Xs, Center.IsCenter I s.st Xs → I.Gval s.st Xs ≤ 20 * I.m / ε)
    (hcen : ∀ Xs, Center.IsCenter I s.st Xs → ∃ ys : I.Row → ℝ,
      ∀ i, I.residual (Gen.Curvature.costGrad I.totalCost) s.st Xs ys i = 0)
    (hex : ∃ Xs, Center.IsCenter I s.st Xs)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {q h α ℓ η : ℝ} (hq : 0 ≤ q)
    (hcover : ∀ u, ({u} : Finset (Fin (I.n + I.m))) ∈ 𝒞)
    (h𝒞 : Gen.CutCoords.CongestionGuarantee (splitGraph I.G) (splitWeights I s.X) 𝒞 q)
    (hyp : Hyp I s.X 𝒞 (Gen.Curvature.costGrad I.totalCost) h α (kappa / (α * ℓ ^ 3)))
    (hh : Real.sqrt (s.Γ / I.m) ≤ h) (hh' : h ≤ 2 * Real.sqrt (s.Γ / I.m))
    (hα : (4 + 4 * q) * L / Real.sqrt ε ≤ α) (hℓ : 100 ≤ ℓ)
    (hlog : Real.logb 2 (1 + 300 * I.m) ≤ ℓ)
    (hlogN : Real.logb 2 (1 + 1300 * I.m * ℓ +
      ((Fintype.card I.Coord : ℝ) + (Fintype.card (Fin 𝒞.length ⊕ Fin I.J) : ℝ))) ≤ 2 * ℓ)
    (hη0 : 0 ≤ η) (hημ : 2 * η ≤ kappa / (α * ℓ ^ 3))
    (hηJ : α * h ^ 2 * η * (((Fintype.card I.Coord : ℝ) +
      (Fintype.card (Fin 𝒞.length ⊕ Fin I.J) : ℝ)) + 300 * I.m) ≤ s.Γ / 20)
    (hηΦ : η * (((Fintype.card I.Coord : ℝ) +
      (Fintype.card (Fin 𝒞.length ⊕ Fin I.J) : ℝ)) + 300 * I.m) ≤ kappa / (α * ℓ ^ 3))
    (hηr : α * h * η * (3 * I.m + h * (1300 * I.m * ℓ)) ≤ Real.sqrt (I.m * s.Γ) / 8)
    (hηP : (4 + 4 * q) * L * η ≤ 1 / 1000000)
    (r : Fin (Fintype.card I.Coord) → ℝ) (v : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)) → ℝ)
    (hr : ∀ c, -1 / h < r c)
    (hres_p : ∀ j, |(system s.X s.y s.st _ 𝒞 hyp hτ.le).priceResidual r v j| ≤ η)
    (hres_d : ∀ c, |(system s.X s.y s.st _ 𝒞 hyp hτ.le).primalResidual r v c| ≤ η) :
    IpmInv I (Gen.Curvature.costGrad I.totalCost) ε
      ⟨moved I s.X h (fun d => r (Fintype.equivFin I.Coord d)),
        movedPrices I s.X 𝒞 s.y α h (fun k => v (Fintype.equivFin _ k)), s.st, s.Γ / 10⟩ ∧
      I.Gval s.st (moved I s.X h (fun d => r (Fintype.equivFin I.Coord d))) ≤ 40 * I.m / ε := by
  obtain ⟨hinv, hcost⟩ := refine_step_inv34 hcurv hG hε0 hε1 hm hnu hk s hok hpos hΓ0 hΓm hJ
    hwres hGX hτ hc hPz hGs hcen hex 𝒞 hq hcover h𝒞 hyp hh hh' hα hℓ hlog hlogN hη0 hημ hηJ
    hηΦ hηr hηP r v hr hres_p hres_d
  refine ⟨hinv, hcost.trans (div_le_div_of_nonneg_right ?_ hε0.le)⟩
  exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)

end BlockFlow.Ipm.Loop
