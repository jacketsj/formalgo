import BlockFlow.Ipm.Refine

/-!
# Parameter arithmetic of Lemma 2.2: `J(X') ≤ Γ/2`, task P8d

Pure real arithmetic on the explicit bound of `refine_explicit` (P8). With `ν = 3m`,
`0 < Γ ≤ 50m`, `‖We‖₁ ≤ √(mΓ)`, `0 ≤ G ≤ 200m/ε`, `√(Γ/m) ≤ h ≤ 2√(Γ/m)`,
`α ≥ βL/√ε` (`β = 4 + 4q ≥ 1`, `L ≥ 1`, `0 < ε ≤ 1`), `ℓ ≥ 1` with `log₂(1 + 300m) ≤ ℓ`,
`µ = κ/(αℓ³)` with `κ = 1/10000`, and `η` small:
* `moveBr ≤ 9m`, `moveBv ≤ 265m`;
* `psi0 ≤ 600 m ℓ`;
* `αh²(µ psi0 + η(Np + Br + Bv)) ≤ Γ/2`.

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Ipm.Saddle

open BlockFlow

/-- The constant `κ` of `µ = κ/(αℓ³)`. -/
noncomputable def kappa : ℝ := 1 / 10000

private lemma sqrt_mulΓ_div_le {m Γ h : ℝ} (hm : 0 < m) (hΓ : 0 < Γ)
    (hh : Real.sqrt (Γ / m) ≤ h) :
    Real.sqrt (m * Γ) / h ≤ m := by
  have hhpos : 0 < h := lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos hΓ hm)) hh
  have heq : Real.sqrt (m * Γ) = m * Real.sqrt (Γ / m) := by
    have hsub : m * Γ = m ^ 2 * (Γ / m) := by
      field_simp [hm.ne']
    rw [hsub, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le]
  rw [heq, div_le_iff₀ hhpos]
  nlinarith [mul_le_mul_of_nonneg_left hh hm.le]

private lemma Γ_div_le_sqrt_mulΓ {m Γ h : ℝ} (hm : 0 < m) (hΓ : 0 < Γ)
    (hh : Real.sqrt (Γ / m) ≤ h) :
    Γ / h ≤ Real.sqrt (m * Γ) := by
  have hhpos : 0 < h := lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos hΓ hm)) hh
  have heq : Real.sqrt (m * Γ) * Real.sqrt (Γ / m) = Γ := by
    rw [← Real.sqrt_mul (mul_nonneg hm.le hΓ.le)]
    have hsub : m * Γ * (Γ / m) = Γ ^ 2 := by
      field_simp [hm.ne']
    rw [hsub, Real.sqrt_sq hΓ.le]
  rw [div_le_iff₀ hhpos]
  nlinarith [mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg (m * Γ))]

private lemma sqrt_mulΓ_le' {m Γ : ℝ} (hm : 0 < m) (_hΓ : 0 < Γ) (hΓm : Γ ≤ 50 * m) :
    Real.sqrt (m * Γ) ≤ 71 / 10 * m := by
  have hml : m * Γ ≤ (71 / 10 * m) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hΓm hm.le, sq_nonneg m]
  exact (Real.sqrt_le_iff (x := m * Γ) (y := 71 / 10 * m)).2
    ⟨by positivity, hml⟩

private lemma moveBv_scale_expand (s L h a b w Gg Γ : ℝ) (hL : L ≠ 0) (hh : h ≠ 0) :
    s / (L * h) * (a + b + w + 12 * L * (Gg + Γ)) =
      s / (L * h) * (a + b) + s / (L * h) * w +
        12 * s * Gg / h + 12 * s * Γ / h := by
  field_simp [hL, hh]
  ring

private lemma cancel_alpha (α h ℓ k x : ℝ) (hα : α ≠ 0) (hℓ : ℓ ≠ 0) :
    α * h ^ 2 * (k / (α * ℓ ^ 3) * x) = (k * h ^ 2 / ℓ ^ 3) * x := by
  field_simp [hα, hℓ]

private lemma kappa_calc {m Γ ℓ : ℝ} (hm : m ≠ 0) (hℓ : ℓ ≠ 0) :
    (kappa * (4 * (Γ / m)) / ℓ ^ 3) * (600 * m * ℓ) =
      (2400 * kappa) * Γ / ℓ ^ 2 := by
  unfold kappa
  field_simp [hm, hℓ]
  ring

private lemma kappa_frac_le {Γ ℓ : ℝ} (hΓ : 0 < Γ) (hℓ : 1 ≤ ℓ) :
    (2400 * kappa) * Γ / ℓ ^ 2 ≤ Γ / 4 := by
  unfold kappa
  have hℓ2pos : (0 : ℝ) < ℓ ^ 2 := by positivity
  rw [div_le_iff₀ hℓ2pos]
  have hℓ2 : (1 : ℝ) ≤ ℓ ^ 2 := by nlinarith [sq_nonneg (ℓ - 1)]
  nlinarith

private lemma h_sq_le {m Γ h : ℝ} (hm : 0 < m) (hΓ : 0 < Γ)
    (hh : Real.sqrt (Γ / m) ≤ h) (hh' : h ≤ 2 * Real.sqrt (Γ / m)) :
    h ^ 2 ≤ 4 * (Γ / m) := by
  have hsqΓm : (Real.sqrt (Γ / m)) ^ 2 = Γ / m :=
    Real.sq_sqrt (div_nonneg hΓ.le hm.le)
  have hs0 : 0 ≤ Real.sqrt (Γ / m) := Real.sqrt_nonneg _
  have hprod : 0 ≤ (2 * Real.sqrt (Γ / m) - h) * (2 * Real.sqrt (Γ / m) + h) := by
    apply mul_nonneg
    · linarith
    · linarith
  nlinarith [hsqΓm, hprod]

-- Sketch: Γ/h ≤ Γ/√(Γ/m) = √(mΓ) ≤ √50·m ≤ 7.08 m and √(νΓ)/h = √(3mΓ)/h ≤ √3 m (h ≥ √(Γ/m),
-- Γ ≤ 50 m). Use `Real.sqrt_le_sqrt`, `Real.sqrt_mul_self`, `div_le_iff₀`.
theorem moveBr_le {I : BlockInstance} {m Γ h : ℝ} (hm : 1 ≤ m) (hnu : I.nu = 3 * m)
    (hΓ : 0 < Γ) (hΓm : Γ ≤ 50 * m) (hh : Real.sqrt (Γ / m) ≤ h) :
    moveBr I Γ h ≤ 9 * m := by
  unfold moveBr
  have hm0 : 0 < m := by linarith
  have hhpos : 0 < h := lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos hΓ hm0)) hh
  have h1 := Γ_div_le_sqrt_mulΓ hm0 hΓ hh
  have h2 : Real.sqrt (I.nu * Γ) / h ≤ 9 / 5 * m := by
    rw [hnu]
    have hsplit : Real.sqrt (3 * m * Γ) = Real.sqrt (3 * m * Γ) := rfl
    have h3 : 3 * m * Γ = 3 * (m * Γ) := by ring
    rw [h3, Real.sqrt_mul (by norm_num)]
    have hb := sqrt_mulΓ_div_le hm0 hΓ hh
    have hsq3 : Real.sqrt 3 ≤ 9 / 5 := by
      rw [Real.sqrt_le_iff]; norm_num
    rw [mul_div_assoc]
    calc
      Real.sqrt 3 * (Real.sqrt (m * Γ) / h) ≤ 9 / 5 * (Real.sqrt (m * Γ) / h) := by
        gcongr
      _ ≤ 9 / 5 * m := by gcongr
  have h3 := sqrt_mulΓ_le' hm0 hΓ hΓm
  have hsplit : (Γ + Real.sqrt (I.nu * Γ)) / h =
      Γ / h + Real.sqrt (I.nu * Γ) / h := by ring
  rw [hsplit]
  linarith [h1, h2, h3]

-- Sketch: (4+4q)/(αh) ≤ √ε/(L h) from α ≥ βL/√ε. Bound each of the five terms divided by h as in
-- the module docstring: Γ → √(mΓ) ≤ 7.08m; √(3mΓ) → √3 m; wres ≤ √(mΓ) → m;
-- 12L√(G Γ) ≤ 12L√(200mΓ/ε) → (times √ε/(L h)) 12√200 m ≤ 169.8 m; 12LΓ → 12√ε√(mΓ) ≤ 85 m.
-- Sum ≤ 265 m.
theorem moveBv_le {I : BlockInstance} {m Γ h α q L ε wres G : ℝ} (hm : 1 ≤ m)
    (hnu : I.nu = 3 * m) (hΓ : 0 < Γ) (hΓm : Γ ≤ 50 * m) (hh : Real.sqrt (Γ / m) ≤ h)
    (hq : 0 ≤ q) (hL : 1 ≤ L) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hα : (4 + 4 * q) * L / Real.sqrt ε ≤ α)
    (hwres : 0 ≤ wres) (hwres' : wres ≤ Real.sqrt (m * Γ))
    (hG0 : 0 ≤ G) (hG : G ≤ 200 * m / ε) :
    moveBv I Γ h α q L wres G ≤ 265 * m := by
  unfold moveBv
  have hm0 : 0 < m := by linarith
  have hhpos : 0 < h := lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos hΓ hm0)) hh
  have hsqrtε0 : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hβ : 0 < 4 + 4 * q := by linarith
  have hα0 : 0 < α := by
    have : 0 < (4 + 4 * q) * L / Real.sqrt ε :=
      div_pos (mul_pos hβ (by linarith)) hsqrtε0
    linarith
  have hsqrtε_le_one : Real.sqrt ε ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact hε1
  have hsqrtε_nonneg : 0 ≤ Real.sqrt ε := hsqrtε0.le
  -- coefficient bound
  have hcoef0 : (4 + 4 * q) / α ≤ Real.sqrt ε / L := by
    rw [div_le_div_iff₀ hα0 (by linarith)]
    have hα' : (4 + 4 * q) * L ≤ Real.sqrt ε * α := by
      have := (div_le_iff₀ hsqrtε0).1 hα
      nlinarith
    nlinarith
  have hcoef : (4 + 4 * q) / (α * h) ≤ Real.sqrt ε / (L * h) := by
    have := div_le_div_of_nonneg_right hcoef0 hhpos.le
    -- (β/α)/h ≤ (√ε/L)/h
    have hlhs : (4 + 4 * q) / (α * h) = (4 + 4 * q) / α / h := by
      field_simp [hα0.ne', hhpos.ne']
    have hrhs : Real.sqrt ε / (L * h) = Real.sqrt ε / L / h := by
      field_simp [(by linarith : L ≠ 0), hhpos.ne']
    rw [hlhs, hrhs]
    exact this
  -- S nonneg
  have hS0 : 0 ≤ (Γ + Real.sqrt (I.nu * Γ)) + wres + 12 * L * (Real.sqrt (G * Γ) + Γ) := by
    have hnu0 : 0 ≤ I.nu := by rw [hnu]; positivity
    have hsqrt0 : 0 ≤ Real.sqrt (I.nu * Γ) := Real.sqrt_nonneg _
    have hsqrtGΓ : 0 ≤ Real.sqrt (G * Γ) := Real.sqrt_nonneg _
    nlinarith [mul_nonneg (show 0 ≤ 12 * L by positivity) (add_nonneg hsqrtGΓ hΓ.le)]
  have hmain := mul_le_mul_of_nonneg_right hcoef hS0
  -- rewrite main bound into termwise sum scaled
  have hBr := moveBr_le (I := I) hm hnu hΓ hΓm hh
  -- auxiliary bounds
  have hwres_div : wres / h ≤ m := by
    have h1 : wres / h ≤ Real.sqrt (m * Γ) / h := by
      exact div_le_div_of_nonneg_right hwres' hhpos.le
    exact le_trans h1 (sqrt_mulΓ_div_le hm0 hΓ hh)
  have hsqrt_mΓ_le := sqrt_mulΓ_le' hm0 hΓ hΓm
  have hΓ_div : Γ / h ≤ 71 / 10 * m := by
    have := Γ_div_le_sqrt_mulΓ hm0 hΓ hh
    linarith
  -- bound on sqrtε * sqrt(GΓ) / h
  have hGΓ_bound : Real.sqrt ε * Real.sqrt (G * Γ) / h ≤ 1415 / 100 * m := by
    have hGΓ_nonneg : 0 ≤ G * Γ := mul_nonneg hG0 hΓ.le
    have hGle : G * Γ ≤ 200 * m * Γ / ε := by
      have := mul_le_mul_of_nonneg_right hG hΓ.le
      have hcalc : 200 * m / ε * Γ = 200 * m * Γ / ε := by field_simp [hε.ne']
      linarith
    have hsqrt_le : Real.sqrt (G * Γ) ≤ Real.sqrt (200 * m * Γ / ε) :=
      Real.sqrt_le_sqrt hGle
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le hsqrtε_nonneg
    have hcollapse : Real.sqrt ε * Real.sqrt (200 * m * Γ / ε) = Real.sqrt (200 * m * Γ) := by
      rw [← Real.sqrt_mul hε.le]
      congr 1
      field_simp [hε.ne']
    have h1 : Real.sqrt ε * Real.sqrt (G * Γ) / h ≤ Real.sqrt (200 * m * Γ) / h := by
      rw [← hcollapse]
      exact div_le_div_of_nonneg_right hmul hhpos.le
    have h2 : Real.sqrt (200 * m * Γ) / h ≤ 1415 / 100 * m := by
      -- pull 200 out as sqrt
      have hsplit : Real.sqrt (200 * m * Γ) = Real.sqrt 200 * Real.sqrt (m * Γ) := by
        have : 200 * m * Γ = 200 * (m * Γ) := by ring
        rw [this, Real.sqrt_mul (by norm_num)]
      rw [hsplit, mul_div_assoc]
      have hs200 : Real.sqrt 200 ≤ 1415 / 100 := by
        rw [Real.sqrt_le_iff]; norm_num
      have hbase := sqrt_mulΓ_div_le hm0 hΓ hh
      calc
        Real.sqrt 200 * (Real.sqrt (m * Γ) / h) ≤ 1415 / 100 * (Real.sqrt (m * Γ) / h) := by
          gcongr
        _ ≤ 1415 / 100 * m := by gcongr
    exact le_trans h1 h2
  -- final estimate
  have hsqrtεΓ_div : Real.sqrt ε * (Γ / h) ≤ 71 / 10 * m := by
    have h1 : Real.sqrt ε * (Γ / h) ≤ 1 * (Γ / h) := by
      gcongr
    have h2 : Γ / h ≤ 71 / 10 * m := hΓ_div
    nlinarith
  -- term bounds from hmain
  have hSsplit :
      (Γ + Real.sqrt (I.nu * Γ)) + wres + 12 * L * (Real.sqrt (G * Γ) + Γ) =
        (Γ + Real.sqrt (I.nu * Γ)) + wres + 12 * L * Real.sqrt (G * Γ) + 12 * L * Γ := by
    ring
  have hscaled : (Real.sqrt ε / (L * h)) *
      ((Γ + Real.sqrt (I.nu * Γ)) + wres + 12 * L * (Real.sqrt (G * Γ) + Γ)) ≤
      Real.sqrt ε / (L * h) * (Γ + Real.sqrt (I.nu * Γ)) +
      Real.sqrt ε / (L * h) * wres +
      12 * Real.sqrt ε * Real.sqrt (G * Γ) / h +
      12 * Real.sqrt ε * Γ / h := by
    have hLne : L ≠ 0 := by linarith
    exact le_of_eq (moveBv_scale_expand (Real.sqrt ε) L h Γ
      (Real.sqrt (I.nu * Γ)) wres (Real.sqrt (G * Γ)) Γ hLne hhpos.ne')
  have hcoefle : Real.sqrt ε / (L * h) ≤ 1 / h := by
    have hL0 : 0 < L := by linarith
    rw [div_le_div_iff₀ (by positivity) hhpos]
    have : Real.sqrt ε ≤ L := by linarith
    nlinarith [mul_le_mul_of_nonneg_right this hhpos.le]
  have hcoefh : Real.sqrt ε / (L * h) * h ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hcoefle hhpos.le
    rw [one_div_mul_cancel hhpos.ne'] at this
    exact this
  have t1 : Real.sqrt ε / (L * h) * (Γ + Real.sqrt (I.nu * Γ)) ≤ 9 * m := by
    have hbase : (Γ + Real.sqrt (I.nu * Γ)) / h ≤ 9 * m := by
      unfold moveBr at hBr
      exact hBr
    have hx0 : 0 ≤ (Γ + Real.sqrt (I.nu * Γ)) / h := by
      have hnu0 : 0 ≤ I.nu := by rw [hnu]; positivity
      positivity
    calc
      Real.sqrt ε / (L * h) * (Γ + Real.sqrt (I.nu * Γ))
          = (Real.sqrt ε / (L * h) * h) * ((Γ + Real.sqrt (I.nu * Γ)) / h) := by
              field_simp [hhpos.ne']
      _ ≤ 1 * (9 * m) := by
            exact mul_le_mul hcoefh hbase hx0 (by norm_num)
      _ = 9 * m := by ring
  have t2 : Real.sqrt ε / (L * h) * wres ≤ m := by
    have hw0 : 0 ≤ wres / h := div_nonneg hwres hhpos.le
    calc
      Real.sqrt ε / (L * h) * wres
          = (Real.sqrt ε / (L * h) * h) * (wres / h) := by
              field_simp [hhpos.ne']
      _ ≤ 1 * m := by
            exact mul_le_mul hcoefh hwres_div hw0 (by norm_num)
      _ = m := by ring
  have t3 : 12 * Real.sqrt ε * Real.sqrt (G * Γ) / h ≤ 12 * (1415 / 100) * m := by
    have hrew : 12 * Real.sqrt ε * Real.sqrt (G * Γ) / h =
        12 * (Real.sqrt ε * Real.sqrt (G * Γ) / h) := by ring
    rw [hrew]
    have h := mul_le_mul_of_nonneg_left hGΓ_bound (show (0 : ℝ) ≤ 12 by norm_num)
    linarith
  have t4 : 12 * Real.sqrt ε * Γ / h ≤ 12 * (71 / 10) * m := by
    have hrew : 12 * Real.sqrt ε * Γ / h = 12 * (Real.sqrt ε * (Γ / h)) := by ring
    rw [hrew]
    have h := mul_le_mul_of_nonneg_left hsqrtεΓ_div (show (0 : ℝ) ≤ 12 by norm_num)
    linarith
  have hsumle : Real.sqrt ε / (L * h) * (Γ + Real.sqrt (I.nu * Γ)) +
      Real.sqrt ε / (L * h) * wres +
      12 * Real.sqrt ε * Real.sqrt (G * Γ) / h +
      12 * Real.sqrt ε * Γ / h ≤ 265 * m := by
    linarith [t1, t2, t3, t4]
  exact le_trans hmain (le_trans hscaled hsumle)

private lemma mul_logb_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * (Real.logb 2 (1 + a) + 1) ≤ b * (Real.logb 2 (1 + b) + 1) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hlog : Real.logb 2 (1 + a) ≤ Real.logb 2 (1 + b) := by
    apply Real.logb_le_logb_of_le h2
    · linarith
    · linarith
  have hca : 0 ≤ Real.logb 2 (1 + a) + 1 := by
    have hnn := Real.logb_nonneg h2 (show (1 : ℝ) ≤ 1 + a by linarith)
    linarith
  have hb : 0 ≤ b := le_trans ha hab
  exact mul_le_mul hab (by linarith) hca hb

-- Sketch: monotonicity of t ↦ t(log₂(1+t)+1) (t ≥ 0) and Br, Bv ≥ 0:
-- psi0 Br Bv ≤ (Br + Bv)(log₂(1 + Br + Bv) + 1) ≤ 300m(log₂(1 + 300m) + 1) ≤ 300m(ℓ + 1)
-- ≤ 600 m ℓ.
theorem psi0_le {Br Bv m ℓ : ℝ} (hBr0 : 0 ≤ Br) (hBv0 : 0 ≤ Bv) (hsum : Br + Bv ≤ 300 * m)
    (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) (hlog : Real.logb 2 (1 + 300 * m) ≤ ℓ) :
    Rbcd.SaddleSystem.psi0 Br Bv ≤ 600 * m * ℓ := by
  unfold Rbcd.SaddleSystem.psi0
  have hsum0 : 0 ≤ Br + Bv := add_nonneg hBr0 hBv0
  have hBrle : Br ≤ Br + Bv := by linarith
  have hBvle : Bv ≤ Br + Bv := by linarith
  have h2lt : (1 : ℝ) < 2 := by norm_num
  have hlogBr : Real.logb 2 (1 + Br) ≤ Real.logb 2 (1 + (Br + Bv)) :=
    Real.logb_le_logb_of_le h2lt (by linarith) (by linarith)
  have hlogBv : Real.logb 2 (1 + Bv) ≤ Real.logb 2 (1 + (Br + Bv)) :=
    Real.logb_le_logb_of_le h2lt (by linarith) (by linarith)
  have h1 : Br * (Real.logb 2 (1 + Br) + 1) ≤
      Br * (Real.logb 2 (1 + (Br + Bv)) + 1) := by
    exact mul_le_mul_of_nonneg_left (by linarith) hBr0
  have h2 : Bv * (Real.logb 2 (1 + Bv) + 1) ≤
      Bv * (Real.logb 2 (1 + (Br + Bv)) + 1) := by
    exact mul_le_mul_of_nonneg_left (by linarith) hBv0
  have hsumle := mul_logb_mono hsum0 hsum
  have h3 : (Br + Bv) * (Real.logb 2 (1 + (Br + Bv)) + 1) ≤
      300 * m * (Real.logb 2 (1 + 300 * m) + 1) := hsumle
  have hm0 : 0 < m := by linarith
  have hlog' : Real.logb 2 (1 + 300 * m) + 1 ≤ ℓ + 1 := by linarith
  have h4 : 300 * m * (Real.logb 2 (1 + 300 * m) + 1) ≤ 300 * m * (ℓ + 1) := by
    gcongr
  have h5 : 300 * m * (ℓ + 1) ≤ 600 * m * ℓ := by nlinarith
  have hsum_eq : Br * (Real.logb 2 (1 + (Br + Bv)) + 1) +
      Bv * (Real.logb 2 (1 + (Br + Bv)) + 1) =
      (Br + Bv) * (Real.logb 2 (1 + (Br + Bv)) + 1) := by ring
  linarith [h1, h2, hsum_eq, h3, h4, h5]

-- Sketch: αh²µ psi0 = κ h² psi0/ℓ³ ≤ κ (4Γ/m)(600 m ℓ)/ℓ³ = 2400 κ Γ/ℓ² ≤ Γ/4 (κ = 1/10000,
-- ℓ ≥ 1, h ≤ 2√(Γ/m) so h² ≤ 4Γ/m); the η term is ≤ Γ/4 by `hη`.
/-- **Lemma 2.2, parameter choice**: the explicit bound of P8 is at most `Γ/2`. -/
theorem J_halves {I : BlockInstance} {m Γ h α q L ε wres G ℓ η Np : ℝ} (hm : 1 ≤ m)
    (hnu : I.nu = 3 * m) (hΓ : 0 < Γ) (hΓm : Γ ≤ 50 * m)
    (hh : Real.sqrt (Γ / m) ≤ h) (hh' : h ≤ 2 * Real.sqrt (Γ / m))
    (hq : 0 ≤ q) (hL : 1 ≤ L) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hα : (4 + 4 * q) * L / Real.sqrt ε ≤ α)
    (hwres : 0 ≤ wres) (hwres' : wres ≤ Real.sqrt (m * Γ))
    (hG0 : 0 ≤ G) (hG : G ≤ 200 * m / ε)
    (hℓ : 1 ≤ ℓ) (hlog : Real.logb 2 (1 + 300 * m) ≤ ℓ)
    (hNp : 0 ≤ Np) (hη0 : 0 ≤ η) (hη : α * h ^ 2 * η * (Np + 300 * m) ≤ Γ / 4) :
    α * h ^ 2 * (kappa / (α * ℓ ^ 3) * Rbcd.SaddleSystem.psi0 (moveBr I Γ h)
        (moveBv I Γ h α q L wres G) +
      η * (Np + moveBr I Γ h + moveBv I Γ h α q L wres G)) ≤ Γ / 2 := by
  have hm0 : 0 < m := by linarith
  have hhpos : 0 < h := lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos hΓ hm0)) hh
  have hℓ0 : 0 < ℓ := by linarith
  have hsqrtε0 : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hβ : 0 < 4 + 4 * q := by linarith
  have hα0 : 0 < α := by
    have : 0 < (4 + 4 * q) * L / Real.sqrt ε :=
      div_pos (mul_pos hβ (by linarith)) hsqrtε0
    linarith
  set Br := moveBr I Γ h
  set Bv := moveBv I Γ h α q L wres G
  have hBrle : Br ≤ 9 * m := moveBr_le (I := I) hm hnu hΓ hΓm hh
  have hBvle : Bv ≤ 265 * m :=
    moveBv_le (I := I) hm hnu hΓ hΓm hh hq hL hε hε1 hα hwres hwres' hG0 hG
  have hBr0 : 0 ≤ Br := by
    have hnu0 : 0 ≤ I.nu := by rw [hnu]; positivity
    have hnum : 0 ≤ Γ + Real.sqrt (I.nu * Γ) := by positivity
    exact div_nonneg hnum hhpos.le
  have hBv0 : 0 ≤ Bv := by
    have hβ0 : 0 ≤ 4 + 4 * q := hβ.le
    have hS0 : 0 ≤ (Γ + Real.sqrt (I.nu * Γ)) + wres +
        12 * L * (Real.sqrt (G * Γ) + Γ) := by
      have hnu0 : 0 ≤ I.nu := by rw [hnu]; positivity
      have hsqrt0 : 0 ≤ Real.sqrt (I.nu * Γ) := Real.sqrt_nonneg _
      have hsqrtGΓ : 0 ≤ Real.sqrt (G * Γ) := Real.sqrt_nonneg _
      nlinarith [mul_nonneg (show 0 ≤ 12 * L by positivity) (add_nonneg hsqrtGΓ hΓ.le)]
    exact mul_nonneg (div_nonneg (by positivity) (by positivity)) hS0
  have hsumBrBv : Br + Bv ≤ 300 * m := by linarith
  have hpsi0 := psi0_le hBr0 hBv0 hsumBrBv hm hℓ hlog
  -- h² ≤ 4Γ/m
  have hh2 : h ^ 2 ≤ 4 * (Γ / m) := h_sq_le hm0 hΓ hh hh'
  -- psi0 nonneg
  have hpsi_nonneg : 0 ≤ Rbcd.SaddleSystem.psi0 Br Bv := by
    unfold Rbcd.SaddleSystem.psi0
    have hlogBr : 0 ≤ Real.logb 2 (1 + Br) + 1 := by
      have h := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show (1 : ℝ) ≤ 1 + Br by linarith)
      linarith
    have hlogBv : 0 ≤ Real.logb 2 (1 + Bv) + 1 := by
      have h := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show (1 : ℝ) ≤ 1 + Bv by linarith)
      linarith
    exact add_nonneg (mul_nonneg hBr0 hlogBr) (mul_nonneg hBv0 hlogBv)
  -- term 1: µ part
  have hℓ3pos : 0 < ℓ ^ 3 := by positivity
  have hterm1 : α * h ^ 2 * (kappa / (α * ℓ ^ 3) * Rbcd.SaddleSystem.psi0 Br Bv) ≤ Γ / 4 := by
    have hcancel := cancel_alpha α h ℓ kappa (Rbcd.SaddleSystem.psi0 Br Bv) hα0.ne' hℓ0.ne'
    rw [hcancel]
    have hcoef2 : kappa * h ^ 2 / ℓ ^ 3 ≤ kappa * (4 * (Γ / m)) / ℓ ^ 3 := by
      have hnum : kappa * h ^ 2 ≤ kappa * (4 * (Γ / m)) :=
        mul_le_mul_of_nonneg_left hh2 (by unfold kappa; norm_num)
      exact div_le_div_of_nonneg_right hnum hℓ3pos.le
    have hc1 : (kappa * h ^ 2 / ℓ ^ 3) * Rbcd.SaddleSystem.psi0 Br Bv ≤
        (kappa * (4 * (Γ / m)) / ℓ ^ 3) * (600 * m * ℓ) := by
      have hstep1 : (kappa * h ^ 2 / ℓ ^ 3) * Rbcd.SaddleSystem.psi0 Br Bv ≤
          (kappa * (4 * (Γ / m)) / ℓ ^ 3) * Rbcd.SaddleSystem.psi0 Br Bv :=
        mul_le_mul_of_nonneg_right hcoef2 hpsi_nonneg
      have hcoef2_nonneg : 0 ≤ kappa * (4 * (Γ / m)) / ℓ ^ 3 := by
        unfold kappa
        exact div_nonneg (by positivity) hℓ3pos.le
      have hstep2 : (kappa * (4 * (Γ / m)) / ℓ ^ 3) * Rbcd.SaddleSystem.psi0 Br Bv ≤
          (kappa * (4 * (Γ / m)) / ℓ ^ 3) * (600 * m * ℓ) :=
        mul_le_mul_of_nonneg_left hpsi0 hcoef2_nonneg
      linarith
    have hcalc := kappa_calc (m := m) (Γ := Γ) (ℓ := ℓ) hm0.ne' hℓ0.ne'
    rw [hcalc] at hc1
    have hfrac := kappa_frac_le (Γ := Γ) (ℓ := ℓ) hΓ hℓ
    linarith
  -- term 2: η part
  have hterm2 : α * h ^ 2 * (η * (Np + Br + Bv)) ≤ Γ / 4 := by
    have hsum' : Np + Br + Bv ≤ Np + 300 * m := by linarith
    have hnonneg : 0 ≤ α * h ^ 2 * η := by
      exact mul_nonneg (mul_nonneg hα0.le (sq_nonneg h)) hη0
    have hmul := mul_le_mul_of_nonneg_left hsum' hnonneg
    have hrew : α * h ^ 2 * (η * (Np + Br + Bv)) = α * h ^ 2 * η * (Np + Br + Bv) := by
      ring
    rw [hrew]
    linarith
  have hsplit : α * h ^ 2 * (kappa / (α * ℓ ^ 3) * Rbcd.SaddleSystem.psi0 Br Bv +
        η * (Np + Br + Bv)) =
      α * h ^ 2 * (kappa / (α * ℓ ^ 3) * Rbcd.SaddleSystem.psi0 Br Bv) +
      α * h ^ 2 * (η * (Np + Br + Bv)) := by ring
  rw [hsplit]
  linarith

end BlockFlow.Ipm.Saddle
