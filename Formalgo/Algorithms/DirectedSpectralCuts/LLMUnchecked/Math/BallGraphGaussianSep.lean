import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MobiusCentering
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.SpecialClasses
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

set_option linter.all false

/-!
# Optimal Gaussian Great-Sphere Separators for Fractional-Ply Cap Graphs and Ball Graphs

Self-contained geometric separator theorem in arbitrary Euclidean dimension `d ≥ 2` with
explicit absolute constants and zero hidden dimension-dependent factors:

1. **Three-term Hölder bound on cap radii** (`threeTerm_holder_capRadii`): translates
   pointwise fractional ply `≤ L` on `S^d` into
   `∑ v, ρ v ≤ 64 * L^(1/d) * (∑ v, (deg v + 1))^(1/d) * n^(1 - 2/d)` for all `d ≥ 2`.
2. **Gaussian great-sphere cutting bounds** under `ProbabilityTheory.stdGaussian`:
   - `gaussian_hyperplane_cut_prob_le`: `ℙ[|⟪g, p⟫| ≤ 2 ρ ‖g‖] ≤ 4 √d ρ` for `‖p‖ = 1`.
   - `gaussian_hyperplane_sign_diff_prob`: `ℙ[sign(⟪g, p⟫) ≠ sign(⟪g, q⟫)] ≥ ‖p - q‖² / (2π)`.
3. **Single-step balanced great-sphere separator** (`exists_greatSphere_separator`):
   combines Douady–Earle Möbius centering with a random Gaussian hyperplane to produce a
   `(13/14)`-component separator of size
   `≤ 1024 √d L^(1/d) (∑ v, (deg v + 1))^(1/d) n^(1 - 2/d)`.
4. **Iterated `2/3`-component separator** (`fractionalPly_hasComponentSeparator_optimal` and
   `ballGraph_hasComponentSeparator_optimal`): iterates at most `6` times via perturbed
   conditional measures on the unique heavy component to obtain a `(2/3)`-component separator
   of size `≤ 6144 √d L^(1/d) (∑ v, (deg v + 1))^(1/d) n^(1 - 2/d)` (and `L = 1` for
   arbitrary Euclidean ball intersection graphs in `ℝ^d`, with no ply bound).
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory

/-! ## Section 1: Three-Term Hölder Bound on Cap Radii -/

/-- Three-term Hölder inequality on a finite index set `Fin n` proved via weighted AM-GM:
for `p₁, p₂, p₃ ≥ 0` with `p₁ + p₂ + p₃ = 1` and nonnegative functions `x, y, z`,
`∑ i, x i ^ p₁ * y i ^ p₂ * z i ^ p₃ ≤ (∑ i, x i) ^ p₁ * (∑ i, y i) ^ p₂ * (∑ i, z i) ^ p₃`. -/
private theorem threeTerm_holder_fin {n : ℕ} {p₁ p₂ p₃ : ℝ}
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃) (hsum_p : p₁ + p₂ + p₃ = 1)
    {x y z : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (hx_pos : ∀ i, 0 < x i) (hy_pos : ∀ i, 0 < y i) (hz_pos : ∀ i, 0 < z i) :
    ∑ i : Fin n, x i ^ p₁ * y i ^ p₂ * z i ^ p₃ ≤
      (∑ i : Fin n, x i) ^ p₁ * (∑ i : Fin n, y i) ^ p₂ * (∑ i : Fin n, z i) ^ p₃ := by
  by_cases hn : n = 0
  · subst hn
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    set A : ℝ := ∑ i : Fin n, x i
    set B : ℝ := ∑ i : Fin n, y i
    set C : ℝ := ∑ i : Fin n, z i
    have hA : 0 < A := Finset.sum_pos (fun i _ => hx_pos i) hne
    have hB : 0 < B := Finset.sum_pos (fun i _ => hy_pos i) hne
    have hC : 0 < C := Finset.sum_pos (fun i _ => hz_pos i) hne
    have hAp : 0 < A ^ p₁ := Real.rpow_pos_of_pos hA p₁
    have hBp : 0 < B ^ p₂ := Real.rpow_pos_of_pos hB p₂
    have hCp : 0 < C ^ p₃ := Real.rpow_pos_of_pos hC p₃
    have hprod_pos : 0 < A ^ p₁ * B ^ p₂ * C ^ p₃ := by positivity
    have hterm : ∀ i : Fin n,
        (x i / A) ^ p₁ * (y i / B) ^ p₂ * (z i / C) ^ p₃ ≤
          p₁ * (x i / A) + p₂ * (y i / B) + p₃ * (z i / C) := fun i =>
      Real.geom_mean_le_arith_mean3_weighted hp₁ hp₂ hp₃
        (div_nonneg (hx i) (le_of_lt hA))
        (div_nonneg (hy i) (le_of_lt hB))
        (div_nonneg (hz i) (le_of_lt hC))
        hsum_p
    have hsum_le :
        ∑ i : Fin n, (x i / A) ^ p₁ * (y i / B) ^ p₂ * (z i / C) ^ p₃ ≤ 1 := by
      calc
        ∑ i : Fin n, (x i / A) ^ p₁ * (y i / B) ^ p₂ * (z i / C) ^ p₃
            ≤ ∑ i : Fin n, (p₁ * (x i / A) + p₂ * (y i / B) + p₃ * (z i / C)) :=
              Finset.sum_le_sum (fun i _ => hterm i)
        _ = p₁ * ((∑ i : Fin n, x i) / A) + p₂ * ((∑ i : Fin n, y i) / B) +
              p₃ * ((∑ i : Fin n, z i) / C) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
        _ = p₁ * 1 + p₂ * 1 + p₃ * 1 := by
              rw [div_self (ne_of_gt hA), div_self (ne_of_gt hB), div_self (ne_of_gt hC)]
        _ = 1 := by linarith
    have hrew :
        ∑ i : Fin n, (x i / A) ^ p₁ * (y i / B) ^ p₂ * (z i / C) ^ p₃ =
          (∑ i : Fin n, x i ^ p₁ * y i ^ p₂ * z i ^ p₃) / (A ^ p₁ * B ^ p₂ * C ^ p₃) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.div_rpow (hx i) (le_of_lt hA), Real.div_rpow (hy i) (le_of_lt hB),
        Real.div_rpow (hz i) (le_of_lt hC)]
      ring
    rw [hrew, div_le_one hprod_pos] at hsum_le
    exact hsum_le

/-- **Three-term Hölder bound on spherical cap radii** for ALL `d ≥ 2`:
if spherical caps `(a v, ρ v)` on `S^d` (`‖a v‖ = 1`, `0 < ρ v ≤ 2`) have pointwise
degree-weighted fractional ply at most `L ≥ 0`, then
`∑ v, ρ v ≤ 64 * L^(1/d) * (∑ v, (deg Γ v + 1))^(1/d) * n^(1 - 2/d)`. -/
theorem threeTerm_holder_capRadii {d n : ℕ} (hd : 2 ≤ d)
    (Γ : SimpleGraph (Fin n))
    {a : Fin n → EuclideanSpace ℝ (Fin (d + 1))} (ha : ∀ v, ‖a v‖ = 1)
    {ρ : Fin n → ℝ} (hρ0 : ∀ v, 0 < ρ v) (hρ2 : ∀ v, ρ v ≤ 2)
    {L : ℝ} (hL : 0 ≤ L)
    (hply : ∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
      (∑ v ∈ Finset.univ.filter (fun v => ‖q - a v‖ < ρ v),
        1 / ((deg Γ v : ℝ) + 1)) ≤ L) :
    ∑ v : Fin n, ρ v ≤
      64 * L ^ ((1 : ℝ) / (d : ℝ)) *
        (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / (d : ℝ)) *
        (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpack := radialCone_weighted_cap_bound_sharp ha hρ0
    (w := fun v : Fin n => 1 / ((deg Γ v : ℝ) + 1))
    (fun v => by positivity) hL hply
  let r : Fin n → ℝ := fun v => min (ρ v) 1
  have hr0 : ∀ v, 0 < r v := fun v => lt_min (hρ0 v) zero_lt_one
  have hρ_le_2r : ∀ v, ρ v ≤ 2 * r v := by
    intro v
    dsimp only [r]
    rcases le_total (ρ v) 1 with h1 | h1
    · rw [min_eq_left h1]; linarith [hρ0 v]
    · rw [min_eq_right h1]; linarith [hρ2 v]
  have hp₁ : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
  have hp₃ : (0 : ℝ) ≤ 1 - 2 / (d : ℝ) := by
    rw [sub_nonneg, div_le_one hd_pos]
    exact hd_ge2
  have hsum_p : 1 / (d : ℝ) + 1 / (d : ℝ) + (1 - 2 / (d : ℝ)) = 1 := by ring
  let x : Fin n → ℝ := fun v => (1 / ((deg Γ v : ℝ) + 1)) * (r v) ^ d
  let y : Fin n → ℝ := fun v => (deg Γ v : ℝ) + 1
  let z : Fin n → ℝ := fun _ => 1
  have hx_pos : ∀ v, 0 < x v := fun v => mul_pos (by positivity) (pow_pos (hr0 v) d)
  have hy_pos : ∀ v, 0 < y v := fun v => by positivity
  have hz_pos : ∀ v, 0 < z v := fun _ => zero_lt_one
  have hhold := threeTerm_holder_fin hp₁ hp₁ hp₃ hsum_p
    (fun v => le_of_lt (hx_pos v)) (fun v => le_of_lt (hy_pos v)) (fun v => le_of_lt (hz_pos v))
    hx_pos hy_pos hz_pos
  have hlhs_eq : ∑ v : Fin n, x v ^ ((1 : ℝ) / (d : ℝ)) * y v ^ ((1 : ℝ) / (d : ℝ)) *
      z v ^ (1 - (2 : ℝ) / (d : ℝ)) = ∑ v : Fin n, r v := by
    apply Finset.sum_congr rfl
    intro v _
    dsimp only [x, y, z]
    rw [Real.one_rpow, mul_one, ← Real.mul_rpow (le_of_lt (hx_pos v)) (le_of_lt (hy_pos v))]
    have hmul : (1 / ((deg Γ v : ℝ) + 1)) * r v ^ d * ((deg Γ v : ℝ) + 1) = r v ^ d := by
      have hne : ((deg Γ v : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]
    rw [hmul, ← Real.rpow_natCast (r v) d, ← Real.rpow_mul (le_of_lt (hr0 v))]
    have hmul_d : (d : ℝ) * (1 / (d : ℝ)) = 1 := mul_one_div_cancel (ne_of_gt hd_pos)
    rw [hmul_d, Real.rpow_one]
  rw [hlhs_eq] at hhold
  have hz_sum : ∑ _v : Fin n, z _v = (n : ℝ) := by simp [z]
  rw [hz_sum] at hhold
  have hX_rpow : (∑ v : Fin n, x v) ^ ((1 : ℝ) / (d : ℝ)) ≤ 32 * L ^ ((1 : ℝ) / (d : ℝ)) := by
    have hsum_nn : 0 ≤ ∑ v : Fin n, x v := Finset.sum_nonneg (fun v _ => le_of_lt (hx_pos v))
    have h1 : (∑ v : Fin n, x v) ^ ((1 : ℝ) / (d : ℝ)) ≤
        (16 * (8 : ℝ) ^ d * L) ^ ((1 : ℝ) / (d : ℝ)) :=
      Real.rpow_le_rpow hsum_nn hpack hp₁
    have h2 : (16 * (8 : ℝ) ^ d * L) ^ ((1 : ℝ) / (d : ℝ)) =
        (16 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * ((8 : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) *
          L ^ ((1 : ℝ) / (d : ℝ)) := by
      rw [Real.mul_rpow (by positivity) hL, Real.mul_rpow (by positivity) (by positivity)]
    have h16 : (16 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ 4 := by
      have hle : (1 : ℝ) / (d : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hd_ge2
      calc
        (16 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ (16 : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
        _ = 4 := by
          have h16_eq : (16 : ℝ) = 4 ^ (2 : ℕ) := by norm_num
          rw [h16_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
    have h8 : ((8 : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) = 8 := by
      rw [← Real.rpow_natCast (8 : ℝ) d, ← Real.rpow_mul (by norm_num),
        mul_one_div_cancel (ne_of_gt hd_pos), Real.rpow_one]
    rw [h2, h8] at h1
    have hL_nn : 0 ≤ L ^ ((1 : ℝ) / (d : ℝ)) := Real.rpow_nonneg hL _
    nlinarith
  have hsum_ρ : ∑ v : Fin n, ρ v ≤ 2 * ∑ v : Fin n, r v := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun v _ => hρ_le_2r v)
  have hY_nn : 0 ≤ (∑ v : Fin n, y v) ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.rpow_nonneg (Finset.sum_nonneg (fun v _ => le_of_lt (hy_pos v))) _
  have hN_nn : 0 ≤ (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) :=
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hmul_le :
      (∑ v : Fin n, x v) ^ ((1 : ℝ) / (d : ℝ)) *
        (∑ v : Fin n, y v) ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) ≤
      (32 * L ^ ((1 : ℝ) / (d : ℝ))) *
        (∑ v : Fin n, y v) ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX_rpow hY_nn) hN_nn
  calc
    ∑ v : Fin n, ρ v ≤ 2 * ∑ v : Fin n, r v := hsum_ρ
    _ ≤ 2 * ((32 * L ^ ((1 : ℝ) / (d : ℝ))) *
          (∑ v : Fin n, y v) ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))) := by
        linarith [hhold.trans hmul_le]
    _ = 64 * L ^ ((1 : ℝ) / (d : ℝ)) *
          (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / (d : ℝ)) *
          (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) := by
        dsimp only [y]; ring

/-! ## Section 2: Gaussian Great-Sphere Cutting Bounds -/

private theorem gaussianPDFReal_zero_one_le_half (t : ℝ) :
    gaussianPDFReal 0 1 t ≤ 1 / 2 := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have h2pi_ge : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hsqrt_ge : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc
      (2 : ℝ) = Real.sqrt 4 := h4
      _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt h2pi_ge
  have hinv_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hsqrt_ge
  have hexp_le : Real.exp (-t ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg t]
  have hexp_nn : 0 ≤ Real.exp (-t ^ 2 / 2) := le_of_lt (Real.exp_pos _)
  have hinv_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp_le hinv_nn
    _ = (Real.sqrt (2 * Real.pi))⁻¹ := mul_one _
    _ ≤ 1 / 2 := hinv_le

private theorem gaussianReal_abs_le_bound {a : ℝ} (_ha : 0 ≤ a) :
    gaussianReal 0 1 {t : ℝ | |t| ≤ a} ≤ ENNReal.ofReal a := by
  have hset : {t : ℝ | |t| ≤ a} = Set.Icc (-a) a := by
    ext t
    simp [abs_le]
  rw [hset, gaussianReal_apply 0 one_ne_zero]
  calc
    ∫⁻ t in Set.Icc (-a) a, gaussianPDF 0 1 t
        ≤ ∫⁻ _t in Set.Icc (-a) a, ENNReal.ofReal (1 / 2) := by
          refine lintegral_mono (fun t => ?_)
          exact ENNReal.ofReal_le_ofReal (gaussianPDFReal_zero_one_le_half t)
    _ = ENNReal.ofReal (1 / 2) * volume (Set.Icc (-a) a) := setLIntegral_const _ _
    _ = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 * a) := by
          rw [Real.volume_Icc]
          congr 2
          ring
    _ = ENNReal.ofReal ((1 / 2) * (2 * a)) := (ENNReal.ofReal_mul (by norm_num)).symm
    _ = ENNReal.ofReal a := by congr 1; ring

private theorem lintegral_sq_gaussianReal_zero_one :
    ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2) ∂(gaussianReal 0 1) = 1 := by
  have hvar : Var[id; gaussianReal 0 1] = 1 := by
    simp
  have hint_id : ∫ t : ℝ, t ∂(gaussianReal 0 1) = 0 := by
    simp
  have hmem : MemLp id 2 (gaussianReal 0 1) := IsGaussian.memLp_two_id
  have hint_sq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) := by
    simpa using hmem.integrable_sq
  have hvar_eq : Var[id; gaussianReal 0 1] =
      (∫ t : ℝ, (id t) ^ 2 ∂(gaussianReal 0 1)) - (∫ t : ℝ, id t ∂(gaussianReal 0 1)) ^ 2 :=
    variance_eq_sub hmem
  have hsq_eq : ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
    simp only [id_eq] at hvar_eq
    rw [hvar, hint_id] at hvar_eq
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ (fun t => sq_nonneg t)), hsq_eq,
    ENNReal.ofReal_one]

private theorem exists_orthonormalBasis_first {d : ℕ}
    {p : EuclideanSpace ℝ (Fin (d + 1))} (hp : ‖p‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))), b 0 = p := by
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = Fintype.card (Fin (d + 1)) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  have horth : Orthonormal ℝ (({(0 : Fin (d + 1))} : Set (Fin (d + 1))).restrict (fun _ => p)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.1 = 0 := Set.mem_singleton_iff.mp i.2
    have hj : j.1 = 0 := Set.mem_singleton_iff.mp j.2
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    subst hij
    simp [hp]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  exact ⟨b, hb 0 (Set.mem_singleton 0)⟩

private theorem exists_orthonormalBasis_first_two {d : ℕ} (hd : 1 ≤ d)
    {e₀ e₁ : EuclideanSpace ℝ (Fin (d + 1))}
    (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (horth01 : ⟪e₀, e₁⟫ = 0) :
    ∃ b : OrthonormalBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))),
      b 0 = e₀ ∧ b ⟨1, by omega⟩ = e₁ := by
  classical
  let i1 : Fin (d + 1) := ⟨1, by omega⟩
  have h01 : (0 : Fin (d + 1)) ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [i1] at this
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = Fintype.card (Fin (d + 1)) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  let v : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) := fun i => if i = 0 then e₀ else e₁
  have horth : Orthonormal ℝ (({(0 : Fin (d + 1)), i1} : Set (Fin (d + 1))).restrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi := Set.mem_insert_iff.mp i.2
    have hj := Set.mem_insert_iff.mp j.2
    rcases hi with hi0 | hi1 <;> rcases hj with hj0 | hj1
    · have hij : i = j := Subtype.ext (hi0.trans hj0.symm)
      subst hij
      simp [v, hi0, he₀]
    · have hj1' : j.1 = i1 := Set.mem_singleton_iff.mp hj1
      have hne : i ≠ j := fun h => h01 (hi0.symm.trans ((congrArg Subtype.val h).trans hj1'))
      simp [v, hi0, hj1', h01.symm, hne, horth01]
    · have hi1' : i.1 = i1 := Set.mem_singleton_iff.mp hi1
      have hne : i ≠ j := fun h => h01 (hj0.symm.trans ((congrArg Subtype.val h.symm).trans hi1'))
      simp [v, hi1', hj0, h01.symm, hne, real_inner_comm, horth01]
    · have hi1' : i.1 = i1 := Set.mem_singleton_iff.mp hi1
      have hj1' : j.1 = i1 := Set.mem_singleton_iff.mp hj1
      have hij : i = j := Subtype.ext (hi1'.trans hj1'.symm)
      subst hij
      simp [v, hi1', h01.symm, he₁]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  refine ⟨b, ?_, ?_⟩
  · simpa [v] using hb 0 (by simp)
  · simpa [v, h01.symm] using hb i1 (by simp)

/-- **Gaussian hyperplane cap-cutting bound**: for any `d ≥ 1`, unit vector
`p ∈ S^d ⊂ ℝ^{d+1}`, and `ρ ≥ 0`,
`ℙ_{g ~ N(0, I_{d+1})}[|⟪g, p⟫| ≤ 2 ρ ‖g‖] ≤ 4 √d ρ`. -/
theorem gaussian_hyperplane_cut_prob_le {d : ℕ} (hd : 1 ≤ d)
    {p : EuclideanSpace ℝ (Fin (d + 1))} (hp : ‖p‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (stdGaussian (EuclideanSpace ℝ (Fin (d + 1)))).real
        {g | |⟪g, p⟫| ≤ 2 * ρ * ‖g‖} ≤ 4 * Real.sqrt (d : ℝ) * ρ := by
  let γ : Measure (EuclideanSpace ℝ (Fin (d + 1))) :=
    stdGaussian (EuclideanSpace ℝ (Fin (d + 1)))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  by_cases hbig : 1 / 4 ≤ ρ
  · have hle1 : γ.real {g | |⟪g, p⟫| ≤ 2 * ρ * ‖g‖} ≤ 1 := by
      have h1 : γ {g | |⟪g, p⟫| ≤ 2 * ρ * ‖g‖} ≤ 1 := prob_le_one
      have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
      simpa [Measure.real] using h2
    nlinarith
  · push Not at hbig
    obtain ⟨b, hb0⟩ := exists_orthonormalBasis_first hp
    let Φ : (Fin (d + 1) → ℝ) → EuclideanSpace ℝ (Fin (d + 1)) :=
      fun x => ∑ i : Fin (d + 1), x i • b i
    have hΦ_meas : Measurable Φ := Finset.measurable_sum _ (fun i _ => by fun_prop)
    have hγ_eq : γ = (Measure.pi fun _ : Fin (d + 1) => gaussianReal 0 1).map Φ :=
      stdGaussian_eq_map_pi_orthonormalBasis b
    let S : Set (EuclideanSpace ℝ (Fin (d + 1))) := {g | |⟪g, p⟫| ≤ 2 * ρ * ‖g‖}
    have hS_meas : MeasurableSet S := by
      refine measurableSet_le ?_ ?_
      · exact ((continuous_id.inner continuous_const).abs).measurable
      · exact (continuous_const.mul continuous_norm).measurable
    have hpre_sub : Φ ⁻¹' S ⊆
        {x : Fin (d + 1) → ℝ |
          |x 0| ≤ 3 * ρ * Real.sqrt (∑ j : Fin d, (x j.succ) ^ 2)} := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_setOf_eq, S] at hx
      have hinner : ⟪Φ x, p⟫ = x 0 := by
        dsimp only [Φ]
        rw [← hb0, sum_inner]
        have hterm : ∀ i : Fin (d + 1), ⟪x i • b i, b 0⟫ = if i = 0 then x 0 else 0 := by
          intro i
          rw [real_inner_smul_left, orthonormal_iff_ite.mp b.orthonormal i 0]
          split_ifs with hi
          · subst hi; ring
          · ring
        simp [hterm]
      have hnorm_sq : ‖Φ x‖ ^ 2 = (x 0) ^ 2 + ∑ j : Fin d, (x j.succ) ^ 2 := by
        dsimp only [Φ]
        rw [← b.repr.norm_map]
        have hrepr : b.repr (∑ i : Fin (d + 1), x i • b i) = WithLp.toLp 2 x := by
          ext i
          simp [Pi.single_apply]
        rw [hrepr, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
        congr 1
        · simp [Real.norm_eq_abs, sq_abs]
        · apply Finset.sum_congr rfl; intro j _; simp [Real.norm_eq_abs, sq_abs]
      rw [hinner] at hx
      set Wsq : ℝ := ∑ j : Fin d, (x j.succ) ^ 2
      have hWsq_nn : 0 ≤ Wsq := Finset.sum_nonneg (fun j _ => sq_nonneg _)
      have hsq : (x 0) ^ 2 ≤ (2 * ρ) ^ 2 * ((x 0) ^ 2 + Wsq) := by
        have h1 : |x 0| ^ 2 ≤ (2 * ρ * ‖Φ x‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hx 2
        rw [sq_abs, mul_pow, hnorm_sq] at h1
        exact h1
      have h4ρ : (2 * ρ) ^ 2 ≤ 1 / 4 := by nlinarith
      have h34 : (3 / 4 : ℝ) * (x 0) ^ 2 ≤ (2 * ρ) ^ 2 * Wsq := by
        nlinarith [sq_nonneg (x 0)]
      have hx0_sq : (x 0) ^ 2 ≤ (3 * ρ * Real.sqrt Wsq) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hWsq_nn]
        nlinarith
      have hrhs_nn : 0 ≤ 3 * ρ * Real.sqrt Wsq := by positivity
      have habs_sq : |x 0| ^ 2 ≤ (3 * ρ * Real.sqrt Wsq) ^ 2 := by rwa [sq_abs]
      dsimp only [Wsq] at habs_sq hrhs_nn
      exact (sq_le_sq₀ (abs_nonneg (x 0)) hrhs_nn).mp habs_sq
    set μ₁ : Measure ℝ := gaussianReal 0 1
    set μd : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
    set μAll : Measure (Fin (d + 1) → ℝ) := Measure.pi (fun _ : Fin (d + 1) => gaussianReal 0 1)
    let e : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hmp : MeasurePreserving e μAll (μ₁.prod μd) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => gaussianReal 0 1) 0
    let T : Set (ℝ × (Fin d → ℝ)) :=
      {q | |q.1| ≤ 3 * ρ * Real.sqrt (∑ j : Fin d, (q.2 j) ^ 2)}
    have hT_meas : MeasurableSet T := by
      refine measurableSet_le ?_ ?_
      · exact continuous_fst.abs.measurable
      · refine (continuous_const.mul (Continuous.sqrt ?_)).measurable
        exact continuous_finsetSum _ (fun j _ => ((continuous_apply j).comp continuous_snd).pow 2)
    have hpre_eq : e ⁻¹' T =
        {x : Fin (d + 1) → ℝ |
          |x 0| ≤ 3 * ρ * Real.sqrt (∑ j : Fin d, (x j.succ) ^ 2)} := by
      ext x
      simp [e, T, Fin.tail]
    have hγ_le_prod : γ S ≤ (μ₁.prod μd) T := by
      rw [hγ_eq, Measure.map_apply hΦ_meas hS_meas]
      calc
        μAll (Φ ⁻¹' S) ≤ μAll (e ⁻¹' T) := measure_mono (by rw [hpre_eq]; exact hpre_sub)
        _ = (μ₁.prod μd) T := by rw [← hmp.map_eq, Measure.map_apply e.measurable hT_meas]
    have hprod_eq : (μ₁.prod μd) T =
        ∫⁻ y : Fin d → ℝ, μ₁ {t : ℝ | |t| ≤ 3 * ρ * Real.sqrt (∑ j : Fin d, (y j) ^ 2)} ∂μd := by
      rw [Measure.prod_apply_symm hT_meas]
      rfl
    have hsqrt_d_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    have hpt_le : ∀ y : Fin d → ℝ,
        μ₁ {t : ℝ | |t| ≤ 3 * ρ * Real.sqrt (∑ j : Fin d, (y j) ^ 2)} ≤
          ENNReal.ofReal (3 * ρ * Real.sqrt (d : ℝ) / 2) +
            ENNReal.ofReal (3 * ρ / (2 * Real.sqrt (d : ℝ))) *
              ∑ j : Fin d, ENNReal.ofReal ((y j) ^ 2) := by
      intro y
      set Wsq : ℝ := ∑ j : Fin d, (y j) ^ 2
      have hWsq_nn : 0 ≤ Wsq := Finset.sum_nonneg (fun j _ => sq_nonneg _)
      have h1 : μ₁ {t : ℝ | |t| ≤ 3 * ρ * Real.sqrt Wsq} ≤
          ENNReal.ofReal (3 * ρ * Real.sqrt Wsq) :=
        gaussianReal_abs_le_bound (by positivity)
      have hamgm : Real.sqrt Wsq ≤ Real.sqrt (d : ℝ) / 2 + Wsq / (2 * Real.sqrt (d : ℝ)) := by
        have hsq : 0 ≤ (Real.sqrt (d : ℝ) - Real.sqrt Wsq) ^ 2 := sq_nonneg _
        have h2 : 2 * Real.sqrt (d : ℝ) * Real.sqrt Wsq ≤ (d : ℝ) + Wsq := by
          have hd_sq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (le_of_lt hd_pos)
          have hW_sq : (Real.sqrt Wsq) ^ 2 = Wsq := Real.sq_sqrt hWsq_nn
          nlinarith
        have hden : 0 < 2 * Real.sqrt (d : ℝ) := by positivity
        rw [show Real.sqrt (d : ℝ) / 2 + Wsq / (2 * Real.sqrt (d : ℝ)) =
            ((d : ℝ) + Wsq) / (2 * Real.sqrt (d : ℝ)) by
              have hne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt hsqrt_d_pos
              have hd_sq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (le_of_lt hd_pos)
              field_simp [hne]; nlinarith]
        rw [le_div_iff₀ hden]
        linarith
      have hreal : 3 * ρ * Real.sqrt Wsq ≤
          3 * ρ * Real.sqrt (d : ℝ) / 2 + (3 * ρ / (2 * Real.sqrt (d : ℝ))) * Wsq := by
        have := mul_le_mul_of_nonneg_left hamgm (by positivity : 0 ≤ 3 * ρ)
        linarith [show 3 * ρ * (Real.sqrt (d : ℝ) / 2 + Wsq / (2 * Real.sqrt (d : ℝ))) =
          3 * ρ * Real.sqrt (d : ℝ) / 2 + (3 * ρ / (2 * Real.sqrt (d : ℝ))) * Wsq by ring]
      calc
        μ₁ {t : ℝ | |t| ≤ 3 * ρ * Real.sqrt Wsq}
            ≤ ENNReal.ofReal (3 * ρ * Real.sqrt Wsq) := h1
        _ ≤ ENNReal.ofReal (3 * ρ * Real.sqrt (d : ℝ) / 2 +
              (3 * ρ / (2 * Real.sqrt (d : ℝ))) * Wsq) := ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (3 * ρ * Real.sqrt (d : ℝ) / 2) +
              ENNReal.ofReal (3 * ρ / (2 * Real.sqrt (d : ℝ))) * ENNReal.ofReal Wsq := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (3 * ρ * Real.sqrt (d : ℝ) / 2) +
              ENNReal.ofReal (3 * ρ / (2 * Real.sqrt (d : ℝ))) *
                ∑ j : Fin d, ENNReal.ofReal ((y j) ^ 2) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _)]
    have hcoord_int : ∀ j : Fin d,
        ∫⁻ y : Fin d → ℝ, ENNReal.ofReal ((y j) ^ 2) ∂μd = 1 := by
      intro j
      have hmp_j : MeasurePreserving (Function.eval j) μd (gaussianReal 0 1) :=
        MeasureTheory.measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) j
      have hmeas_sq : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ 2)) :=
        Measurable.ennreal_ofReal (continuous_pow 2).measurable
      calc
        ∫⁻ y : Fin d → ℝ, ENNReal.ofReal ((y j) ^ 2) ∂μd
            = ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2) ∂(μd.map (Function.eval j)) :=
              (lintegral_map hmeas_sq (measurable_pi_apply j)).symm
        _ = ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2) ∂(gaussianReal 0 1) := by rw [hmp_j.map_eq]
        _ = 1 := lintegral_sq_gaussianReal_zero_one
    have hint_le : (μ₁.prod μd) T ≤ ENNReal.ofReal (3 * Real.sqrt (d : ℝ) * ρ) := by
      rw [hprod_eq]
      calc
        ∫⁻ y : Fin d → ℝ, μ₁ {t : ℝ | |t| ≤ 3 * ρ * Real.sqrt (∑ j : Fin d, (y j) ^ 2)} ∂μd
            ≤ ∫⁻ y : Fin d → ℝ,
                (ENNReal.ofReal (3 * ρ * Real.sqrt (d : ℝ) / 2) +
                  ENNReal.ofReal (3 * ρ / (2 * Real.sqrt (d : ℝ))) *
                    ∑ j : Fin d, ENNReal.ofReal ((y j) ^ 2)) ∂μd :=
              lintegral_mono hpt_le
        _ = ENNReal.ofReal (3 * ρ * Real.sqrt (d : ℝ) / 2) +
              ENNReal.ofReal (3 * ρ / (2 * Real.sqrt (d : ℝ))) *
                ∑ j : Fin d, ∫⁻ y : Fin d → ℝ, ENNReal.ofReal ((y j) ^ 2) ∂μd := by
              rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                lintegral_const_mul _ (Finset.measurable_sum _ (fun j _ =>
                  Measurable.ennreal_ofReal (((measurable_pi_apply j).pow_const 2)))),
                lintegral_finsetSum _ (fun j _ =>
                  Measurable.ennreal_ofReal (((measurable_pi_apply j).pow_const 2)))]
        _ = ENNReal.ofReal (3 * ρ * Real.sqrt (d : ℝ) / 2) +
              ENNReal.ofReal (3 * ρ / (2 * Real.sqrt (d : ℝ))) * (d : ENNReal) := by
              simp_rw [hcoord_int]
              simp
        _ = ENNReal.ofReal (3 * Real.sqrt (d : ℝ) * ρ) := by
              rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1
              have hne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt hsqrt_d_pos
              have hd_sq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (le_of_lt hd_pos)
              field_simp [hne]
              nlinarith
    have hγ_enn : γ S ≤ ENNReal.ofReal (4 * Real.sqrt (d : ℝ) * ρ) :=
      hγ_le_prod.trans (hint_le.trans (ENNReal.ofReal_le_ofReal (by nlinarith)))
    have hreal : γ.real S ≤ (ENNReal.ofReal (4 * Real.sqrt (d : ℝ) * ρ)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hγ_enn
    rwa [ENNReal.toReal_ofReal (by positivity)] at hreal

/-! ### 2D Gaussian Wedge Integral and Sign-Difference Lower Bound -/

private theorem lintegral_u_mul_exp_Ioi {a : ℝ} (ha : 0 < a) :
    ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u * Real.exp (-(u ^ 2 * a / 2))) =
      ENNReal.ofReal (a⁻¹) := by
  let F : ℝ → ℝ := fun u => -(a⁻¹) * Real.exp (-(u ^ 2 * a / 2))
  let f : ℝ → ℝ := fun u => u * Real.exp (-(u ^ 2 * a / 2))
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt F (f u) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 * a / 2)) (-(u * a)) u := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u)
      have hmul := (hsq.mul_const a).div_const 2
      have hneg := hmul.neg
      rw [show -(u * a) = -(2 * u * a / 2) by ring]
      exact hneg
    have hexp := h1.exp
    have hF := hexp.const_mul (-(a⁻¹))
    have hval : -(a⁻¹) * (Real.exp (-(u ^ 2 * a / 2)) * -(u * a)) = f u := by
      dsimp only [f]
      have ha_ne : a ≠ 0 := ne_of_gt ha
      field_simp [ha_ne]
    rw [← hval]
    exact hF
  have hf_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ f u := fun u hu =>
    mul_nonneg (le_of_lt hu) (le_of_lt (Real.exp_pos _))
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun u : ℝ => -(u ^ 2 * a / 2)) Filter.atTop Filter.atBot := by
      have hsq : Filter.Tendsto (fun u : ℝ => u ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_pow_atTop (by decide)
      have hpos : Filter.Tendsto (fun u : ℝ => u ^ 2 * (a / 2)) Filter.atTop Filter.atTop :=
        hsq.atTop_mul_const (by positivity)
      have hneg := Filter.tendsto_neg_atTop_atBot.comp hpos
      exact hneg.congr (fun u => by dsimp only [Function.comp]; ring)
    have hexp0 : Filter.Tendsto (fun u : ℝ => Real.exp (-(u ^ 2 * a / 2)))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hlin
    simpa [F] using hexp0.const_mul (-(a⁻¹))
  have hint_on : IntegrableOn f (Set.Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hf_nn htend
  have hint_eq : ∫ u in Set.Ioi (0 : ℝ), f u = a⁻¹ := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hf_nn htend]
    simp [F]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on
    (ae_restrict_of_forall_mem measurableSet_Ioi hf_nn), hint_eq]

private theorem lintegral_inv_one_add_sq_Iio (t : ℝ) :
    ∫⁻ w in Set.Iio t, ENNReal.ofReal ((1 + w ^ 2)⁻¹) =
      ENNReal.ofReal (Real.pi / 2 + Real.arctan t) := by
  -- Reflect `w ↦ -w` so `Set.Iio t` becomes `Set.Ioi (-t)`.
  have hrefl :
      ∫⁻ w in Set.Iio t, ENNReal.ofReal ((1 + w ^ 2)⁻¹) =
        ∫⁻ w in Set.Ioi (-t), ENNReal.ofReal ((1 + w ^ 2)⁻¹) := by
    have hmap : Measure.map (fun w : ℝ => -w) volume = volume := Measure.map_neg_eq_self volume
    have hmeas : Measurable (fun w : ℝ =>
        (Set.Iio t).indicator (fun x : ℝ => ENNReal.ofReal ((1 + x ^ 2)⁻¹)) w) :=
      (Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_Iio
    calc
      ∫⁻ w in Set.Iio t, ENNReal.ofReal ((1 + w ^ 2)⁻¹)
          = ∫⁻ w : ℝ, (Set.Iio t).indicator (fun x : ℝ => ENNReal.ofReal ((1 + x ^ 2)⁻¹)) w :=
            (lintegral_indicator measurableSet_Iio _).symm
      _ = ∫⁻ w : ℝ, (Set.Iio t).indicator (fun x : ℝ => ENNReal.ofReal ((1 + x ^ 2)⁻¹)) w
            ∂(Measure.map (fun w : ℝ => -w) volume) := by rw [hmap]
      _ = ∫⁻ w : ℝ, (Set.Iio t).indicator (fun x : ℝ => ENNReal.ofReal ((1 + x ^ 2)⁻¹)) (-w) :=
            lintegral_map hmeas measurable_neg
      _ = ∫⁻ w : ℝ, (Set.Ioi (-t)).indicator (fun w : ℝ => ENNReal.ofReal ((1 + w ^ 2)⁻¹)) w := by
            apply lintegral_congr; intro w
            by_cases hw : -t < w
            · have hnw : -w < t := by linarith
              simp [hw, hnw]
            · have hnw : ¬ (-w < t) := by linarith
              simp [hw, hnw]
      _ = ∫⁻ w in Set.Ioi (-t), ENNReal.ofReal ((1 + w ^ 2)⁻¹) :=
            lintegral_indicator measurableSet_Ioi _
  rw [hrefl]
  have hderiv : ∀ w ∈ Set.Ici (-t), HasDerivAt Real.arctan ((1 + w ^ 2)⁻¹) w := fun w _ => by
    simpa [one_div] using Real.hasDerivAt_arctan w
  have hnn : ∀ w ∈ Set.Ioi (-t), (0 : ℝ) ≤ (1 + w ^ 2)⁻¹ := fun w _ => by positivity
  have htend : Filter.Tendsto Real.arctan Filter.atTop (nhds (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hint_on : IntegrableOn (fun w : ℝ => (1 + w ^ 2)⁻¹) (Set.Ioi (-t)) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend
  have hint_eq : ∫ w in Set.Ioi (-t), (1 + w ^ 2)⁻¹ = Real.pi / 2 + Real.arctan t := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend, Real.arctan_neg]
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on
    (ae_restrict_of_forall_mem measurableSet_Ioi hnn), hint_eq]

private theorem gaussian2D_wedge_measure (t : ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)) {q : ℝ × ℝ | 0 < q.1 ∧ q.2 < t * q.1} =
      ENNReal.ofReal ((Real.pi / 2 + Real.arctan t) / (2 * Real.pi)) := by
  set μ₁ : Measure ℝ := gaussianReal 0 1
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ q.2 < t * q.1}
  have hS_meas : MeasurableSet S := by
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_lt measurable_const measurable_fst
    · exact measurableSet_lt measurable_snd (measurable_const.mul measurable_fst)
  rw [Measure.prod_apply hS_meas]
  have hslice : ∀ u : ℝ,
      μ₁ (Prod.mk u ⁻¹' S) =
        if 0 < u then
          ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ *
            ∫⁻ v in Set.Iio (t * u), ENNReal.ofReal (Real.exp (-v ^ 2 / 2))
        else 0 := by
    intro u
    by_cases hu : 0 < u
    · rw [if_pos hu]
      have hpre : Prod.mk u ⁻¹' S = Set.Iio (t * u) := by ext v; simp [S, hu]
      rw [hpre, gaussianReal_apply 0 one_ne_zero]
      have hpdf : ∀ v : ℝ, gaussianPDF 0 1 v =
          ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ * ENNReal.ofReal (Real.exp (-v ^ 2 / 2)) := by
        intro v
        rw [gaussianPDF_def, gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one, sub_zero]
        rw [ENNReal.ofReal_mul (by positivity)]
      simp_rw [hpdf]
      rw [lintegral_const_mul _ (Measurable.ennreal_ofReal (by fun_prop))]
    · rw [if_neg hu]
      have hpre : Prod.mk u ⁻¹' S = ∅ := by ext v; simp [S, hu]
      rw [hpre, measure_empty]
  simp_rw [hslice]
  dsimp only [μ₁]
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)]
  swap
  · refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
    refine measurable_const.mul ?_
    -- Measurability of `u ↦ ∫⁻ v in Iio (t * u), f v` via indicator + Tonelli
    have hrew : (fun u : ℝ => ∫⁻ v in Set.Iio (t * u), ENNReal.ofReal (Real.exp (-v ^ 2 / 2))) =
        fun u : ℝ => ∫⁻ v : ℝ,
          ({q : ℝ × ℝ | q.2 < t * q.1}).indicator
            (fun q => ENNReal.ofReal (Real.exp (-q.2 ^ 2 / 2))) (u, v) := by
      ext u
      rw [← lintegral_indicator measurableSet_Iio]
      apply lintegral_congr; intro v
      by_cases hv : v < t * u <;> simp [hv]
    rw [hrew]
    refine Measurable.lintegral_prod_right ?_
    exact (Measurable.ennreal_ofReal (by fun_prop)).indicator
      (measurableSet_lt measurable_snd (measurable_const.mul measurable_fst))
  have hzero_le :
      (∫⁻ u : ℝ, gaussianPDF 0 1 u *
        (if 0 < u then
          ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ *
            ∫⁻ v in Set.Iio (t * u), ENNReal.ofReal (Real.exp (-v ^ 2 / 2))
        else 0)) =
      ∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (2 * Real.pi)⁻¹ *
          (ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) *
            ∫⁻ v in Set.Iio (t * u), ENNReal.ofReal (Real.exp (-v ^ 2 / 2))) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr; intro u
    by_cases hu : 0 < u
    · simp only [Set.mem_Ioi, hu, Set.indicator_of_mem, if_pos]
      rw [gaussianPDF_def, gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      rw [ENNReal.ofReal_mul (by positivity)]
      have hpi : ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ *
          ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ = ENNReal.ofReal (2 * Real.pi)⁻¹ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_inv,
          Real.mul_self_sqrt (by positivity)]
      calc
        ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ * ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) *
            (ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ *
              ∫⁻ v in Set.Iio (t * u), ENNReal.ofReal (Real.exp (-v ^ 2 / 2)))
            = (ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ *
                ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹) *
                (ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) *
                  ∫⁻ v in Set.Iio (t * u), ENNReal.ofReal (Real.exp (-v ^ 2 / 2))) := by ring
        _ = _ := by rw [hpi]
    · simp [hu]
  simp only [Pi.mul_apply]
  rw [hzero_le]
  rw [lintegral_const_mul _]
  swap
  · refine (Measurable.ennreal_ofReal (by fun_prop)).mul ?_
    have hrew : (fun u : ℝ => ∫⁻ v in Set.Iio (t * u), ENNReal.ofReal (Real.exp (-v ^ 2 / 2))) =
        fun u : ℝ => ∫⁻ v : ℝ,
          ({q : ℝ × ℝ | q.2 < t * q.1}).indicator
            (fun q => ENNReal.ofReal (Real.exp (-q.2 ^ 2 / 2))) (u, v) := by
      ext u
      rw [← lintegral_indicator measurableSet_Iio]
      apply lintegral_congr; intro v
      by_cases hv : v < t * u <;> simp [hv]
    rw [hrew]
    refine Measurable.lintegral_prod_right ?_
    exact (Measurable.ennreal_ofReal (by fun_prop)).indicator
      (measurableSet_lt measurable_snd (measurable_const.mul measurable_fst))
  -- Change of variable `v = w * u` for `u > 0`
  have hsub_u : ∀ u ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) *
        ∫⁻ v in Set.Iio (t * u), ENNReal.ofReal (Real.exp (-v ^ 2 / 2)) =
      ∫⁻ w in Set.Iio t, ENNReal.ofReal (u * Real.exp (-(u ^ 2 * (1 + w ^ 2) / 2))) := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hscale :
        ∫⁻ v in Set.Iio (t * u), ENNReal.ofReal (Real.exp (-v ^ 2 / 2)) =
          ENNReal.ofReal u * ∫⁻ w in Set.Iio t, ENNReal.ofReal (Real.exp (-(w * u) ^ 2 / 2)) := by
      have hmeas_f : Measurable (fun v : ℝ =>
          (Set.Iio (t * u)).indicator (fun x => ENNReal.ofReal (Real.exp (-x ^ 2 / 2))) v) :=
        (Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_Iio
      have hmap : Measure.map (fun w : ℝ => w * u) volume = ENNReal.ofReal (u⁻¹) • volume := by
        simpa [abs_of_pos hu_pos] using Real.map_volume_mul_right (ne_of_gt hu_pos)
      have h1 : ∫⁻ w : ℝ,
            (Set.Iio (t * u)).indicator (fun x => ENNReal.ofReal (Real.exp (-x ^ 2 / 2))) (w * u) =
          ENNReal.ofReal (u⁻¹) *
            ∫⁻ v : ℝ, (Set.Iio (t * u)).indicator
              (fun x => ENNReal.ofReal (Real.exp (-x ^ 2 / 2))) v := by
        calc
          ∫⁻ w : ℝ, (Set.Iio (t * u)).indicator
              (fun x => ENNReal.ofReal (Real.exp (-x ^ 2 / 2))) (w * u)
              = ∫⁻ v : ℝ, (Set.Iio (t * u)).indicator
                  (fun x => ENNReal.ofReal (Real.exp (-x ^ 2 / 2))) v
                  ∂(Measure.map (fun w : ℝ => w * u) volume) :=
                (lintegral_map hmeas_f (measurable_id.mul_const u)).symm
          _ = ENNReal.ofReal (u⁻¹) *
                ∫⁻ v : ℝ, (Set.Iio (t * u)).indicator
                  (fun x => ENNReal.ofReal (Real.exp (-x ^ 2 / 2))) v := by
              rw [hmap, lintegral_smul_measure]; rfl
      have hind_eq : ∀ w : ℝ,
          (Set.Iio (t * u)).indicator (fun x => ENNReal.ofReal (Real.exp (-x ^ 2 / 2))) (w * u) =
          (Set.Iio t).indicator (fun w => ENNReal.ofReal (Real.exp (-(w * u) ^ 2 / 2))) w := by
        intro w
        by_cases hw : w < t
        · have hwu : w * u < t * u := mul_lt_mul_of_pos_right hw hu_pos
          simp [hw, hwu]
        · have hwu : ¬ (w * u < t * u) := fun h => hw (lt_of_mul_lt_mul_right h (le_of_lt hu_pos))
          simp [hw, hwu]
      simp_rw [hind_eq] at h1
      rw [lintegral_indicator measurableSet_Iio, lintegral_indicator measurableSet_Iio] at h1
      have hmul_u := congrArg (ENNReal.ofReal u * ·) h1
      rw [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hu_pos), mul_inv_cancel₀ (ne_of_gt hu_pos),
        ENNReal.ofReal_one, one_mul] at hmul_u
      exact hmul_u.symm
    rw [hscale, ← mul_assoc, mul_comm (ENNReal.ofReal (Real.exp (-u ^ 2 / 2))),
      ← lintegral_const_mul _ (Measurable.ennreal_ofReal (by fun_prop))]
    congr 1; ext w
    rw [← ENNReal.ofReal_mul (le_of_lt hu_pos), ← ENNReal.ofReal_mul (by positivity),
      mul_assoc, ← Real.exp_add]
    congr 2; ring_nf
  rw [setLIntegral_congr_fun measurableSet_Ioi hsub_u]
  -- Swap integrals via Tonelli
  have hswap :
      (∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ w in Set.Iio t,
        ENNReal.ofReal (u * Real.exp (-(u ^ 2 * (1 + w ^ 2) / 2)))) =
      ∫⁻ w in Set.Iio t, ∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (u * Real.exp (-(u ^ 2 * (1 + w ^ 2) / 2))) := by
    refine lintegral_lintegral_swap ?_
    exact (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable
  rw [hswap]
  have hinner : ∀ w : ℝ,
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u * Real.exp (-(u ^ 2 * (1 + w ^ 2) / 2))) =
        ENNReal.ofReal ((1 + w ^ 2)⁻¹) := fun w =>
    lintegral_u_mul_exp_Ioi (by positivity)
  simp_rw [hinner]
  rw [lintegral_inv_one_add_sq_Iio t, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- **Gaussian great-sphere sign-difference lower bound**: for any `d ≥ 1` and unit vectors
`p, q ∈ S^d ⊂ ℝ^{d+1}`,
`ℙ_{g ~ N(0, I_{d+1})}[(0 < ⟪g, p⟫ ∧ ⟪g, q⟫ < 0) ∨ (⟪g, p⟫ < 0 ∧ 0 < ⟪g, q⟫)] ≥ ‖p - q‖² / (2π)`. -/
theorem gaussian_hyperplane_sign_diff_prob {d : ℕ} (hd : 1 ≤ d)
    {p q : EuclideanSpace ℝ (Fin (d + 1))} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖p - q‖ ^ 2 / (2 * Real.pi) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin (d + 1)))).real
        {g | (0 < ⟪g, p⟫ ∧ ⟪g, q⟫ < 0) ∨ (⟪g, p⟫ < 0 ∧ 0 < ⟪g, q⟫)} := by
  let γ : Measure (EuclideanSpace ℝ (Fin (d + 1))) :=
    stdGaussian (EuclideanSpace ℝ (Fin (d + 1)))
  let A : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    {g | (0 < ⟪g, p⟫ ∧ ⟪g, q⟫ < 0) ∨ (⟪g, p⟫ < 0 ∧ 0 < ⟪g, q⟫)}
  by_cases hpq : p = q
  · subst hpq
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div]
    exact ENNReal.toReal_nonneg
  · by_cases hneg : q = -p
    · subst hneg
      have hA_eq : A = {g : EuclideanSpace ℝ (Fin (d + 1)) | ⟪g, p⟫ ≠ 0} := by
        ext g
        simp only [A, Set.mem_setOf_eq, inner_neg_right, Left.neg_neg_iff, Left.neg_pos_iff]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith
        · intro hne
          rcases lt_or_gt_of_ne hne with h | h
          · exact Or.inr ⟨h, h⟩
          · exact Or.inl ⟨h, h⟩
      obtain ⟨b, hb0⟩ := exists_orthonormalBasis_first hp
      let Φ : (Fin (d + 1) → ℝ) → EuclideanSpace ℝ (Fin (d + 1)) :=
        fun x => ∑ i : Fin (d + 1), x i • b i
      have hΦ_meas : Measurable Φ := Finset.measurable_sum _ (fun i _ => by fun_prop)
      have hA_meas : MeasurableSet A := by
        rw [hA_eq]
        exact (isClosed_singleton.preimage
          (continuous_id.inner continuous_const)).isOpen_compl.measurableSet
      have hpre : Φ ⁻¹' A = {x : Fin (d + 1) → ℝ | x 0 ≠ 0} := by
        ext x
        rw [Set.mem_preimage, hA_eq]
        simp only [Set.mem_setOf_eq]
        have hinner : ⟪Φ x, p⟫ = x 0 := by
          dsimp only [Φ]
          rw [← hb0, sum_inner]
          have hterm : ∀ i : Fin (d + 1), ⟪x i • b i, b 0⟫ = if i = 0 then x 0 else 0 := by
            intro i
            rw [real_inner_smul_left, orthonormal_iff_ite.mp b.orthonormal i 0]
            split_ifs with hi
            · subst hi; ring
            · ring
          simp [hterm]
        rw [hinner]
      have hmeas_one : γ A = 1 := by
        dsimp only [γ]
        rw [stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_apply hΦ_meas hA_meas, hpre]
        have hmp0 := MeasureTheory.measurePreserving_eval
          (fun _ : Fin (d + 1) => gaussianReal 0 1) (0 : Fin (d + 1))
        have hcompl : {x : Fin (d + 1) → ℝ | x 0 ≠ 0} =
            (fun x : Fin (d + 1) → ℝ => x 0) ⁻¹' ({(0 : ℝ)}ᶜ) := rfl
        rw [hcompl, ← Measure.map_apply (measurable_pi_apply 0)
          (measurableSet_singleton (0 : ℝ)).compl, hmp0.map_eq]
        have hnoAtom : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal one_ne_zero
        rw [prob_compl_eq_one_sub (measurableSet_singleton 0), measure_singleton, tsub_zero]
      have hreal1 : γ.real A = 1 := by simp [Measure.real, hmeas_one]
      change ‖p - -p‖ ^ 2 / (2 * Real.pi) ≤ γ.real A
      rw [hreal1]
      have hnorm : ‖p - -p‖ = 2 := by
        rw [sub_neg_eq_add, show p + p = (2 : ℝ) • p by module, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), hp, mul_one]
      rw [hnorm]
      rw [div_le_one (by positivity)]
      linarith [Real.two_le_pi]
    · set c : ℝ := ⟪p, q⟫
      have hc_lt1 : c < 1 := by
        have hpos : 0 < ‖p - q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpq))
        rw [norm_sub_sq_real, hp, hq] at hpos
        dsimp only [c]; linarith
      have hc_gt : -1 < c := by
        have hne : q + p ≠ 0 := fun h => hneg (eq_neg_of_add_eq_zero_left h)
        have hpos : 0 < ‖q + p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
        rw [norm_add_sq_real, hp, hq, real_inner_comm] at hpos
        dsimp only [c]; linarith
      set s : ℝ := Real.sqrt (1 - c ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
      have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
      let e₀ : EuclideanSpace ℝ (Fin (d + 1)) := p
      let e₁ : EuclideanSpace ℝ (Fin (d + 1)) := (1 / s) • (q - c • p)
      have he₀ : ‖e₀‖ = 1 := hp
      have he₁ : ‖e₁‖ = 1 := by
        have hsub_sq : ‖q - c • p‖ ^ 2 = s ^ 2 := by
          rw [norm_sub_sq_real, hq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hp,
            real_inner_smul_right, real_inner_comm]
          dsimp only [c]; linarith [hs_sq]
        have hsub : ‖q - c • p‖ = s := by
          nlinarith [norm_nonneg (q - c • p), hs_pos]
        dsimp only [e₁]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hs_pos), hsub,
          one_div_mul_cancel (ne_of_gt hs_pos)]
      have horth01 : ⟪e₀, e₁⟫ = 0 := by
        dsimp only [e₀, e₁]
        rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hp]
        dsimp only [c]; ring
      have hq_decomp : q = c • e₀ + s • e₁ := by
        dsimp only [e₀, e₁]
        rw [smul_smul, mul_one_div_cancel (ne_of_gt hs_pos), one_smul]
        abel
      obtain ⟨b, hb0, hb1⟩ := exists_orthonormalBasis_first_two hd he₀ he₁ horth01
      let i1 : Fin (d + 1) := ⟨1, by omega⟩
      have h01 : (0 : Fin (d + 1)) ≠ i1 := by
        intro h; have := congrArg Fin.val h; simp [i1] at this
      let Φ : (Fin (d + 1) → ℝ) → EuclideanSpace ℝ (Fin (d + 1)) :=
        fun x => ∑ i : Fin (d + 1), x i • b i
      have hΦ_meas : Measurable Φ := Finset.measurable_sum _ (fun i _ => by fun_prop)
      have hA_meas : MeasurableSet A := by
        have hmp_p : Measurable (fun g : EuclideanSpace ℝ (Fin (d + 1)) => ⟪g, p⟫) :=
          (continuous_id.inner continuous_const).measurable
        have hmp_q : Measurable (fun g : EuclideanSpace ℝ (Fin (d + 1)) => ⟪g, q⟫) :=
          (continuous_id.inner continuous_const).measurable
        refine MeasurableSet.union (MeasurableSet.inter ?_ ?_) (MeasurableSet.inter ?_ ?_)
        · exact measurableSet_lt measurable_const hmp_p
        · exact measurableSet_lt hmp_q measurable_const
        · exact measurableSet_lt hmp_p measurable_const
        · exact measurableSet_lt measurable_const hmp_q
      have hinner_p : ∀ x : Fin (d + 1) → ℝ, ⟪Φ x, p⟫ = x 0 := by
        intro x
        dsimp only [Φ]
        rw [show p = b 0 from hb0.symm, sum_inner]
        have hterm : ∀ i : Fin (d + 1), ⟪x i • b i, b 0⟫ = if i = 0 then x 0 else 0 := by
          intro i
          rw [real_inner_smul_left, orthonormal_iff_ite.mp b.orthonormal i 0]
          split_ifs with hi
          · subst hi; ring
          · ring
        simp [hterm]
      have hinner_q : ∀ x : Fin (d + 1) → ℝ, ⟪Φ x, q⟫ = c * x 0 + s * x i1 := by
        intro x
        rw [hq_decomp, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        have h0 : ⟪Φ x, e₀⟫ = x 0 := hinner_p x
        have h1 : ⟪Φ x, e₁⟫ = x i1 := by
          dsimp only [Φ]
          rw [show e₁ = b i1 from hb1.symm, sum_inner]
          have hterm : ∀ i : Fin (d + 1), ⟪x i • b i, b i1⟫ = if i = i1 then x i1 else 0 := by
            intro i
            rw [real_inner_smul_left, orthonormal_iff_ite.mp b.orthonormal i i1]
            split_ifs with hi
            · subst hi; ring
            · ring
          simp [hterm]
        rw [h0, h1]
      set t : ℝ := -(c / s)
      let W₁ : Set (ℝ × ℝ) := {w : ℝ × ℝ | 0 < w.1 ∧ w.2 < t * w.1}
      let W₂ : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 < 0 ∧ t * w.1 < w.2}
      have hW₁_meas : MeasurableSet W₁ :=
        (measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_snd (measurable_const.mul measurable_fst))
      have hW₂_meas : MeasurableSet W₂ :=
        (measurableSet_lt measurable_fst measurable_const).inter
          (measurableSet_lt (measurable_const.mul measurable_fst) measurable_snd)
      have hW_disj : Disjoint W₁ W₂ := by
        rw [Set.disjoint_left]
        intro w hw1 hw2
        linarith [hw1.1, hw2.1]
      let proj₂ : (Fin (d + 1) → ℝ) → ℝ × ℝ := fun x => (x 0, x i1)
      have hproj₂_meas : Measurable proj₂ :=
        (measurable_pi_apply 0).prodMk (measurable_pi_apply i1)
      have hpre_eq : Φ ⁻¹' A = proj₂ ⁻¹' (W₁ ∪ W₂) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_union, A, W₁, W₂, proj₂, Set.mem_setOf_eq,
          hinner_p, hinner_q]
        have hcond1 : c * x 0 + s * x i1 < 0 ↔ x i1 < t * x 0 := by
          dsimp only [t]
          constructor
          · intro h
            have h1 : s * x i1 < -(c * x 0) := by linarith
            have h2 := (lt_div_iff₀' hs_pos).mpr h1
            linarith [show -(c * x 0) / s = -(c / s) * x 0 by ring]
          · intro h
            have h1 := mul_lt_mul_of_pos_left h hs_pos
            have h2 : s * (-(c / s) * x 0) = -(c * x 0) := by field_simp [ne_of_gt hs_pos]
            linarith
        have hcond2 : 0 < c * x 0 + s * x i1 ↔ t * x 0 < x i1 := by
          dsimp only [t]
          constructor
          · intro h
            have h1 : -(c * x 0) < s * x i1 := by linarith
            have h2 := (div_lt_iff₀' hs_pos).mpr h1
            linarith [show -(c * x 0) / s = -(c / s) * x 0 by ring]
          · intro h
            have h1 := mul_lt_mul_of_pos_left h hs_pos
            have h2 : s * (-(c / s) * x 0) = -(c * x 0) := by field_simp [ne_of_gt hs_pos]
            linarith
        rw [hcond1, hcond2]
      -- Pushforward of product Gaussian to `(x 0, x i1)` is 2D standard Gaussian
      have hmap_proj₂ :
          (Measure.pi fun _ : Fin (d + 1) => gaussianReal 0 1).map proj₂ =
            (gaussianReal 0 1).prod (gaussianReal 0 1) := by
        let μAll := Measure.pi (fun _ : Fin (d + 1) => gaussianReal 0 1)
        let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
        have hmp0 : MeasurePreserving e0 μAll
            ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin d => gaussianReal 0 1)) :=
          measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => gaussianReal 0 1) 0
        let j0 : Fin d := ⟨0, by omega⟩
        have hmp_j0 : MeasurePreserving (Function.eval j0)
            (Measure.pi fun _ : Fin d => gaussianReal 0 1) (gaussianReal 0 1) :=
          MeasureTheory.measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) j0
        have hcomp : proj₂ = Prod.map id (Function.eval j0) ∘ e0 := by
          ext x <;> simp [proj₂, e0, j0, i1, Fin.tail]
        rw [hcomp, ← Measure.map_map (measurable_id.prodMap (measurable_pi_apply j0)) e0.measurable,
          hmp0.map_eq, ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply j0),
          Measure.map_id, hmp_j0.map_eq]
      -- Symmetry `(u, v) ↦ (-u, -v)` shows `W₂` has the same measure as `W₁`
      have hW₂_eq : ((gaussianReal 0 1).prod (gaussianReal 0 1)) W₂ =
          ((gaussianReal 0 1).prod (gaussianReal 0 1)) W₁ := by
        let neg₂ : ℝ × ℝ → ℝ × ℝ := Prod.map Neg.neg Neg.neg
        have hneg_g : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
          simpa using (gaussianReal_map_neg (μ := 0) (v := 1))
        have hneg_prod : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map neg₂ =
            (gaussianReal 0 1).prod (gaussianReal 0 1) := by
          dsimp only [neg₂]
          rw [← Measure.map_prod_map _ _ measurable_neg measurable_neg, hneg_g]
        have hpre_W₁ : neg₂ ⁻¹' W₁ = W₂ := by
          ext ⟨u, v⟩
          simp only [Set.mem_preimage, neg₂, Prod.map_apply, W₁, W₂, Set.mem_setOf_eq]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
          · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
        rw [← hpre_W₁, ← Measure.map_apply (measurable_neg.prodMap measurable_neg) hW₁_meas,
          hneg_prod]
      set θ : ℝ := Real.pi / 2 + Real.arctan t
      have hθ_pos : 0 < θ := by
        dsimp only [θ]
        linarith [Real.neg_pi_div_two_lt_arctan t]
      have hθ_lt_pi : θ < Real.pi := by
        dsimp only [θ]
        linarith [Real.arctan_lt_pi_div_two t]
      have hγA : γ A = ENNReal.ofReal (θ / Real.pi) := by
        dsimp only [γ]
        rw [stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_apply hΦ_meas hA_meas, hpre_eq,
          ← Measure.map_apply hproj₂_meas (hW₁_meas.union hW₂_meas), hmap_proj₂,
          measure_union hW_disj hW₂_meas, hW₂_eq, gaussian2D_wedge_measure t]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        dsimp only [θ]
        ring
      have hcos_θ : Real.cos θ = c := by
        have hθ_sub : θ = Real.pi / 2 - Real.arctan (c / s) := by
          dsimp only [θ, t]
          rw [Real.arctan_neg]
          ring
        rw [hθ_sub, Real.cos_pi_div_two_sub, Real.sin_arctan]
        have hdenom : Real.sqrt (1 + (c / s) ^ 2) = 1 / s := by
          have h1 : 1 + (c / s) ^ 2 = (1 / s) ^ 2 := by
            have hs_ne : s ≠ 0 := ne_of_gt hs_pos
            field_simp [hs_ne]
            linarith [hs_sq]
          rw [h1, Real.sqrt_sq (by positivity)]
        rw [hdenom]
        field_simp [ne_of_gt hs_pos]
      have h1mc_le : 1 - c ≤ θ := by
        rw [← hcos_θ]
        have hhalf : 1 - Real.cos θ = 2 * (Real.sin (θ / 2)) ^ 2 := by
          have hcos2 := Real.cos_two_mul (θ / 2)
          rw [show 2 * (θ / 2) = θ by ring] at hcos2
          have hsin_sq := Real.sin_sq_add_cos_sq (θ / 2)
          nlinarith
        have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        have hsin_le1 : Real.sin (θ / 2) ≤ 1 := Real.sin_le_one _
        have hsin_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith)
        have hsq_le : (Real.sin (θ / 2)) ^ 2 ≤ θ / 2 := by nlinarith
        linarith
      have hnorm_sq : ‖p - q‖ ^ 2 = 2 * (1 - c) := by
        rw [norm_sub_sq_real, hp, hq]
        dsimp only [c]; ring
      have hrealA : γ.real A = θ / Real.pi := by
        simp [Measure.real, hγA, ENNReal.toReal_ofReal (by positivity : 0 ≤ θ / Real.pi)]
      rw [hrealA, hnorm_sq]
      have h1 : 2 * (1 - c) / (2 * Real.pi) = (1 - c) / Real.pi := by ring
      rw [h1]
      exact div_le_div_of_nonneg_right h1mc_le (le_of_lt Real.pi_pos)

/-! ## Section 3: Single-Step Balanced Great-Sphere Separator -/

/-- Heavy-point cardinality bound: any vertex set `K` whose degree-weighted reciprocal sum
is at most `L` has size `|K| ≤ L^(1/d) * (∑ v, (deg Γ v + 1))^(1/d) * n^(1 - 2/d)` for
all `d ≥ 2`. -/
private theorem heavyPoint_card_bound {d n : ℕ} (hd : 2 ≤ d)
    (Γ : SimpleGraph (Fin n)) (K : Finset (Fin n)) {L : ℝ} (hL : 0 ≤ L)
    (hK_ply : (∑ v ∈ K, 1 / ((deg Γ v : ℝ) + 1)) ≤ L) :
    (K.card : ℝ) ≤
      L ^ ((1 : ℝ) / (d : ℝ)) *
        (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / (d : ℝ)) *
        (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set D_sum : ℝ := ∑ v : Fin n, ((deg Γ v : ℝ) + 1)
  have hD_nn : 0 ≤ D_sum := Finset.sum_nonneg (fun v _ => by positivity)
  by_cases hK0 : K.card = 0
  · rw [hK0, Nat.cast_zero]
    positivity
  · have hK_pos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hK0)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq K
      (fun v : Fin n => 1 / Real.sqrt ((deg Γ v : ℝ) + 1))
      (fun v : Fin n => Real.sqrt ((deg Γ v : ℝ) + 1))
    have hlhs : ∑ v ∈ K, (1 / Real.sqrt ((deg Γ v : ℝ) + 1)) * Real.sqrt ((deg Γ v : ℝ) + 1) =
        (K.card : ℝ) := by
      calc
        ∑ v ∈ K, (1 / Real.sqrt ((deg Γ v : ℝ) + 1)) * Real.sqrt ((deg Γ v : ℝ) + 1)
            = ∑ _v ∈ K, (1 : ℝ) := by
              apply Finset.sum_congr rfl
              intro v _
              have hsq : Real.sqrt ((deg Γ v : ℝ) + 1) ≠ 0 :=
                ne_of_gt (Real.sqrt_pos.mpr (by positivity))
              field_simp [hsq]
        _ = (K.card : ℝ) := by simp
    have hrhs1 : ∑ v ∈ K, (1 / Real.sqrt ((deg Γ v : ℝ) + 1)) ^ 2 ≤ L := by
      have heq : ∑ v ∈ K, (1 / Real.sqrt ((deg Γ v : ℝ) + 1)) ^ 2 =
          ∑ v ∈ K, 1 / ((deg Γ v : ℝ) + 1) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      rw [heq]
      exact hK_ply
    have hrhs2 : ∑ v ∈ K, (Real.sqrt ((deg Γ v : ℝ) + 1)) ^ 2 ≤ D_sum := by
      have heq : ∑ v ∈ K, (Real.sqrt ((deg Γ v : ℝ) + 1)) ^ 2 =
          ∑ v ∈ K, ((deg Γ v : ℝ) + 1) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [Real.sq_sqrt (by positivity)]
      rw [heq]
      exact Finset.sum_le_univ_sum_of_nonneg (fun v => by positivity)
    rw [hlhs] at hcs
    have hK_sq : (K.card : ℝ) ^ 2 ≤ L * D_sum := by
      have h1 := mul_le_mul hrhs1 hrhs2
        (Finset.sum_nonneg (fun v _ => sq_nonneg _)) hL
      exact hcs.trans h1
    have hK_le_n : (K.card : ℝ) ≤ (n : ℝ) := by
      have h1 : K.card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ K
      exact_mod_cast h1
    have hp1 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
    have hp2 : (0 : ℝ) ≤ 1 - 2 / (d : ℝ) := by
      rw [sub_nonneg, div_le_one hd_pos]
      exact hd_ge2
    have hpow1 : (K.card : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤
        L ^ ((1 : ℝ) / (d : ℝ)) * D_sum ^ ((1 : ℝ) / (d : ℝ)) := by
      have h1 := Real.rpow_le_rpow (sq_nonneg _) hK_sq hp1
      rw [Real.mul_rpow hL hD_nn, ← Real.rpow_natCast (K.card : ℝ) 2,
        ← Real.rpow_mul (le_of_lt hK_pos)] at h1
      rw [show ((2 : ℕ) : ℝ) * (1 / (d : ℝ)) = 2 / (d : ℝ) by norm_num; ring] at h1
      exact h1
    have hpow2 : (K.card : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) ≤ (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) :=
      Real.rpow_le_rpow (le_of_lt hK_pos) hK_le_n hp2
    have hprod := mul_le_mul hpow1 hpow2 (Real.rpow_nonneg (le_of_lt hK_pos) _) (by positivity)
    rw [← Real.rpow_add hK_pos, show (2 : ℝ) / (d : ℝ) + (1 - (2 : ℝ) / (d : ℝ)) = 1 by ring,
      Real.rpow_one] at hprod
    exact hprod

/-- Weighted Möbius centering for arbitrary (possibly non-injective) finite point families
`a : Fin n → S^d` whenever every point on `S^d` carries strictly less than `1/2` of the
total `μ`-mass. -/
private theorem exists_mobius_centered_weighted {d n : ℕ}
    {a : Fin n → EuclideanSpace ℝ (Fin (d + 1))} (ha : ∀ v, ‖a v‖ = 1)
    (μ : ProbMeasure n)
    (hnoHeavy : ∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
      (∑ v ∈ Finset.univ.filter (fun v => a v = q), μ v) < 1 / 2) :
    ∃ x : EuclideanSpace ℝ (Fin (d + 1)),
      ‖x‖ < 1 ∧ ∑ v : Fin n, μ v • mobiusMap x (a v) = 0 := by
  classical
  let Pts : Finset (EuclideanSpace ℝ (Fin (d + 1))) := Finset.univ.image a
  let m : ℕ := Pts.card
  have hm_pos : 0 < m := by
    have hne : Pts.Nonempty :=
      ⟨a ⟨0, μ.pos_n⟩, Finset.mem_image_of_mem a (Finset.mem_univ _)⟩
    exact Finset.card_pos.mpr hne
  let e : Fin m ≃ {q // q ∈ Pts} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Pts)).symm
  let p : Fin m → EuclideanSpace ℝ (Fin (d + 1)) := fun i => (e i).1
  have hp : ∀ i : Fin m, ‖p i‖ = 1 := by
    intro i
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (e i).2
    dsimp only [p]
    rw [← hv]
    exact ha v
  have hinj : Function.Injective p := by
    intro i j hij
    exact e.injective (Subtype.ext hij)
  let νVal : Fin m → ℝ := fun i => ∑ v ∈ Finset.univ.filter (fun v => a v = p i), μ v
  have hν_pos : ∀ i : Fin m, 0 < νVal i := by
    intro i
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (e i).2
    have hmem : v ∈ Finset.univ.filter (fun u => a u = p i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    exact Finset.sum_pos (fun u _ => μ.pos u) ⟨v, hmem⟩
  have hν_sum : ∑ i : Fin m, νVal i = 1 := by
    have hbij : ∑ i : Fin m, νVal i =
        ∑ q ∈ Pts, ∑ v ∈ Finset.univ.filter (fun v => a v = q), μ v := by
      calc
        ∑ i : Fin m, νVal i
            = ∑ q : {q // q ∈ Pts}, ∑ v ∈ Finset.univ.filter (fun v => a v = q.1), μ v :=
              Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = ∑ q ∈ Pts, ∑ v ∈ Finset.univ.filter (fun v => a v = q), μ v :=
              Finset.sum_coe_sort Pts (fun q => ∑ v ∈ Finset.univ.filter (fun v => a v = q), μ v)
    rw [hbij, Finset.sum_fiberwise_of_maps_to
      (fun v _ => Finset.mem_image_of_mem a (Finset.mem_univ v))]
    exact μ.sum_eq_one
  let ν : ProbMeasure m := ⟨νVal, hν_pos, hν_sum⟩
  have hν_lt : ∀ i : Fin m, ν i < 1 / 2 := fun i => hnoHeavy (p i) (hp i)
  obtain ⟨x, hx, hcenter⟩ := exists_mobius_centered hp hinj ν hν_lt
  refine ⟨x, hx, ?_⟩
  have hrew : ∑ v : Fin n, μ v • mobiusMap x (a v) = ∑ i : Fin m, ν i • mobiusMap x (p i) := by
    have h1 : ∑ v : Fin n, μ v • mobiusMap x (a v) =
        ∑ q ∈ Pts, ∑ v ∈ Finset.univ.filter (fun v => a v = q), μ v • mobiusMap x (a v) :=
      (Finset.sum_fiberwise_of_maps_to
        (fun v _ => Finset.mem_image_of_mem a (Finset.mem_univ v)) _).symm
    rw [h1]
    have h2 : ∀ q ∈ Pts,
        (∑ v ∈ Finset.univ.filter (fun v => a v = q), μ v • mobiusMap x (a v)) =
          (∑ v ∈ Finset.univ.filter (fun v => a v = q), μ v) • mobiusMap x q := by
      intro q _
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro v hv
      rw [(Finset.mem_filter.mp hv).2]
    rw [Finset.sum_congr rfl h2]
    calc
      ∑ q ∈ Pts, (∑ v ∈ Finset.univ.filter (fun v => a v = q), μ v) • mobiusMap x q
          = ∑ q : {q // q ∈ Pts},
              (∑ v ∈ Finset.univ.filter (fun v => a v = q.1), μ v) • mobiusMap x q.1 :=
            (Finset.sum_coe_sort Pts _).symm
      _ = ∑ i : Fin m, ν i • mobiusMap x (p i) :=
            (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
  rw [hrew, hcenter]

/-- If `A` and `B` cover `Finset.univ \ Z` with no edges of `Γ` between them, then every
connected component of `Γ - Z` lies entirely in `A` or entirely in `B`. -/
private theorem compVerts_subset_left_or_right {n : ℕ}
    (Γ : SimpleGraph (Fin n)) (Z A B : Finset (Fin n))
    (hcov : ∀ v : Fin n, v ∉ Z → v ∈ A ∨ v ∈ B)
    (_hdisj : Disjoint A B)
    (hnoEdge : ∀ u ∈ A, ∀ v ∈ B, ¬ Γ.Adj u v)
    (c : (Γ.induce {v : Fin n | v ∉ Z}).ConnectedComponent) :
    compVerts Γ Z c ⊆ A ∨ compVerts Γ Z c ⊆ B := by
  classical
  let H := Γ.induce {v : Fin n | v ∉ Z}
  have hwalk : ∀ {x y : {v : Fin n // v ∉ Z}}, H.Walk x y →
      (x.1 ∈ A → y.1 ∈ A) ∧ (x.1 ∈ B → y.1 ∈ B) := by
    intro x y w
    induction w with
    | nil => exact ⟨id, id⟩
    | @cons u v z huv _ ih =>
      constructor
      · intro huA
        rcases hcov v.1 v.2 with hvA | hvB
        · exact ih.1 hvA
        · exact False.elim (hnoEdge u.1 huA v.1 hvB huv)
      · intro huB
        rcases hcov v.1 v.2 with hvA | hvB
        · exact False.elim (hnoEdge v.1 hvA u.1 huB huv.symm)
        · exact ih.2 hvB
  by_cases hne : (compVerts Γ Z c).Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    obtain ⟨hv₀Z, hc₀⟩ := (Finset.mem_filter.mp hv₀).2
    rcases hcov v₀ hv₀Z with hv₀A | hv₀B
    · left
      intro u hu
      obtain ⟨huZ, hcu⟩ := (Finset.mem_filter.mp hu).2
      have hreach : H.Reachable ⟨v₀, hv₀Z⟩ ⟨u, huZ⟩ :=
        SimpleGraph.ConnectedComponent.exact (hc₀.trans hcu.symm)
      exact hreach.elim (fun w => (hwalk w).1 hv₀A)
    · right
      intro u hu
      obtain ⟨huZ, hcu⟩ := (Finset.mem_filter.mp hu).2
      have hreach : H.Reachable ⟨v₀, hv₀Z⟩ ⟨u, huZ⟩ :=
        SimpleGraph.ConnectedComponent.exact (hc₀.trans hcu.symm)
      exact hreach.elim (fun w => (hwalk w).2 hv₀B)
  · left
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    exact Finset.empty_subset A

/-- **Single-step balanced great-sphere separator** for ALL `d ≥ 2`:
given a spherical cap representation `(a, ρ)` on `S^d` of a graph `Γ` with pointwise
degree-weighted fractional ply at most `L ≥ 0` and any probability measure `μ`, there
exists a `(13/14)`-component separator of size at most
`1024 * √d * L^(1/d) * (∑ v, (deg Γ v + 1))^(1/d) * n^(1 - 2/d)`. -/
theorem exists_greatSphere_separator {d n : ℕ} (hd : 2 ≤ d)
    (Γ : SimpleGraph (Fin n)) (μ : ProbMeasure n)
    {a : Fin n → EuclideanSpace ℝ (Fin (d + 1))} (ha : ∀ v, ‖a v‖ = 1)
    {ρ : Fin n → ℝ} (hρ0 : ∀ v, 0 < ρ v) (hρ2 : ∀ v, ρ v < 2)
    (hadj : ∀ u v : Fin n, Γ.Adj u v →
      ∃ q : EuclideanSpace ℝ (Fin (d + 1)),
        ‖q‖ = 1 ∧ ‖q - a u‖ ≤ ρ u ∧ ‖q - a v‖ ≤ ρ v)
    {L : ℝ} (hL : 0 ≤ L)
    (hply : ∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
      (∑ v ∈ Finset.univ.filter (fun v => ‖q - a v‖ < ρ v),
        1 / ((deg Γ v : ℝ) + 1)) ≤ L) :
    HasComponentSeparator Γ μ
      (1024 * Real.sqrt (d : ℝ) * L ^ ((1 : ℝ) / (d : ℝ)) *
        (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / (d : ℝ)) *
        (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)))
      (13 / 14) := by
  classical
  set D_sum : ℝ := ∑ v : Fin n, ((deg Γ v : ℝ) + 1)
  set S_bound : ℝ := Real.sqrt (d : ℝ) * L ^ ((1 : ℝ) / (d : ℝ)) *
    D_sum ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))
  have hd1 : 1 ≤ d := by omega
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd1)
  have hL_pos : 0 < L := by
    let v0 : Fin n := ⟨0, μ.pos_n⟩
    have hmem : v0 ∈ Finset.univ.filter (fun v => ‖a v0 - a v‖ < ρ v) := by
      simp [hρ0 v0]
    have hpos : (0 : ℝ) < ∑ v ∈ Finset.univ.filter (fun v => ‖a v0 - a v‖ < ρ v),
        1 / ((deg Γ v : ℝ) + 1) :=
      Finset.sum_pos (fun v _ => by positivity) ⟨v0, hmem⟩
    exact lt_of_lt_of_le hpos (hply (a v0) (ha v0))
  have hD_pos : 0 < D_sum :=
    Finset.sum_pos (fun v _ => by positivity) ⟨⟨0, μ.pos_n⟩, Finset.mem_univ _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast μ.pos_n
  have hS_pos : 0 < S_bound := by
    dsimp only [S_bound]
    have h1 : 0 < Real.sqrt (d : ℝ) := by linarith
    have h2 : 0 < L ^ ((1 : ℝ) / (d : ℝ)) := Real.rpow_pos_of_pos hL_pos _
    have h3 : 0 < D_sum ^ ((1 : ℝ) / (d : ℝ)) := Real.rpow_pos_of_pos hD_pos _
    have h4 : 0 < (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) := Real.rpow_pos_of_pos hn_pos _
    positivity
  by_cases hheavy : ∃ q₀ : EuclideanSpace ℝ (Fin (d + 1)),
      ‖q₀‖ = 1 ∧ 1 / 2 ≤ ∑ v ∈ Finset.univ.filter (fun v => a v = q₀), μ v
  · obtain ⟨q₀, hq₀, hmass⟩ := hheavy
    let K : Finset (Fin n) := Finset.univ.filter (fun v => a v = q₀)
    have hK_sub : K ⊆ Finset.univ.filter (fun v => ‖q₀ - a v‖ < ρ v) := by
      intro v hv
      have hav : a v = q₀ := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, by rw [hav, sub_self, norm_zero]; exact hρ0 v⟩
    have hK_ply : (∑ v ∈ K, 1 / ((deg Γ v : ℝ) + 1)) ≤ L := by
      calc
        ∑ v ∈ K, 1 / ((deg Γ v : ℝ) + 1)
            ≤ ∑ v ∈ Finset.univ.filter (fun v => ‖q₀ - a v‖ < ρ v),
                1 / ((deg Γ v : ℝ) + 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg hK_sub (fun v _ _ => by positivity)
        _ ≤ L := hply q₀ hq₀
    have hK_card := heavyPoint_card_bound hd Γ K hL hK_ply
    refine ⟨K, ?_, ?_⟩
    · have h1 : L ^ ((1 : ℝ) / (d : ℝ)) * D_sum ^ ((1 : ℝ) / (d : ℝ)) *
          (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) ≤ S_bound := by
        dsimp only [S_bound]
        have hnn : 0 ≤ L ^ ((1 : ℝ) / (d : ℝ)) * D_sum ^ ((1 : ℝ) / (d : ℝ)) *
            (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) := by positivity
        nlinarith
      have h2 : S_bound ≤ 1024 * S_bound := by linarith
      have heq : 1024 * Real.sqrt (d : ℝ) * L ^ ((1 : ℝ) / (d : ℝ)) *
          D_sum ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) = 1024 * S_bound := by
        dsimp only [S_bound]; ring
      rw [heq]
      exact hK_card.trans (h1.trans h2)
    · intro c
      have hsub_compl : compVerts Γ K c ⊆ Kᶜ := by
        intro v hv
        exact Finset.mem_compl.mpr (Finset.mem_filter.mp hv).2.1
      have hle_compl : μ.measure (compVerts Γ K c) ≤ μ.measure Kᶜ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_compl (fun v _ _ => le_of_lt (μ.pos v))
      rw [μ.measure_compl K] at hle_compl
      have hK_meas : 1 / 2 ≤ μ.measure K := hmass
      linarith
  · push Not at hheavy
    obtain ⟨x, hx_lt1, hcenter⟩ := exists_mobius_centered_weighted ha μ hheavy
    let p : Fin n → EuclideanSpace ℝ (Fin (d + 1)) := fun v => mobiusMap x (a v)
    have hp_norm : ∀ v : Fin n, ‖p v‖ = 1 := fun v => mobiusMap_norm_eq_one hx_lt1 (ha v)
    have hcap_ex : ∀ v : Fin n,
        ∃ (a' : EuclideanSpace ℝ (Fin (d + 1))) (ρ' : ℝ),
          ‖a'‖ = 1 ∧ 0 < ρ' ∧ ρ' < 2 ∧
          (∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
            (‖q - a v‖ < ρ v ↔ ‖mobiusMap x q - a'‖ < ρ')) ∧
          (∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
            (‖q - a v‖ ≤ ρ v ↔ ‖mobiusMap x q - a'‖ ≤ ρ')) := by
      intro v
      obtain ⟨a', ρ', ha', hρ'0, hρ'2, hlt, hle, _⟩ :=
        mobiusMap_cap_iff hx_lt1 (ha v) (hρ0 v) (hρ2 v)
      exact ⟨a', ρ', ha', hρ'0, hρ'2, hlt, hle⟩
    let a' : Fin n → EuclideanSpace ℝ (Fin (d + 1)) := fun v => Classical.choose (hcap_ex v)
    let ρ' : Fin n → ℝ := fun v => Classical.choose (Classical.choose_spec (hcap_ex v))
    have hcap' : ∀ v : Fin n,
        ‖a' v‖ = 1 ∧ 0 < ρ' v ∧ ρ' v < 2 ∧
        (∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
          (‖q - a v‖ < ρ v ↔ ‖mobiusMap x q - a' v‖ < ρ' v)) ∧
        (∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
          (‖q - a v‖ ≤ ρ v ↔ ‖mobiusMap x q - a' v‖ ≤ ρ' v)) :=
      fun v => Classical.choose_spec (Classical.choose_spec (hcap_ex v))
    have hp_in_cap : ∀ v : Fin n, ‖p v - a' v‖ < ρ' v := fun v =>
      ((hcap' v).2.2.2.1 (a v) (ha v)).mp (by simp [hρ0 v])
    have hply' : ∀ q' : EuclideanSpace ℝ (Fin (d + 1)), ‖q'‖ = 1 →
        (∑ v ∈ Finset.univ.filter (fun v => ‖q' - a' v‖ < ρ' v),
          1 / ((deg Γ v : ℝ) + 1)) ≤ L := by
      intro q' hq'
      have hnegx : ‖-x‖ < 1 := by rwa [norm_neg]
      let q : EuclideanSpace ℝ (Fin (d + 1)) := mobiusMap (-x) q'
      have hq_norm : ‖q‖ = 1 := mobiusMap_norm_eq_one hnegx hq'
      have hmob_q : mobiusMap x q = q' := by
        have h := mobiusMap_involutive hnegx hq'
        rwa [neg_neg] at h
      have hfilt : Finset.univ.filter (fun v => ‖q' - a' v‖ < ρ' v) =
          Finset.univ.filter (fun v => ‖q - a v‖ < ρ v) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hmob_q]
        exact ((hcap' v).2.2.2.1 q hq_norm).symm
      rw [hfilt]
      exact hply q hq_norm
    have hsum_ρ' : ∑ v : Fin n, ρ' v ≤
        64 * L ^ ((1 : ℝ) / (d : ℝ)) * D_sum ^ ((1 : ℝ) / (d : ℝ)) *
          (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) :=
      threeTerm_holder_capRadii hd Γ (fun v => (hcap' v).1) (fun v => (hcap' v).2.1)
        (fun v => le_of_lt (hcap' v).2.2.1) hL hply'
    -- Random Gaussian great-sphere probability space
    let γ : Measure (EuclideanSpace ℝ (Fin (d + 1))) :=
      stdGaussian (EuclideanSpace ℝ (Fin (d + 1)))
    let E_cut : Fin n → Set (EuclideanSpace ℝ (Fin (d + 1))) :=
      fun v => {g | |⟪g, p v⟫| ≤ 2 * ρ' v * ‖g‖}
    have hE_cut_meas : ∀ v : Fin n, MeasurableSet (E_cut v) := fun v =>
      measurableSet_le ((continuous_id.inner continuous_const).abs).measurable
        (continuous_const.mul continuous_norm).measurable
    let Zg : EuclideanSpace ℝ (Fin (d + 1)) → Finset (Fin n) :=
      fun g => Finset.univ.filter (fun v => |⟪g, p v⟫| ≤ 2 * ρ' v * ‖g‖)
    let Hp : EuclideanSpace ℝ (Fin (d + 1)) → Finset (Fin n) :=
      fun g => Finset.univ.filter (fun v => 0 < ⟪g, p v⟫)
    let Hm : EuclideanSpace ℝ (Fin (d + 1)) → Finset (Fin n) :=
      fun g => Finset.univ.filter (fun v => ⟪g, p v⟫ < 0)
    -- Bound expected separator size `∫⁻ g, |Z_g| ∂γ ≤ 256 * S_bound`
    set M_sep : ℝ := 256 * S_bound
    have hM_sep_pos : 0 < M_sep := by dsimp only [M_sep]; linarith
    have hcard_eq : ∀ g : EuclideanSpace ℝ (Fin (d + 1)),
        ((Zg g).card : ENNReal) = ∑ v : Fin n, (E_cut v).indicator (fun _ => (1 : ENNReal)) g := by
      intro g
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : |⟪g, p v⟫| ≤ 2 * ρ' v * ‖g‖
      · simp [E_cut, hv]
      · simp [E_cut, hv]
    have hint_Z : ∫⁻ g, ((Zg g).card : ENNReal) ∂γ ≤ ENNReal.ofReal M_sep := by
      simp_rw [hcard_eq]
      rw [lintegral_finsetSum _ (fun v _ => measurable_const.indicator (hE_cut_meas v))]
      have hterm : ∀ v : Fin n,
          ∫⁻ g, (E_cut v).indicator (fun _ => (1 : ENNReal)) g ∂γ ≤
            ENNReal.ofReal (4 * Real.sqrt (d : ℝ) * ρ' v) := by
        intro v
        rw [lintegral_indicator (hE_cut_meas v), setLIntegral_const, one_mul]
        have hcut := gaussian_hyperplane_cut_prob_le hd1 (hp_norm v) (le_of_lt (hcap' v).2.1)
        have hfin : γ (E_cut v) ≠ ⊤ := measure_ne_top γ (E_cut v)
        rw [← ENNReal.ofReal_toReal hfin]
        exact ENNReal.ofReal_le_ofReal hcut
      calc
        ∑ v : Fin n, ∫⁻ g, (E_cut v).indicator (fun _ => (1 : ENNReal)) g ∂γ
            ≤ ∑ v : Fin n, ENNReal.ofReal (4 * Real.sqrt (d : ℝ) * ρ' v) :=
              Finset.sum_le_sum (fun v _ => hterm v)
        _ = ENNReal.ofReal (∑ v : Fin n, 4 * Real.sqrt (d : ℝ) * ρ' v) :=
              (ENNReal.ofReal_sum_of_nonneg
                (fun v _ => mul_nonneg (by positivity) (le_of_lt (hcap' v).2.1))).symm
        _ = ENNReal.ofReal (4 * Real.sqrt (d : ℝ) * ∑ v : Fin n, ρ' v) := by
              rw [Finset.mul_sum]
        _ ≤ ENNReal.ofReal M_sep := by
              refine ENNReal.ofReal_le_ofReal ?_
              have h1 := mul_le_mul_of_nonneg_left hsum_ρ'
                (by positivity : 0 ≤ 4 * Real.sqrt (d : ℝ))
              dsimp only [M_sep, S_bound]
              linarith
    -- Markov bound: `γ {g | 4 * M_sep < |Z_g|} ≤ 1 / 4`
    set T_sep : ℝ := 4 * M_sep
    have hT_sep_pos : 0 < T_sep := by dsimp only [T_sep]; linarith
    let E_bigZ : Set (EuclideanSpace ℝ (Fin (d + 1))) := {g | T_sep < ((Zg g).card : ℝ)}
    have hcard_meas :
        Measurable (fun g : EuclideanSpace ℝ (Fin (d + 1)) => ((Zg g).card : ENNReal)) := by
      have heq : (fun g => ((Zg g).card : ENNReal)) =
          fun g => ∑ v : Fin n, (E_cut v).indicator (fun _ => (1 : ENNReal)) g := funext hcard_eq
      rw [heq]
      exact Finset.measurable_sum _ (fun v _ => measurable_const.indicator (hE_cut_meas v))
    have hbigZ_prob : γ.real E_bigZ ≤ 1 / 4 := by
      have hsub : E_bigZ ⊆ {g | ENNReal.ofReal T_sep ≤ ((Zg g).card : ENNReal)} := by
        intro g hg
        simp only [Set.mem_setOf_eq, E_bigZ] at hg ⊢
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hg)
      have hmarkov : ENNReal.ofReal T_sep *
          γ {g | ENNReal.ofReal T_sep ≤ ((Zg g).card : ENNReal)} ≤
            ∫⁻ g, ((Zg g).card : ENNReal) ∂γ :=
        mul_meas_ge_le_lintegral₀ hcard_meas.aemeasurable (ENNReal.ofReal T_sep)
      have h1 : ENNReal.ofReal T_sep * γ E_bigZ ≤ ENNReal.ofReal M_sep :=
        (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans hint_Z)
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hT_sep_pos),
        ENNReal.toReal_ofReal (le_of_lt hM_sep_pos)] at h2
      change T_sep * γ.real E_bigZ ≤ M_sep at h2
      dsimp only [T_sep] at h2
      nlinarith
    -- Reverse Markov lower bound on balance product `X g = μ(H^+_g) * μ(H^-_g)`
    let X : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun g => μ.measure (Hp g) * μ.measure (Hm g)
    have hX_nn : ∀ g, 0 ≤ X g := fun g =>
      mul_nonneg (Finset.sum_nonneg (fun v _ => le_of_lt (μ.pos v)))
        (Finset.sum_nonneg (fun v _ => le_of_lt (μ.pos v)))
    have hX_le_quarter : ∀ g, X g ≤ 1 / 4 := by
      intro g
      have hdisj : Disjoint (Hp g) (Hm g) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have h1 := (Finset.mem_filter.mp hv1).2
        have h2 := (Finset.mem_filter.mp hv2).2
        linarith
      have hsum_le1 : μ.measure (Hp g) + μ.measure (Hm g) ≤ 1 := by
        unfold ProbMeasure.measure
        rw [← Finset.sum_union hdisj]
        exact μ.measure_le_one (Hp g ∪ Hm g)
      have hsum_nn : 0 ≤ μ.measure (Hp g) + μ.measure (Hm g) :=
        add_nonneg (Finset.sum_nonneg (fun v _ => le_of_lt (μ.pos v)))
          (Finset.sum_nonneg (fun v _ => le_of_lt (μ.pos v)))
      dsimp only [X]
      nlinarith [sq_nonneg (μ.measure (Hp g) - μ.measure (Hm g)), hsum_nn]
    let E_diff : Fin n → Fin n → Set (EuclideanSpace ℝ (Fin (d + 1))) :=
      fun u v => {g | (0 < ⟪g, p u⟫ ∧ ⟪g, p v⟫ < 0) ∨ (⟪g, p u⟫ < 0 ∧ 0 < ⟪g, p v⟫)}
    have hE_diff_meas : ∀ u v : Fin n, MeasurableSet (E_diff u v) := by
      intro u v
      have hmu : Measurable (fun g : EuclideanSpace ℝ (Fin (d + 1)) => ⟪g, p u⟫) :=
        (continuous_id.inner continuous_const).measurable
      have hmv : Measurable (fun g : EuclideanSpace ℝ (Fin (d + 1)) => ⟪g, p v⟫) :=
        (continuous_id.inner continuous_const).measurable
      exact ((measurableSet_lt measurable_const hmu).inter
          (measurableSet_lt hmv measurable_const)).union
        ((measurableSet_lt hmu measurable_const).inter (measurableSet_lt measurable_const hmv))
    have h2X_eq : ∀ g : EuclideanSpace ℝ (Fin (d + 1)),
        2 * X g = ∑ u : Fin n, ∑ v : Fin n,
          (E_diff u v).indicator (fun _ => μ u * μ v) g := by
      intro g
      have hsplit : ∀ u v : Fin n,
          (E_diff u v).indicator (fun _ => μ u * μ v) g =
            (if 0 < ⟪g, p u⟫ ∧ ⟪g, p v⟫ < 0 then μ u * μ v else 0) +
              (if ⟪g, p u⟫ < 0 ∧ 0 < ⟪g, p v⟫ then μ u * μ v else 0) := by
        intro u v
        by_cases h1 : 0 < ⟪g, p u⟫ ∧ ⟪g, p v⟫ < 0
        · have h2 : ¬ (⟪g, p u⟫ < 0 ∧ 0 < ⟪g, p v⟫) := fun h => by linarith [h1.1, h.1]
          simp [E_diff, h1, h2]
        · by_cases h2 : ⟪g, p u⟫ < 0 ∧ 0 < ⟪g, p v⟫
          · simp [E_diff, h1, h2]
          · simp [E_diff, h1, h2]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hsum1 :
          ∑ u : Fin n, ∑ v : Fin n, (if 0 < ⟪g, p u⟫ ∧ ⟪g, p v⟫ < 0 then μ u * μ v else 0) =
          μ.measure (Hp g) * μ.measure (Hm g) := by
        unfold ProbMeasure.measure Hp Hm
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        by_cases hu : 0 < ⟪g, p u⟫
        · simp only [hu, true_and, if_true]
        · simp only [hu, false_and, if_false, Finset.sum_const_zero]
      have hsum2 :
          ∑ u : Fin n, ∑ v : Fin n, (if ⟪g, p u⟫ < 0 ∧ 0 < ⟪g, p v⟫ then μ u * μ v else 0) =
          μ.measure (Hm g) * μ.measure (Hp g) := by
        unfold ProbMeasure.measure Hp Hm
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        by_cases hu : ⟪g, p u⟫ < 0
        · simp only [hu, true_and, if_true]
        · simp only [hu, false_and, if_false, Finset.sum_const_zero]
      rw [hsum1, hsum2]
      dsimp only [X]; ring
    have hsum_dist_sq : ∑ u : Fin n, ∑ v : Fin n, μ u * μ v * ‖p u - p v‖ ^ 2 = 2 := by
      have hterm : ∀ u v : Fin n,
          μ u * μ v * ‖p u - p v‖ ^ 2 = 2 * (μ u * μ v) - 2 * ⟪μ u • p u, μ v • p v⟫ := by
        intro u v
        rw [norm_sub_sq_real, hp_norm u, hp_norm v, real_inner_smul_left, real_inner_smul_right]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      have h1 : ∑ u : Fin n, ∑ v : Fin n, 2 * (μ u * μ v) = 2 := by
        have h1a : ∑ u : Fin n, ∑ v : Fin n, 2 * (μ u * μ v) =
            2 * ∑ u : Fin n, μ u * ∑ v : Fin n, μ v := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.mul_sum, Finset.mul_sum]
        rw [h1a]
        simp_rw [μ.sum_eq_one, mul_one]
        rw [μ.sum_eq_one, mul_one]
      have h2 : ∑ u : Fin n, ∑ v : Fin n, 2 * ⟪μ u • p u, μ v • p v⟫ = 0 := by
        have h2a : ∑ u : Fin n, ∑ v : Fin n, 2 * ⟪μ u • p u, μ v • p v⟫ =
            2 * ⟪∑ u : Fin n, μ u • p u, ∑ v : Fin n, μ v • p v⟫ := by
          rw [sum_inner, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro u _
          rw [inner_sum, Finset.mul_sum]
        rw [h2a, hcenter, inner_zero_left, mul_zero]
      rw [h1, h2, sub_zero]
    have hint_2X_ge : ENNReal.ofReal (1 / Real.pi) ≤ ∫⁻ g, ENNReal.ofReal (2 * X g) ∂γ := by
      have heq_fn : ∀ g, ENNReal.ofReal (2 * X g) =
          ∑ u : Fin n, ∑ v : Fin n,
            (E_diff u v).indicator (fun _ => ENNReal.ofReal (μ u * μ v)) g := by
        intro g
        rw [h2X_eq g, ENNReal.ofReal_sum_of_nonneg]
        · apply Finset.sum_congr rfl; intro u _
          rw [ENNReal.ofReal_sum_of_nonneg]
          · apply Finset.sum_congr rfl; intro v _
            by_cases h : g ∈ E_diff u v <;> simp [h]
          · intro v _; by_cases h : g ∈ E_diff u v
            · simp [h, le_of_lt (mul_pos (μ.pos u) (μ.pos v))]
            · simp [h]
        · intro u _
          refine Finset.sum_nonneg (fun v _ => ?_)
          by_cases h : g ∈ E_diff u v
          · simp [h, le_of_lt (mul_pos (μ.pos u) (μ.pos v))]
          · simp [h]
      simp_rw [heq_fn]
      rw [lintegral_finsetSum _ (fun u _ =>
        Finset.measurable_sum _ (fun v _ => measurable_const.indicator (hE_diff_meas u v)))]
      have hinner_sum : ∀ u : Fin n,
          ∫⁻ g, (∑ v : Fin n, (E_diff u v).indicator (fun _ => ENNReal.ofReal (μ u * μ v)) g) ∂γ =
            ∑ v : Fin n, ENNReal.ofReal (μ u * μ v) * γ (E_diff u v) := by
        intro u
        rw [lintegral_finsetSum _ (fun v _ => measurable_const.indicator (hE_diff_meas u v))]
        apply Finset.sum_congr rfl; intro v _
        rw [lintegral_indicator (hE_diff_meas u v), setLIntegral_const]
      simp_rw [hinner_sum]
      have hterm_ge : ∀ u v : Fin n,
          ENNReal.ofReal (μ u * μ v * (‖p u - p v‖ ^ 2 / (2 * Real.pi))) ≤
            ENNReal.ofReal (μ u * μ v) * γ (E_diff u v) := by
        intro u v
        rw [ENNReal.ofReal_mul (le_of_lt (mul_pos (μ.pos u) (μ.pos v)))]
        refine mul_le_mul_right ?_ _
        have hprob := gaussian_hyperplane_sign_diff_prob hd1 (hp_norm u) (hp_norm v)
        have hfin : γ (E_diff u v) ≠ ⊤ := measure_ne_top γ (E_diff u v)
        rw [← ENNReal.ofReal_toReal hfin]
        exact ENNReal.ofReal_le_ofReal hprob
      calc
        ENNReal.ofReal (1 / Real.pi)
            = ENNReal.ofReal (∑ u : Fin n, ∑ v : Fin n,
                μ u * μ v * (‖p u - p v‖ ^ 2 / (2 * Real.pi))) := by
              congr 1
              have hrew : (∑ u : Fin n, ∑ v : Fin n,
                  μ u * μ v * (‖p u - p v‖ ^ 2 / (2 * Real.pi))) =
                (∑ u : Fin n, ∑ v : Fin n, μ u * μ v * ‖p u - p v‖ ^ 2) / (2 * Real.pi) := by
                rw [Finset.sum_div]
                apply Finset.sum_congr rfl; intro u _
                rw [Finset.sum_div]
                apply Finset.sum_congr rfl; intro v _
                ring
              rw [hrew, hsum_dist_sq]
              field_simp [ne_of_gt Real.pi_pos]
        _ = ∑ u : Fin n, ∑ v : Fin n,
              ENNReal.ofReal (μ u * μ v * (‖p u - p v‖ ^ 2 / (2 * Real.pi))) := by
              rw [ENNReal.ofReal_sum_of_nonneg]
              · apply Finset.sum_congr rfl; intro u _
                rw [ENNReal.ofReal_sum_of_nonneg]
                intro v _
                exact mul_nonneg (le_of_lt (mul_pos (μ.pos u) (μ.pos v))) (by positivity)
              · intro u _
                exact Finset.sum_nonneg (fun v _ =>
                  mul_nonneg (le_of_lt (mul_pos (μ.pos u) (μ.pos v))) (by positivity))
        _ ≤ ∑ u : Fin n, ∑ v : Fin n, ENNReal.ofReal (μ u * μ v) * γ (E_diff u v) :=
              Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => hterm_ge u v))
    let E_bal : Set (EuclideanSpace ℝ (Fin (d + 1))) := {g | 1 / 14 ≤ X g}
    have hX_meas :
        Measurable (fun g : EuclideanSpace ℝ (Fin (d + 1)) => ENNReal.ofReal (2 * X g)) := by
      have heq : (fun g => ENNReal.ofReal (2 * X g)) =
          fun g => ∑ u : Fin n, ∑ v : Fin n,
            (E_diff u v).indicator (fun _ => ENNReal.ofReal (μ u * μ v)) g := by
        funext g
        rw [h2X_eq g, ENNReal.ofReal_sum_of_nonneg]
        · apply Finset.sum_congr rfl; intro u _
          rw [ENNReal.ofReal_sum_of_nonneg]
          · apply Finset.sum_congr rfl; intro v _
            by_cases h : g ∈ E_diff u v <;> simp [h]
          · intro v _; by_cases h : g ∈ E_diff u v
            · simp [h, le_of_lt (mul_pos (μ.pos u) (μ.pos v))]
            · simp [h]
        · intro u _
          refine Finset.sum_nonneg (fun v _ => ?_)
          by_cases h : g ∈ E_diff u v
          · simp [h, le_of_lt (mul_pos (μ.pos u) (μ.pos v))]
          · simp [h]
      rw [heq]
      exact Finset.measurable_sum _ (fun u _ =>
        Finset.measurable_sum _ (fun v _ => measurable_const.indicator (hE_diff_meas u v)))
    have hE_bal_meas : MeasurableSet E_bal := by
      have hset : E_bal = {g | ENNReal.ofReal (1 / 7) ≤ ENNReal.ofReal (2 * X g)} := by
        ext g
        simp only [E_bal, Set.mem_setOf_eq]
        rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (hX_nn g))]
        constructor <;> intro h <;> linarith
      rw [hset]
      exact measurableSet_le measurable_const hX_meas
    have hbal_prob : 1 / 4 < γ.real E_bal := by
      have hpt : ∀ g, ENNReal.ofReal (2 * X g) ≤
          ENNReal.ofReal (1 / 7) + E_bal.indicator (fun _ => ENNReal.ofReal (5 / 14)) g := by
        intro g
        by_cases hg : g ∈ E_bal
        · rw [Set.indicator_of_mem hg, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by linarith [hX_le_quarter g])
        · rw [Set.indicator_of_notMem hg, add_zero]
          have hlt : X g < 1 / 14 := lt_of_not_ge hg
          exact ENNReal.ofReal_le_ofReal (by linarith)
      have hint_ub : ∫⁻ g, ENNReal.ofReal (2 * X g) ∂γ ≤
          ENNReal.ofReal (1 / 7) + ENNReal.ofReal (5 / 14) * γ E_bal := by
        calc
          ∫⁻ g, ENNReal.ofReal (2 * X g) ∂γ
              ≤ ∫⁻ g, (ENNReal.ofReal (1 / 7) +
                  E_bal.indicator (fun _ => ENNReal.ofReal (5 / 14)) g) ∂γ :=
                lintegral_mono hpt
          _ = ENNReal.ofReal (1 / 7) + ENNReal.ofReal (5 / 14) * γ E_bal := by
                rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                  lintegral_indicator hE_bal_meas, setLIntegral_const]
      have hcomb : ENNReal.ofReal (1 / Real.pi) ≤
          ENNReal.ofReal (1 / 7) + ENNReal.ofReal (5 / 14) * γ E_bal :=
        hint_2X_ge.trans hint_ub
      have hrhs_ne_top : ENNReal.ofReal (1 / 7) + ENNReal.ofReal (5 / 14) * γ E_bal ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top γ E_bal)⟩
      have hreal := ENNReal.toReal_mono hrhs_ne_top hcomb
      rw [ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_add ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top γ E_bal)),
        ENNReal.toReal_ofReal (by norm_num),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hreal
      change 1 / Real.pi ≤ 1 / 7 + (5 / 14) * γ.real E_bal at hreal
      have hpi : (1 : ℝ) / Real.pi > 1 / 3.15 :=
        one_div_lt_one_div_of_lt Real.pi_pos Real.pi_lt_d2
      linarith
    -- Pick a good Gaussian vector `g ∈ E_bal \ E_bigZ`
    have hex_g : ∃ g : EuclideanSpace ℝ (Fin (d + 1)), g ∈ E_bal ∧ g ∉ E_bigZ := by
      by_contra hall
      push Not at hall
      have hsub : E_bal ⊆ E_bigZ := fun g hg => hall g hg
      have hle : γ.real E_bal ≤ γ.real E_bigZ :=
        ENNReal.toReal_mono (measure_ne_top γ E_bigZ) (measure_mono hsub)
      linarith
    obtain ⟨g, hg_bal, hg_smallZ⟩ := hex_g
    have hZ_card : ((Zg g).card : ℝ) ≤
        1024 * Real.sqrt (d : ℝ) * L ^ ((1 : ℝ) / (d : ℝ)) *
          D_sum ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) := by
      have h1 : ((Zg g).card : ℝ) ≤ T_sep := le_of_not_gt hg_smallZ
      have heq : T_sep = 1024 * Real.sqrt (d : ℝ) * L ^ ((1 : ℝ) / (d : ℝ)) *
          D_sum ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) := by
        dsimp only [T_sep, M_sep, S_bound]; ring
      linarith
    -- Verify `Zg g` separates `Hp g \ Zg g` from `Hm g \ Zg g`
    let Ag : Finset (Fin n) := Hp g \ Zg g
    let Bg : Finset (Fin n) := Hm g \ Zg g
    have hcov : ∀ v : Fin n, v ∉ Zg g → v ∈ Ag ∨ v ∈ Bg := by
      intro v hvZ
      have hgt : 2 * ρ' v * ‖g‖ < |⟪g, p v⟫| := by
        simpa [Zg] using hvZ
      have hne : ⟪g, p v⟫ ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hgt
        have hnn : 0 ≤ 2 * ρ' v * ‖g‖ :=
          mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (hcap' v).2.1)) (norm_nonneg g)
        linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩, hvZ⟩)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hgt'⟩, hvZ⟩)
    have hdisj_AB : Disjoint Ag Bg := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      have h1 : 0 < ⟪g, p v⟫ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hvA).1).2
      have h2 : ⟪g, p v⟫ < 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hvB).1).2
      linarith
    have hnoEdge : ∀ u ∈ Ag, ∀ v ∈ Bg, ¬ Γ.Adj u v := by
      intro u huA v hvB huv
      obtain ⟨q, hq_norm, hqu, hqv⟩ := hadj u v huv
      let q' : EuclideanSpace ℝ (Fin (d + 1)) := mobiusMap x q
      have hq'u : ‖q' - a' u‖ ≤ ρ' u := ((hcap' u).2.2.2.2 q hq_norm).mp hqu
      have hq'v : ‖q' - a' v‖ ≤ ρ' v := ((hcap' v).2.2.2.2 q hq_norm).mp hqv
      have hpu_q' : ‖p u - q'‖ ≤ 2 * ρ' u := by
        calc
          ‖p u - q'‖ = ‖(p u - a' u) - (q' - a' u)‖ := by congr 1; abel
          _ ≤ ‖p u - a' u‖ + ‖q' - a' u‖ := norm_sub_le _ _
          _ ≤ 2 * ρ' u := by linarith [hp_in_cap u]
      have hpv_q' : ‖q' - p v‖ ≤ 2 * ρ' v := by
        calc
          ‖q' - p v‖ = ‖(q' - a' v) - (p v - a' v)‖ := by congr 1; abel
          _ ≤ ‖q' - a' v‖ + ‖p v - a' v‖ := norm_sub_le _ _
          _ ≤ 2 * ρ' v := by linarith [hp_in_cap v]
      have hu_pos : 0 < ⟪g, p u⟫ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp huA).1).2
      have hu_notZ : 2 * ρ' u * ‖g‖ < |⟪g, p u⟫| := by
        simpa [Zg] using (Finset.mem_sdiff.mp huA).2
      rw [abs_of_pos hu_pos] at hu_notZ
      have hv_neg : ⟪g, p v⟫ < 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hvB).1).2
      have hv_notZ : 2 * ρ' v * ‖g‖ < |⟪g, p v⟫| := by
        simpa [Zg] using (Finset.mem_sdiff.mp hvB).2
      rw [abs_of_neg hv_neg] at hv_notZ
      have hdiff_u : ⟪g, p u⟫ - ⟪g, q'⟫ ≤ 2 * ρ' u * ‖g‖ := by
        calc
          ⟪g, p u⟫ - ⟪g, q'⟫ = ⟪g, p u - q'⟫ := (inner_sub_right g (p u) q').symm
          _ ≤ ‖g‖ * ‖p u - q'‖ := real_inner_le_norm g (p u - q')
          _ ≤ ‖g‖ * (2 * ρ' u) := mul_le_mul_of_nonneg_left hpu_q' (norm_nonneg g)
          _ = 2 * ρ' u * ‖g‖ := by ring
      have hdiff_v : ⟪g, q'⟫ - ⟪g, p v⟫ ≤ 2 * ρ' v * ‖g‖ := by
        calc
          ⟪g, q'⟫ - ⟪g, p v⟫ = ⟪g, q' - p v⟫ := (inner_sub_right g q' (p v)).symm
          _ ≤ ‖g‖ * ‖q' - p v‖ := real_inner_le_norm g (q' - p v)
          _ ≤ ‖g‖ * (2 * ρ' v) := mul_le_mul_of_nonneg_left hpv_q' (norm_nonneg g)
          _ = 2 * ρ' v * ‖g‖ := by ring
      linarith
    -- Balance bound: both `μ(Hp g)` and `μ(Hm g)` are at most `13 / 14`
    have hHp_le : μ.measure (Hp g) ≤ 13 / 14 := by
      have hprod : 1 / 14 ≤ μ.measure (Hp g) * μ.measure (Hm g) := hg_bal
      have hHp1 : μ.measure (Hp g) ≤ 1 := μ.measure_le_one (Hp g)
      have hHm_nn : 0 ≤ μ.measure (Hm g) :=
        Finset.sum_nonneg (fun v _ => le_of_lt (μ.pos v))
      have hHm_ge : 1 / 14 ≤ μ.measure (Hm g) := by nlinarith
      have hdisj : Disjoint (Hp g) (Hm g) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        linarith [(Finset.mem_filter.mp hv1).2, (Finset.mem_filter.mp hv2).2]
      have hsum1 : μ.measure (Hp g) + μ.measure (Hm g) ≤ 1 := by
        unfold ProbMeasure.measure
        rw [← Finset.sum_union hdisj]
        exact μ.measure_le_one (Hp g ∪ Hm g)
      linarith
    have hHm_le : μ.measure (Hm g) ≤ 13 / 14 := by
      have hprod : 1 / 14 ≤ μ.measure (Hp g) * μ.measure (Hm g) := hg_bal
      have hHm1 : μ.measure (Hm g) ≤ 1 := μ.measure_le_one (Hm g)
      have hHp_nn : 0 ≤ μ.measure (Hp g) :=
        Finset.sum_nonneg (fun v _ => le_of_lt (μ.pos v))
      have hHp_ge : 1 / 14 ≤ μ.measure (Hp g) := by nlinarith
      have hdisj : Disjoint (Hp g) (Hm g) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        linarith [(Finset.mem_filter.mp hv1).2, (Finset.mem_filter.mp hv2).2]
      have hsum1 : μ.measure (Hp g) + μ.measure (Hm g) ≤ 1 := by
        unfold ProbMeasure.measure
        rw [← Finset.sum_union hdisj]
        exact μ.measure_le_one (Hp g ∪ Hm g)
      linarith
    refine ⟨Zg g, hZ_card, fun c => ?_⟩
    rcases compVerts_subset_left_or_right Γ (Zg g) Ag Bg hcov hdisj_AB hnoEdge c with hsubA | hsubB
    · have hsubHp : compVerts Γ (Zg g) c ⊆ Hp g := hsubA.trans Finset.sdiff_subset
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsubHp
        (fun v _ _ => le_of_lt (μ.pos v))).trans hHp_le
    · have hsubHm : compVerts Γ (Zg g) c ⊆ Hm g := hsubB.trans Finset.sdiff_subset
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsubHm
        (fun v _ _ => le_of_lt (μ.pos v))).trans hHm_le

/-! ## Section 4: Iterated `2/3`-Component Separator and Ball-Graph Specialization -/

/-- Monotonicity of connected components under adding separator vertices: if `Z₁ ⊆ Z₂`,
every connected component of `Γ - Z₂` is contained in a connected component of `Γ - Z₁`. -/
private theorem compVerts_subset_of_subset {n : ℕ} (Γ : SimpleGraph (Fin n))
    {Z₁ Z₂ : Finset (Fin n)} (hsub : Z₁ ⊆ Z₂)
    (c₂ : (Γ.induce {v : Fin n | v ∉ Z₂}).ConnectedComponent) :
    ∃ c₁ : (Γ.induce {v : Fin n | v ∉ Z₁}).ConnectedComponent,
      compVerts Γ Z₂ c₂ ⊆ compVerts Γ Z₁ c₁ := by
  classical
  let H₁ := Γ.induce {v : Fin n | v ∉ Z₁}
  let H₂ := Γ.induce {v : Fin n | v ∉ Z₂}
  let f : {v : Fin n // v ∉ Z₂} → {v : Fin n // v ∉ Z₁} :=
    fun x => ⟨x.1, fun h => x.2 (hsub h)⟩
  have hwalk : ∀ {x y : {v : Fin n // v ∉ Z₂}}, H₂.Walk x y → H₁.Reachable (f x) (f y) := by
    intro x y w
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u v z huv _ ih =>
      exact (SimpleGraph.Adj.reachable (G := H₁) (show H₁.Adj (f u) (f v) from huv)).trans ih
  have hhom : ∀ x y : {v : Fin n // v ∉ Z₂}, H₂.Reachable x y → H₁.Reachable (f x) (f y) :=
    fun _ _ hr => hr.elim hwalk
  let x₀ : {v : Fin n // v ∉ Z₂} := Quot.out c₂
  have hx₀ : H₂.connectedComponentMk x₀ = c₂ := Quot.out_eq c₂
  refine ⟨H₁.connectedComponentMk (f x₀), ?_⟩
  intro v hv
  obtain ⟨hvZ₂, hcv⟩ := (Finset.mem_filter.mp hv).2
  have hvZ₁ : v ∉ Z₁ := fun h => hvZ₂ (hsub h)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvZ₁, ?_⟩
  have hr₂ : H₂.Reachable ⟨v, hvZ₂⟩ x₀ :=
    SimpleGraph.ConnectedComponent.exact (hcv.trans hx₀.symm)
  exact SimpleGraph.ConnectedComponent.sound (hhom ⟨v, hvZ₂⟩ x₀ hr₂)

/-- **Optimal `2/3`-component separator for fractional-ply spherical cap graphs** in ALL
dimensions `d ≥ 2`, with explicit absolute constant `6144` and ZERO hidden `d`-dependence. -/
theorem fractionalPly_hasComponentSeparator_optimal {d n : ℕ} (hd : 2 ≤ d)
    (Γ : SimpleGraph (Fin n)) (μ : ProbMeasure n)
    {a : Fin n → EuclideanSpace ℝ (Fin (d + 1))} (ha : ∀ v, ‖a v‖ = 1)
    {ρ : Fin n → ℝ} (hρ0 : ∀ v, 0 < ρ v) (hρ2 : ∀ v, ρ v < 2)
    (hadj : ∀ u v : Fin n, Γ.Adj u v →
      ∃ q : EuclideanSpace ℝ (Fin (d + 1)),
        ‖q‖ = 1 ∧ ‖q - a u‖ ≤ ρ u ∧ ‖q - a v‖ ≤ ρ v)
    {L : ℝ} (hL : 0 ≤ L)
    (hply : ∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
      (∑ v ∈ Finset.univ.filter (fun v => ‖q - a v‖ < ρ v),
        1 / ((deg Γ v : ℝ) + 1)) ≤ L) :
    HasComponentSeparator Γ μ
      (6144 * Real.sqrt (d : ℝ) * L ^ ((1 : ℝ) / (d : ℝ)) *
        (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / (d : ℝ)) *
        (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)))
      (2 / 3) := by
  classical
  set B : ℝ := 1024 * Real.sqrt (d : ℝ) * L ^ ((1 : ℝ) / (d : ℝ)) *
    (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / (d : ℝ)) *
    (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    have hD_nn : 0 ≤ ∑ v : Fin n, ((deg Γ v : ℝ) + 1) :=
      Finset.sum_nonneg (fun v _ => by positivity)
    positivity
  -- Induction on iteration count `t`: after `t` rounds, `|Z| ≤ t * B` and every component
  -- has `μ`-mass at most `max (2 / 3) ((14 / 15) ^ t)`.
  have hiter : ∀ t : ℕ, ∃ Z : Finset (Fin n),
      (Z.card : ℝ) ≤ (t : ℝ) * B ∧
      ∀ c : (Γ.induce {v : Fin n | v ∉ Z}).ConnectedComponent,
        μ.measure (compVerts Γ Z c) ≤ max (2 / 3) ((14 / 15 : ℝ) ^ t) := by
    intro t
    induction t with
    | zero =>
      refine ⟨∅, by simp, fun c => ?_⟩
      calc
        μ.measure (compVerts Γ ∅ c) ≤ 1 := μ.measure_le_one _
        _ = (14 / 15 : ℝ) ^ 0 := by norm_num
        _ ≤ max (2 / 3) ((14 / 15 : ℝ) ^ 0) := le_max_right _ _
    | succ t ih =>
      obtain ⟨Z, hZ_card, hZ_comp⟩ := ih
      by_cases hall : ∀ c : (Γ.induce {v : Fin n | v ∉ Z}).ConnectedComponent,
          μ.measure (compVerts Γ Z c) ≤ 2 / 3
      · refine ⟨Z, ?_, fun c => (hall c).trans (le_max_left _ _)⟩
        calc
          (Z.card : ℝ) ≤ (t : ℝ) * B := hZ_card
          _ ≤ ((t + 1 : ℕ) : ℝ) * B := by
                push_cast
                nlinarith
      · push Not at hall
        obtain ⟨c₀, hc₀_gt⟩ := hall
        let C₀ : Finset (Fin n) := compVerts Γ Z c₀
        have hC₀_gt : 2 / 3 < μ.measure C₀ := hc₀_gt
        have hC₀_le : μ.measure C₀ ≤ (14 / 15 : ℝ) ^ t := by
          have h1 := hZ_comp c₀
          rcases le_max_iff.mp h1 with hle23 | hpow
          · linarith
          · exact hpow
        -- Build perturbed measure `μ'` concentrating `999/1000` of its mass on `C₀`
        by_cases hC₀_univ : C₀ = Finset.univ
        · obtain ⟨Z', hZ'_card, hZ'_comp⟩ :=
            exists_greatSphere_separator hd Γ μ ha hρ0 hρ2 hadj hL hply
          refine ⟨Z ∪ Z', ?_, ?_⟩
          · have hcard_u : ((Z ∪ Z').card : ℝ) ≤ (Z.card : ℝ) + (Z'.card : ℝ) := by
              exact_mod_cast Finset.card_union_le Z Z'
            push_cast
            linarith
          · intro c'
            obtain ⟨d', hd'⟩ := compVerts_subset_of_subset Γ Finset.subset_union_right c'
            have hle1 : μ.measure (compVerts Γ (Z ∪ Z') c') ≤ 13 / 14 :=
              (Finset.sum_le_sum_of_subset_of_nonneg hd'
                (fun v _ _ => le_of_lt (μ.pos v))).trans (hZ'_comp d')
            have hM1 : μ.measure C₀ = 1 := by rw [hC₀_univ]; exact μ.sum_eq_one
            have h14_ge1 : 1 ≤ (14 / 15 : ℝ) ^ t := by linarith
            have h13_le : (13 / 14 : ℝ) ≤ (14 / 15 : ℝ) ^ (t + 1) := by
              rw [pow_succ]
              nlinarith
            exact hle1.trans (h13_le.trans (le_max_right _ _))
        · have hcompl_ne : C₀ᶜ.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            apply hC₀_univ
            ext v
            simp only [Finset.mem_univ, iff_true]
            by_contra hv
            have hmem : v ∈ C₀ᶜ := Finset.mem_compl.mpr hv
            rw [hemp] at hmem
            exact Finset.notMem_empty v hmem
          set M : ℝ := μ.measure C₀
          set R : ℝ := μ.measure C₀ᶜ
          have hM_pos : 0 < M := by linarith
          have hR_pos : 0 < R := μ.measure_pos_of_nonempty hcompl_ne
          let η : ℝ := 1 / 1000
          let μ'Val : Fin n → ℝ := fun v =>
            if v ∈ C₀ then (1 - η) * (μ v / M) else η * (μ v / R)
          have hμ'_pos : ∀ v : Fin n, 0 < μ'Val v := by
            intro v
            dsimp only [μ'Val, η]
            split_ifs
            · exact mul_pos (by norm_num) (div_pos (μ.pos v) hM_pos)
            · exact mul_pos (by norm_num) (div_pos (μ.pos v) hR_pos)
          have hμ'_sum : ∑ v : Fin n, μ'Val v = 1 := by
            have hdisj_c : Disjoint C₀ C₀ᶜ := disjoint_compl_right
            have hsplit : ∑ v : Fin n, μ'Val v =
                (∑ v ∈ C₀, μ'Val v) + ∑ v ∈ C₀ᶜ, μ'Val v := by
              rw [← Finset.sum_union hdisj_c, Finset.union_compl]
            rw [hsplit]
            have h1 : ∑ v ∈ C₀, μ'Val v = 1 - η := by
              have heq : ∑ v ∈ C₀, μ'Val v = ∑ v ∈ C₀, (1 - η) * (μ v / M) :=
                Finset.sum_congr rfl (fun v hv => if_pos hv)
              rw [heq, ← Finset.mul_sum, ← Finset.sum_div]
              change (1 - η) * (M / M) = 1 - η
              rw [div_self (ne_of_gt hM_pos), mul_one]
            have h2 : ∑ v ∈ C₀ᶜ, μ'Val v = η := by
              have heq : ∑ v ∈ C₀ᶜ, μ'Val v = ∑ v ∈ C₀ᶜ, η * (μ v / R) :=
                Finset.sum_congr rfl (fun v hv => if_neg (Finset.mem_compl.mp hv))
              rw [heq, ← Finset.mul_sum, ← Finset.sum_div]
              change η * (R / R) = η
              rw [div_self (ne_of_gt hR_pos), mul_one]
            rw [h1, h2]; ring
          let μ' : ProbMeasure n := ⟨μ'Val, hμ'_pos, hμ'_sum⟩
          obtain ⟨Z', hZ'_card, hZ'_comp⟩ :=
            exists_greatSphere_separator hd Γ μ' ha hρ0 hρ2 hadj hL hply
          refine ⟨Z ∪ Z', ?_, ?_⟩
          · have hcard_u : ((Z ∪ Z').card : ℝ) ≤ (Z.card : ℝ) + (Z'.card : ℝ) := by
              exact_mod_cast Finset.card_union_le Z Z'
            push_cast
            linarith
          · intro c'
            obtain ⟨c, hc_sub⟩ := compVerts_subset_of_subset Γ Finset.subset_union_left c'
            by_cases hc_eq : c = c₀
            · subst hc_eq
              obtain ⟨d', hd'_sub⟩ := compVerts_subset_of_subset Γ Finset.subset_union_right c'
              have hμ'_eq : μ'.measure (compVerts Γ (Z ∪ Z') c') =
                  (1 - η) * (μ.measure (compVerts Γ (Z ∪ Z') c') / M) := by
                unfold ProbMeasure.measure
                have heq : ∑ v ∈ compVerts Γ (Z ∪ Z') c', μ' v =
                    ∑ v ∈ compVerts Γ (Z ∪ Z') c', (1 - η) * (μ v / M) :=
                  Finset.sum_congr rfl (fun v hv => if_pos (hc_sub hv))
                rw [heq, ← Finset.mul_sum, ← Finset.sum_div]
              have hμ'_le : μ'.measure (compVerts Γ (Z ∪ Z') c') ≤ 13 / 14 :=
                (Finset.sum_le_sum_of_subset_of_nonneg hd'_sub
                  (fun v _ _ => le_of_lt (μ'.pos v))).trans (hZ'_comp d')
              rw [hμ'_eq] at hμ'_le
              have hdiv_le : μ.measure (compVerts Γ (Z ∪ Z') c') / M ≤ 14 / 15 := by
                dsimp only [η] at hμ'_le
                linarith
              have hmul_le : μ.measure (compVerts Γ (Z ∪ Z') c') ≤ (14 / 15 : ℝ) * M :=
                (div_le_iff₀ hM_pos).mp hdiv_le
              have hpow_le : (14 / 15 : ℝ) * M ≤ (14 / 15 : ℝ) ^ (t + 1) := by
                rw [pow_succ']
                exact mul_le_mul_of_nonneg_left hC₀_le (by norm_num)
              exact (hmul_le.trans hpow_le).trans (le_max_right _ _)
            · -- `c ≠ c₀`, so `compVerts Γ Z c` is disjoint from `C₀`, hence has mass `< 1 / 3`
              have hdisj : Disjoint (compVerts Γ Z c) C₀ := by
                rw [Finset.disjoint_left]
                intro v hvc hvc₀
                obtain ⟨_, h1⟩ := (Finset.mem_filter.mp hvc).2
                obtain ⟨_, h2⟩ := (Finset.mem_filter.mp hvc₀).2
                exact hc_eq (h1.symm.trans h2)
              have hsum1 : μ.measure (compVerts Γ Z c) + μ.measure C₀ ≤ 1 := by
                unfold ProbMeasure.measure
                rw [← Finset.sum_union hdisj]
                exact μ.measure_le_one _
              have hle_c : μ.measure (compVerts Γ (Z ∪ Z') c') ≤ μ.measure (compVerts Γ Z c) :=
                Finset.sum_le_sum_of_subset_of_nonneg hc_sub (fun v _ _ => le_of_lt (μ.pos v))
              exact (by linarith : μ.measure (compVerts Γ (Z ∪ Z') c') ≤ 2 / 3).trans
                (le_max_left _ _)
  obtain ⟨Z, hZ_card, hZ_comp⟩ := hiter 6
  refine ⟨Z, ?_, ?_⟩
  · have h6B : ((6 : ℕ) : ℝ) * B =
        6144 * Real.sqrt (d : ℝ) * L ^ ((1 : ℝ) / (d : ℝ)) *
          (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / (d : ℝ)) *
          (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) := by
      dsimp only [B]; norm_num; ring
    rw [h6B] at hZ_card
    exact hZ_card
  · intro c
    have hpow : (14 / 15 : ℝ) ^ 6 ≤ 2 / 3 := by norm_num
    exact (hZ_comp c).trans (max_le le_rfl hpow)

/-- Surjectivity of `stereoProj : ℝ^d → S^d \ {northPole}`: every unit vector
`q ∈ S^d ⊂ ℝ^{d+1}` with `q (Fin.last d) < 1` lies in the image of `stereoProj`. -/
private theorem stereoProj_surj_of_last_lt_one {d : ℕ}
    {q : EuclideanSpace ℝ (Fin (d + 1))} (hq : ‖q‖ = 1)
    (hlast : q.ofLp (Fin.last d) < 1) :
    ∃ x : EuclideanSpace ℝ (Fin d), stereoProj x = q := by
  set u : ℝ := q.ofLp (Fin.last d)
  have h1u_pos : 0 < 1 - u := by linarith
  have h1u_ne : 1 - u ≠ 0 := ne_of_gt h1u_pos
  let x : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d => q.ofLp (Fin.castSucc i) / (1 - u))
  have hq_sq : (∑ i : Fin d, (q.ofLp (Fin.castSucc i)) ^ 2) + u ^ 2 = 1 := by
    have h1 : ‖q‖ ^ 2 = 1 := by rw [hq]; norm_num
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc] at h1
    simpa [Real.norm_eq_abs, sq_abs, u] using h1
  have hx_sq : ‖x‖ ^ 2 = (1 + u) / (1 - u) := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum : ∑ i : Fin d, ‖x.ofLp i‖ ^ 2 =
        (∑ i : Fin d, (q.ofLp (Fin.castSucc i)) ^ 2) / (1 - u) ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      simp [x, Real.norm_eq_abs, sq_abs, div_pow]
    rw [hsum]
    have hnum : ∑ i : Fin d, (q.ofLp (Fin.castSucc i)) ^ 2 = 1 - u ^ 2 := by linarith
    rw [hnum]
    field_simp [h1u_ne]
    ring
  have hx1 : ‖x‖ ^ 2 + 1 = 2 / (1 - u) := by
    rw [hx_sq]
    field_simp [h1u_ne]
    ring
  refine ⟨x, ?_⟩
  ext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp only [stereoProj, Fin.snoc_last]
    rw [hx_sq]
    field_simp [h1u_ne]
    ring
  · simp only [stereoProj, Fin.snoc_castSucc]
    rw [hx1]
    simp only [x]
    field_simp [h1u_ne]

/-- No open spherical cap arising from a bounded Euclidean ball `B(c, r)` via
`stereoProj_mem_ball_iff` contains the north pole `(0, ..., 0, 1) ∈ S^d`. -/
private theorem stereoProj_cap_not_mem_northPole {d : ℕ} (hd : 1 ≤ d)
    {c : EuclideanSpace ℝ (Fin d)} {r : ℝ} (_hr : 0 < r)
    {a : EuclideanSpace ℝ (Fin (d + 1))} {ρ : ℝ}
    (hiff : ∀ v : EuclideanSpace ℝ (Fin d), dist v c < r ↔ ‖stereoProj v - a‖ < ρ)
    {q : EuclideanSpace ℝ (Fin (d + 1))} (hq : ‖q‖ = 1)
    (hlast : 1 ≤ q.ofLp (Fin.last d)) :
    ¬ ‖q - a‖ < ρ := by
  -- `q` must be the north pole `(0, ..., 0, 1)`
  have hq_sq : (∑ i : Fin d, (q.ofLp (Fin.castSucc i)) ^ 2) + (q.ofLp (Fin.last d)) ^ 2 = 1 := by
    have h1 : ‖q‖ ^ 2 = 1 := by rw [hq]; norm_num
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hq_last1 : q.ofLp (Fin.last d) = 1 := by
    have hnn : 0 ≤ ∑ i : Fin d, (q.ofLp (Fin.castSucc i)) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    nlinarith
  have hq_zero : ∀ i : Fin d, q.ofLp (Fin.castSucc i) = 0 := by
    have hsum0 : ∑ i : Fin d, (q.ofLp (Fin.castSucc i)) ^ 2 = 0 := by nlinarith
    intro i
    have hle := Finset.single_le_sum (f := fun j : Fin d => (q.ofLp (Fin.castSucc j)) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hsq0 : (q.ofLp (Fin.castSucc i)) ^ 2 = 0 :=
      le_antisymm (hle.trans (le_of_eq hsum0)) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  intro hlt
  set δ : ℝ := ρ - ‖q - a‖
  have hδ : 0 < δ := by linarith
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  set R : ℝ := max (‖c‖ + r + 1) (2 / δ + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 / δ + 1) (le_max_right _ _)
  let v : EuclideanSpace ℝ (Fin d) := R • e0
  have hv_norm : ‖v‖ = R := by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, he0_norm, mul_one]
  have hv_far : r ≤ dist v c := by
    rw [dist_eq_norm]
    have h1 : ‖v‖ - ‖c‖ ≤ ‖v - c‖ := norm_sub_norm_le v c
    have h2 : ‖c‖ + r + 1 ≤ R := le_max_left _ _
    linarith
  have hv_not_cap : ρ ≤ ‖stereoProj v - a‖ := le_of_not_gt (mt (hiff v).mpr (not_lt_of_ge hv_far))
  -- Meanwhile `‖stereoProj v - q‖² = 4 / (R² + 1) < δ²`
  have hdist_sq : ‖stereoProj v - q‖ ^ 2 = 4 / (R ^ 2 + 1) := by
    rw [norm_sub_sq_real, stereoProj_norm_sq, show ‖q‖ ^ 2 = 1 by rw [hq]; norm_num]
    have hinner : ⟪stereoProj v, q⟫ = (R ^ 2 - 1) / (R ^ 2 + 1) := by
      rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
      have h0 : ∑ i : Fin d, q.ofLp (Fin.castSucc i) * (stereoProj v).ofLp (Fin.castSucc i) = 0 :=
        Finset.sum_eq_zero (fun i _ => by rw [hq_zero i, zero_mul])
      simp only [RCLike.inner_apply, conj_trivial]
      rw [h0, zero_add, hq_last1, one_mul]
      simp [stereoProj, hv_norm]
    rw [hinner]
    have hden : R ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hdist_lt : ‖stereoProj v - q‖ < δ := by
    have hR_ge : 2 / δ < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hsq : 4 / (R ^ 2 + 1) < δ ^ 2 := by
      rw [div_lt_iff₀ (by positivity : 0 < R ^ 2 + 1)]
      have h1 : 2 < δ * R := by
        have := (div_lt_iff₀ hδ).mp hR_ge
        linarith
      have h2 : 4 < (δ * R) ^ 2 := by nlinarith
      nlinarith [sq_pos_of_pos hδ]
    have hnsq : ‖stereoProj v - q‖ ^ 2 < δ ^ 2 := by linarith
    nlinarith [norm_nonneg (stereoProj v - q)]
  have htri : ‖stereoProj v - a‖ ≤ ‖stereoProj v - q‖ + ‖q - a‖ := by
    calc
      ‖stereoProj v - a‖ = ‖(stereoProj v - q) + (q - a)‖ := by congr 1; abel
      _ ≤ ‖stereoProj v - q‖ + ‖q - a‖ := norm_add_le _ _
  linarith

/-- **Optimal `2/3`-component separator for arbitrary Euclidean ball intersection graphs**
in ALL dimensions `d ≥ 2` (with NO ply bound and ZERO hidden `d`-dependence):
`|Z| ≤ 6144 * √d * (∑ v, (deg Γ v + 1))^(1/d) * n^(1 - 2/d)`. -/
theorem ballGraph_hasComponentSeparator_optimal {d n : ℕ} (hd : 2 ≤ d)
    (Γ : SimpleGraph (Fin n)) (μ : ProbMeasure n)
    (hball : ∃ (c : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ),
      (∀ v, 0 < r v) ∧
      (∀ u v : Fin n, Γ.Adj u v ↔ u ≠ v ∧ dist (c u) (c v) ≤ r u + r v)) :
    HasComponentSeparator Γ μ
      (6144 * Real.sqrt (d : ℝ) *
        (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / (d : ℝ)) *
        (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)))
      (2 / 3) := by
  classical
  obtain ⟨c, r, hr, hadj_ball⟩ := hball
  have hcap_ex : ∀ v : Fin n,
      ∃ (a : EuclideanSpace ℝ (Fin (d + 1))) (ρ : ℝ),
        ‖a‖ = 1 ∧ 0 < ρ ∧ ρ < 2 ∧
        (∀ x : EuclideanSpace ℝ (Fin d), dist x (c v) < r v ↔ ‖stereoProj x - a‖ < ρ) ∧
        (∀ x : EuclideanSpace ℝ (Fin d), dist x (c v) ≤ r v ↔ ‖stereoProj x - a‖ ≤ ρ) := by
    intro v
    obtain ⟨a, ρ, ha, hρ0, hρ2, hlt, hle, _⟩ := stereoProj_mem_ball_iff (c v) (hr v)
    exact ⟨a, ρ, ha, hρ0, hρ2, hlt, hle⟩
  let a : Fin n → EuclideanSpace ℝ (Fin (d + 1)) := fun v => Classical.choose (hcap_ex v)
  let ρ : Fin n → ℝ := fun v => Classical.choose (Classical.choose_spec (hcap_ex v))
  have hcap : ∀ v : Fin n,
      ‖a v‖ = 1 ∧ 0 < ρ v ∧ ρ v < 2 ∧
      (∀ x : EuclideanSpace ℝ (Fin d), dist x (c v) < r v ↔ ‖stereoProj x - a v‖ < ρ v) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), dist x (c v) ≤ r v ↔ ‖stereoProj x - a v‖ ≤ ρ v) :=
    fun v => Classical.choose_spec (Classical.choose_spec (hcap_ex v))
  have hadj_cap : ∀ u v : Fin n, Γ.Adj u v →
      ∃ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 ∧ ‖q - a u‖ ≤ ρ u ∧ ‖q - a v‖ ≤ ρ v := by
    intro u v huv
    have hdist : dist (c u) (c v) ≤ r u + r v := ((hadj_ball u v).mp huv).2
    have hsum_pos : 0 < r u + r v := add_pos (hr u) (hr v)
    set t : ℝ := r u / (r u + r v)
    have ht_pos : 0 < t := div_pos (hr u) hsum_pos
    have h1t_pos : 0 < 1 - t := by
      dsimp only [t]
      rw [sub_pos, div_lt_one hsum_pos]
      linarith [hr v]
    let x : EuclideanSpace ℝ (Fin d) := (1 - t) • c u + t • c v
    have hxu : dist x (c u) ≤ r u := by
      rw [dist_eq_norm]
      have hsub : x - c u = t • (c v - c u) := by dsimp only [x]; module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, ← dist_eq_norm, dist_comm]
      calc
        t * dist (c u) (c v) ≤ t * (r u + r v) :=
          mul_le_mul_of_nonneg_left hdist (le_of_lt ht_pos)
        _ = r u := by dsimp only [t]; field_simp [ne_of_gt hsum_pos]
    have hxv : dist x (c v) ≤ r v := by
      rw [dist_eq_norm]
      have hsub : x - c v = (1 - t) • (c u - c v) := by dsimp only [x]; module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos h1t_pos, ← dist_eq_norm]
      calc
        (1 - t) * dist (c u) (c v) ≤ (1 - t) * (r u + r v) :=
          mul_le_mul_of_nonneg_left hdist (le_of_lt h1t_pos)
        _ = r v := by dsimp only [t]; field_simp [ne_of_gt hsum_pos]; ring
    exact ⟨stereoProj x, stereoProj_norm_eq_one x,
      ((hcap u).2.2.2.2 x).mp hxu, ((hcap v).2.2.2.2 x).mp hxv⟩
  have hply1 : ∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
      (∑ v ∈ Finset.univ.filter (fun v => ‖q - a v‖ < ρ v),
        1 / ((deg Γ v : ℝ) + 1)) ≤ 1 := by
    intro q hq
    by_cases hlast : q.ofLp (Fin.last d) < 1
    · obtain ⟨x, rfl⟩ := stereoProj_surj_of_last_lt_one hq hlast
      let S : Finset (Fin n) := Finset.univ.filter (fun v => ‖stereoProj x - a v‖ < ρ v)
      by_cases hS0 : S.card = 0
      · change ∑ v ∈ S, 1 / ((deg Γ v : ℝ) + 1) ≤ 1
        rw [Finset.card_eq_zero.mp hS0, Finset.sum_empty]
        norm_num
      · have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
        -- `S` is a clique in `Γ`, so every `v ∈ S` has `S.card ≤ deg Γ v + 1`
        have hdeg_ge : ∀ v ∈ S, (S.card : ℝ) ≤ (deg Γ v : ℝ) + 1 := by
          intro v hvS
          have hsub : S.erase v ⊆ Finset.univ.filter (fun u : Fin n => Γ.Adj v u) := by
            intro u hu
            have huv : u ≠ v := Finset.ne_of_mem_erase hu
            have huS : u ∈ S := Finset.mem_of_mem_erase hu
            have hdu : dist x (c u) < r u := ((hcap u).2.2.2.1 x).mpr (Finset.mem_filter.mp huS).2
            have hdv : dist x (c v) < r v := ((hcap v).2.2.2.1 x).mpr (Finset.mem_filter.mp hvS).2
            have hdist_uv : dist (c v) (c u) ≤ r v + r u := by
              have htri := dist_triangle (c v) x (c u)
              rw [dist_comm (c v) x] at htri
              linarith
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ u, (hadj_ball v u).mpr ⟨huv.symm, hdist_uv⟩⟩
          have hcard_le : (S.erase v).card ≤ deg Γ v := Finset.card_le_card hsub
          have herase : (S.erase v).card + 1 = S.card := Finset.card_erase_add_one hvS
          have hnat : S.card ≤ deg Γ v + 1 := by omega
          exact_mod_cast hnat
        calc
          ∑ v ∈ S, 1 / ((deg Γ v : ℝ) + 1)
              ≤ ∑ _v ∈ S, 1 / (S.card : ℝ) :=
                Finset.sum_le_sum (fun v hv => one_div_le_one_div_of_le hS_pos (hdeg_ge v hv))
          _ = (S.card : ℝ) * (1 / (S.card : ℝ)) := by simp
          _ = 1 := mul_one_div_cancel (ne_of_gt hS_pos)
    · push Not at hlast
      have hemp : Finset.univ.filter (fun v : Fin n => ‖q - a v‖ < ρ v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v _
        exact stereoProj_cap_not_mem_northPole (by omega) (hr v) (hcap v).2.2.2.1 hq hlast
      rw [hemp, Finset.sum_empty]
      norm_num
  have hres := fractionalPly_hasComponentSeparator_optimal hd Γ μ
    (fun v => (hcap v).1) (fun v => (hcap v).2.1) (fun v => (hcap v).2.2.1)
    hadj_cap zero_le_one hply1
  simpa [Real.one_rpow] using hres

end Formalgo.Algorithms.DirectedSpectralCuts.Math
