import SdpBounds.Proofs.HerschBounds
import SdpBounds.Proofs.HerschIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Integrated coercivity for the Hersch potential

This file integrates the two pointwise estimates from `HerschBounds`.  The
result is the quantitative estimate used to keep a minimizer of the Hersch
potential away from the boundary of the unit ball.
-/

open scoped RealInnerProductSpace

namespace SdpBounds.Hersch

open Multigraph MeasureTheory Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- An atomless finite Borel measure has open neighborhoods of every point
with arbitrarily small real mass. -/
theorem exists_open_measureReal_lt
    (μ : Measure E) [IsFiniteMeasure μ] [NoAtoms μ]
    (z : E) {c : ℝ} (hc : 0 < c) :
    ∃ U : Set E, z ∈ U ∧ IsOpen U ∧ μ.real U < c := by
  have hr : μ ({z} : Set E) < ENNReal.ofReal c := by
    simp only [measure_singleton]
    exact ENNReal.ofReal_pos.mpr hc
  obtain ⟨U, hzU, hUopen, hμU⟩ :=
    Set.exists_isOpen_lt_of_lt ({z} : Set E) (ENNReal.ofReal c) hr
  refine ⟨U, hzU (Set.mem_singleton z), hUopen, ?_⟩
  exact ENNReal.toReal_lt_of_lt_ofReal hμU

/-- The sharp measure-theoretic hypothesis for Hersch coercivity: no point
carries half of the total probability mass. -/
def HasNoHalfAtom (μ : Measure E) : Prop :=
  ∀ z : E, μ.real ({z} : Set E) < 1 / 2

/-- Under the no-half-atom condition, every point has an open neighborhood
of mass strictly below one half. -/
theorem exists_open_measureReal_lt_half
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : HasNoHalfAtom μ) (z : E) :
    ∃ U : Set E, z ∈ U ∧ IsOpen U ∧ μ.real U < 1 / 2 := by
  have hr : μ ({z} : Set E) < ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← ENNReal.toReal_lt_toReal
      (measure_ne_top μ {z}) ENNReal.ofReal_ne_top]
    simpa only [Measure.real, ENNReal.toReal_ofReal (by norm_num :
      (0 : ℝ) ≤ 1 / 2)] using hμ z
  obtain ⟨U, hzU, hUopen, hμU⟩ :=
    Set.exists_isOpen_lt_of_lt ({z} : Set E)
      (ENNReal.ofReal (1 / 2 : ℝ)) hr
  refine ⟨U, hzU (Set.mem_singleton z), hUopen, ?_⟩
  exact ENNReal.toReal_lt_of_lt_ofReal hμU

/-- The integrated Hersch lower bound, with an exceptional measurable cap
of mass `c`. -/
theorem integratedPotential_lower
    (μ : Measure E) [IsProbabilityMeasure μ]
    {a : E} (ha : normSq a < 1)
    (hμsphere : ∀ᵐ x ∂μ, normSq x = 1)
    {U : Set E} (hU : MeasurableSet U)
    {ε c : ℝ} (hε : 0 < ε) (hc : μ.real U = c)
    (haway : ∀ᵐ x ∂μ, x ∉ U → ε ≤ ‖x + a‖) :
    c * (2 * Real.log (1 - ‖a‖) - Real.log (1 - normSq a)) +
        (1 - c) * (2 * Real.log ε - Real.log (1 - normSq a)) ≤
      integratedPotential μ a := by
  classical
  let B : ℝ :=
    2 * Real.log (1 - ‖a‖) - Real.log (1 - normSq a)
  let A : ℝ :=
    2 * Real.log ε - Real.log (1 - normSq a)
  let q : E → ℝ := U.piecewise (fun _ => B) (fun _ => A)
  have hq : Integrable q μ := by
    exact Integrable.piecewise hU
      (integrable_const B).integrableOn
      (integrable_const A).integrableOn
  have hp : Integrable (pointPotential a) μ :=
    pointPotential_integrable μ ha hμsphere
  have hmono : ∀ᵐ x ∂μ, q x ≤ pointPotential a x := by
    filter_upwards [hμsphere, haway] with x hx hxa
    by_cases hxU : x ∈ U
    · rw [show q x = B by simp [q, hxU]]
      exact pointPotential_global_lower ha hx
    · rw [show q x = A by simp [q, hxU]]
      exact pointPotential_away_lower ha hx hε (hxa hxU)
  have hInt : ∫ x, q x ∂μ ≤ ∫ x, pointPotential a x ∂μ :=
    integral_mono_ae hq hp hmono
  have hcomp : μ.real Uᶜ = 1 - c := by
    rw [measureReal_compl hU, probReal_univ, hc]
  have hqInt :
      (∫ x, q x ∂μ) = c * B + (1 - c) * A := by
    rw [show (∫ x, q x ∂μ) =
        ∫ _ in U, B ∂μ + ∫ _ in Uᶜ, A ∂μ by
          exact integral_piecewise hU
            (integrable_const B).integrableOn
            (integrable_const A).integrableOn]
    rw [setIntegral_const, setIntegral_const, hc, hcomp]
    simp only [smul_eq_mul]
  rw [integratedPotential, ← hqInt]
  exact hInt

/-- The scalar lower bound obtained by putting `t = ‖a‖` in
`integratedPotential_lower`. -/
noncomputable def radialLower (c ε t : ℝ) : ℝ :=
  c * (2 * Real.log (1 - t) - Real.log (1 - t ^ 2)) +
    (1 - c) * (2 * Real.log ε - Real.log (1 - t ^ 2))

/-- If the exceptional cap has mass less than one half, the radial lower
bound diverges at the boundary of the unit ball. -/
theorem tendsto_radialLower_at_one
    {c ε : ℝ} (hc : c < 1 / 2) :
    Tendsto (radialLower c ε) (𝓝[<] (1 : ℝ)) atTop := by
  have hlog : Tendsto (fun t : ℝ => Real.log (1 - t))
      (𝓝[<] (1 : ℝ)) atBot := by
    apply Real.tendsto_log_nhdsGT_zero.comp
    have hcont : Continuous ((1 : ℝ) - ·) := continuous_sub_left 1
    have hmaps : MapsTo ((1 : ℝ) - ·) (Iio 1) (Ioi 0) := by
      intro t ht
      simpa only [mem_Iio, mem_Ioi, sub_pos] using ht
    convert hcont.continuousWithinAt.tendsto_nhdsWithin hmaps
    simp
  have hmain :
      Tendsto (fun t : ℝ => (2 * c - 1) * Real.log (1 - t))
        (𝓝[<] (1 : ℝ)) atTop :=
    hlog.const_mul_atBot_of_neg (by linarith)
  have hrest :
      Tendsto
        (fun t : ℝ =>
          (1 - c) * (2 * Real.log ε) - Real.log (1 + t))
        (𝓝[<] (1 : ℝ))
        (𝓝 ((1 - c) * (2 * Real.log ε) - Real.log 2)) := by
    have hcst :
        ContinuousAt
          (fun _ : ℝ => (1 - c) * (2 * Real.log ε)) 1 :=
      continuousAt_const
    have hlog₂ :
        ContinuousAt (fun t : ℝ => Real.log (1 + t)) 1 :=
      (Real.continuousAt_log
        (by norm_num : (1 : ℝ) + 1 ≠ 0)).comp'
        (continuousAt_const.add continuousAt_id)
    convert (hcst.sub hlog₂).mono_left
      (show 𝓝[<] (1 : ℝ) ≤ 𝓝 (1 : ℝ) from inf_le_left) using 1 <;>
      norm_num
  have hsum := hmain.atTop_add hrest
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  dsimp only [radialLower]
  have h₁ : 0 < 1 - t := sub_pos.mpr ht.2
  have ht0 : 0 < t := ht.1
  have h₂ : 0 < 1 + t := by linarith
  rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
    Real.log_mul h₁.ne' h₂.ne']
  ring

theorem exists_radialLower_pos
    {c ε : ℝ} (hc : c < 1 / 2) :
    ∃ r < (1 : ℝ), ∀ t, r < t → t < 1 → 0 < radialLower c ε t := by
  have hev :
      {t : ℝ | 0 < radialLower c ε t} ∈ 𝓝[<] (1 : ℝ) :=
    (tendsto_radialLower_at_one hc) (eventually_gt_atTop 0)
  obtain ⟨r, hr, hrs⟩ :=
    (mem_nhdsLT_iff_exists_Ioo_subset).1 hev
  exact ⟨r, hr, fun t hrt ht => hrs ⟨hrt, ht⟩⟩

/-- Elementary direction-control estimate used to pass from radial
coercivity to a neighborhood of a direction on the unit sphere. -/
theorem norm_add_smul_lower
    {x η ζ : E} {t ε : ℝ}
    (hε : 0 < ε)
    (hη : ‖η‖ = 1)
    (ht : t < 1)
    (hdir : dist η ζ < ε)
    (hrad : 1 - t < ε)
    (hfar : 3 * ε ≤ ‖x + ζ‖) :
    ε ≤ ‖x + t • η‖ := by
  have hpert : ‖ζ - t • η‖ < 2 * ε := by
    calc
      ‖ζ - t • η‖ =
          ‖(ζ - η) + (1 - t) • η‖ := by
            congr 1
            module
      _ ≤ ‖ζ - η‖ + ‖(1 - t) • η‖ := norm_add_le _ _
      _ = dist η ζ + |1 - t| := by
        rw [norm_smul, hη, mul_one, dist_eq_norm, Real.norm_eq_abs]
        rw [norm_sub_rev]
      _ < 2 * ε := by
        rw [abs_of_pos (sub_pos.mpr ht)]
        linarith
  have htri : ‖x + ζ‖ ≤ ‖x + t • η‖ + ‖ζ - t • η‖ := by
    calc
      ‖x + ζ‖ = ‖(x + t • η) + (ζ - t • η)‖ := by
        congr 1
        module
      _ ≤ _ := norm_add_le _ _
  linarith

/-- Directional coercivity from one exceptional neighborhood of mass below
one half. -/
private theorem exists_direction_neighborhood_lower_of_small_open
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hμsphere : ∀ᵐ x ∂μ, normSq x = 1)
    {ζ : E} (_hζ : ‖ζ‖ = 1)
    {U : Set E} (hnegζU : -ζ ∈ U) (hUopen : IsOpen U)
    (hUsmall : μ.real U < 1 / 2) :
    ∃ V : Set E, IsOpen V ∧ ζ ∈ V ∧
      ∃ r < (1 : ℝ), ∀ η ∈ V, ‖η‖ = 1 →
        ∀ t, r < t → t < 1 →
          0 < integratedPotential μ (t • η) := by
  obtain ⟨δ, hδ, hball⟩ :=
    (Metric.isOpen_iff.1 hUopen (-ζ)) hnegζU
  let ε : ℝ := δ / 3
  have hε : 0 < ε := by dsimp only [ε]; positivity
  let c : ℝ := μ.real U
  have hc : c < 1 / 2 := by
    dsimp only [c]
    exact hUsmall
  obtain ⟨r₀, hr₀, hr₀pos⟩ :=
    exists_radialLower_pos (ε := ε) hc
  let r : ℝ := max r₀ (max 0 (1 - ε))
  have hr : r < 1 := by
    dsimp only [r]
    simp only [max_lt_iff]
    exact ⟨hr₀, by constructor <;> linarith⟩
  refine ⟨Metric.ball ζ ε, Metric.isOpen_ball,
    Metric.mem_ball_self hε, r, hr, ?_⟩
  intro η hηV hη t hrt ht
  have hr₀t : r₀ < t := lt_of_le_of_lt (le_max_left _ _) hrt
  have ht0 : 0 < t := lt_of_le_of_lt
    (le_trans (le_max_left 0 (1 - ε)) (le_max_right r₀ _)) hrt
  have hrad : 1 - t < ε := by
    have : 1 - ε < t := lt_of_le_of_lt
      (le_trans (le_max_right 0 (1 - ε)) (le_max_right r₀ _)) hrt
    linarith
  have hdir : dist η ζ < ε := by
    simpa only [Metric.mem_ball] using hηV
  have haNorm : ‖t • η‖ = t := by
    rw [norm_smul, hη, mul_one, Real.norm_eq_abs, abs_of_pos ht0]
  have ha : normSq (t • η) < 1 := by
    rw [normSq, haNorm]
    nlinarith
  have haway : ∀ᵐ x ∂μ, x ∉ U → ε ≤ ‖x + t • η‖ := by
    filter_upwards
    intro x hxU
    have hfar : 3 * ε ≤ ‖x + ζ‖ := by
      have hdist : δ ≤ dist (-ζ) x := by
        by_contra h
        have hxball : x ∈ Metric.ball (-ζ) δ := by
          rw [Metric.mem_ball, dist_comm]
          exact lt_of_not_ge h
        exact hxU (hball hxball)
      have heq : dist (-ζ) x = ‖x + ζ‖ := by
        rw [dist_eq_norm]
        rw [show -ζ - x = -(x + ζ) by abel, norm_neg]
      dsimp only [ε]
      rw [heq] at hdist
      linarith
    exact norm_add_smul_lower hε hη ht hdir hrad hfar
  have hlower :=
    integratedPotential_lower μ ha hμsphere
      hUopen.measurableSet hε (show μ.real U = c by rfl) haway
  have hradial : 0 < radialLower c ε t :=
    hr₀pos t hr₀t ht
  have hleft :
      radialLower c ε t =
        c * (2 * Real.log (1 - ‖t • η‖) -
          Real.log (1 - normSq (t • η))) +
        (1 - c) * (2 * Real.log ε -
          Real.log (1 - normSq (t • η))) := by
    rw [radialLower, haNorm]
    congr 3 <;> rw [normSq, haNorm]
  rw [hleft] at hradial
  exact hradial.trans_le hlower

/-- Coercivity in a whole neighborhood of one boundary direction for an
atomless probability measure. -/
theorem exists_direction_neighborhood_lower
    (μ : Measure E) [IsProbabilityMeasure μ] [NoAtoms μ]
    (hμsphere : ∀ᵐ x ∂μ, normSq x = 1)
    {ζ : E} (hζ : ‖ζ‖ = 1) :
    ∃ V : Set E, IsOpen V ∧ ζ ∈ V ∧
      ∃ r < (1 : ℝ), ∀ η ∈ V, ‖η‖ = 1 →
        ∀ t, r < t → t < 1 →
          0 < integratedPotential μ (t • η) := by
  obtain ⟨U, hnegζU, hUopen, hUsmall⟩ :=
    exists_open_measureReal_lt μ (-ζ) (by norm_num : (0 : ℝ) < 1 / 4)
  apply exists_direction_neighborhood_lower_of_small_open
    μ hμsphere hζ hnegζU hUopen
  linarith

/-- The same directional coercivity under the sharp no-half-atom
hypothesis. -/
theorem exists_direction_neighborhood_lower_of_noHalfAtoms
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : HasNoHalfAtom μ)
    (hμsphere : ∀ᵐ x ∂μ, normSq x = 1)
    {ζ : E} (hζ : ‖ζ‖ = 1) :
    ∃ V : Set E, IsOpen V ∧ ζ ∈ V ∧
      ∃ r < (1 : ℝ), ∀ η ∈ V, ‖η‖ = 1 →
        ∀ t, r < t → t < 1 →
          0 < integratedPotential μ (t • η) := by
  obtain ⟨U, hnegζU, hUopen, hUsmall⟩ :=
    exists_open_measureReal_lt_half μ hμ (-ζ)
  exact exists_direction_neighborhood_lower_of_small_open
    μ hμsphere hζ hnegζU hUopen hUsmall

/-- Compactness of the unit sphere turns any directional coercivity theorem
of the displayed form into a uniform boundary estimate. -/
private theorem exists_uniform_boundary_lower_of_directional
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hμsphere : ∀ᵐ x ∂μ, normSq x = 1)
    (hdirection :
      ∀ {ζ : E}, ‖ζ‖ = 1 →
        ∃ V : Set E, IsOpen V ∧ ζ ∈ V ∧
          ∃ r < (1 : ℝ), ∀ η ∈ V, ‖η‖ = 1 →
            ∀ t, r < t → t < 1 →
              0 < integratedPotential μ (t • η)) :
    ∃ R < (1 : ℝ), ∀ a : E, R < ‖a‖ → ‖a‖ < 1 →
      0 < integratedPotential μ a := by
  classical
  let S : Set E := Metric.sphere 0 1
  have hScompact : IsCompact S := isCompact_sphere (0 : E) 1
  have hlocal :
      ∀ ζ : S, ∃ V : Set E, IsOpen V ∧ ζ.1 ∈ V ∧
        ∃ r < (1 : ℝ), ∀ η ∈ V, ‖η‖ = 1 →
          ∀ t, r < t → t < 1 →
            0 < integratedPotential μ (t • η) := by
    intro ζ
    apply hdirection
    simpa only [S, Metric.mem_sphere, dist_zero_right] using ζ.2
  choose V hVopen hVmem r hr hpositive using hlocal
  have hcover : S ⊆ ⋃ ζ : S, V ζ := by
    intro ζ hζ
    exact Set.mem_iUnion.2 ⟨⟨ζ, hζ⟩, hVmem ⟨ζ, hζ⟩⟩
  obtain ⟨T, hTcover⟩ :=
    hScompact.elim_finite_subcover V hVopen hcover
  have hSne : S.Nonempty := by
    obtain ⟨x, hx⟩ := hμsphere.exists
    refine ⟨x, ?_⟩
    have hxnorm : ‖x‖ = 1 := by
      change ‖x‖ ^ 2 = 1 at hx
      nlinarith [norm_nonneg x]
    simpa only [S, Metric.mem_sphere, dist_zero_right] using hxnorm
  have hTne : T.Nonempty := by
    obtain ⟨ζ, hζ⟩ := hSne
    have hzcover := hTcover hζ
    simp only [Set.mem_iUnion] at hzcover
    obtain ⟨i, hi⟩ := hzcover
    obtain ⟨hiT, -⟩ := hi
    exact ⟨i, hiT⟩
  let R : ℝ := max 0 (T.sup' hTne r)
  have hR : R < 1 := by
    dsimp only [R]
    rw [max_lt_iff]
    refine ⟨by norm_num, (Finset.sup'_lt_iff hTne).2 ?_⟩
    intro i hi
    exact hr i
  refine ⟨R, hR, ?_⟩
  intro a hRa ha1
  let t : ℝ := ‖a‖
  have ht0 : 0 < t := by
    dsimp only [t]
    exact lt_of_le_of_lt (le_max_left 0 (T.sup' hTne r)) hRa
  let η : E := t⁻¹ • a
  have hη : ‖η‖ = 1 := by
    dsimp only [η, t]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht0,
      inv_mul_cancel₀ (ne_of_gt ht0)]
  have hηS : η ∈ S := by
    simpa only [S, Metric.mem_sphere, dist_zero_right] using hη
  have hηcover := hTcover hηS
  simp only [Set.mem_iUnion] at hηcover
  obtain ⟨i, hiT, hηVi⟩ := hηcover
  have hrit : r i < t := lt_of_le_of_lt
    ((Finset.le_sup' r hiT).trans (le_max_right 0 _)) hRa
  have hta : t • η = a := by
    dsimp only [η]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ht0), one_smul]
  rw [← hta]
  exact hpositive i η hηVi hη t hrit ha1

/-- Compactness of the unit sphere makes the atomless directional boundary
estimate uniform. -/
theorem exists_uniform_boundary_lower
    (μ : Measure E) [IsProbabilityMeasure μ] [NoAtoms μ]
    (hμsphere : ∀ᵐ x ∂μ, normSq x = 1) :
    ∃ R < (1 : ℝ), ∀ a : E, R < ‖a‖ → ‖a‖ < 1 →
      0 < integratedPotential μ a := by
  apply exists_uniform_boundary_lower_of_directional μ hμsphere
  intro ζ hζ
  exact exists_direction_neighborhood_lower μ hμsphere hζ

/-- Uniform Hersch boundary coercivity under the sharp no-half-atom
hypothesis. -/
theorem exists_uniform_boundary_lower_of_noHalfAtoms
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : HasNoHalfAtom μ)
    (hμsphere : ∀ᵐ x ∂μ, normSq x = 1) :
    ∃ R < (1 : ℝ), ∀ a : E, R < ‖a‖ → ‖a‖ < 1 →
      0 < integratedPotential μ a := by
  apply exists_uniform_boundary_lower_of_directional μ hμsphere
  intro ζ hζ
  exact exists_direction_neighborhood_lower_of_noHalfAtoms
    μ hμ hμsphere hζ

end SdpBounds.Hersch
