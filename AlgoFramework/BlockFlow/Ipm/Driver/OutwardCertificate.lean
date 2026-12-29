import BlockFlow.Ipm.Driver.GridExitIntegral

/-!
# L6: directed rounding of the certificate test

Paper §8. The excess C−(1+ε)𝒞 equals (1+ε) times the sum
of gap terms minus ε times the objective. Round each edge-wise
gap maximum upward and each block cost downward. The weighted
sums give an upper bound on the exact excess. The per-term
error accumulates to at most (2m+K) grid errors when ε≤1,
which fits δ/8 for the common chosen grid.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Ipm.Certificate Finset

variable {I : BlockInstance}

/-- The edge-wise certificate gap term. -/
noncomputable def gapTerm (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (out : ExitResult I)
    (e : Fin I.m) : ℝ :=
  max (reducedGrad I gC out.price out.flow e * (out.flow e - I.lower e))
    (-(reducedGrad I gC out.price out.flow e * (I.upper e - out.flow e)))

/-- Exact expression used by the stopping test. -/
noncomputable def certificateExcess (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (ε : ℝ)
    (out : ExitResult I) : ℝ :=
  I.objective out.flow - (1 + ε) * certificateValue I gC out.flow out.price

/-- Directed-rounding service for edge gap terms and block costs.
The gap is rounded upward, the block cost downward, with common
absolute error allowance η for each term. -/
structure OutwardCertificateInput (gC : (Fin I.J → ℝ) → Fin I.J → ℝ)
    (out : ExitResult I) (η : ℝ) where
  gapUpper : Fin I.m → ℝ
  costLower : Fin I.K → ℝ
  gap_spec : ∀ e, gapTerm gC out e ≤ gapUpper e ∧ gapUpper e ≤ gapTerm gC out e + η
  cost_spec : ∀ j, costLower j ≤ I.cost j (I.load out.flow) ∧
    I.cost j (I.load out.flow) ≤ costLower j + η

/-- The weighted, outward-rounded excess. -/
noncomputable def OutwardCertificateInput.upper {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {out : ExitResult I} {η : ℝ} (input : OutwardCertificateInput gC out η) (ε : ℝ) : ℝ :=
  (1 + ε) * (∑ e, input.gapUpper e) - ε * (∑ j, input.costLower j)

/-- The outward-rounded excess lies above the true test expression
and differs from it by at most (2m+K)η. -/
-- Sketch: Sum the two directional error contracts. Because ε≥0,
-- upward gap terms and downward objective terms both raise the excess.
theorem OutwardCertificateInput.bounds {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {out : ExitResult I} {η ε : ℝ} (input : OutwardCertificateInput gC out η)
    (hη : 0 ≤ η) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    certificateExcess gC ε out ≤ input.upper ε ∧
      input.upper ε ≤ certificateExcess gC ε out + (2 * (I.m : ℝ) + I.K) * η := by
  have hgapEq : I.objective out.flow - certificateValue I gC out.flow out.price =
      ∑ e, gapTerm gC out e := gap_eq_max_sum gC out
  have hcostEq : I.objective out.flow = ∑ j, I.cost j (I.load out.flow) := rfl
  have hgapLo : I.objective out.flow - certificateValue I gC out.flow out.price ≤
      ∑ e, input.gapUpper e := hgapEq.le.trans (sum_le_sum (fun e _ => (input.gap_spec e).1))
  have hgapHi : ∑ e, input.gapUpper e ≤
      I.objective out.flow - certificateValue I gC out.flow out.price + I.m * η := calc
    _ ≤ ∑ e, (gapTerm gC out e + η) := sum_le_sum (fun e _ => (input.gap_spec e).2)
    _ = _ := by rw [sum_add_distrib, ← hgapEq]; simp
  have hcostLo : ∑ j, input.costLower j ≤ I.objective out.flow :=
    (sum_le_sum (fun j _ => (input.cost_spec j).1)).trans hcostEq.ge
  have hcostHi : I.objective out.flow ≤ (∑ j, input.costLower j) + I.K * η := calc
    _ ≤ ∑ j, (input.costLower j + η) := hcostEq.le.trans
      (sum_le_sum (fun j _ => (input.cost_spec j).2))
    _ = _ := by rw [sum_add_distrib]; simp
  have heq : certificateExcess gC ε out =
      (1 + ε) * (I.objective out.flow - certificateValue I gC out.flow out.price) -
        ε * I.objective out.flow := by unfold certificateExcess; ring
  rw [heq]
  unfold OutwardCertificateInput.upper
  have h0 : 0 ≤ 1 + ε := by linarith
  have hmη : 0 ≤ (I.m : ℝ) * η := by positivity
  have hKη : 0 ≤ (I.K : ℝ) * η := by positivity
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hgapLo h0,
      mul_le_mul_of_nonneg_left hcostLo hε0]
  · nlinarith only [mul_le_mul_of_nonneg_left hgapHi h0,
      mul_le_mul_of_nonneg_left hcostHi hε0,
      mul_le_mul_of_nonneg_right hε1 hmη, mul_le_mul_of_nonneg_right hε1 hKη]

/-- The exact ceiling/floor providers on the prescribed common grid
satisfy the directed-rounding service. In a machine implementation
the service may use interval approximations with the same contract. -/
noncomputable def OutwardCertificateInput.ofGrid (gC : (Fin I.J → ℝ) → Fin I.J → ℝ)
    (out : ExitResult I) (R : ℝ) : OutwardCertificateInput gC out (exitGridError R) where
  gapUpper e := (⌈gapTerm gC out e * 2 ^ exitGridBits R⌉ : ℝ) / 2 ^ exitGridBits R
  costLower j := (⌊I.cost j (I.load out.flow) * 2 ^ exitGridBits R⌋ : ℝ) / 2 ^ exitGridBits R
  gap_spec e := by
    let μ : ℝ := 2 ^ exitGridBits R
    let z := gapTerm gC out e
    have hμ : 0 < μ := by unfold μ; positivity
    have hlo : z * μ ≤ (⌈z * μ⌉ : ℝ) := Int.le_ceil _
    have hhi : (⌈z * μ⌉ : ℝ) < z * μ + 1 := Int.ceil_lt_add_one _
    change z ≤ (⌈z * μ⌉ : ℝ) / μ ∧ (⌈z * μ⌉ : ℝ) / μ ≤ z + 1 / μ
    constructor
    · exact (le_div_iff₀ hμ).mpr hlo
    · apply (div_le_iff₀ hμ).mpr
      have heq : (z + 1 / μ) * μ = z * μ + 1 := by field_simp
      rw [heq]
      exact hhi.le
  cost_spec j := by
    let μ : ℝ := 2 ^ exitGridBits R
    let z := I.cost j (I.load out.flow)
    have hμ : 0 < μ := by unfold μ; positivity
    have hlo : (⌊z * μ⌋ : ℝ) ≤ z * μ := Int.floor_le _
    have hhi : z * μ < (⌊z * μ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    change (⌊z * μ⌋ : ℝ) / μ ≤ z ∧ z ≤ (⌊z * μ⌋ : ℝ) / μ + 1 / μ
    constructor
    · exact (div_le_iff₀ hμ).mpr hlo
    · rw [← add_div]
      exact (le_div_iff₀ hμ).mpr hhi.le

/-- The upper bound allowed by the stopping test. -/
def OutwardTestOK (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (ε δ : ℝ)
    (out : ExitResult I) (upper : ℝ) : Prop :=
  certificateExcess gC ε out ≤ upper ∧ upper ≤ certificateExcess gC ε out + δ / 8

/-- For singleton-block linear problems the prescribed grid leaves
at most δ/8 error in the test expression. -/
-- Sketch: K=J≤m≤B and η=B⁻¹⁰⁰; apply the sum error bound.
theorem LinearProblem.outward_error (d : LinearProblem I) :
    (2 * (I.m : ℝ) + I.K) * exitGridError d.R ≤ d.δ / 8 := by
  let B := dyadicScale d.R
  have hB := d.data.mono (le_dyadicScale d.R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hKJ : I.J = I.K := by
    simpa using Fintype.card_congr (Equiv.ofBijective I.block d.singleton)
  have hJm : I.J ≤ I.m := by
    simpa using Fintype.card_le_of_surjective I.group I.group_nonempty
  have hKm : (I.K : ℝ) ≤ I.m := by
    exact_mod_cast (show I.K ≤ I.m from hKJ ▸ hJm)
  have hδinv := hB.inv_delta_le
  rw [← one_div, div_le_iff₀ d.delta_pos] at hδinv
  have hδlo : 1 / B ≤ d.δ := by rw [div_le_iff₀ hB0]; linarith
  have hpow : (24 : ℝ) ≤ B ^ 98 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 5
    norm_num at hh
    exact (show (24 : ℝ) ≤ B ^ 5 by linarith only [hh]).trans
      (pow_le_pow_right₀ (by linarith [hB.two_le]) (by decide))
  rw [exitGridError_eq]
  change (2 * (I.m : ℝ) + I.K) * (1 / B ^ 100) ≤ d.δ / 8
  calc
    _ ≤ 3 * B * (1 / B ^ 100) := mul_le_mul_of_nonneg_right
      (by linarith [hB.edges_le]) (by positivity)
    _ = 3 / B ^ 99 := by field_simp
    _ = (3 / B ^ 98) / B := by rw [div_div, pow_succ]
    _ ≤ (1 / 8) / B := div_le_div_of_nonneg_right
      (by rw [div_le_iff₀ (pow_pos hB0 _)]; linarith only [hpow]) hB0.le
    _ = (1 / B) / 8 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hδlo (by norm_num)

/-- Every admissible directed-rounding provider on the chosen grid
supplies a valid upper stopping-test estimate. -/
-- Sketch: Combine the per-term bounds with outward_error.
theorem LinearProblem.outward_testOK (d : LinearProblem I) (out : ExitResult I)
    (input : OutwardCertificateInput (costGrad I.totalCost) out (exitGridError d.R)) :
    OutwardTestOK (costGrad I.totalCost) d.ε d.δ out (input.upper d.ε) := by
  have hη : 0 ≤ exitGridError d.R := by unfold exitGridError; positivity
  obtain ⟨hlo, hhi⟩ := input.bounds hη d.eps_pos.le d.eps_le
  exact ⟨hlo, hhi.trans (by linarith [d.outward_error])⟩

end BlockFlow.Ipm.Driver
