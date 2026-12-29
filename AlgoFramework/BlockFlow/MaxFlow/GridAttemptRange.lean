import BlockFlow.MaxFlow.GridDataRange
import BlockFlow.MaxFlow.GridCertificateRange
import BlockFlow.MaxFlow.GridRoundDecision
import BlockFlow.Ipm.Driver.GridSpanningRange
import BlockFlow.Impl.GridExit.Range
import BlockFlow.Gen.BinaryRounding.Range

/-!
# L7: exact integer magnitude through the entire rounded grid attempt

The fixed scalar search bracket bounds both rounded words by
B¹⁴⁹ even with arbitrary scalar replies. Residual scan prefixes
fit B¹⁵¹, residual absolute mass and all emitted corrections
fit B¹⁵², and the repaired grid numerator fits B¹⁵³. The
certificate and binary integral recovery then use only
polynomially bounded integer words.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen BlockFlow.Spec BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRoute BlockFlow.Gen.GridCertificate
open BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver

variable (P : Input)

/-- All completed prefixes of the exact residual scan satisfy
the common bound B¹⁵¹ for arbitrary rounded blend words. -/
-- Sketch: Demand contributes at most B¹⁰¹ and at most m≤B
-- edge numerators contribute B¹⁴⁹ each.
theorem ExactGridData.Range.residualBounds {data : P.ExactGridData} {B : ℤ}
    (h : ExactGridData.Range P data B) (M : Vector ℤ P.redEdges)
    (hM : ∀ e, |vectorFn M e| ≤ B ^ 149) (es : List (Fin P.redEdges))
    (hlen : es.length ≤ P.redEdges) :
    ∀ v, |vectorFn (residualFold data.graph M es data.demand).value v| ≤ B ^ 151 := by
  have hB : 0 ≤ B := by linarith [h.two_le]
  have hB1 : 1 ≤ B := by linarith [h.two_le]
  have hl : (es.length : ℤ) ≤ B :=
    (by exact_mod_cast hlen : (es.length : ℤ) ≤ P.redEdges).trans h.edges
  have hp : (es.length : ℤ) * B ^ 149 ≤ B ^ 150 :=
    mul_le_power_add (j := 1) (k := 149) hB (pow_nonneg hB _) (by simpa) le_rfl
  have hsum : B ^ 101 + es.length * B ^ 149 ≤ B ^ 151 :=
    add_le_power_succ h.two_le (pow_le_pow_right₀ hB1 (by decide)) hp
  intro v
  exact (residualFold_range data.graph M es data.demand (pow_nonneg hB _) hM h.demand v).trans hsum

/-- Every remaining residual mass and every exported correction
fits B¹⁵² when starting from the actual computed residual table. -/
-- Sketch: Initially the mass is at most n≤B times the entry
-- bound; the postorder range invariant preserves it.
theorem ExactGridData.Range.routeBounds {data : P.ExactGridData} {B : ℤ}
    (h : ExactGridData.Range P data B) (M : Vector ℤ P.redEdges)
    (hM : ∀ e, |vectorFn M e| ≤ B ^ 149)
    (p : Postorder P.n P.redEdges) (vs : List (Fin P.n)) :
    (routeFold data.graph p vs
      ⟨(residualPlan data.graph M data.demand).value, Vector.replicate P.redEdges 0⟩).value.Range
      (B ^ 152) := by
  have hB : 0 ≤ B := by linarith [h.two_le]
  let d := (residualPlan data.graph M data.demand).value
  have hd : ∀ v, |vectorFn d v| ≤ B ^ 151 :=
    h.residualBounds P M hM (List.finRange P.redEdges) (by simp)
  have hmass : absMass d ≤ B ^ 152 := (absMass_le d hd).trans
    (mul_le_power_add (j := 1) (k := 151) hB (pow_nonneg hB _) (by simpa using h.vertices) le_rfl)
  exact routeFold_range data.graph p vs _ ⟨hmass, fun _ => by simp [vectorFn, pow_nonneg hB]⟩

/-- After the repaired numerator and the zero lower shift,
the actual certificate has the decision-specific data range. -/
-- Sketch: The repair adds at most B¹⁵² to a B¹⁴⁹ blend
-- numerator. The retained upper data, denominator and costs
-- keep their original exact bounds.
theorem ExactGridData.Range.certBounds {data : P.ExactGridData} {B : ℤ}
    (h : ExactGridData.Range P data B) (M : Vector ℤ P.redEdges) (Q : Vector ℤ P.n)
    (hM : ∀ e, |vectorFn M e| ≤ B ^ 149)
    (hQ : ∀ v, |vectorFn Q v| ≤ B ^ 149) :
    (P.gridCertPlan data M Q).value.DecisionRange B := by
  have hB1 : 1 ≤ B := by linarith [h.two_le]
  let p := (Discovery.spanPlan data.graph).value
  let d := (residualPlan data.graph M data.demand).value
  let z := (routePlan data.graph p d).value
  have hz : ∀ e, |vectorFn z e| ≤ B ^ 152 :=
    (h.routeBounds P M hM p p.vertices).correction
  have hr (e : Fin P.redEdges) :
      |vectorFn (repairPlan data.graph p M data.demand).value e| ≤ B ^ 153 :=
    (addCorrectionPlan_range M z hM hz e).trans
      (add_le_power_succ h.two_le (pow_le_pow_right₀ hB1 (by decide)) le_rfl)
  have hflow (e : Fin P.redEdges) :
      |vectorFn (gridSpanningPlan data.graph M data.demand data.lower).value e| ≤ B ^ 153 := by
    simp only [gridSpanningPlan, Charged.thenDo_value, addCorrectionPlan_value, Pi.add_apply]
    rw [h.lower e, zero_add]
    exact hr e
  rw [P.gridCertPlan_value]
  exact ⟨h.two_le, h.edges, h.denom, ⟨h.cost, h.upper, hflow, hQ⟩⟩

/-- The actual complete attempt has bounded certificate input
and exact test sums and comparisons, for any rounded words
in their brackets. -/
-- Sketch: Apply the repaired data range to the exact test scan.
theorem gridAttemptPlan_range {data : P.ExactGridData} {B : ℤ}
    (h : ExactGridData.Range P data B) (M : Vector ℤ P.redEdges) (Q : Vector ℤ P.n)
    (hM : ∀ e, |vectorFn M e| ≤ B ^ 149)
    (hQ : ∀ v, |vectorFn Q v| ≤ B ^ 149) :
    let a := (P.gridAttemptPlan data M Q).value
    a.cert.DecisionRange B ∧
      |a.test.gap| ≤ B ^ 306 ∧ |a.test.objective| ≤ B ^ 154 ∧
      |a.test.excess| ≤ B ^ 308 ∧ |4 * a.test.excess| ≤ B ^ 310 := by
  have hc := h.certBounds P M Q hM hQ
  have ht := hc.testBounds
  exact ⟨hc, ht.1, ht.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1⟩

/-- Every possible scalar reply path of the actual D12 rounded
attempt has the same polynomial integer bounds. -/
-- Sketch: The represented exact input satisfies ExactGridData.Range
-- and every rounded word lies in the bracket by its pathwise theorem.
theorem roundGridAttemptM_range {V : Type} (F : ℕ) (hF : F ≤ P.capSum)
    (hcap : ∀ e, 0 < P.cap e)
    (data : P.ExactGridData)
    (hd : ExactGridData.Rep P F (100 * scaleBits P.decisionScale) data)
    (scalars : Scalars V P.n P.redEdges) :
    let B : ℤ := 2 ^ scaleBits P.decisionScale
    (P.roundGridAttemptM data (scaleBits P.decisionScale) scalars).Ensures (fun z =>
      z.value.cert.DecisionRange B ∧
      |z.value.test.gap| ≤ B ^ 306 ∧ |z.value.test.objective| ≤ B ^ 154 ∧
      |z.value.test.excess| ≤ B ^ 308 ∧ |4 * z.value.test.excess| ≤ B ^ 310) := by
  let ell := scaleBits P.decisionScale
  let B : ℤ := 2 ^ ell
  have h := hd.range P hcap hF
  have hrad : ((settingsPlan ell).value.radius : ℤ) = B ^ 149 := by
    rw [settingsPlan_radius, Nat.cast_pow, Nat.cast_ofNat]
    dsimp only [B]
    rw [← pow_mul, Nat.mul_comm]
  simp only [roundGridAttemptM, Method.ensures_bind, Method.ensures_pure]
  refine (roundVectorsM_range (settingsPlan ell).value data.upper scalars).weaken ?_
  intro z hz
  rw [hrad] at hz
  exact P.gridAttemptPlan_range h z.value.blend z.value.price hz.1 hz.2

/-- The integral recovery vector stays bounded by its supplied
integer bound C on every path of the pure plan. -/
-- Sketch: Binary halving passes preserve C≥1, and restriction
-- uses a nonnegative integer conversion.
theorem gridIntegralPlan_range (orig : Euler.Input P.n P.m) (b : ℕ)
    (N : Vector ℤ P.redEdges) (C : ℤ) (hC : 1 ≤ C)
    (hN : ∀ e, |vectorFn N e| ≤ C) :
    ∀ i, ((vectorFn (P.gridIntegralPlan orig b N).value i : ℕ) : ℤ) ≤ C := by
  have h := roundBitsPlan_range (P.redStoredPlan orig).value P.redCostPlan.value b N C hC hN
  intro i
  simp only [gridIntegralPlan, Charged.thenDo_value, P.restrictPlan_value]
  have hh := abs_le.mp (h (Fin.castAdd (2 * P.n + 2) i))
  omega

/-- Any final returned flow vector on arbitrary scalar replies
fits the same grid numerator bound. All integer arithmetic
of the optional G6b branch is covered by the binary-rounding
range lemmas. -/
-- Sketch: The attempt range bounds the actual stored flow
-- numerator. A terminal positive branch recovers from that
-- vector by repeated halving.
theorem roundGridDecisionM_range {V : Type} (F : ℕ) (hF : F ≤ P.capSum)
    (hcap : ∀ e, 0 < P.cap e) (orig : Euler.Input P.n P.m)
    (data : P.ExactGridData)
    (hd : ExactGridData.Rep P F (100 * scaleBits P.decisionScale) data)
    (scalars : Scalars V P.n P.redEdges) :
    let B : ℤ := 2 ^ scaleBits P.decisionScale
    (P.roundGridDecisionM orig data (scaleBits P.decisionScale) scalars).Ensures (fun z =>
      match z.value with
      | .yes f => ∀ e, ((vectorFn f e : ℕ) : ℤ) ≤ B ^ 153
      | .retry | .no => True) := by
  let ell := scaleBits P.decisionScale
  let B : ℤ := 2 ^ ell
  simp only [roundGridDecisionM, Method.ensures_bind, Method.ensures_pure]
  refine (P.roundGridAttemptM_range F hF hcap data hd scalars).weaken ?_
  intro a ha
  have hB : 1 ≤ B := one_le_pow₀ (by decide)
  have hC : 1 ≤ B ^ 153 := one_le_pow₀ hB
  simp only [Charged.thenDo_value, finishGridAttemptPlan, Charged.pay_value]
  by_cases hp : a.value.test.passes = true
  · rw [if_pos hp]
    by_cases hpos : a.value.test.positive = true
    · rw [if_pos hpos]
      exact P.gridIntegralPlan_range orig (100 * ell) a.value.cert.flow _ hC ha.1.entries.flow
    · rw [if_neg hpos]
      trivial
  · rw [if_neg hp]
    trivial

end BlockFlow.MaxFlow.Input
