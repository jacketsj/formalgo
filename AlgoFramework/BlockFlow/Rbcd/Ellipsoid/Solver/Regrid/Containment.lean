import BlockFlow.Rbcd.Ellipsoid.Retained

/-! # Containment and volume via ellipsoid supports

A comparison of all directional support bounds suffices for
containment in an ellipsoid with invertible factor. The ordinary
Haar volume formula then compares absolute factor determinants,
without requiring the centers to coincide. -/
namespace BlockFlow.Rbcd.Ellipsoid
open scoped RealInnerProductSpace
open MeasureTheory MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Sketch: Every unit witness attains an inner product at most
-- the norm of the pulled-back direction, by Cauchy-Schwarz.
theorem ellipsoid_support_le {c a x : E} {Q Qt : E →ₗ[ℝ] E}
    (hQ : Transpose Q Qt) (hx : x∈ellipsoid c Q) :
    ⟪a,x⟫≤⟪a,c⟫+‖Qt a‖ := by
  obtain ⟨y,hy,rfl⟩ := hx
  rw [inner_add_right, real_inner_comm (Q y) a, hQ y a]
  exact add_le_add le_rfl
    ((real_inner_le_norm y (Qt a)).trans
      (by simpa using mul_le_mul_of_nonneg_right hy (norm_nonneg (Qt a))))

-- Sketch: Write the point in the second factor's coordinates z.
-- Choose a support direction whose pullback is z itself. The
-- support inequality becomes ‖z‖²≤‖z‖, hence z is in the unit ball.
theorem ellipsoid_subset_of_support {c c' : E} {Q Qt T Tt : E →ₗ[ℝ] E}
    (hQ : Transpose Q Qt) (hT : Transpose T Tt)
    (hs : Function.Surjective T) (hst : Function.Surjective Tt)
    (h : ∀ a : E, ⟪a,c⟫+‖Qt a‖ ≤ ⟪a,c'⟫+‖Tt a‖) :
    ellipsoid c Q ⊆ ellipsoid c' T := by
  intro x hx
  obtain ⟨z,hz⟩ := hs (x-c')
  have he : x=c'+T z := by rw [hz]; abel
  obtain ⟨a,ha⟩ := hst z
  have hb := (ellipsoid_support_le (a:=a) hQ hx).trans (h a)
  rw [he,inner_add_right,real_inner_comm (T z) a,hT z a,ha,real_inner_self_eq_norm_sq] at hb
  refine ⟨z,?_,he⟩
  nlinarith [norm_nonneg z]

variable [FiniteDimensional ℝ E]

-- Sketch: Express each ellipsoid as a translated image of the
-- closed unit ball. Monotonicity and Haar scaling yield the
-- determinant comparison after cancelling the positive finite
-- measure of that same ball.
theorem ellipsoid_det_le {c c' : E} {Q T : E →ₗ[ℝ] E}
    (h : ellipsoid c Q ⊆ ellipsoid c' T) :
    |LinearMap.det Q|≤|LinearMap.det T| := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have affine_image (b : E) (A : E →ₗ[ℝ] E) :
      ellipsoid b A = (fun z : E => -b + z) ⁻¹' (A '' Metric.closedBall (0:E) 1) := by
    ext z
    change (∃ y : E, ‖y‖ ≤ 1 ∧ z = b + A y) ↔
      (∃ y : E, y∈Metric.closedBall (0:E) 1 ∧ A y = -b + z)
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, by simpa [Metric.mem_closedBall] using hy, by simp⟩
    · rintro ⟨y, hy, hy'⟩
      refine ⟨y, by simpa [Metric.mem_closedBall] using hy, ?_⟩
      rw [hy']
      simp
  have hμ : μ (ellipsoid c Q) ≤ μ (ellipsoid c' T) := measure_mono h
  have hpos : 0 < μ (Metric.closedBall (0:E) 1) :=
    (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hfinite : μ (Metric.closedBall (0:E) 1) < ⊤ :=
    (isCompact_closedBall _ _).measure_lt_top
  rw [affine_image c Q, affine_image c' T, measure_preimage_add, measure_preimage_add,
    μ.addHaar_image_linearMap, μ.addHaar_image_linearMap] at hμ
  rw [mul_comm (ENNReal.ofReal |LinearMap.det Q|),
    mul_comm (ENNReal.ofReal |LinearMap.det T|)] at hμ
  exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp
    ((ENNReal.mul_le_mul_iff_right hpos.ne' hfinite.ne).mp hμ)

end BlockFlow.Rbcd.Ellipsoid
