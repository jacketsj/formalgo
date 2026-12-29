import BlockFlow.Rbcd.Ellipsoid.Affine
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Determinant lower bound from a retained ball

Any ellipsoid containing a ball of positive radius has absolute
factor determinant at least the radius raised to the dimension.
Compare Haar measures of the ball and affine image of the unit
closed ball; the positive finite unit-ball measure cancels. -/
namespace BlockFlow.Rbcd.Ellipsoid
open MeasureTheory MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

-- Sketch: Express the affine ellipsoid as a translated linear
-- image. Haar measure is invariant under this translation and
-- scales under the linear factor by its absolute determinant.
-- The closed unit ball has strictly positive finite measure,
-- so monotonicity for the retained ball gives the inequality.
theorem retained_det {r : ℝ} (hr : 0 < r) {x c : E} {Q : E →ₗ[ℝ] E}
    (h : Metric.closedBall x r ⊆ ellipsoid c Q) :
    r ^ Module.finrank ℝ E ≤ |LinearMap.det Q| := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have he : ellipsoid c Q = (fun z : E => -c + z) ⁻¹' (Q '' Metric.closedBall (0:E) 1) := by
    ext z
    change (∃ y : E, ‖y‖ ≤ 1 ∧ z = c + Q y) ↔
      (∃ y : E, y∈Metric.closedBall (0:E) 1 ∧ Q y = -c + z)
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, by simpa [Metric.mem_closedBall] using hy, by simp⟩
    · rintro ⟨y, hy, hy'⟩
      refine ⟨y, by simpa [Metric.mem_closedBall] using hy, ?_⟩
      rw [hy']
      simp
  have hμ : μ (Metric.closedBall x r) ≤ μ (ellipsoid c Q) := measure_mono h
  have hpos : 0 < μ (Metric.closedBall (0:E) 1) :=
    (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hfinite : μ (Metric.closedBall (0:E) 1) < ⊤ :=
    (isCompact_closedBall _ _).measure_lt_top
  rw [μ.addHaar_closedBall' x hr.le, he, measure_preimage_add, μ.addHaar_image_linearMap] at hμ
  rw [mul_comm (ENNReal.ofReal (r ^ Module.finrank ℝ E)),
    mul_comm (ENNReal.ofReal |LinearMap.det Q|)] at hμ
  apply (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp
  exact (ENNReal.mul_le_mul_iff_right hpos.ne' hfinite.ne).mp hμ

end BlockFlow.Rbcd.Ellipsoid
