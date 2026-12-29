import BlockFlow.Rbcd.Ellipsoid.Count

/-! Exact local ellipsoid state for a central-cut controller. The
factor and its transpose are updated together, and preservation
of a positive-radius ball establishes invertibility before each
accepted cut. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure State (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  center : E
  factor : E →ₗ[ℝ] E
  transpose : E →ₗ[ℝ] E

def State.Valid (s : State E) (u : E) (r : ℝ) : Prop :=
  Transpose s.factor s.transpose ∧ Metric.closedBall u r ⊆ ellipsoid s.center s.factor

noncomputable def start (c : E) (R : ℝ) : State E :=
  ⟨c,R • LinearMap.id,R • LinearMap.id⟩

-- Sketch: A starting ball is exactly the affine image under its
-- positive-radius scalar factor, with the same transpose.
theorem start_ball (c : E) {R : ℝ} (hR : 0<R) :
    ellipsoid (start c R).center (start c R).factor=Metric.closedBall c R := by
  ext z
  change (∃ y : E, ‖y‖≤1 ∧ z=c+R • y) ↔ dist z c≤R
  rw [dist_eq_norm]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hR]
    nlinarith [mul_le_mul_of_nonneg_left hy hR.le]
  · intro hz
    refine ⟨R⁻¹ • (z-c),?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
      calc
        _ ≤ R⁻¹*R := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hR.le)
        _ = 1 := inv_mul_cancel₀ hR.ne'
    · rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
      abel

theorem start_valid (c u : E) {R r : ℝ} (hR : 0<R)
    (h : Metric.closedBall u r ⊆ Metric.closedBall c R) :
    (start c R).Valid u r := by
  constructor
  · intro a b
    change ⟪R • a,b⟫=⟪a,R • b⟫
    rw [real_inner_smul_left,real_inner_smul_right]
  · rwa [start_ball c hR]

variable [FiniteDimensional ℝ E]

-- Sketch: A retained ball rules out a singular factor, by
-- determinant scaling. The determinant of the starting scalar
-- factor also gives the exact initial volume allowance.
theorem start_det (c : E) {R : ℝ} (hR : 0<R) :
    |LinearMap.det (start c R).factor|=R^Module.finrank ℝ E := by
  change |LinearMap.det (R • (LinearMap.id : E →ₗ[ℝ] E))|=_
  rw [LinearMap.det_smul,LinearMap.det_id,mul_one,abs_of_nonneg (pow_nonneg hR.le _)]

-- Sketch: A nonzero cut normal remains nonzero under the
-- transpose of any factor containing a positive-radius ball.
-- Surjectivity of the invertible factor rules out a nonzero
-- vector orthogonal to its full image.
theorem pullback_ne_zero {s : State E} {u : E} {r : ℝ} (hr : 0<r)
    (hs : s.Valid u r) {a : E} (ha : a≠0) : s.transpose a≠0 := by
  have hd := retained_det hr hs.2
  have hdet : LinearMap.det s.factor≠0 := by
    intro he
    rw [he,abs_zero] at hd
    exact (not_lt_of_ge hd) (pow_pos hr _)
  let eqv := s.factor.equivOfDetNeZero hdet
  obtain ⟨y,hy⟩ := eqv.surjective a
  have hya : s.factor y=a := hy
  intro hz
  have hh := hs.1 y a
  rw [hya,hz,inner_zero_right,real_inner_self_eq_norm_sq] at hh
  exact ha (norm_eq_zero.mp (sq_eq_zero_iff.mp hh))

noncomputable def advance (s : State E) (a : E) : State E :=
  let d : ℝ := Module.finrank ℝ E
  let u := normal s.transpose a
  ⟨newCenter d s.center s.factor u,newFactor d s.factor u,newTranspose d s.transpose u⟩

-- Sketch: The actual update is the proved central-cut transform.
-- Its normalized pullback is unit, and the transpose relation
-- and retained-ball invariant survive.
theorem advance_valid {s : State E} {u a : E} {r : ℝ} (hr : 0<r)
    (hd : 2≤Module.finrank ℝ E) (hs : s.Valid u r) (ha : a≠0)
    (hc : Metric.closedBall u r ⊆ {x | ⟪a,x-s.center⟫≤0}) :
    (advance s a).Valid u r ∧
      |LinearMap.det (advance s a).factor|≤
        Real.exp (-1/(2*((Module.finrank ℝ E:ℝ)+1)))*|LinearMap.det s.factor| := by
  have hn := pullback_ne_zero hr hs ha
  have hd' : 2≤(Module.finrank ℝ E:ℝ) := by exact_mod_cast hd
  refine ⟨⟨new_transpose _ _ hs.1,?_⟩,factor_progress s.factor (normal_unit s.transpose hn) hd⟩
  exact (Set.subset_inter hs.2 hc).trans
    (transpose_contains hd' s.center a s.factor s.transpose hs.1 hn)

end BlockFlow.Rbcd.Ellipsoid.Solver
