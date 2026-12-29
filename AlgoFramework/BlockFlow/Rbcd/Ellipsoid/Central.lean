import BlockFlow.Rbcd.Ellipsoid.CentralScalar
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Module

/-! # Unit-ball central cuts

Work in an arbitrary real inner-product space. The dimension
parameter is the one used by the update. Separating the component
parallel to a unit cut normal makes the containment proof independent
of a basis, with the actual transformed witness explicit. -/
namespace BlockFlow.Rbcd.Ellipsoid
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal projection onto the span of a unit vector. -/
noncomputable def projection (u : E) : E →ₗ[ℝ] E where
  toFun x := ⟪u, x⟫ • u
  map_add' x y := by rw [inner_add_right, add_smul]
  map_smul' r x := by simp [real_inner_smul_right, smul_smul]

/-- Component orthogonal to the cut normal. -/
noncomputable def transverse (u : E) : E →ₗ[ℝ] E := LinearMap.id - projection u

/-- Linear part of the exact central-cut affine transformation. -/
noncomputable def stretch (d : ℝ) (u : E) : E →ₗ[ℝ] E :=
  parallel d • projection u + perpendicular d • transverse u

noncomputable def shift (d : ℝ) (u : E) : E := (-1 / (d + 1)) • u

theorem projection_apply (u x : E) : projection u x = ⟪u, x⟫ • u := rfl
theorem transverse_apply (u x : E) : transverse u x = x - ⟪u, x⟫ • u := rfl

theorem stretch_apply (d : ℝ) (u x : E) :
    stretch d u x = (parallel d * ⟪u, x⟫) • u + perpendicular d • transverse u x := by
  simp [stretch, projection_apply, smul_smul]

-- Sketch: The transverse component has zero inner product with
-- the unit normal, so this is an orthogonal decomposition.
theorem inner_transverse {u : E} (hu : ‖u‖ = 1) (x : E) :
    ⟪u, transverse u x⟫ = 0 := by
  rw [transverse_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
  ring

theorem split_vector (u x : E) : ⟪u, x⟫ • u + transverse u x = x := by
  rw [transverse_apply]
  abel

-- Sketch: Pythagoras on the orthogonal parallel/transverse
-- decomposition of the original vector.
theorem split_norm_sq {u : E} (hu : ‖u‖ = 1) (x : E) :
    ‖x‖ ^ 2 = ⟪u, x⟫ ^ 2 + ‖transverse u x‖ ^ 2 := by
  have h := norm_add_sq_real (⟪u, x⟫ • u) (transverse u x)
  rw [split_vector, real_inner_smul_left, inner_transverse hu, norm_smul, hu] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

/-- Inverse coordinates in the new ellipsoid, obtained by
subtracting the shifted center and rescaling the two eigenspaces. -/
noncomputable def witness (d : ℝ) (u x : E) : E :=
  (((d + 1) * ⟪u, x⟫ + 1) / d) • u + (Real.sqrt (d ^ 2 - 1) / d) • transverse u x

-- Sketch: Orthogonality makes the witness's squared norm the sum
-- of its parallel and perpendicular squares. The half-ball cut
-- bounds the parallel coefficient in [-1,0].
theorem witness_norm_le {d : ℝ} (hd : 2 ≤ d) {u x : E} (hu : ‖u‖ = 1)
    (hx : ‖x‖ ≤ 1) (hcut : ⟪u, x⟫ ≤ 0) : ‖witness d u x‖ ≤ 1 := by
  let r := ⟪u, x⟫
  let v := transverse u x
  have hsplit : ‖x‖ ^ 2 = r ^ 2 + ‖v‖ ^ 2 := split_norm_sq hu x
  have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hr : -1 ≤ r := by
    have h := abs_real_inner_le_norm u x
    rw [hu, one_mul] at h
    exact (neg_le_of_abs_le (h.trans hx))
  have hs : ‖v‖ ^ 2 ≤ 1 - r ^ 2 := by linarith
  have hbound := central_quadratic hd hr hcut hs
  have he : ‖witness d u x‖ ^ 2 = (((d + 1) * r + 1) ^ 2 + (d ^ 2 - 1) * ‖v‖ ^ 2) / d ^ 2 := by
    have h := norm_add_sq_real ((((d + 1) * r + 1) / d) • u) ((Real.sqrt (d ^ 2 - 1) / d) • v)
    rw [real_inner_smul_left, real_inner_smul_right, show ⟪u, v⟫ = 0 from inner_transverse hu x,
      norm_smul, norm_smul, hu] at h
    change ‖witness d u x‖ ^ 2 = _ at h
    rw [h]
    simp only [Real.norm_eq_abs, mul_one, mul_zero, add_zero, mul_pow, sq_abs, div_pow,
      Real.sq_sqrt (by nlinarith : 0 ≤ d ^ 2 - 1)]
    have hd' : d ≠ 0 := by linarith
    field_simp
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (1:ℝ))).mp
  rw [he, one_pow]
  exact hbound

-- Sketch: Recover the witness's two components. Rescaling back
-- cancels the positive perpendicular square root and the parallel
-- shift exactly.
theorem witness_recovers {d : ℝ} (hd : 2 ≤ d) {u x : E} (hu : ‖u‖ = 1) :
    shift d u + stretch d u (witness d u x) = x := by
  let r := ⟪u, x⟫
  let p := ((d + 1) * r + 1) / d
  let q := Real.sqrt (d ^ 2 - 1) / d
  have hp : ⟪u, witness d u x⟫ = p := by
    rw [witness, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_transverse hu,
      real_inner_self_eq_norm_sq, hu]
    unfold p r
    ring
  have hq : transverse u (witness d u x) = q • transverse u x := by
    rw [transverse_apply, hp]
    change p • u + q • transverse u x - p • u = _
    abel
  have hn : d ≠ 0 := by linarith
  have hm : d + 1 ≠ 0 := by linarith
  have hs : Real.sqrt (d ^ 2 - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by nlinarith))
  have hparallel : parallel d * p = r + 1 / (d + 1) := by unfold parallel p; field_simp
  have hperp : perpendicular d * q = 1 := by unfold perpendicular q; field_simp
  rw [stretch_apply, hp, hq, hparallel, smul_smul, hperp, one_smul, shift, add_smul]
  have hcancel : (-1 / (d + 1)) • u + (1 / (d + 1)) • u = 0 := by module
  rw [← add_assoc, show (-1 / (d + 1)) • u + (r • u + (1 / (d + 1)) • u) = r • u by
    rw [← add_assoc, add_comm ((-1 / (d + 1)) • u), add_assoc, hcancel, add_zero]]
  exact split_vector u x

-- Sketch: The explicit inverse coordinates have norm at most
-- one and reproduce every point of the retained half ball.
theorem central_contains {d : ℝ} (hd : 2 ≤ d) {u x : E} (hu : ‖u‖ = 1)
    (hx : ‖x‖ ≤ 1) (hc : ⟪u, x⟫ ≤ 0) :
    ∃ y : E, ‖y‖ ≤ 1 ∧ x = shift d u + stretch d u y :=
  ⟨witness d u x, witness_norm_le hd hu hx hc, (witness_recovers hd hu).symm⟩

end BlockFlow.Rbcd.Ellipsoid
