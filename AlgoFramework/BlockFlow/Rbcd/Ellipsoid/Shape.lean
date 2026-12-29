import BlockFlow.Rbcd.Ellipsoid.Affine

/-! # Exact shape and center formulas

The factor representation yields the shape operator P = QQᵀ.
After a central cut the stretch is self-adjoint. Its square has
one parallel eigenvalue and the common perpendicular eigenvalue;
this gives the rank-one correction of the usual matrix formula. -/
namespace BlockFlow.Rbcd.Ellipsoid
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Sketch: Both summands of the stretch are symmetric rank-one
-- and orthogonal-complement projections (scalar multiples).
theorem stretch_transpose (d : ℝ) (u : E) : Transpose (stretch d u) (stretch d u) := by
  intro x y
  rw [stretch_apply, stretch_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    transverse_apply, transverse_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm u x]
  ring

-- Sketch: The two orthogonal components are each scaled twice.
-- The parallel squared radius differs from the perpendicular
-- squared radius by exactly the central rank-one factor.
theorem stretch_square {d : ℝ} (hd : 2 ≤ d) {u : E} (hu : ‖u‖ = 1) (x : E) :
    stretch d u (stretch d u x) =
      (d ^ 2 / (d ^ 2 - 1)) • (x - (2 / (d + 1) * ⟪u, x⟫) • u) := by
  have hp : ⟪u, stretch d u x⟫ = parallel d * ⟪u, x⟫ := by
    rw [stretch_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_transverse hu, real_inner_self_eq_norm_sq, hu]
    ring
  have ht : transverse u (stretch d u x) = perpendicular d • transverse u x := by
    rw [transverse_apply, hp, stretch_apply]
    abel
  rw [stretch_apply, hp, ht, smul_smul,
    show parallel d * (parallel d * ⟪u, x⟫) = parallel d ^ 2 * ⟪u, x⟫ by ring,
    show perpendicular d * perpendicular d = perpendicular d ^ 2 by ring,
    parallel_sq hd, perpendicular_sq hd, transverse_apply]
  module

/-- Shape operator corresponding to a factor and its transpose. -/
noncomputable def shape (Q Qt : E →ₗ[ℝ] E) : E →ₗ[ℝ] E := Q.comp Qt

noncomputable def newTranspose (d : ℝ) (Qt : E →ₗ[ℝ] E) (u : E) : E →ₗ[ℝ] E :=
  (stretch d u).comp Qt

theorem new_transpose (d : ℝ) (u : E) {Q Qt : E →ₗ[ℝ] E} (hQ : Transpose Q Qt) :
    Transpose (newFactor d Q u) (newTranspose d Qt u) := by
  intro x y
  change ⟪Q (stretch d u x), y⟫ = ⟪x, stretch d u (Qt y)⟫
  rw [hQ, stretch_transpose d u]

/-- Squared magnitude of the normal in the old shape. -/
noncomputable def cutMass (Q Qt : E →ₗ[ℝ] E) (a : E) := ⟪a, shape Q Qt a⟫

-- Sketch: P = QQᵀ makes t the squared norm of the pulled-back
-- normal. The transpose identity yields the first equality.
theorem cutMass_eq {Q Qt : E →ₗ[ℝ] E} (hQ : Transpose Q Qt) (a : E) :
    cutMass Q Qt a = ‖Qt a‖ ^ 2 := by
  unfold cutMass
  change ⟪a, Q (Qt a)⟫ = _
  rw [real_inner_comm (Q (Qt a)) a, hQ, real_inner_self_eq_norm_sq]

theorem cutMass_pos {Q Qt : E →ₗ[ℝ] E} (hQ : Transpose Q Qt) {a : E} (ha : Qt a ≠ 0) :
    0 < cutMass Q Qt a := by rw [cutMass_eq hQ]; exact sq_pos_of_pos (norm_pos_iff.mpr ha)

-- Sketch: The shifted center moves along Pa, rescaled by
-- (d+1) times the positive square root of the cut mass.
theorem center_formula {d : ℝ} (hd : 2 ≤ d) (c a : E)
    {Q Qt : E →ₗ[ℝ] E} (hQ : Transpose Q Qt) (ha : Qt a ≠ 0) :
    newCenter d c Q (normal Qt a) =
      c - (1 / ((d + 1) * Real.sqrt (cutMass Q Qt a))) • shape Q Qt a := by
  rw [cutMass_eq hQ, Real.sqrt_sq (norm_nonneg _)]
  unfold newCenter shift normal
  change c + Q ((-1 / (d + 1)) • (‖Qt a‖⁻¹ • Qt a)) = c - (1 / ((d + 1) * ‖Qt a‖)) • Q (Qt a)
  rw [smul_smul, map_smul]
  have hd' : d + 1 ≠ 0 := by linarith
  have hn := norm_ne_zero_iff.mpr ha
  have hcoef : (-1 / (d + 1)) * ‖Qt a‖⁻¹ = -(1 / ((d + 1) * ‖Qt a‖)) := by field_simp
  rw [hcoef, neg_smul, sub_eq_add_neg]

-- Sketch: Apply the squared stretch between the original factor
-- and its transpose. Substituting the normalized pulled-back
-- normal yields P' = d²/(d²−1) (P − 2Pa(Pa)ᵀ/((d+1)t)).
theorem shape_formula {d : ℝ} (hd : 2 ≤ d) (a x : E)
    {Q Qt : E →ₗ[ℝ] E} (hQ : Transpose Q Qt) (ha : Qt a ≠ 0) :
    shape (newFactor d Q (normal Qt a)) (newTranspose d Qt (normal Qt a)) x =
      (d ^ 2 / (d ^ 2 - 1)) • (shape Q Qt x-
        (2 * ⟪shape Q Qt a, x⟫ / ((d + 1) * cutMass Q Qt a)) • shape Q Qt a) := by
  let u := normal Qt a
  let σ := ‖Qt a‖
  have hn : σ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hd' : d + 1 ≠ 0 := by linarith
  have hPa : shape Q Qt a = σ • Q u := by
    change Q (Qt a) = _
    exact (congrArg Q (normal_scale Qt ha)).trans (map_smul Q σ u)
  have hm : ⟪shape Q Qt a, x⟫ = σ*⟪u, Qt x⟫ := by rw [hPa, real_inner_smul_left, hQ]
  have hrank : (2 * ⟪shape Q Qt a, x⟫ / ((d + 1) * cutMass Q Qt a)) • shape Q Qt a =
      (2 / (d + 1) * ⟪u, Qt x⟫) • Q u := by
    rw [hm, hPa, cutMass_eq hQ, smul_smul]
    change ((2 * (σ*⟪u, Qt x⟫) / ((d + 1) * σ^2)) * σ) • Q u = _
    congr 1
    field_simp
  change Q (stretch d u (stretch d u (Qt x))) = _
  rw [stretch_square hd (normal_unit Qt ha), map_smul, map_sub, map_smul, hrank]
  rfl

end BlockFlow.Rbcd.Ellipsoid
