import BlockFlow.Rbcd.Ellipsoid.Central

/-! # Affine ellipsoids and update in original coordinates

The central cut transports through any linear ellipsoid factor.
A transpose factor identifies the pulled-back normal, so this
also applies to the usual symmetric positive definite shape matrix
when a factor of that matrix is chosen. -/
namespace BlockFlow.Rbcd.Ellipsoid
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ellipsoid (c : E) (Q : E →ₗ[ℝ] E) : Set E :=
  {x | ∃ y : E, ‖y‖ ≤ 1 ∧ x = c + Q y}

noncomputable def newCenter (d : ℝ) (c : E) (Q : E →ₗ[ℝ] E) (u : E) : E :=
  c + Q (shift d u)

noncomputable def newFactor (d : ℝ) (Q : E →ₗ[ℝ] E) (u : E) : E →ₗ[ℝ] E :=
  Q.comp (stretch d u)

-- Sketch: Pull the central halfspace back to the original unit
-- ball, apply its explicit transformed witness, and push forward
-- through the same affine map.
theorem affine_contains {d : ℝ} (hd : 2 ≤ d) (c a : E) (Q : E →ₗ[ℝ] E)
    {u : E} (hu : ‖u‖ = 1) {σ : ℝ} (hσ : 0 < σ)
    (hdual : ∀ y : E, ⟪a, Q y⟫ = σ*⟪u, y⟫) :
    ellipsoid c Q ∩ {x | ⟪a, x - c⟫ ≤ 0} ⊆ ellipsoid (newCenter d c Q u) (newFactor d Q u) := by
  rintro x ⟨⟨y, hy, rfl⟩, hycut⟩
  change ⟪a, c + Q y - c⟫ ≤ 0 at hycut
  have hh : ⟪a, Q y⟫ ≤ 0 := by simpa only [add_sub_cancel_left] using hycut
  rw [hdual] at hh
  have hn : ⟪u, y⟫ ≤ 0 := by by_contra! h; exact (not_lt_of_ge hh) (mul_pos hσ h)
  obtain ⟨z, hz, he⟩ := central_contains hd hu hy hn
  refine ⟨z, hz, ?_⟩
  change c + Q y = c + Q (shift d u) + Q (stretch d u z)
  rw [he, map_add, add_assoc]

/-- A transpose factor, given by its inner-product identity. This
avoids imposing an arbitrary choice of matrix square root. -/
def Transpose (Q Qt : E →ₗ[ℝ] E) : Prop := ∀ x y, ⟪Q x, y⟫ = ⟪x, Qt y⟫

noncomputable def normal (Qt : E →ₗ[ℝ] E) (a : E) : E := ‖Qt a‖⁻¹ • Qt a

-- Sketch: The nonzero pullback has unit normalization and the
-- original duality gives the positive multiple of the cut test.
theorem normal_unit (Qt : E →ₗ[ℝ] E) {a : E} (ha : Qt a ≠ 0) : ‖normal Qt a‖ = 1 := by
  unfold normal
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖Qt a‖⁻¹),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]

theorem normal_scale (Qt : E →ₗ[ℝ] E) {a : E} (ha : Qt a ≠ 0) :
    Qt a = ‖Qt a‖ • normal Qt a := by
  unfold normal
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha), one_smul]

-- Sketch: The transpose of the ellipsoid factor determines the
-- actual normalized direction for every nontrivial pulled-back cut.
theorem transpose_contains {d : ℝ} (hd : 2 ≤ d) (c a : E) (Q Qt : E →ₗ[ℝ] E)
    (hQ : Transpose Q Qt) (ha : Qt a ≠ 0) :
    ellipsoid c Q ∩ {x | ⟪a, x - c⟫ ≤ 0} ⊆
      ellipsoid (newCenter d c Q (normal Qt a)) (newFactor d Q (normal Qt a)) := by
  apply affine_contains hd c a Q (normal_unit Qt ha) (norm_pos_iff.mpr ha)
  intro y
  calc
    _ = ⟪Q y, a⟫ := real_inner_comm _ _
    _ = ⟪y, Qt a⟫ := hQ y a
    _ = ⟪y, ‖Qt a‖ • normal Qt a⟫ := congrArg (fun v : E => ⟪y, v⟫) (normal_scale Qt ha)
    _ = _ := by rw [real_inner_smul_right, real_inner_comm (normal Qt a) y]

end BlockFlow.Rbcd.Ellipsoid
