import BlockFlow.Rbcd.Ellipsoid.Determinant

/-! # A sequence of central cuts

Tracking a fixed set S through the actual affine updates gives both
containment and exponential determinant decay, even for adaptive cuts.
-/
namespace BlockFlow.Rbcd.Ellipsoid

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The cutting halfspace contains S and the next ellipsoid is exactly
the affine update using its normalized pullback. -/
def Step (S : Set E) (c : E) (Q : E →ₗ[ℝ] E) (c' : E) (Q' : E →ₗ[ℝ] E) : Prop :=
  ∃ a Qt, Transpose Q Qt ∧ Qt a ≠ 0 ∧ S ⊆ {x | ⟪a,x-c⟫ ≤ 0} ∧
    c' = newCenter (Module.finrank ℝ E) c Q (normal Qt a) ∧
    Q' = newFactor (Module.finrank ℝ E) Q (normal Qt a)

-- Sketch: Use halfspace containment at each step and multiply the
-- determinant bound, adding one more copy of the exponent.
theorem iterate {S : Set E} (hd : 2 ≤ Module.finrank ℝ E)
    (c : ℕ → E) (Q : ℕ → E →ₗ[ℝ] E) (h₀ : S ⊆ ellipsoid (c 0) (Q 0))
    (k : ℕ) (hs : ∀ i < k, Step S (c i) (Q i) (c (i + 1)) (Q (i + 1))) :
    S ⊆ ellipsoid (c k) (Q k) ∧
      |LinearMap.det (Q k)| ≤
        Real.exp (-(k : ℝ) / (2 * ((Module.finrank ℝ E : ℝ) + 1))) * |LinearMap.det (Q 0)| := by
  induction k with
  | zero => exact ⟨h₀, by simp⟩
  | succ k ih =>
    obtain ⟨hin, hvol⟩ := ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    obtain ⟨a,Qt,ht,ha,hcut,hc,hq⟩ := hs k (Nat.lt_succ_self _)
    rw [hc, hq]
    constructor
    · have hd' : 2 ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hd
      exact (Set.subset_inter hin hcut).trans (transpose_contains hd' _ a _ Qt ht ha)
    · apply (factor_progress (Q k) (normal_unit Qt ha) hd).trans
      apply (mul_le_mul_of_nonneg_left hvol (Real.exp_pos _).le).trans
      rw [← mul_assoc, ← Real.exp_add, Nat.cast_succ]
      exact le_of_eq (by congr 2; ring)

end BlockFlow.Rbcd.Ellipsoid
