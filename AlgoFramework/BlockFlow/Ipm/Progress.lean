import BlockFlow.Core.System
import BlockFlow.Gen.Barrier

/-!
# The progress measure `J` (paper §2), task P3

`J(X) = ⟨∇ψ(X) − ∇ψ(X*), X − X*⟩` (`BlockInstance.Jmeas`) expands as
`Σ k_i j(X_i/X*_i) + τ (D_C(z,z*) + D_C(z*,z))`, where `D_C` is the Bregman divergence
of the total cost built from the **same** gradient parameter `gC`. Every term is
nonnegative when `gC` is a subgradient (convexity). Consequences: the barrier part of
`J` controls relative coordinate errors (via G2).

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Ipm.Progress

open BlockFlow Finset

variable (I : BlockInstance)

/-- Bregman divergence of the total cost, built from the gradient parameter `gC`:
`D_C(v, w) = C(v) − C(w) − ⟨gC w, v − w⟩`. -/
noncomputable def bregC (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (v w : Fin I.J → ℝ) : ℝ :=
  I.totalCost v - I.totalCost w - ∑ j, gC w j * (v j - w j)

/-- `gC` is a subgradient of the total cost on the nonnegative orthant: tangent planes at
nonnegative points lie below the cost at nonnegative points. -/
def IsSubgrad (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) : Prop :=
  ∀ v w : Fin I.J → ℝ, (∀ j, 0 ≤ v j) → (∀ j, 0 ≤ w j) →
    I.totalCost w + ∑ j, gC w j * (v j - w j) ≤ I.totalCost v

/-- The barrier part of `J`: `Σ k_i j(X_i / X*_i)`. -/
noncomputable def barrierPart (Xs X : I.Coord → ℝ) : ℝ :=
  ∑ i, I.mult i * Gen.Barrier.j (X i / Xs i)

variable {I}

/-- The `J` identity of paper §2. -/
theorem J_eq (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage) {Xs X : I.Coord → ℝ}
    (hXs : I.Pos Xs) (hX : I.Pos X) :
    I.Jmeas gC st Xs X = barrierPart I Xs X +
      st.tau * (bregC I gC (I.loadOf X) (I.loadOf Xs) + bregC I gC (I.loadOf Xs) (I.loadOf X)) := by
  have hflow : ∀ e : Fin I.m,
      (I.gradPsi gC st X (.inl e) - I.gradPsi gC st Xs (.inl e)) *
        (X (.inl e) - Xs (.inl e)) =
      I.mult (.inl e) * Gen.Barrier.j (X (.inl e) / Xs (.inl e)) := by
    intro e
    have hx : Xs (.inl e) ≠ 0 := ne_of_gt (hXs (.inl e))
    have hX0 : X (.inl e) ≠ 0 := ne_of_gt (hX (.inl e))
    simp only [BlockInstance.gradPsi, BlockInstance.mult, Gen.Barrier.j]
    field_simp [hx, hX0]
    ring
  have hslack : ∀ e : Fin I.m,
      (I.gradPsi gC st X (.inr (.inl e)) - I.gradPsi gC st Xs (.inr (.inl e))) *
        (X (.inr (.inl e)) - Xs (.inr (.inl e))) =
      I.mult (.inr (.inl e)) * Gen.Barrier.j (X (.inr (.inl e)) / Xs (.inr (.inl e))) := by
    intro e
    have hx : Xs (.inr (.inl e)) ≠ 0 := ne_of_gt (hXs (.inr (.inl e)))
    have hX0 : X (.inr (.inl e)) ≠ 0 := ne_of_gt (hX (.inr (.inl e)))
    simp only [BlockInstance.gradPsi, BlockInstance.mult, Gen.Barrier.j]
    field_simp [hx, hX0]
    ring
  have hload : ∀ j : Fin I.J,
      (I.gradPsi gC st X (.inr (.inr j)) - I.gradPsi gC st Xs (.inr (.inr j))) *
        (X (.inr (.inr j)) - Xs (.inr (.inr j))) =
      I.mult (.inr (.inr j)) * Gen.Barrier.j (X (.inr (.inr j)) / Xs (.inr (.inr j))) +
        st.tau * ((gC (I.loadOf X) j - gC (I.loadOf Xs) j) *
          (I.loadOf X j - I.loadOf Xs j)) := by
    intro j
    have hx : Xs (.inr (.inr j)) ≠ 0 := ne_of_gt (hXs (.inr (.inr j)))
    have hX0 : X (.inr (.inr j)) ≠ 0 := ne_of_gt (hX (.inr (.inr j)))
    simp only [BlockInstance.gradPsi, BlockInstance.mult, Gen.Barrier.j, BlockInstance.loadOf]
    field_simp [hx, hX0]
    ring
  have hbreg : bregC I gC (I.loadOf X) (I.loadOf Xs) +
      bregC I gC (I.loadOf Xs) (I.loadOf X) =
      ∑ j, (gC (I.loadOf X) j - gC (I.loadOf Xs) j) *
        (I.loadOf X j - I.loadOf Xs j) := by
    set v := I.loadOf X
    set w := I.loadOf Xs
    have h1 : bregC I gC v w = I.totalCost v - I.totalCost w -
        ∑ j, gC w j * (v j - w j) := rfl
    have h2 : bregC I gC w v = I.totalCost w - I.totalCost v -
        ∑ j, gC v j * (w j - v j) := rfl
    have h3 : (∑ j, gC v j * (w j - v j)) = - ∑ j, gC v j * (v j - w j) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have h4 : (∑ j, (gC v j - gC w j) * (v j - w j)) =
        (∑ j, gC v j * (v j - w j)) - (∑ j, gC w j * (v j - w j)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [h1, h2, h3, h4]
    ring
  unfold BlockInstance.Jmeas barrierPart
  simp only [Fintype.sum_sum_type]
  rw [Finset.sum_congr rfl (fun e _ => hflow e)]
  rw [Finset.sum_congr rfl (fun e _ => hslack e)]
  rw [Finset.sum_congr rfl (fun j _ => hload j)]
  rw [Finset.sum_add_distrib]
  rw [← Finset.mul_sum]
  rw [hbreg]
  ring

theorem bregC_nonneg {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} (hg : IsSubgrad I gC)
    {v w : Fin I.J → ℝ} (hv : ∀ j, 0 ≤ v j) (hw : ∀ j, 0 ≤ w j) : 0 ≤ bregC I gC v w := by
  unfold bregC
  have h := hg v w hv hw
  linarith

theorem barrierPart_nonneg {Xs X : I.Coord → ℝ} (hXs : I.Pos Xs) (hX : I.Pos X) :
    0 ≤ barrierPart I Xs X := by
  unfold barrierPart
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (le_of_lt (I.mult_pos i))
    (Gen.Barrier.j_nonneg (div_pos (hX i) (hXs i)))

/-- The barrier part is at most `J`. -/
theorem barrierPart_le_J {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} (hg : IsSubgrad I gC)
    (st : I.Stage) (hτ : 0 ≤ st.tau) {Xs X : I.Coord → ℝ} (hXs : I.Pos Xs) (hX : I.Pos X) :
    barrierPart I Xs X ≤ I.Jmeas gC st Xs X := by
  rw [J_eq gC st hXs hX]
  have hb1 : 0 ≤ bregC I gC (I.loadOf X) (I.loadOf Xs) :=
    bregC_nonneg hg (fun j => le_of_lt (hX (.inr (.inr j))))
      (fun j => le_of_lt (hXs (.inr (.inr j))))
  have hb2 : 0 ≤ bregC I gC (I.loadOf Xs) (I.loadOf X) :=
    bregC_nonneg hg (fun j => le_of_lt (hXs (.inr (.inr j))))
      (fun j => le_of_lt (hX (.inr (.inr j))))
  nlinarith [mul_nonneg hτ (add_nonneg hb1 hb2)]

/-- The cost part is at most `J`: `τ D_C(z*, z) ≤ J` (paper L3.3 uses `τ D_C(z,z*) ≤ J`). -/
theorem tau_breg_le_J {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} (hg : IsSubgrad I gC)
    (st : I.Stage) (hτ : 0 ≤ st.tau) {Xs X : I.Coord → ℝ} (hXs : I.Pos Xs) (hX : I.Pos X) :
    st.tau * bregC I gC (I.loadOf X) (I.loadOf Xs) ≤ I.Jmeas gC st Xs X ∧
      st.tau * bregC I gC (I.loadOf Xs) (I.loadOf X) ≤ I.Jmeas gC st Xs X := by
  have hB : 0 ≤ barrierPart I Xs X := barrierPart_nonneg hXs hX
  have hb1 : 0 ≤ bregC I gC (I.loadOf X) (I.loadOf Xs) :=
    bregC_nonneg hg (fun j => le_of_lt (hX (.inr (.inr j))))
      (fun j => le_of_lt (hXs (.inr (.inr j))))
  have hb2 : 0 ≤ bregC I gC (I.loadOf Xs) (I.loadOf X) :=
    bregC_nonneg hg (fun j => le_of_lt (hXs (.inr (.inr j))))
      (fun j => le_of_lt (hX (.inr (.inr j))))
  rw [J_eq gC st hXs hX]
  constructor <;> nlinarith [mul_nonneg hτ hb1, mul_nonneg hτ hb2]

/-- Relative closeness (paper L3.3, first bound): `Σ k_i |1 − X*_i / X_i| ≤ Γ + √(ν Γ)`. -/
theorem rel_close {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} (hg : IsSubgrad I gC)
    (st : I.Stage) (hτ : 0 ≤ st.tau) {Xs X : I.Coord → ℝ} (hXs : I.Pos Xs) (hX : I.Pos X)
    {Γ : ℝ} (hJ : I.Jmeas gC st Xs X ≤ Γ) :
    ∑ i, I.mult i * |1 - Xs i / X i| ≤ Γ + Real.sqrt (I.nu * Γ) := by
  have hbar : ∑ i, I.mult i * Gen.Barrier.j (X i / Xs i) ≤ Γ := by
    have h := barrierPart_le_J hg st hτ hXs hX
    unfold barrierPart at h
    exact le_trans h hJ
  have h := Gen.Barrier.sum_mul_abs_one_sub_inv_le (k := I.mult) (X := X) (Xs := Xs)
    (Γ := Γ) (fun i => le_of_lt (I.mult_pos i)) hX hXs hbar
  rw [I.sum_mult] at h
  exact h

end BlockFlow.Ipm.Progress
