import BlockFlow.Approx.CMGSparseSplitChoice
import BlockFlow.Approx.CMGSplit

/-!
# Deterministic scalar projection split

Compute a weighted scalar mean, center the coordinates, and choose
an orientation by comparing the negative energy against half the
total energy. The squared-threshold choice returns the two sets
used by the round. Its separator and matrix relation are proof
witnesses, not part of the scalar cut data used by the fair oracle.
-/

namespace BlockFlow.Approx

open Finset

variable {V : Type*} [DecidableEq V]

/-- Weighted scalar mean used by the partition. -/
noncomputable def rstMean (A : Finset V) (d p : V → ℝ) : ℝ :=
  (∑ v ∈ A, d v * p v) / rstMass A d

-- Sketch: After subtracting the weighted mean, the two numerator terms
-- cancel because the total weight is nonzero.
omit [DecidableEq V] in
theorem rstMean_centered (A : Finset V) (d p : V → ℝ) (hS : 0 < rstMass A d) :
    ∑ v ∈ A, d v * (p v - rstMean A d p) = 0 := by
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul]
  change (∑ v ∈ A, d v * p v) - rstMass A d * rstMean A d p = 0
  unfold rstMean
  field_simp [hS.ne']; ring

-- Sketch: Terms at zero contribute no energy; positive and negative
-- terms are assigned to their respective disjoint sums.
omit [DecidableEq V] in
theorem rstEnergy_split (A : Finset V) (d q : V → ℝ) :
    rstEnergy A d q = rstEnergy (A.filter fun v => q v < 0) d q +
      rstEnergy (A.filter fun v => 0 < q v) d q := by
  unfold rstEnergy
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rcases lt_trichotomy (q v) 0 with hn | hz | hp
  · simp [hn, not_lt_of_ge hn.le]
  · simp [hz]
  · simp [hp, not_lt_of_ge hp.le]

-- Sketch: Squared coordinates are unchanged under reflection.
omit [DecidableEq V] in
theorem rstEnergy_neg (A : Finset V) (d q : V → ℝ) :
    rstEnergy A d (fun v => -q v) = rstEnergy A d q := by
  unfold rstEnergy
  simp only [neg_sq]

-- Sketch: Reflecting a separator swaps the two order cases and leaves
-- squared distances and energy unchanged.
omit [DecidableEq V] in
theorem RSTSplitSpec.reflect {A L Rt : Finset V} {d q : V → ℝ} {η : ℝ}
    (h : RSTSplitSpec A d (fun v => -q v) 0 L Rt η) : RSTSplitSpec A d q 0 L Rt (-η) := by
  refine ⟨h.left_sub, h.right_sub, h.disjoint, ?_, h.half, ?_, ?_⟩
  · rcases h.separated with hp | hp
    · exact Or.inr (fun u hu v hv => ⟨by linarith [(hp u hu v hv).2],
        by linarith [(hp u hu v hv).1]⟩)
    · exact Or.inl (fun u hu v hv => ⟨by linarith [(hp u hu v hv).2],
        by linarith [(hp u hu v hv).1]⟩)
  · intro u hu
    have hh := h.deviation u hu
    simp only [sub_zero, neg_sq] at hh ⊢
    rwa [show (-q u - η) ^ 2 = (q u - -η) ^ 2 by ring] at hh
  · simpa only [sub_zero, rstEnergy_neg] using h.energy

-- Sketch: Translating the centered separator back by μ preserves order
-- and the two squared-distance expressions.
omit [DecidableEq V] in
theorem RSTSplitSpec.translate {A L Rt : Finset V} {d p : V → ℝ} {μ η : ℝ}
    (h : RSTSplitSpec A d (fun v => p v - μ) 0 L Rt η) :
    RSTSplitSpec A d p μ L Rt (η + μ) := by
  refine ⟨h.left_sub, h.right_sub, h.disjoint, ?_, h.half, ?_, ?_⟩
  · rcases h.separated with hp | hp
    · exact Or.inl (fun u hu v hv => ⟨by linarith [(hp u hu v hv).1],
        by linarith [(hp u hu v hv).2]⟩)
    · exact Or.inr (fun u hu v hv => ⟨by linarith [(hp u hu v hv).1],
        by linarith [(hp u hu v hv).2]⟩)
  · intro u hu
    have hh := h.deviation u hu
    simp only [sub_zero] at hh
    rwa [show (p u - μ - η) ^ 2 = (p u - (η + μ)) ^ 2 by ring] at hh
  · simpa only [sub_zero] using h.energy

/-- The deterministic scalar split uses a constant number of weighted scans
and pointwise predicates. Both orientations reuse the same mass and energy. -/
noncomputable def rstScalarCut (A : Finset V) (d p : V → ℝ) : RSTCut V :=
  let S := rstMass A d
  let μ := rstMean A d p
  let q := fun v => p v - μ
  let Q := rstEnergy A d q
  let neg := rstEnergy (A.filter fun v => q v < 0) d q
  let oriented := if Q / 2 ≤ neg then q else fun v => -q v
  rstCenteredCut A d oriented Q S

-- Sketch: Centering gives a zero first moment. If the original negative
-- energy is less than half, reflection moves the positive energy to the
-- negative side. Invoke the proved threshold selector and translate its
-- separator to the original scalar coordinates.
theorem rstScalarCut_correct (A : Finset V) (d p : V → ℝ) (hd : ∀ v ∈ A, 0 < d v)
    (hne : A.Nonempty) :
    let out := rstScalarCut A d p
    ∃ η, RSTSplitSpec A d p (rstMean A d p) out.left out.right η := by
  let S := rstMass A d
  let μ := rstMean A d p
  let q := fun v => p v - μ
  let Q := rstEnergy A d q
  have hS : 0 < S := sum_pos hd hne
  have hmean : ∑ v ∈ A, d v * q v = 0 := rstMean_centered A d p hS
  have hd0 : ∀ v ∈ A, 0 ≤ d v := fun v hv => (hd v hv).le
  change ∃ η, RSTSplitSpec A d p μ (rstScalarCut A d p).left (rstScalarCut A d p).right η
  unfold rstScalarCut
  change ∃ η, RSTSplitSpec A d p μ
    (rstCenteredCut A d (if Q / 2 ≤ rstEnergy (A.filter fun v => q v < 0) d q
      then q else fun v => -q v) Q S).left
    (rstCenteredCut A d (if Q / 2 ≤ rstEnergy (A.filter fun v => q v < 0) d q
      then q else fun v => -q v) Q S).right η
  split
  · rename_i hn
    obtain ⟨η, h⟩ := rstCenteredCut_correct A d q hd0 hS hmean hn
    exact ⟨η + μ, h.translate⟩
  · rename_i hn
    have hn' : Q / 2 ≤ rstEnergy (A.filter fun v => 0 < q v) d q := by
      have hs := rstEnergy_split A d q
      change Q = _ at hs
      linarith [lt_of_not_ge hn]
    have hmean' : ∑ v ∈ A, d v * -q v = 0 := by
      simp only [mul_neg, sum_neg_distrib, hmean, neg_zero]
    have hQ' := rstEnergy_neg A d q
    have hfilter : (A.filter fun v => -q v < 0) = A.filter fun v => 0 < q v := by ext v; simp
    have hneg' : rstEnergy A d (fun v => -q v) / 2 ≤
        rstEnergy (A.filter fun v => -q v < 0) d (fun v => -q v) := by
      rw [rstEnergy_neg, rstEnergy_neg, hfilter]
      exact hn'
    obtain ⟨η, h⟩ := rstCenteredCut_correct A d (fun v => -q v) hd0 hS hmean' hneg'
    rw [hQ'] at h
    exact ⟨-η + μ, h.reflect.translate⟩

variable {n : ℕ}

/-- Build the mathematical CMG split from a scalar projection that has
already been evaluated. The cut sets depend on the scalar input alone. -/
noncomputable def cmgSplitFromScalar (d : Fin n → ℝ) (F : Fin n → Fin n → ℝ)
    (Ap : Finset (Fin n)) (σ : Fin n → Bool) (p : Fin n → ℝ)
    (hd : ∀ v, 0 < d v) (hne : Ap.Nonempty) (hp : p = fmProj d F σ) : CMGSplit d F Ap σ :=
  let cut := rstScalarCut Ap d p
  let h := rstScalarCut_correct Ap d p (fun v _ => hd v) hne
  let η := h.choose
  let hs := h.choose_spec
  { left := cut.left
    right := cut.right
    η := η
    left_sub := hs.left_sub
    right_sub := hs.right_sub
    disjoint := hs.disjoint
    separated := by rw [← hp]; exact hs.separated
    half := hs.half
    deviation := by
      rw [fmMean_proj d hd, ← hp]
      exact hs.deviation
    energy := by
      rw [fmMean_proj d hd, ← hp]
      exact hs.energy }

-- Sketch: The cut sets come directly from the scalar choice.
theorem cmgSplitFromScalar_sets (d : Fin n → ℝ) (F : Fin n → Fin n → ℝ)
    (Ap : Finset (Fin n)) (σ : Fin n → Bool) (p : Fin n → ℝ)
    (hd : ∀ v, 0 < d v) (hne : Ap.Nonempty) (hp : p = fmProj d F σ) :
    (cmgSplitFromScalar d F Ap σ p hd hne hp).left = (rstScalarCut Ap d p).left ∧
      (cmgSplitFromScalar d F Ap σ p hd hne hp).right = (rstScalarCut Ap d p).right :=
  ⟨rfl, rfl⟩

end BlockFlow.Approx
