import BlockFlow.Approx.CMGSparseSplitEnergy

/-!
# A concrete RST threshold choice without square roots in cut data

The centered projection is provided as a scalar vector. Select an
orientation with at least half its energy in negative coordinates.
The radius squared is Q/(9S). The two threshold sets are computed using
sign checks and squares, with a weighted half-mass test choosing the
branch. The separator's square root appears only in the proof of the
resulting sets' geometric properties.
-/

namespace BlockFlow.Approx

open Finset

variable {V : Type*} [DecidableEq V]

/-- The two disjoint cut-player sets. The separator belongs only to their
mathematical specification. -/
structure RSTCut (V : Type*) where
  left : Finset V
  right : Finset V

/-- The threshold -sqrt(r) written using sign and squared comparisons. -/
def rstNear (r : ℝ) (x : ℝ) : Prop := 0 ≤ x ∨ x ^ 2 ≤ r

noncomputable instance (r x : ℝ) : Decidable (rstNear r x) := by unfold rstNear; infer_instance

/-- The threshold -3sqrt(r)/2, also with squared comparisons. -/
def rstFar (r : ℝ) (x : ℝ) : Prop := x < 0 ∧ 9 * r / 4 ≤ x ^ 2

noncomputable instance (r x : ℝ) : Decidable (rstFar r x) := by unfold rstFar; infer_instance

-- Sketch: For negative x, compare -x and sqrt(r), which are both nonnegative,
-- by comparing their squares. Nonnegative x is automatically near.
theorem rstNear_iff (r x : ℝ) (hr : 0 ≤ r) :
    rstNear r x ↔ -Real.sqrt r ≤ x := by
  have hs := Real.sq_sqrt hr
  have hpos := Real.sqrt_nonneg r
  unfold rstNear
  by_cases hx : 0 ≤ x
  · simp [hx, show -Real.sqrt r ≤ x by linarith]
  · have hneg : 0 ≤ -x := by linarith
    simp only [hx, false_or]
    constructor
    · intro h
      have hh : (-x) ^ 2 ≤ (Real.sqrt r) ^ 2 := by rw [hs]; simpa using h
      have hs' := (sq_le_sq₀ hneg hpos).mp hh
      linarith
    · intro h
      have hh := pow_le_pow_left₀ hneg (show -x ≤ Real.sqrt r by linarith) 2
      rwa [hs, neg_sq] at hh

-- Sketch: The far threshold requires negativity and is equivalent to
-- 3sqrt(r)/2 ≤ -x. Its square is 9r/4.
theorem rstFar_iff (r x : ℝ) (hr : 0 < r) :
    rstFar r x ↔ x ≤ -3 * Real.sqrt r / 2 := by
  have hs := Real.sq_sqrt hr.le
  have hpos := Real.sqrt_pos.mpr hr
  have hscale : (3 * Real.sqrt r / 2) ^ 2 = 9 * r / 4 := by
    calc _ = 9 * (Real.sqrt r) ^ 2 / 4 := by ring
      _ = _ := by rw [hs]
  unfold rstFar
  constructor
  · rintro ⟨hx, h⟩
    have hh : (3 * Real.sqrt r / 2) ^ 2 ≤ (-x) ^ 2 := by rwa [hscale, neg_sq]
    have hle := (sq_le_sq₀ (show 0 ≤ 3 * Real.sqrt r / 2 by positivity)
      (show 0 ≤ -x by linarith)).mp hh
    linarith
  · intro h
    refine ⟨by linarith, ?_⟩
    have hh := pow_le_pow_left₀ (show 0 ≤ 3 * Real.sqrt r / 2 by positivity)
      (show 3 * Real.sqrt r / 2 ≤ -x by linarith) 2
    rwa [hscale, neg_sq] at hh

/-- Choose the threshold branch. Q and S are prepared energy and weight sums. -/
noncomputable def rstCenteredCut (A : Finset V) (d q : V → ℝ) (Q S : ℝ) : RSTCut V :=
  if Q = 0 then ⟨∅, A⟩
  else
    let r := Q / (9 * S)
    let near := A.filter fun v => rstNear r (q v)
    if S / 2 ≤ rstMass near d then ⟨A.filter fun v => rstFar r (q v), near⟩
    else ⟨A.filter fun v => 0 < q v, A.filter fun v => q v ≤ 0⟩

-- Sketch: Zero energy permits the empty left set. Otherwise the positive
-- squared radius defines a mathematical t. The squared tests produce exactly
-- the thresholds in the two proved RST branch theorems.
omit [DecidableEq V] in
theorem rstCenteredCut_correct (A : Finset V) (d q : V → ℝ)
    (hd : ∀ v ∈ A, 0 ≤ d v) (hS : 0 < rstMass A d)
    (hmean : ∑ v ∈ A, d v * q v = 0)
    (hneg : rstEnergy A d q / 2 ≤ rstEnergy (A.filter fun v => q v < 0) d q) :
    let out := rstCenteredCut A d q (rstEnergy A d q) (rstMass A d)
    ∃ η, RSTSplitSpec A d q 0 out.left out.right η := by
  let Q := rstEnergy A d q
  let S := rstMass A d
  have hQ0 : 0 ≤ Q := rstEnergy_nonneg A d q hd
  by_cases hz : Q = 0
  · change ∃ η, RSTSplitSpec A d q 0 (rstCenteredCut A d q Q S).left
      (rstCenteredCut A d q Q S).right η
    simp only [rstCenteredCut, hz, if_true]
    refine ⟨0, empty_subset _, Subset.rfl, disjoint_empty_left _, Or.inl (by simp),
      by linarith, by simp, ?_⟩
    simp only [sub_zero, rstEnergy, sum_empty]
    change Q / 80 ≤ 0
    simp [hz]
  · have hQpos : 0 < Q := lt_of_le_of_ne hQ0 (Ne.symm hz)
    let r := Q / (9 * S)
    have hr : 0 < r := div_pos hQpos (by positivity)
    let t := Real.sqrt r
    have ht : 0 < t := Real.sqrt_pos.mpr hr
    have ht2 : t ^ 2 = r := Real.sq_sqrt hr.le
    have he : Q = 9 * t ^ 2 * S := by
      rw [ht2]
      dsimp [r]
      have hSn : S ≠ 0 := ne_of_gt hS
      field_simp [hSn]
    have hnear : (A.filter fun v => rstNear r (q v)) = A.filter fun v => -t ≤ q v := by
      ext v
      simp [t, rstNear_iff r (q v) hr.le]
    have hfar : (A.filter fun v => rstFar r (q v)) = A.filter fun v => q v ≤ -3 * t / 2 := by
      ext v
      simp [t, rstFar_iff r (q v) hr]
    change ∃ η, RSTSplitSpec A d q 0 (rstCenteredCut A d q Q S).left
      (rstCenteredCut A d q Q S).right η
    unfold rstCenteredCut
    simp only [hz, if_false]
    change ∃ η, RSTSplitSpec A d q 0
      (if S / 2 ≤ rstMass (A.filter fun v => rstNear r (q v)) d then
        RSTCut.mk (A.filter fun v => rstFar r (q v)) (A.filter fun v => rstNear r (q v))
       else RSTCut.mk (A.filter fun v => 0 < q v) (A.filter fun v => q v ≤ 0)).left
      (if S / 2 ≤ rstMass (A.filter fun v => rstNear r (q v)) d then
        RSTCut.mk (A.filter fun v => rstFar r (q v)) (A.filter fun v => rstNear r (q v))
       else RSTCut.mk (A.filter fun v => 0 < q v) (A.filter fun v => q v ≤ 0)).right η
    rw [hnear, hfar]
    split
    · rename_i hhalf
      exact ⟨-t, rstFarBranch A d q t hd ht he hneg hhalf⟩
    · rename_i hhalf
      exact ⟨0, rstPositiveBranch A d q t hd hS ht he hmean hhalf⟩

end BlockFlow.Approx
