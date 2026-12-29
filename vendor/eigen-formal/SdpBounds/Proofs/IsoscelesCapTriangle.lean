import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Explicit Euclidean triangles for polygonal caps

For a boundary side of length `s` and a chosen common leg length `R` with
`s < 2R`, the cap construction uses the isosceles triangle with base
vertices `(-s/2,0)`, `(s/2,0)` and apex
`(0, sqrt (R²-(s/2)²))`.  The lemmas below verify its three side lengths
and nondegeneracy entirely algebraically.
-/

namespace SdpBounds
namespace IsoscelesCapTriangle

open scoped RealInnerProductSpace

abbrev EuclideanPlane := EuclideanSpace ℝ (Fin 2)

/-- Squared Euclidean distance in the coordinate plane. -/
def sqLength (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Altitude of an isosceles triangle with base `s` and legs `R`. -/
noncomputable def height (R s : ℝ) : ℝ :=
  Real.sqrt (R ^ 2 - (s / 2) ^ 2)

noncomputable def leftBase (s : ℝ) : ℝ × ℝ := (-s / 2, 0)

noncomputable def rightBase (s : ℝ) : ℝ × ℝ := (s / 2, 0)

noncomputable def apex (R s : ℝ) : ℝ × ℝ :=
  (0, height R s)

/-- A coordinate pair viewed in the genuine Euclidean two-plane.  The
ordinary product metric on `ℝ × ℝ` is the max metric, so the cap gluing
uses this explicit Euclidean model instead. -/
noncomputable def toEuclidean (p : ℝ × ℝ) : EuclideanPlane :=
  !₂[p.1, p.2]

@[simp] theorem toEuclidean_apply_zero (p : ℝ × ℝ) :
    toEuclidean p 0 = p.1 := rfl

@[simp] theorem toEuclidean_apply_one (p : ℝ × ℝ) :
    toEuclidean p 1 = p.2 := rfl

theorem normSq_toEuclidean_sub (p q : ℝ × ℝ) :
    ‖toEuclidean p - toEuclidean q‖ ^ 2 = sqLength p q := by
  rw [EuclideanSpace.norm_eq]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [toEuclidean, sqLength, Fin.sum_univ_succ]

theorem dist_toEuclidean_sq (p q : ℝ × ℝ) :
    dist (toEuclidean p) (toEuclidean q) ^ 2 = sqLength p q := by
  rw [dist_eq_norm]
  exact normSq_toEuclidean_sub p q

theorem radicand_nonneg
    {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s) (htri : s < 2 * R) :
    0 ≤ R ^ 2 - (s / 2) ^ 2 := by
  have hs2 : 0 ≤ s / 2 := by positivity
  have hsR : s / 2 < R := by linarith
  nlinarith [sq_nonneg (R - s / 2)]

theorem radicand_pos
    {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s) (htri : s < 2 * R) :
    0 < R ^ 2 - (s / 2) ^ 2 := by
  have hs2 : 0 ≤ s / 2 := by positivity
  have hsR : s / 2 < R := by linarith
  nlinarith

theorem height_sq
    {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s) (htri : s < 2 * R) :
    height R s ^ 2 = R ^ 2 - (s / 2) ^ 2 := by
  unfold height
  exact Real.sq_sqrt (radicand_nonneg hR hs htri)

theorem height_pos
    {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s) (htri : s < 2 * R) :
    0 < height R s := by
  unfold height
  exact Real.sqrt_pos.2 (radicand_pos hR hs htri)

theorem sqLength_base
    (s : ℝ) :
    sqLength (leftBase s) (rightBase s) = s ^ 2 := by
  unfold sqLength leftBase rightBase
  ring

theorem sqLength_left_apex
    {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s) (htri : s < 2 * R) :
    sqLength (leftBase s) (apex R s) = R ^ 2 := by
  unfold sqLength leftBase apex
  simp only [Prod.fst, Prod.snd, sub_zero, zero_sub, neg_sq]
  rw [height_sq hR hs htri]
  ring

theorem sqLength_right_apex
    {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s) (htri : s < 2 * R) :
    sqLength (rightBase s) (apex R s) = R ^ 2 := by
  unfold sqLength rightBase apex
  simp only [Prod.fst, Prod.snd, sub_zero, zero_sub, neg_sq]
  rw [height_sq hR hs htri]
  ring

/-- The three vertices are pairwise distinct when the boundary side is
positive. -/
theorem pairwise_ne
    {R s : ℝ} (hR : 0 < R) (hs : 0 < s) (htri : s < 2 * R) :
    leftBase s ≠ rightBase s ∧
      leftBase s ≠ apex R s ∧
      rightBase s ≠ apex R s := by
  have hh : 0 < height R s :=
    height_pos hR hs.le htri
  constructor
  · intro h
    have hx := congrArg Prod.fst h
    dsimp [leftBase, rightBase] at hx
    linarith
  constructor
  · intro h
    have hy := congrArg Prod.snd h
    dsimp [leftBase, apex] at hy
    linarith
  · intro h
    have hy := congrArg Prod.snd h
    dsimp [rightBase, apex] at hy
    linarith

end IsoscelesCapTriangle
end SdpBounds
