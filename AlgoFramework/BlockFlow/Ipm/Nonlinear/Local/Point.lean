import BlockFlow.Ipm.Nonlinear.Local.Gradient
import BlockFlow.Ipm.Transport

/-! # A quantitative neighborhood of any bounded-progress point

Paper §5.2. In the saddle coordinates the argument of the barrier is
X(1+hr). Use progress to control both the reciprocal and the cost at
the center of the neighborhood.
-/
namespace BlockFlow.Ipm.Nonlinear.Local

open Gen.Curvature Driver Saddle

variable {I : BlockInstance} {X : I.Coord → ℝ} {h α L B G : ℝ} {st : I.Stage}

abbrev Index (I : BlockInstance) := Fin (Fintype.card I.Coord)

noncomputable def point (I : BlockInstance) (X : I.Coord → ℝ) (h : ℝ)
    (r : Index I → ℝ) :=
  moved I X h (fun i => r (Fintype.equivFin I.Coord i))

/-- `point` for any numbering of the saddle coordinates. -/
noncomputable def pointWith (I : BlockInstance) (eC : CoordNum I) (X : I.Coord → ℝ) (h : ℝ)
    (r : Index I → ℝ) :=
  moved I X h (fun i => r (eC i))

theorem pointWith_eq (eC : CoordNum I) (r : Index I → ℝ) :
    pointWith I eC X h r = point I X h (fun d => r (perm eC d)) := by
  simp only [pointWith, point, perm_equivFin]

-- Sketch: The domain test ensures the positive branch of the move.
theorem point_eq {r : Index I → ℝ} (hh : 0 < h) (hr : ∀ c, -1 / h < r c) (i : I.Coord) :
    point I X h r i = X i * (1 + h * r (Fintype.equivFin I.Coord i)) := by
  have ha := (div_lt_iff₀ hh).mp (hr (Fintype.equivFin I.Coord i))
  simp only [point, moved, if_pos (show 0 < 1 + h * r (Fintype.equivFin I.Coord i) by linarith)]

theorem point_eq_with (eC : CoordNum I) {r : Index I → ℝ} (hh : 0 < h)
    (hr : ∀ c, -1 / h < r c) (i : I.Coord) :
    pointWith I eC X h r i = X i * (1 + h * r (eC i)) := by
  rw [pointWith_eq, point_eq hh (fun _ => hr _), perm_equivFin]

theorem point_pos {r : Index I → ℝ} (hx : I.Pos X) (hh : 0 < h)
    (hr : ∀ c, -1 / h < r c) : I.Pos (point I X h r) := by
  intro i
  rw [point_eq hh hr]
  exact mul_pos (hx i) (by linarith [(div_lt_iff₀ hh).mp (hr (Fintype.equivFin I.Coord i))])

theorem point_pos_with (eC : CoordNum I) {r : Index I → ℝ} (hx : I.Pos X) (hh : 0 < h)
    (hr : ∀ c, -1 / h < r c) : I.Pos (pointWith I eC X h r) := by
  rw [pointWith_eq]
  exact point_pos hx hh (fun _ => hr _)

noncomputable def radius (h L B : ℝ) := 1 / (24 * L * h * (B + 2))

noncomputable def lip (I : BlockInstance) (α L B G : ℝ) :=
  modulus I L (growth L B G) * (B + 2) ^ 2 / α

-- Sketch: The ratio estimate transfers an absolute error in r
-- to a relative perturbation in the original barrier variables.
theorem point_close {r s : Index I → ℝ} (hx : I.Pos X) (hh : 0 < h)
    (hr : ∀ c, -1 / h < r c) (hs : ∀ c, -1 / h < s c)
    (hrat : ∀ i, X i / point I X h s i ≤ B + 2)
    {δ : ℝ} (hd : ∀ c, |r c - s c| ≤ δ) (i : I.Coord) :
    |point I X h r i - point I X h s i| ≤ h * (B + 2) * δ * point I X h s i := by
  let c := Fintype.equivFin I.Coord i
  have he : point I X h r i - point I X h s i = X i * (h * (r c - s c)) := by
    rw [point_eq hh hr, point_eq hh hs]
    unfold c
    ring
  have hd0 := (abs_nonneg _).trans (hd c)
  rw [he, abs_mul, abs_of_pos (hx i), abs_mul, abs_of_pos hh]
  have hx' := (div_le_iff₀ (point_pos hx hh hs i)).mp (hrat i)
  exact (mul_le_mul hx' (mul_le_mul_of_nonneg_left (hd c) hh.le)
    (by positivity) ((hx i).le.trans hx')).trans (by apply le_of_eq; ring)

end BlockFlow.Ipm.Nonlinear.Local
