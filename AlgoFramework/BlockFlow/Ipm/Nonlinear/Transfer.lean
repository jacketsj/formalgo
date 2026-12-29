import BlockFlow.Ipm.Transfer
import BlockFlow.Ipm.Start

/-! # Precision transfer with a varying cost gradient

Separate the barrier and symmetrized cost contributions. The
barrier controls relative coordinates exactly as for linear costs.
The additional cost error is a pair of weighted gradient changes,
which can be estimated using the curvature hypothesis.
-/
namespace BlockFlow.Ipm.Nonlinear

open BlockFlow Finset

variable {I : BlockInstance}

/-- The symmetrized cost divergence, without its stage multiplier. -/
noncomputable def symCost (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (V X : I.Coord → ℝ) : ℝ :=
  ∑ j, (gC (I.loadOf X) j - gC (I.loadOf V) j) * (I.loadOf X j - I.loadOf V j)

/-- The gradient change measured in the load coordinates of U. -/
noncomputable def gradError (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (U X : I.Coord → ℝ) : ℝ :=
  ∑ j, |I.loadOf U j * (gC (I.loadOf U) j - gC (I.loadOf X) j)|

-- Sketch: The cost values cancel in the two Bregman divergences.
theorem symCost_eq (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (V X : I.Coord → ℝ) :
    Progress.bregC I gC (I.loadOf X) (I.loadOf V) +
      Progress.bregC I gC (I.loadOf V) (I.loadOf X) = symCost gC V X := by
  unfold Progress.bregC symCost
  calc
    _ = -(∑ j, gC (I.loadOf V) j * (I.loadOf X j - I.loadOf V j)) -
        ∑ j, gC (I.loadOf X) j * (I.loadOf V j - I.loadOf X j) := by ring
    _ = ∑ j, (-(gC (I.loadOf V) j * (I.loadOf X j - I.loadOf V j)) -
        gC (I.loadOf X) j * (I.loadOf V j - I.loadOf X j)) := by
      rw [sum_sub_distrib, sum_neg_distrib]
    _ = _ := sum_congr rfl fun j _ => by ring

-- Sketch: Substitute the symmetrized divergence in the existing J identity.
theorem J_eq (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage)
    {V X : I.Coord → ℝ} (hV : I.Pos V) (hX : I.Pos X) :
    I.Jmeas gC st V X = Progress.barrierPart I V X + st.tau * symCost gC V X := by
  rw [Progress.J_eq gC st hV hX, symCost_eq]

-- Sketch: Apply the existing ratio theorem to just the barrier component.
theorem ratio_close (st : I.Stage) {U X : I.Coord → ℝ} (hU : I.Pos U) (hX : I.Pos X)
    {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 10)
    (hB : Progress.barrierPart I U X ≤ ξ ^ 2) : ∀ i, |X i / U i - 1| ≤ 2 * ξ := by
  apply Transfer.ratio_close (fun _ => 0) st hU hX hξ0 hξ
  rwa [Transfer.J_linear _ _ hU hX]

-- Sketch: Apply the linear transfer theorem to its barrier identity.
theorem barrier_transfer (st : I.Stage) {U V X : I.Coord → ℝ}
    (hU : I.Pos U) (hV : I.Pos V) (hX : I.Pos X)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hclose : ∀ i, |X i / U i - 1| ≤ δ) :
    Progress.barrierPart I V X ≤ (1 + 4 * δ) * Progress.barrierPart I V U + 8 * δ * I.nu := by
  have h := Transfer.transfer_J (fun _ => 0) st hU hV hX hδ0 hδ hclose
  rwa [Transfer.J_linear _ _ hV hX, Transfer.J_linear _ _ hV hU] at h

-- Sketch: A weighted gradient error controls a pairing with any
-- displacement whose magnitude is bounded relative to its weight.
private theorem weighted_pair {a b u d H : ℝ} (hu : 0 < u) (hd : |d| ≤ H * u) :
    (a - b) * d ≤ H * |u * (a - b)| := by
  calc
    _ ≤ |(a - b) * d| := le_abs_self _
    _ = |a - b| * |d| := abs_mul _ _
    _ ≤ |a - b| * (H * u) := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
    _ = _ := by rw [abs_mul, abs_of_pos hu]; ring

-- Sketch: Add and subtract the old gradient and old load in the
-- new cost pairing, then bound the two cross terms separately.
theorem cost_transfer (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) {U V X : I.Coord → ℝ}
    (hU : I.Pos U) {δ H : ℝ}
    (hclose : ∀ j, |I.loadOf X j - I.loadOf U j| ≤ δ * I.loadOf U j)
    (hfar : ∀ j, |I.loadOf X j - I.loadOf V j| ≤ H * I.loadOf U j) :
    symCost gC V X ≤ symCost gC V U + H * gradError gC U X + δ * gradError gC U V := by
  unfold symCost gradError
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have hu : 0 < I.loadOf U j := hU _
  have h1 := weighted_pair (a := gC (I.loadOf X) j) (b := gC (I.loadOf U) j) hu (hfar j)
  have h2 := weighted_pair (a := gC (I.loadOf U) j) (b := gC (I.loadOf V) j) hu (hclose j)
  rw [abs_mul, abs_sub_comm (gC (I.loadOf X) j), ← abs_mul] at h1
  linarith only [h1, h2]

end BlockFlow.Ipm.Nonlinear
