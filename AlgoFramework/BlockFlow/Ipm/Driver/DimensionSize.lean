import BlockFlow.Ipm.Driver.RefineParameters
import BlockFlow.Ipm.Driver.PowerEstimates
import BlockFlow.Ipm.Driver.ParameterChoice
import BlockFlow.Gen.CutOverlap

/-!
# L5: dimension and logarithm bounds from cut overlap

Paper §4 and §5.2. Every cut is nonempty, and every vertex occurs
at most L times in the cut list. The number of price columns is
therefore bounded by overlap times the split-graph vertex count,
plus the load coordinates. The logarithm in the parameter choice
is O(log R) whenever this overlap has a polynomial bound.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen BlockFlow.Gen.CutCoords

variable {I : BlockInstance}

/-- Exact dimension of the saddle system. -/
-- Sketch: Count the flow, slack, load and cut coordinates.
theorem refineDimension_eq (I : BlockInstance) (nCuts : ℕ) :
    refineDimension I nCuts = 2 * I.m + 2 * I.J + nCuts := by
  simp [refineDimension, BlockInstance.Coord]
  ring

/-- Sparse cut overlap bounds the dimension linearly in graph size. -/
-- Sketch: J≤m by surjectivity of the grouping map; the cut list has
-- at most overlap·(n+m) positions.
theorem refineDimension_le_overlap (cuts : List (Finset (Fin (I.n + I.m)))) {overlap : ℕ}
    (hoverlap : Overlap cuts overlap) (hnonempty : ∀ C ∈ cuts, C.Nonempty) :
    refineDimension I cuts.length ≤ ((overlap : ℝ) + 4) * (I.n + I.m) := by
  have hJ : I.J ≤ I.m := by simpa using Fintype.card_le_of_surjective I.group I.group_nonempty
  have hJr : (I.J : ℝ) ≤ I.m := by exact_mod_cast hJ
  have hc := hoverlap.length_le hnonempty
  have hcr : (cuts.length : ℝ) ≤ (overlap : ℝ) * (I.n + I.m) := by exact_mod_cast hc
  rw [refineDimension_eq]
  nlinarith only [hJr, hcr, Nat.cast_nonneg (α := ℝ) I.n]

/-- If graph size and overlap are bounded by B and B^k, respectively,
the dimension is at most B^(k+4). -/
-- Sketch: (overlap+4)≤5B^k≤B^(k+3), then multiply by graph size.
theorem refineDimension_power {R : ℝ} (hR : 2 ≤ R) {k overlap : ℕ}
    (hsize : (I.n + I.m : ℝ) ≤ R) (hO : (overlap : ℝ) ≤ dyadicScale R ^ k)
    (cuts : List (Finset (Fin (I.n + I.m))))
    (hoverlap : Overlap cuts overlap) (hnonempty : ∀ C ∈ cuts, C.Nonempty) :
    refineDimension I cuts.length ≤ dyadicScale R ^ (k + 4) := by
  let B := dyadicScale R
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hB0 : 0 ≤ B := by linarith
  have hBk : 1 ≤ B ^ k := one_le_pow₀ (by linarith)
  have h5 : (5 : ℝ) ≤ B ^ 3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB 3
    norm_num at hh
    linarith
  have hO' : (overlap : ℝ) + 4 ≤ B ^ (k + 3) := calc
    (overlap : ℝ) + 4 ≤ B ^ k * 5 := by linarith only [hO, hBk]
    _ ≤ B ^ k * B ^ 3 := mul_le_mul_of_nonneg_left h5 (pow_nonneg hB0 _)
    _ = _ := by rw [pow_add]
  calc
    refineDimension I cuts.length ≤ ((overlap : ℝ) + 4) * (I.n + I.m) :=
      refineDimension_le_overlap cuts hoverlap hnonempty
    _ ≤ B ^ (k + 3) * B := mul_le_mul hO' (hsize.trans (le_dyadicScale R))
      (by positivity) (pow_nonneg hB0 _)
    _ = _ := by rw [← pow_succ]

/-- The chosen logarithm parameter is at most (k+115)·ceil(log₂ R)
under a polynomial dimension bound N≤B^(k+4). -/
-- Sketch: The log argument 1+1300m+N≤1302·B^(k+4)≤B^(k+15);
-- the floor at 100 is absorbed by the positive scale bit count.
theorem refinementLog_le_scale {R m N : ℝ} (hR : 2 ≤ R) {k : ℕ}
    (hm : m ≤ dyadicScale R) (hN : N ≤ dyadicScale R ^ (k + 4)) :
    refinementLog m N ≤ (k + 115) * scaleBits R := by
  let B := dyadicScale R
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hBk : 1 ≤ B ^ (k + 4) := one_le_pow₀ (by linarith)
  have hm' : m ≤ B ^ (k + 4) := hm.trans (by
    simpa using pow_le_pow_right₀ (show 1 ≤ B by linarith) (show 1 ≤ k + 4 by omega))
  have h1302 : (1302 : ℝ) ≤ B ^ 11 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB 11
    norm_num at hh
    linarith
  have harg : 1 + 1300 * m + N ≤ B ^ (k + 15) := calc
    _ ≤ B ^ (k + 4) * 1302 := by linarith only [hm', hN, hBk]
    _ ≤ B ^ (k + 4) * B ^ 11 := mul_le_mul_of_nonneg_left h1302 (by positivity)
    _ = _ := by rw [← pow_add]
  have hcount := scaleBits_le_mul_of_le_power (R := R) harg
  unfold refinementLog
  apply max_le
  · have h1 : 1 ≤ scaleBits R := scaleBits_pos hR
    calc
      100 = 100 * 1 := by simp
      _ ≤ 100 * scaleBits R := Nat.mul_le_mul_left _ h1
      _ ≤ (k + 115) * scaleBits R := Nat.mul_le_mul_right _ (by omega)
  · exact hcount.trans (Nat.mul_le_mul_right _ (by omega))

/-- A convenient polynomial upper bound on the chosen logarithm. -/
-- Sketch: ℓ≤(k+115)·scaleBits R, with scaleBits R≤B and
-- k+115≤128(k+1)≤B^(k+7).
theorem refinementLog_power {R m N : ℝ} (hR : 2 ≤ R) {k : ℕ}
    (hm : m ≤ dyadicScale R) (hN : N ≤ dyadicScale R ^ (k + 4)) :
    (refinementLog m N : ℝ) ≤ dyadicScale R ^ (k + 8) := by
  let B := dyadicScale R
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hk1 : ((k : ℝ) + 1) ≤ B ^ k := by
    have hnat : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := k))
    have hcast : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast hnat
    exact hcast.trans (pow_le_pow_left₀ (by norm_num) hB _)
  have h128 : (128 : ℝ) ≤ B ^ 7 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB 7
    norm_num at hh
    exact hh
  have hc : (k : ℝ) + 115 ≤ B ^ (k + 7) := calc
    _ ≤ 128 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    _ ≤ B ^ 7 * B ^ k := mul_le_mul h128 hk1 (by positivity) (by positivity)
    _ = _ := by rw [pow_add, mul_comm]
  have hell : (scaleBits R : ℝ) ≤ B := by
    unfold B dyadicScale
    exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := scaleBits R))
  have hlog := refinementLog_le_scale hR hm hN
  have hlogr : (refinementLog m N : ℝ) ≤ ((k : ℝ) + 115) * scaleBits R := by
    exact_mod_cast hlog
  calc
    (refinementLog m N : ℝ) ≤ ((k : ℝ) + 115) * scaleBits R := hlogr
    _ ≤ B ^ (k + 7) * B := mul_le_mul hc hell (by positivity) (by positivity)
    _ = _ := by rw [← pow_succ]

end BlockFlow.Ipm.Driver
