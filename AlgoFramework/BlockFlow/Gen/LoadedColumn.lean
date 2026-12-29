import BlockFlow.Gen.NaturalSampler
import Engine.NaturalMassTreeLoad

/-!
# Initializing each sampler column at its own support size

Empty columns still allocate a one-leaf tree of mass zero. All
other heaps use at most than four cells per support element. Their
roots give exact integer column totals after truncation.
-/

namespace BlockFlow.Gen.NaturalSampler

open Engine.NaturalMassTree Finset

variable {m : ℕ} (w : Fin m → ℕ)

/-- The minimal height that fits m leaves. -/
def height (m : ℕ) := Nat.clog 2 m

def paddedCount (m : ℕ) := 2 ^ height m

-- Sketch: Ceiling logarithms round capacity upwards.
theorem fits (m : ℕ) : m ≤ paddedCount m := Nat.le_pow_clog (by decide) m

-- Sketch: If the tree has a previous height, it was too small.
theorem padded_le (m : ℕ) : paddedCount m ≤ 2 * m + 1 := by
  unfold paddedCount height
  cases h : Nat.clog 2 m with
  | zero => simp
  | succ k =>
    have hlt : 2 ^ k < m := by
      by_contra! hn
      have := Nat.clog_le_of_le_pow hn
      omega
    rw [pow_succ]
    omega

/-- Physical layout consumed by the compiled integer tree loader. -/
def treeInput : LoadInput := (height m, paddedCount m, List.ofFn w)

-- Sketch: The natural read operation returns zero outside the table.
theorem read_eq_padded : read (List.ofFn w) = padded w := by
  funext i
  by_cases h : i < m
  · simp [Engine.NaturalMassTree.read, padded, List.getD_eq_getElem?_getD, h]
  · simp [Engine.NaturalMassTree.read, padded, List.getD_eq_getElem?_getD, h]

-- Sketch: Zero outside the support eliminates the padded suffix.
theorem padded_total {k : ℕ} (hk : m ≤ k) : mass (padded w) 0 k = ∑ i, w i := by
  simp only [mass, Nat.zero_add]
  rw [← Finset.sum_subset (Finset.range_mono hk) (by
    intro i _ hi
    simp [padded, show ¬ i < m from fun h => hi (Finset.mem_range.mpr h)])]
  rw [← Fin.sum_univ_eq_sum_range]
  simp [padded]

-- Sketch: Load performs one checked point update per original
-- weight, independent of the number of padding leaves.
theorem loaded_valid :
    Valid (load (treeInput w)) (padded w) (height m) 1 0 := by
  rw [← read_eq_padded]
  exact load_valid (treeInput w) rfl (by simpa [treeInput] using fits m)

-- Sketch: The root holds the mass of the entire padded interval.
theorem loaded_root : read (load (treeInput w)) 1 = ∑ i, w i :=
  (total_eq_mass (loaded_valid w)).trans (padded_total w (fits m))

-- Sketch: Substitute the minimal padded size in the word plan allowance.
theorem loaded_work : loadWork (treeInput w) ≤ 7 + m * (2 * height m + 16) := by
  simp only [loadWork, treeInput, List.length_ofFn]
  have hp := padded_le m
  nlinarith

end BlockFlow.Gen.NaturalSampler
