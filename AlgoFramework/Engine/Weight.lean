import Engine.AccessFacts
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Engine.Access

open scoped BigOperators

def totalWeight (w : ℕ → ℕ) (a : Array ℕ) : ℕ :=
  ∑ j ∈ Finset.range a.size, w (cell a j)

theorem weight_write (w : ℕ → ℕ) (a : Array ℕ) (i v : ℕ) :
    totalWeight w (a.setIfInBounds i v) + w (cell a i) =
      totalWeight w a + if i < a.size then w v else w (cell a i) := by
  by_cases hi : i < a.size
  · have hm : i ∈ Finset.range a.size := Finset.mem_range.mpr hi
    have hrest :
        ∑ j ∈ (Finset.range a.size).erase i, w (cell (a.setIfInBounds i v) j) =
          ∑ j ∈ (Finset.range a.size).erase i, w (cell a j) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [cell_write, (Finset.mem_erase.mp hj).1]
    unfold totalWeight
    simp only [Array.size_setIfInBounds, hi, if_true]
    rw [← Finset.sum_erase_add _ _ hm, ← Finset.sum_erase_add _ _ hm, hrest]
    simp [cell_write, hi, Nat.add_right_comm]
  · simp [hi, Array.setIfInBounds]

@[simp] theorem weight_init (w : ℕ → ℕ) (n : ℕ) (h : w 0 = 0) :
    totalWeight w (Array.replicate n 0) = 0 := by
  simp [totalWeight, h]

end Engine.Access
