import BlockFlow.Approx.Hierarchy

/-!
# L10: labels for the union of two disjoint child partitions

LRW §5.4. Store the branch as one extra bit. Labels in the two
children cannot collide and the equality relation in each child
is preserved. Outside a parent the label is immaterial.
-/

namespace BlockFlow.Approx.Level

open Finset

variable {n : ℕ}

/-- Combined label for two child partitions separated by U. -/
def join (U : Finset (Fin n)) (l r : Fin n → ℕ) (v : Fin n) : ℕ :=
  if v ∈ U then 2 * l v else 2 * r v + 1

-- Sketch: Split on membership and use the parity of the low bit.
theorem join_eq {U : Finset (Fin n)} {l r : Fin n → ℕ} {u v : Fin n} :
    join U l r u = join U l r v ↔
      (u ∈ U ∧ v ∈ U ∧ l u = l v) ∨ (u ∉ U ∧ v ∉ U ∧ r u = r v) := by
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp [join, hu, hv] <;> omega

end BlockFlow.Approx.Level
