import Engine.Library.Radix.Partition
import Mathlib.Data.List.Range

/-!
# Stable digit order

After reading a digit, the previous low residue orders the two
individual fibers. The new digit separates the two fibers strictly.
Break ties by the original index, which starts in increasing order.
-/

namespace Engine.Library.Radix

/-- Increasing by key, then by initial position. -/
def Prior (f : Nat → Nat) (i j : Nat) : Prop :=
  f i < f j ∨ (f i = f j ∧ i < j)

-- Sketch: Split the new residue at place s into quotient and remainder.
theorem residue (a s : Nat) :
    a % (s * 2) = a % s + s * (a / s % 2) := by
  simpa only [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] using
    (Nat.mod_add_div (a % (s * 2)) s).symm

variable {X : Type} (key : X → Nat → Nat) (x : X) (s : Nat)

-- Sketch: Within one fiber, the new residue adds the same constant
-- to both previous residues. Original indices break ties as before.
theorem fiber_sorted {xs : List Nat} (d : Nat)
    (h : xs.Pairwise (Prior (fun i => key x i % s))) :
    (xs.filter (test key x s d)).Pairwise (Prior (fun i => key x i % (s * 2))) := by
  apply (h.filter (test key x s d)).imp_of_mem
  intro a b ha hb hab
  have h1 : key x a / s % 2 = d := of_decide_eq_true (List.mem_filter.mp ha).2
  have h2 : key x b / s % 2 = d := of_decide_eq_true (List.mem_filter.mp hb).2
  simp only [Prior, residue, h1, h2] at hab ⊢
  omega

-- Sketch: The first fiber lies below s. Every key in the second
-- fiber contributes at least s in the next residue.
theorem split_sorted {xs : List Nat} (hs : 0 < s)
    (h : xs.Pairwise (Prior (fun i => key x i % s))) :
    (splitAtBit key x s xs).Pairwise (Prior (fun i => key x i % (s * 2))) := by
  apply List.pairwise_append.mpr
  refine ⟨fiber_sorted key x s 0 h, fiber_sorted key x s 1 h, ?_⟩
  intro a ha b hb
  have h1 : key x a / s % 2 = 0 := of_decide_eq_true (List.mem_filter.mp ha).2
  have h2 : key x b / s % 2 = 1 := of_decide_eq_true (List.mem_filter.mp hb).2
  left
  simp only [residue, h1, h2, Nat.mul_zero, Nat.mul_one]
  have := Nat.mod_lt (key x a) hs
  omega

end Engine.Library.Radix
