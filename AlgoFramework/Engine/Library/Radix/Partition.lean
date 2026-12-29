import Engine.Library.Radix.Write

/-!
# The permutation produced by each digit pass

On any order array of the expected length the two scans concatenate
the zero and one fibers, preserving every occurrence and its order
within its own fiber.
-/

namespace Engine.Library.Radix

variable {X : Type} (len bound : X → Nat) (key : X → Nat → Nat)

def splitAtBit (x : X) (s : Nat) (xs : List Nat) :=
  xs.filter (test key x s 0) ++ xs.filter (test key x s 1)

-- Sketch: A binary remainder is either zero or one.
theorem split_perm (x : X) (s : Nat) (xs : List Nat) :
    (splitAtBit key x s xs).Perm xs := by
  have he : test key x s 1 = fun j => !(test key x s 0 j) := by
    funext j
    have h : key x j / s % 2 = 0 ∨ key x j / s % 2 = 1 := by omega
    rcases h with h | h <;> simp [test, h]
  rw [splitAtBit, he]
  exact List.filter_append_perm _ _

-- Sketch: The combined length is the original allocation. Apply
-- the cursor theorem twice, so there is no unused suffix afterwards.
theorem pass_eq (x : X) (s : Nat) (xs : List Nat) (hn : xs.length = len x) :
    pass len bound key x (s,xs) =
      (min (bound x + 1) (2 * s), splitAtBit key x s xs) := by
  have h := (split_perm key x s xs).length_eq.trans hn
  have ht := h
  rw [splitAtBit, List.length_append] at ht
  have h0 := emit_all key x s 0 (len x) xs [] hn (by simp; omega)
  have h1 := emit_all key x s 1 (len x) xs (xs.filter (test key x s 0)) hn (by omega)
  have hinit : padded (len x) [] = (0, List.replicate (len x) 0) := by simp [padded]
  rw [hinit, List.nil_append] at h0
  simp only [pass, h0, h1]
  change (_, (padded (len x) (splitAtBit key x s xs)).2) = _
  simp [padded, h]

end Engine.Library.Radix
