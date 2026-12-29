import Engine.Library.Compression.Plan

/-!
# Storage of compressed keys for arbitrary bounds

A bad maximum-key field can invalidate the ordering premise, but it
cannot increase the number of ranks beyond the number of input slots.
Both preallocated tables keep their original length throughout.
-/

namespace Engine.Library.Compression

variable {X : Type} (len bound : X → Nat) (key : X → Nat → Nat)

/-- Upper bound on the cursor and exact sizes of the two arrays. -/
def Sized (n k : Nat) (t : Table) : Prop :=
  t.1.1 ≤ k ∧ t.1.2.length = n ∧ t.2.length = n

-- Sketch: Each iteration performs at most one dictionary insertion.
theorem step_size (z : X × List Nat) (t : Table) (i : Nat) {n k : Nat} (h : Sized n k t) :
    Sized n (k + 1) (step key z t i) := by
  obtain ⟨hb, hl, hr⟩ := h
  simp only [step, record, add, Sized]
  split <;> simp [hl, hr] <;> omega

-- Sketch: Sum this increase across the entire supplied index list.
theorem scan_size (z : X × List Nat) (t : Table) (is : List Nat)
    {n k : Nat} (h : Sized n k t) : Sized n (k + is.length) (is.foldl (step key z) t) := by
  induction is generalizing t k with
  | nil => exact h
  | cons i is ih =>
    rw [List.foldl_cons, List.length_cons, show k + (is.length + 1) = k + 1 + is.length by omega]
    exact ih _ (step_size key z _ _ h)

-- Sketch: The ranking scan performs exactly the public number of iterations.
theorem compress_size (x : X) :
    Sized (len x) (len x) (compress len bound key x) := by
  have h : Sized (len x) 0 (empty (len x)) := by simp [Sized, empty]
  simpa only [List.length_range, Nat.zero_add, compress] using
    scan_size key (x, Radix.order len bound key x) _ (List.range (len x)) h

end Engine.Library.Compression
