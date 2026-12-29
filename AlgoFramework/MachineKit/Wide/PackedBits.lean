import Engine.Wide.Bits
import Engine.Segments

/-! # Finite input bit blocks

The encoding contains exactly L binary cells per represented natural
value. Its shape is determined by the public row count and width.
-/
namespace MachineKit.Wide

open Engine Engine.Wide

/-- Concatenate the fixed-width little-endian representation of each word. -/
def packBits (L N : ℕ) (f : ℕ → ℕ) : List ℕ :=
  ((List.range N).map (fun i => Bits.encode L (f i))).flatten

-- Sketch: Sum the lengths of the constituent blocks.
private theorem rows_length (L : ℕ) (rs : List (List ℕ))
    (h : ∀ row ∈ rs, row.length = L) : rs.flatten.length = rs.length * L := by
  induction rs with
  | nil => simp
  | cons row rs ih =>
    rw [List.flatten_cons, List.length_append, h row (by simp),
      ih (fun r hr => h r (by simp [hr])), List.length_cons, Nat.succ_mul]
    omega

-- Sketch: There is one fixed-width block for every public logical cell.
theorem packBits_length (L N : ℕ) (f : ℕ → ℕ) :
    (packBits L N f).length = N * L := by
  unfold packBits
  rw [rows_length L _ (by intro r hr; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr; simp)]
  simp

-- Sketch: The preceding i blocks have total length i·L, so the
-- corresponding flattened row slice is precisely the i-th bit word.
theorem packBits_slice (L N : ℕ) (f : ℕ → ℕ) {i : ℕ} (hi : i < N) :
    ((packBits L N f).drop (i * L)).take L = Bits.encode L (f i) := by
  let rs := (List.range N).map (fun i => Bits.encode L (f i))
  have hn : rs.length = N := by simp [rs]
  have hi' : i < rs.length := by omega
  have hr (r : List ℕ) (hm : r ∈ rs) : r.length = L := by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm
    simp
  have hstart : Segments.start (Segments.encode rs) i = i * L := by
    rw [Segments.start_encode (Nat.le_of_lt hi'), rows_length L _ (fun r hr' => hr r (List.mem_of_mem_take hr')),
      List.length_take, Nat.min_eq_left (Nat.le_of_lt hi')]
  have hrow : rs[i] = Bits.encode L (f i) := by simp [rs]
  have hsize : Segments.size (Segments.encode rs) i = L := by
    rw [Segments.size_encode hi', hrow, Bits.length_encode]
  have hs := Segments.slice_encode hi'
  unfold Segments.slice at hs
  rw [hstart, hsize, hrow] at hs
  exact hs

-- Sketch: Flattening does not introduce cells beyond the encoded blocks.
theorem packBits_bit (L N : ℕ) (f : ℕ → ℕ) {b : ℕ} (hb : b ∈ packBits L N f) : b ≤ 1 := by
  unfold packBits at hb
  obtain ⟨r, hr, hb⟩ := List.mem_flatten.mp hb
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  exact Bits.mem_encode hb

end MachineKit.Wide
