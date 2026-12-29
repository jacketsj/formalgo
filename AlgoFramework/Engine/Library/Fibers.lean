import Engine.Library.BucketTranspose
import Engine.MethodGather

/-!
# Indexed fibers and inverse permutations

A single stable scatter groups original positions by their keys.
Lengths are materialized once. When the key map is surjective the
first position in each bucket gives a total inverse lookup without
a fallback element, even for an empty domain.
-/

namespace Engine.Fibers

open Buckets

variable {n m : ℕ} (key : Fin n → Fin m)

/-- One bucket for each value, in ascending input order. -/
def rows : Vector (List (Fin n)) m :=
  transpose fun i => [key i]

-- Sketch: Each input row contains only the key at its position.
theorem row_eq (j : Fin m) :
    row (rows key) j = (List.finRange n).filter fun i => key i = j := by
  simp [rows, row_transpose, eq_comm]

-- Sketch: Filtering the range selects the preimage.
theorem mem (j : Fin m) (i : Fin n) : i ∈ row (rows key) j ↔ key i = j := by
  simp [row_eq]

-- Sketch: The list is a subsequence of the increasing input range.
theorem nodup (j : Fin m) : (row (rows key) j).Nodup := by
  rw [row_eq]
  exact (List.nodup_finRange _).filter _

-- Sketch: Count the elements of the corresponding finite preimage.
theorem length (j : Fin m) :
    (row (rows key) j).length = (Finset.univ.filter fun i => key i = j).card := by
  rw [← List.toFinset_card_of_nodup (nodup key j)]
  congr 1
  ext i
  simp [mem]

-- Sketch: The scatter processes exactly n singleton inputs.
theorem size_le : size (rows key) ≤ n := by
  apply (size_transpose_le (fun i => [key i])).trans
  simp

-- Sketch: A witness of surjectivity occurs in the corresponding bucket.
theorem nonempty (h : Function.Surjective key) (j : Fin m) : row (rows key) j ≠ [] := by
  obtain ⟨i, hi⟩ := h j
  exact List.ne_nil_of_mem ((mem key j i).mpr hi)

/-- A table of representatives based on the actual preimage buckets. -/
def inverse (h : Function.Surjective key) : Vector (Fin n) m :=
  let t := rows key
  Vector.ofFn fun j => (row t j).head (nonempty key h j)

-- Sketch: Reading the head selects an actual element of the bucket.
theorem right (h : Function.Surjective key) (j : Fin m) :
    key (Method.readVector (inverse key h) j) = j := by
  simp only [Method.readVector, inverse, Vector.getElem_ofFn, Fin.eta]
  exact (mem key j _).mp (List.head_mem _)

-- Sketch: Injectivity of the key map makes the representative unique.
theorem left (h : Function.Bijective key) (i : Fin n) :
    Method.readVector (inverse key h.2) (key i) = i :=
  h.1 (right key h.2 _)

end Engine.Fibers
