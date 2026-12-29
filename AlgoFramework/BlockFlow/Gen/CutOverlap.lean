import BlockFlow.Gen.CutCoords

/-!
# Cut membership and incidence counts

Paper §4 and LRW §4. Count positions in the family, including repeated
sets. A per-vertex bound controls both the space to store cuts and the
work to scan incidence lists. Vertex weights may count degrees.
-/

namespace BlockFlow.Gen.CutCoords

open Finset

variable {n L : ℕ} {𝒞 : List (Finset (Fin n))}

/-- Each vertex occurs in at most L positions in the cut list. -/
def Overlap (𝒞 : List (Finset (Fin n))) (L : ℕ) : Prop :=
  ∀ v, (univ.filter fun k => v ∈ 𝒞.get k).card ≤ L

-- Sketch: Count each vertex once per occurrence, then use the overlap bound.
theorem Overlap.weighted (h : Overlap 𝒞 L) (w : Fin n → ℕ) :
    (∑ k, ∑ v ∈ 𝒞.get k, w v) ≤ L * ∑ v, w v := by
  have he (k : Fin 𝒞.length) :
      ∑ v ∈ 𝒞.get k, w v = ∑ v, if v ∈ 𝒞.get k then w v else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [he]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (h v)

-- Sketch: Give every vertex weight one.
theorem Overlap.total (h : Overlap 𝒞 L) : (∑ k, (𝒞.get k).card) ≤ L * n := by
  simpa using h.weighted (fun _ => 1)

-- Sketch: Nonempty cuts charge at least one occurrence.
theorem Overlap.length_le (h : Overlap 𝒞 L) (hne : ∀ C ∈ 𝒞, C.Nonempty) :
    𝒞.length ≤ L * n := by
  have hsum : (∑ _ : Fin 𝒞.length, 1) ≤ ∑ k, (𝒞.get k).card :=
    sum_le_sum fun k _ => card_pos.mpr (hne _ (List.get_mem _ _))
  exact le_trans (by simpa using hsum) h.total

-- Sketch: Indexing a duplicate-free list gives an injection into the
-- possible sets through each vertex.
theorem overlap_of_cover (hnd : 𝒞.Nodup) (sets : Fin n → Finset (Finset (Fin n)))
    (hcard : ∀ v, (sets v).card ≤ L)
    (hmem : ∀ v C, C ∈ 𝒞 → v ∈ C → C ∈ sets v) : Overlap 𝒞 L := by
  intro v
  apply le_trans _ (hcard v)
  refine card_le_card_of_injOn 𝒞.get ?_ ?_
  · intro k hk
    exact hmem _ _ (List.get_mem _ _) (mem_filter.mp hk).2
  · exact (List.nodup_iff_injective_get.mp hnd).injOn

/-- The cut oracle contract used by refinement. Only the quality proof
depends on the current capacities. Overlap bounds list sizes and row sums. -/
structure SparseGuarantee {m : ℕ} (G : Digraph n m) (w : Fin m → ℝ)
    (𝒞 : List (Finset (Fin n))) (q : ℝ) (L : ℕ) : Prop where
  quality : CongestionGuarantee G w 𝒞 q
  cover : ∀ v : Fin n, {v} ∈ 𝒞
  overlap : Overlap 𝒞 L
  nonempty : ∀ C ∈ 𝒞, C.Nonempty

end BlockFlow.Gen.CutCoords
