import BlockFlow.Approx.Level.Join
import BlockFlow.Approx.Trimming

/-!
# L10: local demands on a partition

LRW §5.4, simultaneous mixing. Each vertex belongs to a unique
output cell. Encode a family of demands by its pointwise sum, which
is zero-sum on every cell and vanishes outside the parent. Passing
to a child then means restricting one vector.
-/

namespace BlockFlow.Approx.Level

open BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}
  {A U : Finset (Fin n)} {P Q l r : Fin n → ℕ} {b : Fin n → ℝ}

/-- A cell inside the current parent. -/
def cell (A : Finset (Fin n)) (Q : Fin n → ℕ) (v : Fin n) : Finset (Fin n) :=
  A ∩ cluster Q v

/-- Restriction of a demand to a child. -/
def restrictTo (A : Finset (Fin n)) (b : Fin n → ℝ) (v : Fin n) : ℝ :=
  if v ∈ A then b v else 0

/-- The simultaneous demand condition written as one vector. -/
structure LocalDemand (G : Digraph n m) (c : Fin m → ℝ) (P : Fin n → ℕ)
    (A : Finset (Fin n)) (Q : Fin n → ℕ) (b : Fin n → ℝ) : Prop where
  zero : ∀ v ∈ A, ∑ u ∈ cell A Q v, b u = 0
  bound : ∀ v, |b v| ≤ dW G c P (cell A Q v) v

-- Sketch: A vertex in U can share its joined label only with a left vertex.
theorem cell_left (hUA : U ⊆ A) {v : Fin n} (hv : v ∈ U) :
    cell A (join U l r) v = cell U l v := by
  ext u
  simp only [cell, cluster, mem_inter, mem_filter, mem_univ, true_and, join_eq]
  exact ⟨fun h => (h.2.resolve_right fun hr => hr.2.1 hv).imp id And.right,
    fun h => ⟨hUA h.1, .inl ⟨h.1, hv, h.2⟩⟩⟩

-- Sketch: The odd labels correspond to the complementary child.
theorem cell_right {v : Fin n} (hv : v ∈ A \ U) :
    cell A (join U l r) v = cell (A \ U) r v := by
  ext u
  simp only [cell, cluster, mem_inter, mem_sdiff, mem_filter, mem_univ, true_and, join_eq]
  have hn := (mem_sdiff.mp hv).2
  simp [hn, and_assoc]

-- Sketch: Outside A the bound is zero because all cells lie in A.
theorem LocalDemand.outside (h : LocalDemand G c P A Q b) {v : Fin n} (hv : v ∉ A) :
    b v = 0 := by
  have hb := h.bound v
  simpa [dW, cell, hv] using hb

-- Sketch: Cell membership and the weighting agree inside the child.
-- Outside, both the restricted demand and its bound vanish.
theorem LocalDemand.restrict (h : LocalDemand G c P A Q b) (hUA : U ⊆ A)
    (he : ∀ v ∈ U, cell A Q v = cell U l v) :
    LocalDemand G c P U l (restrictTo U b) where
  zero v hv := by
    have hz := h.zero v (hUA hv)
    rw [he v hv] at hz
    exact (sum_congr rfl fun u hu => if_pos (mem_inter.mp hu).1).trans hz
  bound v := by
    by_cases hv : v ∈ U
    · rw [restrictTo, if_pos hv, ← he v hv]
      exact h.bound v
    · simp [restrictTo, hv, dW, cell]

-- Sketch: On a single cell, the cell sum is the entire sum.
theorem LocalDemand.single {q : ℕ} (h : LocalDemand G c P A (fun _ => q) b) :
    ZeroSum b ∧ ∀ v, |b v| ≤ dW G c P A v := by
  constructor
  · unfold ZeroSum
    rw [← sum_subset (subset_univ A) (fun v _ hv => h.outside hv)]
    rcases A.eq_empty_or_nonempty with he | ⟨v, hv⟩
    · simp [he]
    · simpa [cell, cluster] using h.zero v hv
  · simpa [cell, cluster] using h.bound

-- Sketch: By support, restricting to complementary children preserves
-- the complete demand when the two pieces are added back together.
theorem LocalDemand.split (h : LocalDemand G c P A Q b) (U : Finset (Fin n)) (v : Fin n) :
    restrictTo U b v + restrictTo (A \ U) b v = b v := by
  by_cases hv : v ∈ U
  · simp [restrictTo, hv]
  · by_cases ha : v ∈ A
    · simp [restrictTo, hv, ha]
    · simp [restrictTo, hv, ha, h.outside ha]

end BlockFlow.Approx.Level
