import BlockFlow.Approx.Level.Mixing

/-!
# L10: from one vector to simultaneous mixing of output cells

LRW §5.4, property (2). Every demand is supported on its own
cluster. At a vertex the aggregate equals the demand of the
unique cluster containing it.
-/

namespace BlockFlow.Approx.Level

open BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ} {P Q : Fin n → ℕ}

-- Sketch: Two vertices of the same cluster have the same label.
private theorem unique_cluster (C : Clusters Q) {v : Fin n} (hv : v ∈ C.val) :
    C.val = cluster Q v := by
  obtain ⟨u, hu⟩ := C.property
  rw [hu] at hv ⊢
  have he := (mem_filter.mp hv).2
  simp [cluster, he]

-- Sketch: At each member of C the aggregate equals the contribution
-- from C. Therefore its sum over C is the total demand of C.
theorem demand_of_clusters (b : Clusters Q → Fin n → ℝ)
    (hb : ∀ C, ZeroSum (b C) ∧ ∀ v, |b C v| ≤ mixWeight G c P C.val v) :
    LocalDemand G c P univ Q (fun v => ∑ C, b C v) := by
  classical
  have hout (C : Clusters Q) (v : Fin n) (hv : v ∉ C.val) : b C v = 0 := by
    simpa [mixWeight, hv] using (hb C).2 v
  have hsum (C : Clusters Q) {v : Fin n} (hv : v ∈ C.val) : ∑ D, b D v = b C v := by
    apply sum_eq_single C
    · intro D _ hne
      exact hout D v fun h => hne (Subtype.ext ((unique_cluster D h).trans
        (unique_cluster C hv).symm))
    · simp
  let own (v : Fin n) : Clusters Q := ⟨cluster Q v, v, rfl⟩
  constructor
  · intro v _
    rw [cell, univ_inter]
    calc
      _ = ∑ u ∈ (own v).val, b (own v) u := sum_congr rfl fun _ hu => hsum (own v) hu
      _ = ∑ u, b (own v) u := sum_subset (subset_univ _) (fun u _ hu => hout (own v) u hu)
      _ = 0 := (hb (own v)).1
  · intro v
    rw [cell, univ_inter, hsum (own v) (show v ∈ (own v).val by simp [own, cluster])]
    exact (hb (own v)).2 v

-- Sketch: Inside the root the induced capacities are the original ones.
theorem mixes_root (p : Params G c) (Q : Fin n → ℕ) (k : ℕ)
    (h : MixesPartition p univ k Q) :
    MixesSimul G c (fun C : Clusters Q => mixWeight G c p.top C.val) (k * p.mixCost) := by
  intro b hb
  have hc : indCap G c univ = c := by funext e; simp [indCap]
  exact cmg_routable_mono G _ (fun e => (congrFun hc e).le)
    (mul_nonneg (Nat.cast_nonneg _) p.mixCost_pos.le) (h _ (demand_of_clusters b hb))

end BlockFlow.Approx.Level
