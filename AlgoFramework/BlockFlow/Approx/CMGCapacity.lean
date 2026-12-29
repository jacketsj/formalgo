import BlockFlow.Approx.Trimming
import BlockFlow.Approx.FlowMatrix

/-!
# Capacity and cut arithmetic for the cut-matching invariant

LRW App. A, Lemma `set-R` and the D19 replacement for trimming. Induced
subgraphs use zero capacity on excluded edges, so their flows can all be
combined in the original indexing. The boundary of a union is dominated
by the sum of constituent boundaries, also at a prescribed outer vertex.
-/

namespace BlockFlow.Approx

open BlockFlow Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

-- Sketch: A capacity is either a nonnegative original capacity or zero.
theorem cmg_indCap_nonneg (hc : ∀ e, 0 ≤ c e) (A : Finset (Fin n)) (e : Fin m) :
    0 ≤ indCap G c A e := by
  unfold indCap
  split_ifs <;> simp [hc]

-- Sketch: Any edge with both endpoints in B also lies wholly within A when B ⊆ A.
theorem cmg_indCap_mono (hc : ∀ e, 0 ≤ c e) {B A : Finset (Fin n)} (hBA : B ⊆ A)
    (e : Fin m) : indCap G c B e ≤ indCap G c A e := by
  by_cases hB : G.tail e ∈ B ∧ G.head e ∈ B
  · have hA : G.tail e ∈ A ∧ G.head e ∈ A := ⟨hBA hB.1, hBA hB.2⟩
    simp [indCap, hB, hA]
  · rw [indCap, if_neg hB]
    exact cmg_indCap_nonneg G c hc A e

-- Sketch: A routing witness is preserved when capacities are increased.
theorem cmg_routable_mono {c' : Fin m → ℝ} (hc : ∀ e, c e ≤ c' e) {κ : ℝ} (hκ : 0 ≤ κ)
    {b : Fin n → ℝ} (h : Routable G c b κ) : Routable G c' b κ := by
  obtain ⟨f, hfdiv, hfb⟩ := h
  exact ⟨f, hfdiv, fun e => (hfb e).trans (mul_le_mul_of_nonneg_left (hc e) hκ)⟩

-- Sketch: The same monotonicity applies to the joint absolute load of all pairs.
theorem cmg_pairRoutable_mono {c' : Fin m → ℝ} (hc : ∀ e, c e ≤ c' e) {κ : ℝ} (hκ : 0 ≤ κ)
    {F : Fin n → Fin n → ℝ} (h : PairRoutable G c F κ) : PairRoutable G c' F κ := by
  obtain ⟨f, hfdiv, hfb⟩ := h
  exact ⟨f, hfdiv, fun e => (hfb e).trans (mul_le_mul_of_nonneg_left (hc e) hκ)⟩

-- Sketch: Each edge contributes zero to the empty boundary.
theorem cmg_boundary_empty : G.boundary c ∅ = 0 := by
  simp [Digraph.boundary, Digraph.Crosses]

-- Sketch: Each edge crossing a union crosses at least one of its two constituents; sum
-- the per-edge inequalities using nonnegativity.
theorem cmg_boundary_union_le (hc : ∀ e, 0 ≤ c e) (R S : Finset (Fin n)) :
    G.boundary c (R ∪ S) ≤ G.boundary c R + G.boundary c S := by
  unfold Digraph.boundary
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  unfold Digraph.Crosses
  simp only [Finset.mem_union]
  split_ifs with hUnion hR hS <;> try linarith [hc e]
  exfalso
  tauto

-- Sketch: Every term of the incident boundary capacity is nonnegative.
theorem cmg_capTo_nonneg (hc : ∀ e, 0 ≤ c e) (S : Finset (Fin n)) (v : Fin n) :
    0 ≤ capTo G c S v := by
  unfold capTo
  exact Finset.sum_nonneg (fun e _ => hc e)

-- Sketch: No edge can have an endpoint in the empty set.
theorem cmg_capTo_empty (v : Fin n) : capTo G c ∅ v = 0 := by
  simp [capTo]

-- Sketch: For any edge from v to R ∪ S with v outside the union, it is counted at least
-- once in the sum of the two incident boundary capacities. Other terms are nonnegative.
theorem cmg_capTo_union_le (hc : ∀ e, 0 ≤ c e) (R S : Finset (Fin n)) (v : Fin n) :
    capTo G c (R ∪ S) v ≤ capTo G c R v + capTo G c S v := by
  classical
  unfold capTo
  simp only [Finset.sum_filter, Finset.mem_union, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  split_ifs with hUnion hR hS <;> try linarith [hc e]
  exfalso
  tauto

end BlockFlow.Approx
