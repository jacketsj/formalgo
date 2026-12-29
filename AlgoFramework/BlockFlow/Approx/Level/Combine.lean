import BlockFlow.Approx.Routing
import BlockFlow.Approx.CMGCapacity

/-!
# L10: congestion for sibling subgraphs

LRW §5.4. Every edge is internal to at most one child.
-/

namespace BlockFlow.Approx.Level

open Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

-- Sketch: The tail rules out at least one induced capacity.
theorem capacity_siblings (hc : ∀ e, 0 ≤ c e) {A U : Finset (Fin n)} (hUA : U ⊆ A)
    (e : Fin m) : indCap G c U e + indCap G c (A \ U) e ≤ indCap G c A e := by
  by_cases h : G.tail e ∈ U
  · have h0 : indCap G c (A \ U) e = 0 := by simp [indCap, h]
    rw [h0, add_zero]
    exact cmg_indCap_mono G c hc hUA _
  · have h0 : indCap G c U e = 0 := by simp [indCap, h]
    rw [h0, zero_add]
    exact cmg_indCap_mono G c hc sdiff_subset _

-- Sketch: Apply the capacity bound after the triangle inequality.
theorem route_siblings (hc : ∀ e, 0 ≤ c e) {A U : Finset (Fin n)} (hUA : U ⊆ A)
    {κ : ℝ} (hκ : 0 ≤ κ) {b₁ b₂ : Fin n → ℝ}
    (hl : Routable G (indCap G c U) b₁ κ) (hr : Routable G (indCap G c (A \ U)) b₂ κ) :
    Routable G (indCap G c A) (fun v => b₁ v + b₂ v) κ := by
  obtain ⟨f, hf, hfc⟩ := hl
  obtain ⟨g, hg, hgc⟩ := hr
  refine ⟨f + g, fun v => by rw [G.inflow_add, hf, hg], fun e => ?_⟩
  refine (abs_add_le _ _).trans ((add_le_add (hfc e) (hgc e)).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (capacity_siblings G c hc hUA e) hκ

end BlockFlow.Approx.Level
