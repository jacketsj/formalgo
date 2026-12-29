import BlockFlow.Approx.Hierarchy

/-!
# Elementary routing operations

LRW §§4–5. Combining flows uses only the linearity of divergence
and the triangle inequality. Congestion can be increased even on
an induced graph, where capacities outside the parent are zero.
-/

namespace BlockFlow.Approx

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
  {b d : Fin n → ℝ} {α γ : ℝ}

-- Sketch: The all-zero flow uses no capacity.
theorem route_zero : Routable G c (fun _ => 0) 0 :=
  ⟨fun _ => 0, by simp [Digraph.inflow], by simp⟩

-- Sketch: Replace the demand by an equal function.
theorem route_congr (h : ∀ v, b v = d v) (hb : Routable G c b α) :
    Routable G c d α := funext h ▸ hb

-- Sketch: Keep the same flow and enlarge every edge budget.
theorem route_mono (hc : ∀ e, 0 ≤ c e) (hαγ : α ≤ γ) (hb : Routable G c b α) :
    Routable G c b γ := by
  obtain ⟨f, hf, hcap⟩ := hb
  exact ⟨f, hf, fun e => (hcap e).trans (mul_le_mul_of_nonneg_right hαγ (hc e))⟩

-- Sketch: Sum the two witnesses and add their absolute edge bounds.
theorem route_add (hb : Routable G c b α) (hd : Routable G c d γ) :
    Routable G c (fun v => b v + d v) (α + γ) := by
  obtain ⟨f, hf, hfc⟩ := hb
  obtain ⟨g, hg, hgc⟩ := hd
  refine ⟨f + g, fun v => by rw [G.inflow_add, hf, hg], fun e => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hfc e) (hgc e))

-- Sketch: Scale the flow by the same nonnegative scalar as the demand.
theorem route_scale (r : ℝ) (hr : 0 ≤ r) (hb : Routable G c b α) :
    Routable G c (fun v => r * b v) (r * α) := by
  obtain ⟨f, hf, hfc⟩ := hb
  refine ⟨r • f, fun v => by rw [G.inflow_smul, hf], fun e => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hfc e) hr

end BlockFlow.Approx
