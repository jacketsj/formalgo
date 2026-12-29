import BlockFlow.Approx.Fair.Residual

/-!
# L8: rescaling after the exact imbalance correction

D26. Freeze at forward saturation 1−ε/4. A correction of congestion
at most ε/8 loses at most that much on any crossing edge. Scale
the whole flow down by 1+ε/8 to recover feasibility while retaining
forward saturation at least 1/(1+ε).
-/

namespace BlockFlow.Approx.Fair

-- Sketch: Clear the two positive denominators. The remaining
-- quadratic slack is nonnegative throughout the interval (0,1].
theorem forward_rescale {ε x f r : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) (hx : 0 ≤ x)
    (hf : (1 - ε / 4) * x ≤ f) (hr : |r| ≤ ε / 8 * x) :
    x / (1 + ε) ≤ (1 + ε / 8)⁻¹ * (f + r) := by
  have hs : 1 + ε / 8 ≤ (1 + ε) * (1 - ε / 4 - ε / 8) := by
    nlinarith
  rw [le_inv_mul_iff₀ (by positivity), ← mul_div_assoc, div_le_iff₀ (by positivity)]
  calc
    _ ≤ (1 + ε) * (1 - ε / 4 - ε / 8) * x := mul_le_mul_of_nonneg_right hs hx
    _ = ((1 - ε / 4 - ε / 8) * x) * (1 + ε) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hr).1]) (by positivity)

variable {n m : ℕ}

/-- Add the exact correction before rescaling. -/
noncomputable def rescale (ε : ℝ) (f r : Fin m → ℝ) : Fin m → ℝ :=
  (1 + ε / 8)⁻¹ • (f + r)

-- Sketch: Capacity follows by the triangle inequality. Inflow
-- scales linearly, so only the two terminals can be unbalanced.
-- Apply the forward estimate in the direction leaving the cut.
theorem rescale_fair (G : Digraph n m) (c : Fin m → ℝ) {s t : Fin n}
    {S : Finset (Fin n)} {f r : Fin m → ℝ} {ε value : ℝ}
    (he : 0 < ε) (he1 : ε ≤ 1) (hs : s ∈ S) (ht : t ∉ S)
    (hf : ∀ e, |f e| ≤ c e) (hr : ∀ e, |r e| ≤ ε / 8 * c e)
    (hb : ∀ v, G.inflow r v = target s t value v - G.inflow f v)
    (hsat : ∀ e, (G.tail e ∈ S → G.head e ∉ S → (1 - ε / 4) * c e ≤ f e) ∧
      (G.head e ∈ S → G.tail e ∉ S → (1 - ε / 4) * c e ≤ -f e)) :
    FairPair G c s t (1 + ε) S (rescale ε f r) := by
  refine ⟨hs, ht, ?_, ?_, ?_⟩
  · intro e
    simp only [rescale, Pi.smul_apply, smul_eq_mul, Pi.add_apply, abs_mul,
      abs_of_pos (by positivity : 0 < (1 + ε / 8)⁻¹)]
    rw [inv_mul_le_iff₀ (by positivity)]
    exact (abs_add_le _ _).trans ((add_le_add (hf e) (hr e)).trans (le_of_eq (by ring)))
  · intro v hvs hvt
    rw [rescale, G.inflow_smul, G.inflow_add, hb]
    simp [target, hvs, hvt]
  · intro e
    have hc := (abs_nonneg _).trans (hf e)
    simp only [rescale, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    refine ⟨fun h₁ h₂ => forward_rescale he he1 hc ((hsat e).1 h₁ h₂) (hr e), ?_⟩
    intro h₁ h₂
    rw [← mul_neg, neg_add]
    exact forward_rescale he he1 hc ((hsat e).2 h₁ h₂) (by simpa using hr e)

end BlockFlow.Approx.Fair
