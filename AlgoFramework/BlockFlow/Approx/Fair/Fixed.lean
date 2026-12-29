import BlockFlow.Approx.Fair.Primitive
import BlockFlow.Approx.Routing

/-!
# L8: fixed cut constraints and exact routing witnesses

D26. A fixed family controls which demands have a routing of
small congestion. These witnesses are used in the analysis only.
The correction algorithm will route by repeated applications of
the directed primitive followed by a maximum spanning forest.
-/

namespace BlockFlow.Approx.Fair

open BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}
    {cuts : List (Finset (Fin n))} {q : ℝ}

/-- The property supplied by the lower-level auxiliary cut family.
The capacities can vanish and the graph may be disconnected. -/
def Fixed (G : Digraph n m) (c : Fin m → ℝ) (cuts : List (Finset (Fin n))) (q : ℝ) : Prop :=
  ∀ b, ZeroSum b → (∀ C ∈ cuts, |cutDemand b C| ≤ G.boundary c C) → Routable G c b q

-- Sketch: Divide the demand by the positive scale, apply the
-- fixed-capacity guarantee, and rescale the resulting flow.
theorem Fixed.scaled (h : Fixed G c cuts q) {d : Fin n → ℝ} (hd : ZeroSum d)
    {r : ℝ} (hr : 0 < r) (hc : ∀ C ∈ cuts, |cutDemand d C| ≤ r * G.boundary c C) :
    Routable G c d (r * q) := by
  have hz : ZeroSum (fun v => r⁻¹ * d v) := by
    unfold ZeroSum at hd ⊢
    rw [← mul_sum, hd, mul_zero]
  have hu : Routable G c (fun v => r⁻¹ * d v) q := by
    apply h _ hz
    intro C hC
    rw [cutDemand, ← mul_sum, abs_mul, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr]
    exact hc C hC
  exact route_congr G c (fun v => mul_inv_cancel_left₀ hr.ne' (d v))
    (route_scale G c r hr.le hu)

/-- Imbalance left after a partial routing of b. -/
noncomputable def remainder (G : Digraph n m) (b : Fin n → ℝ) (f : Fin m → ℝ) (v : Fin n) :
    ℝ := b v - G.inflow f v

-- Sketch: The total inflow of any edge vector is zero.
theorem remainder_zeroSum {b : Fin n → ℝ} (hb : ZeroSum b) (f : Fin m → ℝ) :
    ZeroSum (remainder G b f) := by
  unfold ZeroSum at hb ⊢
  unfold remainder
  rw [sum_sub_distrib, hb, G.sum_inflow, sub_zero]

-- Sketch: An exact witness identifies the sum of demands with
-- the sum of net inflows.
theorem sum_zero_of_route {b : Fin n → ℝ} {κ : ℝ} (h : Routable G c b κ) :
    ZeroSum b := by
  obtain ⟨f, hf, _⟩ := h
  rw [← funext hf]
  exact G.sum_inflow f

-- Sketch: The row errors are precisely the cut demands of the
-- remaining imbalance.
theorem Fixed.remainder_route (h : Fixed G c cuts q) {b : Fin n → ℝ} {f : Fin m → ℝ}
    (hb : ZeroSum b) {r : ℝ} (hr : 0 < r) (hacc : ∀ C ∈ cuts, Accurate G b f c C r) :
    Routable G c (remainder G b f) (r * q) :=
  h.scaled (remainder_zeroSum hb f) hr hacc

end BlockFlow.Approx.Fair
