import BlockFlow.Approx.Fair.Fixed

/-!
# L8: symmetric boxes reduce the residual demand

D26. A known feasible demand cannot produce the violated-cut
alternative of the directed primitive. On symmetric boxes the
returned augmentation therefore makes every fixed cut error small.
The fixed family converts that statement into half the congestion.
-/

namespace BlockFlow.Approx.Fair

open BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ} {κ q : ℝ}
    {cuts : List (Finset (Fin n))} {b : Fin n → ℝ}

/-- A bidirectional box with congestion allowance κ. -/
noncomputable def symmetric (c : Fin m → ℝ) (κ : ℝ) : Box m :=
  ⟨κ • c, κ • c⟩

-- Sketch: The two directed bounds are identical.
theorem symmetric_valid (hc : ∀ e, 0 ≤ c e) (hk : 0 ≤ κ) :
    (symmetric c κ).Valid (κ • c) := by
  have hn : ∀ e, 0 ≤ (κ • c) e := fun e => mul_nonneg hk (hc e)
  exact ⟨hn, hn, fun e => (two_mul _).symm.le⟩

-- Sketch: There is exactly one contribution κc on crossing
-- edges in either orientation and none on the remaining edges.
theorem residual_symmetric (G : Digraph n m) (c : Fin m → ℝ) (κ : ℝ) (X : Finset (Fin n)) :
    residual G (symmetric c κ) X = κ * G.boundary c X := by
  unfold residual Digraph.boundary
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  by_cases ht : G.tail e ∈ X <;> by_cases hh : G.head e ∈ X <;>
    simp [symmetric, Digraph.Crosses, ht, hh]

-- Sketch: Scale commutes with the sum over the crossing edges.
theorem boundary_scale (G : Digraph n m) (c : Fin m → ℝ) (κ : ℝ) (X : Finset (Fin n)) :
    G.boundary (κ • c) X = κ * G.boundary c X := by
  unfold Digraph.boundary
  rw [mul_sum]
  exact sum_congr rfl (fun e _ => by split <;> simp)

-- Sketch: Feasibility bounds the absolute demand of every cut.
-- In particular no cut can demand too much outward flow.
theorem symmetric_no_violation (hb : Routable G c b κ) (X : Finset (Fin n)) :
    ¬ Violation G b (symmetric c κ) X := by
  unfold Violation
  rw [residual_symmetric]
  exact not_lt_of_ge ((neg_le_abs _).trans (cutDemand_le_of_routable G c hb X))

-- Sketch: Each error bound is κ/(2q) times the unscaled capacity.
-- Multiply by the fixed quality q, obtaining congestion κ/2.
theorem Fixed.half (h : Fixed G c cuts q) (hq : 1 ≤ q) (hk : 0 < κ)
    (hb : Routable G c b κ) {f : Fin m → ℝ}
    (ha : ∀ C ∈ cuts, Accurate G b f (κ • c) C (1 / (2 * q))) :
    Routable G c (remainder G b f) (κ / 2) := by
  have hq' : 0 < q := by linarith
  rw [show κ / 2 = (1 / (2 * q) * κ) * q by field_simp]
  apply h.remainder_route (sum_zero_of_route hb) (by positivity)
  intro C hC
  have hC' := ha C hC
  unfold Accurate at hC' ⊢
  rw [boundary_scale, ← mul_assoc] at hC'
  exact hC'

end BlockFlow.Approx.Fair
