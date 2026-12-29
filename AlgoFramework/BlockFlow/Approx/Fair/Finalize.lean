import BlockFlow.Approx.Fair.Correction
import BlockFlow.Approx.Fair.Rescale
import BlockFlow.Approx.Fair.IterationState

/-!
# L8: from a successful residual iteration to a fair pair

D26. Each iteration pays ε/(24 N q) of fixed-row discrepancy.
After N calls the accumulated imbalance is routable at congestion
ε/24. Contraction and forest routing increase this to at most ε/8.
The final scaling preserves the stated fairness ratio.
-/

namespace BlockFlow.Approx.Fair

open BlockFlow.Gen.ForestRouting

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}
    {cuts : List (Finset (Fin n))} {F : Finset (Fin m)}
    {q ε : ℝ} {N : ℕ} {s t : Fin n}

/-- Uniform accuracy assigned to each call of the residual primitive. -/
noncomputable def accuracy (ε q : ℝ) (N : ℕ) : ℝ := ε / (24 * N * q)

-- Sketch: The denominator is at least 24. This meets the
-- mutable-row tolerance of one quarter of the freezing margin.
theorem accuracy_bounds (he : 0 < ε) (he1 : ε ≤ 1) (hq : 1 ≤ q) (hN : 0 < N) :
    0 < accuracy ε q N ∧ accuracy ε q N ≤ 1 ∧ accuracy ε q N ≤ ε / 4 / 4 := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hd : (24 : ℝ) ≤ 24 * N * q := by
    exact (le_mul_of_one_le_right (by norm_num) hn).trans
      (le_mul_of_one_le_right (by positivity) hq)
  have ha : accuracy ε q N ≤ ε / 24 :=
    div_le_div_of_nonneg_left he.le (by norm_num) hd
  have hq' : 0 < q := by linarith
  unfold accuracy at *
  exact ⟨by positivity, by linarith, by linarith⟩

/-- Add the residual correction and scale once at the end. -/
noncomputable def finish (G : Digraph n m) (c : Fin m → ℝ) (cuts : List (Finset (Fin n)))
    (s t : Fin n) (ε q : ℝ) (F : Finset (Fin m)) (a : IterationState n m) : Fin m → ℝ :=
  let d := remainder G (target s t a.value) a.flow
  rescale ε a.flow (correctFlow G c cuts q F (Nat.clog 2 m) (ε / 24) d)

-- Sketch: The fixed cut rows imply routability at congestion
-- Nηq=ε/24. Exact correction and uniform rescaling suffice for
-- feasibility and the two directed fair-cut inequalities.
theorem IterationSuccess.fair (h : Fixed G c cuts q) (hc : ∀ e, 0 ≤ c e)
    (hq : 1 ≤ q) (hF : MaxSpanningForest G c F) (he : 0 < ε) (he1 : ε ≤ 1)
    (hN : 0 < N) {a : IterationState n m}
    (ha : IterationSuccess G c cuts s t (ε / 4) (accuracy ε q N) N a) :
    FairPair G c s t (1 + ε) a.cut (finish G c cuts s t ε q F a) := by
  have het := (accuracy_bounds he he1 hq hN).1
  have hq' : 0 < q := by linarith
  have hr := h.remainder_route (target_zeroSum s t a.value)
    (by positivity : 0 < (N : ℝ) * accuracy ε q N) ha.accurate
  rw [show (N : ℝ) * accuracy ε q N * q = ε / 24 by unfold accuracy; field_simp] at hr
  obtain ⟨hbal, hcost⟩ := h.correctFlow_exact hc hq hF (by positivity) hr
  rw [show 3 * (ε / 24) = ε / 8 by ring] at hcost
  exact rescale_fair G c he he1 ha.source ha.sink ha.feasible hcost
    (fun v => congrFun hbal v) ha.saturated

end BlockFlow.Approx.Fair
