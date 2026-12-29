import BlockFlow.Approx.Fair.Residual
import BlockFlow.Approx.Fair.SweepOrder

/-!
# The residual cut sweep

Li and Li, *A Simple and Fast Algorithm for Fair Cuts*, §2. In the box
linear oracle each edge sends its maximum allowed flow from lower to
higher potential. Consequently every lower threshold cut is saturated
in the outgoing direction. A positive pairing of the residual error
with the potential certifies a lower threshold cut of insufficient
residual capacity. The statement permits zero-capacity, frozen, and
parallel edges, as well as loops.
-/

namespace BlockFlow.Approx.Fair

open BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} (G : Digraph n m)

/-- Maximize the edgewise pairing with the gradient over the residual box. -/
noncomputable def boxOptimizer (u : Box m) (p : Fin n → ℝ) (e : Fin m) : ℝ :=
  if 0 < G.grad p e then u.fwd e else -u.back e

-- Sketch: Either endpoint of the interval belongs to the interval since both
-- forward and backward residual capacities are nonnegative.
theorem boxOptimizer_fits {u : Box m} {c : Fin m → ℝ} (hu : u.Valid c) (p : Fin n → ℝ) :
    u.Fits (boxOptimizer G u p) := by
  intro e
  have hle : -u.back e ≤ u.fwd e := by linarith [hu.fwd e, hu.back e]
  unfold boxOptimizer
  split_ifs
  · exact ⟨hle, le_rfl⟩
  · exact ⟨le_rfl, hle⟩

-- Sketch: The pairing identity moves the linear objective to edges. For a
-- positive gradient the upper endpoint maximizes each product, and otherwise
-- the lower endpoint maximizes it.
theorem boxOptimizer_optimal {u : Box m} {h : Fin m → ℝ} (hf : u.Fits h)
    (p : Fin n → ℝ) : ∑ v, p v * G.inflow h v ≤ ∑ v, p v * G.inflow (boxOptimizer G u p) v := by
  rw [G.sum_mul_inflow, G.sum_mul_inflow]
  apply sum_le_sum
  intro e _
  unfold boxOptimizer
  split_ifs with hg
  · exact mul_le_mul_of_nonneg_left (hf e).2 hg.le
  · exact mul_le_mul_of_nonpos_left (hf e).1 (le_of_not_gt hg)

-- Sketch: The directed boundary expression sums only nonnegative capacities.
theorem residual_nonneg {u : Box m} {c : Fin m → ℝ} (hu : u.Valid c) (X : Finset (Fin n)) :
    0 ≤ residual G u X := by
  unfold residual
  exact sum_nonneg fun e _ => add_nonneg
    (by split_ifs; exacts [hu.fwd e, le_rfl]) (by split_ifs; exacts [hu.back e, le_rfl])

-- Sketch: Pairing inflow with the indicator gives the cut sum, then the incidence
-- identity converts the pairing to edge terms. Edges crossing a lower threshold
-- have strictly positive gradient when leaving and strictly negative gradient
-- when entering, so the maximizer saturates the directed residual capacity on
-- each of them. Internal and external edges both have zero indicator gradient.
theorem cutDemand_boxOptimizer_lower (u : Box m) (p : Fin n → ℝ) (a : ℝ) :
    cutDemand (G.inflow (boxOptimizer G u p)) (lower p a) = -residual G u (lower p a) := by
  let X := lower p a
  have hpair : cutDemand (G.inflow (boxOptimizer G u p)) X =
      ∑ v, indicator X v * G.inflow (boxOptimizer G u p) v := by
    unfold cutDemand indicator
    symm
    calc
      _ = ∑ v, if v ∈ X then G.inflow (boxOptimizer G u p) v else 0 := by
        apply sum_congr rfl
        intro v _
        by_cases hv : v ∈ X <;> simp [hv]
      _ = _ := by rw [← sum_filter]; simp
  change cutDemand (G.inflow (boxOptimizer G u p)) X = -residual G u X
  rw [hpair, G.sum_mul_inflow, residual, ← sum_neg_distrib]
  apply sum_congr rfl
  intro e _
  by_cases ht : G.tail e ∈ X
  · by_cases hh : G.head e ∈ X
    · simp [Digraph.grad, indicator, ht, hh]
    · have hg : 0 < G.grad p e := by
        have ht' := (mem_lower p a (G.tail e)).mp ht
        have hh' := lt_of_not_ge fun h => hh ((mem_lower p a (G.head e)).mpr h)
        exact sub_pos.mpr (ht'.trans_lt hh')
      simp only [boxOptimizer, hg, if_true]
      simp [Digraph.grad, indicator, ht, hh]
  · by_cases hh : G.head e ∈ X
    · have hg : ¬ 0 < G.grad p e := by
        have ht' := lt_of_not_ge fun h => ht ((mem_lower p a (G.tail e)).mpr h)
        have hh' := (mem_lower p a (G.head e)).mp hh
        exact not_lt_of_ge (sub_nonpos.mpr (hh'.trans ht'.le))
      simp only [boxOptimizer, hg, if_false]
      simp [Digraph.grad, indicator, ht, hh]
    · simp [Digraph.grad, indicator, ht, hh]

-- Sketch: The residual demand has zero sum. A positive pairing implies some lower
-- threshold has negative residual demand. Its inflow cut sum equals minus the
-- entire residual capacity, by saturation of all outgoing directions.
theorem exists_residual_cut_of_pairing (u : Box m) (p : Fin n → ℝ) {b : Fin n → ℝ}
    (hb : ZeroSum b) (hpair : 0 < ∑ v, p v * (b v - G.inflow (boxOptimizer G u p) v)) :
    ∃ a : ℝ, residual G u (lower p a) < -cutDemand b (lower p a) := by
  have hz : ZeroSum (fun v => b v - G.inflow (boxOptimizer G u p) v) := by
    unfold ZeroSum at hb ⊢
    rw [sum_sub_distrib, hb, G.sum_inflow, sub_zero]
  obtain ⟨a, ha⟩ := exists_lower_cut_neg hz p hpair
  refine ⟨a, ?_⟩
  have he : cutDemand (fun v => b v - G.inflow (boxOptimizer G u p) v) (lower p a) =
      cutDemand b (lower p a) + residual G u (lower p a) := by
    rw [show cutDemand (fun v => b v - G.inflow (boxOptimizer G u p) v) (lower p a) =
        cutDemand b (lower p a) - cutDemand (G.inflow (boxOptimizer G u p)) (lower p a) by
      simp [cutDemand, sum_sub_distrib], cutDemand_boxOptimizer_lower, sub_neg_eq_add]
  rw [he] at ha
  linarith

-- Sketch: The target has equal and opposite contributions on the two terminals.
theorem target_zeroSum (s t : Fin n) (τ : ℝ) : ZeroSum (target s t τ) := by
  unfold ZeroSum target
  rw [sum_sub_distrib]
  simp

-- Sketch: Sum the terminal indicators within the cut, permitting coincident terminals.
theorem target_cutDemand (s t : Fin n) (τ : ℝ) (X : Finset (Fin n)) :
    cutDemand (target s t τ) X = (if t ∈ X then τ else 0) - (if s ∈ X then τ else 0) := by
  unfold cutDemand target
  rw [sum_sub_distrib]
  simp

-- Sketch: For a positive terminal demand, a cut requiring more capacity than the
-- nonnegative residual capacity must contain s and omit t. Its required amount
-- is then τ. Use the lower cut obtained by the pairing argument.
theorem residual_cut_of_target_pairing {u : Box m} {c : Fin m → ℝ} (hu : u.Valid c)
    (p : Fin n → ℝ) (s t : Fin n) {τ : ℝ} (hτ : 0 < τ)
    (hpair : 0 < ∑ v, p v * (target s t τ v - G.inflow (boxOptimizer G u p) v)) :
    ∃ X : Finset (Fin n), s ∈ X ∧ t ∉ X ∧ residual G u X < τ := by
  obtain ⟨a, ha⟩ := exists_residual_cut_of_pairing G u p (target_zeroSum s t τ) hpair
  let X := lower p a
  have hres := residual_nonneg G hu X
  change residual G u X < -cutDemand (target s t τ) X at ha
  rw [target_cutDemand] at ha
  by_cases hs : s ∈ X <;> by_cases ht : t ∈ X <;> simp [hs, ht] at ha
  · linarith
  · exact ⟨X, hs, ht, ha⟩
  · linarith
  · linarith

end BlockFlow.Approx.Fair
