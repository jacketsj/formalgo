import BlockFlow.Approx.Level.Params
import BlockFlow.Approx.Repair.Setting

/-!
# Auxiliary terminal weights in a clustering level

LRW App. A and D22. The source on a cut-matching round consists of the
left-active degree term and the εφ loss allowance. Repair substitutes
the degree of edges into the removed set for the left-active term. A
positive terminal weight has a uniform scale because positive original
capacities and positive degree sums are at least one.
-/

namespace BlockFlow.Approx.Level.Params

open Finset BlockFlow.Gen.CutCoords

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ} (p : Params G c)

/-- Common fairness tolerance for all calls in this level. -/
noncomputable def ε : ℝ := (p.game ∅).ε

/-- Auxiliary hub capacity scale, also the minimum positive capacity bound. -/
noncomputable def γ : ℝ := p.ε * p.φ / 2

-- Sketch: The fairness tolerance depends only on the shared round count.
theorem game_ε (A : Finset (Fin n)) : (p.game A).ε = p.ε := rfl

-- Sketch: The game tolerance is positive and at most 1/18.
theorem ε_pos : 0 < p.ε := (p.game ∅).ε_pos

-- Sketch: The game tolerance uses the common positive round count.
theorem ε_le : p.ε ≤ 1 / 18 := (p.game ∅).ε_le

-- Sketch: The product of the positive tolerance and positive sparsity scale is positive.
theorem γ_pos : 0 < p.γ := div_pos (mul_pos p.ε_pos p.φ_pos) (by norm_num)

-- Sketch: ε≤1 and φ≤1/36 give γ≤φ≤1.
theorem γ_le_phi : p.γ ≤ p.φ := by
  unfold γ
  have h := mul_le_mul_of_nonneg_right (show p.ε ≤ 2 by linarith [p.ε_le]) p.φ_pos.le
  linarith

-- Sketch: The recursive sparsity scale is at most one.
theorem γ_le_one : p.γ ≤ 1 := p.γ_le_phi.trans (p.φ_le_loss.trans (p.loss_le.trans (by norm_num)))

/-- Source weight of the left-active vertices and the allowance for all vertices. -/
noncomputable def roundSource (A Ap Ar : Finset (Fin n)) (v : Fin n) : ℝ :=
  (if v ∈ Ap \ Ar then p.φ * dW G c p.top A v else 0) + p.ε * p.φ * dW G c p.top A v

/-- Sink weight on the selected right-active vertices. -/
noncomputable def roundSink (A Ar : Finset (Fin n)) (v : Fin n) : ℝ :=
  if v ∈ Ar then 12 * p.φ * dW G c p.top A v else 0

/-- The round auxiliary capacities, in the fixed original indexing. -/
noncomputable def roundCap (A Ap Ar : Finset (Fin n)) : Fin (m + (n + (n + n))) → ℝ :=
  auxCap G c p.top A p.γ (p.roundSource A Ap Ar) (p.roundSink A Ar)

/-- The final repair auxiliary capacities, in the same indexing. -/
noncomputable def repairCap (A R : Finset (Fin n)) : Fin (m + (n + (n + n))) → ℝ :=
  auxCap G c p.top A p.γ (Repair.source G c p.top A R p.ε p.φ) (Repair.sink G c p.top A R p.φ)

-- Sketch: Degree is a sum of at most m nonnegative capacities, each at most W.
theorem weight_le (A : Finset (Fin n)) (v : Fin n) : dW G c p.top A v ≤ (m : ℝ) * p.W := by
  unfold dW
  split_ifs
  · unfold degIn
    calc
      _ ≤ ∑ e : Fin m, c e := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun e _ _ => (p.pos e).le)
      _ ≤ ∑ _ : Fin m, p.W := sum_le_sum (fun e _ => p.upper e)
      _ = _ := by simp [nsmul_eq_mul]
  · exact mul_nonneg (Nat.cast_nonneg _) p.W_nonneg

-- Sketch: A nonzero degree sum has one original edge of capacity at least one.
theorem weight_gap (A : Finset (Fin n)) (v : Fin n) (h : 0 < dW G c p.top A v) :
    1 ≤ dW G c p.top A v := (p.game A).degree_gap v h

-- Sketch: Both active and loss terms have nonnegative coefficients and weights.
theorem roundSource_nonneg (A Ap Ar : Finset (Fin n)) (v : Fin n) : 0 ≤ p.roundSource A Ap Ar v := by
  have hd := (p.game A).weight_nonneg v
  unfold roundSource
  exact add_nonneg (by split_ifs; exacts [mul_nonneg p.φ_pos.le hd, le_rfl])
    (mul_nonneg (mul_nonneg p.ε_pos.le p.φ_pos.le) hd)

-- Sketch: Restrict the nonnegative degree weighting to the right-active set.
theorem roundSink_nonneg (A Ar : Finset (Fin n)) (v : Fin n) : 0 ≤ p.roundSink A Ar v := by
  have hd := (p.game A).weight_nonneg v
  unfold roundSink
  split_ifs
  · exact mul_nonneg (mul_nonneg (by norm_num) p.φ_pos.le) hd
  · exact le_rfl

-- Sketch: Whenever the source is positive, its degree is positive. The
-- εφ loss term alone then contributes at least εφ, which dominates γ.
theorem roundSource_gap (A Ap Ar : Finset (Fin n)) (v : Fin n)
    (h : 0 < p.roundSource A Ap Ar v) : p.γ ≤ p.roundSource A Ap Ar v := by
  have hd : 0 < dW G c p.top A v := by
    by_contra hno
    have hz := le_antisymm (le_of_not_gt hno) ((p.game A).weight_nonneg v)
    simp [roundSource, hz] at h
  have hscale := mul_le_mul_of_nonneg_left (p.weight_gap A v hd)
    (mul_nonneg p.ε_pos.le p.φ_pos.le)
  have hcoef : 0 ≤ p.ε * p.φ := mul_nonneg p.ε_pos.le p.φ_pos.le
  unfold γ roundSource
  split_ifs <;> nlinarith [mul_nonneg p.φ_pos.le hd.le]

-- Sketch: The nonzero right-active weight is 12φ times a degree ≥1, so
-- it is at least φ and hence at least γ.
theorem roundSink_gap (A Ar : Finset (Fin n)) (v : Fin n)
    (h : 0 < p.roundSink A Ar v) : p.γ ≤ p.roundSink A Ar v := by
  unfold roundSink at h ⊢
  split_ifs at h ⊢
  · have hd : 0 < dW G c p.top A v := by
      exact pos_of_mul_pos_right h (mul_nonneg (by norm_num) p.φ_pos.le)
    have hv := mul_le_mul_of_nonneg_left (p.weight_gap A v hd)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) p.φ_pos.le)
    linarith [p.γ_le_phi, p.φ_pos]
  · linarith

-- Sketch: A positive outer boundary at v has a contributing induced-capacity
-- edge. Its capacity is the original capacity, which is at least one.
include p in
theorem outer_gap (A R : Finset (Fin n)) (v : Fin n) (h : 0 < Repair.outer G c A R v) :
    1 ≤ Repair.outer G c A R v := by
  classical
  unfold Repair.outer at h ⊢
  split_ifs at h ⊢
  · unfold capTo at h ⊢
    have hnonneg := cmg_indCap_nonneg G c (fun e => (p.pos e).le) A
    obtain ⟨e, he, hp⟩ := (sum_pos_iff_of_nonneg (fun e _ => hnonneg e)).mp h
    have hg : 1 ≤ indCap G c A e := by
      unfold indCap at hp ⊢
      split_ifs at hp ⊢
      · exact p.lower e
      · linarith
    exact hg.trans (single_le_sum (fun e _ => hnonneg e) he)
  · linarith

-- Sketch: The outer degree is another partial sum of at most m capacities.
theorem outer_le (A R : Finset (Fin n)) (v : Fin n) : Repair.outer G c A R v ≤ (m : ℝ) * p.W := by
  classical
  unfold Repair.outer
  split_ifs
  · unfold capTo
    have hnonneg := cmg_indCap_nonneg G c (fun e => (p.pos e).le) A
    calc
      _ ≤ ∑ e : Fin m, indCap G c A e := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun e _ _ => hnonneg e)
      _ ≤ ∑ _ : Fin m, p.W := by
        apply sum_le_sum
        intro e _
        unfold indCap
        split_ifs
        · exact p.upper e
        · exact p.W_nonneg
      _ = _ := by simp [nsmul_eq_mul]
  · exact mul_nonneg (Nat.cast_nonneg _) p.W_nonneg

-- Sketch: A positive repair source either already has a positive outer boundary
-- degree, or must have a positive degree in the εφ term. Both cases dominate γ.
theorem repairSource_gap (A R : Finset (Fin n)) (v : Fin n)
    (h : 0 < Repair.source G c p.top A R p.ε p.φ v) :
    p.γ ≤ Repair.source G c p.top A R p.ε p.φ v := by
  have ho := Repair.outer_nonneg G c (fun e => (p.pos e).le) A R v
  have hd := (p.game A).weight_nonneg v
  have hv : 0 ≤ p.ε * p.φ * dW G c p.top A v := mul_nonneg
    (mul_nonneg p.ε_pos.le p.φ_pos.le) hd
  rcases ho.eq_or_lt with hz | hp
  · have hprod : 0 < p.ε * p.φ * dW G c p.top A v := by
      simpa [Repair.source, ← hz] using h
    have hdeg := p.weight_gap A v (pos_of_mul_pos_right hprod (mul_nonneg p.ε_pos.le p.φ_pos.le))
    have hscale := mul_le_mul_of_nonneg_left hdeg (mul_nonneg p.ε_pos.le p.φ_pos.le)
    unfold Repair.source γ
    linarith
  · have hgap := p.outer_gap A R v hp
    unfold Repair.source
    linarith [p.γ_le_one]

-- Sketch: Repair uses exactly the same sink formula, with the right-side set A\R.
theorem repairSink_gap (A R : Finset (Fin n)) (v : Fin n)
    (h : 0 < Repair.sink G c p.top A R p.φ v) :
    p.γ ≤ Repair.sink G c p.top A R p.φ v := p.roundSink_gap A (A \ R) v h

end BlockFlow.Approx.Level.Params
