import BlockFlow.Approx.CMGMix

/-!
# Cut-matching flow matrices: initial values and preservation

LRW App. A (initialization, Claim `flow-vector-sum`, §A.3), for the T-round
analysis. Matrix indices range over all vertices; only the active set enters
the potential. The extra diagonal entries at inactive, zero-weight vertices
allow the existing flow-matrix lemmas to use a strictly positive weighting.
-/

namespace BlockFlow.Approx

open BlockFlow Finset

variable {n m : ℕ}

/-- Initial flow matrix, shipping every commodity to its own vertex. -/
def fmDiagonal (d : Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun u v => if u = v then d u else 0

-- Sketch: Only the diagonal contributes to a row sum.
theorem fmDiagonal_rowsum (d : Fin n → ℝ) (u : Fin n) :
    ∑ v, fmDiagonal d u v = d u := by
  simp [fmDiagonal]

-- Sketch: The diagonal entries are nonnegative, and the other entries vanish.
theorem fmDiagonal_nonneg (d : Fin n → ℝ) (hd : ∀ v, 0 ≤ d v) (u v : Fin n) :
    0 ≤ fmDiagonal d u v := by
  unfold fmDiagonal
  split_ifs <;> simp_all

-- Sketch: The zero flow routes a diagonal matrix: each nonzero pair has identical endpoints.
theorem fmDiagonal_routable (G : Digraph n m) (c : Fin m → ℝ) (d : Fin n → ℝ) :
    PairRoutable G c (fmDiagonal d) 0 := by
  refine ⟨fun _ _ _ => 0, ?_, ?_⟩
  · intro u v w
    by_cases h : u = v
    · subst v; simp [Digraph.inflow, pairDemand]
    · simp [Digraph.inflow, fmDiagonal, h]
  · intro e
    simp

-- Sketch: The new row is (1 − Σ matching/(2d(u))) times the old row plus nonnegative
-- neighbouring row fractions. The first coefficient is at least 1/2.
theorem fmUpdate_nonneg (d : Fin n → ℝ) (hd : ∀ v, 0 < d v)
    (F M : Fin n → Fin n → ℝ) (hF : ∀ u v, 0 ≤ F u v)
    (hM : ∀ u v, 0 ≤ M u v) (hrow : ∀ u, ∑ v, M u v ≤ d u) (u w : Fin n) :
    0 ≤ fmUpdate d F M u w := by
  have hcoef : 0 ≤ 1 - (∑ v, M u v) / (2 * d u) := by
    rw [sub_nonneg, div_le_iff₀ (mul_pos (by norm_num) (hd u))]
    linarith [hd u, hrow u]
  have hrewrite : fmUpdate d F M u w =
      (1 - (∑ v, M u v) / (2 * d u)) * F u w +
        ∑ v, M u v / (2 * d v) * F v w := by
    unfold fmUpdate
    have hterm : ∀ v, M u v / 2 * (F v w / d v - F u w / d u) =
        M u v / (2 * d v) * F v w - M u v / (2 * d u) * F u w := by
      intro v
      field_simp [(hd u).ne', (hd v).ne']
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    ring
  rw [hrewrite]
  exact add_nonneg (mul_nonneg hcoef (hF u w))
    (Finset.sum_nonneg (fun v _ => mul_nonneg
      (div_nonneg (hM u v) (mul_nonneg (by norm_num) (hd v).le)) (hF v w)))

-- Sketch: Each normalized row sums to one, hence the weighted mean also sums to one.
theorem fmMean_sum (d : Fin n → ℝ) (hd : ∀ v, 0 < d v) (F : Fin n → Fin n → ℝ)
    (hrow : ∀ u, ∑ v, F u v = d u) (A : Finset (Fin n)) (hA : A.Nonempty) :
    ∑ v, fmMean d F A v = 1 := by
  unfold fmMean
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [hrow]
  exact div_self (Finset.sum_pos (fun v _ => hd v) hA).ne'

-- Sketch: Positive weights and nonnegative matrix entries give a nonnegative mean.
theorem fmMean_nonneg (d : Fin n → ℝ) (hd : ∀ v, 0 ≤ d v) (F : Fin n → Fin n → ℝ)
    (hF : ∀ u v, 0 ≤ F u v) (A : Finset (Fin n)) (v : Fin n) :
    0 ≤ fmMean d F A v := by
  unfold fmMean
  exact div_nonneg (Finset.sum_nonneg (fun u _ => hF u v)) (Finset.sum_nonneg (fun u _ => hd u))

-- Sketch: The potential is a nonnegative weighted sum of squares.
theorem fmPot_nonneg (d : Fin n → ℝ) (hd : ∀ v, 0 ≤ d v) (F : Fin n → Fin n → ℝ)
    (A : Finset (Fin n)) : 0 ≤ fmPot d F A := by
  unfold fmPot
  exact Finset.sum_nonneg (fun u _ =>
    mul_nonneg (hd u) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

-- Sketch: Every entry of a normalized row and of its weighted mean lies in [0, 1]. Thus every
-- squared difference is at most one, and there are n terms per row. The loose bound suffices for
-- choosing a logarithmic number of rounds.
theorem fmDiagonal_potential_le (d : Fin n → ℝ) (hd : ∀ v, 0 < d v) (A : Finset (Fin n)) :
    fmPot d (fmDiagonal d) A ≤ (n : ℝ) * ∑ u ∈ A, d u := by
  by_cases hA : A.Nonempty
  · have hμ0 : ∀ v, 0 ≤ fmMean d (fmDiagonal d) A v :=
      fmMean_nonneg d (fun v => (hd v).le) _ (fmDiagonal_nonneg d (fun v => (hd v).le)) A
    have hμ1 : ∀ v, fmMean d (fmDiagonal d) A v ≤ 1 := by
      intro v
      rw [← fmMean_sum d hd _ (fmDiagonal_rowsum d) A hA]
      exact Finset.single_le_sum (fun u _ => hμ0 u) (Finset.mem_univ v)
    have hnorm : ∀ u v, fmDiagonal d u v / d u = if u = v then 1 else 0 := by
      intro u v
      unfold fmDiagonal
      split_ifs <;> simp [(hd u).ne']
    unfold fmPot
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u _
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (hd u).le
    calc
      (∑ v, (fmDiagonal d u v / d u - fmMean d (fmDiagonal d) A v) ^ 2) ≤ ∑ _ : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro v _
        rw [hnorm]
        split_ifs <;> nlinarith [hμ0 v, hμ1 v, mul_nonneg (hμ0 v) (sub_nonneg.mpr (hμ1 v))]
      _ = n := by simp
  · simp [Finset.not_nonempty_iff_eq_empty.mp hA, fmPot]

end BlockFlow.Approx
