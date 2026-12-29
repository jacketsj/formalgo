import BlockFlow.Rbcd.Budget.Initial
import BlockFlow.Rbcd.Budget.Stopping
import BlockFlow.Rbcd.General.Helpers

/-!
# L4: a uniform block rate cap

Paper §5.2. The same rate bound pays for drawing a block and for the
downward bracket in its scalar response. This bound is available at every
state strictly inside the stopping region.
-/

namespace BlockFlow.Rbcd.Budget

open Finset

variable {S : SaddleSystem} {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} {U s : ℝ}

-- Sketch: The sum of both dimensions is at most U. Substitute into the
-- bound for the singleton total rate.
theorem Initial.rate_bound (h : Initial S rs vs U) (hs : 0 ≤ s) :
    200 * (2 * (S.p + cutoff U) + ∑ j, |S.g j| +
      (1 + s * 1) * (S.N + cutoff U) + ∑ c, |S.F 0 c|) ≤ rate U s :=
  rate_le (by linarith [h.one_le]) hs
    (by linarith [h.dim, Nat.cast_nonneg (α := ℝ) S.p])
    (by linarith [h.dim, Nat.cast_nonneg (α := ℝ) S.N]) h.price h.primal

-- Sketch: A single block rate is at most the sum of all rates. Increase
-- both one-norms to the cutoff in the total-rate estimate.
theorem Initial.blockRate_le (h : Initial S rs vs U)
    (hs : ∀ c, ∑ j, |S.M c j| ≤ s) (hs0 : 0 ≤ s)
    (hk : ∀ i, (S.blockDim i : ℝ) ≤ 1) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (hr : (∑ c, |r c|) + ∑ j, |v j| < cutoff U) (i : Fin S.q) :
    S.blockRate r v i ≤ rate U s := by
  have hr' : ∑ c, |r c| ≤ cutoff U :=
    le_trans (le_add_of_nonneg_right (by positivity)) hr.le
  have hv' : ∑ j, |v j| ≤ cutoff U :=
    le_trans (le_add_of_nonneg_left (by positivity)) hr.le
  calc
    _ ≤ ∑ k, S.blockRate r v k :=
      single_le_sum (f := S.blockRate r v) (fun k _ => S.blockRate_nonneg_gen r v k) (mem_univ i)
    _ ≤ S.totalRate r v :=
      le_add_of_nonneg_left (sum_nonneg fun j _ => S.priceRate_nonneg_gen r v j)
    _ ≤ _ := (S.totalRate_le hs hs0 hk r v).trans (le_trans (by gcongr) (h.rate_bound hs0))

end BlockFlow.Rbcd.Budget
