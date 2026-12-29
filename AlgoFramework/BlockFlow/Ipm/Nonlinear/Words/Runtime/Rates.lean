import BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidualProvider
import BlockFlow.Ipm.Nonlinear.Words.Runtime.BlockCache

/-! # Use the same rounded masses for block price corrections -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Impl.Finite

variable {S : SaddleSystem} {z : Mutable} {n : ℕ}

open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Rbcd.SaddleSystem
variable {D K : ℕ} {t : Trial S D K}

open Finset

variable {q : Precision t} {a : Layout} {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}

theorem live_rates (q : Precision t)
    (hl : (∑ c, |r c|) + ∑ j, |v j| < cutoff t.U) (i : Fin S.q) :
    |q.mag.system.blockRate r v i - S.blockRate r v i| ≤ 1024*q.M^4*q.e := by
  have he := (sub_nonneg.mpr q.cap_lower).trans q.cap_error
  have hu : t.U ≤ q.M := by
    have hm := q.cover
    unfold cutoff at hm
    linarith [t.initial.one_le]
  have hN : (S.N : ℝ) ≤ q.M := by linarith [t.initial.dim,Nat.cast_nonneg (α:=ℝ) S.p]
  have hp : (S.p : ℝ) ≤ q.M := by linarith [t.initial.dim,Nat.cast_nonneg (α:=ℝ) S.N]
  have hr (c : Fin S.N) : |r c| ≤ q.M :=
    (single_le_sum (f := fun c => |r c|) (fun _ _ => abs_nonneg _) (mem_univ c)).trans
      ((le_add_of_nonneg_right (by positivity)).trans (hl.le.trans q.cover))
  have hv (j : Fin S.p) : |v j| ≤ q.M :=
    (single_le_sum (f := fun j => |v j|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
      ((le_add_of_nonneg_left (by positivity)).trans (hl.le.trans q.cover))
  have h := q.mag.optWeight_error he (t.initial.one_le.trans hu) q.accurate
    hN hp q.count hr hv (Fin.natAdd S.p i)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (q.mag.blockRate_le r v i))]
  simpa only [optWeight,Fin.addCases_right] using h

theorem correction_rate (hn : 0 < n)
    (hl : (∑ c, |r c|) + ∑ j, |v j| < cutoff t.U) (i : Fin S.q)
    (mass : ℕ) (hm : (mass:ℝ)/(n:ℝ)^2 = q.mag.system.blockRate r v i) :
    |value n (downGrid n (mass,0)) - S.blockRate r v i| ≤ 1/(n:ℝ) + 1024*q.M^4*q.e := by
  have he := downGrid_error hn (mass,0)
  have hv : Residual.squaredValue n (mass,0) = q.mag.system.blockRate r v i := by
    simpa [Residual.squaredValue,value,raw,pow_two] using hm
  rw [hv] at he
  exact (abs_sub_le _ _ _).trans (add_le_add he.le (live_rates q hl i))

theorem correction_delta (hn : 0<n) {i : Fin S.q} {w : Fin S.N → ℝ}
    (hoff : ∀ c, S.blk c ≠ i → w c = r c)
    {M : ℝ} (hr : ∀ c, |r c| ≤ M) (hw : ∀ c, |w c| ≤ M) (j : Fin S.p) :
    |gridDelta S n r w i j - ∑ c, S.M c j * (w c - r c)| ≤ 2*M*S.N/(n:ℝ) := by
  have he := gridDot_update S n hoff j
  rw [← sub_eq_iff_eq_add',← sum_sub_distrib] at he
  rw [← he,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin S.N, 1/(n:ℝ)*(M+M) := by
      apply sum_le_sum
      intro c _
      rw [← mul_sub,← sub_mul,abs_mul]
      exact mul_le_mul (truncateReal_bound hn _).2.le
        ((abs_sub _ _).trans (add_le_add (hw c) (hr c))) (abs_nonneg _) (by positivity)
    _ = _ := by simp; ring

end BlockFlow.Ipm.Nonlinear.Words.Runtime
