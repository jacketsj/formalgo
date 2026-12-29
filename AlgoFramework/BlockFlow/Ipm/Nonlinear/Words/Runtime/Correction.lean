import BlockFlow.Ipm.Nonlinear.Words.Runtime.Rates

/-! # A common absolute budget for the aggregate correction kernel -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Impl.Finite

variable {S : SaddleSystem} {z : Mutable} {n : ℕ}

open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Rbcd.SaddleSystem
variable {D K : ℕ} {t : Trial S D K}

open Finset BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Gen

namespace Correction

noncomputable def coefficient (t : Trial S D K) :=
  1 + 1024*t.magnitude^4 + 2*priceBound t.U*S.N

noncomputable def error (t : Trial S D K) (n : ℕ) := coefficient t / (n:ℝ)

theorem lower (t : Trial S D K) : 1 ≤ priceBound t.U := by
  unfold priceBound responseBound cutoff
  linarith [t.initial.one_le]

theorem unit (t : Trial S D K) (n : ℕ) : 1/(n:ℝ) ≤ error t n := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold coefficient
  have hp := lower t
  have h : 0 ≤ 2*priceBound t.U*S.N := by positivity
  linarith [show 0 ≤ 1024*t.magnitude^4 by positivity]

variable {r w : Fin S.N → ℝ} {v : Fin S.p → ℝ} {i : Fin S.q}

theorem rate (t : Trial S D K) (hs : 2^t.sampleBits ≤ n)
    (hl : (∑ c, |r c|) + ∑ j, |v j| < cutoff t.U)
    (mass : ℕ) (hm : (mass:ℝ)/(n:ℝ)^2 = (t.grid n hs).mag.system.blockRate r v i) :
    |value n (downGrid n (mass,0)) - S.blockRate r v i| ≤ error t n := by
  have hn : 0<n := Nat.one_le_two_pow.trans hs
  refine (correction_rate (q:=t.grid n hs) hn hl i mass hm).trans ?_
  change 1/(n:ℝ)+1024*t.magnitude^4*(1/(n:ℝ)) ≤ error t n
  unfold error coefficient
  rw [add_div,add_div]
  have hp := lower t
  have h : 0 ≤ 2*priceBound t.U*S.N/(n:ℝ) := by positivity
  rw [mul_one_div]
  exact le_add_of_nonneg_right h

theorem delta (t : Trial S D K) (hn : 0<n) (j : Fin S.p)
    (off : ∀ c, S.blk c ≠ i → w c = r c)
    (hr : ∀ c, |r c| ≤ priceBound t.U) (hw : ∀ c, |w c| ≤ priceBound t.U)
    (d : Parts) (hd : raw d/(n:ℝ)^2 = gridDelta S n r w i j) :
    |value n (downGrid n d) - Cache.delta S r w i j| ≤ error t n := by
  have he := downGrid_error hn d
  have heq : Residual.squaredValue n d = gridDelta S n r w i j := by
    simpa [Residual.squaredValue,value,pow_two] using hd
  rw [heq] at he
  have hall : Cache.delta S r w i j = ∑ c, S.M c j*(w c-r c) := by
    apply sum_subset (filter_subset _ _)
    intro c _ hc
    rw [off c (fun h => hc (mem_filter.mpr ⟨mem_univ _,h⟩)),sub_self,mul_zero]
  rw [hall]
  refine (abs_sub_le _ _ _).trans
    ((add_le_add he.le (correction_delta hn off hr hw j)).trans ?_)
  unfold error coefficient
  rw [add_div,add_div]
  have h : 0 ≤ 1024*t.magnitude^4/(n:ℝ) := by positivity
  linarith

end Correction
end BlockFlow.Ipm.Nonlinear.Words.Runtime
