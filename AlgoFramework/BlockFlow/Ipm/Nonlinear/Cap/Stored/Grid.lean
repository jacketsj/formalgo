import BlockFlow.Ipm.Nonlinear.Cap.Stored.Data
import BlockFlow.Ipm.Driver.GridAttempt
import BlockFlow.Gen.Dyadic

/-! # A sufficient grid for the rounded two-level sampler -/
namespace BlockFlow.Ipm.Nonlinear.Cap.Stored
open Engine Engine.Independent Engine.Stochastic BlockFlow.Rbcd SaddleSystem
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine Finset

variable {S : SaddleSystem} {rs r : Fin S.N → ℝ} {vs v : Fin S.p → ℝ}
  {U s k Y radius LF η ζ ε : ℝ} {Lc D K : ℕ} [NeZero D]
open BlockFlow.Gen Engine.FixedGrid

variable (t : Trial S D K)

noncomputable def Trial.magnitude := max (cutoff t.U) (S.q : ℝ)

noncomputable def Trial.sampleBits : ℕ :=
  scaleBits ((1024*t.magnitude^4 + 1) *
    ((S.p + S.q : ℝ) * (2*(2048*t.U)^2)) / allowance t.ζ K)

noncomputable def Trial.priceTolerance : ℝ :=
  min 1 (allowance t.ζ K / (4*(priceBound t.U + 1)))

-- Sketch: round the capacity up in squared-grid units and use the
-- original magnitude truncation program. Each error is at most 1/n.
noncomputable def Trial.grid (n : ℕ) (hn : 2^t.sampleBits ≤ n) : Precision t := by
  have hn1 : 1 ≤ n := Nat.one_le_two_pow.trans hn
  have hn0 : 0 < n := hn1
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hU : 0 ≤ t.U := zero_le_one.trans t.initial.one_le
  have hζ : 0 < t.ζ := t.budget.gap
  have ha : 0 < allowance t.ζ K := by unfold allowance; positivity
  have hY : 0 ≤ priceBound t.U := by unfold priceBound; linarith [responseBound_nonneg hU]
  have hP : 0 < 4*(priceBound t.U+1) := by positivity
  have hrate : 0 ≤ rate t.U (t.s*t.k) :=
    zero_le_one.trans (rate_ge_one t.initial.one_le
      (mul_nonneg (zero_le_one.trans t.hs) (zero_le_one.trans t.hk)))
  have hcap := ceilReal_bound (Nat.mul_pos hn0 hn0) hrate
  refine { mag := SamplingMagnitudes.ofGrid S n hn0
           B := Driver.gridRateCap n t.U (t.s*t.k)
           M := t.magnitude
           e := 1/(n : ℝ)
           p := t.priceTolerance
           cap_lower := hcap.1
           cap_error := ?_
           accurate := SamplingMagnitudes.ofGrid_accurate S hn0 le_rfl
           cover := le_max_left _ _
           count := le_max_right _ _
           sample := ?_
           nonneg := ?_
           guard := min_le_left _ _
           price := ?_ }
  · exact hcap.2.le.trans (div_le_div_of_nonneg_left zero_le_one hnr
      (by exact_mod_cast Nat.le_mul_of_pos_right n hn0))
  · let A := (1024*t.magnitude^4+1)*((S.p+S.q : ℝ)*(2*(2048*t.U)^2))
    have hnA : A/allowance t.ζ K ≤ (n : ℝ) := by
      have he := le_dyadicScale (A/allowance t.ζ K)
      exact he.trans (by change (2:ℝ)^t.sampleBits ≤ n; exact_mod_cast hn)
    have h := (div_le_iff₀ ha).mp hnA
    change (1024*t.magnitude^4*(1/(n : ℝ))+1/(n : ℝ))*
      ((S.p+S.q : ℝ)*(2*(2048*t.U)^2)) ≤ allowance t.ζ K
    calc
      _ = A/(n : ℝ) := by unfold A; ring
      _ ≤ _ := (div_le_iff₀ hnr).mpr (by linarith only [h,show (n : ℝ)*allowance t.ζ K=allowance t.ζ K*n by ring])
  · exact le_min zero_le_one (div_nonneg ha.le hP.le)
  · calc
      _ ≤ 4*(priceBound t.U+1)*(allowance t.ζ K/(4*(priceBound t.U+1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hP.le
      _ = _ := by field_simp [hP.ne']

-- Sketch: expose the physical selector and error scale of this construction.
theorem Trial.grid_data (n : ℕ) (hn : 2^t.sampleBits ≤ n) :
    (t.grid n hn).mag = SamplingMagnitudes.ofGrid S n ((Nat.one_le_two_pow).trans hn) ∧
    (t.grid n hn).B = Driver.gridRateCap n t.U (t.s*t.k) ∧
    (t.grid n hn).p = t.priceTolerance := by
  exact ⟨rfl,rfl,rfl⟩

end BlockFlow.Ipm.Nonlinear.Cap.Stored
