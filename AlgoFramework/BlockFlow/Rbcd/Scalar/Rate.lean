import BlockFlow.Rbcd.Scalar.Search
import BlockFlow.Impl.SolverBlock
import BlockFlow.Gen.Geometric
import BlockFlow.Rbcd.Progress

/-!
# Uniform rate and right-side bounds for singleton responses

Paper §5.2, "Size of local solutions". The local rate pays for the
weighted predicted prices and the old coordinate, so the scalar right
side differs from `H(r_c)` by at most one. The bound on `H` then makes the
upward search logarithmic in the trial-region norm bound.
-/

namespace BlockFlow.Rbcd.ScalarData

open BlockFlow BlockFlow.Impl SaddleSystem Finset

variable {S : SaddleSystem} {d : SysData ℝ S.N S.p S.q}

/-- Each coordinate is bounded by the total trial norm. -/
theorem abs_r_le {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} {Bcut : ℝ}
    (hr : (∑ c, |r c|) + ∑ j, |v j| < Bcut) (c : Fin S.N) : |r c| ≤ Bcut := by
  have h := single_le_sum (f := fun j => |r j|) (fun _ _ => abs_nonneg _) (mem_univ c)
  linarith [sum_nonneg (s := univ) (f := fun j => |v j|) (fun _ _ => abs_nonneg _)]

/-- The singleton block rate is the explicit row sum in §5.2. -/
theorem rate_eq (hd : d.Rep S) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q) :
    S.blockRate r v i = 200 * ((1 + |r (d.coord i)|) + |S.F 0 (d.coord i)| +
      ∑ j, |S.M (d.coord i) j| * (1 + |v j|)) := by
  unfold blockRate
  rw [bCoef_eq_coord S d hd r i, rep_blk_filter_eq_singleton S d hd i]
  simp only [sum_singleton, mBlock_eq_coord S d hd, aCoef]

/-- The old coordinate, the zero term, and the predicted price term all
have a positive per-block rate available. -/
theorem rate_lower (hd : d.Rep S) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q) :
    200 ≤ S.blockRate r v i ∧ |S.F 0 (d.coord i)| ≤ S.blockRate r v i := by
  have hR := rate_eq hd r v i
  have hsum : 0 ≤ ∑ j, |S.M (d.coord i) j| * (1 + |v j|) :=
    sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (by positivity)
  constructor <;> linarith [abs_nonneg (r (d.coord i)), abs_nonneg (S.F 0 (d.coord i))]

/-- The correction to `H(r_c)` is at most one in absolute value. -/
theorem rhs_abs (hd : d.Rep S) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q) :
    |rhs S r v (d.coord i)| ≤ |H (r (d.coord i))| + 1 := by
  let c := d.coord i
  let R := S.blockRate r v i
  let Q := ∑ j, |S.M c j| * (1 + |v j|)
  have hQ0 : 0 ≤ Q := sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (by positivity)
  have hR : 0 < R := lt_of_lt_of_le (by norm_num) (rate_lower hd r v i).1
  have hmv : |S.Mv (S.predict r v) c| ≤ 2 * Q := calc
    _ ≤ ∑ j, |S.M c j * S.predict r v j| := abs_sum_le_sum_abs _ _
    _ = ∑ j, |S.M c j| * |S.predict r v j| := by simp only [abs_mul]
    _ ≤ ∑ j, |S.M c j| * (2 * (1 + |v j|)) := by
      apply sum_le_sum
      intro j _
      have hp := (S.predict_close r v j).2
      unfold aCoef at hp
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = 2 * Q := by
      unfold Q
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
  have hH : |S.mu * H (r c)| ≤ |r c| := by
    rw [abs_mul, abs_of_pos S.mu_pos]
    calc S.mu * |H (r c)| ≤ 1 * |H (r c)| :=
          mul_le_mul_of_nonneg_right S.mu_le_one (abs_nonneg _)
      _ ≤ |r c| := by simpa using abs_H_le_abs (r c)
  have hnum : |S.Mv (S.predict r v) c - S.mu * H (r c)| ≤ R := by
    have ht := abs_sub (S.Mv (S.predict r v) c) (S.mu * H (r c))
    have hrate : R = 200 * ((1 + |r c|) + |S.F 0 c| + Q) := rate_eq hd r v i
    linarith [abs_nonneg (r c), abs_nonneg (S.F 0 c)]
  unfold rhs
  rw [hd.1 i]
  refine (abs_add_le _ _).trans (add_le_add (le_refl _) ?_)
  rw [abs_div, abs_of_pos hR, div_le_iff₀ hR, one_mul]
  exact hnum

/-- `halvingsFor` chooses a power of two large enough for the prescribed
ratio. This form is convenient for search caps. -/
theorem power_halvingsFor (u z : ℝ) (hz : 0 < z) :
    u ≤ z * 2 ^ Gen.halvingsFor u z := by
  have h := Gen.halvingsFor_spec (u := u) hz
  rw [div_pow, one_pow, one_div_mul_eq_div] at h
  exact (div_le_iff₀ (by positivity)).mp h

/-- Uniform upward-search cap before looking at the trial's state. -/
noncomputable def upCap (Bcut : ℝ) : ℕ := Gen.halvingsFor (1 + Bcut) 1 + 5

/-- The up cap dominates the ceiling of the scalar right side plus two,
as required by `Gen.PhiSearch.caps_root`. -/
theorem upCap_spec (hd : d.Rep S) {Bcut : ℝ} {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    (hreg : (∑ c, |r c|) + ∑ j, |v j| < Bcut) (i : Fin S.q) :
    ⌈|rhs S r v (d.coord i)|⌉₊ + 2 ≤ upCap Bcut := by
  let k := Gen.halvingsFor (1 + Bcut) 1
  have hp : 1 + Bcut ≤ (2 : ℝ) ^ k := by
    simpa [k] using power_halvingsFor (1 + Bcut) 1 one_pos
  have hc := abs_r_le hreg (d.coord i)
  have hlog : Real.logb 2 (1 + |r (d.coord i)|) ≤ (k : ℝ) := by
    apply (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr
    rw [Real.rpow_natCast]
    linarith
  have hH := abs_H_le_log (r (d.coord i))
  have hρ := rhs_abs hd r v i
  have hceil : ⌈|rhs S r v (d.coord i)|⌉₊ ≤ k + 2 := by
    apply Nat.ceil_le.mpr
    push_cast
    linarith
  unfold upCap
  omega

end BlockFlow.Rbcd.ScalarData
