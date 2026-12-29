import BlockFlow.Applications.Scaling.Search.Optimum

/-! # Bounds on the p-th root of the optimal value

The scale premises can be given as inequalities for OPT^(1/p),
as in paper §7, using the infimum of feasible costs.
-/
namespace BlockFlow.Applications.Scaling.Search

variable {α ι : Type*} [Fintype ι]
variable {Feasible : α → Prop} {base : α → ι → ℝ} {p : ℕ}
  {lower upper : ℝ}

-- Sketch: Feasible energies are nonnegative, so taking the
-- positive root and raising it to p recovers the infimum.
theorem ScaleBounds.of_root (hp : 1 ≤ p) (hl : 0 < lower) (hlu : lower ≤ upper)
    (hn : ∀ z, Feasible z → ∀ i, 0 ≤ base z i) (hex : ∃ z, Feasible z)
    (hlo : lower ≤ (sInf (costSet Feasible base p)) ^ (1 / (p : ℝ)))
    (hhi : (sInf (costSet Feasible base p)) ^ (1 / (p : ℝ)) ≤ upper) :
    ScaleBounds Feasible base p lower upper := by
  let opt := sInf (costSet Feasible base p)
  have hne : (costSet Feasible base p).Nonempty := by
    obtain ⟨z,hz⟩ := hex
    exact ⟨energy p (base z),z,hz,rfl⟩
  have hnopt : 0 ≤ opt := by
    apply le_csInf hne
    rintro c ⟨z,hz,rfl⟩
    exact Finset.sum_nonneg fun i _ => pow_nonneg (hn z hz i) _
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  change lower ≤ opt ^ (1 / (p : ℝ)) at hlo
  change opt ^ (1 / (p : ℝ)) ≤ upper at hhi
  have hroot : (opt ^ (1 / (p : ℝ))) ^ p = opt := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hnopt,one_div_mul_cancel hp'.ne',Real.rpow_one]
  apply ScaleBounds.of_inf hl hlu hn hex
  · change lower ^ p ≤ opt
    exact (pow_le_pow_left₀ hl.le hlo p).trans_eq hroot
  · change opt ≤ upper ^ p
    exact hroot.symm.trans_le (pow_le_pow_left₀ (Real.rpow_nonneg hnopt _) hhi p)

end BlockFlow.Applications.Scaling.Search
