import BlockFlow.Applications.Scaling.Search.Contract

/-! # Obtaining scale bounds from an optimum

The clipped search only uses a bounded comparison cost and a
lower bound for all feasible competitors. This module derives
these premises from lower and upper power bounds on the infimum,
including the case where the infimum is not attained.
-/
namespace BlockFlow.Applications.Scaling.Search

variable {α ι : Type*} [Fintype ι]
variable {Feasible : α → Prop} {base : α → ι → ℝ} {p : ℕ}
  {lower upper : ℝ}

def costSet (Feasible : α → Prop) (base : α → ι → ℝ) (p : ℕ) : Set ℝ :=
  {c | ∃ z, Feasible z ∧ energy p (base z) = c}

-- Sketch: Take an approximate minimizer with cost strictly
-- below 9/8 of the positive upper power. Every competitor is
-- at least the infimum, which itself is at least the lower power.
theorem ScaleBounds.of_inf (hl : 0 < lower) (hlu : lower ≤ upper)
    (hn : ∀ z, Feasible z → ∀ i, 0 ≤ base z i) (hex : ∃ z, Feasible z)
    (hlo : lower ^ p ≤ sInf (costSet Feasible base p))
    (hhi : sInf (costSet Feasible base p) ≤ upper ^ p) :
    ScaleBounds Feasible base p lower upper := by
  have hne : (costSet Feasible base p).Nonempty := by
    obtain ⟨z,hz⟩ := hex
    exact ⟨energy p (base z),z,hz,rfl⟩
  have hbdd : BddBelow (costSet Feasible base p) := by
    refine ⟨0,?_⟩
    rintro c ⟨z,hz,rfl⟩
    exact Finset.sum_nonneg fun i _ => pow_nonneg (hn z hz i) _
  have hpos : 0 < upper ^ p := pow_pos (hl.trans_le hlu) _
  have hlt : sInf (costSet Feasible base p) < (9 / 8) * upper ^ p := by linarith
  obtain ⟨c,⟨z,hz,hc⟩,hcz⟩ := exists_lt_of_csInf_lt hne hlt
  refine ⟨hl,hlu,?_,⟨z,hz,hc.trans_le hcz.le⟩⟩
  intro y hy
  exact hlo.trans (csInf_le hbdd ⟨y,hy,rfl⟩)

-- For a known minimizer, the root-power bounds can be supplied
-- directly, without introducing an infimum.
theorem ScaleBounds.of_minimizer {z : α} (hz : Feasible z)
    (hmin : ∀ y, Feasible y → energy p (base z) ≤ energy p (base y))
    (hl : 0 < lower) (hlu : lower ≤ upper)
    (hlo : lower ^ p ≤ energy p (base z)) (hhi : energy p (base z) ≤ upper ^ p) :
    ScaleBounds Feasible base p lower upper := by
  have hu : 0 ≤ upper ^ p := pow_nonneg (hl.le.trans hlu) _
  exact ⟨hl,hlu,fun y hy => hlo.trans (hmin y hy),⟨z,hz,hhi.trans (by linarith)⟩⟩


-- Sketch: Divide the uniform comparison inequality by its
-- positive relative factor, then use the greatest lower bound.
theorem Relative.inf {ε : ℝ} {y : α}
    (h : Relative Feasible base p ε y) (he : 0 ≤ ε) :
    energy p (base y) ≤ (1 + ε) * sInf (costSet Feasible base p) := by
  have hf : 0 < 1 + ε := by linarith
  have hne : (costSet Feasible base p).Nonempty := ⟨energy p (base y),y,h.1,rfl⟩
  have hle : energy p (base y) / (1 + ε) ≤ sInf (costSet Feasible base p) := by
    apply le_csInf hne
    rintro c ⟨z,hz,rfl⟩
    rw [div_le_iff₀ hf,mul_comm]
    exact h.2 z hz
  rw [div_le_iff₀ hf,mul_comm] at hle
  exact hle

end BlockFlow.Applications.Scaling.Search
