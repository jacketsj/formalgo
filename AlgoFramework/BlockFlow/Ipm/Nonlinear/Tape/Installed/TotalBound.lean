import BlockFlow.Ipm.Nonlinear.Tape.Installed.NumericalBound

/-! # Total bit allowance for the installed solver

Combine the near-linear hierarchy allowance and the allocated
capped numerical trials. The number of scheduled actions is
quadratic in the public scale logarithm. An oversized declared
block family contributes only its bit length to the coefficient.
-/
namespace BlockFlow.Ipm.Nonlinear.Tape.Installed

open BlockFlow.Gen Driver Raw Size

variable (a : ℕ)

-- Sketch: The hierarchy's linear edge factor fits the numerical
-- scale. Enlarge both logarithmic exponents to their maximum
-- and pay the scheduled action count once.
theorem installedBudget_nearlinear :
    ∃ C : ℝ, 0 < C ∧ ∃ h : ℕ, ∀ {I : BlockInstance} (d : Problem I),
      (installedBudget a d : ℝ) ≤ C * (I.m : ℝ) * width I *
        (d.L / Real.sqrt d.ε) * ((blockExponent I : ℝ)+1) *
        ((scaleBits d.R : ℝ)+1)^h := by
  obtain ⟨C,k,hgraph⟩ := hierarchy_nearlinear a
  let M : ℝ := numericalCoefficient a
  have hM : 0 ≤ M := numericalCoefficient_nonneg a
  refine ⟨4000*(2*(C : ℝ)+M+1), by positivity, max k 26+2, ?_⟩
  intro I d
  let ell : ℝ := (scaleBits d.R : ℝ)+1
  let w : ℝ := (blockExponent I : ℝ)+1
  let s := numericalScale d
  let h : ℕ := max k 26
  have hell : 1 ≤ ell := by unfold ell; linarith [Nat.cast_nonneg (α := ℝ) (scaleBits d.R)]
  have hw : 1 ≤ w := by unfold w; linarith [Nat.cast_nonneg (α := ℝ) (blockExponent I)]
  have hs : 1 ≤ s := numericalScale_one d
  have hmk : (I.m : ℝ)+1 ≤ 2*s := by
    have hb := edges_le_numericalScale d
    change (I.m : ℝ) ≤ s at hb
    linarith [d.edges]
  have hH : (installedHierarchyBudget d a : ℝ) ≤
      2*(C : ℝ)*s*w*ell^h := by
    have hg : (installedHierarchyBudget d a : ℝ) ≤
        (C : ℝ)*((I.m : ℝ)+1)*ell^k := by unfold ell; exact_mod_cast hgraph d
    calc
      _ ≤ (C : ℝ)*(2*s)*ell^h := hg.trans (by
        gcongr
        exact le_max_left _ _)
      _ ≤ _ := by
        rw [show 2*(C : ℝ)*s*w*ell^h = ((C : ℝ)*(2*s)*ell^h)*w by ring]
        exact le_mul_of_one_le_right (by positivity) hw
  have hN : (numericalBudget d a : ℝ) ≤ M*s*w*ell^h := by
    exact (numericalBudget_le d a).trans (by
      change M*s*w*ell^26 ≤ _
      gcongr
      exact le_max_right _ _)
  have hA : (actionLimit d.schedule : ℝ) ≤ 4000*ell^2 := by
    have ha := actionLimit_logSquare (f0 := d.f0) (L := d.L) d.data.two_le
    exact ha.trans (by
      gcongr
      exact le_add_of_nonneg_right zero_le_one)
  rw [installedBudget_eq]
  push_cast
  calc
    _ ≤ (4000*ell^2) * (2*(C : ℝ)*s*w*ell^h + M*s*w*ell^h) :=
      mul_le_mul hA (add_le_add hH hN) (by positivity) (by positivity)
    _ ≤ (4000*ell^2) * ((2*(C : ℝ)+M+1)*s*w*ell^h) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hh : 0 ≤ s*w*ell^h := by positivity
      nlinarith only [hh]
    _ = _ := by
      unfold s numericalScale ell w h
      push_cast
      rw [pow_add]
      ring

/-- For a nonempty block partition there are at most m declared
blocks. Its tape allowance has no additional block-count factor. -/
theorem installedBudget_nearlinear_blocks_le :
    ∃ C : ℝ, 0 < C ∧ ∃ h : ℕ, ∀ {I : BlockInstance} (d : Problem I),
      I.K ≤ I.m →
      (installedBudget a d : ℝ) ≤ C * (I.m : ℝ) * width I *
        (d.L / Real.sqrt d.ε) * ((scaleBits d.R : ℝ)+1)^h := by
  obtain ⟨C, hC, h, hb⟩ := installedBudget_nearlinear a
  refine ⟨2*C, by positivity, h, ?_⟩
  intro I d hK
  have hu := hb d
  have he : ((blockExponent I : ℝ)+1) = 2 := by norm_num [blockExponent,hK]
  rw [he] at hu
  exact hu.trans_eq (by ring)

end BlockFlow.Ipm.Nonlinear.Tape.Installed
