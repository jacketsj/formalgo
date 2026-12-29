import BlockFlow.Gen.Piecewise.Lines

/-! # Recovering the paper's pointwise smooth-line contract

A choice of exceptional set may exclude a point that is actually
smooth. At a point with a smooth neighborhood the relative bound
extends to that point by continuity of the second derivative.
This shows that the finite-piece formulation has the intended
Equation (2) semantics, including sums whose smooth pieces join.
-/
namespace BlockFlow.Gen.Piecewise

open Set Filter
open scoped Topology
open Curvature (posOrthant)

variable {J : ℕ} {L : ℝ} {C : (Fin J → ℝ) → ℝ}

namespace CurvatureBound

theorem lineRegular (hC : CurvatureBound L C) : LineRegular C := by
  intro x h a b hseg
  obtain ⟨bad,hbad⟩ := hC.pieces x h a b hseg
  exact ⟨bad,fun t ht hb => (hbad t ht hb).1⟩

-- Sketch: Follow the short positive ray toward zero, avoiding
-- the finitely many exceptional parameters distinct from zero.
-- The factor 1/(1-t) bounds the relative direction along the
-- ray and tends to one.
theorem smoothEq2 (hC : CurvatureBound L C) : SmoothEq2 L C := by
  classical
  intro x hx h hh hg
  let g : ℝ → ℝ := fun t=>C (x+t•h)
  let q : ℝ → ℝ := fun t => (1/(1-t)*L)^2*g t
  have hs : PositiveSegment x h 0 (1/2) :=
    segment_positive hx hh (le_rfl : (1/2 : ℝ) ≤ 1/2)
  obtain ⟨bad,hbad⟩ := hC.pieces x h 0 (1/2) hs
  have hclosed : IsClosed ((bad.erase 0 : Finset ℝ) : Set ℝ) :=
    (Finset.finite_toSet _).isClosed
  have hoff : ∀ᶠ t in 𝓝 (0 : ℝ), t ∉ bad.erase 0 :=
    hclosed.isOpen_compl.mem_nhds (by simp)
  have hhi : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1/2 :=
    isOpen_Iio.mem_nhds (by norm_num)
  have hE : ∀ᶠ t in 𝓝[>] (0 : ℝ), iteratedDeriv 2 g t ≤ q t := by
    filter_upwards [self_mem_nhdsWithin,
      hoff.filter_mono nhdsWithin_le_nhds,hhi.filter_mono nhdsWithin_le_nhds] with t ht he ht'
    have ht0 : 0 < t := ht
    have hmem : t ∉ bad := fun hb => he (Finset.mem_erase.mpr ⟨ht0.ne',hb⟩)
    have hden : 0 < 1-t := by linarith
    have hd (j : Fin J) : |h j| ≤ (1/(1-t))*(x+t•h) j := by
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hden]
      have h1 := mul_le_mul_of_nonneg_right (hh j) hden.le
      have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (hh j)).1 ht0.le
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      nlinarith only [h1,h2]
    exact (hbad t ⟨ht0,ht'⟩ hmem).2 (1/(1-t)) (by positivity) hd
  have hf : ContinuousAt (iteratedDeriv 2 g) 0 := by
    have hg' : ContDiffAt ℝ 2 g 0 := hg
    have hcont := ((hg'.derivWithin (m := 1) (by norm_num)).derivWithin
      (m := 0) (by norm_num)).continuousAt
    have he : iteratedDeriv 2 g = deriv (deriv g) :=
      funext fun t => Curvature.iteratedDeriv_two_eq g t
    rw [he]
    exact hcont
  have hq : ContinuousAt q 0 := by
    have hg' : ContinuousAt g 0 := hg.continuousAt
    have hk : ContinuousAt (fun t : ℝ => (1/(1-t))*L) 0 := by fun_prop (disch := norm_num)
    exact (hk.pow 2).mul hg'
  have hf' : ContinuousWithinAt (iteratedDeriv 2 g) (Ioi (0 : ℝ)) 0 := hf.continuousWithinAt
  have hq' : ContinuousWithinAt q (Ioi (0 : ℝ)) 0 := hq.continuousWithinAt
  have hbnd := le_of_tendsto_of_tendsto hf' hq' hE
  simpa [q,g] using hbnd


theorem iff_paper :
    CurvatureBound L C ↔
      (1 ≤ L ∧ ContDiffOn ℝ 1 C posOrthant ∧ (∀ x ∈ posOrthant, 0 ≤ C x) ∧
        ConvexOn ℝ posOrthant C ∧ LineRegular C ∧ SmoothEq2 L C) := by
  constructor
  · intro h
    exact ⟨h.one_le,h.c1,h.nonneg,h.convex,h.lineRegular,h.smoothEq2⟩
  · rintro ⟨hL,hc,hn,hv,hr,he⟩
    exact of_paper hL hc hn hv hr he

end CurvatureBound
end BlockFlow.Gen.Piecewise
