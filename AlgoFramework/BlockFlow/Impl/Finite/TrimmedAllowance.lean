import BlockFlow.Impl.Finite.TrimmedIterations

/-! # Public solver allowance after a finite trim -/

namespace BlockFlow.Impl.Finite

open BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle
open BlockFlow.Gen.Curvature BlockFlow.Ipm.PriceRep BlockFlow.Impl BlockFlow.Rbcd
open BlockFlow.Rbcd.Budget BlockFlow.Algo BlockFlow.Approx.Level

variable {I : BlockInstance} (d : LinearProblem I) {t : IpmState I} {hτ : 0 ≤ t.st.tau}
variable (c : TrimmedCallInput t d.w d.L d.ε hτ)

-- Sketch: Substitute the sharp hierarchy overlap and quality
-- into the contraction estimate, then apply the public envelope.
theorem trimmed_allowance (a : ℕ) (hL : d.L = 1) (hε : d.ε = 1)
    (ho : c.overlap = cutOverlap d.R) (hq : c.quality = cutQuality d.R a)
    (hs : (trimmedProgram d c (cutDegree a)).Sized)
    (hp : ParameterSizes c.params (dyadicScale d.R) (cutDegree a))
    (he : c.params.ell = refinementLog I.m (refineDimension I c.cuts.length))
    (sz : (I.n + I.m : ℝ) ≤ d.R) :
    ((trimmedProgram d c (cutDegree a)).allowance (chosenRetries d.R a) : ℝ) ≤
      solverCoeff a * (I.n + I.m) * (scaleBits d.R : ℝ) ^ 27 := by
  have hR := d.data.two_le
  have hD : 1 ≤ (I.n : ℝ) + I.m := by linarith [d.edges, Nat.cast_nonneg (α := ℝ) I.n]
  have hpow : (c.overlap : ℝ) ≤ dyadicScale d.R ^ cutDegree a := by
    rw [ho]
    exact cutOverlap_pow hR a
  obtain ⟨hbits, hk⟩ := trimmed_iterations d c hs hp he sz hpow
  rw [ho, hq, show d.L / Real.sqrt d.ε = 1 by rw [hL, hε, Real.sqrt_one, div_one], mul_one] at hk
  have hi := hk.trans (iteration_le a hR hD)
  have hd : (c.saddle.N : ℝ) + c.saddle.p ≤
      ((cutOverlap d.R : ℝ) + 4) * (I.n + I.m) := by
    rw [trimmed_dimension d c, ← ho]
    exact refineDimension_le_overlap c.cuts c.sparse.overlap c.sparse.nonempty
  have hn : c.saddle.q = c.saddle.N := represented_block_count c.data_rep
  let z := trimmedProgram d c (cutDegree a)
  have hw : z.LocalBounds (AttemptSpec.width d.R (cutDegree a) (106 * cutDegree a + 3286)
      (2 * cutOverlap d.R + 1)) := by
    rw [← ho]
    exact z.localBounds hs le_rfl hbits.draw_bits
  exact (Nat.cast_le.mpr (z.allowance_le hs hw _)).trans (work_envelope a hR hD hi hd hn)

end BlockFlow.Impl.Finite
