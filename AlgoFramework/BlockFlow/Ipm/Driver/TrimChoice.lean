import BlockFlow.Ipm.Driver.TrimmedState
import BlockFlow.Gen.Dyadic
import BlockFlow.Impl.TrimLam
import BlockFlow.Impl.BuildWitness

/-!
# L5: a sufficient bisection depth for the trim

Paper Lemma 3.1 and §8 ("Round X′, y′"). The trim service P4b needs
a number of bisection steps sufficient to reduce its scalar bracket
width. Use a power of two dominating the sum of the squared ratios
of current flow loads to the lifted loads, weighted by group size.
All terms are nonnegative; each individual group's tolerance condition
then follows. The exact evaluation of the verified trim method gives
a TrimOK reply from the represented singleton-block instance.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop BlockFlow.Impl BlockFlow.Spec BlockFlow.Gen Finset

variable {I : BlockInstance}

/-- Sufficient number of bisection halvings in the trim. -/
noncomputable def trimDepth (s : IpmState I) : ℕ :=
  scaleBits (∑ j, (I.groupSize j : ℝ) * (I.P (I.flowOf s.X) j / I.loadOf s.X j) ^ 2)

/-- The common trim depth establishes every group's bisection tolerance. -/
-- Sketch: Each nonnegative summand is ≤ the sum ≤ 2^trimDepth.
-- Multiply the individual inequality by the positive load coordinate.
theorem trimDepth_spec {s : IpmState I} (hs : I.Pos s.X) (j : Fin I.J) :
    I.P (I.flowOf s.X) j ^ 2 * (I.groupSize j / I.loadOf s.X j) / 2 ^ trimDepth s ≤
      I.loadOf s.X j := by
  have hz : 0 < I.loadOf s.X j := hs (.inr (.inr j))
  have hsum : (I.groupSize j : ℝ) * (I.P (I.flowOf s.X) j / I.loadOf s.X j) ^ 2 ≤
      ∑ k, (I.groupSize k : ℝ) * (I.P (I.flowOf s.X) k / I.loadOf s.X k) ^ 2 :=
    single_le_sum (fun k _ => mul_nonneg (Nat.cast_nonneg (I.groupSize k))
      (sq_nonneg (I.P (I.flowOf s.X) k / I.loadOf s.X k))) (mem_univ j)
  have hpow := hsum.trans (le_dyadicScale
    (∑ k, (I.groupSize k : ℝ) * (I.P (I.flowOf s.X) k / I.loadOf s.X k) ^ 2))
  change _ ≤ (2 : ℝ) ^ trimDepth s at hpow
  rw [div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ trimDepth s)]
  calc
    I.P (I.flowOf s.X) j ^ 2 * (I.groupSize j / I.loadOf s.X j) =
        ((I.groupSize j : ℝ) * (I.P (I.flowOf s.X) j / I.loadOf s.X j) ^ 2) *
          I.loadOf s.X j := by field_simp
    _ ≤ (2 : ℝ) ^ trimDepth s * I.loadOf s.X j := mul_le_mul_of_nonneg_right hpow hz.le
    _ = _ := by ring

/-- A deterministic trim reply from the exact evaluation of P4b.
Only its represented point and the group data are used by that service. -/
noncomputable def chooseTrim (s : IpmState I) (hs : I.Pos s.X) (w : Fin I.J → ℝ)
    (hb : Function.Bijective I.block) : {lam : Fin I.J → ℝ // TrimOK s lam} := by
  let hxex := (ipmIn_exists_iff s.X s.y s.st w [] 1 1 1).mpr hb
  let x := Classical.choose hxex
  have hx := Classical.choose_spec hxex
  let nb := trimDepth s
  exact ⟨evalExact (trimLamM x nb),
    evalExact_of_link (trimLamM_spec I s.X hs s.y s.st w [] x hx nb (trimDepth_spec hs))⟩

end BlockFlow.Ipm.Driver
