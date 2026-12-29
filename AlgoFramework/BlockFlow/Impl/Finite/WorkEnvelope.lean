import BlockFlow.Impl.Finite.PublicWork
import BlockFlow.Ipm.Driver.CutDegree
import BlockFlow.Ipm.Driver.LeadingWork
import BlockFlow.Ipm.Driver.Retry

/-!
# Near-linear cost envelope of a finite saddle call

Use the sharp overlap and quality estimates for the leading term,
and the coarser scale exponents only inside the local width.
The coefficient is fixed before the graph and the current iterate.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Ipm.Driver BlockFlow.Approx.Level

noncomputable def iterationCoeff (a : ℕ) : ℝ :=
  iterationConstant (cutDegree a) * 113 ^ 2 * (qualityFactor a + 1 : ℝ)

def localCoeff (a : ℕ) : ℕ :=
  225 + (6 * (106 * cutDegree a + 3286) + 100 * cutDegree a + 4096)

noncomputable def solverCoeff (a : ℕ) : ℝ :=
  500 * (a + 16 : ℝ) * (iterationCoeff a + 233) * (localCoeff a : ℝ) ^ 2

variable {R D : ℝ} (a : ℕ)

-- Sketch: The leading iteration bound has two overlap factors,
-- one quality factor and five remaining logarithmic factors.
theorem iteration_le (hR : 2 ≤ R) (hD : 1 ≤ D) :
    iterationConstant (cutDegree a) * D * ((cutOverlap R : ℝ) + 1) ^ 2 *
      (cutQuality R a + 1) * (scaleBits R : ℝ) ^ 5 ≤
      iterationCoeff a * D * (scaleBits R : ℝ) ^ 24 := by
  have hb : 1 ≤ (scaleBits R : ℝ) := by exact_mod_cast scaleBits_pos hR
  have ho : (cutOverlap R : ℝ) ≤ 112 * scaleBits R := by
    exact_mod_cast cutOverlap_le hR
  have ho' : (cutOverlap R : ℝ) + 1 ≤ 113 * scaleBits R := by linarith
  have hq : cutQuality R a + 1 ≤ (qualityFactor a + 1 : ℝ) * (scaleBits R : ℝ) ^ 17 := by
    linarith only [cutQuality_le hR a, one_le_pow₀ hb (n := 17)]
  have hq0 := cutQuality_one R a
  have hc : 0 ≤ iterationConstant (cutDegree a) := by unfold iterationConstant; positivity
  calc
    _ ≤ iterationConstant (cutDegree a) * D * (113 * scaleBits R : ℝ) ^ 2 *
        ((qualityFactor a + 1 : ℝ) * (scaleBits R : ℝ) ^ 17) * (scaleBits R : ℝ) ^ 5 := by
          gcongr
    _ = _ := by unfold iterationCoeff; ring

-- Sketch: For a public dyadic grid the two search depths and
-- sparsity width are linear in the logarithm of the input scale.
theorem width_le (hR : 2 ≤ R) :
    AttemptSpec.width R (cutDegree a) (106 * cutDegree a + 3286) (2 * cutOverlap R + 1) ≤
      localCoeff a * scaleBits R := by
  have ho := cutOverlap_le hR
  have hb := scaleBits_pos hR
  unfold AttemptSpec.width localCoeff
  rw [Nat.add_mul 225]
  omega

-- Sketch: The two dimension scans fit the same envelope as
-- the iterations since the tree support has only one overlap factor.
theorem volume_le (hR : 2 ≤ R) (hD : 1 ≤ D) {K N p q : ℕ}
    (hk : (K : ℝ) ≤ iterationCoeff a * D * (scaleBits R : ℝ) ^ 24)
    (hd : (N : ℝ) + p ≤ ((cutOverlap R : ℝ) + 4) * D) (hq : q = N) :
    ((K + N + p + q + 1 : ℕ) : ℝ) ≤
      (iterationCoeff a + 233) * D * (scaleBits R : ℝ) ^ 24 := by
  have hb : 1 ≤ (scaleBits R : ℝ) := by exact_mod_cast scaleBits_pos hR
  have ho : (cutOverlap R : ℝ) ≤ 112 * scaleBits R := by
    exact_mod_cast cutOverlap_le hR
  have hx : (scaleBits R : ℝ) ≤ (scaleBits R : ℝ) ^ 24 :=
    le_self_pow₀ hb (by decide)
  have hv : (N : ℝ) + p ≤ 116 * (scaleBits R : ℝ) ^ 24 * D :=
    hd.trans (mul_le_mul_of_nonneg_right (by linarith only [hb, ho, hx]) (by linarith))
  have he := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hb (n := 24))
  rw [hq]
  push_cast
  linarith only [hk, hv, he, Nat.cast_nonneg (α := ℝ) p]

-- Sketch: One more logarithmic factor pays all retries and
-- two pay the local arithmetic, depth and support estimates.
theorem work_envelope (hR : 2 ≤ R) (hD : 1 ≤ D) {K N p q : ℕ}
    (hk : (K : ℝ) ≤ iterationCoeff a * D * (scaleBits R : ℝ) ^ 24)
    (hd : (N : ℝ) + p ≤ ((cutOverlap R : ℝ) + 4) * D) (hq : q = N) :
    ((500 * (chosenRetries R a + 1) * (K + N + p + q + 1) *
      AttemptSpec.width R (cutDegree a) (106 * cutDegree a + 3286)
        (2 * cutOverlap R + 1) ^ 2 : ℕ) : ℝ) ≤
      solverCoeff a * D * (scaleBits R : ℝ) ^ 27 := by
  have hb : 1 ≤ (scaleBits R : ℝ) := by exact_mod_cast scaleBits_pos hR
  have hr : ((chosenRetries R a + 1 : ℕ) : ℝ) ≤ (a + 16 : ℝ) * scaleBits R := by
    unfold chosenRetries
    push_cast
    linarith
  have hw : (AttemptSpec.width R (cutDegree a) (106 * cutDegree a + 3286)
      (2 * cutOverlap R + 1) : ℝ) ≤ (localCoeff a : ℝ) * scaleBits R := by
    exact_mod_cast width_le a hR
  have hv := volume_le a hR hD hk hd hq
  have he : 0 ≤ iterationCoeff a := by unfold iterationCoeff iterationConstant; positivity
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ 500 * ((a + 16 : ℝ) * scaleBits R) *
        ((iterationCoeff a + 233) * D * (scaleBits R : ℝ) ^ 24) *
        ((localCoeff a : ℝ) * scaleBits R) ^ 2 := by gcongr
    _ = _ := by unfold solverCoeff; ring

end BlockFlow.Impl.Finite
