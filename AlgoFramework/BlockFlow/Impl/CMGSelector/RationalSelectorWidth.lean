import BlockFlow.Impl.CMGSelector.RationalThresholdBound

/-!
# Public width estimates for the selector phases

The initial two grids and their magnitude envelopes have public
bit bounds. The mean uses one division of the checked moment sums;
a new common centered grid therefore has a linearly larger width.
The energy and threshold phases use only a constant number of such
products and sums.
-/

namespace BlockFlow.Impl.CMGSelector

open BlockFlow.Spec BlockFlow.Gen

variable {D F U M N H R k u : ℕ}

-- Sketch: Each moment increment is bounded by 2^(2k). Multiplying
-- by the number of visited vertices and adding the input coordinate
-- allowance costs only a logarithmic number of bits.
theorem momentWidth_le
    (hD : D ≤ 2^k) (hF : F ≤ 2^k) (hM : M ≤ 2^k) (hN : N ≤ 2^k) (hR : R ≤ 2^k) :
    gridWidth (D*F) (momentMass M N R) ≤ 5*k+3 := by
  have hI : momentIncrement M N ≤ 2^(k+k) := max_le
    (hM.trans (Nat.pow_le_pow_right (by decide) (by omega))) (bits_mul_le hM hN)
  have hR' : R+1 ≤ 2^(k+1) := by
    rw [pow_succ]
    have hpos : 0 < (2:ℕ)^k := by positivity
    omega
  have hMass := bits_add_le (bits_mul_le hR' hI) hN
  have hMass' : momentMass M N R ≤ 2^(3*k+2) := by
    unfold momentMass
    exact hMass.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact (gridWidth_le_bits (bits_mul_le hD hF) hMass').trans (by omega)

-- Sketch: Combining the projection and mean grids adds their
-- bit counts; adding their magnitudes costs one further bit.
theorem centerWidth_le (hF : F ≤ 2^k) (hU : U ≤ 2^u)
    (hN : N ≤ 2^k) (hH : H ≤ 2^u) (hku : k ≤ u) :
    gridWidth (centerGrid F U) (N+H) ≤ k+2*u+2 := by
  have hV := bits_add_le hN hH
  rw [max_eq_right hku] at hV
  exact (gridWidth_le_bits (bits_mul_le hF hU) hV).trans (by omega)

-- Sketch: Squaring the centered grid and multiplying by the
-- degree adds three input-grid exponents. Each energy term has
-- the squared-coordinate magnitude times the degree magnitude.
-- The sparse sum and the extra operand bounds add only a few bits.
theorem energyWidth_le
    (hD : D ≤ 2^k) (hF : F ≤ 2^k) (hU : U ≤ 2^u)
    (hM : M ≤ 2^k) (hN : N ≤ 2^k) (hH : H ≤ 2^u) (hR : R ≤ 2^k)
    (hku : k ≤ u) :
    gridWidth (energyGrid D F U) (energyMass M N H R) ≤ 5*k+4*u+8 := by
  have hC := bits_mul_le hF hU
  have hGrid := bits_mul_le (bits_mul_le hC hC) hD
  have hV := bits_add_le hN hH
  rw [max_eq_right hku] at hV
  have hSq : (N+H)^2 ≤ 2^((u+1)+(u+1)) := by rw [pow_two]; exact bits_mul_le hV hV
  have hI := bits_mul_le hSq hM
  have hR' : R+1 ≤ 2^(k+1) := by
    rw [pow_succ]
    have hpos : 0 < (2:ℕ)^k := by positivity
    omega
  have hfirst := bits_mul_le hR' hI
  have hMass := bits_add_le (bits_add_le (bits_add_le (bits_add_le hfirst hSq) hN) hH) hM
  have hMass' : energyMass M N H R ≤ 2^(2*u+2*k+7) := by
    unfold energyMass energyTerm
    exact hMass.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hg : energyGrid D F U ≤ 2^((k+u)+(k+u)+k) := by
    unfold energyGrid centerGrid
    rw [pow_two]
    exact hGrid
  exact (gridWidth_le_bits hg hMass').trans (by omega)

/-- One public envelope for the constant-depth scalar phases
and all three weighted sparse scans. -/
def selectorBits (k : ℕ) : ℕ := 20000*(k+1)

end BlockFlow.Impl.CMGSelector
