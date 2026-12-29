import BlockFlow.Impl.CMGGame.Capacities
import BlockFlow.Spec.RationalFixedBound

/-!
# Shared grid of auxiliary scalar coefficients

Round and repair calls use one common set of public coefficients.
All coefficient denominators divide the product of the public
parameter denominators and two.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec BlockFlow.Gen

variable {D M J k : ℕ}

/-- A common grid of the public scale coefficients. -/
def coeffGrid (φ ε : ℚ) : ℕ := φ.den*ε.den*2

/-- Uniform coefficient magnitude including the factor twelve. -/
def coeffMass (k : ℕ) : ℕ := 16*(2^k)*(2^k)

/-- Common grid of original and auxiliary capacity entries. -/
def auxGrid (D : ℕ) (φ ε : ℚ) : ℕ := D*coeffGrid φ ε

/-- Magnitude of capacities and their construction expressions. -/
def auxMass (k M J : ℕ) : ℕ := M+J+2*coeffMass k*J+coeffMass k+16

-- Sketch: Both reduced parameter denominators are positive.
theorem coeffGrid_pos (φ ε : ℚ) : 0 < coeffGrid φ ε := by
  unfold coeffGrid; positivity

-- Sketch: Multiplication combines the two grids and division
-- by two introduces one more fixed factor.
theorem coefficient_bounds (φ ε : ℚ) (hφ : RatWidth k φ) (hε : RatWidth k ε) :
    GridBound (coeffGrid φ ε) (coeffMass k) φ ∧
    GridBound (coeffGrid φ ε) (coeffMass k) ε ∧
    GridBound (coeffGrid φ ε) (coeffMass k) (ε*φ) ∧
    GridBound (coeffGrid φ ε) (coeffMass k) (ε*φ/2) ∧
    GridBound (coeffGrid φ ε) (coeffMass k) (12*φ) := by
  let H := coeffGrid φ ε
  let S := coeffMass k
  have hφg := width_grid hφ
  have hεg := width_grid hε
  have hφH : φ.den ∣ H := (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have hεH : ε.den ∣ H := (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have hεφH : ε.den*φ.den ∣ H := by unfold H coeffGrid; rw [mul_comm ε.den]; exact dvd_mul_right _ _
  have hεφ := hεg.mul hφg
  have hS : 2^k ≤ S := by
    unfold S coeffMass
    have h : 1 ≤ (2:ℕ)^k := Nat.pow_pos (by decide)
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans
      (Nat.le_mul_of_pos_right _ h)
  have hmul : 2^k*2^k ≤ S := by unfold S coeffMass; nlinarith
  have h12 : 12*2^k ≤ S := by
    unfold S coeffMass
    have h : 1 ≤ (2:ℕ)^k := Nat.pow_pos (by decide)
    calc
      _ ≤ 16*2^k := Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := Nat.le_mul_of_pos_right _ h
  refine ⟨hφg.mono hφH hS,hεg.mono hεH hS,hεφ.mono hεφH hmul,?_,?_⟩
  · have hg : (ε.den*φ.den)*2 ∣ H := by unfold H coeffGrid; rw [mul_comm ε.den]
    refine ⟨(hεφ.1.div_nat 2).mono hg, ?_⟩
    rw [abs_div, abs_of_nonneg (by norm_num : (0:ℚ) ≤ 2)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans
      (hεφ.2.trans (by exact_mod_cast hmul))
  · have h : GridBound 1 12 (12 : ℚ) := ⟨Denom.natCast _ _,by norm_num⟩
    exact (h.mul hφg).mono (by simpa using hφH) h12

-- Sketch: A coefficient's grid embeds in the auxiliary grid.
theorem auxCoeff_bound {φ ε : ℚ} {a : ℚ}
    (ha : GridBound (coeffGrid φ ε) (coeffMass k) a) :
    GridBound (auxGrid D φ ε) (auxMass k M J) a :=
  ha.mono (dvd_mul_left _ _) (by unfold auxMass; omega)

-- Sketch: Original-edge masks retain the original grid.
theorem auxInput_bound {φ ε : ℚ} {a : ℚ}
    (ha : GridBound D M a) : GridBound (auxGrid D φ ε) (auxMass k M J) a :=
  ha.mono (dvd_mul_right _ _) (by unfold auxMass; omega)

-- Sketch: Every weighted coefficient product lies on the
-- product grid and has the corresponding product magnitude.
theorem auxProduct_bound {φ ε : ℚ} {a b : ℚ}
    (ha : GridBound (coeffGrid φ ε) (coeffMass k) a) (hb : GridBound D J b) :
    GridBound (auxGrid D φ ε) (coeffMass k*J) (a*b) := by
  simpa [auxGrid, mul_comm D] using ha.mul hb

end BlockFlow.Impl.CMGGame
