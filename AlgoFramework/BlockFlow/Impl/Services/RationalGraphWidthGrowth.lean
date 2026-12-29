import BlockFlow.Impl.Services.RationalGraphPolylog
import BlockFlow.Impl.Level.RationalWidthMono

/-!
# Polynomial bit growth in the natural input size

For a finite trim denominator S bounded by 2^(240 ell), the graph
service's input bit parameter is at most 276 ell for positive ell.
All public width polynomials then depend polynomially on ell.
The scalar-machine coefficient is a product of polynomial query
and per-query width allowances.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Gen BlockFlow.Approx.Level BlockFlow.Impl.Level
open BlockFlow.Impl.Hierarchy

-- Sketch: The ceiling logarithm of the input grid is bounded by
-- 240 times ell. The dyadic graph envelope contributes another
-- 35 times ell plus one.
theorem graphInputBits_le (S ell : ℕ) (hS : S ≤ 2^(240*ell)) (he : 1 ≤ ell) :
    graphInputBits S ell ≤ 276*ell := by
  have hs := Nat.clog_le_of_le_pow hS
  unfold graphInputBits
  omega

-- Sketch: For each fixed failure exponent, replace the input
-- bit parameter by 276 logCount(B). The explicit hierarchy width
-- is monotone in that parameter and polynomial in logCount(B).
-- Substitute B=2^(35 ell).
theorem graphOperandBits_poly (a : ℕ) :
    ∃ C d : ℕ, ∀ ell S, 1 ≤ ell → 1 ≤ S → S ≤ 2^(240*ell) →
      graphOperandBits ell a (graphInputBits S ell) ≤ C*ell^d := by
  have hq := (PolynomialIn.const logCount 276).mul (PolynomialIn.identity logCount)
  obtain ⟨C,d,h⟩ := polylog_online _
    (hierarchyWidth_polylog (gameExponent (a+1)) hq)
  refine ⟨C,d,fun ell S he _ hS => ?_⟩
  have hi := (graphInputBits_le S ell hS he).trans
    (Nat.mul_le_mul_left 276 (online_logCount_ge ell))
  exact (hierarchyWidth_mono (Online.bound ell) (gameExponent (a+1)) hi).trans (h ell he)

-- Sketch: Multiply the polynomial number of actual graph
-- scalar requests by the polynomial time of each compiled
-- rational arithmetic call.
theorem finiteGraphArithmeticFee_poly (a machineC : ℕ) :
    ∃ C d : ℕ, ∀ ell S, 1 ≤ ell → 1 ≤ S → S ≤ 2^(240*ell) →
      finiteGraphWorkPolynomial ell a *
        (machineC*(24*graphOperandBits ell a (graphInputBits S ell)+77)) ≤ C*ell^d := by
  obtain ⟨Cw,dw,hw⟩ := finiteGraphWorkPolynomial_poly a
  obtain ⟨Cb,db,hb⟩ := graphOperandBits_poly a
  refine ⟨Cw*machineC*(24*Cb+77),dw+db,fun ell S he hS hS' => ?_⟩
  have h1 : 1 ≤ ell^db := Nat.one_le_pow _ _ (by omega)
  have h2 := Nat.mul_le_mul_left 24 (hb ell S he hS hS')
  have h3 : 24*graphOperandBits ell a (graphInputBits S ell)+77 ≤
      (24*Cb+77)*ell^db := by
    rw [Nat.add_mul]
    rw [← Nat.mul_assoc] at h2
    exact Nat.add_le_add h2 (by
      simpa using Nat.mul_le_mul_left 77 h1)
  calc
    _ ≤ Cw*ell^dw * (machineC*((24*Cb+77)*ell^db)) :=
      Nat.mul_le_mul (hw ell he) (Nat.mul_le_mul_left _ h3)
    _ = _ := by rw [pow_add]; ring

/-- Number of ell-bit limbs sufficient for any checked rational
operand field. The last limb allowance covers the sign. -/
def graphRationalLimbs (ell a S : ℕ) : ℕ :=
  rationalLimbs (graphOperandBits ell a (graphInputBits S ell)) ell

-- Sketch: The ceiling-quotient limb allocation covers all bits
-- in the compiled service's rational operand bound.
theorem graphRationalLimbs_covers (ell a S : ℕ) (he : 0 < ell) :
    graphOperandBits ell a (graphInputBits S ell) ≤ graphRationalLimbs ell a S * ell :=
  rationalLimbs_covers _ _ he

-- Sketch: Any checked canonical numerator and denominator fits
-- the total bit capacity of the declared ell-bit limbs.
theorem graphRationalLimbs_fields (ell a S : ℕ) (he : 0 < ell) {x : ℚ}
    (hx : RatWidth (graphOperandBits ell a (graphInputBits S ell)) x) :
    x.num.natAbs < 2^(graphRationalLimbs ell a S * ell) ∧
      x.den < 2^(graphRationalLimbs ell a S * ell) := by
  exact hx.mono (graphRationalLimbs_covers ell a S he)

-- Sketch: The ceiling quotient is bounded by its numerator;
-- adding the limb and sign allowances preserves a polynomial
-- bound in ell.
theorem graphRationalLimbs_poly (a : ℕ) :
    ∃ C d : ℕ, ∀ ell S, 1 ≤ ell → 1 ≤ S → S ≤ 2^(240*ell) →
      graphRationalLimbs ell a S ≤ C*ell^d := by
  obtain ⟨C,d,hb⟩ := graphOperandBits_poly a
  refine ⟨C+2,max d 1,fun ell S he hS hS' => ?_⟩
  have h1 := (hb ell S he hS hS').trans
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_right he (le_max_left d 1)))
  have h2 := Nat.pow_le_pow_right he (le_max_right d 1)
  have hh := Nat.div_le_self (graphOperandBits ell a (graphInputBits S ell)+ell-1) ell
  unfold graphRationalLimbs rationalLimbs
  rw [Nat.add_mul]
  have h2' : 2*ell ≤ 2*ell^max d 1 := Nat.mul_le_mul_left _ (by simpa using h2)
  omega

end BlockFlow.Impl.Services
