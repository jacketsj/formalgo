import BlockFlow.Impl.Projection.RationalUpdateBound
import BlockFlow.Gen.RatWidthLinear

/-!
# Width of the pure dyadic rounding operation

The grid floor is deterministic rational/integer arithmetic between
the represented scalar requests. Bound its temporary product,
integer floor and final reduced rational fields explicitly.
-/

namespace BlockFlow.Impl.Projection

open BlockFlow.Gen BlockFlow.Approx

-- Sketch: Integer floor differs from its rational input by less
-- than one. The magnitude of that input is bounded by its numerator
-- bits, so two extra bits cover the signed integer result.
theorem floor_num_bits {a : ℚ} {w : ℕ} (h : RatWidth w a) :
    (⌊a⌋ : ℤ).natAbs < 2^(w+2) := by
  have hlo := Int.floor_le a
  have hup := Int.lt_floor_add_one a
  have ha := abs_le.mp h.abs_le
  have hf : |(⌊a⌋ : ℚ)| ≤ ((2^w+1 : ℕ) : ℚ) := by
    rw [Nat.cast_add, Nat.cast_one]
    apply abs_le.mpr
    constructor <;> linarith [ha.1,ha.2]
  rw [← Int.cast_abs] at hf
  have hF : |(⌊a⌋ : ℤ)| ≤ ((2^w+1 : ℕ):ℤ) := by exact_mod_cast hf
  rw [← Int.natCast_natAbs] at hF
  have hF' : (⌊a⌋ : ℤ).natAbs ≤ 2^w+1 := by exact_mod_cast hF
  exact hF'.trans_lt (by
    rw [pow_add]
    have hp : 0 < (2:ℕ)^w := by positivity
    omega)

-- Sketch: Multiplication by an integer of at most b+1 bits
-- adds that many bits to the rational product. The floor theorem
-- bounds the temporary integer quotient, and division by the
-- same grid denominator has another fixed additive width bound.
theorem gridFloorRat_temporary_width (D : ℕ) {a : ℚ} {w b : ℕ}
    (ha : RatWidth w a) (hD : D ≤ 2^b) :
    RatWidth (w+b+1) (a*D) ∧
      (⌊a*(D:ℚ)⌋ : ℤ).natAbs < 2^(w+b+3) ∧
      RatWidth (w+2*b+4) (gridFloorRat D a) := by
  have hd := RatWidth.ofNat hD
  have hp : RatWidth (w+b+1) (a*D) := (ha.mul_tight hd).mono (by omega)
  have hf := floor_num_bits hp
  have hf' : RatWidth (w+b+3) ((⌊a*(D:ℚ)⌋ : ℤ):ℚ) := by
    unfold RatWidth
    simp only [Rat.num_intCast,Rat.den_intCast]
    exact ⟨by exact hf, Nat.one_lt_pow (by omega) (by decide)⟩
  refine ⟨hp, by exact hf, ?_⟩
  unfold gridFloorRat
  rw [div_eq_mul_inv]
  exact (hf'.mul_tight hd.inv).mono (by omega)

-- Sketch: Every normalized division on operands of width w
-- yields a rational of at most 2w bits. The above floor bound
-- then prices the complete pure rounding expression linearly
-- in that query width and the fixed grid width.
theorem normalizedFloor_width {a d : ℚ} {w b : ℕ} (D : ℕ)
    (ha : RatWidth w a) (hd : RatWidth w d) (hD : D ≤ 2^b) :
    RatWidth (2*w+b+1) ((a/d)*D) ∧
      (⌊(a/d)*(D:ℚ)⌋ : ℤ).natAbs < 2^(2*w+b+3) ∧
      RatWidth (2*w+2*b+4) (gridFloorRat D (a/d)) := by
  have h : RatWidth (2*w) (a/d) := by
    rw [div_eq_mul_inv]
    exact (ha.mul_tight hd.inv).mono (by omega)
  exact gridFloorRat_temporary_width D h hD

end BlockFlow.Impl.Projection
