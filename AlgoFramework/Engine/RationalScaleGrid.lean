import Engine.RationalArithmeticPlan

/-! # Exact scaling of natural grid numerators

A nonnegative grid coordinate u/S multiplied by the public
integer scale z is represented canonically by one reduction of
(z*u)/S. This uses the original numerator, without decoding it
through an intermediate exact rational value.
-/

namespace Engine.RationalWords

open Engine.FixedGrid

abbrev ScaleGridInput := Nat × Nat × Nat

def scaleGridRaw (x : ScaleGridInput) : Words := ((x.1*x.2.1,0),x.2.2)

def scaleGrid (x : ScaleGridInput) : Words := reduce (scaleGridRaw x)

-- Sketch: Decoding the nonnegative signed pair gives the source
-- natural product; rational reduction preserves its quotient.
theorem scaleGrid_encode (z u S : Nat) :
    scaleGrid (z,u,S) = encode ((z:ℚ)*((u:ℚ)/S)) := by
  rw [scaleGrid,reduce_eq]
  congr 1
  simp [scaleGridRaw,decode_eq,MachineKit.Signed.domain_decode,Nat.cast_mul,mul_div_assoc]

def scaleGridPlan : Algorithm scaleGrid := reducePlan.prepare scaleGridRaw

def scaleGridWork (x : ScaleGridInput) : Nat :=
  12*(x.1.log2+x.2.1.log2+x.2.2.log2+3)+24

-- Sketch: Multiplication adds the two numerator exponents and
-- the denominator retains its own bound.
theorem scaleGridRaw_fits {x : ScaleGridInput} {s t w : Nat}
    (hz : x.1 ≤ 2^s) (hu : x.2.1 ≤ 2^t) (hS : x.2.2 ≤ 2^w) :
    SignedRatio.Fits (scaleGridRaw x) (s+t+w) := by
  refine ⟨?_, hS.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have hm : x.1*x.2.1 ≤ 2^(s+t) := by
    rw [pow_add]
    exact Nat.mul_le_mul hz hu
  simpa [scaleGridRaw,magnitude] using
    hm.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : s+t ≤ s+t+w))

-- Sketch: The canonical output has no larger numerator or
-- denominator than the raw fraction.
theorem scaleGrid_fits {x : ScaleGridInput} {s t w : Nat}
    (hz : x.1 ≤ 2^s) (hu : x.2.1 ≤ 2^t) (hS : x.2.2 ≤ 2^w) :
    SignedRatio.Fits (scaleGrid x) (s+t+w) :=
  reduce_fits (scaleGridRaw_fits hz hu hS)

-- Sketch: Choose logarithmic upper bounds for the source
-- fields, then charge one product construction and reduction.
theorem scaleGridPlan_cost (x : ScaleGridInput) : scaleGridPlan.cost x ≤ scaleGridWork x := by
  have h (a : Nat) : a ≤ 2^(a.log2+1) := by
    simpa only [Nat.log2_eq_log_two] using
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a).le
  have hr := (reducePlan_cost (scaleGridRaw x)).trans
    (reduceWork_le_bits (scaleGridRaw_fits (h x.1) (h x.2.1) (h x.2.2)))
  change 1+reducePlan.cost (scaleGridRaw x) ≤ _
  unfold scaleGridWork
  omega

end Engine.RationalWords
