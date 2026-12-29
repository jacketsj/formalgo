import Engine.RationalArithmeticPlan
import Engine.FixedGridRatioLoopPlan

/-!
# Canonical signed rational floor on an integer grid

Round toward negative infinity by one stackless natural quotient
followed by canonical reduction. Negative inputs use the ceiling
of their nonnegative magnitude, so this operation differs from
the toward-zero fixed-grid encoding.
-/

namespace Engine.RationalWords

open Engine.FixedGrid Engine.Library

abbrev GridFloorInput := Nat × Words

/-- Adjust the nonnegative dividend by d-1 exactly on the
negative branch. One quotient implements floor for either sign. -/
def gridFloorDividend (x : GridFloorInput) : Nat :=
  x.1 * magnitude (FixedGrid.normalize x.2.1) +
    if x.2.1.1 < x.2.1.2 then x.2.2 - 1 else 0

/-- The signed quotient divided by the unchanged grid. -/
def gridFloorRaw (x : GridFloorInput) : Words :=
  let q := gridFloorDividend x / x.2.2
  (if x.2.1.1 < x.2.1.2 then (0,q) else (q,0),x.1)

/-- Canonical exact rational grid rounding. -/
def gridFloor (x : GridFloorInput) : Words := reduce (gridFloorRaw x)

-- Sketch: Positive floor is the natural quotient. For a negative
-- numerator, use Euclidean division and the adjusted dividend to
-- obtain the ceiling of the magnitude before reflecting it.
private theorem neg_ediv_ceil (a d : ℕ) (hd : 0 < d) :
    (-(a:ℤ))/(d:ℤ) = -(((a+(d-1))/d:ℕ):ℤ) := by
  let q := (a+(d-1))/d
  have hlo := Nat.div_mul_le_self (a+(d-1)) d
  have hup : a+(d-1) < (q+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (by change q < q+1; omega)
  change q*d ≤ a+(d-1) at hlo
  have h1 : a ≤ q*d := by
    rw [Nat.add_mul,Nat.one_mul] at hup
    omega
  have h2 : q*d < a+d := by omega
  have hdi : (0:ℤ) < d := by exact_mod_cast hd
  apply (Int.ediv_eq_iff_of_pos hdi).mpr
  constructor
  · have h1' : (a:ℤ) ≤ (q:ℤ)*d := by exact_mod_cast h1
    nlinarith
  · have h2' : (q:ℤ)*d < (a:ℤ)+d := by exact_mod_cast h2
    nlinarith

-- Sketch: The source numerator is exactly the decoded signed
-- pair. Its sign determines the adjusted natural quotient;
-- canonical reduction preserves the resulting rational value.
theorem gridFloor_encode (D : ℕ) (a : ℚ) :
    gridFloor (D,encode a) = encode (((⌊a*(D:ℚ)⌋ : ℤ):ℚ)/D) := by
  have hd := a.den_pos
  unfold gridFloor
  rw [reduce_eq]
  congr 1
  have hs : a*(D:ℚ) = ((a.num*(D:ℤ):ℤ):ℚ)/a.den := by
    rw [Int.cast_mul,Int.cast_natCast]
    calc
      _ = ((a.num:ℚ)/a.den)*D := by rw [a.num_div_den]
      _ = _ := by ring
  rw [hs,Rat.floor_intCast_div_natCast]
  cases hn : a.num with
  | ofNat b =>
    have he : encode a = ((b,0),a.den) := by
      simp [encode,hn,MachineKit.Signed.domain_encode,MachineKit.Signed.pos,MachineKit.Signed.neg]
    rw [he]
    simp [gridFloorRaw,gridFloorDividend,FixedGrid.normalize,magnitude,
      decode_eq,MachineKit.Signed.domain_decode,Int.natCast_ediv,mul_comm D b]
  | negSucc b =>
    have he : encode a = ((0,b+1),a.den) := by
      simp [encode,hn,MachineKit.Signed.domain_encode,MachineKit.Signed.pos,MachineKit.Signed.neg]
    rw [he]
    have hm : Int.negSucc b * (D:ℤ) = -(((b+1)*D:ℕ):ℤ) := by
      rw [Int.negSucc_eq]
      push_cast
      ring
    rw [hm,neg_ediv_ceil _ _ hd]
    simp [gridFloorRaw,gridFloorDividend,FixedGrid.normalize,magnitude,
      decode_eq,MachineKit.Signed.domain_decode,mul_comm D (b+1)]

-- Sketch: Retain the input while executing the adjusted natural
-- quotient; sign selection and canonical reduction give the
-- prescribed rational result.
def gridFloorPlan : Algorithm gridFloor :=
  (((DivisionLoop.quotient.first GridFloorInput).prepare
    (fun x => ((gridFloorDividend x,x.2.2),x))).map (fun z =>
      (if z.2.2.1.1 < z.2.2.1.2 then (0,z.1) else (z.1,0),z.2.1))).thenDo reducePlan

-- Sketch: The adjusted dividend is bounded by the scaled
-- magnitude plus one denominator, and quotient does not exceed
-- the dividend. The output denominator is exactly the input grid.
theorem gridFloorDividend_fits {x : GridFloorInput} {s w : ℕ}
    (hD : x.1 ≤ 2^s) (hx : SignedRatio.Fits x.2 w) :
    gridFloorDividend x ≤ 2^(s+w+1) := by
  have hp : x.1*magnitude (FixedGrid.normalize x.2.1) ≤ 2^(s+w) := by
    rw [pow_add]
    exact Nat.mul_le_mul hD ((normalize_magnitude _).trans hx.num)
  have hd : x.2.2 ≤ 2^(s+w) := hx.den.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  unfold gridFloorDividend
  rw [pow_succ]
  split <;> omega

theorem gridFloorRaw_fits {x : GridFloorInput} {s w : ℕ}
    (hD : x.1 ≤ 2^s) (hx : SignedRatio.Fits x.2 w) :
    SignedRatio.Fits (gridFloorRaw x) (s+w+1) := by
  refine ⟨?_,hD.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have hq := (Nat.div_le_self (gridFloorDividend x) x.2.2).trans
    (gridFloorDividend_fits hD hx)
  unfold gridFloorRaw
  split <;> simpa [magnitude] using hq

/-- Actual quotient and reduction costs, bounded by logarithms
of their operands. -/
def gridFloorWork (x : GridFloorInput) : ℕ :=
  16*(x.1.log2 + bits x.2+2)+36

-- Sketch: The dividend and raw quotient bounds control one
-- division loop and one canonical reduction; two pure actions
-- construct their input records.
theorem gridFloorPlan_cost (x : GridFloorInput) :
    gridFloorPlan.cost x ≤ gridFloorWork x := by
  let s := x.1.log2+1
  have hD : x.1 ≤ 2^s := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x.1
    simpa only [s,Nat.log2_eq_log_two] using h.le
  have hx := bits_fits x.2
  have hdiv := DivisionLoop.quotient_cost_le (gridFloorDividend x) x.2.2
  have hlog : (gridFloorDividend x).log2 ≤ s+bits x.2+1 := by
    have h := Nat.log_mono_right (b := 2) (gridFloorDividend_fits hD hx)
    simpa only [← Nat.log2_eq_log_two,Nat.log2_two_pow] using h
  have hred := (reducePlan_cost (gridFloorRaw x)).trans (reduceWork_le_bits (gridFloorRaw_fits hD hx))
  change 1+DivisionLoop.quotient.cost (gridFloorDividend x,x.2.2)+1+
    reducePlan.cost (gridFloorRaw x) ≤ _
  unfold gridFloorWork s at *
  omega

end Engine.RationalWords
