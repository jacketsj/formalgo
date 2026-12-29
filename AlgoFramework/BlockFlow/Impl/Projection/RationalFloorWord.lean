import Engine.RationalGridFloorWord
import BlockFlow.Impl.Projection.RationalFloorWidth
import BlockFlow.Impl.Finite.RationalService

/-! # Word execution of the normalized projection's grid floor

The rounded hierarchy's pure floor operation has a physical
implementation using the shared canonical signed rational
representation. The input pair carries the public grid and the
actual normalized rational coordinate.
-/

namespace BlockFlow.Impl.Projection

open Engine Engine.RationalWords MachineKit.Control
open BlockFlow.Approx BlockFlow.Gen Formalgo.Lib.IR

def floorDomain : Domain (Nat × ℚ) GridFloorInput where
  encode x := (x.1,encode x.2)
  decode x := (x.1,decode x.2)
  left x := Prod.ext rfl (Engine.RationalWords.domain.left _)

-- Sketch: The signed quotient computes the exact floor of the
-- scaled coordinate and reduction canonically encodes that value.
theorem floorSolves : gridFloorPlan.kernel.SolvesOn floorDomain
    (fun x y => y = encode (gridFloorRat x.1 x.2)) gridFloorWork := by
  intro x
  exact (gridFloorSolves (floorDomain.encode x)).weaken
    (fun _ he => he.trans (gridFloor_encode x.1 x.2)) le_rfl

build_word floorCompiled from (Mobile.domainCertificate gridFloorCode floorDomain floorSolves)

-- Sketch: The input grid and the encoded magnitude bound control
-- the quotient dividend, and hence the entire physical charge.
theorem floorWork_le_bits {D w b : Nat} {x : ℚ}
    (hx : RatWidth w x) (hD : D ≤ 2^b) :
    gridFloorWork (floorDomain.encode (D,x)) ≤ 16*(b+w+3)+36 := by
  have hlog := Nat.log_mono_right (b := 2) hD
  rw [Nat.log_pow (by decide : 1 < 2), ← Nat.log2_eq_log_two] at hlog
  have hb := bits_le (Finite.RationalService.width_fits hx)
  unfold gridFloorWork
  change 16*(D.log2+bits (encode x)+2)+36 ≤ _
  omega

-- Sketch: Both signed numerator fields, the denominator, and
-- the grid are bounded by one common natural code cap.
theorem floorMetric_le_bits {D w : Nat} {x : ℚ}
    (hD : D ≤ 2^w) (hx : RatWidth w x) :
    inputMetric (floorDomain.encode (D,x)) ≤ 2^(w+2) := by
  have hpow : 2^w ≤ 2^(w+2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h := wordMetric_le (Finite.RationalService.width_fits hx)
  apply WordMetric.metric_le (WordMetric.prod (WordMetric.nat (hD.trans hpow))
    (fun e he => (WordMetric.fits_metric (encode x) e he).trans h))
  change 4 ≤ 2^(w+2)
  rw [pow_add]
  have := Nat.pow_pos (by decide : 0 < 2) (n := w)
  omega

end BlockFlow.Impl.Projection
