import BlockFlow.Impl.Fair.TraceMean
import BlockFlow.Impl.Fair.Routing

/-!
# Row scaling and inverse operands

One inverse is computed per row from common-grid sums.
Inverses need no shared denominator. The zero branch and
every nonzero denominator have the same public width bound.
-/

namespace BlockFlow.Impl.Fair.Trace

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E w v d l W : ℕ}

variable {b : Fin n → ℚ} {c : Fin m → ℚ}

def inverseBits (d l w : ℕ) := d + (l + w) + 4

-- Sketch: The absolute value and maximum preserve the operand
-- bounds. Multiplying by three adds two bits. Inverting swaps
-- the two reduced integer fields, with zero handled separately.
theorem inverse (hb : Cells D w b) (hc : Cells D w c) (hd : GridSize d D)
    (vs : List (Fin n)) (es : List (Fin m))
    (hv : vs.length ≤ 2 ^ l) (he : es.length ≤ 2 ^ l)
    (hw : inverseBits d l w ≤ W) :
    RatRun W (inverseRow 0 1 3 b c vs es) (RatWidth (inverseBits d l w)) := by
  unfold inverseBits at *
  unfold inverseRow
  have hs : d + (l+w) + 1 ≤ W := by omega
  refine (common vs hb hd hv hs).bind fun demand hdemand => ?_
  refine (common es hc hd he hs).bind fun boundary hboundary => ?_
  have ha := hdemand.abs.width hd
  have hb' := hboundary.width hd
  refine RatRun.atValue (ratWidthTrace_ask W (.abs demand) ((hdemand.width hd).mono hs))
    (|demand| : ℚ) rfl ?_
  refine RatRun.next (ratWidthTrace_ask W (.le |demand| boundary)
    ⟨ha.mono hs,hb'.mono hs⟩) fun (small : Bool) => ?_
  have hc' : RatWidth (d + (l+w) + 1) (if small then boundary else |demand|) := by
    split <;> assumption
  have h3 : RatWidth 2 3 := by unfold RatWidth; decide
  refine (times h3 hc' (W := W) (by omega)).bind fun denom hg => ?_
  refine RatRun.next (ratWidthTrace_ask W (.le denom 0)
    ⟨hg.mono (by omega), zero_width (by omega)⟩) fun empty => ?_
  split
  · exact RatRun.pure (zero_width (by omega))
  · exact RatRun.ask (q := .div 1 denom)
      ⟨RatWidth.one.mono (by omega),hg.mono (by omega)⟩ rfl
      (by rw [one_div]; exact hg.inv.mono (by omega))

-- Sketch: Both directed capacities have the same grid. The
-- only extra denominator factor comes from division by two.
theorem width {u : BoxData ℚ m} (hu : Box D w u) (hd : GridSize d D)
    (hw : d + w + 2 ≤ W) :
    RatRun W (widthM u 2) (Cells (D * 2) (w+1)) := by
  unfold widthM
  refine RatRun.gather cell_zero fun e => ?_
  have hf := hu.1 e
  have hb' := hu.2 e
  have ht : OpWidth W (.add (u.fwd e) (u.back e)) :=
    ⟨(hf.width hd).mono (by omega), (hb'.width hd).mono (by omega)⟩
  refine (RatRun.ask ht rfl (hf.add hb')).bind fun sum hs => ?_
  have h2 : RatWidth 2 2 := by unfold RatWidth; decide
  exact RatRun.ask (q := .div sum 2)
    ⟨(hs.width hd).mono (by omega), h2.mono (by omega)⟩ rfl
    (by simpa only [Nat.cast_ofNat] using hs.div_nat 2)

end BlockFlow.Impl.Fair.Trace
