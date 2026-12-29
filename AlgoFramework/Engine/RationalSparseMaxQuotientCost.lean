import Engine.RationalSparseMaxQuotient
import Engine.RationalSegmentMetric

/-! Exact entry, work and magnitude bounds for paired sparse reductions. -/

namespace Engine.RationalWords.SparseMaxQuotient
open Formalgo Formalgo.Lib.IR MachineKit.Control

variable {n m L w : Nat} (r : Fin L → List (Fin n)) (s : Fin L → List (Fin m))
    (f : Fin n → ℚ) (g : Fin m → ℚ) (C : Nat) (q : Words)

def pack : Input := ((SegmentSums.pack r f C,SegmentSums.pack s g C),q)

theorem code_length :
    (Code.encode (Value := Nat) (pack r s f g C q)).length =
      3*n+3*m+SegmentSums.count r+SegmentSums.count s+4*L+13 := by
  change ((Code.encode (Value := Nat) (SegmentSums.pack r f C) ++
    Code.encode (Value := Nat) (SegmentSums.pack s g C)) ++
      Code.encode (Value := Nat) q).length = _
  rw [List.length_append,List.length_append,SegmentSums.code_length,SegmentSums.code_length]
  have : (Code.encode (Value := Nat) q).length = 3 := rfl
  omega

-- Sketch: Add the two traversal bills and pay one guarded division
-- per aligned row, including the headers for the common numerator.
theorem total_eq :
    total work (pack r s f g C q) =
      (SegmentSums.count r+SegmentSums.count s)*(Guard.work (C,0,zero,zero)+5) +
        L*(3*Guard.work (C,0,zero,zero)+32)+3*n+3*m+36 := by
  change work _ + (Code.encode (Value := Nat) (pack r s f g C q)).length + 1 = _
  rw [code_length,work]
  dsimp only [pack]
  rw [SegmentSums.work_eq,SegmentSums.work_eq]
  dsimp only [MaxQuotient.work,SegmentSums.pack]
  ring

-- Sketch: Combine the individual word bounds before weakening the
-- joint volume bound to a convenient power of two.
theorem metric (hr : SegmentSums.Safe r f (2^w)) (hs : SegmentSums.Safe s g (2^w))
    (hq : WordMetric.Fits (2^w) q) (hL : L ≤ 2^w) (hn : n ≤ 2^w) (hm : m ≤ 2^w)
    (hv : SegmentSums.count r ≤ 2^w) (he : SegmentSums.count s ≤ 2^w) :
    inputMetric (pack r s f g (2^w) q) ≤ 2^(w+5) := by
  have ha := SegmentSums.metric hr hL hn hv
  have hb := SegmentSums.metric hs hL hm he
  have h : 2^(w+4) ≤ 2^(w+5) := Nat.pow_le_pow_right (by decide) (by omega)
  refine WordMetric.metric_le (WordMetric.prod (WordMetric.prod ?_ ?_) ?_) ?_
  · exact fun x hx => (WordMetric.fits_metric _ x hx).trans (ha.trans h)
  · exact fun x hx => (WordMetric.fits_metric _ x hx).trans (hb.trans h)
  · exact fun x hx => (hq x hx).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [code_length,pow_add]
    have := Nat.pow_pos (by decide : 0 < 2) (n := w)
    omega

end Engine.RationalWords.SparseMaxQuotient
