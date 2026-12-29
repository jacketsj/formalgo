import BlockFlow.Impl.Fair.TraceInverse
import BlockFlow.Impl.Fair.RowWords
import Engine.RationalMaxQuotientExact

/-!
# Reciprocal of a directed row scale

Normalize by three times the larger of the absolute demand and
the boundary. A total rational quotient implements the source
branch at zero, including rows with no members.
-/

namespace BlockFlow.Impl.Fair.InverseWords
open Engine Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {n m D d w l W : ℕ} (b : Fin n → ℚ) (c : Fin m → ℚ)
    (vs : List (Fin n)) (es : List (Fin m))

def scale (x y : ℚ) := (1/3 : ℚ) / max |x| y

-- Sketch: The maximum is nonnegative even for malformed signed
-- capacities. Thus the nonpositive branch forces a zero denominator.
theorem scale_eq (x y : ℚ) :
    (if 3 * max |x| y ≤ 0 then 0 else 1 / (3 * max |x| y)) = scale x y := by
  have hn : 0 ≤ max |x| y := (abs_nonneg x).trans (le_max_left _ _)
  unfold scale
  rw [div_div]
  split
  · have : max |x| y = 0 := by linarith
    simp [this]
  · rfl

theorem eval_row :
    evalRat (inverseRow 0 1 3 b c vs es) =
      some (scale (vs.map b).sum (es.map c).sum) := by
  simp only [inverseRow,evalRat_bind,RowWords.sum_zero,Option.bind_some,evalRat_ask,replyRat,
    decide_eq_true_eq,← max_def]
  rw [← scale_eq]
  split
  · rfl
  · change some (1 / (3 * (if decide (|(vs.map b).sum| ≤ (es.map c).sum) = true
        then (es.map c).sum else |(vs.map b).sum|))) = _
    simp only [decide_eq_true_eq,← max_def]

theorem fits (hb : Trace.Cells D w b) (hc : Trace.Cells D w c) (hd : GridSize d D)
    (hv : vs.length ≤ 2 ^ l) (he : es.length ≤ 2 ^ l) (hw : Trace.inverseBits d l w ≤ W) :
    RatWidth W (max |(vs.map b).sum| (es.map c).sum) ∧
      RatWidth W (scale (vs.map b).sum (es.map c).sum) := by
  have hs := Trace.inverse hb hc hd vs es hv he hw
  refine ⟨?_,(hs.post _ (eval_row b c vs es)).mono hw⟩
  unfold Trace.inverseBits at hw
  have hx := Trace.common vs hb hd hv (W := W) (by omega)
  have hy := Trace.common es hc hd he (W := W) (by omega)
  rw [max_def]
  split
  · exact ((hy.post _ (RowWords.sum_zero _)).width hd).mono (by omega)
  · exact ((hx.post _ (RowWords.sum_zero _)).abs.width hd).mono (by omega)

end BlockFlow.Impl.Fair.InverseWords
