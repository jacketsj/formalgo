import BlockFlow.Spec.EvalRatGather
import BlockFlow.Impl.Fair.FinalizeWords.Rescale
import BlockFlow.Impl.Fair.FinalizeWords.ScalarExact

/-! # Final guarded rescale agrees with the source gather

The original flow and the accumulated correction share the
terminal grid. The last multiplication uses a single common
denominator for the shrinking ratio.
-/

namespace BlockFlow.Impl.Fair.FinalizeWords.Rescale
open Engine Engine.RationalWords BlockFlow.Gen BlockFlow.Spec WeightLoop
open BlockFlow.Impl.Finite.RationalService (guard_add)

variable {m D d w l W : ℕ} (ε : ℚ) (f r : Fin m → ℚ)

def input (W : ℕ) : Input := ((2^W,encode ε),List.ofFn (encode ∘ f),List.ofFn (encode ∘ r))
def result (i : Fin m) := Grid.shrink ε * (f i + r i)

theorem source : evalRat (rescaleM ε f r) = some (result ε f r) := by
  simp only [rescaleM,evalRat_bind,evalRat_ask,replyRat,Option.bind_some]
  apply evalRat_gather
  intro i
  simp only [evalRat_bind,evalRat_ask,replyRat,Option.bind_some]
  rfl

theorem price_eq : work (input ε f r W) = price (2^W) m := by
  simp only [work,input,List.length_ofFn]

theorem paired (he : RatWidth l ε) (hf : Trace.Cells D w f) (hr : Trace.Cells D w r)
    (hd : GridSize d D) (hs : l+6 ≤ W) (hw : d+w+2 ≤ W) :
    scale (pair (input ε f r W)) =
      (2^W,3,encode (Grid.shrink ε),List.ofFn (encode ∘ (f+r))) := by
  have ha : (ZipFold.output (prepare (input ε f r W)).1).2 =
      (1,List.ofFn (encode ∘ (f+r))) := by
    simp only [prepare,input,List.length_ofFn]
    apply ZipFold.output_of_run
    intro i
    exact guard_add (((hf i).width hd).mono (by omega)) (((hr i).width hd).mono (by omega))
      ((((hf i).add (hr i)).width hd).mono hw)
  simp only [scale,pair,ha]
  rw [show (input ε f r W).1 = (2^W,encode ε) from rfl,shrink_eq he hs]

theorem exact_output (he : RatWidth l ε) (hf : Trace.Cells D w f) (hr : Trace.Cells D w r)
    (hd : GridSize d D) (hw : d+w+2+(l+6) ≤ W) :
    output (input ε f r W) = List.ofFn (encode ∘ result ε f r) := by
  rw [output,paired ε f r he hf hr hd (by omega) (by omega)]
  refine congrArg Prod.snd
    (Broadcast.output_of_run (cap := 2^W) (tag := 3) (encode (Grid.shrink ε))
      (encode ∘ (f+r)) (encode ∘ result ε f r) ?_)
  intro i
  have ht := shrink_width he
  have ha := ((hf i).add (hr i)).width hd
  exact guard_mul (ht.mono (by omega)) (ha.mono (by omega))
    ((ht.mul_tight ha).mono (by omega))

end BlockFlow.Impl.Fair.FinalizeWords.Rescale
