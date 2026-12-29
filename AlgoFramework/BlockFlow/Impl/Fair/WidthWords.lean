import BlockFlow.Impl.Fair.TraceRouting
import BlockFlow.Impl.Finite.GuardBinary
import BlockFlow.Spec.EvalRatGather
import Engine.RationalHalfSumExact

/-! # Physical width of a directed box

The doubled grid is needed only for the temporary boundary column.
The action table retains its original denominator.
-/

namespace BlockFlow.Impl.Fair.WidthWords
open Engine Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open BlockFlow.Impl.Finite.RationalService

variable {m d D w W : ℕ} (u : BoxData ℚ m)

def value (i : Fin m) := (u.fwd i + u.back i) / 2
def input (W : ℕ) : HalfSum.Input :=
  (2^W,m,List.ofFn (encode ∘ u.fwd),List.ofFn (encode ∘ u.back))

theorem eval : evalRat (widthM u 2) = some (value u) := by
  apply evalRat_gather
  intro i
  simp [evalRat_bind,evalRat_ask,replyRat,value]
  rfl

variable {u} (hu : Trace.Box D w u)
include hu

-- Sketch: Addition costs one magnitude bit. Halving only changes
-- the denominator, independently of the number of edges.
theorem cells : Trace.Cells (D*2) (w+1) (value u) := by
  intro i
  simpa only [value,Nat.cast_ofNat] using ((hu.1 i).add (hu.2 i)).div_nat 2

theorem exact_output (hd : GridSize d D) (hw : d+w+3 ≤ W) :
    HalfSum.output (input u W) = (1,List.ofFn (encode ∘ value u)) := by
  apply HalfSum.output_of_run _ _ (encode ∘ (u.fwd + u.back))
  · intro i
    exact guard_add (((hu.1 i).width hd).mono (by omega))
      (((hu.2 i).width hd).mono (by omega))
      ((((hu.1 i).add (hu.2 i)).width hd).mono (by omega))
  · intro i
    have h2 : RatWidth 2 2 := by unfold RatWidth; decide
    have he := hd.mul (show GridSize 1 2 by constructor <;> decide)
    have hq := guard_div ((((hu.1 i).add (hu.2 i)).width hd).mono (show d+(w+1)+1 ≤ W by omega))
      (h2.mono (by omega)) (((cells hu i).width he).mono (by omega))
    rw [show encode 2 = HalfSum.two by rfl] at hq
    exact hq

end BlockFlow.Impl.Fair.WidthWords
