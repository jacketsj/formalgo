import BlockFlow.Impl.Fair.TargetWords
import BlockFlow.Impl.Fair.TraceStep
import BlockFlow.Impl.Fair.BalanceCost
import BlockFlow.Impl.Finite.GuardBinary

/-! # Exact terminal demand including zero and coincident terminals -/

namespace BlockFlow.Impl.Fair.TargetWords
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.Finite.RationalService (guard_div)

variable {n D d w W : ℕ} (s t : Fin n) (a : ℚ)

def input (W : ℕ) : Input := (2^W,encode a,n,s.val,t.val)

def demand (i : Fin n) : ℚ :=
  if i = s then if i = t then 0 else -(a/2) else if i = t then a/2 else 0

theorem source : evalRat (targetM s t (a/2)) = some (demand s t a) := by
  simp only [targetM,evalRat_bind,evalRat_ask,replyRat,Option.bind_some,zero_sub]
  rfl

theorem price : work (input s t a W) = 24*(W+1) + 3*n + 78 := by
  have hg := BalanceWords.guard_work W
  change 1+Guard.work (2^W,0,zero,zero)+1+(n+1+(2*n+3)+1) = _
  omega

theorem half_grid (ha : GridValue D w a) : GridValue (D*2) w (a/2) := by
  simpa using ha.div_nat 2

theorem demand_grid (ha : GridValue D w a) : Trace.Cells (D*2) w (demand s t a) := by
  intro i
  have h := half_grid a ha
  unfold demand
  split_ifs <;> first | exact h | exact h.neg | exact GridValue.zero

-- Sketch: Doubling the grid handles the exact division. Negation
-- then exchanges the two numerator words without further reduction.
theorem output_eq (ha : GridValue D w a) (hd : GridSize d D) (hw : d+w+2 ≤ W) :
    output (input s t a W) = (encode (a/2),List.ofFn (encode ∘ demand s t a)) := by
  have hd' := hd.mul (show GridSize 1 2 by constructor <;> decide)
  have he : Guard.run (request (input s t a W)) = Service.scalar (encode (a/2)) := by
    exact guard_div ((ha.width hd).mono (by omega))
      ((show RatWidth 2 2 by unfold RatWidth; decide).mono (by omega))
      (((half_grid a ha).width hd').mono (by omega))
  simp only [output,stage,he]
  refine Prod.ext rfl ?_
  apply List.ext_getElem
  · simp [input]
  · intro i hi hj
    rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    simp [cell,input,Service.scalar,demand,Fin.ext_iff,OrientedBox.opposite_encode,
      show zero = encode 0 from rfl,apply_ite encode]

end BlockFlow.Impl.Fair.TargetWords
