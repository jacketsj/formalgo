import BlockFlow.Impl.Fair.WeightStep

/-!
# A round price determined by the static layouts

Both membership traversals visit exactly the segments specified by
their own headers. No live rational value enters either traversal
count, even on inconsistent source arrays.
-/

namespace BlockFlow.Impl.Fair.WeightLoop
open Engine Engine.RationalWords

def responseShape (s : Static) : ResponseWords.Input :=
  (((cap s,0,rowCount s,[]),s.1.2),s.1.1)

def updateShape (s : Static) : UpdateWords.Input :=
  ((cap s,([],s.2.1.1.1),s.2.1.1.2),s.2.1.2,[])

def sumPrice (s : Static) := s.1.1.1.length * (Guard.work (cap s,0,zero,zero)+4)+3

def copyPrice (s : Static) := 1 + ClonePlan.work s + 1 +
  (rowCount s + 1 + (2*rowCount s+3) + (rowCount s + 1 + (2*rowCount s+3)) + 1) + 1

def fee (s : Static) := copyPrice s + ResponseWords.work (responseShape s) +
  (1 + sumPrice s + 1) + (UpdateWords.work (updateShape s) + 1)

theorem request_cost (x : State) : requestPlan.cost x = copyPrice x.1.2.1 := rfl

theorem reply_cost (x : State) :
    ResponseWords.work (request x).1 = ResponseWords.work (responseShape x.1.2.1) := rfl

theorem combine_cost (x : State) :
    combinePlan.cost (reply (request x)) = 1 + sumPrice x.1.2.1 + 1 := rfl

theorem advance_cost (x : State) :
    advancePlan.cost (combine (reply (request x))) =
      UpdateWords.work (updateShape x.1.2.1) + 1 := rfl

-- Sketch: Expose the four component charges before bounding the
-- response pass. All remaining components have exact prices.
theorem step_cost (x : State) : stepPlan.cost x ≤ fee x.1.2.1 := by
  change requestPlan.cost x + ResponseWords.plan.cost (request x).1 +
    combinePlan.cost (reply (request x)) + advancePlan.cost (combine (reply (request x))) ≤ _
  rw [request_cost,combine_cost,advance_cost,fee,← reply_cost]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
    (ResponseWords.plan_cost _)) le_rfl) le_rfl

theorem solves : stepPlan.kernel.Solves (fun x y => y = step x) (fun x => fee x.1.2.1) :=
  stepPlan.correct.bound step_cost

end BlockFlow.Impl.Fair.WeightLoop
