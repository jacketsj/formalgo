import Engine.FixedGridEquationStaged
import Engine.GridBracketFlagPlan

/-!
# Finite equation search with natural comparison flags

The enclosing block controller now carries only natural words.
The same exact grid equation and bracket search are evaluated,
including equality of the signed numerator. -/

namespace Engine.FixedGrid.Equation
open GridBracket

def testFlagPlan : Algorithm (fun z : SearchInput × Nat => testFlag (accept z.1 z.2)) :=
  let plan := evalPlan.prepare (fun z : SearchInput × Nat => trialInput z.1 z.2)
  let compare : Algorithm (fun p : Parts => testFlag (FixedGrid.le (0,0) p)) :=
    (Algorithm.branch (fun p : Parts => p.2 ≤ p.1)
      (Algorithm.act (fun _ => 1)) (Algorithm.act (fun _ => 0))).congr
        (fun p => by unfold testFlag FixedGrid.le; simp only [Nat.zero_add]; split <;> simp_all)
  plan.thenDo compare

theorem testFlagPlan_cost_le (z : SearchInput × Nat) : testFlagPlan.cost z ≤ fee z.1+1 := by
  exact testPlanStaged_cost_le z

def solveFlagPlan : Algorithm solve :=
  ((searchFlagPlan accept span depth (fun x => fee x+1) testFlagPlan testFlagPlan_cost_le).first SearchInput)
    |>.prepare (fun x => (x,x)) |>.map (fun z => trial z.2 z.1)

def autoFlagPlan : Algorithm autoSolve := bracketPlan.thenDo solveFlagPlan

theorem autoFlagPlan_cost_le (x : BracketInput) :
    autoFlagPlan.cost x ≤ 2*autoPlan.cost x := by
  exact autoPlanStaged_cost_le x

end Engine.FixedGrid.Equation
