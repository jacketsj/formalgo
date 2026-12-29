import Engine.FixedGridEquationBracket

/-!
# Branch-based finite equation test

The value and bisection rule are unchanged. Keep the computed signed
parts in their scalar slots before explicitly branching on their
natural comparison. This avoids introducing a decidable eliminator
as a scalar value during a surrounding sparse-state compilation.
-/

namespace Engine.FixedGrid.Equation
open GridBracket

def testPlanStaged : Algorithm (fun z : SearchInput × Nat => accept z.1 z.2) :=
  let plan := evalPlan.prepare (fun z : SearchInput × Nat => trialInput z.1 z.2)
  let compare := (Algorithm.branch (fun p : Parts => p.2 ≤ p.1)
    (Algorithm.act (fun _ => true)) (Algorithm.act (fun _ => false))).congr
      (fun p => by unfold FixedGrid.le; simp only [Nat.zero_add]; split <;> simp_all)
  plan.thenDo compare

theorem testPlanStaged_cost_le (z : SearchInput × Nat) :
    testPlanStaged.cost z ≤ fee z.1+1 := by
  have h := testPlan_cost_le z
  change 1+evalPlan.cost (trialInput z.1 z.2)+1 ≤ fee z.1 at h
  change 1+evalPlan.cost (trialInput z.1 z.2)+2 ≤ _
  omega

def solvePlanStaged : Algorithm solve :=
  ((searchPlan accept span depth (fun x => fee x+1) testPlanStaged testPlanStaged_cost_le).first SearchInput)
    |>.prepare (fun x => (x,x)) |>.map (fun z => trial z.2 z.1)

theorem solvePlanStaged_cost (x : SearchInput) :
    solvePlanStaged.cost x = (depth x+1)*(fee x+7)+7 := by
  change 1+((depth x+1)*(fee x+1+6)+5)+1 = _
  rw [show fee x+1+6=fee x+7 by omega]
  omega

theorem solvePlanStaged_cost_le (x : SearchInput) :
    solvePlanStaged.cost x ≤ solvePlan.cost x+(depth x+1) := by
  rw [solvePlan_cost,solvePlanStaged_cost,show fee x+7=fee x+6+1 by omega,Nat.mul_add]
  omega

def autoPlanStaged : Algorithm autoSolve := bracketPlan.thenDo solvePlanStaged

theorem autoPlanStaged_cost_le (x : BracketInput) :
    autoPlanStaged.cost x ≤ 2*autoPlan.cost x := by
  have h := solvePlanStaged_cost_le (bracket x)
  rw [solvePlan_cost] at h
  have hfee := bracket_fee_le x
  have hm := Nat.mul_le_mul_left (bis x+1) (Nat.add_le_add_right hfee 6)
  have hd : depth (bracket x) = bis x := rfl
  rw [hd] at h
  rw [show 4*(bracketWordBound x).log2+17+6=
    4*(bracketWordBound x).log2+23 by omega] at hm
  change bracketPlan.cost x+solvePlanStaged.cost (bracket x) ≤ _
  rw [bracketPlan_cost,autoPlan_cost]
  have hpos : bis x+1 ≤ (bis x+1)*(4*(bracketWordBound x).log2+23) :=
    Nat.le_mul_of_pos_right _ (by omega)
  unfold autoWork
  omega

end Engine.FixedGrid.Equation
