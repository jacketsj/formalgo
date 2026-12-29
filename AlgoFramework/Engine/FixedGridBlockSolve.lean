import Engine.FixedGridBlockData
import Engine.FixedGridEquationBracket

/-! Compose the finite sparse block observations, exact constant term,
and computed-bracket scalar root in one word kernel. The arithmetic
inputs are the current row values and maintained column totals, the
barrier coefficients, and public numerical caps. No evaluated right
side, rate or bracket is supplied by the caller. -/

namespace Engine.FixedGrid.BlockSolve

/-- Sparse response-data input, barrier B and h, root power cap,
up/down exponents and bisection depth. -/
abbrev Input := BlockData.Input × Parts × Parts × Nat × Nat × Nat × Nat
abbrev RootArgs := Nat × Parts × Parts × Parts × Nat × Nat × Nat × Nat

def rootArgs (x : Input) : RootArgs :=
  ((BlockData.baseHeader x.1).1,(BlockData.baseHeader x.1).2.2.1,
    x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2)

def rootInputWith (a : RootArgs) (z : Parts × Parts) : Equation.BracketInput :=
  (a.1,(add a.2.1 a.2.2.1,a.2.2.1,z.1,a.2.2.2.1,z.2),
    a.2.2.2.2.1,a.2.2.2.2.2.1,a.2.2.2.2.2.2.1,a.2.2.2.2.2.2.2)

def rootInput (x : Input) : Equation.BracketInput :=
  rootInputWith (rootArgs x) (BlockData.responseData x.1)

def solve (x : Input) : Parts := Equation.autoSolve (rootInput x)

def rootInputPlan : Algorithm rootInput :=
  ((BlockData.responsePlan.first RootArgs).prepare (fun x : Input => (x.1,rootArgs x))).map
    (fun z => rootInputWith z.2 z.1)

@[simp] theorem rootInputPlan_cost (x : Input) :
    rootInputPlan.cost x = BlockData.responseWork x.1 + 2 := by
  change 1 + BlockData.responsePlan.cost x.1 + 1 = _
  rw [BlockData.responsePlan_cost]
  omega

def plan : Algorithm solve := rootInputPlan.thenDo Equation.autoPlan

/-- The root work only depends on the supplied public parameters, not
the computed scalar coefficients. -/
def work (x : Input) : Nat :=
  let a := rootArgs x
  let S := a.1
  let cap := a.2.2.2.2.1
  let bis := a.2.2.2.2.2.2.2
  BlockData.responseWork x.1 + 2 + 4 * (cap.log2 + 1) + 9 +
    (bis + 1) * (4 * (2 * S * S * cap + S * cap + S).log2 + 23) + 7

theorem plan_cost (x : Input) : plan.cost x = work x := by
  change rootInputPlan.cost x + Equation.autoPlan.cost (rootInput x) = _
  rw [rootInputPlan_cost,Equation.autoPlan_cost]
  unfold work Equation.autoWork Equation.bracketWordBound Equation.powerCap Equation.bis rootInput rootInputWith
  simp only
  omega

theorem solves : plan.kernel.Solves (fun x y => y = solve x) work :=
  plan.correct.bound (fun x => (plan_cost x).le)

set_option maxHeartbeats 7000000 in
-- Expand the sparse predictor loop and the robust scalar bisection in one program.
build_word compiled from solves

end Engine.FixedGrid.BlockSolve
