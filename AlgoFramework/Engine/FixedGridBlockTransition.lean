import Engine.FixedGridBlockSolve
import Engine.FixedGridUpdates
import Engine.MapCalls

/-! The complete selected-block arithmetic transition. The same
supported row records provide cached observations for the scalar root
and the subsequent corrections. The internally computed rate is
retained alongside the root and fed directly to the price updates;
no evaluated scalar parameter or root is supplied by the caller. -/

namespace Engine.FixedGrid.BlockTransition
open Price

/-- Header, price inverse cap, numerator cap, B and h, root power cap,
up/down exponents and bisection count. -/
abbrev Controls := Header × Nat × Nat × Parts × Parts × Nat × Nat × Nat × Nat
abbrev Input := List Updates.Row × Controls
abbrev Output := Parts × Updates.BlockOutput

/-- Project exactly the coefficient, current price, offset and cache;
the index and column coefficient sum are needed only by the writes. -/
def observedRow (r : Updates.Row) : BlockData.Row :=
  (r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.2)

def solverInputWith (a : Controls) (rows : List BlockData.Row) : BlockSolve.Input :=
  ((rows,a.1,a.2.1,a.2.2.1),a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1,
    a.2.2.2.2.2.2.1,a.2.2.2.2.2.2.2.1,a.2.2.2.2.2.2.2.2)

def solverInput (x : Input) : BlockSolve.Input := solverInputWith x.2 (x.1.map observedRow)

def rootRate (z : Equation.BracketInput) : Parts := z.2.1.2.2.1

def solveRate (x : BlockSolve.Input) : Parts × Parts :=
  let a := BlockSolve.rootInput x
  (Equation.autoSolve a,rootRate a)

def solveRatePlan : Algorithm solveRate :=
  (BlockSolve.rootInputPlan.map (fun z => (z,rootRate z))).thenDo (Equation.autoPlan.first Parts)

theorem solveRatePlan_cost (x : BlockSolve.Input) : solveRatePlan.cost x = BlockSolve.work x + 1 := by
  change BlockSolve.rootInputPlan.cost x + 1 + Equation.autoPlan.cost (BlockSolve.rootInput x) = _
  rw [← BlockSolve.plan_cost x]
  change _ = BlockSolve.rootInputPlan.cost x + Equation.autoPlan.cost (BlockSolve.rootInput x) + 1
  omega

def solverInputPlan : Algorithm solverInput :=
  (((Algorithm.mapItems observedRow (Algorithm.act observedRow)).first Controls).prepare
    (fun x : Input => x)).map (fun z => solverInputWith z.2 z.1)

theorem solverInputPlan_cost_le (x : Input) : solverInputPlan.cost x ≤ 2*x.1.length+5 := by
  change 1 + ((x.1.map (fun _ => 1+1)).sum+3)+1 ≤ _
  rw [List.map_const',List.sum_replicate,nsmul_eq_mul,Nat.cast_id]
  omega

def updateHeader (a : Controls) (z : Parts × Parts) : Updates.Common :=
  (a.1.1,a.2.1,a.2.2.1,a.1.2.1,z.1,z.2,a.1.2.2.1)

def transition (x : Input) : Output :=
  let z := solveRate (solverInput x)
  (z.1,Updates.blockUpdate (x.1,updateHeader x.2 z))

def plan : Algorithm transition :=
  let first := solverInputPlan.thenDo solveRatePlan
  let init := ((first.first Input).prepare (fun x : Input => (x,x))).map
    (fun z => ((z.2.1,updateHeader z.2.2 z.1),z.1.1))
  (init.thenDo (Updates.blockPlan.first Parts)).map Prod.swap

/-- Work from the projected row input, plus the subsequent sparse
write calculations. The public caps bound every correction. -/
def work (x : Input) : Nat :=
  let a := x.2
  let S := a.1.1
  let pc := a.2.1
  let nc := a.2.2.1
  let cap := a.2.2.2.2.2.1
  let bis := a.2.2.2.2.2.2.2.2
  let fee := 4*(2*nc+S).log2 + 2*(pc.log2+1) + 22
  2*x.1.length+5 +
    (x.1.length*fee + hWork S a.1.2.1 + 11 + 4*(cap.log2+1)+9 +
      (bis+1)*(4*(2*S*S*cap+S*cap+S).log2+23)+7) + 1 +
    x.1.length*fee + 4 + 3

theorem plan_cost_le (x : Input) : plan.cost x ≤ work x := by
  let z := solveRate (solverInput x)
  have h₁ := solverInputPlan_cost_le x
  have h₂ := solveRatePlan_cost (solverInput x)
  have h₃ := Updates.blockPlan_cost_le (x.1,updateHeader x.2 z)
  change 1 + (solverInputPlan.cost x + solveRatePlan.cost (solverInput x)) + 1 +
    Updates.blockPlan.cost (x.1,updateHeader x.2 z) + 1 ≤ _
  rw [h₂]
  have he : work x = 2*x.1.length+5 + BlockSolve.work (solverInput x) + 1 +
      Updates.blockWork (x.1,updateHeader x.2 z) + 3 := by
    unfold work BlockSolve.work BlockData.responseWork BlockData.fee BlockData.baseHeader
      BlockData.numeratorCap BlockData.priceCap BlockSolve.rootArgs solverInput solverInputWith
      Updates.blockWork Updates.rowWork updateHeader
    have hfee (u v : Nat) : u+v+19+3=u+v+22 := by omega
    simp only [List.length_map,BlockData.baseHeader,hfee]
    omega
  rw [he]
  omega

theorem solves : plan.kernel.Solves (fun x y => y = transition x) work :=
  plan.correct.bound plan_cost_le

end Engine.FixedGrid.BlockTransition
