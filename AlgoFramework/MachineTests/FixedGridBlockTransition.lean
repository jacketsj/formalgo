import Engine.FixedGridBlockTransitionWord

/-! The fully composed word program computes the nested scalar data and
root and then the finite correction/cache/leaf writes. The test makes
a nonzero primal update with the same internally evaluated rate. -/
namespace FixedGridBlockTransitionTest
open Engine.FixedGrid Engine.FixedGrid.BlockTransition

#machine_check compiled

private def row : Updates.Row := (7,(1000,0),(1000,0),(0,0),1000,((1000000,0),2000000))
private def input : Input := ([row],(1000,(0,0),(0,0),(1000,0)),8,1000,
  (1000,0),(1000,0),4,2,2,16)
private def scalarInput : Equation.BracketInput :=
  (1000,((1000,0),(1000,0),(600000,0),(1000,0),(1,0)),4,2,2,16)

private theorem rootInput_eq : BlockSolve.rootInput (solverInput input) = scalarInput := by
  have he : BlockData.responseData (solverInput input).1 = ((600000,0),(1,0)) := by decide
  change BlockSolve.rootInputWith (BlockSolve.rootArgs (solverInput input))
    (BlockData.responseData (solverInput input).1) = scalarInput
  rw [he]
  rfl

set_option maxRecDepth 8192 in
-- A nested prediction, internally computed rate and exact priced writes.
example : transition input = ((1,0),
    ([(7,(1000,0),((1001000,0),2001000),800200000,400000000)],200200000)) := by
  unfold transition solveRate
  rw [rootInput_eq]
  have h : Equation.autoSolve scalarInput = (1,0) := by decide
  dsimp only
  rw [h]
  rfl

end FixedGridBlockTransitionTest
