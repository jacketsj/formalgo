import Engine.NaturalMassTreeBatch

/-! An ordered sparse batch keeps one heap; repeated writes to the same
leaf and a zero-weight replacement are both covered. -/
namespace NaturalMassTreeBatchTest
open Engine.NaturalMassTree
#machine_check batchCompiled
private def t : List Nat := [0,5,3,2,0,3,2,0]
example : batch ([(1,4),(1,1),(2,0)],2,4,t) = [0,1,1,0,0,1,0,0] := by decide
example : batch ([],2,4,t) = t := by decide
end NaturalMassTreeBatchTest
