import Engine.FixedGridTrimBatchWord

/-! Runtime variable group counts and shared row storage. The machine
theorem includes the approximation contract for each group and charges
the aggregate member visits at their individual bisection counts. -/
namespace FixedGridTrimBatchTest
open Engine.FixedGridTrim.Batch

#machine_check compiled

-- The groups read distinct positions of a shared table, in a different
-- order from the table. The last group is empty.
def sample : Input := (16,8,[16,16,16,16],[(64,16),(5,2),(32,16)],([1,2,3,3],[2,0,1]))

example : choose sample = [0,3,0,0] := by decide
example : visits sample = 3 := rfl
example : choose (16,8,[],[],([],[])) = [] := rfl

end FixedGridTrimBatchTest
