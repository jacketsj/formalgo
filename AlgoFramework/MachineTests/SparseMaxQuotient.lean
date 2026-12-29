import Engine.RationalSparseMaxQuotientWord
import Engine.RationalSparseMaxQuotientCost

/-! Repeated left entries, an empty right row and a jointly empty row. -/

namespace SparseMaxQuotientTest
open Engine.RationalWords Engine.RationalWords.SparseMaxQuotient

#machine_check compiled

def sample : Input :=
  (((64,([((0,1),1)],[0,0]),3,[(0,2),(2,0),(2,0)]),
    (64,([((3,0),1)],[0]),3,[(0,0),(0,1),(1,0)])),((1,0),3))

example : (output sample).2 = sample.1 := retained sample

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
-- The first two rows select opposite operands of the maximum.
example : (output sample).1 = (1,[((1,0),6),((1,0),9),zero]) := by decide

end SparseMaxQuotientTest
