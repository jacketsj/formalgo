import Engine.RationalSegmentSumsWord
import Engine.RationalSegmentExact

/-! The second row is empty. The final row repeats a key.
A cap too small for the denominator must clear the result flag. -/

namespace SegmentSumTest
open Engine.RationalWords Engine.RationalWords.SegmentSums

#machine_check SegmentSums.compiled

def sample (c : Nat) : Env :=
  (c,([((1,0),2),((0,1),3)],[0,1,1,1]),3,[(0,2),(2,0),(2,2)])

example : (build (sample 8)).2 = [(1,((1,0),6)), (1,zero), (1,((0,2),3))] := rfl
example : ((build (sample 2)).2.headD (1,zero)).1 = 0 := rfl
example : (build (0,([],[]),0,[])).2 = [] := rfl

end SegmentSumTest
