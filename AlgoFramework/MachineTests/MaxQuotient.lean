import Engine.RationalMaxQuotientWord
import Engine.RationalMaxQuotientExact

/-! Negative left column, positive right maximum and a zero denominator. -/

namespace MaxQuotientTest
open Engine.RationalWords Engine.RationalWords.MaxQuotient

#machine_check compiled

def sample : Input :=
  (64,((1,0),3),3,[(1,((0,2),1)),(1,zero),(1,zero)],
    [(1,((1,0),1)),(1,((3,0),1)),(1,zero)])

example : output sample = (1,[((1,0),6),((1,0),9),zero]) := by decide

end MaxQuotientTest
