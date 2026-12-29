import Engine.RationalBalanceWord

/-! A loop cancels at the second endpoint. The retained flow
survives the subtraction, including a negative half unit. -/

namespace BalanceTest
open Engine.RationalWords Engine.RationalWords.Balance

#machine_check compiled

def sample : Saved :=
  ((64,2,2,1,[(0,0),(0,1)],[((3,0),1),((1,0),2)],[]),64,[zero,zero])

example : output sample = (sample.1,1,[((1,0),2),((0,1),2)]) := rfl

example : output ((1,0,0,1,[],[],[]),1,[]) = ((1,0,0,1,[],[],[]),1,[]) := rfl

end BalanceTest
