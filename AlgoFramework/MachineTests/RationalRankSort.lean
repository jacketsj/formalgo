import Engine.RationalRankSortWord

/-! Stable signed order with equal halves, zero and negative inputs. -/

namespace RationalOrderTest
open Engine.RationalWords.Rank.Sort

#machine_check compiled

example : output ([((1,0),2),((0,1),2),((1,0),3),((1,0),2),((0,0),1)],4) =
    [1,4,2,0,3] := by decide
example : output ([],0) = [] := by decide

end RationalOrderTest
