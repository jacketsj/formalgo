import Engine.RationalOrientedBoxWord

/-! Check the edge optimizer on unequal potentials, a tied loop,
a zero reverse capacity, and the empty graph. -/

namespace OrientedBoxTest
open Engine.RationalWords OrientedBox

#machine_check OrientedBox.compiled

example : output ([],[]) = [] := rfl

example : output ([(0,1,((2,0),3),((1,0),2)), (1,0,zero,((2,0),5)),
    (0,0,((1,0),3),zero)], [((0,1),3),((1,0),5)]) =
    [((2,0),3), ((0,2),5), zero] := rfl

end OrientedBoxTest
