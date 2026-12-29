import Engine.FixedGridStorageWord
import Engine.FixedGridScatterWord

/-! Checked word-level regressions for the retained finite state.
Gathering addresses one non-prefix row in the original support order.
Scatter writes a repeated price key and updates the absolute norm.
Out-of-range and zero-length rows have total behavior. -/
namespace FixedGridStorageTest
open Engine.FixedGrid Engine.FixedGrid.Storage

#machine_check gatherCompiled
#machine_check scatterCompiled

private def s : Static :=
  ([(2,1,2,(0,5),(7,0)),(0,3,7,(0,0),(1,0))],
    [(0,(99,0)),(1,(0,3)),(0,(4,0))],
    [((0,8),20),((9,0),11)])

private def p : Params :=
  (1000,(1,0),512,10000,(2,0),200,6,7,8)

private def t : Storage.Dynamic :=
  ([(3,2),(0,5),(6,0)],
    [((0,7),((100,0),9)),((8,0),((0,12),13))],27)

example : NormValid t := by rfl

example : gather (s,p,t,0) =
    ([(1,(0,3),(8,0),(9,0),11,((0,12),13)),
      (0,(4,0),(0,7),(0,8),20,((100,0),9))],
      ((1000,(6,0),(0,5),(1,0)),512,10000,(7,0),(2,0),200,6,7,8)) := by
  rfl

example : (gather (s,p,t,1)).1 = [] := by rfl

private def out : BlockTransition.Output :=
  ((0,4),([(1,(0,2),((1,0),3),111,222),
    (1,(3,0),((0,6),4),123,234),(9,(50,0),((0,0),0),0,0)],777))

example : scatterBlock (2,out,t) =
    ([(3,2),(0,5),(0,4)],[((0,7),((100,0),9)),((3,0),((0,6),4))],20) := by
  rfl

example : NormValid (scatterBlock (2,out,t)) :=
  scatterBlock_norm _ (by rfl)

end FixedGridStorageTest
