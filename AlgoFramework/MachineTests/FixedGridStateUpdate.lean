import Engine.FixedGridStateUpdateWord

/-! A selected-column transaction updates the retained norm and both
leaves. A block transaction updates the primal leaf and the other
column, with one heap shared throughout. -/
namespace FixedGridStateUpdateTest
open Engine.FixedGrid Engine.FixedGrid.Storage

#machine_check applyPriceCompiled
#machine_check applyBlockCompiled

private def a : Shape := (2,1,3,8)
private def st : Mutable :=
  (([(2,0),(0,1)],[((3,0),((0,0),1)),((0,4),((0,0),2))],10),
    [0,15,10,5,3,7,5,0,1,2,3,4,5,0,0,0])

example : applyPrice a st (0,(0,2),((1,0),7),7,8) =
    (([(2,0),(0,1)],[((0,2),((1,0),7)),((0,4),((0,0),2))],9),
      [0,25,20,5,9,11,5,0,7,2,3,8,5,0,0,0]) := by rfl

example : applyBlock (a,1,0,((4,0),([(1,(1,0),((3,0),4),8,0)],10)),st) =
    (([(2,0),(4,0)],[((3,0),((0,0),1)),((1,0),((3,0),4))],10),
      [0,23,23,0,9,14,0,0,1,8,10,4,0,0,0,0]) := by rfl

end FixedGridStateUpdateTest
