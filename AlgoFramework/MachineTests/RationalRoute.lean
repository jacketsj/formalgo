import Engine.RationalRouteWord

/-! The same edge and potentials can yield a cut or a flow,
depending on the demand. Both runs preserve the edge flow. -/

namespace RationalRouteTest
open Engine.RationalWords Engine.RationalWords.Route

#machine_check compiled

def instanceFor (b : Column) : Input :=
  (([(0,1,((1,0),1),zero)],[zero,((1,0),1)]),4,4,1,[(0,1)],b,[])

example : output (instanceFor [zero,zero]) =
    ((0,(0,0),[1,1]),[((1,0),1)],[((1,0),1),((0,1),1)]) := rfl

example : output (instanceFor [((0,2),1),((2,0),1)]) =
    ((1,(0,0),[1,0]),[((1,0),1)],[((0,1),1),((1,0),1)]) := rfl

end RationalRouteTest
