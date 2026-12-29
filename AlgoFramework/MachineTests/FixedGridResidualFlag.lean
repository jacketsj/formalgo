import Engine.FixedGridResidualFlagWord

/-! Exercise the same nonzero accepted state and denominator/stopping
boundaries with the natural flag used by the retry loop. -/

namespace FixedGridResidualFlagTest
open Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Residual

#machine_check checkFlagCompiled

private def s : Static :=
  ([(0,0,1,(0,500),(1000,0))],[(0,(1000,0))],[((0,2000),1000)])
private def p : Params := (1000,(1000,0),8,10000,(1000,0),8,2,2,8)
private def t : Storage.Dynamic :=
  ([(1000,0)],[((1000,0),((1000000,0),2000000))],2000)

example : checkFlag (s,p,t,2001,2000000,0)=1 := by rfl
example : checkFlag (s,p,t,2000,2000000,0)=0 := by rfl
example : checkFlag (s,p,t,2001,2000001,0)=0 := by rfl
example : checkFlag ((s.1,s.2.1,[((0,1999),1000)]),p,t,2001,2000000,999)=0 := by rfl
example : checkFlag ((s.1,s.2.1,[((0,1999),1000)]),p,t,2001,2000000,1000)=1 := by rfl

end FixedGridResidualFlagTest
