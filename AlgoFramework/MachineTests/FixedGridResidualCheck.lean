import Engine.FixedGridResidualCheckWord

/-! A nonzero iterate has both signed residuals exactly zero on the
working grid. Check the boundary of the denominator, stopping norm and
residual comparisons independently. -/
namespace FixedGridResidualCheckTest
open Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Residual

#machine_check checkCompiled

private def s : Static :=
  ([(0,0,1,(0,500),(1000,0))],[(0,(1000,0))],[((0,2000),1000)])

private def p : Params := (1000,(1000,0),8,10000,(1000,0),8,2,2,8)

private def t : Storage.Dynamic :=
  ([(1000,0)],[((1000,0),((1000000,0),2000000))],2000)

example : check (s,p,t,2001,2000000,0)=true := by rfl
example : check (s,p,t,2000,2000000,0)=false := by rfl
example : check (s,p,t,2001,2000001,0)=false := by rfl
example : check ((s.1,s.2.1,[((0,1999),1000)]),p,t,2001,2000000,999)=false := by rfl
example : check ((s.1,s.2.1,[((0,1999),1000)]),p,t,2001,2000000,1000)=true := by rfl

end FixedGridResidualCheckTest
