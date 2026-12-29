import Engine.NaturalMassTreeLoad
import Engine.NaturalMassTreePlan

/-! The allocated heap is initialized from the padded source weights,
then a point write changes the exact ancestor totals and the selector's
boundary. These are the actual compiled word programs. -/
namespace NaturalMassTreeUpdateTest
open Engine.NaturalMassTree

#machine_check replaceCompiled
#machine_check loadCompiled

private def t : List Nat := [0,5,3,2,0,3,2,0]
example : load (2,4,[0,3,2]) = t := by decide
example : replace (2,4,t,1,4) = [0,6,4,2,0,4,2,0] := by decide
example : replace (2,4,t,1,0) = [0,2,0,2,0,0,2,0] := by decide
example : select (2,4,replace (2,4,t,1,4),8,8,3) = 1 := by decide
example : select (2,4,replace (2,4,t,1,0),8,8,0) = 2 := by decide
example : load (0,1,[])=[0,0] := by decide

end NaturalMassTreeUpdateTest
