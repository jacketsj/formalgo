import Engine.NaturalMassTreePlan

/-! A padded complete tree with an initial zero, a repeated prefix and
an idle interval. Test both equality branches at their integer tickets. -/

namespace NaturalMassTreeTest
open Engine.NaturalMassTree

#machine_check selectCompiled

-- Weights [0,3,2,0], heap indices one through seven.
private def t : List Nat := [0,5,3,2,0,3,2,0]
private def query (x : Nat) : Input := (2,4,t,8,8,x)

example : select (query 0) = 1 := by decide
example : select (query 2) = 1 := by decide
example : select (query 3) = 2 := by decide
example : select (query 4) = 2 := by decide
example : select (query 5) = 4 := by decide
example : select (query 7) = 4 := by decide

-- Nonintegral ticket: (1+1)*5/4 = 2.5, rounded up to three.
example : select (2,4,t,5,4,1) = 1 := by decide

end NaturalMassTreeTest
