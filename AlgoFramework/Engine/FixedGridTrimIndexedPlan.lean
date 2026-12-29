import Engine.FixedGridTrimIndexed
import Engine.GridBracketPlan

/-! A compositional plan for the indexed grid trim. The three nested
traversals are ordinary certified range loops with an explicit uniform
cost for each group. This allows a caller to sum group-local work without
having to evaluate any intermediate search bracket in the cost formula. -/

namespace Engine.FixedGridTrim.Indexed

open FixedGridFraction
variable {X : Type}

/-- A row term is one mathematical action over the indexed view. Native
word compilation checks its supported arithmetic and actual reads. -/
def sumPlan (S n : X → Nat) (read : X → Nat → Row) :
    Algorithm (fun z : X × Nat => sum (S z.1) z.2 (n z.1) (read z.1)) :=
  (Algorithm.rangeFoldWith (fun z : X × Nat => fun s i =>
    s + term (S z.1) z.2 (read z.1 i))).prepare (fun z : X × Nat => (n z.1,z,0))

/-- Retain only the load word while evaluating the indexed fraction sum. -/
def acceptPlan (S Z n : X → Nat) (read : X → Nat → Row) :
    Algorithm (fun z : X × Nat => accept (S z.1) (Z z.1) (n z.1) (read z.1) z.2) :=
  (((sumPlan S n read).first Nat).prepare (fun z => (z,Z z.1))).map
    (fun r => decide (2 * r.1 ≤ 5 * r.2))

theorem acceptPlan_cost (S Z n : X → Nat) (read : X → Nat → Row) (z : X × Nat) :
    (acceptPlan S Z n read).cost z ≤ 2 * n z.1 + 7 := by
  change 1 + (1 + (2 * n z.1 + 3 + 1)) + 1 ≤ _
  omega

/-- The group work is linear in the number of observations times the
number of bisection tests, including the test at zero. -/
def choosePlan (S Z nb n : X → Nat) (read : X → Nat → Row) :
    Algorithm (fun x => choose (S x) (Z x) (nb x) (n x) (read x)) :=
  GridBracket.searchPlan (fun x => accept (S x) (Z x) (n x) (read x))
    (fun x => upperIndex (S x) (n x) (Z x)) nb (fun x => 2 * n x + 7)
    (acceptPlan S Z n read) (acceptPlan_cost S Z n read)

@[simp] theorem choosePlan_cost (S Z nb n : X → Nat) (read : X → Nat → Row) (x : X) :
    (choosePlan S Z nb n read).cost x = (nb x + 1) * (2 * n x + 13) + 5 := by
  rfl

end Engine.FixedGridTrim.Indexed
