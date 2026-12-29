import AlgoFramework
import Applications.PortableMethod

/-! A loop supplies both multiplications of a previously proved expression.
The input of the second multiplication depends on the first answer.
The combined bound keeps both input-dependent prices. -/
namespace NestedCalls
open Engine PortableMethod
variable {V : Type} [Mul V] [Add V]
    {mul : Dynamics (V × V) V} {fee : V × V → V × V → Nat} {price : V × V → Nat}

def work (price : V × V → Nat) (x : V × V) :=
  price x + price (x.1 * x.2 + x.1,x.2)

theorem budget (price : V × V → Nat) (x : V × V) :
    (eval x).Within price (work price x) := by
  intro a b
  change price x + (price (a.val + x.1,x.2) + 0) ≤ _
  rw [a.property]
  exact le_rfl

theorem composed (correctMul : mul.Correct (fun x y => y = x.1 * x.2))
    (cost : mul.Bounded fee price) (x : V × V) :
    Records ((eval x).interpret (fun q => (correctMul.counted cost q).certify))
      (fun y w => y = (x.1 * x.2 + x.1) * x.2 + x.1 ∧ w.toAdd ≤ work price x) :=
  (correct x).counted (budget price x) fun q => (correctMul.counted cost q).certified_bill

end NestedCalls
