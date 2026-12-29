import Engine.FixedGridDot
import Engine.Captured
import Engine.AccessPlan
import MachineKit.FunctionPlans
import MachineKit.WordDispatch

/-! The sparse paired reduction uses a captured grid parameter and two
exact integer accumulators. The signed numerator parts are normalized
only on output. A read-only indexed view can be substituted for the
explicit row list, without materializing its contents. -/

namespace Engine.FixedGrid.Dot

def plan : Algorithm (fun x : Input => totals x.1 x.2) :=
  let scan := (Algorithm.foldWith step).prepare (fun x : Input => (x.2,x.1,((0,0),0)))
  scan.map (fun a => (normalize a.1,a.2))

@[simp] theorem plan_cost (x : Input) : plan.cost x = x.2.length + 4 := by
  change 1 + (x.2.length + 1 + 1) + 1 = _
  omega

theorem solves : plan.kernel.Solves (fun x y => y = totals x.1 x.2)
    (fun x => x.2.length + 4) := by simpa only [← plan_cost] using plan.correct

build_word compiled from solves

/-- The same reduction over a shared read-only row view. Only the actual
index accesses and accumulator updates are performed. -/
def viewPlan {X : Type} (v : IndexView X Row) (S : X → Nat) :
    Algorithm (fun x => totals (S x) (v.items x)) :=
  let scan := (v.foldWith (fun x => step (S x))).prepare (fun x => (x,((0,0),0)))
  scan.map (fun a => (normalize a.1,a.2))

@[simp] theorem viewPlan_cost {X : Type} (v : IndexView X Row) (S : X → Nat) (x : X) :
    (viewPlan v S).cost x = 2 * v.length x + 7 := by
  change 1 + (v.foldWith (fun x => step (S x))).cost (x,((0,0),0)) + 1 = _
  rw [IndexView.foldWith_cost]
  change 1 + (2 * v.length x + 5) + 1 = _
  omega

end Engine.FixedGrid.Dot
