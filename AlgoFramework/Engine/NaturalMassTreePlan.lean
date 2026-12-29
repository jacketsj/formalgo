import Engine.NaturalMassTree
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-! Compile the complete-tree descent. Each loop iteration reads one
stored left-child total and updates two scalar words. The public height
bounds the work even for an invalid input or an idle draw. -/

namespace Engine.NaturalMassTree

def selectPlan : Algorithm select :=
  let descendPlan := (Algorithm.iterateWith move).first (Nat × Bool)
  let init := descendPlan.prepare (fun x : Input =>
    let u := ticket x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
    ((x.1,x.2.2.1,(1,u)),(x.2.1,decide (u ≤ read x.2.2.1 1))))
  (init.map (fun z => if z.2.2 then z.1.1-z.2.1 else z.2.1)).congr (by
    intro x
    simp only [select,descend,decide_eq_true_eq])

def selectWork (x : Input) : Nat := 2 * x.1 + 6

theorem selectPlan_cost_le (x : Input) : selectPlan.cost x ≤ selectWork x := by
  change 1 + (2 * x.1 + 4) + 1 ≤ _
  unfold selectWork
  omega

theorem selectSolves : selectPlan.kernel.Solves (fun x y => y = select x) selectWork :=
  selectPlan.correct.bound selectPlan_cost_le

build_word selectCompiled from selectSolves

end Engine.NaturalMassTree
