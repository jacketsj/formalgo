import Engine.Library.ForestWords.Plan

/-! Retain the original endpoint arrays and immutable incidence
table through physical DFS when a subsequent routing or Euler
pass needs them. The loop carries the graph once and returns it
from its retained environment with the parent and order arrays. -/

namespace Engine.Library.ForestWords
open Engine MachineKit.Control

private theorem fold_iterate {A : Type} (f : A → A) (n : ℕ) (a : A) :
    (List.range n).foldl (fun s _ => f s) a=f^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      Function.iterate_succ_apply',ih]

/-- The actual traversal returns its immutable graph alongside
the final mutable tables. -/
def retainedIterationPlan : Algorithm (fun z : Input × State =>
    (z.1,(advance z.1)^[ticks z.1] z.2)) :=
  (((Algorithm.rangeCalls Prod.fst (fun p s _ => advance p.2 s) tickPlan).prepare
    (fun z : Input × State => ((ticks z.1,z.1),z.2))).map (fun q => (q.1.2,q.2))).congr
      (fun z => by congr 1; exact fold_iterate (advance z.1) (ticks z.1) z.2)

-- Sketch: The retained projection costs precisely the same
-- unit framing as selecting only the terminal state.
theorem retainedIterationPlan_cost (z : Input × State) :
    retainedIterationPlan.cost z≤4*ticks z.1+5 := by
  change iterationPlan.cost z≤_
  exact iterationPlan_cost z

/-- Complete retained physical traversal, preserving the
original graph exactly once for its next consumer. -/
def retainedPlan : Algorithm (fun x : Input => (x,output x)) :=
  (startPlan.thenDo retainedIterationPlan).map (fun z => (z.1,(parents z.2,(done z.2).2)))

-- Sketch: The final projection has the same local cost as in
-- the plain traversal, with the original environment retained.
theorem retainedPlan_cost (x : Input) : retainedPlan.cost x≤work x := by
  change plan.cost x≤_
  exact plan_cost x

/-- Complete graph preparation and retained forest arrays. -/
def retainedGraphPlan : Algorithm (fun x : GraphInput => (x,graphOutput x)) :=
  (preparePlan.thenDo retainedPlan).map (fun z => (z.1.1,z.2))

-- Sketch: One final frame discards the temporary incidence
-- table while retaining endpoints and parent/order arrays.
theorem retainedGraphPlan_cost (x : GraphInput) : retainedGraphPlan.cost x≤graphWork x+1 := by
  change graphPlan.cost x+1≤_
  exact Nat.add_le_add_right (graphPlan_cost x) 1

theorem retainedSolves : retainedGraphPlan.kernel.Solves
    (fun x y => y=(x,graphOutput x)) (fun x => graphWork x+1) :=
  retainedGraphPlan.correct.bound retainedGraphPlan_cost

instance : Growth (fun x : GraphInput => graphWork x+1) := by infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
build_word retainedCompiled from retainedSolves

end Engine.Library.ForestWords
