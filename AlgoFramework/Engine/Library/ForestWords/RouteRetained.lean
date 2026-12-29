import Engine.Library.ForestWords.Route

/-! Retain the original endpoint array through the exact
postorder routing scan. The live residual and correction state
is passed once, and the immutable graph environment is returned
with the completed edge numerator array. -/

namespace Engine.Library.ForestWords.Route
open Engine Engine.FixedGrid MachineKit.Control

private theorem fold_get (is : List ℕ) (f : State → ℕ → State) (s : State) :
    (List.range is.length).foldl (fun t i => f t (Coordinates.read is i)) s=is.foldl f s := by
  have he : (List.range is.length).map (Coordinates.read is)=is := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [Coordinates.read,List.getElem?_eq_getElem hj]
  calc
    _ = ((List.range is.length).map (Coordinates.read is)).foldl f s := by
      rw [List.foldl_map]
    _ = _ := by rw [he]

def retainedFoldPlan : Algorithm (fun z : (List ℕ × Env) × State =>
    (z.1.2.1,z.1.1.foldl (step z.1.2) z.2)) :=
  ((Algorithm.rangeCalls (fun p : List ℕ × Env => p.1.length)
    (fun p s i => step p.2 s (Coordinates.read p.1 i)) visitPlan).map
      (fun z => (z.1.2.1,z.2))).congr (fun z => by congr 1; exact fold_get z.1.1 (step z.1.2) z.2)

-- Sketch: Returning the retained graph endpoint frame costs
-- the same amount as projecting only the terminal state.
theorem retainedFoldPlan_cost (z : (List ℕ × Env) × State) : retainedFoldPlan.cost z≤4*z.1.1.length+4 := by
  change foldPlan.cost z≤_
  exact foldPlan_cost z

def retainedPlan : Algorithm (fun x : Input => (x.2.1.1,output x)) :=
  (startPlan.thenDo retainedFoldPlan).map (fun z => (z.1,z.2.2))

-- Sketch: This variant only changes the final fixed projection.
theorem retainedPlan_cost (x : Input) : retainedPlan.cost x≤work x := by
  change plan.cost x≤_
  exact plan_cost x

theorem retainedSolves : retainedPlan.kernel.Solves (fun x y => y=(x.2.1.1,output x)) work :=
  retainedPlan.correct.bound retainedPlan_cost

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
build_word retainedCompiled from retainedSolves

end Engine.Library.ForestWords.Route
