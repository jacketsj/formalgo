import Engine.IndexedController
import Engine.FixedGridFlatController
import Engine.FixedGridResidualFlagPlan
import Engine.FixedGridAttemptBudget

/-!
# Retaining the environment through the counted trial loop

The finite state and immutable arrays are both needed by the check.
Return them from the same traversal, then project out the tables and
the dynamic buffer for a single residual scan.
-/

namespace Engine.FixedGrid.Storage.Attempt

open Engine.FixedGrid.Residual Engine.WordMetric MachineKit.Control

def retainedAnswer (z : FlatLoopState) : TrialEnv × Mutable := (z.1.1.2.2, z.1.2)

def retainedPlan : Algorithm (fun x : FlatTrialInput => (x.1.2, flatTrial x)) :=
  IndexedController.plan flatFrame (fun e => e.1) flatStep flatIterationPlan.cost
    (fun y => (y.1.2.2, y.2))

-- Sketch: The loop uses the existing certified expansion and
-- state invariant. Only the final projection is changed.
theorem retained_kernel : retainedPlan.kernel =
    invariantController flatLoopStart flatLoopActive flatLoopBody retainedAnswer := rfl

theorem retained_cost (x : FlatTrialInput) :
    retainedPlan.cost x ≤ flatTrialPlan.cost x + x.1.1.length / 2 := by
  have h := IndexedController.work_le_range flatFrame (fun e => e.1)
    flatStep flatIterationPlan.cost flatTickPlan (fun _ => le_rfl) x
  apply h.trans
  let t := (Algorithm.rangeCalls (fun e : FlatEnv => e.1) flatStep flatTickPlan).cost (flatFrame x)
  change t + x.1.1.length / 2 ≤ 1 + (t + 1) + x.1.1.length / 2
  omega

def retainedReady : Algorithm ready :=
  let setup := (Begin.plan.first (List Nat)).map tape
  ((setup.thenDo retainedPlan).first CheckControls).map
    (fun y => (y.1.1.1, y.1.1.2.1, y.1.2.1, y.2))

def flagResult (x : Input) : Dynamic × Nat :=
  ((ready x).2.2.1, checkFlag (ready x))

def flagPlan : Algorithm flagResult :=
  (retainedReady.thenDo keepFlagPlan).map (fun y => (y.1.2.2.1, y.2))

-- Sketch: Use the same coordinate bounds as the Boolean verdict.
-- Each pair is charged one more time for entering its kernel.
theorem flag_cost (x : Input) {s b : Nat} (h : Limits x.1.1 s b) :
    flagPlan.cost x ≤ budget x.1.1 x.1.2.length s b + x.1.2.length / 2 := by
  let y := tape (Begin.build x.1.1, x.1.2)
  have hl := flatTrialPlan_cost_uniform y h.params (initial x.1.1 _) h.price h.response h.support
  have hc : CoordinatesWithin (2 ^ b) (ready x).2.2.1 :=
    flatPrefix_coordinates y _ (initial x.1.1 _) h.price h.response (y.1.1.length / 2)
  have hn : (ready x).2.1.1 ≤ 2 ^ b :=
    (nat_iff _ _).mp ((prod_iff _ _ _).mp h.params).1
  have hr := (keepFlagPlan_cost_le (ready x)).trans (checkWork_of_coordinates (ready x) hn hc)
  have ht := retained_cost y
  have ha := Begin.cost_le x.1.1
  change Begin.plan.cost x.1.1 + 1 + retainedPlan.cost y + 1 + keepFlagPlan.cost (ready x) +
    1 ≤ _
  change keepFlagPlan.cost (ready x) ≤ scanBound (Begin.build x.1.1).1.1 b at hr
  simp only [y, tape, budget] at ht hl ⊢
  omega

end Engine.FixedGrid.Storage.Attempt
