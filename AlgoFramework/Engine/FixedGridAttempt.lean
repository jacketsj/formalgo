import Engine.FixedGridBegin
import Engine.FixedGridFlatTrial
import Engine.FixedGridResidualCheckPlan

/-!
# A finite attempt returning both the state and the verdict

Retain the environment through the flat loop, feed the static and
mutable tables directly to the check and preserve the output arrays
during the residual scan. No repeated launch or trial is needed.
-/

namespace Engine.FixedGrid.Storage.Attempt

open Engine.FixedGrid.Residual

abbrev Input := (Begin.Input × List Nat) × CheckControls

def tape (z : Launch.Start × List Nat) : FlatTrialInput :=
  ((z.2, z.1.1), z.1.2)

def ready (x : Input) : CheckInput :=
  let y := Begin.build x.1.1
  (y.1.1, y.1.2.1, (flatTrial (tape (y, x.1.2))).1, x.2)

def result (x : Input) : Dynamic × Bool :=
  let z := ready x
  (z.2.2.1, check z)

def runPlan : Algorithm (fun x : FlatTrialInput => (x.1.2, flatTrial x)) :=
  ((Algorithm.rangeCalls (fun e : FlatEnv => e.1) flatStep flatTickPlan).prepare
    flatFrame).map (fun y => (y.1.2.2, y.2))

def readyPlan : Algorithm ready :=
  let setup := (Begin.plan.first (List Nat)).map tape
  ((setup.thenDo runPlan).first CheckControls).map
    (fun y => (y.1.1.1, y.1.1.2.1, y.1.2.1, y.2))

def keepPlan : Algorithm (fun x : CheckInput => (x, check x)) :=
  let scans := (scanPricesPlanStaged.prepare (fun x : CheckInput => (x, true))).thenDo
    scanPrimalsPlanStaged
  (Algorithm.branch (fun x : CheckInput => x.2.2.2.1 ≤ x.2.2.1.2.2)
    (Algorithm.act (fun x => (x, false))) scans).congr (by
      intro x
      unfold check
      split <;> rfl)

def plan : Algorithm result :=
  (readyPlan.thenDo keepPlan).map (fun y => (y.1.2.2.1, y.2))

-- Sketch: The two scans retain ownership of their original input.
-- The branch charge also covers the constant-time early rejection.
theorem keep_cost (x : CheckInput) : keepPlan.cost x ≤ checkWorkStaged x := by
  apply le_trans _ (checkPlanStaged_cost_le x)
  let scans := (scanPricesPlanStaged.prepare (fun x : CheckInput => (x, true))).thenDo
    scanPrimalsPlanStaged
  change 1 + max 1 (scans.cost x) ≤ 1 + max 1 (scans.cost x + 1)
  omega

def work (x : Input) :=
  Begin.work x.1.1 + flatTrialPlan.cost (tape (Begin.build x.1.1, x.1.2)) +
    checkWorkStaged (ready x) + 3

-- Sketch: Each subprogram runs once. The three extra actions
-- rearrange the state at the two boundaries and select the output.
theorem cost_le (x : Input) : plan.cost x ≤ work x := by
  let y := tape (Begin.build x.1.1, x.1.2)
  have hr : runPlan.cost y = flatTrialPlan.cost y := by
    change 1 + _ + 1 = 1 + (_ + 1)
    rw [Nat.add_assoc]
  change Begin.plan.cost x.1.1 + 1 + runPlan.cost y + 1 + keepPlan.cost (ready x) + 1 ≤ _
  rw [hr]
  have h := Begin.cost_le x.1.1
  have hc := keep_cost (ready x)
  unfold work
  dsimp [y]
  omega

end Engine.FixedGrid.Storage.Attempt
