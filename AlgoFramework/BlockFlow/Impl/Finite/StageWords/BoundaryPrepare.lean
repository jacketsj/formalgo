import BlockFlow.Impl.Finite.StageWords.BoundaryData
import Engine.ClonePlan

/-! Actual physical exit preparation from a flat persistent cursor.
Three real bounded indexed fills extract the old flow/slack
and balance-price slices. A separately charged structural clone
provides independent ownership of the consumed static arrays
while retaining the original cursor for an objective retry. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Boundary
open Engine Engine.FixedGrid MachineKit.Control

/-- Three fixed-coordinate array fills. The original input is
carried through their local framing and then its consumed copy
is replaced by the actual physical exit input. -/
def flowPlan : Algorithm (fun x : Input => (x,flowSlice x)) :=
  Algorithm.fillRows m (fun x i => Coordinates.read x.2.2.1.1 i)

def slackPlan : Algorithm (fun z : Input × List ℕ => (z,slackSlice z.1)) :=
  Algorithm.fillRows (fun z : Input × List ℕ => m z.1)
    (fun z i => Coordinates.read z.1.2.2.1.1 (m z.1+i))

def balancePlan : Algorithm (fun z : (Input × List ℕ) × List ℕ => (z,balanceSlice z.1.1)) :=
  Algorithm.fillRows (fun z : (Input × List ℕ) × List ℕ => n z.1.1)
    (fun z i => Coordinates.read z.1.1.2.2.1.2 i)

def preparePlan : Algorithm exitInput :=
  (((flowPlan.thenDo slackPlan).thenDo balancePlan).map (fun z =>
    let x := z.1.1.1
    (x.1.1,(S x,x.2.2.2.1.1,x.2.2.2.1.2,root x,100*ell x,originalEdges x),
      z.1.1.2,z.1.2,z.2)))

-- Sketch: The three actual output allocations and indexed
-- fills pay linear work in the corresponding declared dimension.
theorem preparePlan_cost (x : Input) : preparePlan.cost x=6*m x+3*n x+13 := by
  change ((m x+1)+(2*m x+3))+((m x+1)+(2*m x+3))+
    ((n x+1)+(2*n x+3))+1=_
  omega

/-- Clone all actual field arrays once, with the ordinary
structural copy compiler's explicit per-cell charge. -/
def clonePlan : Algorithm (fun x : Input => (x,x)) := ClonePlan.plan Input

theorem clonePlan_cost (x : Input) : clonePlan.cost x=ClonePlan.work x := rfl

/-- Retain an independent original cursor while executing the
consuming physical exit program on its cloned input. -/
def objectiveExitPlan : Algorithm (fun x : Input => (PhysicalExit.output (exitInput x),x)) :=
  clonePlan.thenDo ((preparePlan.thenDo PhysicalExit.plan).first Input)

-- Sketch: Original owned-input clone, three actual slices and
-- the complete physical exit all pay their exact region fees.
theorem objectiveExitPlan_cost (x : Input) :
    objectiveExitPlan.cost x≤ClonePlan.work x+6*m x+3*n x+13+PhysicalExit.work (exitInput x) := by
  change clonePlan.cost x+(preparePlan.cost x+PhysicalExit.plan.cost (exitInput x))≤_
  rw [clonePlan_cost,preparePlan_cost]
  have h := PhysicalExit.plan_cost (exitInput x)
  omega

end BlockFlow.Impl.Finite.Outer.StageWords.Boundary
