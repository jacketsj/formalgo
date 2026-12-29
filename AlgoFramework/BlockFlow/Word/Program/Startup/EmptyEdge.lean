import Engine.Tabulate
import MachineKit.VerifiedMoving
import MachineKit.VerifiedRegionWork
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.WordSpec

/-! # Compiled `m = 0` handler (`emptyEdge_region`) -/

set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

namespace BlockFlow.Word.Program.StartupImpl.EmptyEdge

open Engine MachineKit.Control Formalgo Formalgo.Lib.IR

def emptyEdgeOutput (n : ℕ) : Formalgo.Algorithms.BlockConvexFlow.Word.Output :=
  (1, 1, [], List.replicate n (0, 0))

def emptyFlows (_ : ℕ) : List (ℕ × ℕ) :=
  (List.range 0).map (fun _ => (0, 0))

def zeroPrices (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).map (fun _ => (0, 0))

theorem zeroPrices_eq (n : ℕ) : zeroPrices n = List.replicate n (0, 0) := by
  unfold zeroPrices
  rw [List.map_const', List.length_range]

def flowPlan : Algorithm (fun n : ℕ => (n, emptyFlows n)) :=
  Algorithm.fillRows (fun _ : ℕ => 0) (fun _ _ => (0, 0))

def pricePlan : Algorithm (fun z : ℕ × List (ℕ × ℕ) => (z, zeroPrices z.1)) :=
  Algorithm.fillRows (fun z : ℕ × List (ℕ × ℕ) => z.1) (fun _ _ => (0, 0))

def outPlan : Algorithm emptyEdgeOutput :=
  ((flowPlan.thenDo pricePlan).map fun z =>
    ((1, 1, z.1.2, z.2) : Formalgo.Algorithms.BlockConvexFlow.Word.Output)).congr
    fun n => by
      simp [emptyEdgeOutput, emptyFlows, zeroPrices_eq]

def fee (n : ℕ) : ℕ := 10 * (n + 1)

theorem outPlan_cost (n : ℕ) : outPlan.cost n ≤ fee n := by
  change ((0 + 1) + (2 * 0 + 3)) + ((n + 1) + (2 * n + 3)) + 1 ≤ 10 * (n + 1)
  omega

private local instance : Growth fee := by
  unfold fee; infer_instance

set_option maxHeartbeats 2000000 in
noncomputable def outCode := compile_moving_region(outPlan.kernel)

noncomputable def region : VerifiedRegion emptyEdgeOutput :=
  VerifiedRegion.ofBound outPlan outCode fee outPlan_cost

theorem region_cost (n : ℕ) : region.plan.cost n ≤ 10 * (n + 1) := by
  rw [region, VerifiedRegion.ofBound_cost]
  exact le_rfl

end BlockFlow.Word.Program.StartupImpl.EmptyEdge
