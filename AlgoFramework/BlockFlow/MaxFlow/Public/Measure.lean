import BlockFlow.MaxFlow.Front.Spec
import BlockFlow.MaxFlow.Pack.Cost
import MachineKit.VerifiedMoving
import Engine.Library.CeilLogPlan
import MachineKit.VerifiedRegionWork

/-! # Measure an ordinary directed edge list

The maximum capacity is computed in the same pass as the sum.
Three logarithms determine the input scale. The output limit
covers labels, list lengths and the value of any feasible flow.
-/
namespace BlockFlow.MaxFlow.Public
open Engine Engine.Library MachineKit.Control Formalgo Formalgo.Lib.IR

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 16384

abbrev Raw := Check.Graph × List ℕ
abbrev Meta := ℕ × ℕ × ℕ
abbrev Job := ℕ × ℕ × ℕ × Raw

def raw (P : Input) (xs : List (Fin 2)) : Raw := (Check.graph P, xs.map Fin.val)

def limit (P : Input) := P.n + 2*P.m + 2 + P.capSum + P.capMax

namespace Measure
def scanCost (g : Check.Graph) := 2 * Pack.count g + 5
instance : Growth scanCost := by unfold scanCost Pack.count; infer_instance

noncomputable def scanCode := compile_invariant_region(InvariantProgram.infer Front.totalPlan.kernel)
noncomputable def scan : VerifiedRegion (fun g => (g,Front.totals g)) :=
  VerifiedRegion.ofBound Front.totalPlan scanCode scanCost (fun g => by
    change 1 + (2 * Pack.count g + 3 + 1) ≤ _
    unfold scanCost
    omega)

def logCost (n : ℕ) := 2 * n.log2 + 3
instance : Growth logCost := by unfold logCost; infer_instance

noncomputable def logCode := compile_invariant_region(InvariantProgram.infer Library.log2.kernel)
noncomputable def logRegion : VerifiedRegion Nat.log2 :=
  VerifiedRegion.ofBound Library.log2 logCode logCost (fun _ => le_rfl)

abbrev Sheet := (Check.Graph × Front.Totals) × List ℕ
abbrev Frame := ℕ × ℕ × Raw

def start (z : Sheet) :=
  let g := z.1.1
  let m := Pack.count g
  let t := z.1.2
  (g.1, 3*m+3, t.2+2, g.1+2*m+2+t.1+t.2, g, z.2)

noncomputable def init := verified_moving_action(start)
noncomputable def next := verified_moving_action(fun z : ℕ × ℕ × ℕ × ℕ × Raw =>
  (z.2.1,z.1,z.2.2))
noncomputable def last := verified_moving_action(fun z : ℕ × ℕ × ℕ × ℕ × Raw =>
  (z.2.2.1,z.2.1,z.1,z.2.2.2))
noncomputable def close := verified_moving_action(fun z : ℕ × ℕ × ℕ × ℕ × Raw =>
  (max (z.2.1+1) (4+3*(z.2.2.1+1)+(z.1+1))+1,z.2.2.2))

def measure (x : Raw) : Frame :=
  let g := x.1
  let m := Pack.count g
  let t := Front.totals g
  (max (g.1.log2+1) (4+3*((3*m+3).log2+1)+((t.2+2).log2+1))+1,
    g.1+2*m+2+t.1+t.2,x)

noncomputable def region : VerifiedRegion measure :=
  let step := logRegion.first (ℕ × ℕ × ℕ × Raw)
  ((((((((scan.first (List ℕ)).thenDo init).thenDo step).thenDo next).thenDo step).thenDo
    last).thenDo step).thenDo close)

-- Sketch: The two ceiling logarithms are the floor logarithms
-- of the predecessors plus one, including at zero edges.
theorem result (P : Input) (xs : List (Fin 2)) :
    measure (raw P xs) = (Pack.labelBits P+1,limit P,raw P xs) := by
  unfold measure
  simp only [raw,Pack.count_graph,Front.totals_eq]
  unfold Pack.labelBits Input.inputBits limit
  rw [← clogTwo_eq_log2_pred (show 1 < 3 * P.m + 4 by omega),
      ← clogTwo_eq_log2_pred (show 1 < P.capMax + 3 by omega)]
  rfl

-- Sketch: The exact scan and log charges are bounded by one
-- edge traversal plus a constant times the original bit length.
theorem cost (P : Input) (xs : List (Fin 2)) :
    region.plan.cost (raw P xs) ≤ 2*P.m + 6*(Pack.labelBits P+1) + 20 := by
  change scanCost (Check.graph P) + 1 + logCost P.n + 1 +
    logCost (3*Pack.count (Check.graph P)+3) + 1 +
    logCost ((Front.totals (Check.graph P)).2+2) + 1 ≤ _
  rw [scanCost,Pack.count_graph,Front.totals_eq]
  simp only [logCost,Pack.labelBits,Input.inputBits]
  rw [← clogTwo_eq_log2_pred (show 1 < 3 * P.m + 4 by omega),
      ← clogTwo_eq_log2_pred (show 1 < P.capMax + 3 by omega)]
  rw [show 3*P.m+4-1 = 3*P.m+3 by omega, show P.capMax+3-1 = P.capMax+2 by omega]
  omega

end Measure
end BlockFlow.MaxFlow.Public
