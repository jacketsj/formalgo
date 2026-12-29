import BlockFlow.MaxFlow.Return.Run
import MachineKit.VerifiedMoving
import MachineKit.MobileGrowth
import MachineKit.Retain

/-! # Mobile normalization and dictionary preservation

Use the existing sparse compression traversal. Its final
projection keeps the original graph for reconstruction and
the inverse labels needed to decode the certified cut.
-/
namespace BlockFlow.MaxFlow.Return

open Engine Engine.Library MachineKit.Control Check

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 3000000
set_option synthInstance.maxSize 65536

def packed (g : Graph) := ((Pack.pack g).1,g,(Pack.pack g).2)

theorem keep_price (g : Graph) : keep.cost g = Pack.work g := Pack.plan_cost g

noncomputable def keepTree : InvariantProgram keep.kernel := .infer _
noncomputable def keepCode := compile_invariant_region(keepTree)

instance : Growth Pack.work := by
  let cap := fun g : Graph => (g.1+1)*(5*Pack.len g+18)+3*Pack.len g+11+
    (4*Pack.len g+8)+(3*Pack.count g+5)
  letI : Growth cap := by unfold cap Pack.len Pack.count; infer_instance
  apply Growth.of_le (g := cap)
  intro g
  unfold Pack.work Compression.work Radix.work Radix.bits Pack.bound cap
  gcongr
  exact Nat.log2_le_self _

noncomputable def packRegion : VerifiedRegion packed :=
  VerifiedRegion.ofBound keep keepCode Pack.work (fun g => (keep_price g).le)

end BlockFlow.MaxFlow.Return
