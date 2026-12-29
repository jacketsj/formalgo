import Engine.Library.CeilLogAlgorithm
import MachineKit.VerifiedRegion

/-! Small reusable regions for a public ceiling logarithm
and for dyadic powers clipped by a supplied magnitude cap.
Their fees depend on the corresponding input bit lengths. -/
namespace Engine.Library

open MachineKit.Control

def ceilLogWork (n : Nat) := 2*n.log2+6
instance : Growth ceilLogWork := by unfold ceilLogWork; infer_instance

noncomputable def ceilLogTree : InvariantProgram ceilLogAlgorithm.kernel := .infer _
noncomputable def ceilLogCode := compile_invariant_region(ceilLogTree)
noncomputable def ceilLogRegion : VerifiedRegion (Nat.clog 2) :=
  VerifiedRegion.ofBound ceilLogAlgorithm ceilLogCode ceilLogWork ceilLogAlgorithm_cost

def cappedDyadicWork (x : Nat × Nat) := 2*(x.2.log2+1)+3
instance : Growth cappedDyadicWork := by unfold cappedDyadicWork; infer_instance

noncomputable def cappedDyadicTree : InvariantProgram cappedPowerLogPlan.kernel := .infer _
noncomputable def cappedDyadicCode := compile_invariant_region(cappedDyadicTree)
noncomputable def cappedDyadicRegion : VerifiedRegion (fun x : Nat × Nat => cappedPower x.1 x.2) :=
  VerifiedRegion.ofBound cappedPowerLogPlan cappedDyadicCode cappedDyadicWork (fun _ => le_rfl)

end Engine.Library
