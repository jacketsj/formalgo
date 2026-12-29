import BlockFlow.Impl.Level.WordVisit
import MachineKit.MobileGrowth

/-! Growth of a represented sparse node visit propagates through the
checked packing and fixed frame arrangements. This determines word
size; the actual work charge remains the sparse per-visit meter. -/
namespace BlockFlow.Impl.Level.WordVisit
open Engine MachineKit.Control

set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000

noncomputable def prepareTree : InvariantProgram (Kernel.act prepare) := .infer _
noncomputable def prepareCode := compile_invariant_region(prepareTree)
noncomputable def localPrepareTree : InvariantProgram (Kernel.act localPrepare) := .infer _
noncomputable def localPrepareCode := compile_invariant_region(localPrepareTree)
noncomputable def packCode := compile_invariant_region(packTree)

def packPrice (x : Work) := 1+NaturalPackedParent.work (prepare x).1

theorem packs : packPlan.kernel.Solves (fun x y => y=packed x) packPrice := packPlan.correct
instance : Growth packPrice := by
  letI : Growth (fun z : NaturalPackedParent.Input × (Control × List Nat × Nat) => NaturalPackedParent.work z.1) := Growth.fst _
  have hp : (Kernel.act prepare).Solves (fun x y => y=prepare x) (fun _ => 1) := (Algorithm.act prepare).correct
  letI : Growth (fun x : Work => NaturalPackedParent.work (prepare x).1) := prepareCode.nextGrowth hp (fun z => NaturalPackedParent.work z.1)
  unfold packPrice
  infer_instance

-- Sketch: Both frame arrangements are constant-size verified moves,
-- so the called polynomial meter stays polynomial in the source input.
theorem growth {node : NodeInput → NodeOutput} (p : Algorithm node) [Growth p.cost] : Growth (work p) := by
  letI : Growth (fun z : NodeInput × Saved => p.cost z.1) := Growth.fst _
  have hp : (Kernel.act localPrepare).Solves (fun x y => y=localPrepare x) (fun _ => 1) := (Algorithm.act localPrepare).correct
  letI : Growth (fun z : Packed => p.cost (localPrepare z).1) := localPrepareCode.nextGrowth hp (fun z => p.cost z.1)
  letI : Growth (fun x : Work => p.cost (localPrepare (packed x)).1) := packCode.nextGrowth packs (fun z : Packed => p.cost (localPrepare z).1)
  letI : Growth (fun x : Work => packPrice x+p.cost (localPrepare (packed x)).1) := Growth.add
  letI : Growth (fun x : Work => packPrice x+p.cost (localPrepare (packed x)).1+2) := Growth.add
  refine Growth.of_le (g := fun x : Work => packPrice x+p.cost (localPrepare (packed x)).1+2) ?_
  intro x
  unfold work packPrice
  omega
end BlockFlow.Impl.Level.WordVisit
