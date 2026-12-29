import Engine.FixedGridFlagAttemptCost
import MachineKit.Retain

/-!
# Complete initialized word attempt

The retained program comprises static assembly, numerical trial with
its explicit live-word invariant, and the independent outward
residual scan. Its compiled internal region can be reused in a
larger verified program at a common layout limit.
-/

namespace Engine.FixedGrid.Storage.Attempt
open MachineKit.Control Engine.FixedGrid.Residual

attribute [charge_atom] flagWork

set_option maxHeartbeats 12000000 in
-- Compile sparse column initialization in isolation before framing with the tape.
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4096 in
private noncomputable def beginCode :=
  compile_invariant_region(InvariantProgram.infer Begin.plan.kernel)

private noncomputable def setupTree :
    InvariantProgram ((Begin.plan.first (List Nat)).map tape).kernel :=
  .thenDo (InvariantProgram.retain beginCode (.infer Begin.plan.kernel) (List Nat))
    (.infer (Kernel.act tape))

set_option maxHeartbeats 4000000 in
-- Combine the retained initialization with the tape rearrangement.
set_option synthInstance.maxSize 4096 in
private noncomputable def setupCode := compile_invariant_region(setupTree)

private noncomputable def fastRetainedTree : InvariantProgram retainedPlan.kernel :=
  .expand (.ofEq retained_kernel)
    (.thenDo (.thenDo (.infer (Kernel.act flatLoopStart)) (.cached flatLoopCode flatLoopProgram))
      (.infer (Kernel.act retainedAnswer)))

set_option maxHeartbeats 8000000 in
-- Compose the cached flat trial loop with its start and answer projections.
set_option synthInstance.maxSize 4096 in
private noncomputable def retainedCode := compile_invariant_region(fastRetainedTree)

set_option maxHeartbeats 12000000 in
-- Compile the outward residual scan in isolation.
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4096 in
private noncomputable def keepFlagCode :=
  compile_invariant_region(InvariantProgram.infer keepFlagPlan.kernel)

private noncomputable def initCode :=
  (setupCode.raiseLimit (le_max_left _ _)).thenDo (retainedCode.raiseLimit (le_max_right _ _))

private noncomputable def fastReadyTree : InvariantProgram retainedReady.kernel :=
  let setup := (Begin.plan.first (List Nat)).map tape
  let init := InvariantProgram.thenDo (.infer setup.kernel) retainedTree
  .thenDo (.cached (initCode.first CheckControls) (init.first CheckControls))
    (.infer (Kernel.act (fun y : (TrialEnv × Mutable) × CheckControls =>
      (y.1.1.1, y.1.1.2.1, y.1.2.1, y.2))))

private noncomputable def fastFlagTree : InvariantProgram flagPlan.kernel :=
  .thenDo (.thenDo fastReadyTree (.cached keepFlagCode (.infer keepFlagPlan.kernel)))
    (.infer (Kernel.act (fun y : CheckInput × Nat => (y.1.2.2.1, y.2))))

set_option maxHeartbeats 8000000 in
-- Compose the independently compiled setup, trial, and residual scan regions.
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4096 in
noncomputable def flagCode := compile_invariant_region(fastFlagTree)

noncomputable def cachedFlagTree : InvariantProgram flagPlan.kernel := .cached flagCode flagTree

set_option maxHeartbeats 12000000 in
-- Publish the already composed internal region with the standard loader and writer.
set_option synthInstance.maxSize 4096 in
-- The public sparse attempt code carries a large product layout.
build_word flagCompiled from (Mobile.certificate flagCode flagSolves)

end Engine.FixedGrid.Storage.Attempt
