import Engine.FixedGridFlagAttempt
import Engine.FixedGridTrialProgram

/-!
# Liftable plan for the complete natural-flag attempt

The setup and outward residual scan use the ordinary compiler.
The numerical loop uses its explicit proved live invariant, with
the retained environment and the check controls carried through
the same shared state. No checkpoint is serialized between stages.
-/

namespace Engine.FixedGrid.Storage.Attempt
open MachineKit.Control Engine.FixedGrid.Residual

def retainedTree : InvariantProgram retainedPlan.kernel :=
  .expand (.ofEq retained_kernel)
    (.thenDo (.thenDo (.infer (Kernel.act flatLoopStart)) flatLoopProgram)
      (.infer (Kernel.act retainedAnswer)))

def readyTree : InvariantProgram retainedReady.kernel :=
  let setup := (Begin.plan.first (List Nat)).map tape
  let init := InvariantProgram.thenDo (.infer setup.kernel) retainedTree
  .thenDo (init.first CheckControls)
    (.infer (Kernel.act (fun y : (TrialEnv × Mutable) × CheckControls =>
      (y.1.1.1,y.1.1.2.1,y.1.2.1,y.2))))

def flagTree : InvariantProgram flagPlan.kernel :=
  .thenDo (.thenDo readyTree (.infer keepFlagPlan.kernel))
    (.infer (Kernel.act (fun y : CheckInput × Nat => (y.1.2.2.1,y.2))))

end Engine.FixedGrid.Storage.Attempt
