import Engine.FixedGridRetryRegion
import Engine.FixedGridFlagAttemptWord

/-!
# Word certificate for the full numerical retry controller

The input contains the primitive sparse arrays, header controls
and a single binary tape. The controller owns each mutable attempt
and retains its original inputs across unsuccessful attempts.
-/

namespace Engine.FixedGrid.Storage.Retry

open MachineKit.Control

attribute [charge_atom] controllerWork

set_option synthInstance.maxSize 8192 in
-- The output cap covers the entire returned sparse state.
set_option synthInstance.maxHeartbeats 4000000 in
-- Recover the layout bound from the compiled numerical attempt.
noncomputable def attemptBound : OutputBound Attempt.flagResult :=
  Classical.choice (Attempt.flagCode.outputBound Attempt.flagSolves)

noncomputable def code := retryRegion attemptBound

noncomputable def cachedTree : InvariantProgram ownedPlan.kernel :=
  .cached code (retryTree attemptBound)

set_option maxHeartbeats 20000000 in
-- Publish the execution region with a checked input and output layout.
set_option synthInstance.maxSize 8192 in
-- The retry header and result contain the original sparse tables.
build_word retryCompiled from (Mobile.certificate code controllerSolves)

end Engine.FixedGrid.Storage.Retry
