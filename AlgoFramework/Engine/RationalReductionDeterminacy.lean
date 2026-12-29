import Engine.RationalReduction
import Engine.KernelDeterminacy

/-! Determinacy of canonical rational normalization. Its
binary gcd and quotient loops are over deterministic local
arithmetic, and all branches test their retained operands. -/
namespace Engine.RationalWords
open Engine.Kernel

set_option maxHeartbeats 3000000 in
-- The nested arithmetic plans are decomposed one constructor at a time.
theorem reduce_det : Determinate reducePlan.kernel := by
  repeat first
    | apply Determinate.act
    | apply Determinate.thenDo
    | apply Determinate.branch
    | apply Determinate.first
    | apply Determinate.second
    | apply Determinate.loop

end Engine.RationalWords
