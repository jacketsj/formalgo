import Applications.Drain
import Applications.Successor

namespace Applications.Inference

derive_machine drained for Drain.p.linearSpec
derive_machine visited for Successor.p.spec

end Applications.Inference

open Engine.Access in
example : Successor.p.budget (3, [(1, 2), (2, 1), (1, 0), (1, 0)]) = 14 := by decide

open Engine.Access in
example : Drain.p.budget (3, [(1, 2), (2, 1), (1, 0), (1, 0)]) = 12 := by decide

namespace Applications.Inference
open Engine.Access

def conditional : Traversal where
  start := fun _ i x => do
    write i (if x = 0 then 1 else x)
    pure i
  step := fun _ i _ => do
    let j ← read i
    write i 0
    pure j
  finish := fun _ i _ => pure (if i = 0 then 0 else 1)

derive_machine distributed for conditional.linearSpec

end Applications.Inference

namespace Applications.Inference

-- The ordinary command must discover the stronger bound on its own.
derive_machine automatic for conditional.spec

open Lean in
run_cmd do
  for (proof, expected) in [(``automatic, ``MachineKit.length),
      (``drained, ``MachineKit.length), (``visited, ``Engine.Access.Traversal.budget)] do
    let some claim := MachineKit.claim? (← getConstInfo proof).type |
      throwError "missing complete machine theorem {proof}"
    if (claim.appArg!.find? (·.isConstOf expected)).isNone then
      throwError "unexpected bound for {proof}"

end Applications.Inference
