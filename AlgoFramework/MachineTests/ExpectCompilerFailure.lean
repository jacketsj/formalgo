import MachineKit.Dispatch

/-! Check a specific compiler rejection without depending on pretty-printing
of binder names, arrows or local terms. The source proof is elaborated first,
and the same checked certificate frontend used by `build_all` must reject
it with each requested diagnostic fragment. Successful compilation or a
different error fails the test. -/

open Lean Elab Meta Command

elab "#expect_compile_failure " "[" needles:str,* "]" " from " h:term : command =>
  Command.liftTermElabM do
    let proof ← Term.elabTerm h none
    Term.synthesizeSyntheticMVarsNoPostponing
    let proof ← instantiateMVars proof
    let failure ← withoutModifyingState do
      try
        discard <| MachineKit.Portable.fromProof proof
        pure none
      catch ex =>
        pure (some (← ex.toMessageData.toString))
    let some message := failure |
      throwError "expected a compiler rejection, but compilation succeeded"
    for needle in needles.getElems do
      let fragment := needle.getString
      unless message.contains fragment do
        throwError "expected diagnostic fragment {fragment}; actual rejection:\n{message}"
    logInfo "verified the expected compiler rejection"
