import Engine.Draws
import Engine.Keyed

/-! The decision and sampling pipeline accepts any prepared query service.
The history and composition proofs are independent of machine compilation. -/
open Lean in
run_cmd do
  let env ← getEnv
  for name in [`Engine.Priority, `Engine.Leftist, `Engine.Materialize, `Engine.Schedule,
      `Engine.Deploy, `Engine.Prepared, `Engine.StageCompiler, `Engine.KeyedCompiler,
      `MachineKit.Derive, `Formalgo.Core.TDWordRAM, `Formalgo.Core.RealRAM] do
    if env.header.moduleNames.contains name then
      throwError "abstract consumer unexpectedly depends on {name}"
