import Applications.PathsSource
import Applications.PipelineSource
import Engine.Answer
import Engine.Progress

/-! Mathematical clients cannot depend on these implementation choices. -/
open Lean in
run_cmd do
  let env ← getEnv
  for name in [`Engine.Dictionary, `Engine.Priority, `Engine.Leftist, `Engine.Materialize,
      `Engine.Schedule, `Engine.IterationDriver, `Engine.Deploy, `MachineKit.Derive,
      `Formalgo.Core.TDWordRAM, `Formalgo.Core.RealRAM] do
    if env.header.moduleNames.contains name then
      throwError "mathematical source unexpectedly depends on {name}"
