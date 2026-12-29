import Engine.Replies

/-! A caller can specify its replies and prove a reduction before choosing
an implementation, an analysis of its cost, or a numerical representation. -/
open Lean in
run_cmd do
  let env ← getEnv
  for name in [`Engine.Provider, `Engine.Plan, `Engine.Allowance, `Engine.Answer,
      `Engine.Storage, `Engine.Priority, `Engine.StageCompiler, `MachineKit.Derive,
      `Formalgo.Core.TDWordRAM, `Formalgo.Core.RealRAM] do
    if env.header.moduleNames.contains name then throwError "method source imported {name}"
