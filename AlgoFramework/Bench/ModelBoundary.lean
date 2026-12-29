import Applications.AdaptiveComposition
import Applications.Envelope
import Applications.History
import Applications.NestedCalls
import Applications.NestedEstimates
import Applications.OpenArithmetic
import Applications.PortableMethod
import AlgoFramework

/-! These mathematical clients should work without any implementation. -/
open Lean in
run_cmd do
  let env ← getEnv
  for name in env.header.moduleNames do
    if [`MachineKit,`CompilerLab,`Formalgo].contains name.getRoot ||
        [`Engine.Provider,`Engine.Plan,`Engine.Exposure,`Engine.MethodCompiler,
         `Engine.Iteration,`Engine.Fields,`Engine.Access].contains name then
      throwError "mathematical layer imported {name}"
