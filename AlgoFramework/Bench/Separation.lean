import Engine.Stream
import Engine.Steps
import Applications.WorklistPaths
import Applications.CoverBuild
import Applications.GraphInput
import Applications.HeapPaths
import Applications.Incidence
import Applications.Priorities
import Applications.Packing
import Applications.Feasibility
import Applications.Rounding
import Applications.Partition

/-! Check import boundaries in the environment seen by the algorithm author. -/
open Lean in
run_cmd do
  let env ← getEnv
  for moduleName in [`Engine.OfflineCompiler, `Engine.TraverseCompiler, `MachineKit.Derive,
                     `CompilerLab.Word, `Formalgo.Core.RealRAM, `Formalgo.Core.TDWordRAM] do
    if env.header.moduleNames.contains moduleName then
      throwError "algorithm sources imported {moduleName}"
  for target in [`Formalgo.tdWordRAM, `Formalgo.realRAM, `Formalgo.Lib.IR.Stmt,
                 `Engine.Access.Tree, `CompilerLab.Word.operations] do
    if env.contains target then throwError "algorithm sources imported {target}"
