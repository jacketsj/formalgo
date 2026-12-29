import Engine.MethodLoop
import Engine.MethodFunctionCompiler

/-! Eliminate nested bounded traversals when closing a provider with no
observable state. Register the checked run equations so the existing method
normalizer preserves loops on unknown counts and lists. -/

attribute [method_rewrite] Engine.Provider.unit_execute_foldMaprM
  Engine.Provider.run_foldMaprM Engine.Provider.unit_execute_iterateM Engine.Provider.run_iterateM
