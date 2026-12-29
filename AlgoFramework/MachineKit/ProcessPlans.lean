import Engine.ProcessPlan
import MachineKit.FunctionPlans

/-! Link the fold interpretation of a finite process only for clients
that import the probability extension. -/
attribute [function_plan] Engine.Stochastic.Process.plan
