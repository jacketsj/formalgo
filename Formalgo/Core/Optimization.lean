/-!
# Optimization problems
Per-instance optimization problems with exact, approximate, and bicriteria optimality predicates.
-/

namespace Formalgo

universe u v

/-- An optimization problem over candidate solutions `Sol` with objective values in `Value`. -/
structure Optimization (Sol : Type u) (Value : Type v) where
  /-- Which candidate solutions are feasible. -/
  feasible : Sol → Prop
  /-- Objective value of a candidate solution. -/
  objective : Sol → Value

namespace Optimization

variable {Sol : Type u} {Value : Type v} [LE Value] (P : Optimization Sol Value)

/-- `s` satisfies `relaxed` (default `P.feasible`) and `P.objective s ≤ bound (P.objective s')`
for every feasible `s'` (default `bound := id`, exact). -/
def IsMin (s : Sol) (bound : Value → Value := id) (relaxed : Sol → Prop := P.feasible) : Prop :=
  relaxed s ∧ ∀ s', P.feasible s' → P.objective s ≤ bound (P.objective s')

/-- `s` satisfies `relaxed` (default `P.feasible`) and `bound (P.objective s') ≤ P.objective s`
for every feasible `s'` (default `bound := id`, exact). -/
def IsMax (s : Sol) (bound : Value → Value := id) (relaxed : Sol → Prop := P.feasible) : Prop :=
  relaxed s ∧ ∀ s', P.feasible s' → bound (P.objective s') ≤ P.objective s

end Optimization

end Formalgo
