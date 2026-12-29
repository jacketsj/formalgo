import BlockFlow.Core.Graph

/-!
# Maximum flow: problem definitions (task F0, part 1)

A max-flow instance is a digraph with natural capacities and distinct terminals. An
integral flow respects capacities and conserves flow away from the terminals. Its value is
the net inflow at the sink.

Frozen (manager-written).
-/

namespace BlockFlow.MaxFlow

open BlockFlow

/-- A max-flow instance. -/
structure Input where
  n : ℕ
  m : ℕ
  G : Digraph n m
  cap : Fin m → ℕ
  s : Fin n
  t : Fin n
  s_ne_t : s ≠ t

namespace Input

variable (P : Input)

/-- An integral flow: within capacities and conserved at every non-terminal vertex. -/
def IsFlow (f : Fin P.m → ℕ) : Prop :=
  (∀ e, f e ≤ P.cap e) ∧
    ∀ v, v ≠ P.s → v ≠ P.t → P.G.inflow (fun e => (f e : ℤ)) v = 0

/-- The value of a flow: net inflow at the sink. -/
def value (f : Fin P.m → ℕ) : ℤ := P.G.inflow (fun e => (f e : ℤ)) P.t

/-- A maximum flow. -/
def IsMaxFlow (f : Fin P.m → ℕ) : Prop :=
  P.IsFlow f ∧ ∀ g, P.IsFlow g → P.value g ≤ P.value f

/-- A flow of value exactly `F` exists (the decision problem). -/
def Feasible (F : ℕ) : Prop := ∃ f, P.IsFlow f ∧ P.value f = F

/-- Maximum capacity `U` (with `U ≥ 1` convention for logarithms). -/
def capMax : ℕ := Finset.sup Finset.univ fun e => P.cap e

end Input

end BlockFlow.MaxFlow
