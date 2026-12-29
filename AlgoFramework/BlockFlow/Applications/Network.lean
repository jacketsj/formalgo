import BlockFlow.Core.Problem

/-! # Networks for block cost applications

A network specifies the box and conservation equations. A separate
partition chooses the groups and blocks, independently of the cost.
-/
namespace BlockFlow.Applications

/-- A real-valued transshipment problem with lower and upper bounds. -/
structure Network (n m : ℕ) where
  graph : Digraph n m
  lower : Fin m → ℝ
  upper : Fin m → ℝ
  demand : Fin n → ℝ
  nonneg : ∀ e, 0 ≤ lower e
  room : ∀ e, lower e < upper e

variable {n m J K : ℕ}

def Network.Feasible (N : Network n m) (f : Fin m → ℝ) : Prop :=
  (∀ e, N.lower e ≤ f e ∧ f e ≤ N.upper e) ∧
    ∀ v, N.graph.inflow f v = N.demand v

def Network.Interior (N : Network n m) (f : Fin m → ℝ) : Prop :=
  (∀ e, N.lower e < f e ∧ f e < N.upper e) ∧
    ∀ v, N.graph.inflow f v = N.demand v

/-- Partition the edges into J nonempty groups, then into K blocks. -/
structure Partition (m J K : ℕ) where
  group : Fin m → Fin J
  onto : Function.Surjective group
  coeff : Fin m → ℝ
  pos : ∀ e, 0 < coeff e
  block : Fin J → Fin K

def Partition.load (P : Partition m J K) (N : Network n m) (f : Fin m → ℝ) (j : Fin J) :=
  ∑ e with P.group e = j, P.coeff e * (f e - N.lower e)

/-- A separate cost for each edge. -/
def singleton (m : ℕ) : Partition m m m :=
  ⟨id, Function.surjective_id, fun _ => 1, fun _ => one_pos, id⟩

@[simp] theorem singleton_load (N : Network n m) (f : Fin m → ℝ) (e : Fin m) :
    (singleton m).load N f e = f e - N.lower e := by
  simp [Partition.load, singleton, Finset.sum_filter]

end BlockFlow.Applications
