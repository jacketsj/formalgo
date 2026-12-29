import BlockFlow.Applications.Circuit.Regularity
import BlockFlow.Applications.Circuit.Degree

/-! # Block-local circuit costs

The support condition is imposed on input vertices of the actual
DAG. Agreement on these inputs propagates through its shared
table, giving the locality field required by a block-convex
flow instance. Convexity remains an explicit hypothesis because
an arbitrary quotient of nonnegative functions need not be convex.
-/
namespace BlockFlow.Applications.Circuit

variable {J n K : ℕ}

namespace Gate

def Supported (g : Gate J n) (s : Set (Fin J)) : Prop :=
  match g with
  | .input j => j ∈ s
  | _ => True

-- Sketch: Only an input gate reads the original load coordinates.
theorem eval_congr (g : Gate J n) (s : Set (Fin J)) (hs : g.Supported s)
    {x y : Fin J → ℝ} (h : ∀ j ∈ s, x j = y j) (v : Vector ℝ n) :
    g.eval x v=g.eval y v := by
  cases g with
  | input j => exact h j hs
  | constant a ha => rfl
  | add i j => rfl
  | mul i j => rfl
  | div i j => rfl

end Gate

namespace DAG

def Supported : {n : ℕ} → DAG J n → Set (Fin J) → Prop
  | _, .empty, _ => True
  | _, .snoc earlier gate, s => earlier.Supported s ∧ gate.Supported s

-- Sketch: The value tables of the earlier vertices agree by
-- induction. Appending a gate preserves equality by eval_congr.
theorem values_congr (d : DAG J n) (s : Set (Fin J)) (hs : d.Supported s)
    {x y : Fin J → ℝ} (h : ∀ j ∈ s, x j = y j) : d.values x=d.values y := by
  induction d with
  | empty => rfl
  | @snoc n earlier gate ih =>
    have hs' : earlier.Supported s ∧ gate.Supported s := hs
    have he := ih hs'.1
    simp only [values]
    rw [he,gate.eval_congr s hs'.2 h]

end DAG

def Supported (c : Circuit J) (s : Set (Fin J)) : Prop := c.dag.Supported s

theorem cost_congr (c : Circuit J) (s : Set (Fin J)) (hs : c.Supported s)
    {x y : Fin J → ℝ} (h : ∀ j ∈ s, x j = y j) : c.cost x=c.cost y := by
  unfold cost
  rw [c.dag.values_congr s hs h]

/-- A convex circuit supported on the specified block. These
conditions are precisely the cost-side application premises;
the flow network and partition are independent data. -/
structure BlockCost (block : Fin J → Fin K) (B : Fin K) where
  circuit : Circuit J
  safe : circuit.SafeAtZero
  support : circuit.Supported {j | block j = B}
  convex : ConvexOn ℝ (Nonneg J) circuit.cost

namespace BlockCost

variable {block : Fin J → Fin K} {B : Fin K} (c : BlockCost block B)

theorem local_cost {x y : Fin J → ℝ}
    (h : ∀ j, block j = B → x j = y j) : c.circuit.cost x=c.circuit.cost y :=
  c.circuit.cost_congr _ c.support h

theorem nonneg {x : Fin J → ℝ} (hx : x ∈ Nonneg J) : 0 ≤ c.circuit.cost x :=
  c.circuit.nonneg c.safe hx

theorem continuous : ContinuousOn c.circuit.cost (Nonneg J) :=
  c.circuit.continuousOn_cost c.safe

end BlockCost
end BlockFlow.Applications.Circuit
