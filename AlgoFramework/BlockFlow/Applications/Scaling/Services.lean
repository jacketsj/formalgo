import BlockFlow.Applications.Scaling.Piecewise.LocalFull
import BlockFlow.Ipm.Nonlinear.Adaptive.Services
import BlockFlow.Ipm.Nonlinear.CostTable.Arity

/-! # Adaptive services for scaled tangent-clipped costs

Retain the prepared local base oracle, its rank table and its
local value-gradient specification across every scale query.
Each clipped invocation uses exactly one base call, normalizes
its value by the supplied positive scale, and multiplies the
local gradient by the clipped scalar slope.
-/
namespace BlockFlow.Applications.Scaling.Services

open Engine BlockFlow.Spec
open Piecewise Piecewise.Arithmetic
open BlockFlow.Ipm.Nonlinear.CostTable BlockFlow.Ipm.Nonlinear.Adaptive

variable {n m J K : Nat} {P : Partition m J K}

/-- A reusable, prepared local base oracle; it is independent
of the clipping exponent and all positive scale choices. -/
structure BaseCosts (F : BaseFamily P) where
  layout : Layout J K
  valid : Valid layout P.block
  ranks : Vector Nat J
  ranked : RankRep layout ranks
  calls : Calls layout ℝ
  correct : BaseLocalSpec F valid ranks ranked calls

def BaseCosts.Priced {F : BaseFamily P} (c : BaseCosts F) (hCost T : Nat) : Prop :=
  ∀ B u,(c.calls B u).Accounts (opFee hCost) (fun z t=>z.cost+t ≤ T)

variable {F : BaseFamily P} (c : BaseCosts F) (N : Network n m) (p : Nat) {r : ℝ} (hr : 0 < r)

/-- The actual adaptive local services for the clipped scaled
trial problem. The base rows and inverse indices remain shared
across the supplied scale choices. -/
def costs : Costs (F.problem N p r hr) :=
  ⟨c.layout,c.valid,c.ranks,c.ranked,clippedCalls c.layout p r c.calls,
    clippedCalls_spec F c.valid c.ranks c.ranked N p hr c.correct⟩

/-- One local clipped callback invokes the base callback once
and adds only local gradient and logarithmic power work. -/
def fee (p k T : Nat) : Nat := T+clipFee p k

-- Sketch: Each local width fits the declared common width, so
-- every invocation adds at most that width's clipping allowance
-- to the original complete base callback bill.
theorem costs_priced_of_arity (hCost T k : Nat) (base : c.Priced hCost T)
    (hk : (F.problem N p r hr).arity ≤ k) :
    (costs c N p hr).Priced hCost (fee p k T) := by
  intro B u
  have hw : width c.layout B ≤ k :=
    (width_le_arity (F.problem N p r hr) c.valid B).trans hk
  refine (clippedCalls_accounts c.layout p r c.calls B u hCost T (base B u)).weaken ?_
  intro z t hz
  exact hz.trans (by unfold fee clipFee; omega)

/-- In particular the native arity gives a uniform allowance
for any supplied positive scale. -/
theorem costs_priced (hCost T : Nat) (base : c.Priced hCost T) :
    (costs c N p hr).Priced hCost (fee p (F.problem N p r hr).arity T) :=
  costs_priced_of_arity c N p hr hCost T _ base le_rfl

end BlockFlow.Applications.Scaling.Services
