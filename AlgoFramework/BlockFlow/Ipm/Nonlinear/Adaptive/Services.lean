import BlockFlow.Ipm.Nonlinear.Adaptive.Price
import BlockFlow.Ipm.Nonlinear.CostTable.Provider.Raw
import BlockFlow.Ipm.Driver.MarkedTickets

/-! # Instantiate all numerical services from a single family of local cost programs -/
namespace BlockFlow.Ipm.Nonlinear.Adaptive

open Engine Impl Driver Loop Spec Raw Gen BinaryReplay Sparse
open Rbcd BlockSolver BlockSolver.Arithmetic

variable {I : BlockInstance} {d : Problem I} {a : ℕ}

/-- A table of value and gradient programs. The correctness condition
is local to one block at a positive input. -/
structure Costs (I : BlockInstance) where
  layout : CostTable.Layout I.J I.K
  valid : CostTable.Valid layout I.block
  ranks : Vector ℕ I.J
  ranked : CostTable.RankRep layout ranks
  calls : CostTable.Calls layout ℝ
  correct : CostTable.LocalSpec I valid ranks ranked calls

def Costs.Priced (c : Costs I) (hCost T : ℕ) : Prop :=
  ∀ b z, (c.calls b z).Accounts (opFee hCost) (fun r t => r.cost + t ≤ T)

variable (d : Problem I) (a : ℕ) (c : Costs I)

/-- Cut order within a row does not matter. This enumeration is
the model choice for the hierarchy that returns finite sets. -/
noncomputable def services : Services d a where
  layout := c.layout
  valid := c.valid
  ranks := c.ranks
  ranked := c.ranked
  calls := c.calls
  correct := c.correct
  rows := fun j => LinearProblem.enumerate j.cuts
  covers := fun j => LinearProblem.enumerate_rows j.cuts
  localMap := fun j => CostTable.Provider.jobFCall j c.valid c.ranks c.ranked c.calls
  localSpec := fun j => CostTable.Provider.jobFCall_spec j c.valid c.ranks c.ranked
    c.calls c.correct

theorem services_prices {hCost T : ℕ} (hH : hCost ≤ Work.bitBudget d a)
    (hp : c.Priced hCost T) : Prices (services d a c) hCost T :=
  ⟨hH,hp,fun j => CostTable.Provider.jobFCall_within j c.valid c.ranks c.ranked
    c.calls hCost T hp⟩

end BlockFlow.Ipm.Nonlinear.Adaptive
