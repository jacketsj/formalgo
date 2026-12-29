import BlockFlow.Applications.Circuit.Local.Prepared
import BlockFlow.Applications.Circuit.DegreeBound
import BlockFlow.Ipm.Nonlinear.Adaptive.Services
import BlockFlow.Ipm.Nonlinear.CostTable.Arity

/-! # Instantiate the adaptive numerical solver with shared circuits -/
namespace BlockFlow.Applications.Circuit.Local

open Ipm.Nonlinear Adaptive

variable {n m J K : ℕ} (P : Partition m J K) (N : Network n m)
    (C : ∀ B, BlockCost P.block B)

def solverCosts (p : Prepared P.block C) : Costs (problem P N C) :=
  ⟨p.layout, p.valid, p.ranks, p.rank_valid, p.calls id, Prepared.localSpec P N C p⟩

-- Sketch: Each reverse pass visits only gates of the selected circuit.
-- Gather and scatter costs are linear in the width of that block.
theorem solverCosts_priced (p : Prepared P.block C) (hCost : ℕ) :
    (solverCosts P N C p).Priced hCost (26 * maxSize C + (problem P N C).arity + 8) := by
  intro b z
  have hw := CostTable.width_le_arity (problem P N C) p.valid b
  have hs := size_le_max C b
  exact (p.calls_accounts id b z hCost).weaken fun _ _ ht =>
    ht.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hs) hw) le_rfl)

end BlockFlow.Applications.Circuit.Local
