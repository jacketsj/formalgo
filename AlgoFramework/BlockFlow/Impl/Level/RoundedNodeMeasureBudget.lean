import BlockFlow.Impl.Level.NodeMeasureBudget
import BlockFlow.Impl.Level.RoundedNodeMeasure

/-!
# Compact rounded node retains the original structural envelope

The rounded measured node has the same plan, tape and game allowance.
Apply the existing affine budget theorem to its exact local dimensions.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Gen BlockFlow.Gen.IncidentPack BlockFlow.Impl.PackedGraph
open BlockFlow.Impl.Fair BlockFlow.Impl.CMGGame BlockFlow.Approx.Level

variable {V : Type} [Inhabited V] {n m k l a L : ℕ}
variable {G : Digraph n m} {A : Finset (Fin n)} {p : IncidentPack G A k l}
variable {d : Data V n m a k l} {P : Fin n → ℕ} {c : Fin m → V}
variable {cuts : List (Finset (Fin n))}

-- Sketch: The packed representation bounds both measured
-- fair provider fees and their shared data setup.
theorem roundedPackedNodeMeasured_work (h : Rep p d P c cuts L)
    (B r : ℕ) (hk : k ≤ B) (hl : l ≤ B) (hL : L ≤ levelCountBound B)
    (φ ε qRound qRepair : V) (T : ℕ) (round : V → Method (BlockFlow.Spec.OpRet V) V) :
    (roundedPackedNodeMeasured (publicCounts B r) φ ε qRound qRepair T round d).Ensures
      (fun out => out.cost ≤ nodeStructuralUnit B r T * (k + l + 1)) := by
  let plan := measuredPackedProvidersPlan d (publicCounts B r) ε qRound qRepair
  obtain ⟨hg, hr⟩ := measuredPackedProvidersPlan_work h B r hk hl hL ε qRound qRepair
  have hp := measuredPackedProvidersPlan_cost h B hL (publicCounts B r) ε qRound qRepair
  let F := fairStructuralUnit B r * auxSize k l
  refine (roundedNodeCoreMeasured_work d.geometry.graph d.geometry.cap d.geometry.labels
    (fun w => decide (w.val < a)) φ ε T round plan F F hg hr).weaken fun _ hout => hout.trans ?_
  exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hp _) _) _).trans
    (nodeStructuralBudget_le B r k l T hk hl)

end BlockFlow.Impl.Level
