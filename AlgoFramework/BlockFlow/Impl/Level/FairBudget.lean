import BlockFlow.Impl.Level.NodePolylog
import BlockFlow.Impl.Fair.CMGProvider
import BlockFlow.Impl.Fair.ProviderData

/-!
# Sparse fee of the actual local fair providers

A represented compact parent's row lists have the exact restricted
family overlap, regardless of the validity of the random split path.
The same stored graph and crossing index are shared by both fair
callbacks. Their common public schedule yields the sparse fee used
by the concrete-node budget.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.IncidentPack
open BlockFlow.Impl.Fair BlockFlow.Impl.PackedGraph BlockFlow.Approx.Level
open BlockFlow.Gen.BinaryRounding

variable {V : Type} [Inhabited V] {n m k l a L : ℕ}
variable {G : Digraph n m} {A : Finset (Fin n)}
variable {p : IncidentPack G A k l} {d : Data V n m a k l}
variable {P : Fin n → ℕ} {c : Fin m → V} {cuts : List (Finset (Fin n))}

-- Sketch: The actual packed rows provide their proved overlap and
-- nonempty-row certificate. Use the sparse solver's all-reply fee at
-- these dimensions and convert its successful reply to the fair data.
theorem packedFairCall_sparse_within (h : Rep p d P c cuts L)
    (B r hCost : ℕ) (hk : k ≤ B) (hl : l ≤ B) (hL : L ≤ levelCountBound B)
    (ε q : V) (cap : Fin (l + (k + (k + k))) → V) :
    (hierarchyFairCall (packedAuxPlan d).value (packedRowData d) B r ε q cap).Within
      (opFee hCost) (sparsePairFee B r (k + 3) (l + (k + (k + k)))) := by
  unfold hierarchyFairCall
  exact fairReplyM_within _ _ _ (hierarchyPairM_sparse_within
    (packedAuxPlan d).value (packedRowData d) B r hk hl hL h.family.overlap
    h.family.nonempty d.cuts_length (packedRowData_rep h)
    cap (Fin.natAdd k 1) (Fin.natAdd k 2) ε q hCost)

end BlockFlow.Impl.Level
