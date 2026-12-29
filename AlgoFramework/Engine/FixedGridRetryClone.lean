import Engine.ClonePlan
import Engine.FixedGridRetryBudget

/-!
# Exact header-copy cost for finite retries

The raw header contains seven array leaves. Every active retry may
take independent ownership of one copy while the original header
and common tape remain available for the next retry. The copy is
charged even for malformed inputs with inconsistent sparse lengths.
The usual valid sparse layout bounds refine that charge by a
constant multiple of the original per-attempt work.
-/

namespace Engine.FixedGrid.Storage.Retry
open Engine MachineKit.Control

set_option synthInstance.maxSize 4096 in
-- The header is a product of array leaves and scalar controls.
def headerCloneWork (h : Header) : Nat := ClonePlan.work h

set_option synthInstance.maxSize 4096 in
-- Every primitive array leaf contributes its charged fresh copy.
theorem headerCloneWork_eq (h : Header) :
    headerCloneWork h =
      7*(h.1.1.1.1.2.1.length+h.1.1.1.1.2.2.1.length+h.1.1.1.1.2.2.2.length+
        h.1.1.1.2.length+h.1.1.2.1.1.length+h.1.1.2.1.2.length+h.1.1.2.2.length)+88 := by
  unfold headerCloneWork
  simp only [ClonePlan.work_prod,ClonePlan.work_list,ClonePlan.work_nat]
  ring

set_option synthInstance.maxHeartbeats 1000000 in
-- Use the exact cost formula on the large header type.
set_option synthInstance.maxSize 4096 in
-- The seven packed array leaves have independent metric projections.
instance headerCloneWorkGrowth : Growth headerCloneWork := by
  unfold headerCloneWork
  infer_instance

/-- Valid sparse assembly has at most one column key and row entry
per input weight, and at most one metadata entry per row. The
source proof does not assume these inequalities on arbitrary raw
input; only this sharper budget statement uses them. -/
theorem headerClone_cost_le_unit (h : Header) (width s b : Nat)
    (hkeys : h.1.1.1.1.2.2.1.length ≤ h.1.1.1.1.2.2.2.length)
    (hentries : h.1.1.2.1.2.length ≤ h.1.1.1.1.2.2.2.length)
    (hmeta : h.1.1.2.2.length ≤ h.1.1.2.1.1.length) :
    headerCloneWork h ≤ 2*unitWork h width s b := by
  rw [headerCloneWork_eq]
  have hc : 35*h.1.1.1.1.2.2.2.length ≤
      h.1.1.1.1.2.2.2.length*(2*(h.1.1.1.1.1+1)+33) := by
    rw [Nat.mul_comm 35]
    exact Nat.mul_le_mul_left _ (by omega)
  have hb :
      7*(h.1.1.1.1.2.1.length+h.1.1.1.1.2.2.1.length+h.1.1.1.1.2.2.2.length+
        h.1.1.1.2.length+h.1.1.2.1.1.length+h.1.1.2.1.2.length+h.1.1.2.2.length)+88 ≤
        2*Begin.work h.1 := by
    unfold Begin.work LoadColumns.work
    dsimp only
    omega
  have hw : Begin.work h.1 ≤ unitWork h width s b := by
    unfold unitWork Attempt.budget
    dsimp only
    omega
  exact hb.trans (Nat.mul_le_mul_left _ hw)

end Engine.FixedGrid.Storage.Retry
