import BlockFlow.Impl.Finite.StageWords.Controller.RefineHeaderPackedBill

/-! Transport the generic packed header allowance through
symbolic public scalar projections. Avoid normalizing the
actual numeric configuration merely to identify its fields. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control
open BlockFlow.Impl BlockFlow.Impl.Finite.Serialization BlockFlow.MaxFlow.Input

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

variable (P : BlockFlow.MaxFlow.Input)

-- Sketch: Substituting the three symbolic configuration
-- fields transports all public count and width allowances.
theorem headerCost_configured (r : VerifiedRegion Retry.flagResult) (sf : SettingsFrame)
    {N L : ℕ} (d : SysData ℚ N (L+P.redEdges) (P.redEdges+(P.redEdges+P.redEdges))) (co : FCoefs ℚ N)
    (aa ee gg : ℕ) (ha : a sf.1.1=aa) (he : ell sf.1.1=ee) (hg : g sf.1.1=gg)
    (hb : bits sf≤ digitCap aa ee) (hc : headerCap sf=2^(serializerWidth aa ee gg))
    (hL : L≤ P.familyCountCap ee) (hcell : PayloadWords.columnCells d+PayloadWords.rowCells d≤ P.familyCapacity (112*ee))
    (hret : (runRetryRegion r).plan.cost (sf,PayloadHeader.build (headerScalars sf,PayloadWords.pack d co))≤ retryBill P aa ee gg) :
    (runHeaderRegion r).plan.cost (sf,PayloadWords.pack d co)≤ headerBill P aa ee gg := by
  subst aa ee gg
  exact headerCost_packed P r sf d co hb hc hL hcell hret

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
