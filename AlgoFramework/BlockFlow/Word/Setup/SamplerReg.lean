import BlockFlow.Ipm.Nonlinear.Words.Sampler.Build
import MachineKit.VerifiedWord

/-!
# Compiled `VerifiedRegion` for `Sampler.buildTables`

Compiles `LoadColumns.plan` and `PackForest.plan` into `VerifiedRegion`s with their frozen
cost bounds (`LoadColumns.cost_le` and `PackForest.plan_cost`), yielding
`VerifiedRegion Sampler.buildTables` with cost `≤ Sampler.buildTablesWork`.
-/

set_option autoImplicit false

namespace BlockFlow.Word.Setup.SamplerReg

open Engine Engine.Algorithm Engine.FixedGrid Engine.FixedGrid.Storage
open Formalgo Formalgo.Lib.IR MachineKit.Control MachineKit.Control.Layout
open BlockFlow.Ipm.Nonlinear.Words.Sampler

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

instance : Growth LoadColumns.work := by
  unfold LoadColumns.work
  infer_instance

def packForestWork (x : PackForest.Raw) : ℕ :=
  8 * x.1.1.length + x.2.1.1.length + 12

instance : Growth packForestWork := by
  unfold packForestWork
  infer_instance

set_option maxHeartbeats 12000000 in
-- compiled region for LoadColumns.plan (same budget as FixedGridLoadColumnsWord)
set_option synthInstance.maxHeartbeats 1000000 in
noncomputable def loadColumnsRegion : VerifiedRegion LoadColumns.build :=
  verified_bounded(LoadColumns.plan, LoadColumns.work, LoadColumns.cost_le)

set_option maxHeartbeats 5000000 in
-- compiled region for PackForest.plan (same budget as FixedGridPackForestWord)
set_option synthInstance.maxHeartbeats 1000000 in
noncomputable def packForestRegion : VerifiedRegion PackForest.build :=
  verified_bounded(PackForest.plan, packForestWork, fun x => (PackForest.plan_cost x).le)

/-- Compiled region for `Sampler.buildTables`. -/
noncomputable def buildTablesRegion : VerifiedRegion buildTables :=
  (loadColumnsRegion.thenDo packForestRegion).congr (fun _ => rfl)

theorem buildTablesRegion_cost (x : LoadColumns.Input) :
    buildTablesRegion.plan.cost x ≤ buildTablesWork x := by
  have hh : (LoadColumns.build x).2.1.1.length = x.2.1.length := by
    change (TreeShape.layout (LoadColumns.args x)).2.1.length = _
    simp [TreeShape.layout, TreeShape.sizes, TreeShape.table_eq, LoadColumns.args]
  change LoadColumns.work x + packForestWork (LoadColumns.build x) ≤ _
  unfold packForestWork buildTablesWork
  have hl : (LoadColumns.build x).1.1.length = x.2.1.length := rfl
  rw [hl, hh]
  omega

end BlockFlow.Word.Setup.SamplerReg
