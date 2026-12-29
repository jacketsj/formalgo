import BlockFlow.Impl.Fair.FinalizeWords.Storage

/-! # Physical transfer from the residual scan to correction -/

namespace BlockFlow.Impl.Fair.FinalizeWords
open Engine Engine.RationalWords MachineKit.Control WeightLoop

set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

theorem vertex_count (x : Input) :
    vertices (stage (balance x)) = x.1.1.2.1 := by
  change ((List.range x.1.1.2.1).map (TargetWords.cell x.1.1)).length = _
  rw [List.length_map,List.length_range]

theorem edge_count (x : Input) :
    edges (stage (balance x)) = x.1.2.2.2.1.length := rfl

instance prepGrowth : Growth prepPrice := by
  letI := Growth.fst (B := Side) BalancePass.work
  unfold prepPrice Params.work fee Guard.work Guard.cap
  simp only [vertex_count,edge_count]
  infer_instance

noncomputable def balanceTree : InvariantProgram balancePlan.kernel :=
  .retain BalancePass.code BalancePass.tree Side
noncomputable def paramTree : InvariantProgram paramsPlan.kernel :=
  .thenDo (.infer _) (.retain Params.code Params.tree Balanced)

noncomputable def prepTree : InvariantProgram prepare.kernel :=
  .thenDo (.thenDo (.thenDo balanceTree paramTree) (.infer bufferPlan.kernel))
    (.infer (Kernel.act transfer))

noncomputable def prepCode := compile_invariant_region(prepTree)

end BlockFlow.Impl.Fair.FinalizeWords
