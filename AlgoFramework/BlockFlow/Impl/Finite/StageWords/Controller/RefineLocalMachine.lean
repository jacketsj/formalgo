import BlockFlow.Impl.Finite.StageWords.Controller.RefineReadoutPlan
import MachineKit.PackedInvariantRegion

/-! Cached array and guard regions for physical refinement. Each
compiled call has its own complete source input/output layout,
so the later controller can retain its original caller frame. -/
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace BlockFlow.Impl.Finite.Outer.StageWords
open Engine Engine.Library MachineKit.Control

namespace Split
noncomputable def tree : InvariantProgram plan.kernel := .infer _
noncomputable def code := compile_invariant_region(tree)
end Split

namespace EndpointRegion
noncomputable def tree : InvariantProgram NaturalIncidence.Endpoint.plan.kernel := packed_invariant_tree(NaturalIncidence.Endpoint.plan.kernel)
noncomputable def code := compile_invariant_region(tree)
end EndpointRegion

namespace Controller.Readout
abbrev Tail := (List ℕ × List ℕ) × BlockFlow.Impl.Settings.Words.Param × ℕ × Engine.FixedGrid.Storage.Dynamic

def splitKeepPrep : Algorithm (fun x : Input => (x.1,x)) :=
  ((ClonePlan.plan Boundary.Input).first Tail).map (fun z => (z.1.1,z.1.2,z.2))
def splitOwnedPlan : Algorithm (fun x : Input => (split x,x)) :=
  (splitKeepPrep.thenDo (Split.plan.first Input)).thenDo
    ((NaturalIncidence.Endpoint.plan.first (List ℕ)).first Input)
noncomputable def splitTree : InvariantProgram splitOwnedPlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain Split.code Split.tree Input))
    (InvariantProgram.retain (EndpointRegion.code.first (List ℕ))
      (EndpointRegion.tree.first (List ℕ)) Input)

def prepareOwnedPlan : Algorithm prepare :=
  ((((splitOwnedPlan.thenDo headsPlan).thenDo loadPlan).thenDo responsePlan).thenDo pricePlan).map
    (fun z : ResponseFrame × List Engine.FixedGrid.Parts =>
      let x := z.1.1.1.1.2
      let d := z.1.1.1.1.1
      (((n x,m x,L x),x.2.1,d.1),((N x,(h x).1,(h x).2),x.1.2.2.1.1,z.1.2),
        (Boundary.S x.1,N x,α x*(h x).1,(h x).2),z.1.1.1.2,d.2,z.1.1.2,
        x.1.2.2.1.2,z.2))
noncomputable def prepareTree : InvariantProgram prepareOwnedPlan.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo (.thenDo splitTree (.infer _)) (.infer _)) (.infer _)) (.infer _)) (.infer _)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
noncomputable def prepareCode := compile_invariant_region(prepareTree)
end Controller.Readout

end BlockFlow.Impl.Finite.Outer.StageWords

namespace BlockFlow.Impl.Finite.Outer.ReadoutWords
open Engine MachineKit.Control
noncomputable def tree : InvariantProgram plan.kernel := packed_invariant_tree(plan.kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 16384 in
noncomputable def code := compile_invariant_region(tree)
end BlockFlow.Impl.Finite.Outer.ReadoutWords

namespace BlockFlow.Impl.Finite.Outer.StageWords
open Engine Engine.Library MachineKit.Control
namespace Controller.Readout
def ownedPlan : Algorithm output := prepareOwnedPlan.thenDo ReadoutWords.plan
noncomputable def tree : InvariantProgram ownedPlan.kernel :=
  .thenDo (.cached prepareCode prepareTree) (.cached ReadoutWords.code ReadoutWords.tree)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
noncomputable def code := compile_invariant_region(tree)
end Controller.Readout

namespace Controller.Refine.PointGuard
noncomputable def tree : InvariantProgram plan.kernel := .infer _
set_option maxHeartbeats 12000000 in
noncomputable def code := compile_invariant_region(tree)
end Controller.Refine.PointGuard
namespace Controller.Refine.SplitGuard
noncomputable def tree : InvariantProgram plan.kernel := .infer _
noncomputable def code := compile_invariant_region(tree)
end Controller.Refine.SplitGuard
namespace Controller.HeaderGuard
noncomputable def tree : InvariantProgram plan.kernel := .infer _
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
noncomputable def code := compile_invariant_region(tree)
end Controller.HeaderGuard
namespace Controller.RetryGuard
open Engine.FixedGrid.Storage
/-- The original header copy fee has a closed scalar formula in
its actual stored array lengths. Use this equation directly
so the compiler never unfolds the clone-plan record itself. -/
def copyFee (h : Retry.Header) : ℕ :=
  7*(h.1.1.1.1.2.1.length+h.1.1.1.1.2.2.1.length+h.1.1.1.1.2.2.2.length+
    h.1.1.1.2.length+h.1.1.2.1.1.length+h.1.1.2.1.2.length+h.1.1.2.2.length)+88

def physicalFee (h : Retry.Header) (r width s b : ℕ) :=
  r*(copyFee h + 2*(3*width+8+
    (1+(h.2.1*(1+(2*h.2.2.1+4)+5)+h.2.1+5+rawAttemptFee h h.2.1 s b))+3))+3

theorem physicalFee_eq (h : Retry.Header) (r width s b : ℕ) :
    physicalFee h r width s b=rawRetryFee h r width s b := by
  unfold physicalFee rawRetryFee
  rw [Retry.headerCloneWork_eq]
  rfl

def physicalPlan : Algorithm (fun x : Input => (x.1,ok x)) :=
  (rowPlan.map (fun z => (z.1.1,if z.2=1 ∧ paramOk z.1 ∧
    physicalFee z.1.1 (r z.1) (width z.1) (s z.1) (b z.1)≤budget z.1 then 1 else 0))).congr
      (fun x => by simp [physicalFee_eq,ok,feeOk])
noncomputable def tree : InvariantProgram physicalPlan.kernel := .infer _
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
noncomputable def code := compile_invariant_region(tree)
end Controller.RetryGuard

end BlockFlow.Impl.Finite.Outer.StageWords
