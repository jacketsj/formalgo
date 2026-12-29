import BlockFlow.Impl.CMGSelector.FinishWords

/-! Compile both selector branches into a single retained
region. The original weight/projection arrays are moved
between local frames; only the active output cursors are
allocated by either branch. -/

namespace BlockFlow.Impl.CMGSelector.FinishWords

open Engine Engine.RationalWords MachineKit.Control
open PrefixWords (State)

instance : Growth work := by
  let c (z : State) := Guard.work (z.1.1,0,zero,zero)
  haveI : Growth c := by unfold c Guard.work Guard.cap; dsimp only; infer_instance
  letI : Growth (fun z : State => 200*(z.1.2.2.1+1)*(c z+1)) := by infer_instance
  exact Growth.of_le (g := fun z : State => 200*(z.1.2.2.1+1)*(c z+1)) (by
    intro z
    unfold work ParameterWords.work Registers.Fixed.charge ParameterWords.cap ThresholdWords.work RegisterBatch.buildWork
    change _ ≤ 200*(z.1.2.2.1+1)*(Guard.work (z.1.1,0,zero,zero)+1)
    rw [show (parameterPrepare z).1.1 = z.1.1 from rfl]
    dsimp only
    ring_nf
    omega)

attribute [charge_atom] work

noncomputable def parameterTree : InvariantProgram parameterPlan.kernel :=
  .thenDo (.infer _) (ParameterWords.tree.first ParamSaved)

noncomputable def thresholdTree : InvariantProgram thresholdPlan.kernel :=
  .thenDo (.infer _) (ThresholdWords.tree.first (Nat × Words))

noncomputable def assembleTree : InvariantProgram assemblePlan.kernel :=
  .thenDo (.thenDo (.infer _) (ThresholdAssemble.tree.first AssembleSaved)) (.infer _)

noncomputable def positiveTree : InvariantProgram positivePlan.kernel :=
  .thenDo (.thenDo parameterTree thresholdTree) assembleTree

noncomputable def zeroTree : InvariantProgram zeroPlan.kernel := .infer _

noncomputable def tree : InvariantProgram plan.kernel := .branch zeroEnergy zeroTree positiveTree

set_option maxHeartbeats 20000000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
-- Compile threshold construction and the final branch under
-- the same common retained machine layout.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.CMGSelector.FinishWords
