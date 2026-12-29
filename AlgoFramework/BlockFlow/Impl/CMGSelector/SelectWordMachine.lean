import BlockFlow.Impl.CMGSelector.FinishWordMachine

/-! # Full physical RST cut selector

The retained moment/energy prefix and the physical threshold
branch form one guarded word-RAM region. Its source work is
linear in the active count and the cost of guarded scalar
arithmetic. The cut cursors are actual allocated row buffers.
-/

namespace BlockFlow.Impl.CMGSelector.SelectWords

open Engine Engine.RationalWords MachineKit.Control

abbrev Input := PrefixWords.Input
abbrev Output := FinishWords.Output

def output (x : Input) : Output := FinishWords.output (PrefixWords.output x)
def plan : Algorithm output := PrefixWords.plan.thenDo FinishWords.plan

def fee (x : Input) : Nat := PrefixWords.work x+FinishWords.work (x,1,zero,zero,zero,zero)

-- Sketch: Both selector prefix and final branch use the
-- same input guard cap and active count. The final budget
-- is independent of the actual mass, mean, and energies.
theorem solves : plan.kernel.Solves (fun x y => y = output x) fee := by
  intro x
  have h := PrefixWords.solves x
  have he := FinishWords.solves (PrefixWords.output x)
  change FinishWords.plan.kernel.Meets (PrefixWords.output x) _ (FinishWords.work (x,1,zero,zero,zero,zero)) at he
  exact h.thenDo (by rintro _ rfl; exact he)

instance : Growth fee := by
  let c (x : Input) := Guard.work (x.1,0,zero,zero)
  haveI : Growth c := by unfold c Guard.work Guard.cap; dsimp only; infer_instance
  letI : Growth (fun x : Input => 400*(x.2.2.1+1)*(c x+1)) := by infer_instance
  exact Growth.of_le (g := fun x : Input => 400*(x.2.2.1+1)*(c x+1)) (by
    intro x
    unfold fee PrefixWords.work FinishWords.work MomentWords.sumWork MomentWords.work EnergyWords.sumWork EnergyWords.work
      ParameterWords.work Registers.Fixed.charge ParameterWords.cap ThresholdWords.work RegisterBatch.buildWork
    rw [show (FinishWords.parameterPrepare (x,1,zero,zero,zero,zero)).1.1 = x.1 from rfl]
    dsimp only
    change _ ≤ 400*(x.2.2.1+1)*(Guard.work (x.1,0,zero,zero)+1)
    ring_nf
    omega)

attribute [charge_atom] fee

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.cached PrefixWords.code PrefixWords.tree) (.cached FinishWords.code FinishWords.tree)

set_option maxHeartbeats 20000000 in
-- Compose the two already compiled retained regions.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.CMGSelector.SelectWords
