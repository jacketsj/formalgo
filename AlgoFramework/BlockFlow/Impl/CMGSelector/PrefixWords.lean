import BlockFlow.Impl.CMGSelector.MomentSumWord
import BlockFlow.Impl.CMGSelector.EnergySumWord

/-! # Retained selector mean and energy prefix

The two ordered reductions and guarded mean evaluation compose
without copying the original weight, projection, or active list.
Only the scalar mass, mean and energies are retained as new
fields, with the accumulated success flag.
-/

namespace BlockFlow.Impl.CMGSelector.PrefixWords

open Engine Engine.RationalWords MachineKit.Control

abbrev Input := MomentWords.Input
abbrev Moments := RegisterSum.Output MomentWords.Param Nat
abbrev Mean := Input × Nat × Words × Words
abbrev State := Input × Nat × Words × Words × Words × Words
abbrev EnergyFrame := EnergyWords.Input × Nat × Words
abbrev EnergyOut := RegisterSum.Output EnergyWords.Param Nat × Nat × Words

def meanPrepare (z : Moments) : Guard.Input × (Input × Nat × Words) :=
  ((z.1.1,4,z.2.2.2,z.2.2.1),z.1,z.2.1,z.2.2.1)

def meanFinish (z : Service.Reply × (Input × Nat × Words)) : Mean :=
  (z.2.1,min z.1.1 z.2.2.1,z.2.2.2,z.1.2.1)

def mean (z : Moments) : Mean := meanFinish (Guard.run (meanPrepare z).1,(meanPrepare z).2)

def meanPlan : Algorithm mean :=
  ((Guard.plan.first (Input × Nat × Words)).prepare meanPrepare).map meanFinish

def energyPrepare (z : Mean) : EnergyFrame :=
  ((z.1.1,(z.1.2.1.1,z.1.2.1.2,z.2.2.2),z.1.2.2),z.2.1,z.2.2.1)

def energyFinish (z : EnergyOut) : State :=
  let x := z.1.1
  let s := z.1.2
  ((x.1,(x.2.1.1,x.2.1.2.1),x.2.2),min z.2.1 s.1,z.2.2,x.2.1.2.2,s.2.1,s.2.2)

def energy (z : Mean) : State :=
  let a := energyPrepare z
  energyFinish (EnergyWords.sums a.1,a.2)

def energyPlan : Algorithm energy :=
  ((EnergyWords.sumPlan.first (Nat × Words)).prepare energyPrepare).map energyFinish

def output (x : Input) : State := energy (mean (MomentWords.sums x))
def plan : Algorithm output := (MomentWords.sumPlan.thenDo meanPlan).thenDo energyPlan

def work (x : Input) : Nat := MomentWords.sumWork x + Guard.work (x.1,0,zero,zero)+4+
  EnergyWords.sumWork (x.1,(x.2.1.1,x.2.1.2,zero),x.2.2)

-- Sketch: The moment and energy reductions use the same
-- public active count and guard cap. The intervening scalar
-- quotient pays one guarded call and two framing actions.
theorem solves : plan.kernel.Solves (fun x y => y = output x) work := by
  intro x
  let z := MomentWords.sums x
  let μ := mean z
  have hk : (MomentWords.sums x).1 = x := rfl
  have hmean : meanPlan.kernel.Meets z (fun a => a = μ) (Guard.work (x.1,0,zero,zero)+2) := by
    apply (meanPlan.correct z).weaken (fun _ h => h)
    change 1+Guard.plan.cost (meanPrepare z).1+1 ≤ _
    have h := Guard.plan_cost (meanPrepare z).1
    change Guard.plan.cost (meanPrepare z).1 ≤ Guard.work (x.1,0,zero,zero) at h
    omega
  let a := energyPrepare μ
  have he : energyPlan.kernel.Meets μ (fun b => b = output x)
      (EnergyWords.sumWork (x.1,(x.2.1.1,x.2.1.2,zero),x.2.2)+2) := by
    obtain ⟨out,k,hr,hy,hk⟩ := EnergyWords.sumSolves a.1
    subst out
    change (Kernel.act energyPrepare |>.thenDo (EnergyWords.sumPlan.kernel.first (Nat × Words)) |>.thenDo
      (Kernel.act energyFinish)).Meets μ _ _
    refine ⟨output x,1+k+1,?_,rfl,?_⟩
    · refine ⟨(EnergyWords.sums a.1,a.2),1+k,1,?_,?_,rfl⟩
      · exact ⟨a,1,k,⟨rfl,rfl⟩,⟨hr,rfl⟩,rfl⟩
      · exact ⟨rfl,rfl⟩
    · change k ≤ EnergyWords.sumWork (x.1,(x.2.1.1,x.2.1.2,zero),x.2.2) at hk
      omega
  have h := (MomentWords.sumSolves x).thenDo (by rintro _ rfl; exact hmean)
  exact (h.thenDo (by rintro _ rfl; exact he)).weaken (fun _ hy => hy) (by unfold work; omega)

instance : Growth work := by
  let c (x : Input) := Guard.work (x.1,0,zero,zero)
  haveI : Growth c := by unfold c Guard.work Guard.cap; dsimp only; infer_instance
  letI : Growth (fun x : Input => 100*(x.2.2.1+1)*(c x+1)) := by infer_instance
  exact Growth.of_le (g := fun x : Input => 100*(x.2.2.1+1)*(c x+1)) (by
    intro x
    unfold work MomentWords.sumWork MomentWords.work EnergyWords.sumWork EnergyWords.work RegisterBatch.buildWork
    dsimp only
    change _ ≤ 100*(x.2.2.1+1)*(Guard.work (x.1,0,zero,zero)+1)
    ring_nf
    omega)
attribute [charge_atom] work

noncomputable def meanTree : InvariantProgram meanPlan.kernel :=
  .thenDo (.thenDo (.infer _) (Guard.cachedTree.first (Input × Nat × Words))) (.infer _)

noncomputable def energyTree : InvariantProgram energyPlan.kernel :=
  .thenDo (.thenDo (.infer _) (EnergyWords.sumTree.first (Nat × Words))) (.infer _)

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.cached MomentWords.sumCode MomentWords.sumTree) meanTree) energyTree

set_option maxHeartbeats 20000000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
-- The two active scans and intervening guarded mean are
-- compiled as one retained prefix region.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.CMGSelector.PrefixWords
