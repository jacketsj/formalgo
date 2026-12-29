import BlockFlow.Ipm.Nonlinear.Words.Runtime.PrimalWords
import BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidualWords.Append
import MachineKit.VerifiedRegionWork
import MachineKit.VerifiedWord

/-! # Combined primal and price residual region
The primal scan borrows the original state. Reframe the same state
for the retained price scan and append, without duplicating a shared
array. All primitive frame changes have explicit constant charges. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.CombinedWords
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable

abbrev Input := PrimalWords.Input × PriceTable
abbrev Rest := PrimalTable × Parts × List Parts
abbrev PrimalOut := (PrimalWords.Input × List Parts) × PriceTable
abbrev Frame := ResidualWords.Append.AppendInput × Rest
abbrev PriceOut := (ResidualWords.Append.AppendInput × List Parts) × Rest

def reframe (x : PrimalOut) : Frame :=
  let p := x.1.1
  (((x.2,p.2.1,p.2.2.2.1),x.1.2),p.1,p.2.2.1,p.2.2.2.2)

def finish (x : PriceOut) : Input × List Parts :=
  let p := x.1.1.1
  (( (x.2.1,p.2.1,x.2.2.1,p.2.2,x.2.2.2),p.1),x.1.2)

def output (x : Input) : List Parts :=
  PrimalWords.output x.1++ResidualWords.output (x.2,x.1.2.1,x.1.2.2.2.1)

noncomputable def reframeRegion : VerifiedRegion reframe := verified_action(reframe)
noncomputable def finishRegion : VerifiedRegion finish := verified_action(finish)

noncomputable def composed := (((PrimalWords.region.first PriceTable).thenDo reframeRegion).thenDo
  (ResidualWords.Append.appendRegion.first Rest)).thenDo finishRegion

noncomputable def region : VerifiedRegion (fun x : Input => (x,output x)) := composed.congr (fun _ => rfl)

def work (x : Input) : Nat :=
  PrimalWords.work x.1+ResidualWords.Append.appendWork ((x.2,x.1.2.1,x.1.2.2.2.1),PrimalWords.output x.1)+2

theorem cost (x : Input) : region.plan.cost x=work x := by
  unfold region composed
  simp only [VerifiedRegion.congr_cost,VerifiedRegion.thenDo_cost,VerifiedRegion.first_cost]
  change PrimalWords.work x.1+1+ResidualWords.Append.appendWork ((x.2,x.1.2.1,x.1.2.2.2.1),PrimalWords.output x.1)+1=_
  unfold work
  omega

/-- The two existing region prices are charged at their actual
inputs, with exactly one additional event per frame permutation. -/
theorem cost_regions (x : Input) : region.plan.cost x =
    PrimalWords.region.plan.cost x.1+
      ResidualWords.Append.appendRegion.plan.cost ((x.2,x.1.2.1,x.1.2.2.2.1),PrimalWords.output x.1)+2 :=
  cost x

theorem work_eq (x : Input) : work x = PrimalWords.work x.1+
    ResidualWords.work (x.2,x.1.2.1,x.1.2.2.2.1)+
    3*(PrimalWords.count x.1+ResidualWords.count (x.2,x.1.2.1,x.1.2.2.2.1))+8 := by
  have h : (PrimalWords.output x.1).length=PrimalWords.count x.1 := by
    simp [PrimalWords.output,PrimalWords.count,PrimalTable.residuals]
  unfold work ResidualWords.Append.appendWork
  dsimp only
  rw [h]
  omega

/-- Exact agreement with the final checker's composed provider at
its supplied F estimate array. -/
theorem output_eq (P : PrimalTable) (pt : PriceTable) (n : Nat) (μ : Parts)
    (z : Mutable) (fs : List Parts) :
    output ((P,n,μ,z,fs),pt) =
      FinalCheck.withPrices pt n (FinalCheck.fromF P n μ (fun _ => fs)) z := rfl

theorem word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
  ⟨fun (x : Input) (y : Input × List Parts) => y=(x,output x)⟩ (fun x => C*total work x) := by
  obtain ⟨C,h⟩ := region.word
  refine ⟨C,?_⟩
  simpa only [show region.plan.cost=work from funext cost] using h
#machine_check word

end BlockFlow.Ipm.Nonlinear.Words.Runtime.CombinedWords
