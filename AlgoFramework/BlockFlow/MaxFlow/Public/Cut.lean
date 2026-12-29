import BlockFlow.MaxFlow.Return.Spec
import Engine.Library.FlagFilter
import MachineKit.VerifiedMoving
import MachineKit.VerifiedRegionWork
import Formalgo.Algorithms.Flow.LLMUnchecked.MaxFlowSpec

/-! # Convert sparse marks into the public list of source labels

Only entries of the inverse dictionary with nonzero corresponding
marks are retained. A missing mark reads as zero, so padding is
discarded. Rejected results have flag zero.
-/
namespace BlockFlow.MaxFlow.Public
open Engine Engine.Library MachineKit.Control Formalgo Formalgo.Lib.IR

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 16384

namespace Cut
open Formalgo.Algorithms.MaxFlow

def mask (x : FlagFilter.Input) (i : ℕ) :=
  if Coordinates.read x.2 i = 0 then 1 else 0

def packed (x : FlagFilter.Input) :=
  (x.1, (List.range x.1.length).map (mask x))

def labels (x : FlagFilter.Input) := FlagFilter.output (packed x)

def flags : Algorithm packed :=
  (Algorithm.fillRows (fun x : FlagFilter.Input => x.1.length) mask).map (fun z => (z.1.1,z.2))

noncomputable def flagCode := compile_invariant_region(InvariantProgram.infer flags.kernel)
noncomputable def filterCode := compile_invariant_region(InvariantProgram.infer FlagFilter.plan.kernel)

def maskWork (x : FlagFilter.Input) := 3*x.1.length+5
instance : Growth maskWork := by unfold maskWork; infer_instance

noncomputable def selectRegion : VerifiedRegion labels :=
  let a := VerifiedRegion.ofBound flags flagCode
    maskWork (fun x => by
      unfold maskWork
      change (x.1.length+1)+(2*x.1.length+3)+1 ≤ _
      omega)
  a.thenDo (VerifiedRegion.ofBound FlagFilter.plan filterCode FlagFilter.work FlagFilter.plan_cost)

abbrev Payload := ℕ × ℕ × List ℕ
def stage (y : Return.Output) : FlagFilter.Input × Payload :=
  ((y.2.2.2.2,y.2.2.2.1),if y.1 = 1 then 1 else 0,y.2.1,y.2.2.1)

def finish (x : List ℕ × Payload) : Output := (x.2.1,x.2.2.1,x.2.2.2,x.1)
def output (y : Return.Output) := finish (labels (stage y).1,(stage y).2)

noncomputable def region : VerifiedRegion output :=
  ((verified_moving_action(stage)).thenDo (selectRegion.first Payload)).thenDo
    (verified_moving_action(finish))

theorem work (y : Return.Output) :
    region.plan.cost y = 9*y.2.2.2.2.length+18 := by
  change 1 + (3*y.2.2.2.2.length+5 + (6*y.2.2.2.2.length+11)) + 1 = _
  omega

-- Sketch: Filter over the inverse dictionary. The mark array can
-- be shorter but the dictionary always covers all live marks.
theorem mem (ls ms : List ℕ) (h : ms.length ≤ ls.length) (v : ℕ) :
    v ∈ labels (ls,ms) ↔
      ∃ i : Fin ms.length, ms.getD i.val 0 ≠ 0 ∧ ls.getD i.val 0 = v := by
  rw [labels,FlagFilter.output_eq]
  simp only [packed,List.mem_map,List.mem_filter,List.mem_range,FlagFilter.keep]
  constructor
  · rintro ⟨i,⟨hi,hk⟩,hv⟩
    have hn : ms.getD i 0 ≠ 0 := by
      simpa [Coordinates.read,hi,mask,List.getD] using hk
    have hm : i < ms.length := by
      by_contra! hf
      simp [List.getD,List.getElem?_eq_none hf] at hn
    exact ⟨⟨i,hm⟩,hn,hv⟩
  · rintro ⟨i,hm,hv⟩
    have hi := i.isLt.trans_le h
    refine ⟨i.val,⟨hi,?_⟩,hv⟩
    simpa [Coordinates.read,hi,mask,List.getD] using hm

end Cut
end BlockFlow.MaxFlow.Public
