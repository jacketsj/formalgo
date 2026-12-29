import Engine.FixedGridTrialBounds
import Engine.Call
import MachineKit.QuoteInvariantLoop

/-!
# Explicit controller boundary for the same flat numerical trial

The outer loop's deterministic call is specified by the actual
finite state transition and charged for its actual algorithm.
An expansion connects each call to the very same sampler and
selected-step plans. All input/output state, including the mutable
heap and column caches, is retained across the call. The source
result is still `flatTrial`.
-/

namespace Engine.FixedGrid.Storage
open Engine Formalgo Formalgo.Lib.IR MachineKit.Control

abbrev FlatLoopState := (FlatEnv × Mutable) × Nat

def flatLoopStart (x : FlatTrialInput) : FlatLoopState := (flatFrame x,0)
def flatLoopActive (z : FlatLoopState) : Prop := z.2 < z.1.1.1

def flatLoopNext (z : FlatLoopState) : FlatLoopState :=
  ((z.1.1,flatStep z.1.1 z.1.2 z.2),z.2+1)

def flatLoopAnswer (z : FlatLoopState) : Mutable := z.1.2

def flatIterationPlan : Algorithm flatLoopNext :=
  ((flatTickPlan.first (FlatEnv × Nat)).prepare
    (fun z : FlatLoopState => ((z.1.1,z.1.2,z.2),(z.1.1,z.2)))).map
      (fun y => ((y.2.1,y.1),y.2.2+1))

def flatLoopBody : Kernel FlatLoopState FlatLoopState :=
  Kernel.call flatLoopNext flatIterationPlan.cost

theorem flatLoopExpansion : Kernel.Expansion flatLoopBody flatIterationPlan.kernel 1 := by
  constructor
  intro x y k h
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨z,i,hr,rfl,hi⟩ := flatIterationPlan.correct x
  exact ⟨i,hr,by simp only [Nat.one_mul]; omega⟩

/-- The extra call boundary costs one abstract step per draw; the
composed certificate charges all actual substeps as before. -/
def flatControllerWork (x : FlatTrialInput) : Nat :=
  flatTrialWork x + x.1.1.length/2

instance flatControllerWorkGrowth : Growth flatControllerWork := by
  have h : Growth (fun x : FlatTrialInput => x.1.1.length/2) :=
    Growth.of_le (g := fun x : FlatTrialInput => x.1.1.length) (fun _ => Nat.div_le_self _ _)
  letI := h
  unfold flatControllerWork
  infer_instance

private theorem sum_plus_one (xs : List Nat) (f : Nat → Nat) :
    (xs.map fun i => f i+1).sum=(xs.map f).sum+xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
    omega

/-- The explicit mathematical controller has the same result as the
existing flat trial. Its cost is precisely paid by the flat-trial
source bound and an extra unit for each call boundary. -/
theorem flatControllerSolves :
    (invariantController flatLoopStart flatLoopActive flatLoopBody flatLoopAnswer).Solves
      (fun x y => y=flatTrial x) flatControllerWork := by
  intro x
  let L := x.1.1.length/2
  let frame := flatFrame x
  let I (z : FlatLoopState) : Prop :=
    z.1.1=frame.1 ∧ z.1.2=flatPrefix x z.2 ∧ z.2 ≤ L
  let fee (i : Nat) := Algorithm.rangeCallFee flatStep flatTickPlan frame i+1
  let credit (z : FlatLoopState) := (((List.range L).drop z.2).map fee).sum
  let cost (z : FlatLoopState) := flatIterationPlan.cost z+1
  have move (z : FlatLoopState) (hz : I z) (hg : flatLoopActive z) :
      flatLoopBody.Meets z (fun y => I y ∧ 1+cost z+credit y ≤ credit z) (cost z) := by
    have hi : z.2 < L := by unfold flatLoopActive at hg; rwa [hz.1] at hg
    apply Kernel.meets_call
    constructor
    · refine ⟨hz.1,?_,show z.2+1 ≤ L by omega⟩
      change flatStep z.1.1 z.1.2 z.2 = flatPrefix x (z.2+1)
      unfold flatPrefix
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,hz.1,hz.2.1]
      rfl
    · have hd := List.drop_eq_getElem_cons (l := List.range L)
        (i := z.2) (by simpa using hi)
      simp only [List.getElem_range] at hd
      have hcost : 1+cost z=fee z.2 := by
        unfold cost fee Algorithm.rangeCallFee
        change 1+(1+flatTickPlan.cost (z.1.1,z.1.2,z.2)+1+1)=
          flatTickPlan.cost (frame.1,flatPrefix x z.2,z.2)+3+1
        rw [hz.1,hz.2.1]
        omega
      unfold credit
      rw [hd,List.map_cons,List.sum_cons,hcost]
      rfl
  have hinit : I (flatLoopStart x) := by
    refine ⟨rfl,rfl,Nat.zero_le _⟩
  have hloop := Kernel.meets_loop_of_meets I credit cost move hinit
  have hfinal : ∀ z, I z ∧ ¬ flatLoopActive z → flatLoopAnswer z=flatTrial x := by
    intro z hz
    have he : z.2=L := by
      have hl : z.2 ≤ L := hz.1.2.2
      have hg := hz.2
      unfold flatLoopActive at hg
      rw [hz.1.1] at hg
      change ¬ z.2 < L at hg
      omega
    change z.1.2=flatTrial x
    rw [hz.1.2.1,he]
    rfl
  have hrun := (hloop.prepare flatLoopStart).map (goal := fun y => y=flatTrial x)
    flatLoopAnswer hfinal
  have hcost : credit (flatLoopStart x)+1+1+1 ≤ flatControllerWork x := by
    unfold credit fee flatLoopStart
    simp only [List.drop_zero,sum_plus_one,List.length_range]
    have h := flatTrialPlan_cost_bound x
    change 1+(((List.range L).map (Algorithm.rangeCallFee flatStep flatTickPlan frame)).sum+3)+1 ≤
      flatTrialWork x at h
    unfold flatControllerWork
    omega
  exact hrun.weaken (fun _ h => h) (by omega)

end Engine.FixedGrid.Storage
