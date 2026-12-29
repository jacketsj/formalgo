import Engine.Library.EulerWords.BinaryPass
import MachineKit.QuoteInvariantLoop

/-! Complete source controller for repeated physical binary
rounding passes. The original graph/CSR environment is retained
throughout. A public remaining-bit counter pays actual region
work per pass and prevents unbounded control on arbitrary data. -/

namespace Engine.Library.EulerWords.BinaryLoop
open Engine MachineKit.Control

abbrev State := ℕ × BinaryPass.Input

def bit (x : BinaryPass.Input) : BinaryPass.Input := (x.1,BinaryPass.output x)

def next (s : State) : State := (s.1-1,bit s.2)
def active (s : State) : Prop := 0 < s.1
def answer (s : State) : List Engine.FixedGrid.Parts := s.2.2
def output (s : State) : List Engine.FixedGrid.Parts := ((bit^[s.1]) s.2).2

/-- One actual complete bit retaining the countdown once. -/
def iterationPlan : Algorithm next :=
  ((BinaryPass.plan.first ℕ).prepare (fun s : State => (s.2,s.1))).map (fun z => (z.2-1,z.1))

-- Sketch: The region work and two constant frame operations.
theorem iterationPlan_cost (s : State) : iterationPlan.cost s≤BinaryPass.work s.2+2 := by
  change 1+BinaryPass.plan.cost s.2+1≤_
  have h := BinaryPass.plan_cost s.2
  omega

def body : Kernel State State := Kernel.call next iterationPlan.cost

/-- The call expands to the actual compiled binary bit region. -/
-- Sketch: The abstract call observes the same exact state
-- transition as the binary pass and pays its actual region fee.
theorem expansion : Kernel.Expansion body iterationPlan.kernel 1 := by
  constructor
  intro x y k h
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨z,i,hr,rfl,hi⟩ := iterationPlan.correct x
  exact ⟨i,hr,by simp only [Nat.one_mul]; omega⟩

def work (s : State) := s.1*(BinaryPass.work s.2+4)+3

-- Sketch: Every bit preserves the original environment and
-- actual signed-numerator array length.
theorem bit_work (x : BinaryPass.Input) : BinaryPass.work (bit x)=BinaryPass.work x := by
  unfold bit BinaryPass.work
  simp only [BinaryPass.output_length]

-- Sketch: A positive countdown step leaves exactly the same
-- final mathematical iterate as the original remaining bits.
theorem next_output (s : State) (h : active s) : output (next s)=output s := by
  unfold next output bit at *
  change ((bit^[s.1-1]) (bit s.2)).2=_
  rw [←Function.iterate_succ_apply,show (s.1-1).succ=s.1 by unfold active at h; omega]
  rfl

/-- The complete controller has its actual repeated bit result
and a deterministic all-path allowance. -/
-- Sketch: Maintain the bit-region work and final answer
-- throughout each call. Reserve the remaining number of
-- whole passes as credit and stop exactly at zero.
theorem solves :
    (invariantController id active body answer).Solves (fun x y => y=output x) work := by
  intro x
  let I (z : State) := output z=output x ∧ BinaryPass.work z.2=BinaryPass.work x.2
  let C := BinaryPass.work x.2+4
  let credit (z : State) := z.1*C
  let fee (z : State) := iterationPlan.cost z+1
  have move (z : State) (hz : I z) (hg : active z) :
      body.Meets z (fun y => I y ∧ 1+fee z+credit y≤credit z) (fee z) := by
    apply Kernel.meets_call
    constructor
    · exact ⟨(next_output z hg).trans hz.1,(bit_work z.2).trans hz.2⟩
    · have h := iterationPlan_cost z
      rw [hz.2] at h
      have hf : 1+fee z≤C := by unfold fee C; omega
      change 1+fee z+(z.1-1)*C≤z.1*C
      have he : z.1=z.1-1+1 := by unfold active at hg; omega
      conv => rhs; rw [he,Nat.add_mul,Nat.one_mul]
      omega
  have hinit : I x := ⟨rfl,rfl⟩
  have hloop := Kernel.meets_loop_of_meets I credit fee move hinit
  have hfinal : ∀ z, I z ∧ ¬active z → answer z=output x := by
    intro z hz
    have he : z.1=0 := by have := hz.2; unfold active at this; omega
    have hh := hz.1.1
    unfold output at hh
    rw [he,Function.iterate_zero,id_eq] at hh
    exact hh
  have hrun := (hloop.prepare id).map (goal := fun y => y=output x) answer hfinal
  exact hrun.weaken (fun _ h => h) (by unfold credit C work; omega)

attribute [charge_atom] work

instance : Growth work := by
  letI : Growth (fun x : State => BinaryPass.work x.2) := Growth.snd BinaryPass.work
  unfold work
  infer_instance

end Engine.Library.EulerWords.BinaryLoop
