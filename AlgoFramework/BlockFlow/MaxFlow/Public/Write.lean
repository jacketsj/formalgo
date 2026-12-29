import BlockFlow.MaxFlow.Public.WriteBits
import BlockFlow.MaxFlow.Public.WriteConstants
import MachineKit.Certificate
import Engine.Wide.Transition

/-! # Charged ordinary-input adapter

Install the fixed program and configuration, allocate the binary
bank, and return the initial wide interpreter frame. The run-time
input includes only the exponent of the large natural-machine cap.
All table constants belong to the installed program. -/
namespace BlockFlow.MaxFlow.Public.Write
open Engine Engine.Wide MachineKit.Control Formalgo Formalgo.Lib.IR

abbrev Saved := List Nat × Nat × Nat

def begin (x : Input) : Nat × Input := (0,x)
def bankPrepare (x : Data) : Data × Nat × Nat := (x,L x.2,T x.2)
def tablePrepare (z : Saved) : Nat × Saved := (0,z)
def finish (z : List Nat × Saved) : VM.State :=
  let l := z.2.2.1
  let t := z.2.2.2
  ((t,0,0,l,t,z.1),z.2.1)

def output (p : Prog) (a : Nat) (x : Input) : VM.State :=
  ((T x,0,0,L x,T x,VM.table (MachineKit.Portable.flat p)),bank (a+2,x))

noncomputable def beginRegion : VerifiedRegion begin := verified_moving_action(begin)
noncomputable def bankPrepareRegion : VerifiedRegion bankPrepare := verified_moving_action(bankPrepare)
noncomputable def tablePrepareRegion : VerifiedRegion tablePrepare := verified_moving_action(tablePrepare)
noncomputable def finishRegion : VerifiedRegion finish := verified_moving_action(finish)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 4000000 in
noncomputable def region (p : Prog) (a : Nat) : VerifiedRegion (output p a) :=
  (((((beginRegion.thenDo ((scalarRegion (a+2)).first Input)).thenDo bankPrepareRegion).thenDo
    (bankRegion.first (Nat × Nat))).thenDo tablePrepareRegion).thenDo
    ((tableRegion (VM.table (MachineKit.Portable.flat p))).first Saved)).thenDo finishRegion

-- Sketch: The independent source packet proof identifies every
-- binary cell. Even a truncated tape or a zero width follows the
-- same fixed-stride source seed equation.
theorem output_exact (p : Prog) (a : Nat) (x : Input) :
    output p a x=
      ((T x,0,0,L x,T x,VM.table (MachineKit.Portable.flat p)),
        MachineKit.Wide.seed (L x) (T x)
          (Code.encode (Value := Nat) (graph x,(a+2,240,2^(W x)),bits x))) := by
  unfold output
  rw [bank_exact]
  rfl

-- Sketch: The bank is written once. Its coordinate scanning fee
-- and the construction-time constant table are charged separately.
theorem region_work (p : Prog) (a : Nat) (x : Input) :
    (region p a).plan.cost x=bankWork (a+2,x)+2*(VM.table (MachineKit.Portable.flat p)).length+8 := by
  unfold region
  rw [VerifiedRegion.thenDo_cost,VerifiedRegion.thenDo_cost,VerifiedRegion.thenDo_cost,
    VerifiedRegion.thenDo_cost,VerifiedRegion.thenDo_cost,VerifiedRegion.thenDo_cost]
  simp only [VerifiedRegion.first_cost,scalar_cost,table_cost]
  change 1+1+1+bankWork (a+2,x)+1+(2*(VM.table (MachineKit.Portable.flat p)).length+3)+1=_
  omega

-- Sketch: The fixed program contributes an input-independent
-- constant. All run-time work is bounded by the quadratic bit fee
-- times the public sparse graph/tape span.
theorem region_cost (p : Prog) (a : Nat) :
    ∃ C : Nat, ∀ x : Input,
      (region p a).plan.cost x≤C*(L x+1)^2*(T x+(edges x).length+(bits x).length+1) := by
  let K := 2*(VM.table (MachineKit.Portable.flat p)).length+8
  refine ⟨300+K,fun x=>?_⟩
  rw [region_work]
  change bankWork (a+2,x)+K≤_
  let H := (L x+1)^2*(T x+(edges x).length+(bits x).length+1)
  have hH : 0<H := by unfold H; positivity
  have h := bankWork_bound (a+2,x)
  change bankWork (a+2,x)≤300*(L x+1)^2*(T x+1) at h
  have hb : bankWork (a+2,x)≤300*H := by
    refine h.trans ?_
    unfold H
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hK : K≤K*H := Nat.le_mul_of_pos_right _ (by omega)
  change bankWork (a+2,x)+K≤(300+K)*(L x+1)^2*(T x+(edges x).length+(bits x).length+1)
  rw [Nat.mul_assoc,Nat.add_mul]
  exact Nat.add_le_add hb hK

end BlockFlow.MaxFlow.Public.Write
