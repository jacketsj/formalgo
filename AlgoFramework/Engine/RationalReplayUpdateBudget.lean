import Engine.RationalReplayUpdateWork

/-! # Near-linear physical work of a rounded update

The time bound multiplies the vertex/edge record count by a
linear function of the common input bit bound. It is valid on
malformed finite inputs as well as the verified rational trace.
-/

namespace Engine.RationalWords.ReplayUpdate
open Formalgo.Lib.IR

def fee (w : Nat) : Nat := 256*(w+1)+1024

-- Sketch: Bound the guarded service by the input cap's
-- logarithm. The final floor batch sees a code metric enlarged
-- by only three bits. Sum the uniform per-record allowances.
theorem cost_le_bits {x : Input} {w : Nat} (h : inputMetric x ≤ 2^w) :
    plan.cost x ≤ (edges x+vertices x+(old x).length+1)*fee w := by
  obtain ⟨hc,_,_,_⟩ := input_fields h
  have hc' : Guard.cap (cap x) ≤ 2^w := max_le (Nat.pow_pos (by decide)) hc
  have hl := Nat.log_mono_right (b := 2) hc'
  rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two,Nat.log2_two_pow] at hl
  let g := Guard.work (cap x,0,zero,zero)
  have hg : g ≤ 24*(w+1)+71 := by
    change 24*((Guard.cap (cap x)).log2+1)+71 ≤ _
    omega
  have hD := (input_fields h).2.1
  have hlogD := Nat.log_mono_right (b := 2) hD
  rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two,Nat.log2_two_pow] at hlogD
  let f := FloorGuard.work (cap x,grid x,zero)
  have hf : f ≤ 16*(2*w+4)+38 := by
    change 16*((grid x).log2+(Guard.cap (cap x)).log2+4)+38 ≤ _
    omega
  have hmcoef : 5*g+29 ≤ fee w := by unfold fee; omega
  have hncoef : 2*(g+4)+(f+4) ≤ fee w := by unfold fee; omega
  have hm := Nat.mul_le_mul_left (edges x) hmcoef
  have hn := Nat.mul_le_mul_left (vertices x) hncoef
  have hconst : 33 ≤ fee w := by unfold fee; omega
  have hs := cost_stages x
  change plan.cost x ≤ edges x*(5*g+29)+2*vertices x*(g+4)+28+
      vertices x*(f+4)+5 at hs
  rw [show 2*vertices x*(g+4) = vertices x*(2*(g+4)) by ring] at hs
  rw [Nat.mul_add] at hn
  simp only [Nat.add_mul,Nat.one_mul]
  omega

/-- Total price as a function of the physical input code. -/
def work (x : Input) : Nat :=
  (edges x+vertices x+(old x).length+1)*fee ((inputMetric x).log2+1)

theorem cost_le (x : Input) : plan.cost x ≤ work x :=
  cost_le_bits Nat.lt_log2_self.le

theorem solvesWork : plan.kernel.Solves (fun x y => y = output x) work :=
  solves.bound cost_le

open MachineKit.Control

set_option synthInstance.maxHeartbeats 200000 in
-- Instance search follows the retained input tuple and list length.
instance : Growth work := by
  unfold work fee edges vertices old
  infer_instance

attribute [charge_atom] work

end Engine.RationalWords.ReplayUpdate
