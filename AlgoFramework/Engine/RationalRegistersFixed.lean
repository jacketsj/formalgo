import Engine.RationalRegistersWord
import Engine.PlanAllocation

/-! Materialize a fixed arithmetic tape and its initial register fields
from a scalar input. Both small arrays are allocated and filled with
explicit charges before the shared register controller is invoked.
Tape entries are constants supplied by the caller's local formula. -/

namespace Engine.RationalWords.Registers.Fixed
open MachineKit.Control

variable {A : Type}
variable (cap : A → Nat) (nt nr : Nat) (instrAt : Nat → Instruction) (regAt : A → Nat → Words)

def seed (x : A) : Input :=
  ((cap x, nt, (List.range nt).map instrAt),(1,(List.range nr).map (regAt x)))

def tapePlan : Algorithm (fun x : A => (x,(List.range nt).map instrAt)) :=
  Algorithm.fillRows (fun _ : A => nt) (fun _ i => instrAt i)

def regPlan : Algorithm (fun x : A × List Instruction => (x,(List.range nr).map (regAt x.1))) :=
  Algorithm.fillRows (fun _ : A × List Instruction => nr) (fun x i => regAt x.1 i)

def seedPlan : Algorithm (seed cap nt nr instrAt regAt) :=
  ((tapePlan (A := A) nt instrAt).thenDo (regPlan nr regAt)).map
    (fun z => ((cap z.1.1,nt,z.1.2),(1,z.2)))

def program : Algorithm (fun x => output (seed cap nt nr instrAt regAt x)) :=
  (seedPlan cap nt nr instrAt regAt).thenDo ⟨controller,work,solves⟩

def charge (x : A) : Nat := 3*nt+4 + (3*nr+4) + 1 + nt*(Guard.work (cap x,0,zero,zero)+4)+3

theorem program_cost (x : A) : (program cap nt nr instrAt regAt).cost x ≤ charge cap nt nr x := by
  change (nt+1+(2*nt+3)) + (nr+1+(2*nr+3)) + 1 +
    nt*(Guard.work (cap x,0,zero,zero)+4)+3 ≤ _
  unfold charge
  omega

theorem program_solves : (program cap nt nr instrAt regAt).kernel.Solves
    (fun x y => y = output (seed cap nt nr instrAt regAt x)) (charge cap nt nr) :=
  (program cap nt nr instrAt regAt).correct.bound (program_cost cap nt nr instrAt regAt)

noncomputable def tree : InvariantProgram (program cap nt nr instrAt regAt).kernel :=
  .thenDo (.thenDo (.thenDo (.infer _) (.infer _)) (.infer _)) cachedTree

end Engine.RationalWords.Registers.Fixed
