import MachineKit.Derive
open MachineKit Formalgo
namespace Choices

def charge (i x : ℕ) := i * x + x
def accrue (i x old : ℕ) := old + charge i x
def ledger (f : Update) : IOSpec Input (List ℕ) :=
  ⟨fun p ys => ys = run f p⟩
def counts : IOSpec Input (List ℕ) :=
  ⟨fun p ys => ys.length = p.2.length⟩

@[machine_rule] theorem implement (f : Update) : Refines (spec f) (ledger f) :=
  fun _ _ h => h

@[machine_rule] theorem requests : Refines (ledger accrue) counts := by
  intro p ys h
  change ys = run accrue p at h
  rw [h]
  exact trace_length _ _ _

derive_machine countBound for counts
#machine_check countBound

section
attribute [-machine_rule] implement
derive_machine compiled for spec accrue
derive_machine alternative for ledger accrue via compiled using implement accrue
attribute [local machine_rule] alternative
derive_machine reused for counts
#machine_check reused
end

-- A consumer who needs only the response count can use a cheaper implementation.
section
attribute [-machine_rule] requests
@[local machine_rule] theorem skip : Refines (spec (fun _ _ old => old)) counts := by
  intro p ys h
  change ys = run (fun _ _ old => old) p at h
  rw [h]
  exact trace_length _ _ _
derive_machine cheaper for counts
example : ∃ C : ℕ, (tdWordRAM [.less, .add, .sub]).SolvableWithin counts
    (fun p => C * length p) := cheaper
end
end Choices
