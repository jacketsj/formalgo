import MachineKit.FunctionPlans
/-! Two independent sizes catch a traversal moved under an output binder.
The charged bound is linear in their sum, including when one list is empty. -/
open Engine MachineKit.Control.Quote
namespace SharedResult

def output (x : List Nat × Nat) :=
  (x.2, bindValue (x.1.map (· + 1)) fun ys =>
    (List.range x.2).map (fun i => (ys[i]?).getD 0))

theorem correct (x : List Nat × Nat) : (output x).2.length = x.2 := by simp [output, bindValue]

build_all compiled within (fun x => x.1.length + x.2 + 1) for output from correct
#machine_check compiled.word
#machine_check compiled.integer
#machine_check compiled.real
end SharedResult
