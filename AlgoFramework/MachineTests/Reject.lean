import MachineKit.Derive
import CompilerLab.Work

/-! Fail closed on missing implementations, invalid updates, and ambiguous selections. -/
open MachineKit Formalgo
namespace Reject

def growth (_ _ old : ℕ) := old * old
/-- error: unsupported expression previous. Expected + or * over the two input arguments. -/
#guard_msgs in
derive_machine unbounded for spec growth

example (no : False) : ∃ C : ℕ, (tdWordRAM [.less,.add,.sub]).SolvableWithin
    (spec (fun i x old => old + i * x)) (fun p => C * length p) := by
  fail_if_success machine_store
  exact no.elim

def mystery : IOSpec ℕ ℕ := ⟨fun i o => o = i⟩
/-- error: no compiler or imported machine theorem for mystery -/
#guard_msgs in
derive_machine unknown for mystery

section
@[local machine_rule] theorem cycle : Refines mystery mystery := fun _ _ h => h
/-- error: cyclic machine rule Reject.cycle for mystery -/
#guard_msgs (drop info, error) in
derive_machine looped for mystery
@[local machine_rule] theorem other : Refines mystery mystery := fun _ _ h => h
/-- error: ambiguous machine rules for mystery: [Reject.cycle, Reject.other] -/
#guard_msgs in
derive_machine ambiguous for mystery
end

theorem abstractWork : (CompilerLab.Job.mk 5 1).Meets (fun k : ℕ => k = 5) 1 :=
  ⟨rfl, le_rfl⟩
-- Keep this diagnostic stable under both Lake and the standalone Lean checker.
set_option pp.unicode.fun false in
/-- error: expected a closed Formalgo SolvableWithin result, got { result := 5, work := 1 }.Meets (fun k => k = 5) 1 -/
#guard_msgs (whitespace := lax) in
#machine_check abstractWork
end Reject
