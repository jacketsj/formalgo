import Engine.Basic
import MachineKit.FunctionPlans

/-! A caller may compose a relational guarantee twice without proving
that the guarantee determines a unique answer. Each call still uses
the kernel underlying its guarantee. -/

namespace Bench.RelationalResults
open Engine

def goal (x y : Nat) := x ≤ y

theorem sub : (Kernel.act (fun x : Nat => x + 1)).Solves goal (fun _ => 1) :=
  Kernel.solves_act _ (fun _ => Nat.le_succ _)

noncomputable def twice (x : Nat) := sub.runsIn.result (sub.result x)

theorem ok (x : Nat) : x ≤ twice x :=
  le_trans (sub.result_spec _) (sub.runsIn.result_spec _)

build_all complete within (fun _ : Nat => 1) for twice from ok

end Bench.RelationalResults
