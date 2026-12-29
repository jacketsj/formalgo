import MachineKit.MovingRegion

/-! Regression for consuming an input array while returning a
distinct retained caller array. No traversal or copy is part
of the source operation. -/
namespace MachineKit.Control.MovingRegionRegression
open Engine

def plan : Algorithm (fun x : List ℕ × List ℕ => x.1) := Algorithm.act _
noncomputable def code := compile_moving_region(plan.kernel)

theorem solves : plan.kernel.Solves (fun x y=>y=x.1) (fun _=>1) := plan.correct
build_word compiled from (Mobile.certificate code solves)

end MachineKit.Control.MovingRegionRegression
