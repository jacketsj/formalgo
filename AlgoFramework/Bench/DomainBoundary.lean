import Engine.Basic
import MachineKit.FunctionPlans

/-! This mathematical type already has ordinary list codes. Publishing a
theorem with a different representation must preserve the selected code
through every projection, leaving the default instances unchanged. -/
namespace Bench.DomainBoundary
open Engine

theorem count :
    (Kernel.act (fun x : List Nat × List Nat => x.1.length)).SolvesOn
      (Segments.domain Nat) (fun xs y => y = xs.length) (fun _ => 1) := by
  intro xs
  apply Kernel.meets_act
  exact Segments.encode_count xs

build_all grouped from count
#machine_check grouped.word
#machine_check grouped.integer
#machine_check grouped.real

def input := (Segments.domain Nat).prod (.id (Nat × Nat))

theorem entry :
    (Kernel.act (fun x : (List Nat × List Nat) × Nat × Nat =>
      Segments.get x.1 x.2.1 x.2.2)).SolvesOn input
        (fun x y => ∀ (i : x.2.1 < x.1.length) (j : x.2.2 < x.1[x.2.1].length),
          y = x.1[x.2.1][x.2.2]) (fun _ => 1) := by
  intro x
  apply Kernel.meets_act
  intro i j
  exact Segments.get_encode i j

build_all lookupResult from entry
#machine_check lookupResult.real

end Bench.DomainBoundary
