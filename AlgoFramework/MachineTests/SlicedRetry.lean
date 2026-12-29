import Engine.SlicedRetrySpec
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-! The first positive row returns its payload. The remaining tape
has a different successful payload to check absorption. -/

namespace SlicedRetryTest

open Engine Engine.SlicedRetry

def call (x : Nat × List Nat) :=
  if x.1 ≤ x.2.getD 0 0 then (x.2.getD 1 0, true) else (0, false)

def testPlan : Algorithm call :=
  Algorithm.branch (fun x : Nat × List Nat => x.1 ≤ x.2.getD 0 0)
    (Algorithm.act (fun x : Nat × List Nat => (x.2.getD 1 0, true)))
    (Algorithm.act (fun _ => (0, false)))

example : run call (1, 3, 2, [0, 4, 1, 3, 1, 9]) = (3, true) := by rfl
example : run call (1, 2, 2, [0, 4, 0, 7]) = (0, false) := by rfl
example : run call (1, 0, 2, [1, 8]) = (0, false) := by rfl

theorem testSolves : (plan call testPlan).kernel.Solves (fun x y => y = run call x)
    (fun x => 1 + (x.2.1 * (3 * x.2.2.1 + 13) + 3) + 1) := by
  apply (solves call testPlan).bound
  intro x
  change 1 + (((List.range x.2.1).map (fun _ => 3 * x.2.2.1 + 8 + 2 + 3)).sum + 3) + 1 ≤ _
  rw [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul, Nat.cast_id]

set_option maxHeartbeats 4000000 in
-- Elaborate both the slice fill and the absorbing loop.
build_word compiled from testSolves

#machine_check compiled

end SlicedRetryTest
