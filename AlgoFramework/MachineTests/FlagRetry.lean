import Engine.FlagRetrySeed
import Engine.DuplicateRows

/-!
# Checked retry with independently owned arrays

Return a tape slice when its leading word reaches the header
threshold. A second successful slice checks that the first answer
is retained. The compiled callback also supplies the output bound.
-/

namespace FlagRetryTest

open MachineKit.Control Engine Engine.FlagRetry

abbrev Header := List Nat
abbrev Input := SlicedRetry.Input Header

def call (x : Header × List Nat) : List Nat × Nat :=
  if x.1.getD 0 0 ≤ x.2.getD 0 0 then (x.2, 1) else (x.1, 0)

def a : Algorithm call :=
  Algorithm.branch (fun x : Header × List Nat => x.1.getD 0 0 ≤ x.2.getD 0 0)
    (Algorithm.act (fun x : Header × List Nat => (x.2, 1)))
    (Algorithm.act (fun x : Header × List Nat => (x.1, 0)))

def source := InvariantProgram.infer a.kernel
def code := compile_invariant_region(source)

theorem callback : a.kernel.Solves (fun x y => y = call x) (fun _ => 2) := a.correct

noncomputable def sizes : OutputBound call :=
  Classical.choice (code.outputBound callback)

def copy := Algorithm.duplicateRows Nat
noncomputable def tree := seededProgram copy a source sizes
  (Algorithm.appendRowsDefault Nat (fun _ => 0)) (k := 1) (fun _ => le_rfl)
def cost (x : Input) := x.2.1 * (7 * x.1.length + 4 + (3 * x.2.2.1 + 14)) + 3

theorem solves : (ownedPlan copy call a).kernel.Solves (fun x y => y = run call x) cost := by
  apply (ownedPlan copy call a).correct.bound
  intro x
  unfold cost
  rw [← Algorithm.duplicateRows_cost]
  apply owned_cost_le
  intro i
  change 3 * x.2.2.1 + 12 + 2 ≤ _
  omega

instance : Growth cost := by unfold cost; infer_instance
attribute [charge_atom] cost

set_option maxHeartbeats 5000000 in
-- Check the lifted callback and both allocations in the retry body.
build_word compiled from (compile_invariant_program(solves,tree))

#machine_check compiled

example : run call ([2], 3, 2, [0,4,2,3,4,9]) = ([2,3], 1) := by rfl
example : run call ([2], 2, 2, [0,4,0,7]) = ([2], 0) := by rfl
example : run call ([2], 0, 2, [1,8]) = ([], 0) := by rfl

end FlagRetryTest
