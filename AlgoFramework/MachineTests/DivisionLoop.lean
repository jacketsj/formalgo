import Engine.Library.DivisionLoopWord
import Engine.FixedGridRatioBatchWord

/-! Regression for stackless long division in composed regions and
batch calls. Zero denominator, smaller dividend and exact divisions
are included in the universally checked word specification. -/
namespace DivisionLoopTest
open Engine Engine.Library.DivisionLoop MachineKit.Control

#machine_check compiled
#machine_check Engine.FixedGrid.RatioBatch.compiled

def pairedPlan : Algorithm (fun x : (Nat × Nat) × (Nat × Nat) =>
    (x.1.1 / x.1.2, x.2.1 / x.2.2)) :=
  (quotient.first (Nat × Nat)).thenDo (quotient.second Nat)

def pairedWork (x : (Nat × Nat) × (Nat × Nat)) : Nat :=
  work x.1 + work x.2

instance : Growth pairedWork := by unfold pairedWork work; infer_instance

theorem pairedSolves : pairedPlan.kernel.Solves
    (fun x y => y = (x.1.1 / x.1.2, x.2.1 / x.2.2)) pairedWork := by
  apply pairedPlan.correct.bound
  intro x
  exact Nat.add_le_add (cost_le x.1) (cost_le x.2)

def pairedTree : InvariantProgram pairedPlan.kernel := .infer _

noncomputable def pairedCode := compile_invariant_region(pairedTree)

build_word pairedCompiled from (Mobile.certificate pairedCode pairedSolves)

#machine_check pairedCompiled

example : Engine.FixedGrid.RatioBatch.convert ([], 8) = [] := rfl
example : Engine.FixedGrid.RatioBatch.convert ([((3, 0), 2), ((3, 8), 3),
    ((4, 0), 0), ((0, 0), 3)], 8) = [(12, 0), (0, 13), (0, 0), (0, 0)] := rfl
example : pairedWork ((100, 3), (0, 5)) = 36 := rfl

end DivisionLoopTest
