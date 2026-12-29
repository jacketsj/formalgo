import Engine.Library.ShortcutPipeline
import MachineKit.Retain

/-! Compose all five actual shortcut regions in their
retained frames. The public cost depends only on the
original dimensions and the fixed logarithmic allowances. -/

namespace Engine.Library.ShortcutPipeline

open Engine Engine.Library MachineKit.Control

def R (x : Input) : Nat := m x+2*n x
def P (x : Input) : Nat := 2*R x*(Nat.clog 2 (n x)+1)
def H (x : Input) : Nat := 2*Nat.clog 2 (n x+2*P x+1)+2

def publicWork (x : Input) : Nat :=
  2*(n x).log2+2*(n x+2*P x+1).log2+16+
  (R x+2*P x+9*n x+9*R x+8)+
  ((2*H x+1)*(n x+2*P x)+H x+n x+2*P x+5)+
  ((4*n x+2*R x+9*P x+1)*(4*H x+96+2)+1)+
  3*n x+3*(R x+2*P x)+20

-- Sketch: All allocation and countdown budgets are computed
-- before inspecting any flow numerators. Reducing the
-- retained projections exposes only the public scalars.
theorem work_public (x : Input) : work x = publicWork x := rfl

set_option synthInstance.maxSize 8192 in
instance : Growth work := by
  haveI hn : Growth n := by unfold n; infer_instance
  haveI hm : Growth m := by unfold m; infer_instance
  haveI hr : Growth R := by unfold R; infer_instance
  haveI hcl : Growth (fun x : Input => Nat.clog 2 (n x)) :=
    Growth.of_le (g := n) (fun x => Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)
  haveI hp : Growth P := by unfold P; infer_instance
  haveI hd : Growth (fun x : Input => n x+2*P x+1) := by infer_instance
  haveI hh : Growth (fun x : Input => Nat.clog 2 (n x+2*P x+1)) :=
    Growth.of_le (g := fun x => n x+2*P x+1) (fun x => Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)
  haveI hH : Growth H := by unfold H; infer_instance
  letI : Growth publicWork := by unfold publicWork; infer_instance
  exact Growth.of_le (g := publicWork) (fun x => (work_public x).le)

attribute [charge_atom] work

noncomputable def dimensionsTree : InvariantProgram dimensionsPlan.kernel :=
  .thenDo (.infer _) (InvariantProgram.retain ShortcutControlWords.dimensionsCode ShortcutControlWords.dimensionsTree Input)
noncomputable def initialTree : InvariantProgram initialPlan.kernel :=
  .thenDo (.infer _) (InvariantProgram.retain ShortcutInitWords.code ShortcutInitWords.tree Saved)
noncomputable def seedTree : InvariantProgram seedPlan.kernel :=
  .thenDo (.infer _) (InvariantProgram.retain ShortcutControlWords.seedCode ShortcutControlWords.seedTree PruneSaved)
noncomputable def controlTree : InvariantProgram (controlPlan.first PruneSaved).kernel :=
  InvariantProgram.retain ShortcutControlWords.code ShortcutControlWords.tree PruneSaved
noncomputable def pruneTree : InvariantProgram prunePlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain ShortcutPruneWords.code ShortcutPruneWords.tree Counters)) (.infer _)

noncomputable def tree : InvariantProgram plan.kernel := .thenDo (.thenDo (.thenDo (.thenDo dimensionsTree initialTree) seedTree) controlTree) pruneTree

set_option maxHeartbeats 20000000 in
set_option synthInstance.maxSize 32768 in
set_option synthInstance.maxHeartbeats 2000000 in
-- Preserve each already compiled subprogram and retain only
-- the disjoint scalar or array fields used by later regions.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end Engine.Library.ShortcutPipeline
