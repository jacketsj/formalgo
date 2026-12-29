import Engine.Library.ShortcutControlPlans
import Engine.Library.ShortcutStoreStepWord
import MachineKit.QuoteInvariantProgram
import MachineKit.WordDispatch
import MachineKit.Retain

/-! Execute the heap and store regions in the retained
shortcut frame, using the affine live-size invariant for
all countdown steps and malformed inputs. -/

namespace Engine.Library.ShortcutControlWords

open Engine Engine.Library MachineKit.Control

set_option synthInstance.maxSize 32768 in
instance : Growth fullWork := by unfold fullWork Countdown.work fuel counts fee; infer_instance
attribute [charge_atom] fullWork

def extent : Envelope where
  eval m k := m+2+k*(2*m+5)
  mono := by
    intro m n i j h hk
    exact Nat.add_le_add (Nat.add_le_add_right h 2) (Nat.mul_le_mul hk (by omega))
  covers := by intro m i; omega
  small := by intro A _ f g hf hg; letI := hf; letI := hg; infer_instance

def live (m k : Nat) (x : State) : Prop := x.1.1 < m ∧ SizeOK (extent.eval m k) x

def bound : IterationBound (Kernel.call step fee) where
  cap := extent
  inv := live
  start := by
    intro m x h
    exact ⟨SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp h).1).1,h.widen (by simp [extent])⟩
  step := by
    intro m k x y j h hr
    obtain ⟨rfl,rfl⟩ := hr
    refine ⟨by rw [step_depth]; exact h.1,?_⟩
    have hm : 1 < extent.eval m k := by change 1 < m+2+k*(2*m+5); omega
    exact (step_live x hm h.2).widen (by
      have hd := h.1
      change m+2+k*(2*m+5)+2*x.1.1+5 ≤ m+2+(k+1)*(2*m+5)
      rw [Nat.add_mul]
      omega)
  fits _ h := h.2

set_option synthInstance.maxSize 32768 in
noncomputable def pushTree : InvariantProgram pushPlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain HeapWords.pushCode HeapWords.pushTree Meta)) (.infer _)

set_option synthInstance.maxSize 32768 in
noncomputable def popTree : InvariantProgram popPlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain HeapWords.popCode HeapWords.popTree Meta)) (.infer _)

noncomputable def spliceStepTree : InvariantProgram spliceStepPlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain ShortcutStoreWords.spliceCode ShortcutStoreWords.spliceTree PairSaved)) (.infer _)

noncomputable def inspectedTree : InvariantProgram inspectedPlan.kernel :=
  .branch _ (.infer _) (.branch _ (.infer _) (.branch _ (.infer _) (.branch _ (.infer _)
    (.branch _ (.infer _) (.branch _ spliceStepTree (.infer _))))))

noncomputable def inspectTree : InvariantProgram inspectPlan.kernel :=
  .thenDo (.thenDo (.infer _)
    (InvariantProgram.retain ShortcutStoreWords.readBothCode ShortcutStoreWords.readBothTree InspectSaved))
    (.infer _)

noncomputable def pairTree : InvariantProgram pairPlan.kernel := .thenDo inspectTree inspectedTree

noncomputable def plainTree : InvariantProgram plainPlan.kernel :=
  .branch _ (.infer _) (.branch _ (.infer _) (.branch _ pairTree (.branch _ (.infer _) (.infer _))))

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 32768 in
-- Compile the plain dispatch branch independently before enclosing in the countdown loop.
private noncomputable def plainCode := compile_invariant_region(plainTree)

set_option synthInstance.maxSize 32768 in
noncomputable def stepTree : InvariantProgram stepPlan.kernel :=
  .thenDo (.infer _) (.branch _ (.thenDo (.infer _) pushTree)
    (.branch _ (.thenDo (.infer _) popTree) (.thenDo (.infer _) (.cached plainCode plainTree))))

set_option synthInstance.maxSize 32768 in
noncomputable def tree : InvariantProgram controllerFull :=
  .loop (Countdown.more fuel flag) bound (.expand (Countdown.expand stepPlan step_cost) stepTree)

set_option maxHeartbeats 16000000 in
set_option synthInstance.maxHeartbeats 3000000 in
set_option synthInstance.maxSize 32768 in
-- Compose the cached heap, store, and plain branches inside the countdown loop.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code full_solves)

end Engine.Library.ShortcutControlWords
