import BlockFlow.Impl.Level.WordControllerLive
import MachineKit.IterationBound

/-! Compile the depth-first level controller. Resident fields keep one
fixed bound, and the cursor grows by at most the product of the two
fixed public dimensions on each transition. This additive envelope
avoids recursively enlarging word precision with every parent call. -/
namespace BlockFlow.Impl.Level.WordController
open Engine MachineKit.Control WordArena
open BlockFlow.Impl.CMGGame

def envelope : Envelope where
  eval M j := M+M*M*j
  mono := by
    intro m n i j hm hj
    exact Nat.add_le_add hm (Nat.mul_le_mul (Nat.mul_le_mul hm hm) hj)
  covers := by intro m j; omega
  small := by intro A _ f g hf hg; letI := hf; letI := hg; infer_instance

-- Sketch: The erased cursor and unchanged arrays inherit the
-- loader bound. The original cursor fits it as well.
theorem erase_initial {M : Nat} {s : State} (h : SizeOK M s) : Fields M s ∧ cursor s<M := by
  obtain ⟨hi,hs⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hc,hr⟩ := SizeOK.pair_iff.mp hi
  obtain ⟨hg,hr⟩ := SizeOK.pair_iff.mp hr
  obtain ⟨ht,hcur⟩ := SizeOK.pair_iff.mp hr
  have hcur' : cursor s<M := SizeOK.nat_iff.mp hcur
  have he : SizeOK M (WordVisit.erase (input s)) := SizeOK.pair_iff.mpr ⟨hc,SizeOK.pair_iff.mpr ⟨hg,SizeOK.pair_iff.mpr ⟨ht,SizeOK.nat_iff.mpr (by omega)⟩⟩⟩
  exact ⟨(fields_iff M s).mpr (SizeOK.pair_iff.mpr ⟨he,hs⟩),hcur'⟩

-- Sketch: Reinsert only the enlarged external cursor in the
-- already bounded retained frame.
theorem fits_cursor {M A : Nat} {s : State} (h : Fields M s) (hcur : cursor s<A) (hM : M≤A) : SizeOK A s := by
  have hs := SizeOK.pair_iff.mp (((fields_iff M s).mp h).widen hM)
  obtain ⟨hc,hr⟩ := SizeOK.pair_iff.mp hs.1
  obtain ⟨hg,hr⟩ := SizeOK.pair_iff.mp hr
  obtain ⟨ht,_⟩ := SizeOK.pair_iff.mp hr
  exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hc,SizeOK.pair_iff.mpr ⟨hg,SizeOK.pair_iff.mpr ⟨ht,SizeOK.nat_iff.mpr hcur⟩⟩⟩,hs.2⟩

def bound {node : WordVisit.NodeInput → WordVisit.NodeOutput} (hn : WordVisit.NodeLive node) (p : Algorithm node) : IterationBound (Kernel.call (step node) (price p)) where
  cap := envelope
  inv M j s := 1<M → Fields M s ∧ cursor s<M+M*M*j
  start := by intro M s hs hm; simpa using erase_initial hs
  step := by
    intro M j s y k hs hr hm
    obtain ⟨rfl,rfl⟩ := hr
    obtain ⟨hl,hcur⟩ := hs hm
    have hn' := graph_fits hl
    have ht' := T_fits hl
    have hmul := Nat.mul_le_mul hn'.le ht'.le
    have hstep := cursor_step hn (s := s)
    refine ⟨step_live hm hn hl,?_⟩
    rw [Nat.mul_succ]
    omega
  fits := by intro M j s hm h; exact fits_cursor (h hm).1 (h hm).2 (Nat.le_add_right ..)

set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000
noncomputable def initTree : InvariantProgram initPlan.kernel := .infer _
noncomputable def leafTree : InvariantProgram leafPlan.kernel := .thenDo (.thenDo (.infer _) (InvariantProgram.retain scatterCode scatterTree LeafSaved)) (.infer _)
noncomputable def takeTree : InvariantProgram takePlan.kernel := .thenDo (.infer _) (InvariantProgram.retain readCode readTree ReadSaved)
noncomputable def splitTree : InvariantProgram splitPlan.kernel := .thenDo (.thenDo (.thenDo (.infer _) (InvariantProgram.retain partitionCode partitionTree SplitSaved)) (.infer _)) (.infer _)
noncomputable def finishTree : InvariantProgram visitFinishPlan.kernel := .branch failed (.thenDo (.infer _) leafTree) splitTree

noncomputable def stepTree {node : WordVisit.NodeInput → WordVisit.NodeOutput} {p : Algorithm node} {limit : Nat}
    (c : Mobile p.kernel limit) (t : InvariantProgram p.kernel) : InvariantProgram (stepPlan p).kernel :=
  .branch simpleLeaf leafTree (.thenDo (.thenDo takeTree (.thenDo (.infer _) ((WordVisit.tree c t).first VisitedSaved))) finishTree)
noncomputable def runTree {node : WordVisit.NodeInput → WordVisit.NodeOutput} {p : Algorithm node} {limit : Nat}
    (hn : WordVisit.NodeLive node) (c : Mobile p.kernel limit) (t : InvariantProgram p.kernel) : InvariantProgram (controller p) :=
  .loop (Countdown.more fuel flag) (bound hn p) (.expand (Countdown.expand (stepPlan p) (step_price p)) (stepTree c t))
noncomputable def tree {node : WordVisit.NodeInput → WordVisit.NodeOutput} {p : Algorithm node} {limit : Nat}
    (hn : WordVisit.NodeLive node) (c : Mobile p.kernel limit) (t : InvariantProgram p.kernel) : InvariantProgram (plan p).kernel :=
  .thenDo (.thenDo initTree (runTree hn c t)) (.infer _)
end BlockFlow.Impl.Level.WordController
