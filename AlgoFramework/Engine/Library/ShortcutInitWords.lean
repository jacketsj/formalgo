import Engine.Library.ShortcutInitData
import Engine.Library.ShortcutStoreStepWord
import Engine.IndexedController
import Engine.Countdown
import MachineKit.Retain

/-! The initial reverse scan calls the same compiled
insertion as the ordinary shortcut store. Its one retained
cursor bounds the traversal without unrolling it. -/

namespace Engine.Library.ShortcutInitWords

open Engine Engine.FixedGrid MachineKit.Control ShortcutStoreWords

abbrev State := IndexedController.State Input Store

def selected (z : State) : Record := candidate z.1.1 (count z.1.1-1-z.2)
def candidateFrame (z : State) : State × Record := (z,selected z)
def isZero (x : State × Record) : Prop := amount x.2=0
instance (x : State × Record) : Decidable (isZero x) := inferInstanceAs (Decidable (_ = _))

def nextPlan : Algorithm (IndexedController.next step) :=
  ((Algorithm.branch isZero (Algorithm.act (fun x : State × Record => (x.1.1,x.1.2+1)))
    (((insertPlan.first (Input × Nat)).prepare (fun x : State × Record => ((x.1.1.2,x.2),x.1.1.1,x.1.2))).map
      (fun z => ((z.2.1,z.1),z.2.2+1)))).prepare candidateFrame).congr
    (by intro z; unfold candidateFrame isZero selected IndexedController.next step; dsimp only; split_ifs <;> rfl)

def fee (_ : State) : Nat := 7

def scanPlan : Algorithm (fun z : Input × Store => (z.1,(List.range (count z.1)).foldl (step z.1) z.2)) :=
  IndexedController.plan id count step fee id

def wordPlan : Algorithm output := allocatePlan.thenDo scanPlan

def wordWork (x : Input) : Nat := capacity x+9*n x+9*count x+8

theorem word_solves : wordPlan.kernel.Solves (fun x y => y = output x) wordWork := by
  apply wordPlan.correct.bound
  intro x
  change ((capacity x+1)+(3*n x+1)+(3*n x+1)+(3*n x+1)+1)+((List.range (count x)).map (fun _ => 9)).sum+3 ≤ _
  have hs (j : Nat) : ((List.range j).map (fun _ => 9)).sum = 9*j := by
    induction j with
    | zero => rfl
    | succ j ih => simp [List.range_succ,ih,Nat.mul_succ] <;> omega
  rw [hs]
  unfold wordWork
  omega

instance : Growth wordWork := by unfold wordWork capacity count n m pairBudget; infer_instance
attribute [charge_atom] wordWork

-- Sketch: Every candidate's raw orientation reads original
-- endpoints and amounts. Terminal addresses add at most
-- twice the fixed vertex count to its candidate index.
theorem candidate_live {M : Nat} (x : Input) (i : Nat) (hm : 1 < M) (hx : SizeOK M x) (hi : i < 3*M) :
    SizeOK (5*M+4) (candidate x i) := by
  obtain ⟨hn,hx⟩ := SizeOK.pair_iff.mp hx
  obtain ⟨hm',hx⟩ := SizeOK.pair_iff.mp hx
  obtain ⟨_,hx⟩ := SizeOK.pair_iff.mp hx
  obtain ⟨he,hx⟩ := SizeOK.pair_iff.mp hx
  obtain ⟨hf,hb⟩ := SizeOK.pair_iff.mp hx
  have hn' : n x < M := SizeOK.nat_iff.mp hn
  have hzero : SizeOK M ((0,0):Parts) := SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),SizeOK.nat_iff.mpr (by omega)⟩
  have huv : SizeOK M (Coordinates.read (ends x) i) := SizeOK.rowGet he hzero
  have hq : SizeOK M (Coordinates.read (flow x) i) := SizeOK.rowGet hf hzero
  have hb₁ : SizeOK M (Coordinates.read (imbalance x) (i-m x)) := SizeOK.rowGet hb hzero
  have hb₂ : SizeOK M (Coordinates.read (imbalance x) (i-m x-n x)) := SizeOK.rowGet hb hzero
  have hut : (Coordinates.read (ends x) i).1 < M := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp huv).1
  have huh : (Coordinates.read (ends x) i).2 < M := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp huv).2
  have hq₁ : (Coordinates.read (flow x) i).1 < M := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hq).1
  have hq₂ : (Coordinates.read (flow x) i).2 < M := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hq).2
  have hbs : (Coordinates.read (imbalance x) (i-m x)).2 < M := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hb₁).2
  have hbt : (Coordinates.read (imbalance x) (i-m x-n x)).1 < M := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hb₂).1
  unfold candidate edge source sink
  dsimp only
  split_ifs <;> simp only [SizeOK.pair_iff,SizeOK.nat_iff] <;> omega

def liveCap (m j : Nat) : Nat := 8*m+16+3*j

def extent : Envelope where
  eval := liveCap
  mono := by intro m n i j h h'; unfold liveCap; omega
  covers := by intro m i; unfold liveCap; omega
  small := by intro A _ f g hf hg; letI := hf; letI := hg; unfold liveCap; infer_instance

def inv (M i : Nat) (z : State) : Prop := SizeOK M z.1.1 ∧ SizeOK (liveCap M i) z.1.2 ∧ z.2 < M+i

-- Sketch: The original candidate input is read-only. Each
-- candidate fits a fixed multiple of its input bound;
-- allocation increases the store bound by at most two.
theorem inv_step {M i : Nat} {z : State} (h : inv M i z) : inv M (i+1) (IndexedController.next step z) := by
  have hm : 1 < M+2 := by omega
  have hx : SizeOK (M+2) z.1.1 := h.1.widen (by omega)
  have hn : n z.1.1 < M := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp h.1).1
  have hm' : m z.1.1 < M := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp h.1).2).1
  have hidx : count z.1.1-1-z.2 < 3*(M+2) := by unfold count; omega
  have hr := candidate_live _ _ hm hx hidx
  have hr' : SizeOK (liveCap M i) (selected z) := hr.widen (by unfold liveCap; omega)
  refine ⟨h.1,?_,?_⟩
  · change SizeOK (liveCap M (i+1)) (step z.1.1 z.1.2 z.2)
    unfold step
    dsimp only
    split
    · exact h.2.1.widen (by unfold liveCap; omega)
    · exact (insert_live _ _ (by unfold liveCap; omega) h.2.1 hr').widen (by unfold liveCap; omega)
  · have hh := h.2.2
    change z.2+1 < M+(i+1)
    omega

def bound : IterationBound (Kernel.call (IndexedController.next step) fee) where
  cap := extent
  inv := inv
  start := by
    intro M z h
    obtain ⟨hs,hi⟩ := SizeOK.pair_iff.mp h
    obtain ⟨hx,ha⟩ := SizeOK.pair_iff.mp hs
    exact ⟨hx,ha.widen (by unfold liveCap; omega),by simpa using SizeOK.nat_iff.mp hi⟩
  step := by intro M i z y j h hr; obtain ⟨rfl,rfl⟩ := hr; exact inv_step h
  fits := by
    intro M i z _ h
    change SizeOK (liveCap M i) z
    exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨h.1.widen (by unfold liveCap; omega),h.2.1⟩,SizeOK.nat_iff.mpr (by have := h.2.2; unfold liveCap; omega)⟩

noncomputable def nextTree : InvariantProgram nextPlan.kernel :=
  .thenDo (.infer _) (.branch isZero (.infer _)
    (.thenDo (.thenDo (.infer _) (InvariantProgram.retain insertCode insertTree (Input × Nat))) (.infer _)))

noncomputable def scanTree : InvariantProgram scanPlan.kernel :=
  .thenDo (.thenDo (.infer _) (.loop (fun z : State => z.2 < count z.1.1) bound
    (.expand (Countdown.expand nextPlan (fun _ => by change 7 ≤ 7; omega)) nextTree))) (.infer _)

noncomputable def allocateTree : InvariantProgram allocatePlan.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo (.infer _) (.infer _)) (.infer _)) (.infer _)) (.infer _)

set_option maxHeartbeats 12000000 in
-- The allocation is independent of the sparse candidate scan.
noncomputable def allocateCode := compile_invariant_region(allocateTree)

noncomputable def tree : InvariantProgram wordPlan.kernel := .thenDo (.cached allocateCode allocateTree) scanTree

set_option maxHeartbeats 30000000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
-- Compile the retained candidate loop and its actual insertion.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code word_solves)

end Engine.Library.ShortcutInitWords
