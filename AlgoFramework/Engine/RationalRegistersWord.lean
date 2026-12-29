import Engine.RationalRegisters
import MachineKit.RowChanges

/-! The finite register array changes only at one stored index per
instruction. A checked invariant retains the immutable tape and bounds
all register values even on malformed tapes and arithmetic failures. -/

namespace Engine.RationalWords.Registers
open MachineKit.Control

private def liveInvariant (m i : Nat) (z : State) : Prop :=
  SizeOK m z.1.1 ∧ SizeOK (2*m) z.1.2 ∧ z.2 < m+i

private theorem within_size {m c : Nat} {x : Words} (hm : 0 < m) (hc : c < m)
    (hx : Guard.within c x) : SizeOK (2*m) x := by
  have hcap : Guard.cap c ≤ m := max_le (by omega) hc.le
  have hnum := hx.1.trans hcap
  have hden := hx.2.trans hcap
  have h₁ : x.1.1 < 2*m := by have := (FixedGrid.part_le_magnitude x.1).1.trans hnum; omega
  have h₂ : x.1.2 < 2*m := by have := (FixedGrid.part_le_magnitude x.1).2.trans hnum; omega
  have h₃ : x.2 < 2*m := by omega
  exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr h₁,
    SizeOK.nat_iff.mpr h₂⟩, SizeOK.nat_iff.mpr h₃⟩

private theorem invariant_start {m : Nat} {z : State} (h : SizeOK m z) :
    liveInvariant m 0 z := by
  obtain ⟨hstate, hi⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hparam,hacc⟩ := SizeOK.pair_iff.mp hstate
  exact ⟨hparam,hacc.widen (by omega),by simpa using SizeOK.nat_iff.mp hi⟩

private theorem invariant_step {m i : Nat} {z : State} (h : liveInvariant m i z) :
    liveInvariant m (i+1) (Engine.IndexedController.next step z) := by
  have hc := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp h.1).1
  obtain ⟨hf,hs⟩ := SizeOK.pair_iff.mp h.2.1
  have hflag := SizeOK.nat_iff.mp hf
  have hv := Guard.run_within (request z.1.1 z.1.2 z.2)
  change Guard.within z.1.1.1 (Guard.run (request z.1.1 z.1.2 z.2)).2.1 at hv
  have hword := within_size (by omega : 0 < m) hc hv
  refine ⟨h.1,SizeOK.pair_iff.mpr ⟨?_,SizeOK.rowSet hs hword⟩,?_⟩
  · exact SizeOK.nat_iff.mpr ((min_le_left _ _).trans_lt hflag)
  · have hi := h.2.2
    change z.2+1 < m+(i+1)
    omega

private theorem invariant_fits {m i : Nat} {z : State} (h : liveInvariant m i z) :
    SizeOK ((Envelope.plus.thenDo (Envelope.linear 1)).eval m i) z := by
  change SizeOK (m+m+1*i) z
  exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨h.1.widen (by omega),h.2.1.widen (by omega)⟩,
    SizeOK.nat_iff.mpr (by have hi := h.2.2; omega)⟩

def bound : IterationBound body where
  cap := Envelope.plus.thenDo (Envelope.linear 1)
  inv := liveInvariant
  start := invariant_start
  step := by
    intro m i x y j hi hr
    obtain ⟨rfl,rfl⟩ := hr
    exact invariant_step hi
  fits _ := invariant_fits

noncomputable def nextTree : InvariantProgram nextPlan.kernel :=
  .thenDo (.thenDo (.infer _) (Guard.cachedTree.first Saved)) (.infer _)

noncomputable def tree : InvariantProgram controller :=
  .thenDo (.thenDo (.infer _) (.loop (fun z => z.2 < z.1.1.2.1)
    bound (.expand expansion nextTree))) (.infer _)

set_option synthInstance.maxSize 1024 in
instance : Growth work := by unfold work Guard.work Guard.cap; dsimp only; infer_instance
attribute [charge_atom] work

set_option maxHeartbeats 10000000 in
-- The guarded arithmetic runs inside a retained immutable tape and mutable register array.
set_option synthInstance.maxHeartbeats 2000000 in
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram controller := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end Engine.RationalWords.Registers
