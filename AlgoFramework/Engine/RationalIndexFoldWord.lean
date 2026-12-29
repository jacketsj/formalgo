import Engine.RationalIndexFold

/-! The indexed accumulator's live rational words stay under the public
cap even when the input is malformed. The temporary arithmetic region
has its own checked range. A generic iteration invariant permits every
concrete read-only view to compose with the same guarded service. -/

namespace Engine.RationalWords.IndexFold
open MachineKit.Control

variable {P : Type} [Layout P]

private def liveInvariant (m i : Nat) (z : State P) : Prop :=
  SizeOK m z.1.1 ∧ SizeOK (2*m) z.1.2 ∧ z.2 < m+i

private theorem within_size {m c : Nat} {x : Words} (hm : 0 < m) (hc : c < m)
    (hx : Guard.within c x) : SizeOK (2*m) x := by
  have hcap : Guard.cap c ≤ m := max_le (by omega) hc.le
  have hnum := hx.1.trans hcap
  have hden := hx.2.trans hcap
  have h₁ := (FixedGrid.part_le_magnitude x.1).1.trans hnum
  have h₂ := (FixedGrid.part_le_magnitude x.1).2.trans hnum
  have h₁' : x.1.1 < 2*m := by omega
  have h₂' : x.1.2 < 2*m := by omega
  have hden' : x.2 < 2*m := by omega
  exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr h₁',
    SizeOK.nat_iff.mpr h₂'⟩, SizeOK.nat_iff.mpr hden'⟩

private theorem invariant_start {m : Nat} {z : State P} (h : SizeOK m z) :
    liveInvariant m 0 z := by
  obtain ⟨hstate, hi⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hparam, hacc⟩ := SizeOK.pair_iff.mp hstate
  exact ⟨hparam,hacc.widen (by omega),by simpa using SizeOK.nat_iff.mp hi⟩

private theorem invariant_step (term : P → Nat → Nat × Words) {m i : Nat} {z : State P}
    (h : liveInvariant m i z) : liveInvariant m (i+1) (frameNext term z) := by
  have hc := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp h.1).1
  have hflag := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp h.2.1).1
  have hs := within_size (by omega : 0 < m) hc (step_within term z.1.1 z.1.2 z.2)
  have hf := step_flag_le term z.1.1 z.1.2 z.2
  exact ⟨h.1,SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (hf.trans_lt hflag),hs⟩,by
    have hi := h.2.2
    change z.2+1 < m+(i+1)
    omega⟩

private theorem invariant_fits {m i : Nat} {z : State P} (h : liveInvariant m i z) :
    SizeOK ((Envelope.plus.thenDo (Envelope.linear 1)).eval m i) z := by
  change SizeOK (m+m+1*i) z
  exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨h.1.widen (by omega),h.2.1.widen (by omega)⟩,
    SizeOK.nat_iff.mpr (by have hi := h.2.2; omega)⟩

/-- The explicit invariant is valid for every source input, not only
bounded rational traces. It retains the original immutable layout. -/
def bound (term : P → Nat → Nat × Words) : IterationBound (body term) where
  cap := Envelope.plus.thenDo (Envelope.linear 1)
  inv := liveInvariant
  start := invariant_start
  step := by
    intro m i x y j hi hr
    obtain ⟨rfl,rfl⟩ := hr
    exact invariant_step term hi
  fits _ := invariant_fits

noncomputable def nextTree (term : P → Nat → Nat × Words) : InvariantProgram (nextPlan term).kernel :=
  .thenDo (.thenDo (.infer _) (Guard.cachedTree.first (Saved P))) (.infer _)

/-- Only the concrete input term projection and the indexed bound
must be compiled at an instantiation of this reusable tree. -/
noncomputable def tree (size : P → Nat) (term : P → Nat → Nat × Words) :
    InvariantProgram (controller size term) :=
  .thenDo (.thenDo (.infer _) (.loop (fun z => z.2 < length size z.1.1) (bound term)
    (.expand (expansion term) (nextTree term)))) (.infer _)

noncomputable def keepTree (size : P → Nat) (term : P → Nat → Nat × Words) :
    InvariantProgram (keepController size term) :=
  .thenDo (.thenDo (.infer _) (.loop (fun z => z.2 < length size z.1.1) (bound term)
    (.expand (expansion term) (nextTree term)))) (.infer _)

end Engine.RationalWords.IndexFold
