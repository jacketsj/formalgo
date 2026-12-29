import Engine.RationalResetPrefixScan

/-! The mutable prefix table remains bounded by the public rational
cap on every execution path, and its original allocation length is
preserved. Only the arithmetic temporaries live in the guarded
scalar region. -/

namespace Engine.RationalWords.ResetPrefixScan
open Engine MachineKit.Control

private def liveInvariant (m i : Nat) (z : State) : Prop :=
  SizeOK m z.1.1 ∧ SizeOK (2*m) z.1.2 ∧ z.2 < m+i

private theorem within_size {m c : Nat} {x : Words} (hm : 0 < m) (hc : c < m)
    (hx : Guard.within c x) : SizeOK (2*m) x := by
  have hcap : Guard.cap c ≤ m := max_le (by omega) hc.le
  have hn := hx.1.trans hcap
  have hd := hx.2.trans hcap
  have h₁ : x.1.1 < 2*m := by have := (FixedGrid.part_le_magnitude x.1).1.trans hn; omega
  have h₂ : x.1.2 < 2*m := by have := (FixedGrid.part_le_magnitude x.1).2.trans hn; omega
  have h₃ : x.2 < 2*m := by omega
  exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr h₁,
    SizeOK.nat_iff.mpr h₂⟩,SizeOK.nat_iff.mpr h₃⟩

private theorem invariant_start {m : Nat} {z : State} (h : SizeOK m z) :
    liveInvariant m 0 z := by
  obtain ⟨hs,hi⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hp,ha⟩ := SizeOK.pair_iff.mp hs
  exact ⟨hp,ha.widen (by omega),by simpa using SizeOK.nat_iff.mp hi⟩

private theorem invariant_step {m i : Nat} {z : State} (h : liveInvariant m i z) :
    liveInvariant m (i+1) (frameNext z) := by
  have hc := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp h.1).1
  obtain ⟨hf,ha⟩ := SizeOK.pair_iff.mp h.2.1
  obtain ⟨hp,ht⟩ := SizeOK.pair_iff.mp ha
  have hr := within_size (by omega : 0 < m) hc (Guard.run_within (request z))
  have hflag : min z.1.2.1 (Guard.run (request z)).1 < 2*m :=
    (min_le_left _ _).trans_lt (SizeOK.nat_iff.mp hf)
  refine ⟨h.1,SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hflag,SizeOK.pair_iff.mpr
    ⟨hr,SizeOK.rowSet ht hr⟩⟩,?_⟩
  have hi := h.2.2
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

noncomputable def scanTree : InvariantProgram controller :=
  .thenDo (.thenDo (.infer _) (.loop (fun z => z.2 < z.1.1.2.1) bound
    (.expand expansion nextTree))) (.infer _)

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.infer _) scanTree) (.infer _)

instance : Growth work := by unfold work Guard.work Guard.cap; infer_instance

set_option maxHeartbeats 10000000 in
-- Compile the allocated prefix scan using its explicit live-size invariant.
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end Engine.RationalWords.ResetPrefixScan
