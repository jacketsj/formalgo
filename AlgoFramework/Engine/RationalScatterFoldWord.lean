import Engine.RationalScatterFold
import MachineKit.RowChanges

/-! The sparse table controller has a uniform live-size invariant.
Every iteration keeps the graph and table length unchanged and
updates only a guarded-width row and the cursor.
-/

namespace Engine.RationalWords.ScatterFold
open MachineKit.Control

variable {P : Type} [Layout P]

private def liveInvariant (m i : Nat) (z : State P) : Prop :=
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
    SizeOK.nat_iff.mpr h₂⟩,SizeOK.nat_iff.mpr h₃⟩

private theorem invariant_start {m : Nat} {z : State P} (h : SizeOK m z) :
    liveInvariant m 0 z := by
  obtain ⟨hs,hi⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hp,ha⟩ := SizeOK.pair_iff.mp hs
  exact ⟨hp,ha.widen (by omega),by simpa using SizeOK.nat_iff.mp hi⟩

-- Sketch: The guard enforces the replacement row's size. A
-- fixed-width row replacement preserves the packed payload
-- length. The retained flag cannot increase.
private theorem invariant_step (term : P → Nat → Update) {m i : Nat} {z : State P}
    (h : liveInvariant m i z) : liveInvariant m (i+1) (frameNext term z) := by
  have hc := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp h.1).1
  obtain ⟨hf,ha⟩ := SizeOK.pair_iff.mp h.2.1
  have hr := within_size (by omega : 0 < m) hc (Guard.run_within (request term z))
  have hflag := (step_flag_le term z.1.1 z.1.2 z.2).trans_lt (SizeOK.nat_iff.mp hf)
  refine ⟨h.1,SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hflag,SizeOK.rowSet ha hr⟩,?_⟩
  have hi := h.2.2
  change z.2+1 < m+(i+1)
  omega

private theorem invariant_fits {m i : Nat} {z : State P} (h : liveInvariant m i z) :
    SizeOK ((Envelope.plus.thenDo (Envelope.linear 1)).eval m i) z := by
  change SizeOK (m+m+1*i) z
  exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨h.1.widen (by omega),h.2.1.widen (by omega)⟩,
    SizeOK.nat_iff.mpr (by have hi := h.2.2; omega)⟩

def bound (term : P → Nat → Update) : IterationBound (body term) where
  cap := Envelope.plus.thenDo (Envelope.linear 1)
  inv := liveInvariant
  start := invariant_start
  step := by
    intro m i x y j hi hr
    obtain ⟨rfl,rfl⟩ := hr
    exact invariant_step term hi
  fits _ := invariant_fits

noncomputable def nextTree (term : P → Nat → Update) :
    InvariantProgram (nextPlan term).kernel :=
  .thenDo (.thenDo (.infer _) (Guard.cachedTree.first (Saved P))) (.infer _)

noncomputable def tree (size : P → Nat) (term : P → Nat → Update) :
    InvariantProgram (controller size term) :=
  .thenDo (.thenDo (.infer _) (.loop (fun z => z.2 < length size z.1.1)
    (bound term) (.expand (expansion term) (nextTree term)))) (.infer _)

end Engine.RationalWords.ScatterFold
