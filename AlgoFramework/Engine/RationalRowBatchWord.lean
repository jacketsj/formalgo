import Engine.RationalRowBatch
import MachineKit.RowChanges

/-! The nested row controller only changes a fixed-width result cell
and its cursor. The complete immutable graph remains in the retained
frame. The checked inner fold's arithmetic and storage envelope is
composed into the explicit outer invariant. -/

namespace Engine.RationalWords.RowBatch
open MachineKit.Control

variable {P R V : Type} [Inhabited R] [Layout P] [Layout R] [Layout (List R)] [Layout V]
variable (size : V → Nat) (term : V → Nat → Nat × Words)
variable (view : P → R → V) (restore : V → P) (post : R → Words → Service.Query)

private def liveInvariant (m i : Nat) (z : State P R) : Prop :=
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

private theorem invariant_start {m : Nat} {z : State P R} (h : SizeOK m z) :
    liveInvariant m 0 z := by
  obtain ⟨hstate, hi⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hparam,hacc⟩ := SizeOK.pair_iff.mp hstate
  exact ⟨hparam,hacc.widen (by omega),by simpa using SizeOK.nat_iff.mp hi⟩

private theorem invariant_step {m i : Nat} {z : State P R} (h : liveInvariant m i z) :
    liveInvariant m (i+1) (Engine.IndexedController.next (step size term view post) z) := by
  have hc := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp h.1).1
  have hs := within_size (by omega : 0 < m) hc (rowResult_within size term view post z.1.1 z.2)
  have hf := rowResult_flag_le size term view post z.1.1 z.2
  have hflag : SizeOK (2*m) (rowResult size term view post z.1.1 z.2).1 :=
    SizeOK.nat_iff.mpr (by omega)
  refine ⟨h.1,SizeOK.rowSet h.2.1 (SizeOK.pair_iff.mpr ⟨hflag,hs⟩),?_⟩
  have hi := h.2.2
  change z.2+1 < m+(i+1)
  omega

private theorem invariant_fits {m i : Nat} {z : State P R} (h : liveInvariant m i z) :
    SizeOK ((Envelope.plus.thenDo (Envelope.linear 1)).eval m i) z := by
  change SizeOK (m+m+1*i) z
  exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨h.1.widen (by omega),h.2.1.widen (by omega)⟩,
    SizeOK.nat_iff.mpr (by have hi := h.2.2; omega)⟩

def bound : IterationBound (body size term view post) where
  cap := Envelope.plus.thenDo (Envelope.linear 1)
  inv := liveInvariant
  start := invariant_start
  step := by
    intro m i x y j hi hr
    obtain ⟨rfl,rfl⟩ := hr
    exact invariant_step size term view post hi
  fits _ := invariant_fits

noncomputable def nextTree (hrestore : ∀ p r, restore (view p r) = p) :
    InvariantProgram (nextPlan size term view restore post hrestore).kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo (.infer _)
    ((IndexFold.keepTree size term).first (Saved R))) (.infer _))
    (Guard.cachedTree.first (Restore P R))) (.infer _)

noncomputable def tree (hrestore : ∀ p r, restore (view p r) = p) :
    InvariantProgram (controller size term view post) :=
  .thenDo (.thenDo (.infer _) (.loop (fun z => z.2 < z.1.1.2.2.1)
    (bound size term view post) (.expand (expansion size term view restore post hrestore)
      (nextTree size term view restore post hrestore)))) (.infer _)

end Engine.RationalWords.RowBatch
