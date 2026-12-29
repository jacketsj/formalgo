import Engine.RationalFloorFold
import MachineKit.RowChanges

/-! The floor guard gives the indexed update a uniform live-size
invariant even on malformed finite inputs. Each guard's quotient
and reducer are compiled separately, and the outer loop only
changes one fixed-width row, the success flag, and the cursor.
-/

namespace Engine.RationalWords.FloorFold
open MachineKit.Control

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
    liveInvariant m (i+1) (next z) := by
  have hc := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp h.1).1
  obtain ⟨hf,ha⟩ := SizeOK.pair_iff.mp h.2.1
  have hr := within_size (by omega : 0 < m) hc (FloorGuard.run_within (request z))
  have hflag : (step z.1.1 z.1.2 z.2).1 < 2*m :=
    (min_le_left _ _).trans_lt (SizeOK.nat_iff.mp hf)
  refine ⟨h.1,SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hflag,SizeOK.rowSet ha hr⟩,?_⟩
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
  .thenDo (.thenDo (.infer _) (FloorGuard.cachedTree.first State)) (.infer _)

noncomputable def tree : InvariantProgram controller :=
  .thenDo (.thenDo (.infer _) (.loop (fun z => z.2 < size z.1.1)
    bound (.expand expansion nextTree))) (.infer _)

set_option synthInstance.maxHeartbeats 200000 in
-- Growth search descends through the retained tuple.
instance : Growth work := by
  unfold work size FloorGuard.work Guard.cap
  dsimp only
  infer_instance

attribute [charge_atom] work

set_option maxHeartbeats 2000000 in
-- The nested guarded floor region retains the indexed table.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end Engine.RationalWords.FloorFold
