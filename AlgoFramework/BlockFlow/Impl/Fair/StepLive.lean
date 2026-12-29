import BlockFlow.Impl.Fair.StepMask
import BlockFlow.Impl.Fair.AdvanceLive

/-! # Restore every live field after one untrusted outer step

Across arbitrary encoded inputs, each changed rational is guarded,
mutable mask entries fit the same cap and fixed arrays do not change.
Only the counter needs an additional unit in the cap.
-/

namespace BlockFlow.Impl.Fair.StepWords
open Engine Engine.RationalWords MachineKit.Control

def active (x : Input) : AdvanceWords.Active :=
  (x.1.2.2.1.1,x.1.2.2.2.2,x.2.2)

def update (x : Input) (a : AdvanceWords.Active) : Input :=
  ((x.1.1,x.1.2.1,(a.1,x.1.2.2.1.2),x.1.2.2.2.1,a.2.1),x.2.1,a.2.2)

variable {M : Nat} {x : Input}

theorem active_size (h : SizeOK M x) : SizeOK M (active x) := by
  obtain ⟨hb,ht⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hm,hf⟩ := SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hb).2).2
  exact SizeOK.pair_iff.mpr ⟨(SizeOK.pair_iff.mp hm).1,
    SizeOK.pair_iff.mpr ⟨(SizeOK.pair_iff.mp hf).2,(SizeOK.pair_iff.mp ht).2⟩⟩

theorem update_size {a : AdvanceWords.Active} (h : SizeOK M x) (ha : SizeOK M a) :
    SizeOK M (update x a) := by
  obtain ⟨hb,ht⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hc,hrest⟩ := SizeOK.pair_iff.mp hb
  obtain ⟨hp,hrest⟩ := SizeOK.pair_iff.mp hrest
  obtain ⟨hm,hf⟩ := SizeOK.pair_iff.mp hrest
  obtain ⟨hm',ha'⟩ := SizeOK.pair_iff.mp ha
  obtain ⟨hf',hv⟩ := SizeOK.pair_iff.mp ha'
  exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hc,SizeOK.pair_iff.mpr
    ⟨hp,SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hm',(SizeOK.pair_iff.mp hm).2⟩,
      SizeOK.pair_iff.mpr ⟨(SizeOK.pair_iff.mp hf).1,hf'⟩⟩⟩⟩,
    SizeOK.pair_iff.mpr ⟨(SizeOK.pair_iff.mp ht).1,hv⟩⟩

theorem next_layout (x : Input) :
    next (ready (test x)) =
      (1,update x (AdvanceWords.output (routed (ready (test x))).1)) := rfl

theorem live (hm : 1 < M) (h : SizeOK M x) : SizeOK (M+1) (output x) := by
  rw [output,finish]
  split
  · exact SizeOK.pair_iff.mpr
      ⟨SizeOK.nat_iff.mpr (show 0 < M+1 by omega),h.widen (Nat.le_succ _)⟩
  · rw [next_layout]
    have ha := active_size h
    have hn := (SizeOK.list_iff.mp (SizeOK.pair_iff.mp ha).1).1
    have hc := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp h).1).1
    have hs := DynamicRoute.mask_live (ready (test x)).1 hm hn
    have hz := AdvanceWords.live (routed (ready (test x))).1 hm hc ha hs
    exact SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (show 1 < M+1 by omega),
      update_size (h.widen (Nat.le_succ _)) hz⟩

end BlockFlow.Impl.Fair.StepWords
