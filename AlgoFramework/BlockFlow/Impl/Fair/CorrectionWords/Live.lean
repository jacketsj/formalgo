import BlockFlow.Impl.Fair.CorrectionWords.Step
import Engine.RationalLiveTables
import Engine.RationalRegistersSafety

/-! # The correction state stays within one fixed bound

For arbitrary inputs, the balance scan overwrites cells of the
old demand. Accumulation overwrites cells of the old correction.
These two arrays and the scale change only through guarded replies.
-/

namespace BlockFlow.Impl.Fair.CorrectionWords
open Engine Engine.RationalWords MachineKit.Control WeightLoop

variable {M : Nat}

theorem demand_live (x : Balance.Saved) (hc : Guard.cap x.2.1 < M)
    (hb : SizeOK M x.2.2) : SizeOK M (Balance.output x).2.2 :=
  ScatterFold.live ZipFold.size ZipFold.term
    (Balance.align (Balance.scan (Balance.setup x))).1 hc hb

-- Sketch: Separate the three mutable fields. No bound on the
-- temporary solver reply is needed at the return boundary.
theorem update_live (x : Routed) (hm : 1 < M) (h : SizeOK M x.2) :
    SizeOK M (update x) := by
  obtain ⟨hr,ha⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hr,hb⟩ := SizeOK.pair_iff.mp hr
  obtain ⟨hbase,ha⟩ := SizeOK.pair_iff.mp ha
  obtain ⟨hh,ha⟩ := SizeOK.pair_iff.mp ha
  have hf := (SizeOK.pair_iff.mp ha).2
  have hc : Guard.cap x.2.2.2.1.2.2.1 < M :=
    max_lt hm (SizeOK.nat_iff.mp (SizeOK.pair_iff.mp
      (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hh).2).2).1)
  have hb' := demand_live (packed x).1 hc hb
  have hf' := ScatterFold.live ZipFold.size ZipFold.term (amended x).1 hc hf
  have hk := Registers.guard_size hc (Guard.run_within (halve (add (amended x))).1)
  exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hr,hb'⟩,SizeOK.pair_iff.mpr
    ⟨hbase,SizeOK.pair_iff.mpr ⟨hh,SizeOK.pair_iff.mpr ⟨hk,hf'⟩⟩⟩⟩

theorem live (x : Input) (hm : 1 < M) (h : SizeOK M x) : SizeOK M (output x) := by
  unfold output finish
  split
  · exact SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hm,update_live _ hm h⟩
  · exact SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (Nat.zero_lt_of_lt hm),h⟩

end BlockFlow.Impl.Fair.CorrectionWords
