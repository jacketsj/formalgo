import BlockFlow.Impl.Fair.WeightLive
import Engine.RationalSweepLive

/-!
# A single live cap across all rounds

Only the original graph layout needs the initial cap. The running
state has fixed headroom for packed rows and local register inputs.
Every completed round restores that same headroom.
-/

namespace BlockFlow.Impl.Fair.WeightLoop

open Engine Engine.RationalWords MachineKit.Control

variable {M : Nat}

theorem mask_live (x : ResponseWords.Input) (hm : 1 < M) (hn : ResponseWords.count x < M) :
    SizeOK M (PrefixScan.mask (ResponseWords.output x).1) := by
  apply Sweep.live hm
  change ((ResponseWords.rows x).1.map Prod.snd).length < M
  rwa [List.length_map,ResponseWords.rows_length]

def liveCap (m : Nat) := 32*m + 32

def live (m : Nat) (x : State) :=
  SizeOK m x.1.2.1 ∧ SizeOK (liveCap m) x

set_option synthInstance.maxSize 8192 in
-- Only the static row counts and arithmetic cap need the original bound.
theorem static_bounds (s : Static) (h : SizeOK M s) :
    cap s < M ∧ rowCount s < M ∧ s.1.2.2.1 < M := by
  obtain ⟨hl,ht⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hr,hp⟩ := SizeOK.pair_iff.mp hl
  have hc := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hr).2).1
  have hu := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp ht).1).1
  have count (t : PotentialWords.Transpose) (h : SizeOK M t) :=
    SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp h).2).1
  exact ⟨SizeOK.nat_iff.mp hc,count _ hu,count _ hp⟩

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 2500000 in
-- Project the entire state once to bound all four new fields.
theorem live_step (x : State) (h : live M x) : live M (step x) := by
  obtain ⟨hc,hr,hn⟩ := static_bounds _ h.1
  have hM : 18 < liveCap M := by unfold liveCap; omega
  have hg : Guard.cap (cap x.1.2.1) < liveCap M := by unfold Guard.cap liveCap; omega
  have hl : 12*rowCount x.1.2.1 < liveCap M := by unfold liveCap; omega
  have hv : 1 < liveCap M := by omega
  obtain ⟨hcarry,hp⟩ := SizeOK.pair_iff.mp h.2
  obtain ⟨hk,hrest⟩ := SizeOK.pair_iff.mp hcarry
  obtain ⟨hs,hdata⟩ := SizeOK.pair_iff.mp hrest
  have hsum := (SizeOK.pair_iff.mp hdata).2
  obtain ⟨hparams,hi⟩ := SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hs).2
  have hrate := (SizeOK.pair_iff.mp hparams).2
  refine ⟨h.1,SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr
    ⟨SizeOK.nat_iff.mpr ((Nat.sub_le _ _).trans_lt (SizeOK.nat_iff.mp hk)),
      SizeOK.pair_iff.mpr ⟨hs,SizeOK.pair_iff.mpr ⟨?_,?_⟩⟩⟩,?_⟩⟩
  · exact mask_live (request x).1 hv (hn.trans_le (by unfold liveCap; omega))
  · exact ScatterFold.live ZipFold.size ZipFold.term (addition (reply (request x))) hg hsum
  · exact update_live (update (reply (request x))) hM hl hg hrate
      (signs_live (recordInput x) hv hl hi hp)

end BlockFlow.Impl.Fair.WeightLoop
