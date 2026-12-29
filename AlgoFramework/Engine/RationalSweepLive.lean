import Engine.RationalSweep
import MachineKit.SizeLaws

/-! A sweep returns a binary flag and one binary mark per sorted entry.
The retained mask needs no bound on the temporary signed accumulator. -/

namespace Engine.RationalWords
open MachineKit.Control Engine.Library

namespace PrefixScan

def mask (s : State) := (s.1,s.2.2)

theorem step_live {M : Nat} (hm : 1 < M) {s : State} (hs : SizeOK M (mask s))
    (u : Item) (hu : u.2.1 ≤ 1) : SizeOK M (mask (step s u)) := by
  obtain ⟨hf,hl⟩ := SizeOK.pair_iff.mp hs
  have hf' := SizeOK.nat_iff.mp hf
  unfold mask step
  dsimp only
  refine SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (max_lt hf' ?_),SizeOK.set hl ?_⟩
  · split <;> omega
  · split
    · exact SizeOK.nat_iff.mpr hm
    · simp only [List.getD_eq_getElem?_getD]
      exact SizeOK.get hl (by omega)

theorem live {M : Nat} (hm : 1 < M) (x : Input) (hn : size x < M) :
    SizeOK M (mask (output x)) := by
  have hinit : SizeOK M (mask (start (size x))) := by
    refine SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by change 0 < M; omega),
      SizeOK.list_iff.mpr ⟨by simpa [start] using hn,?_⟩⟩
    intro v hv
    have h := (List.mem_replicate.mp hv).2
    omega
  have aux (is : List Nat) (s : State) (hs : SizeOK M (mask s)) :
      SizeOK M (mask ((is.map (entry x)).foldl step s)) := by
    induction is generalizing s with
    | nil => exact hs
    | cons i is ih =>
      apply ih
      apply step_live hm hs
      simp only [entry]
      split_ifs <;> decide
  exact aux _ _ hinit

end PrefixScan

theorem Sweep.live {M : Nat} (hm : 1 < M) (x : Sweep.Input) (hn : x.1.1.length < M) :
    SizeOK M (PrefixScan.mask (Sweep.output x)) := by
  apply PrefixScan.live hm
  simp only [PrefixScan.size,Sweep.sorted,Rank.Sort.output,
    (Radix.order_perm _ _ _ _).length_eq,List.length_range]
  simpa [Rank.Sort.len,Rank.Sort.table] using hn

end Engine.RationalWords
