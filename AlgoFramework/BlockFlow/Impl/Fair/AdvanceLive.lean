import BlockFlow.Impl.Fair.AdvancePlan

/-! # Size bounds for untrusted cut and flow updates

Only the count can require an extra unit in the live state.
The guard clips rational outputs and both masks use the length
of the current cut, irrespective of the proposed mask's length.
-/

namespace BlockFlow.Impl.Fair
open Engine Engine.RationalWords MachineKit.Control

variable {M : Nat}

namespace UncrossWords

theorem bounded_read {xs : List Nat} (h : SizeOK M xs) (i : Nat) :
    Coordinates.read xs i < M := by
  obtain ⟨hl,hx⟩ := SizeOK.list_iff.mp h
  by_cases hi : i < xs.length
  · simpa [Coordinates.read,hi] using hx xs[i] (List.getElem_mem ..)
  · have hz : Coordinates.read xs i = 0 := by
      simp [Coordinates.read,List.getElem?_eq_none (by omega : xs.length ≤ i)]
    omega

theorem live (x : Input) (h : SizeOK M x.1.2.2.2) (g : SizeOK M x.2) :
    SizeOK M (output x) := by
  have hl : size x < M := (SizeOK.list_iff.mp h).1
  have aux (f : Nat → Nat) (hf : ∀ i, f i < M) :
      SizeOK M ((List.range (size x)).map f) := by
    refine SizeOK.list_iff.mpr ⟨by simpa using hl,?_⟩
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact hf j
  unfold output choose
  split
  · exact aux (low x) fun i => (min_le_left _ _).trans_lt (bounded_read h i)
  · exact aux (high x) fun i => max_lt (bounded_read h i) (bounded_read g i)

end UncrossWords

namespace AdvanceWords

theorem live (x : Input) (hm : 1 < M) (hc : x.1.1 < M)
    (ha : SizeOK M x.2.2) (hs : SizeOK M x.2.1.1.2) :
    SizeOK (M+1) (output x) := by
  obtain ⟨hcut,hrest⟩ := SizeOK.pair_iff.mp ha
  obtain ⟨hf,hrest⟩ := SizeOK.pair_iff.mp hrest
  obtain ⟨hv,hn⟩ := SizeOK.pair_iff.mp hrest
  have hn' := SizeOK.nat_iff.mpr (Nat.succ_lt_succ (SizeOK.nat_iff.mp hn))
  have inc := Nat.le_succ M
  unfold output
  split
  · have hg : Guard.cap x.1.1 < M := max_lt hm hc
    have hvalue : SizeOK M (Guard.run (loadFlow x).1).2.1 :=
      Registers.guard_size hg (Guard.run_within (loadFlow x).1)
    have hflow : SizeOK M (ZipFold.output (loadFlow x).2.1).2.2 :=
      ScatterFold.live ZipFold.size ZipFold.term (loadFlow x).2.1 hg hf
    exact SizeOK.pair_iff.mpr ⟨hcut.widen inc,SizeOK.pair_iff.mpr
      ⟨hflow.widen inc,SizeOK.pair_iff.mpr ⟨hvalue.widen inc,hn'⟩⟩⟩
  · have hmask := UncrossWords.live (loadCut x).1 hcut hs
    exact SizeOK.pair_iff.mpr ⟨hmask.widen inc,SizeOK.pair_iff.mpr
      ⟨hf.widen inc,SizeOK.pair_iff.mpr ⟨hv.widen inc,hn'⟩⟩⟩

end AdvanceWords

end BlockFlow.Impl.Fair
