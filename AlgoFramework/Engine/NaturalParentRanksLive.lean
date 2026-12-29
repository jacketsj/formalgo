import Engine.NaturalParentRanks
import MachineKit.RowChanges

/-! The global reusable scratch has fixed length. Each rank written
is a position in the supplied local list, and each mark is a bit. -/
namespace Engine.NaturalParentRanks
open MachineKit.Control

-- Sketch: Thread the number of consumed vertices through the mark
-- fold. Every written rank is strictly below the local list length.
theorem mark_live {M : Nat} (hm : 1<M) (x : Input) (h : SizeOK M x.2) (hn : x.1.length<M) : SizeOK M (mark x).2 := by
  have aux (is : List Nat) (s : State) (hs : SizeOK M s.2) (hi : s.1+is.length≤M) : SizeOK M (is.foldl markStep s).2 := by
    induction is generalizing s with
    | nil => exact hs
    | cons v is ih =>
      rw [List.foldl_cons]
      have hsi : s.1<M := by simp at hi; omega
      obtain ⟨ha,hb⟩ := SizeOK.pair_iff.mp hs
      apply ih
      · exact SizeOK.pair_iff.mpr ⟨SizeOK.set ha (SizeOK.nat_iff.mpr hm),SizeOK.set hb (SizeOK.nat_iff.mpr hsi)⟩
      · change s.1+1+is.length≤M
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hi
  exact aux _ _ h (by simpa using hn.le)

-- Sketch: Clearing modifies only one existing mark to zero.
theorem clear_live {M : Nat} (hm : 0<M) (x : Input) (h : SizeOK M x.2) : SizeOK M (clear x).2 := by
  have aux (is : List Nat) (s : Scratch) (hs : SizeOK M s) : SizeOK M (is.foldl clearStep s) := by
    induction is generalizing s with
    | nil => exact hs
    | cons v is ih => rw [List.foldl_cons]; exact ih _ (SizeOK.pair_iff.mpr ⟨SizeOK.set (SizeOK.pair_iff.mp hs).1 (SizeOK.nat_iff.mpr hm),(SizeOK.pair_iff.mp hs).2⟩)
  exact aux _ _ h

end Engine.NaturalParentRanks
