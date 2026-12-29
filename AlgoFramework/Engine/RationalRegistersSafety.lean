import Engine.RationalRegisterLoad

/-! Width and length preservation for a register run, independent of
the caller's formula and tape contents. The live register array is
sized separately from temporary arithmetic intermediates. -/
namespace Engine.RationalWords.Registers
open MachineKit.Control

theorem guard_size {M c : Nat} {w : Words} (hc : Guard.cap c < M) (h : Guard.within c w) :
    SizeOK M w := by
  have h₁ := (FixedGrid.part_le_magnitude w.1).1.trans h.1
  have h₂ := (FixedGrid.part_le_magnitude w.1).2.trans h.1
  exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (h₁.trans_lt hc),
    SizeOK.nat_iff.mpr (h₂.trans_lt hc)⟩,SizeOK.nat_iff.mpr (h.2.trans_lt hc)⟩

theorem step_size {M : Nat} (p : Param) (s : Acc) (i : Nat) (hc : Guard.cap p.1 < M)
    (h : SizeOK M s) : SizeOK M (step p s i) := by
  obtain ⟨hf,hr⟩ := SizeOK.pair_iff.mp h
  have hw := guard_size hc (Guard.run_within (request p s i))
  exact SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr ((min_le_left _ _).trans_lt (SizeOK.nat_iff.mp hf)),
    SizeOK.rowSet hr hw⟩

theorem output_size {M : Nat} (x : Input) (hc : Guard.cap x.1.1 < M) (h : SizeOK M x.2) :
    SizeOK M (output x).2 := by
  have aux (is : List Nat) (s : Acc) (hs : SizeOK M s) :
      SizeOK M (is.foldl (step x.1) s) := by
    induction is generalizing s with
    | nil => exact hs
    | cons i is ih => exact ih _ (step_size x.1 s i hc hs)
  exact aux _ _ h

theorem output_length (x : Input) : (output x).2.2.length = x.2.2.length := by
  have aux (is : List Nat) (s : Acc) :
      (is.foldl (step x.1) s).2.length = s.2.length := by
    induction is generalizing s with
    | nil => rfl
    | cons i is ih => simp [ih,step]
  exact aux _ _

end Engine.RationalWords.Registers
