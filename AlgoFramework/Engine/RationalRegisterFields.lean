import Engine.RationalRegisterBatchWord

/-!
# Size lemmas for projected rational fields

Field selection and result observation preserve the input cap.
This covers absent records as well as valid word arrays.
-/

namespace Engine.RationalWords.RegisterBatch
open MachineKit.Control

theorem defaultFits {M : Nat} (h : 1 < M) : SizeOK M (default : Words) := by
  have hz := SizeOK.nat_iff.mpr (show 0 < M by omega)
  exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hz,hz⟩,hz⟩

theorem readFits {M : Nat} {a : Registers.Acc} (h : 1 < M)
    (ha : SizeOK M a) (i : Nat) : SizeOK M (Coordinates.read a.2 i) :=
  SizeOK.rowGet (SizeOK.pair_iff.mp ha).2 (defaultFits h)

end Engine.RationalWords.RegisterBatch
