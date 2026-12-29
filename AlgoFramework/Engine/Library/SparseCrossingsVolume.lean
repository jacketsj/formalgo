import Engine.Library.SparseCrossingsWord
import Engine.Library.SparseCrossingsRep

/-! The actual sparse membership and candidate passes visit exactly
the represented occurrence volumes. This counts repeated member and
incidence entries and preserves empty rows. -/

namespace Engine.Library.SparseCrossings
open Engine Engine.Library.FlatRuns

private theorem encoded_length (B s : Nat) (rs : List (List Nat)) :
    (CSR.encodeRows B s rs).length=rs.flatten.length := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => simp [CSR.encodeRows,ih]

theorem memberVolume_pack (N T : Nat) (rs inc : List (List Nat)) :
    memberVolume (pack N T rs inc)=rs.flatten.length := by
  rw [← member_length,memberStage_pack,encoded_length]

theorem candidateVolume_pack (N T : Nat) (rs inc : List (List Nat)) (hN : 0<N)
    (h : ∀ r∈rs, ∀ v∈r, v<N) (hi : ∀ r∈rs, ∀ v∈r, v < inc.length) :
    candidateVolume (pack N T rs inc)=(rawRows rs inc).flatten.length := by
  rw [← candidate_length,candidateStage_pack N T rs inc hN h hi,encoded_length]

end Engine.Library.SparseCrossings
