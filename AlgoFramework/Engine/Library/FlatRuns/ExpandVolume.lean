import Engine.Library.FlatRuns.ExpandCorrect

/-! Querying every represented row exactly once visits precisely the
number of stored payload cells. The labeled encoding changes only
each cell's value, never its occurrence count. -/

namespace Engine.Library.FlatRuns.Expand
open Engine Engine.Library.FlatRuns

theorem volume_rows (B s : Nat) (rs : List (List Nat)) :
    volume (B,Segments.encode rs,rowQueries rs s)=rs.flatten.length := by
  have he : (output (B,Segments.encode rs,rowQueries rs s)).length =
      volume (B,Segments.encode rs,rowQueries rs s) := by
    rw [output_eq,expansion_length]
    rfl
  rw [← he,output_rows]
  clear he
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => simp [CSR.encodeRows,ih]

end Engine.Library.FlatRuns.Expand
