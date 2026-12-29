import BlockFlow.Impl.BuildWords.RecordSpecs

/-! The two ordinary bucket views select fibers of the ordered entry
stream. This is a source-side invariant, with no sorting or arithmetic
assumptions and with exactly the original multiplicities. -/

namespace BlockFlow.Impl.BuildWords.RecordSpecs
open Engine BlockFlow.Spec

variable {m J L K : Nat}

def Entry.row (r : Entry m J L K) : Fin (L+J) × ℚ × ℚ := (r.col,r.val,|r.val|)
def Entry.column (r : Entry m J L K) : Fin (m+(m+K)) × ℚ := (r.block,|r.val|)

def row (rs : List (Entry m J L K)) (i : Fin (m+(m+J))) :=
  (rs.filter (fun r => decide (r.coord=i))).map Entry.row

def column (rs : List (Entry m J L K)) (j : Fin (L+J)) :=
  (rs.filter (fun r => decide (r.col=j))).map Entry.column

theorem fold_row (rs : List (Entry m J L K)) (s : Build.Entries ℚ m J L K)
    (i : Fin (m+(m+J))) :
    ((rs.foldl Entry.push s).view.1 i) = s.view.1 i ++ row rs i := by
  induction rs generalizing s with
  | nil => simp [row]
  | cons r rs ih =>
    rw [List.foldl_cons,ih,Entry.push,Build.Tables.view_push]
    simp only [row,List.filter_cons]
    by_cases h : r.coord=i
    · subst i
      simp [Entry.row,List.append_assoc]
    · simp [h,Ne.symm h]

theorem fold_column (rs : List (Entry m J L K)) (s : Build.Entries ℚ m J L K)
    (j : Fin (L+J)) :
    ((rs.foldl Entry.push s).view.2 j) = s.view.2 j ++ column rs j := by
  induction rs generalizing s with
  | nil => simp [column]
  | cons r rs ih =>
    rw [List.foldl_cons,ih,Entry.push,Build.Tables.view_push]
    simp only [column,List.filter_cons]
    by_cases h : r.col=j
    · subst j
      simp [Entry.column,List.append_assoc]
    · simp [h,Ne.symm h]

theorem fold_empty (rs : List (Entry m J L K)) :
    (rs.foldl Entry.push Build.Tables.empty).view=(row rs,column rs) := by
  apply Prod.ext
  · funext i
    rw [fold_row]
    simp [Build.Tables.view,Build.Tables.empty,Buckets.forward_empty]
  · funext j
    rw [fold_column]
    simp [Build.Tables.view,Build.Tables.empty,Buckets.forward_empty]

end BlockFlow.Impl.BuildWords.RecordSpecs
