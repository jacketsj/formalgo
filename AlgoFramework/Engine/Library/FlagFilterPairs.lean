import Engine.Library.FlagFilter

/-! A packed flag array may come from a field of each source row.
The selected records are precisely the zero-flag subsequence. -/

namespace Engine.Library.FlagFilter
open Engine Engine.Library

theorem output_pairs (xs : List (Nat × Nat)) :
    output (xs.map Prod.fst,xs.map Prod.snd) =
      (xs.filter (fun z => decide (z.2=0))).map Prod.fst := by
  rw [output_eq,List.length_map]
  have he : (List.range xs.length).filter (keep (xs.map Prod.fst,xs.map Prod.snd)) =
      (List.range xs.length).filter (fun i => decide ((Coordinates.read xs i).2=0)) := by
    apply List.filter_congr
    intro i hi
    have hlt := List.mem_range.mp hi
    simp [keep,Coordinates.read,hlt]
  rw [he]
  have hf : ((List.range xs.length).filter (fun i => decide ((Coordinates.read xs i).2=0))).map
      (Coordinates.read (xs.map Prod.fst)) =
      ((List.range xs.length).filter (fun i => decide ((Coordinates.read xs i).2=0))).map
        (Prod.fst ∘ Coordinates.read xs) := by
    apply List.map_congr_left
    intro i hi
    have hlt := List.mem_range.mp (List.mem_of_mem_filter hi)
    simp [Coordinates.read,hlt]
  change ((List.range xs.length).filter (fun i => decide ((Coordinates.read xs i).2=0))).map
      (Coordinates.read (xs.map Prod.fst)) = _
  rw [hf,← List.map_map]
  have hpred : (fun i => decide ((Coordinates.read xs i).2=0)) =
      (fun z : Nat × Nat => decide (z.2=0)) ∘ Coordinates.read xs := rfl
  rw [hpred,← List.filter_map,FlatRuns.read_range]

end Engine.Library.FlagFilter
