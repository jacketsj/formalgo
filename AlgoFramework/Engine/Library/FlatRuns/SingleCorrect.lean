import Engine.Library.FlatRuns.Single
import Engine.Library.FlatRuns.Correct

/-! The actual singleton run compaction produces a strictly
sorted list containing exactly the keys of multiplicity one. -/

namespace Engine.Library.FlatRuns

-- Sketch: Filter the exact sorted distinct run dictionary by
-- count one. Such a count already implies original membership.
theorem singleton_spec (x : Input) (hk : ∀ z∈x.2,z≤x.1) :
    (singles (output x)).Pairwise (· < ·) ∧
      ∀ z,z∈singles (output x) ↔ x.2.count z=1 := by
  obtain ⟨ys,hys,hmem,hout⟩ := output_spec x hk
  have hc : singles (output x)=ys.filter (fun z => x.2.count z==1) := by
    rw [singles_eq,hout,List.filter_map,List.map_map]
    simp [Function.comp_def]
  rw [hc]
  refine ⟨hys.filter _,fun z => ?_⟩
  simp only [List.mem_filter,beq_iff_eq]
  constructor
  · exact And.right
  · intro hz
    have h : z∈x.2 := List.count_pos_iff.mp (by rw [hz]; decide)
    exact ⟨(hmem z).mpr h,hz⟩

end Engine.Library.FlatRuns
