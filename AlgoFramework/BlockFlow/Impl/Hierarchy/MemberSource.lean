import BlockFlow.Impl.Hierarchy.MemberMachine

/-! # Machine input for the next hierarchy level -/

namespace BlockFlow.Impl.Hierarchy.MemberWords
open Engine Engine.Library BlockFlow.Gen.IncidentPack
variable {N M : ℕ} {V : Type} {G : Digraph N M}
    (s : PrefixData N) (c : ℕ)

-- Sketch: One read per original vertex at the last committed index.
theorem top_eq : top (SuffixWords.input s c) = List.ofFn s.top := by
  have hs : 0 < s.length := s.nonempty
  unfold top
  apply List.ext_getElem
  · simp [SuffixWords.input]
  · intro i _ hi
    have hv : i < N := by simpa using hi
    rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact FrameWords.read s (i := s.length-1) (by omega) ⟨i,hv⟩

theorem original (x : FamilyTranspose.Input) :
    (FamilyTranspose.output x).1 = x := rfl

-- Sketch: The stored row count is the semantic cut count.
-- The transpose uses these physical indices without reordering.
theorem exact_output (hc : FrameWords.Bounded c s) (inc : Incidence G) (a : Fin M → V) :
    let d := (refinementDataPlan s).value
    output (SuffixWords.input s c) =
      (SuffixWords.input s c,d.cutLayers.cuts.length,List.ofFn s.top,
        encode (d.input inc a).members) := by
  intro d
  unfold output
  rw [SuffixWords.exact_output s c hc]
  simp only [finish,inverted,original,top_eq,members_eq s c inc a]
  change (_, (SuffixWords.familyTable s).1.length,_,_) = _
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  rw [SuffixWords.familyTable,Segments.encode_count,List.length_map]
  exact d.family_count

end BlockFlow.Impl.Hierarchy.MemberWords
