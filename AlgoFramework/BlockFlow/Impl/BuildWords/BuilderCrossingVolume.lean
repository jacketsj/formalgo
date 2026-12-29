import BlockFlow.Impl.BuildWords.BuilderCutsRep
import Engine.Library.SparseCrossingsVolume

/-! The physical candidate expansion is sparse on the actual input:
it traverses each listed member's actual half-incidences once.
Neither cut cardinality times the full graph size nor the dense cut
matrix appears in the charge. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.Library Engine.Library.FlatRuns BlockFlow.Spec

variable {n₀ m₀ J L K C₀ : Nat} (x : IpmIn ℚ n₀ m₀ J L K)

private theorem crossingPrepared_pack :
    CutCrossingWord.prepare (crossingInput (pack x C₀)) =
      SparseCrossings.pack (HalfIncidence.nodes n₀ m₀) (HalfIncidence.tags m₀)
        (CutCrossingRep.memberRows x) (HalfIncidence.sourceRows x) := by
  rw [crossingInput_pack]
  unfold CutCrossingWord.prepare CutCrossingWord.pack
  rw [HalfIncidence.output_pack]
  rfl

private theorem member_bound (r : List Nat) (hr : r∈CutCrossingRep.memberRows x) (v : Nat) (hv : v∈r) :
    v < HalfIncidence.nodes n₀ m₀ ∧ v < (HalfIncidence.sourceRows x).length := by
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
  exact ⟨by unfold HalfIncidence.nodes; omega,by simp [HalfIncidence.sourceRows,u.isLt]⟩

theorem crossingMemberVolume :
    SparseCrossings.memberVolume (CutCrossingWord.prepare (crossingInput (pack x C₀))) =
      ∑ k, (x.cuts k).length := by
  rw [crossingPrepared_pack,SparseCrossings.memberVolume_pack,List.length_flatten]
  simp [CutCrossingRep.memberRows,List.map_ofFn,Function.comp_def,List.sum_ofFn]

private theorem rawRows_eq :
    SparseCrossings.rawRows (CutCrossingRep.memberRows x) (HalfIncidence.sourceRows x)=
      List.ofFn (fun k : Fin L => ((x.cuts k).flatMap (CutEvents.incident x)).map HalfIncidence.cell) := by
  unfold SparseCrossings.rawRows CutCrossingRep.memberRows
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext k
  simp only [Function.comp_apply,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro v hv
  simp [HalfIncidence.sourceRows,v.isLt]

theorem crossingCandidateVolume :
    SparseCrossings.candidateVolume (CutCrossingWord.prepare (crossingInput (pack x C₀))) =
      ∑ k, ((x.cuts k).flatMap (CutEvents.incident x)).length := by
  rw [crossingPrepared_pack,SparseCrossings.candidateVolume_pack _ _ _ _
    (by unfold HalfIncidence.nodes; omega)
    (fun r hr v hv => (member_bound x r hr v hv).1)
    (fun r hr v hv => (member_bound x r hr v hv).2),rawRows_eq,List.length_flatten]
  simp [List.map_ofFn,Function.comp_def,List.sum_ofFn]

private theorem incident_volume (u : Fin (n₀+m₀)) :
    (CutEvents.incident x u).length≤2*((vinc x u).length+2) := by
  refine Fin.addCases (fun v => ?_) (fun e => ?_) u
  · rw [CutEvents.incident,finSumFinEquiv_symm_apply_castAdd]
    have aux (es : List (Fin m₀)) :
        (es.flatMap (CutEvents.origRecord x v)).length≤2*es.length := by
      induction es with
      | nil => simp
      | cons e es ih =>
        have h : (CutEvents.origRecord x v e).length≤2 := by
          unfold CutEvents.origRecord
          split <;> split <;> simp
        simp only [List.flatMap_cons,List.length_append,List.length_cons]
        omega
    have h := aux (x.inc v)
    simp [vinc] at *
    omega
  · simp [CutEvents.incident,CutEvents.midpointRecords,finSumFinEquiv_symm_apply_natAdd,vinc]

theorem crossingCandidateVolume_le :
    SparseCrossings.candidateVolume (CutCrossingWord.prepare (crossingInput (pack x C₀))) ≤
      2*Point.volume x := by
  rw [crossingCandidateVolume]
  have aux (us : List (Fin (n₀+m₀))) :
      (us.flatMap (CutEvents.incident x)).length ≤ 2*(us.map (fun u => (vinc x u).length+2)).sum := by
    induction us with
    | nil => simp
    | cons u us ih =>
      have h := incident_volume x u
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      omega
  unfold Point.volume
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun k _ => aux (x.cuts k))

end BlockFlow.Impl.BuildWords.BuilderFrame
