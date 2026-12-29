import BlockFlow.Impl.BuildWords.HalfIncidenceRep
import Engine.Library.SparseCrossingsExact

/-! The physical oriented cut crossing rows are precisely the original
builder's second-scan occurrence order. All original cut members and
incidence occurrences are retained in the representation theorem. -/

namespace BlockFlow.Impl.BuildWords.CutCrossingRep
open Engine Engine.Library BlockFlow.Spec
open HalfIncidence

variable {n m J L K : Nat} (x : IpmIn ℚ n m J L K)

def memberRows : List (List Nat) := List.ofFn (fun k : Fin L => (x.cuts k).map Fin.val)

def crossingEvents (k : Fin L) : List (CutEvents.Event n m) :=
  CutEvents.crossings x (Build.member x k) (x.cuts k)

def crossingTags : List (List Nat) := List.ofFn (fun k : Fin L => (crossingEvents x k).map tag)

private theorem cell_parts (e : CutEvents.Event n m) :
    cell e/nodes n m = tag e ∧ cell e%nodes n m=e.2.2.val := by
  have hn : 0<nodes n m := by unfold nodes; omega
  have he : e.2.2.val<nodes n m := by unfold nodes; omega
  exact FlatRuns.CSR.key_decode (nodes n m) (tag e) e.2.2.val hn he

private theorem member_iff (u : Fin (n+m)) (k : Fin L) :
    u.val ∈ (x.cuts k).map Fin.val ↔ u ∈ x.cuts k := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨v,hv,he⟩
    exact Fin.ext he ▸ hv
  · intro h
    exact ⟨u,h,rfl⟩

theorem rows_exact :
    SparseCrossings.crossingRows (nodes n m) (memberRows x) (sourceRows x) = crossingTags x := by
  unfold SparseCrossings.crossingRows memberRows crossingTags
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext k
  unfold crossingEvents CutEvents.crossings CutEvents.active
  simp only [Function.comp_apply,List.flatMap_map]
  have he : ((x.cuts k).flatMap (fun v =>
      ((sourceRows x)[v.val]?).getD [])) =
      ((x.cuts k).flatMap (CutEvents.incident x)).map cell := by
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro v hv
    simp [sourceRows,v.isLt]
  rw [he,List.filter_map,List.map_map]
  have hp (e : CutEvents.Event n m) :
      decide (cell e%nodes n m ∉ (x.cuts k).map Fin.val) = !Build.member x k e.2.2 := by
    simp only [(cell_parts e).2,member_iff x e.2.2 k]
    by_cases hm : e.2.2 ∈ x.cuts k <;> simp [hm,Build.member]
  have he' : (fun a => decide (a%nodes n m ∉ (x.cuts k).map Fin.val)) ∘ cell =
      fun e => !Build.member x k e.2.2 := funext hp
  rw [he']
  apply List.map_congr_left
  intro e he
  exact (cell_parts e).1

theorem output_exact :
    SparseCrossings.output (nodes n m,tags m,Segments.encode (memberRows x),HalfIncidence.output (HalfIncidence.pack x)) =
      (Segments.encode (memberRows x),Segments.encode (crossingTags x)) := by
  rw [HalfIncidence.output_pack]
  have hm (r : List Nat) (hr : r∈memberRows x) (v : Nat) (hv : v∈r) :
      v<nodes n m ∧ v<(sourceRows x).length := by
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    have hu := u.isLt
    constructor
    · unfold nodes
      omega
    · simpa [sourceRows] using hu
  have hc : ∀ r∈sourceRows x,∀ a∈r,a<nodes n m*tags m := by
    intro r hr a ha
    obtain ⟨u,rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    exact cell_bound e
  change SparseCrossings.output (SparseCrossings.pack (nodes n m) (tags m) (memberRows x) (sourceRows x)) = _
  rw [SparseCrossings.output_pack _ _ _ _ (by unfold nodes; omega) (by unfold tags; omega)
    (fun r hr v hv => (hm r hr v hv).1) (fun r hr v hv => (hm r hr v hv).2) hc,rows_exact]

end BlockFlow.Impl.BuildWords.CutCrossingRep
