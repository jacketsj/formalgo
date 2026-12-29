import Engine.NaturalPackedParent
import BlockFlow.Impl.PackedGraph.ParentGeometryWord
import BlockFlow.Impl.PackedGraph.ParentCutRows

/-! # Complete physical packed parent correspondence

The retained graph materializer generates exactly the
represented local geometry and local cut family. Its reusable
scratch is restored to all-clear marks while retaining the
ranks written during this parent's visit.
-/

namespace BlockFlow.Impl.PackedGraph.ParentWords

open Engine Engine.Library BlockFlow.Gen.IncidentPack BlockFlow.Approx.PackedCuts
open Engine.RationalWords

variable {n m L : Nat} {G : Digraph n m} {vs : List (Fin n)} {cuts : List (Finset (Fin n))}
variable {members : Fin n → List (Fin cuts.length)}

def staticWords (G : Digraph n m) (P : Fin n → Nat) (c : Fin m → ℚ) (members : Fin n → List (Fin u)) :
    NaturalPackedParent.Static :=
  (n,m,u,NaturalIncidence.Directed.output (NaturalIncidence.Directed.finiteInput G.tail G.head),
    List.ofFn (fun e => (G.tail e).val),List.ofFn (fun e => ((G.tail e).val,(G.head e).val)),
    List.ofFn (encode ∘ c),List.ofFn P,Segments.encode (memberRows members))

def sourceWords (G : Digraph n m) (vs : List (Fin n)) (s : Scratch n) (P : Fin n → Nat) (c : Fin m → ℚ)
    (members : Fin n → List (Fin u)) : NaturalPackedParent.Input :=
  (staticWords G P c members,vs.map Fin.val,scratchWords s.marks s.ranks)

-- Sketch: The sole writes to global rank state are precisely
-- the parent-list rank scan and the matching clear scan. All
-- geometry and family gathering read the same prepared state.
theorem parent_output (s : Scratch n) (hn : vs.Nodup) (P : Fin n → Nat) (c : Fin m → ℚ)
    (hi : Indexed cuts members) (ho : BlockFlow.Gen.CutCoords.Overlap cuts L) (hc : ∀ v, {v} ∈ cuts) :
    let d := (prepare (Incidence.make G) s vs hn P c members)
    NaturalPackedParent.output (sourceWords G vs s P c members) =
      (sourceWords G vs d.2 P c members,
        materializedWords d.1.2.geometry,Segments.encode (d.1.2.rows.toList.map (List.map Fin.val))) := by
  let x := sourceWords G vs s P c members
  let r := RankedParent.prepare vs hn s.marks s.clear s.ranks
  let z : NaturalPackedParent.Input := (staticWords G P c members,vs.map Fin.val,scratchWords r.marks r.ranks)
  have hm : NaturalPackedParent.marked x = z := by
    change (staticWords G P c members,NaturalParentRanks.mark (vs.map Fin.val,scratchWords s.marks s.ranks)) = _
    exact Prod.ext rfl (Prod.ext rfl (rankPrepare_words vs hn s))
  have he : NaturalPackedParent.edgeInput z = edgeInput G r := rfl
  have hg : NaturalPackedParent.geoInput (NaturalPackedParent.edged z) = geometrySource G r P c := by
    unfold NaturalPackedParent.geoInput NaturalPackedParent.edged
    rw [he]
    rfl
  have hkeep : (NaturalPackedParent.geometry (NaturalPackedParent.edged z)).1 = z := rfl
  have hcut : NaturalPackedParent.cutInput z = cutInput r members := by
    simp [NaturalPackedParent.cutInput,NaturalPackedParent.u,NaturalPackedParent.size,NaturalPackedParent.n,
      NaturalPackedParent.active,NaturalPackedParent.vertices,NaturalPackedParent.memberships,z,staticWords,cutInput,
      packedSize]
  have hr := ready (Incidence.make G) r hn hi ho hc
  have hrows := cutRows r hn hr
  have hclear : (NaturalParentRanks.clear (vs.map Fin.val,scratchWords r.marks r.ranks)).2 =
    scratchWords (RowMarks.paint false vs r.marks) r.ranks := rankClear_words r
  change NaturalPackedParent.output x = _
  unfold NaturalPackedParent.output
  rw [hm]
  unfold NaturalPackedParent.restricted NaturalPackedParent.cleared
  rw [hkeep,hcut,hrows]
  change ((z.1,NaturalParentRanks.clear (NaturalPackedParent.markInput z)),
    NaturalParentGeometry.localData (NaturalPackedParent.geoInput (NaturalPackedParent.edged z)),_) = _
  rw [hg,geometry_eq r hn P c]
  unfold NaturalPackedParent.markInput NaturalPackedParent.vertices NaturalPackedParent.scratch
  simp only [z,prepare,prepareRanked,sourceWords,Vector.toList_mk,List.toList_toArray]
  exact congrArg (fun a => ((staticWords G P c members,vs.map Fin.val,a),_,_)) hclear

end BlockFlow.Impl.PackedGraph.ParentWords
