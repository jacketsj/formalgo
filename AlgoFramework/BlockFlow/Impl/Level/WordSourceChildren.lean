import BlockFlow.Impl.Level.WordSourceVisit

/-! The physical stable child partition follows the very same local
position order as `Data.childLists`, reading only the prepared active
vertex inverse map. Affine label scattering distributes exactly over
the represented even/odd child merge. -/
namespace BlockFlow.Impl.Level.WordController
open Engine BlockFlow.Gen BlockFlow.Gen.IncidentPack BlockFlow.Impl.PackedGraph
open BlockFlow.Impl.CMGGame LocalFlagsWords
variable {n m L : Nat} {G : Digraph n m} {cuts : List (Finset (Fin n))}

-- Sketch: The packed inverse table is the supplied parent list in
-- its original rank order. Both child filters enumerate its indices.
theorem child_lists (x : Level.Input ℚ G cuts L) (vs : List (Fin n)) (hv : vs.Nodup) (s : Scratch n)
    (t : Repair.SplitData (packedSize vs)) :
    let d := (x.prepare vs hv s).1.2
    let bits := boolWords (Method.readVector t.mask)
    (child (vs.map Fin.val) bits true,child (vs.map Fin.val) bits false)=
      ((d.childLists (packedSize_ge hv) (Method.readVector t.mask)).1.map Fin.val,
        (d.childLists (packedSize_ge hv) (Method.readVector t.mask)).2.map Fin.val) := by
  intro d bits
  have hvals : (List.finRange vs.length).map Fin.val=List.range vs.length := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp
  have hbit (i : Fin vs.length) : decide (Coordinates.read bits i.val≠0)=Method.readVector t.mask (Fin.castLE (packedSize_ge hv) i) := by
    have h := bit_read (Method.readVector t.mask) (Fin.castLE (packedSize_ge hv) i)
    change Coordinates.read bits i.val≠0 ↔ Method.readVector t.mask (Fin.castLE (packedSize_ge hv) i)=true at h
    exact Bool.eq_iff_iff.mpr (by simpa using h)
  have hread (i : Fin vs.length) : Coordinates.read (vs.map Fin.val) i.val=(d.vertex i).val := by
    simp [d,Level.Input.prepare,PackedGraph.prepare,prepareRanked,materialize,Data.vertex,vertexVector,Coordinates.read,i.isLt,List.getElem?_map,List.getElem?_eq_getElem]
  unfold child Data.childLists
  rw [List.partition_eq_filter_filter]
  simp only [List.length_map,← hvals,List.filter_map,List.map_map,Function.comp_apply]
  have hleft : ((List.finRange vs.length).filter (fun i => decide (decide (Coordinates.read bits i.val≠0)=true)))=(List.finRange vs.length).filter (fun i => Method.readVector t.mask (Fin.castLE (packedSize_ge hv) i)) := by
    apply List.filter_congr
    intro i hi
    simp [hbit]
  have hright : ((List.finRange vs.length).filter (fun i => decide (decide (Coordinates.read bits i.val≠0)=false)))=(List.finRange vs.length).filter (fun i => !Method.readVector t.mask (Fin.castLE (packedSize_ge hv) i)) := by
    apply List.filter_congr
    intro i hi
    rw [hbit]
    cases Method.readVector t.mask (Fin.castLE (packedSize_ge hv) i) <;> rfl
  simp only [Function.comp_def]
  rw [hleft,hright]
  apply Prod.ext <;> apply List.map_congr_left <;> intro i hi <;> exact hread i

/-- Scatter an affine source label on its original vertex index. -/
def writeRecords (a : List Nat) (xs : Labels n) (q p : Nat) := xs.foldl (fun s x => s.set x.1.val (q+p*x.2)) a

-- Sketch: Leaves have source label zero, so every written prefix
-- is the current affine offset.
theorem write_leaf (a : List Nat) (vs : List (Fin n)) (q p : Nat) :
    writeRecords a (Labels.leaf vs) q p=(vs.map Fin.val).foldl (fun s v => s.set v q) a := by
  simp [writeRecords,Labels.leaf,List.foldl_map,Function.comp_apply]

-- Sketch: Even and odd label encodings distribute over an affine
-- prefix. The two folds retain exactly the source left-right order.
theorem write_merge (a : List Nat) (l r : Labels n) (q p : Nat) :
    writeRecords a (Labels.merge l r) q p = writeRecords (writeRecords a l q (2*p)) r (q+p) (2*p) := by
  unfold writeRecords Labels.merge
  rw [List.foldl_append,List.foldl_map,List.foldl_map]
  congr 1
  · funext s z; congr 1; ring
  · congr 1; funext s z; congr 1; ring

end BlockFlow.Impl.Level.WordController
