import BlockFlow.Impl.BuildWords.RecordStorageRep
import BlockFlow.Impl.BuildWords.StoragePrefixRep

/-! The prefix region reads exactly the absolute coefficients recorded
by the two sparse sweeps. This describes the physical prefix table in
the original sorted-column order, before the serializer subtracts any
adjacent values. -/

namespace BlockFlow.Impl.BuildWords.RecordStorage
open Engine Engine.Library Engine.RationalWords RecordSpecs
variable {m J L K : Nat} (rs : List (Entry m J L K))

def absValue (i : Nat) : ℚ := decode (record (pack rs) i).2.2.2

def sourceValues (j : Fin (L+J)) : List ℚ := (sortedEntries rs j).map (fun r => |r.val|)

def valueRows : List (List ℚ) := List.ofFn (sourceValues rs)
def sourcePrefixes (j : Fin (L+J)) : List ℚ := ResetPrefixScan.rowPrefix 0 (sourceValues rs j)
def prefixRows : List (List Words) := List.ofFn (fun j => (sourcePrefixes rs j).map encode)

theorem read_abs {r : List Nat} (hr : r∈colRows rs) {i : Nat} (hi : i∈r) :
    (record (pack rs) i).2.2.2=encode (absValue rs i) := by
  have hi' := col_indices rs hr hi
  have hread : (record (pack rs) i).2.2.2=encode |rs[i].val| := by
    simp [record,pack,Coordinates.read,hi',Entry.word]
  unfold absValue
  rw [hread,show decode (encode |rs[i].val|)=|rs[i].val| from domain.left _]

theorem values_exact :
    StoragePrefix.valueRows (colRows rs) (absValue rs)=valueRows rs := by
  unfold StoragePrefix.valueRows valueRows colRows IndexedSortCSR.orderedRows
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  have h := col_read rs j
  have hp := congrArg (List.map (fun r : RecordBatch.Record => decode r.2.2.2)) h
  simp only [List.map_map,Function.comp_def,Entry.word] at hp
  have hd (a : ℚ) : decode (encode a)=a := domain.left a
  unfold absValue sourceValues
  simpa only [hd,Function.comp_apply,colRows,IndexedSortCSR.orderedRows,List.getElem_ofFn] using hp

theorem prefixes_exact :
    StoragePrefix.prefixRows (colRows rs) (absValue rs)=prefixRows rs := by
  unfold StoragePrefix.prefixRows prefixRows sourcePrefixes
  rw [values_exact,valueRows,List.map_ofFn]
  rfl

theorem output_prefix (C : Nat) (h : ResetPrefixScan.Safe C (ResetPrefixScan.events (valueRows rs))) :
    StoragePrefix.output (C,output (pack rs))=(output (pack rs),1,Segments.encode (prefixRows rs)) := by
  have hcol : StoragePrefix.colIndices (C,output (pack rs))=Segments.encode (colRows rs) := by
    rw [output_pack]
    rfl
  have hread : ∀ r∈colRows rs,∀ i∈r,
      (record (C,output (pack rs)).2.1 i).2.2.2=encode (absValue rs i) := by
    rw [output_pack]
    exact fun _ hr _ hi => read_abs rs hr hi
  have hsafe : ResetPrefixScan.Safe C (ResetPrefixScan.events (StoragePrefix.valueRows (colRows rs) (absValue rs))) := by
    rw [values_exact]
    exact h
  rw [StoragePrefix.output_exact _ _ _ hcol hread hsafe,prefixes_exact]

end BlockFlow.Impl.BuildWords.RecordStorage
