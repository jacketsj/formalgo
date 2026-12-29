import BlockFlow.Impl.BuildWords.PayloadProjectionRep

/-! The flat prefix-pair gather is exact because the extra leading
cell of each earlier column shifts every subsequent prefix position
by precisely that column count. The actual column metadata carried by
a record supplies the shift directly. -/

namespace BlockFlow.Impl.BuildWords.PayloadProjection
open Engine Engine.RationalWords Engine.Library
open RecordSpecs
variable {m J L K : Nat}
variable (rs : List (Entry m J L K))
variable (g : Fin (L+J)→ℚ)
variable (f : Fin (m+(m+J))→ℚ×ℚ×ℚ)
variable (coord : Fin (m+(m+K))→Fin (m+(m+J)))
variable (den : Fin (L+J)→ℚ) (f0 : Fin (m+(m+J))→ℚ)
local notation "X" => packFull rs g f coord den f0

private theorem col_row_label (j : Fin (L+J))
    (i : Nat) (hi : i < ((RecordStorage.colRows rs)[j.val]'(by
      simp [RecordStorage.colRows,IndexedSortCSR.orderedRows,IndexedSortCSR.pack,j.isLt])).length) :
    (RecordStorage.record (RecordStorage.pack rs)
      (((RecordStorage.colRows rs)[j.val]'(by simp [RecordStorage.colRows,IndexedSortCSR.orderedRows,IndexedSortCSR.pack,j.isLt]))[i])).1.2.1=j.val := by
  let r := (RecordStorage.colRows rs)[j.val]'(by
    simp [RecordStorage.colRows,IndexedSortCSR.orderedRows,IndexedSortCSR.pack,j.isLt])
  have hm : RecordStorage.record (RecordStorage.pack rs) r[i] ∈
      r.map (RecordStorage.record (RecordStorage.pack rs)) :=
    List.mem_map.mpr ⟨r[i],List.getElem_mem hi,rfl⟩
  have hm' : RecordStorage.record (RecordStorage.pack rs) r[i] ∈
      (RecordStorage.sortedEntries rs j).map Entry.word := by
    rw [← RecordStorage.col_read]
    exact hm
  obtain ⟨a,ha,he⟩ := List.mem_map.mp hm'
  have hk : a.col=j := of_decide_eq_true (List.mem_filter.mp (List.mem_mergeSort.mp ha)).2
  change (RecordStorage.record (RecordStorage.pack rs) r[i]).1.2.1=j.val
  rw [← he]
  exact congrArg Fin.val hk

/-- Adjacent stored prefixes in the exact flattened column order. -/
theorem adjacent_pairs :
    (List.range (colCells X)).map (adjacent X)=(rawPrefixes rs).flatten := by
  let ys := RecordStorage.colRows rs
  let z (r : List Nat) := (ResetPrefixScan.rowPrefix 0 (r.map (RecordStorage.absValue rs))).map encode
  have hprefix : RecordStorage.prefixRows rs=ys.map z := by
    rw [← RecordStorage.prefixes_exact]
    simp only [StoragePrefix.prefixRows,StoragePrefix.valueRows,List.map_map]
    rfl
  change (List.range ys.flatten.length).map (adjacent X) = _
  rw [Segments.range_map_rows]
  unfold rawPrefixes
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp [ys,RecordStorage.colRows,IndexedSortCSR.orderedRows,IndexedSortCSR.pack]
  · intro j hj hj'
    rw [List.getElem_ofFn,List.getElem_ofFn]
    let k : Fin (L+J) := ⟨j,by simpa using hj'⟩
    have hlt : j < ys.length := by simpa using hj
    have hread := RecordStorage.col_read rs k
    have hlen : ys[j].length=(RecordStorage.sourceValues rs k).length := by
      simpa [ys,RecordStorage.sourceValues,k] using congrArg List.length hread
    rw [hlen]
    apply List.map_congr_left
    intro i hi
    have hil : i < ys[j].length := by rw [hlen]; exact List.mem_range.mp hi
    have hindex := Segments.read_flat (rs := ys) hlt hil
    have hlabel : (RecordStorage.record (RecordStorage.pack rs) ys[j][i]).1.2.1=j :=
      col_row_label rs k i hil
    have hs := Segments.starts_extra ys z
      (fun r _ => by simp [z,ResetPrefixScan.rowPrefix_length]) hlt.le
    have hz : j < (ys.map z).length := by simpa using hlt
    have hzlen : (ys.map z)[j].length=ys[j].length+1 := by
      simp [z,ResetPrefixScan.rowPrefix_length]
    have hv' : ys[j].map (RecordStorage.absValue rs)=RecordStorage.sourceValues rs k := by
      have hn := congrArg (fun l => l[j]?) (RecordStorage.values_exact rs)
      change ((ys.map (List.map (RecordStorage.absValue rs)))[j]?) =
        (RecordStorage.valueRows rs)[j]? at hn
      have h₁ : j < (ys.map (List.map (RecordStorage.absValue rs))).length := by simpa using hlt
      have h₂ : j < (RecordStorage.valueRows rs).length := by
        rw [RecordStorage.valueRows,List.length_ofFn]
        exact k.isLt
      rw [List.getElem?_eq_getElem h₁,List.getElem?_eq_getElem h₂,List.getElem_map] at hn
      have hval := Option.some.inj hn
      change _ = (List.ofFn (RecordStorage.sourceValues rs))[j]'(by
        simpa [RecordStorage.valueRows] using h₂) at hval
      rw [List.getElem_ofFn] at hval
      exact hval
    have hvec : (ys.map z)[j]=(RecordStorage.sourcePrefixes rs k).map encode := by
      simp [z,RecordStorage.sourcePrefixes,hv']
    unfold adjacent colRecord
    change (Coordinates.read (Segments.encode (RecordStorage.prefixRows rs)).2
        (Segments.start (Segments.encode ys) j+i+
          (RecordStorage.record (RecordStorage.pack rs)
            (Coordinates.read (Segments.encode ys).2 (Segments.start (Segments.encode ys) j+i))).1.2.1+1),
      Coordinates.read (Segments.encode (RecordStorage.prefixRows rs)).2
        (Segments.start (Segments.encode ys) j+i+
          (RecordStorage.record (RecordStorage.pack rs)
            (Coordinates.read (Segments.encode ys).2 (Segments.start (Segments.encode ys) j+i))).1.2.1)) = _
    rw [hindex,hlabel,hprefix]
    rw [show Segments.start (Segments.encode ys) j+i+j+1 =
        Segments.start (Segments.encode (ys.map z)) j+(i+1) from by rw [hs];omega,
      show Segments.start (Segments.encode ys) j+i+j =
        Segments.start (Segments.encode (ys.map z)) j+i from by rw [hs];omega,
      Segments.read_flat hz (by omega : i+1 < (ys.map z)[j].length),
      Segments.read_flat hz (by omega : i < (ys.map z)[j].length)]
    have hi₁ : i+1 < (RecordStorage.sourcePrefixes rs k).length := by
      simpa [RecordStorage.sourcePrefixes,ResetPrefixScan.rowPrefix_length,← hlen] using
        (show i+1 < ys[j].length+1 by omega)
    have hi₀ := (Nat.lt_succ_self i).trans hi₁
    have hget (l : Nat) (hl : l < (ys.map z)[j].length)
        (hl' : l < (RecordStorage.sourcePrefixes rs k).length) :
        (ys.map z)[j][l]=encode (Coordinates.read (RecordStorage.sourcePrefixes rs k) l) := by
      have hh := congrArg (fun a => a[l]?) hvec
      change (ys.map z)[j][l]? = ((RecordStorage.sourcePrefixes rs k).map encode)[l]? at hh
      rw [List.getElem?_eq_getElem hl,List.getElem?_eq_getElem (by simpa using hl')] at hh
      calc
        _ = ((RecordStorage.sourcePrefixes rs k).map encode)[l]'(by simpa using hl') :=
          Option.some.inj hh
        _ = _ := by simp [Coordinates.read,hl']
    exact Prod.ext (hget _ (by omega) hi₁) (hget _ (by omega) hi₀)

end BlockFlow.Impl.BuildWords.PayloadProjection
