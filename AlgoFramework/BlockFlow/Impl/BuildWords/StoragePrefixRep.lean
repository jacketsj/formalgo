import BlockFlow.Impl.BuildWords.StoragePrefix
import Engine.RationalResetPrefixScanRows

/-! Exact rational prefix storage for represented column record rows.
The retained table supplies the existing absolute values. Per-row
bounds on those values and their inclusive prefixes suffice for the
complete checked reset scan. -/

namespace BlockFlow.Impl.BuildWords.StoragePrefix
open Engine Engine.RationalWords Engine.Library

variable (x : Input) (rs : List (List Nat)) (f : Nat→ℚ)

def valueRows (rs : List (List Nat)) (f : Nat→ℚ) : List (List ℚ) := rs.map (List.map f)

def prefixRows (rs : List (List Nat)) (f : Nat→ℚ) : List (List Words) :=
  (valueRows rs f).map (fun r => (ResetPrefixScan.rowPrefix 0 r).map encode)

private theorem rowEvent_length (r : List Nat) :
    (CSRMapLeading.rows CSRLeadingEvents.transform CSRLeadingEvents.leading [r]).head!.length =
      (ResetPrefixScan.rowPrefix 0 (r.map f)).length := by
  simp [CSRMapLeading.rows,ResetPrefixScan.rowPrefix_length]

private theorem prefixEnds (rs : List (List Nat)) :
    (Segments.encode (CSRMapLeading.rows CSRLeadingEvents.transform CSRLeadingEvents.leading rs)).1 =
      (Segments.encode (prefixRows rs f)).1 := by
  unfold CSRMapLeading.rows prefixRows valueRows Segments.encode
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    -- Each list has one new leading entry and one prefix for each old entry.
    have hl : ((CSRLeadingEvents.leading :: r.map CSRLeadingEvents.transform) : List CSRLeadingEvents.Event).length =
      ((ResetPrefixScan.rowPrefix 0 (r.map f)).map encode).length := by simp [ResetPrefixScan.rowPrefix_length]
    -- Generalize the already common starting offset.
    have aux (base : Nat) (ls : List (List Nat)) :
        Segments.endsFrom base (ls.map (fun r => CSRLeadingEvents.leading :: r.map CSRLeadingEvents.transform)) =
          Segments.endsFrom base (ls.map (fun r => (ResetPrefixScan.rowPrefix 0 (r.map f)).map encode)) := by
      induction ls generalizing base with
      | nil => rfl
      | cons a ls ih =>
        simp only [List.map_cons,Segments.endsFrom,List.length_cons,List.length_map,ResetPrefixScan.rowPrefix_length]
        rw [ih]
    simp only [List.map_map]
    exact aux 0 (r::rs)

private theorem eventCount_pack (hcol : colIndices x=Segments.encode rs) :
    (leadingStage x).2.2 =
      (CSRMapLeading.rows CSRLeadingEvents.transform CSRLeadingEvents.leading rs).flatten.length := by
  unfold leadingStage
  rw [hcol,CSRLeadingEvents.output_encode]
  let rows := CSRMapLeading.rows CSRLeadingEvents.transform CSRLeadingEvents.leading rs
  change eventCount (Segments.encode rows)=_
  have hend := Segments.end_of_rows rows
  change Segments.start (Segments.encode rows) rows.length=rows.flatten.length at hend
  rw [← hend]
  unfold eventCount Coordinates.read
  rw [Segments.encode_count]
  by_cases h : rows.length=0
  · have he : rows=[] := List.length_eq_zero_iff.mp h
    rw [he]
    rfl
  · simp [Segments.start,Segments.stop,h]

private theorem eventWords_pack (hcol : colIndices x=Segments.encode rs)
    (hread : ∀ r∈rs,∀ i∈r, (RecordStorage.record x.2.1 i).2.2.2=encode (f i)) :
    (List.range (leadingStage x).2.2).map (eventWord (leadingStage x)) =
      (ResetPrefixScan.events (valueRows rs f)).map (fun e => (e.1,encode e.2)) := by
  let ys := CSRMapLeading.rows CSRLeadingEvents.transform CSRLeadingEvents.leading rs
  have hcount := eventCount_pack x rs hcol
  rw [hcount]
  have he : (leadingStage x).2.1.2=ys.flatten := by
    unfold leadingStage
    rw [hcol,CSRLeadingEvents.output_encode]
    rfl
  have hreadEvent (i : Nat) (hi : i<ys.flatten.length) :
      eventWord (leadingStage x) i =
        (fun e : CSRLeadingEvents.Event => (e.1,if e.1=0 then zero else
          (RecordStorage.record x.2.1 e.2).2.2.2)) (Coordinates.read ys.flatten i) := by
    unfold eventWord
    rw [he]
    rfl
  let g := fun e : CSRLeadingEvents.Event => (e.1,if e.1=0 then zero else
    (RecordStorage.record x.2.1 e.2).2.2.2)
  have hg : (List.range ys.flatten.length).map (eventWord (leadingStage x)) = ys.flatten.map g := by
    calc
      _ = (List.range ys.flatten.length).map (g ∘ Coordinates.read ys.flatten) := by
        apply List.map_congr_left
        intro i hi
        exact hreadEvent i (List.mem_range.mp hi)
      _ = _ := by rw [← List.map_map,FlatRuns.read_range]
  change (List.range ys.flatten.length).map (eventWord (leadingStage x)) = _
  rw [hg]
  unfold g
  unfold ys CSRMapLeading.rows valueRows ResetPrefixScan.events
  rw [List.map_flatten,List.map_map,List.flatMap_map,List.map_flatMap]
  change (rs.map _).flatten = _
  rw [List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro r hr
  simp only [Function.comp_apply,CSRLeadingEvents.leading,ResetPrefixScan.rowEvents,
    List.map_cons,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  simp [Function.comp_def,CSRLeadingEvents.transform,hread r hr i hi]

/-- A physical prefix region returns exactly one leading value plus
every cumulative column sum, with its original storage retained. -/
theorem output_exact (hcol : colIndices x=Segments.encode rs)
    (hread : ∀ r∈rs,∀ i∈r, (RecordStorage.record x.2.1 i).2.2.2=encode (f i))
    (hsafe : ResetPrefixScan.Safe x.1 (ResetPrefixScan.events (valueRows rs f))) :
    output x=(x.2,1,Segments.encode (prefixRows rs f)) := by
  have hw := eventWords_pack x rs f hcol hread
  have hn : (leadingStage x).2.2=(ResetPrefixScan.events (valueRows rs f)).length := by
    simpa only [List.length_map,List.length_range] using congrArg List.length hw
  have hinput : scanInput (leadingStage x)=ResetPrefixScan.pack x.1 (ResetPrefixScan.events (valueRows rs f)) := by
    unfold scanInput ResetPrefixScan.pack
    rw [hw,hn]
    rfl
  have he := ResetPrefixScan.output_exact hsafe
  unfold output scanStage
  rw [hinput,he,ResetPrefixScan.prefixes_rows]
  change (x.2,1,(leadingStage x).2.1.1,
    (valueRows rs f).flatMap (ResetPrefixScan.rowPrefix 0) |>.map encode) = _
  unfold leadingStage
  rw [hcol,CSRLeadingEvents.output_encode,prefixEnds f rs]
  simp [prefixRows,Segments.encode,List.flatMap_def,Function.comp_def]

end BlockFlow.Impl.BuildWords.StoragePrefix
