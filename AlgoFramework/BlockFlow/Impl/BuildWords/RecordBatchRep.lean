import BlockFlow.Impl.BuildWords.RecordBatchWord
import BlockFlow.Impl.BuildWords.ColumnBatchRep
import BlockFlow.Impl.BuildWords.CutResultExact
import Engine.Library.FlatRuns.CSRTraversal

/-! Physical source rows for all sparse matrix entries. A logical
record contains only its fixed indices and the two rational operands
selected by the physical preparation. The source cut event order is
the original scan order. -/

namespace BlockFlow.Impl.BuildWords.RecordBatch
open Engine Engine.RationalWords Engine.Library Engine.Library.FlatRuns
open BlockFlow.Gen BlockFlow.Spec

variable {n m J L K : Nat} (x : IpmIn ℚ n m J L K)
variable (bal : Fin n→ℚ) (cap : Fin m→ℚ) (loads : Fin J→ℚ)

abbrev SourceRow := Meta × ℚ × ℚ

def columns : List NormalizeBatch.Result :=
  List.ofFn (fun j : Fin (L+J) => (1,encode (ColumnBatch.denominator x j),
    encode (ColumnBatch.offset x bal cap loads j)))

def groupTable : List Nat := List.ofFn (fun e : Fin m => (x.group e).val)
def blockTable : List Nat := List.ofFn (fun j : Fin J => (x.blockOf j).val)

def pack (C : Nat) : Input :=
  (C,m,L,Segments.encode (CutCrossingRep.crossingTags x),CutWidthBatch.halfValues x,
    columns x bal cap loads,groupTable x,blockTable x)

def events : List (Fin L × CutEvents.Event n m) :=
  (List.ofFn (fun k : Fin L => (CutCrossingRep.crossingEvents x k).map (fun e => (k,e)))).flatten

def cutSource (k : Fin L) (e : CutEvents.Event n m) : SourceRow :=
  ((e.1.val,k.val,e.1.val),if e.2.1 then CutEvents.halfValue x e.1 else -CutEvents.halfValue x e.1,
    ColumnBatch.mass x k)

def flowSource (e : Fin m) : SourceRow :=
  ((e.val,L+(x.group e).val,e.val),-x.flow e,4*x.load (x.group e))

def loadSource (j : Fin J) : SourceRow :=
  ((2*m+j.val,L+j.val,2*m+(x.blockOf j).val),1/4,1)

def sourceRows : List SourceRow :=
  (events x).map (fun p => cutSource x p.1 p.2) ++
  List.ofFn (flowSource x) ++ List.ofFn (loadSource x)

def sourceEncoded (r : SourceRow) : Meta × RatioAbsBatch.Row :=
  (r.1,encode r.2.1,encode r.2.2)

def sourceRecord (r : SourceRow) : Record :=
  (r.1,1,encode (r.2.1/r.2.2),encode |r.2.1/r.2.2|)

private theorem map_join {A B : Type} (f : A→B) (xs : List (List A)) :
    xs.flatten.map f=(xs.map (List.map f)).flatten := by
  induction xs with
  | nil => rfl
  | cons r rs ih => simp [List.map_append,ih]

private theorem expanded_pack (C : Nat) :
    expanded (pack x bal cap loads C) =
      (C,m,L,CSR.encodeRows (tagBase m) 0 (CutCrossingRep.crossingTags x),CutWidthBatch.halfValues x,
        columns x bal cap loads,groupTable x,blockTable x) := by
  have hq : rowQueries (pack x bal cap loads C) = Expand.rowQueries (CutCrossingRep.crossingTags x) 0 := by
    simp [rowQueries,pack,Expand.rowQueries]
  unfold expanded expandInput
  change (C,m,L,Expand.output (tagBase m,Segments.encode (CutCrossingRep.crossingTags x),
    rowQueries (pack x bal cap loads C)),CutWidthBatch.halfValues x,columns x bal cap loads,groupTable x,blockTable x) = _
  rw [hq,Expand.output_rows]

private theorem eventKeys (C : Nat) :
    (expanded (pack x bal cap loads C)).2.2.2.1 =
      (events x).map (fun p => p.1.val*tagBase m+HalfIncidence.tag p.2) := by
  rw [expanded_pack]
  unfold CutCrossingRep.crossingTags events
  rw [CSR.encodeRows_ofFn,map_join,List.map_ofFn]
  dsimp only
  congr 1
  apply congrArg List.ofFn
  funext k
  simp only [Function.comp_apply,Nat.zero_add,List.map_map]
  rfl

private theorem count_pack (C : Nat) :
    count (expanded (pack x bal cap loads C)) = (sourceRows x).length := by
  unfold count crossingCount groupCount sourceRows
  rw [eventKeys,expanded_pack]
  simp [blockTable,Nat.add_assoc]

private theorem columnDen_cut (C : Nat) (k : Fin L) :
    columnDen (expanded (pack x bal cap loads C)) k.val = encode (ColumnBatch.mass x k) := by
  rw [expanded_pack]
  have hk : k.val<L+J := by omega
  unfold columnDen columns
  simp only [List.getElem?_ofFn,dif_pos hk,Option.getD_some]
  change encode (ColumnBatch.denominator x (Fin.castAdd J k)) = _
  simp [ColumnBatch.denominator,ColumnBatch.base,ColumnBatch.scale]

private theorem columnDen_load (C : Nat) (j : Fin J) :
    columnDen (expanded (pack x bal cap loads C)) (L+j.val) = encode (4*x.load j) := by
  rw [expanded_pack]
  have hj : L+j.val<L+J := by omega
  unfold columnDen columns
  simp only [List.getElem?_ofFn,dif_pos hj,Option.getD_some]
  change encode (ColumnBatch.denominator x (Fin.natAdd L j)) = _
  simp [ColumnBatch.denominator,ColumnBatch.base,ColumnBatch.scale,mul_comm]

private theorem half_read (C : Nat) (e : Fin (m+m)) :
    half (expanded (pack x bal cap loads C)) e.val = encode (CutEvents.halfValue x e) := by
  rw [expanded_pack]
  simp [half,CutWidthBatch.halfValues,e.isLt]

private theorem tag_parts (e : CutEvents.Event n m) :
    (HalfIncidence.tag e)/2=e.1.val ∧ (HalfIncidence.tag e)%2=(if e.2.1 then 1 else 0) := by
  unfold HalfIncidence.tag
  cases e.2.1 <;>
    simp [Nat.mul_add_div (by decide : 0<2) ]

private theorem cut_row (C : Nat) (i : Nat) (hi : i<(events x).length) :
    (recordMeta (expanded (pack x bal cap loads C)) i,ratio (expanded (pack x bal cap loads C)) i) =
      sourceEncoded (cutSource x (events x)[i].1 (events x)[i].2) := by
  let z := expanded (pack x bal cap loads C)
  let a := (events x)[i]
  have hlen : crossingCount z=(events x).length := by unfold crossingCount z; rw [eventKeys,List.length_map]
  have hcut : cutKey z i=a.1.val*tagBase m+HalfIncidence.tag a.2 := by
    unfold cutKey z
    rw [eventKeys]
    simp [Coordinates.read,hi,a]
  have ht : HalfIncidence.tag a.2<tagBase m := HalfIncidence.tag_bound _
  have hd := CSR.key_decode (tagBase m) a.1.val (HalfIncidence.tag a.2) (by unfold tagBase; omega) ht
  change (recordMeta z i,ratio z i) = sourceEncoded (cutSource x a.1 a.2)
  unfold recordMeta ratio
  rw [if_pos (by rw [hlen]; exact hi),if_pos (by rw [hlen]; exact hi)]
  rw [hcut]
  have hm : z.2.1=m := rfl
  unfold cutMeta
  simp only [hm,hd.1,hd.2,(tag_parts a.2).1,(tag_parts a.2).2]
  change ((a.2.1.val,a.1.val,a.2.1.val),
    (if (if a.2.2.1 then 1 else 0 : Nat)=0 then negateWord (half z a.2.1.val) else half z a.2.1.val),
    columnDen z a.1.val) = _
  rw [show half z a.2.1.val=encode (CutEvents.halfValue x a.2.1) from half_read x bal cap loads C a.2.1,
    show columnDen z a.1.val=encode (ColumnBatch.mass x a.1) from columnDen_cut x bal cap loads C a.1]
  cases ha : a.2.2.1 <;> simp [sourceEncoded,cutSource,ha,negateWord_encode]

private theorem flow_row (C : Nat) (e : Fin m) :
    (recordMeta (expanded (pack x bal cap loads C)) ((events x).length+e.val),
      ratio (expanded (pack x bal cap loads C)) ((events x).length+e.val)) =
      sourceEncoded (flowSource x e) := by
  let z := expanded (pack x bal cap loads C)
  have hlen : crossingCount z=(events x).length := by unfold crossingCount z; rw [eventKeys,List.length_map]
  have hm : z.2.1=m := rfl
  have hL : z.2.2.1=L := rfl
  have hg : Coordinates.read z.2.2.2.2.2.2.1 e.val=(x.group e).val := by
    change Coordinates.read (groupTable x) e.val=_
    simp [groupTable,Coordinates.read,e.isLt]
  have hh : half z e.val=encode (x.flow e) := by
    have he := half_read x bal cap loads C (Fin.castAdd m e)
    simpa only [Fin.val_castAdd,CutEvents.halfValue,finSumFinEquiv_symm_apply_castAdd] using he
  change (recordMeta z _,ratio z _) = _
  unfold recordMeta ratio
  have houter : ¬(events x).length+e.val < (events x).length := by omega
  simp only [hlen,houter,if_false,Nat.add_sub_cancel_left,hm,e.isLt,if_true,hL,hg,hh,negateWord_encode]
  rw [show columnDen z (L+(x.group e).val)=encode (4*x.load (x.group e)) from
    columnDen_load x bal cap loads C (x.group e)]
  rfl

private theorem load_row (C : Nat) (j : Fin J) :
    (recordMeta (expanded (pack x bal cap loads C)) ((events x).length+m+j.val),
      ratio (expanded (pack x bal cap loads C)) ((events x).length+m+j.val)) =
      sourceEncoded (loadSource x j) := by
  let z := expanded (pack x bal cap loads C)
  have hlen : crossingCount z=(events x).length := by unfold crossingCount z; rw [eventKeys,List.length_map]
  have hm : z.2.1=m := rfl
  have hL : z.2.2.1=L := rfl
  have hb : Coordinates.read z.2.2.2.2.2.2.2 j.val=(x.blockOf j).val := by
    change Coordinates.read (blockTable x) j.val=_
    simp [blockTable,Coordinates.read,j.isLt]
  change (recordMeta z _,ratio z _) = _
  unfold recordMeta ratio
  have houter : ¬(events x).length+(m+j.val) < (events x).length := by omega
  have hinner : ¬m+j.val < m := by omega
  simp only [hlen,Nat.add_assoc,houter,if_false,Nat.add_sub_cancel_left,hm,hinner,hL,hb]
  have hq : encode (1/4 : ℚ)=(((1,0),4):Words) := by
    norm_num [encode,MachineKit.Signed.domain_encode,MachineKit.Signed.pos,MachineKit.Signed.neg]
  simp only [sourceEncoded,loadSource,hq,show encode (1:ℚ)=(((1,0),1):Words) from rfl]

private theorem row_exact (C : Nat) (i : Nat) (hi : i<(sourceRows x).length) :
    (recordMeta (expanded (pack x bal cap loads C)) i,ratio (expanded (pack x bal cap loads C)) i) =
      sourceEncoded (sourceRows x)[i] := by
  by_cases hcut : i<(events x).length
  · rw [show (sourceRows x)[i] = cutSource x (events x)[i].1 (events x)[i].2 by
      unfold sourceRows
      rw [List.getElem_append_left (by simp; omega),List.getElem_append_left (by simpa using hcut),List.getElem_map]]
    exact cut_row x bal cap loads C i hcut
  · let e := i-(events x).length
    have hie : i=(events x).length+e := by unfold e; omega
    by_cases hf : e < m
    · let f : Fin m := ⟨e,hf⟩
      have he : (sourceRows x)[i] = flowSource x f := by
        unfold sourceRows
        rw [List.getElem_append_left (by simp; omega),List.getElem_append_right (by simp; omega)]
        simp [f,e]
      rw [he,hie]
      exact flow_row x bal cap loads C f
    · let j : Fin J := ⟨e-m,by
        have hs : (sourceRows x).length=(events x).length+m+J := by simp [sourceRows,Nat.add_assoc]
        omega⟩
      have hij : i=(events x).length+m+j.val := by change i=(events x).length+m+(e-m); omega
      have he : (sourceRows x)[i] = loadSource x j := by
        unfold sourceRows
        rw [List.getElem_append_right (by simp; omega)]
        simp [j,e,Nat.sub_sub]
      rw [he,hij]
      exact load_row x bal cap loads C j

private theorem metas_pack (C : Nat) :
    metas (expanded (pack x bal cap loads C))=(sourceRows x).map Prod.fst := by
  unfold metas
  rw [count_pack]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hlt : i<(sourceRows x).length := by simpa using hj
    simpa [sourceEncoded] using congrArg Prod.fst (row_exact x bal cap loads C i hlt)

private theorem ratios_pack (C : Nat) :
    ratios (expanded (pack x bal cap loads C)) =
      (sourceRows x).map (fun r => (encode r.2.1,encode r.2.2)) := by
  unfold ratios
  rw [count_pack]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hlt : i<(sourceRows x).length := by simpa using hj
    simpa [sourceEncoded] using congrArg Prod.snd (row_exact x bal cap loads C i hlt)

def inputWidth (W V : Nat) : Nat := max (CutWidthBatch.resultWidth W V) (2*(W+3)+1)+3

private theorem source_fits {P D W V : Nat} (h : BuildRat.SourceWidth x P D W)
    (hcap : Build.capacity x≤2^V) (r : SourceRow) (hr : r∈sourceRows x) :
    Engine.SignedRatio.Fits (encode r.2.1) (inputWidth W V) ∧
    Engine.SignedRatio.Fits (encode r.2.2) (inputWidth W V) := by
  have hW : W ≤ inputWidth W V := by unfold inputWidth; omega
  have h3 : 3 ≤ inputWidth W V := by unfold inputWidth; omega
  have hhalf (e : Fin (m+m)) : RatWidth W (CutEvents.halfValue x e) := by
    unfold CutEvents.halfValue
    split
    · exact h.flow_width _
    · exact h.slack_width _
  unfold sourceRows at hr
  rcases List.mem_append.mp hr with hr|hr
  · rcases List.mem_append.mp hr with hr|hr
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
      refine ⟨?_,?_⟩
      · unfold cutSource
        dsimp only
        split
        · exact (BlockFlow.Impl.Finite.RationalService.width_fits (hhalf p.2.1)).mono hW
        · exact (BlockFlow.Impl.Finite.RationalService.width_fits (hhalf p.2.1).neg).mono hW
      · have hs := CutWidthBatch.safe x h hcap (C := 2^(CutWidthBatch.resultWidth W V)) le_rfl
        have ht := hs.partials p.1 ((CutWidthBatch.rows x p.1).length)
        rw [SegmentSums.accum_final,CutWidthBatch.rows_mass] at ht
        have hp : 1≤2^(CutWidthBatch.resultWidth W V) := Nat.one_le_two_pow
        unfold Guard.within Guard.cap at ht
        rw [max_eq_right hp] at ht
        have hf : Engine.SignedRatio.Fits (encode (ColumnBatch.mass x p.1)) (CutWidthBatch.resultWidth W V) :=
          ⟨ht.1,ht.2⟩
        exact hf.mono (by unfold inputWidth; omega)
    · obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hr
      have h4 : RatWidth 3 (4:ℚ) := by norm_num [RatWidth]
      have hd := h4.mul (h.load_width (x.group e))
      exact ⟨(BlockFlow.Impl.Finite.RationalService.width_fits (h.flow_width e).neg).mono hW,
        (BlockFlow.Impl.Finite.RationalService.width_fits hd).mono (by unfold inputWidth; omega)⟩
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    have hq : RatWidth 3 (1/4:ℚ) := by norm_num [RatWidth]
    exact ⟨(BlockFlow.Impl.Finite.RationalService.width_fits hq).mono h3,
      (BlockFlow.Impl.Finite.RationalService.width_fits RatWidth.one).mono (by omega)⟩

set_option maxHeartbeats 3000000 in
-- Identify the retained row fields and observations of the fixed tape.
/-- All physical insertion records are precisely the canonical source
ratios and absolute values, with their original metadata and order. -/
theorem output_exact {P D W V C : Nat} (h : BuildRat.SourceWidth x P D W)
    (hcap : Build.capacity x≤2^V) (hc : 2^(Registers.width (inputWidth W V) 2)≤C) :
    output (pack x bal cap loads C) =
      (columns x bal cap loads,(sourceRows x).map sourceRecord) := by
  let src := sourceRows x
  let a (i : Fin src.length) := (src[i.val]'i.isLt).2.1
  let b (i : Fin src.length) := (src[i.val]'i.isLt).2.2
  let z := expanded (pack x bal cap loads C)
  have hp : (prepare z).1 = RatioAbsBatch.pack C a b := by
    unfold prepare RatioAbsBatch.pack
    change (C,0,count z,ratios z) = _
    rw [count_pack x bal cap loads]
    congr 3
    rw [ratios_pack x bal cap loads C]
    change src.map (fun r => (encode r.2.1,encode r.2.2)) = _
    apply List.ext_getElem
    · simp
    · intro i hi hj
      rw [List.getElem_map,List.getElem_ofFn]
  have hmeta := metas_pack x bal cap loads C
  have hr := RatioAbsBatch.build_exact hc (a := a) (b := b)
    (fun i => source_fits x h hcap _ (List.getElem_mem i.isLt))
  have he : records (evaluate z) = src.map sourceRecord := by
    unfold records evaluate
    change (List.range (metas z).length).map
      (fun i => (Coordinates.read (metas z) i,Coordinates.read (RatioAbsBatch.build (prepare z).1).2.2 i)) = _
    rw [hp,hr,hmeta]
    apply List.ext_getElem
    · simp [src]
    · intro i hi hj
      have hi' : i<src.length := by simpa [src] using hj
      simp only [List.getElem_map,List.getElem_range]
      simp [Coordinates.read,hi',src,a,b,sourceRecord]
  unfold output finish
  exact Prod.ext rfl he

end BlockFlow.Impl.BuildWords.RecordBatch
