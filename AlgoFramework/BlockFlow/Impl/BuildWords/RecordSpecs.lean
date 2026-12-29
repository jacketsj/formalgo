import BlockFlow.Impl.BuildWords.RecordBatchRep

/-! Dependent-index specification of the original ordered insertion
stream. This connects the physical scalar records with both reference
sparse tables. -/

namespace BlockFlow.Impl.BuildWords.RecordSpecs
open Engine Engine.RationalWords BlockFlow.Spec

variable {n m J L K : Nat}

structure Entry (m J L K : Nat) where
  coord : Fin (m+(m+J))
  col : Fin (L+J)
  block : Fin (m+(m+K))
  val : ℚ

def Entry.push (s : Build.Entries ℚ m J L K) (r : Entry m J L K) :=
  s.push r.coord r.col r.block r.val |r.val|

def Entry.word (r : Entry m J L K) : RecordBatch.Record :=
  ((r.coord.val,r.col.val,r.block.val),1,encode r.val,encode |r.val|)

variable (x : IpmIn ℚ n m J L K)

def cutEntry (k : Fin L) (e : CutEvents.Event n m) : Entry m J L K :=
  ⟨CutEvents.coord e.1,l3a_pCut k,CutEvents.block e.1,
    CutEvents.coefficient x (ColumnBatch.mass x k) (-ColumnBatch.mass x k) e⟩

def cutEntries (k : Fin L) : List (Entry m J L K) :=
  (CutCrossingRep.crossingEvents x k).map (cutEntry x k)

def flowEntry (e : Fin m) : Entry m J L K :=
  ⟨l3a_cFlow e,l3a_pLoad (x.group e),l3a_bFlow e,-x.flow e/(4*x.load (x.group e))⟩

def loadEntry (j : Fin J) : Entry m J L K :=
  ⟨l3a_cLoad j,l3a_pLoad j,l3a_bLoad (x.blockOf j),1/4⟩

def entries : List (Entry m J L K) :=
  (List.finRange L).flatMap (cutEntries x) ++ List.ofFn (flowEntry x) ++ List.ofFn (loadEntry x)

private theorem coord_val (e : Fin (m+m)) : (CutEvents.coord (J := J) e).val=e.val := by
  refine Fin.addCases (fun e => ?_) (fun e => ?_) e
  · simp [CutEvents.coord,finSumFinEquiv_symm_apply_castAdd,l3a_cFlow]
  · simp only [CutEvents.coord,finSumFinEquiv_symm_apply_natAdd,l3a_cSlack]
    simp [Nat.add_comm]

private theorem block_val (e : Fin (m+m)) : (CutEvents.block (K := K) e).val=e.val := by
  refine Fin.addCases (fun e => ?_) (fun e => ?_) e
  · simp [CutEvents.block,finSumFinEquiv_symm_apply_castAdd,l3a_bFlow]
  · simp only [CutEvents.block,finSumFinEquiv_symm_apply_natAdd,l3a_bSlack]
    simp [Nat.add_comm]

theorem cutEntry_word (k : Fin L) (e : CutEvents.Event n m) :
    RecordBatch.sourceRecord (RecordBatch.cutSource x k e)=(cutEntry x k e).word := by
  unfold RecordBatch.sourceRecord RecordBatch.cutSource cutEntry Entry.word
  rw [coord_val,block_val]
  have hc : (l3a_pCut (J := J) k).val=k.val := by simp [l3a_pCut]
  rw [hc]
  cases h : e.2.1 <;> simp [h,CutEvents.coefficient,neg_div,div_neg]

theorem flowEntry_word (e : Fin m) :
    RecordBatch.sourceRecord (RecordBatch.flowSource x e)=(flowEntry x e).word := by
  simp [RecordBatch.sourceRecord,RecordBatch.flowSource,flowEntry,Entry.word,l3a_cFlow,l3a_bFlow,l3a_pLoad]

theorem loadEntry_word (j : Fin J) :
    RecordBatch.sourceRecord (RecordBatch.loadSource x j)=(loadEntry x j).word := by
  simp [RecordBatch.sourceRecord,RecordBatch.loadSource,loadEntry,Entry.word,l3a_cLoad,l3a_bLoad,l3a_pLoad,Nat.add_assoc,Nat.two_mul]

theorem entries_word :
    (RecordBatch.sourceRows x).map RecordBatch.sourceRecord=(entries x).map Entry.word := by
  unfold RecordBatch.sourceRows entries
  simp only [List.map_append,List.map_ofFn,List.map_map,Function.comp_def,flowEntry_word,loadEntry_word]
  congr 2
  unfold RecordBatch.events cutEntries
  rw [List.map_flatten,List.map_ofFn,List.ofFn_eq_map,List.map_flatMap]
  change ((List.finRange L).map _).flatten = ((List.finRange L).map _).flatten
  congr 1
  apply List.map_congr_left
  intro k hk
  simp only [Function.comp_apply,List.map_map]
  exact List.map_congr_left (fun e _ => cutEntry_word x k e)

end BlockFlow.Impl.BuildWords.RecordSpecs
