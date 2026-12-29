import BlockFlow.Impl.BuildWords.HalfIncidenceStream
import BlockFlow.Impl.BuildWords.CutEvents
import BlockFlow.Impl.BuildWords.BalanceBatchRep

/-! The physical half-incidence CSR represents exactly the oriented
occurrences of the original builder, with both entries of loops and
repeated incidences retained. -/

namespace BlockFlow.Impl.BuildWords.HalfIncidence
open Engine Engine.Library Engine.Library.FlatRuns BlockFlow.Spec

variable {n m J L K : Nat} (x : IpmIn ℚ n m J L K)

def edgeTable : List Edge := List.ofFn (fun e : Fin m => ((x.tail e).val,(x.head e).val))

def pack : Input := (n,m,edgeTable x,BalanceBatch.segments x)

def tag (e : CutEvents.Event n m) : Nat := 2*e.1.val+(if e.2.1 then 1 else 0)

def cell (e : CutEvents.Event n m) : Nat := tag e*nodes n m+e.2.2.val

def sourceRows : List (List Nat) :=
  List.ofFn (fun u : Fin (n+m) => (CutEvents.incident x u).map cell)

theorem tag_bound (e : CutEvents.Event n m) : tag e < tags m := by
  unfold tag tags
  have he := e.1.isLt
  split <;> omega

theorem cell_bound (e : CutEvents.Event n m) : cell e < cellBase n m := by
  have ht := tag_bound e
  have ho : e.2.2.val < nodes n m := by unfold nodes; omega
  unfold cell cellBase
  rw [Nat.mul_comm (nodes n m)]
  exact (show tag e*nodes n m+e.2.2.val < (tag e+1)*nodes n m by rw [Nat.succ_mul]; omega).trans_le
    (Nat.mul_le_mul_right _ ht)

theorem expanded_pack :
    expanded (pack x) = (n,m,edgeTable x,CSR.encodeRows (m+1) 0 (BalanceBatch.keyRows x)) := by
  have hq : rowQueries (pack x) = Expand.rowQueries (BalanceBatch.keyRows x) 0 := by
    simp [rowQueries,pack,BalanceBatch.segments,Expand.rowQueries]
  unfold expanded expandInput
  change (n,m,edgeTable x,Expand.output (m+1,Segments.encode (BalanceBatch.keyRows x),rowQueries (pack x))) = _
  rw [hq,Expand.output_rows]

private theorem read_edge (e : Fin m) :
    Coordinates.read (edgeTable x) e.val = ((x.tail e).val,(x.head e).val) := by
  simp [edgeTable,Coordinates.read,e.isLt]

private theorem origPresent_pack (v : Fin n) (e : Fin m) :
    origPresent (expanded (pack x)) (v.val*(m+1)+e.val) =
      (CutEvents.origRecord x v e).map (fun a => v.val*cellBase n m+cell a) := by
  rw [expanded_pack]
  have he := CSR.key_decode (m+1) v.val e.val (by omega) (by omega)
  unfold origPresent present origSlots origSlot
  change ([((v.val*(m+1)+e.val)/(m+1)*cellBase n m+
      (2*((v.val*(m+1)+e.val)%(m+1)+0*m))*nodes n m+(n+(v.val*(m+1)+e.val)%(m+1)),
      if (Coordinates.read (edgeTable x) ((v.val*(m+1)+e.val)%(m+1))).1=(v.val*(m+1)+e.val)/(m+1) then 0 else 1),
    ((v.val*(m+1)+e.val)/(m+1)*cellBase n m+
      (2*((v.val*(m+1)+e.val)%(m+1)+1*m))*nodes n m+(n+(v.val*(m+1)+e.val)%(m+1)),
      if (Coordinates.read (edgeTable x) ((v.val*(m+1)+e.val)%(m+1))).2=(v.val*(m+1)+e.val)/(m+1) then 0 else 1)].filter
        (fun a => decide (a.2=0))).map Prod.fst = _
  rw [he.1,he.2,read_edge x]
  have ht : ((x.tail e).val=v.val) ↔ x.tail e=v := Fin.val_inj
  have hh : ((x.head e).val=v.val) ↔ x.head e=v := Fin.val_inj
  by_cases h₁ : x.tail e=v <;> by_cases h₂ : x.head e=v <;>
    simp [ht,hh,h₁,h₂,CutEvents.origRecord,cell,tag,l3a_midIdx,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem midPresent_pack (e : Fin m) :
    midPresent (expanded (pack x)) e.val =
      (CutEvents.midpointRecords x e).map (fun a => (n+e.val)*cellBase n m+cell a) := by
  rw [expanded_pack]
  unfold midPresent present midSlots midSlot
  change ([((n+e.val)*cellBase n m+(2*(e.val+0*m)+1)*nodes n m+
      (Coordinates.read (edgeTable x) e.val).1,0),
    ((n+e.val)*cellBase n m+(2*(e.val+1*m)+1)*nodes n m+
      (Coordinates.read (edgeTable x) e.val).2,0)].filter
        (fun a => decide (a.2=0))).map Prod.fst = _
  rw [read_edge x]
  simp [CutEvents.midpointRecords,cell,tag,l3a_origIdx,Nat.add_assoc,Nat.add_comm]

private theorem flatMap_join {A B : Type} (f : A→List B) (xs : List (List A)) :
    xs.flatten.flatMap f = (xs.map (fun ys => ys.flatMap f)).flatten := by
  induction xs with
  | nil => rfl
  | cons r rs ih => simp [List.flatMap_append,ih]

private theorem flatMap_map_flatten {A B : Type} (f : A→List B) (xs : List A) :
    xs.flatMap f = (xs.map f).flatten := by
  induction xs with
  | nil => rfl
  | cons r rs ih => simp [List.flatMap_cons,ih]

private theorem original_stream :
    (expanded (pack x)).2.2.2.flatMap (origPresent (expanded (pack x))) =
      (List.ofFn (fun v : Fin n => ((x.inc v).flatMap (CutEvents.origRecord x v)).map
        (fun a => v.val*cellBase n m+cell a))).flatten := by
  have he : (expanded (pack x)).2.2.2 = CSR.encodeRows (m+1) 0 (BalanceBatch.keyRows x) := by
    rw [expanded_pack]
  rw [he,BalanceBatch.keyRows,CSR.encodeRows_ofFn,flatMap_join,List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext v
  simp only [Function.comp_apply,Nat.zero_add]
  rw [List.flatMap_map,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro e he
  simpa using origPresent_pack x v e

private theorem midpoint_stream :
    (List.range m).flatMap (midPresent (expanded (pack x))) =
      (List.ofFn (fun e : Fin m => (CutEvents.midpointRecords x e).map
        (fun a => (n+e.val)*cellBase n m+cell a))).flatten := by
  rw [flatMap_map_flatten]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    let e : Fin m := ⟨i,by simpa using hj⟩
    simpa [e] using midPresent_pack x e

/-- The actual stored oriented incidence CSR preserves every source
occurrence, including the adjacency ordering. -/
theorem output_pack : output (pack x) = Segments.encode (sourceRows x) := by
  have hfilter := filtered_eq (expanded (pack x))
  have he : FlagFilter.output (keys (expanded (pack x)),flags (expanded (pack x))) =
      CSR.encodeRows (cellBase n m) 0 (sourceRows x) := by
    rw [hfilter,show (expanded (pack x)).2.1=m from rfl,original_stream,midpoint_stream]
    unfold sourceRows
    rw [CSR.encodeRows_ofFn,List.ofFn_add,List.flatten_append]
    congr 1
    · congr 1
      apply congrArg List.ofFn
      funext v
      change _ = ((CutEvents.incident x (Fin.castAdd m v)).map cell).map _
      rw [CutEvents.incident,finSumFinEquiv_symm_apply_castAdd,List.map_map]
      simp [Function.comp_def]
    · congr 1
      apply congrArg List.ofFn
      funext e
      rw [CutEvents.incident,finSumFinEquiv_symm_apply_natAdd,List.map_map]
      simp [Function.comp_def]
  have hb : ∀ r∈sourceRows x,∀ a∈r,a<cellBase n m := by
    intro r hr a ha
    obtain ⟨u,rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    exact cell_bound e
  unfold output filterStage packed
  change CSR.output (cellBase n m,n+m,FlagFilter.output (keys (expanded (pack x)),flags (expanded (pack x)))) = _
  rw [he,← show (sourceRows x).length=n+m from by simp [sourceRows]]
  exact CSR.output_encodeRows _ _ (Nat.mul_pos (by unfold nodes; omega) (by unfold tags; omega)) hb

end BlockFlow.Impl.BuildWords.HalfIncidence
