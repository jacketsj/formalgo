import BlockFlow.Impl.Finite.ReadoutWords.CutEvents.Source
import Engine.Library.FlatRuns.WeightedRows

/-! Actual primitive boundary-weight pass for the finite outer
price update. The physically constructed sorted crossing keys
read precisely the represented half-edge numerator words, then
add them in one scatter to the corresponding cut row. -/

namespace BlockFlow.Impl.Finite.Outer
open Engine Engine.Library Engine.Library.FlatRuns BlockFlow.Impl

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
variable (p : PointData n m J)

/-- The actual physical labeled crossing keys equal the source's
canonical sorted event-list encoding. -/
-- Sketch: Unfold the represented split-incidence input, apply
-- the exact sorted crossing-key theorem, and identify source rows.
theorem crossingKeys_source (hi : ∀ v e,e∈x.inc v ↔ x.tail e=v ∨ x.head e=v) :
    CutEventsWords.crossingKeys (CutEventsWords.sourceInput x)=
      CSR.encodeRows (m+m+1) 0
        (List.ofFn (fun k : Fin L => (Buckets.row (Point.events x) k).map Fin.val)) := by
  rw [CutEventsWords.sourceInput_rep,
    CutEventsWords.crossingKeys_pack _ _ _ (CutEventsWords.sourceMembers_bound x)
      (CutEventsWords.endpoints_ne x),CutEventsWords.crossingRows_source x hi]

/-- Exact half-edge numerator array and actual sorted event keys
for the compiled natural weighted scatter. -/
def boundaryWordsInput : WeightedRows.Input :=
  (m+m+1,L,CutEventsWords.crossingKeys (CutEventsWords.sourceInput x),List.ofFn p.splitNum)

/-- The charged source sum is precisely the sum of stored
half-edge words of the visited row. -/
-- Sketch: Induct over the actual row's additive callback.
theorem boundarySum_nat (es : List (Fin (m+m))) :
    (boundarySumPlan p es).value=(es.map p.splitNum).sum := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [boundarySumPlan,ih,Nat.add_comm]

/-- The actual primitive weighted scatter agrees with every
boundary-weight word of the outer price update. -/
-- Sketch: Identify the ordered crossing keys, use the exact
-- weighted scatter theorem, and read the actual split numerator
-- table at each finite edge index.
theorem boundaryWords_entry (hi : ∀ v e,e∈x.inc v ↔ x.tail e=v ∨ x.head e=v) (k : Fin L) :
    Coordinates.read (WeightedRows.output (boundaryWordsInput x p)) k.val =
      (boundariesPlan x p).value[k.val] := by
  let rs := List.ofFn (fun k : Fin L => (Buckets.row (Point.events x) k).map Fin.val)
  have hL : rs.length=L := List.length_ofFn
  have hb : ∀ r∈rs,∀ j∈r,j < m+m+1 := by
    intro r hr j hj
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hj
    omega
  unfold boundaryWordsInput
  rw [crossingKeys_source x hi]
  change Coordinates.read (WeightedRows.output (m+m+1,L,CSR.encodeRows (m+m+1) 0 rs,
    List.ofFn p.splitNum)) k.val=_
  have hk : k.val<rs.length := by rw [hL]; exact k.isLt
  let k' : Fin rs.length := ⟨k.val,hk⟩
  have h := WeightedRows.read_encoded (m+m+1) rs (List.ofFn p.splitNum) (by omega) hb k'
  change Coordinates.read (WeightedRows.output (m+m+1,rs.length,CSR.encodeRows (m+m+1) 0 rs,
    List.ofFn p.splitNum)) k.val = _ at h
  conv at h => lhs; rw [hL]
  rw [h]
  simp only [boundariesPlan,Charged.thenDo_value,Point.eventsPlan_value,
    tabulatePlan_value,Vector.getElem_ofFn,boundarySum_nat]
  change ((rs[k'.val]).map (Coordinates.read (List.ofFn p.splitNum))).sum =
    ((Buckets.row (Point.events x) k).map p.splitNum).sum
  simp only [rs,List.getElem_ofFn,k',Fin.eta,List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp [Coordinates.read,List.getElem?_ofFn,e.isLt]

end BlockFlow.Impl.Finite.Outer
