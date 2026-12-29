import BlockFlow.Impl.Fair.WeightStep
import BlockFlow.Impl.Fair.ResponseExact
import BlockFlow.Impl.Fair.UpdateExact

/-!
# Input representation for repeated signed weights

One graph, two sparse membership orientations and one set of inverse
scales are shared by all rounds. The physical state varies only in
its counter, cut mask, running edge sums and current weights.
-/

namespace BlockFlow.Impl.Fair.WeightLoop

open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen

structure Job (n m L : ℕ) where
  graph : Digraph n m
  rows : RowData n m L
  transpose : Vector (List (Fin L)) n
  box : BoxData ℚ m
  demand : Fin n → ℚ
  inv : Fin L → ℚ
  rate : ℚ
  D : ℕ
  w : ℕ
  W : ℕ

variable {n m L : ℕ} (j : Job n m L) (z : Fin L → ℚ × ℚ)
  (sum : Fin m → ℚ) (k : ℕ) (bits : Mask)

def layout : Static :=
  let a := PotentialWords.memberships j.transpose
  let b := UpdateWords.members j.rows
  ((ResponseWords.params j.graph j.box j.demand j.D j.w j.W,
      (SegmentSums.data a).2,n,List.ofFn (SegmentSums.entry a)),
    (((SegmentSums.data b).2,L,List.ofFn (SegmentSums.entry b)),encode j.rate),
    List.ofFn (encode ∘ j.inv))

def table : Pairs := List.ofFn (fun i => (1,encode (z i).1,encode (z i).2))

def pack : State := ((k,layout j,bits,List.ofFn (encode ∘ sum)),table z)

theorem records_pack :
    records (recordInput (pack j z sum k bits)) =
      (List.ofFn (CoeffRows.row z j.inv),List.ofFn (UpdateWords.signs z j.inv)) := by
  let r := recordInput (pack j z sum k bits)
  have hl : r.1 = L := rfl
  have hi : r.2.1 = List.ofFn (encode ∘ j.inv) := rfl
  have hp : r.2.2 = table z := rfl
  change records r = _
  unfold records
  rw [hl]
  apply Prod.ext <;> apply List.ext_getElem
  · simp
  · intro i _ h
    have hL : i < L := by simpa using h
    simp [coeff,Coordinates.read,hi,hp,table,hL,CoeffRows.row]
  · simp
  · intro i _ h
    have hL : i < L := by simpa using h
    simp [signs,Coordinates.read,hi,hp,table,hL,UpdateWords.signs]

theorem request_pack :
    (request (pack j z sum k bits)).1 =
      ResponseWords.input j.graph j.box j.demand j.transpose z j.inv j.D j.w j.W := by
  unfold request
  dsimp only
  rw [records_pack]
  rfl

theorem update_pack (e : Fin n → ℚ)
    (he : (reply (request (pack j z sum k bits))).1.2.2 = List.ofFn (encode ∘ e)) :
    update (reply (request (pack j z sum k bits))) =
      UpdateWords.pack j.rows z j.inv e j.rate (2^j.W) := by
  simp only [update,he]
  simp only [reply,request,records_pack]
  rfl

theorem addition_pack (f : Fin m → ℚ)
    (hf : (reply (request (pack j z sum k bits))).1.2.1 = List.ofFn (encode ∘ f)) :
    addition (reply (request (pack j z sum k bits))) =
      ((2^j.W,m,1,List.ofFn (encode ∘ f)),1,List.ofFn (encode ∘ sum)) := by
  simp only [addition,hf]
  change ((2^j.W,(List.ofFn (BoxWords.edge j.graph j.box)).length,1,_),1,_) = _
  rw [List.length_ofFn]
  rfl

end BlockFlow.Impl.Fair.WeightLoop
