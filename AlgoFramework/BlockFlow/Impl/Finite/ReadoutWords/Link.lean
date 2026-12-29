import BlockFlow.Impl.Finite.ReadoutWords.Primal
import BlockFlow.Impl.Finite.ReadoutWords.Price
import BlockFlow.Impl.Finite.OuterReadout

/-! Exact bridges between the primitive compiled quotient arrays
and the actual represented outer readout. The primal numbering
and the cut/load column offsets are those of the existing
sparse solver; no new mathematical rounding is introduced. -/

namespace BlockFlow.Impl.Finite.Outer
open Engine Engine.FixedGrid Engine.Library BlockFlow.Impl BlockFlow.Impl.Settings
open BlockFlow.Ipm.Saddle

variable {n m J L K : ℕ} {V : Type}

/-- Flatten the three actual primal arrays in their original
lifted solver-coordinate numbering. -/
def primalRead (p : PointData n m J) : Fin (m+(m+J)) → ℕ :=
  Fin.addCases (fun e => p.flow[e.val]) (Fin.addCases (fun e => p.slack[e.val]) (fun j => p.load[j.val]))

/-- Primitive input for the actual primal quotient batch. -/
def primalWordsInput (p : PointData n m J) (N : ℕ) (h : Fraction)
    (r : Fin (m+(m+J)) → Parts) : PrimalWords.Input :=
  ((N,h.num,h.den),List.ofFn (primalRead p),List.ofFn r)

/-- Common source numbering and raw position map. -/
def primalKey : (Fin m ⊕ Fin m ⊕ Fin J) → Fin (m+(m+J))
  | .inl e => l3a_cFlow e
  | .inr (.inl e) => l3a_cSlack e
  | .inr (.inr j) => l3a_cLoad j

/-- The compiled batch's observed entry agrees exactly with
the actual represented primal-move word. -/
-- Sketch: The primitive packed input reads the corresponding
-- old vector and numbered solver coordinate at each index.
theorem primalWords_entry (p : PointData n m J) (N : ℕ) (h : Fraction)
    (r : Fin (m+(m+J)) → Parts) (i : Fin m ⊕ Fin m ⊕ Fin J) :
    (PrimalWords.output (primalWordsInput p N h r)).getD (primalKey i).val 0 =
      (p.primalMovePlan N h r).value.primalNum i := by
  have hi : (primalKey i).val<(primalWordsInput p N h r).2.1.length := by
    simp [primalWordsInput]
  rw [PrimalWords.output_entry _ _ hi]
  unfold PrimalWords.entry primalWordsInput Coordinates.read
  simp only [List.getElem?_ofFn, dif_pos (primalKey i).isLt, Option.getD_some, PrimalWords.move_eq,Fin.eta]
  rcases i with e | (e | j) <;>
    simp [primalKey,primalRead,l3a_cFlow,l3a_cSlack,l3a_cLoad,PointData.primalMovePlan,
      Charged.thenDo_value,tabulatePlan_value,Vector.getElem_ofFn,PointData.primalNum,Fin.addCases_left,Fin.addCases_right]

/-- Primitive input for the cut-price quotient pass. -/
def cutPriceWordsInput (x : IpmIn V n m J L K) (p : PointData n m J)
    (S N : ℕ) (ah : Fraction) (v : Fin (L+J) → Parts) : PriceWords.Input :=
  ((S,N,ah.num,ah.den,0),List.ofFn (fun k : Fin L => (boundariesPlan x p).value[k.val]),List.ofFn v)

/-- The compiled batch's cut quotient equals the actual sparse
coefficient word at that cut index. -/
-- Sketch: Read precisely the actual boundary sum and the
-- original cut column of the solver's price vector.
theorem cutPriceWords_entry (x : IpmIn V n m J L K) (p : PointData n m J)
    (S N : ℕ) (ah : Fraction) (v : Fin (L+J) → Parts) (k : Fin L) :
    (PriceWords.output (cutPriceWordsInput x p S N ah v)).getD k.val (0,0)=
      (coefficientsPlan S N ah (boundariesPlan x p).value v).value[k.val] := by
  have hk : k.val<(cutPriceWordsInput x p S N ah v).2.1.length := by
    simpa [cutPriceWordsInput] using k.isLt
  rw [PriceWords.output_entry _ _ hk]
  unfold PriceWords.entry cutPriceWordsInput Coordinates.read
  simp [List.getElem?_ofFn,k.isLt,show k.val<L+J by omega,PriceWords.move_eq,
    coefficientsPlan,tabulatePlan_value,Vector.getElem_ofFn,l3a_pCut]
  rfl

/-- Primitive input for the load-price quotient pass, beginning
at the exact offset after the cut price columns. -/
def loadPriceWordsInput (L : ℕ) (p : PointData n m J)
    (S N : ℕ) (ah : Fraction) (v : Fin (L+J) → Parts) : PriceWords.Input :=
  ((S,N,ah.num,ah.den,L),List.ofFn (fun j : Fin J => 4*p.load[j.val]),List.ofFn v)

/-- The compiled batch's load quotient equals the exact signed
increment used in the actual persistent load-price update. -/
-- Sketch: Its retained base offset reads the original numbered
-- load column and the same four-times-load denominator.
theorem loadPriceWords_entry (L : ℕ) (p : PointData n m J)
    (S N : ℕ) (ah : Fraction) (v : Fin (L+J) → Parts) (j : Fin J) :
    (PriceWords.output (loadPriceWordsInput L p S N ah v)).getD j.val (0,0)=
      priceIndex S N ah (v (l3a_pLoad j)) (4*p.load[j.val]) := by
  have hj : j.val<(loadPriceWordsInput L p S N ah v).2.1.length := by
    simpa [loadPriceWordsInput] using j.isLt
  rw [PriceWords.output_entry _ _ hj]
  unfold PriceWords.entry loadPriceWordsInput Coordinates.read
  simp [List.getElem?_ofFn,j.isLt,show L+j.val<L+J by omega,PriceWords.move_eq,l3a_pLoad]
  rfl

end BlockFlow.Impl.Finite.Outer
