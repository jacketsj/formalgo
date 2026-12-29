import BlockFlow.Impl.Finite.ReadoutWords.FinishPrices
import BlockFlow.Impl.Finite.ReadoutWords.PotentialLink
import BlockFlow.Impl.Finite.ReadoutWords.Link

/-! Exact physical price assembly. The final flat array uses the
same balance, capacity and load numbering as the source. The
only capacity subtraction uses the actual indexed head vertex. -/

namespace BlockFlow.Impl.Finite.Outer
open Engine Engine.FixedGrid Engine.Library BlockFlow.Impl BlockFlow.Impl.Settings

variable {n m J L K : ℕ} {V : Type}

/-- Flatten the persistent signed prices into a common array. -/
def priceRead (p : PointData n m J) : Fin (n+(m+J)) → Parts :=
  Fin.addCases (fun i => p.yBal[i.val])
    (Fin.addCases (fun e => p.yCap[e.val]) (fun j => p.yLoad[j.val]))

/-- Common numbering of the three persistent price families. -/
def priceKey : (Fin n ⊕ Fin m ⊕ Fin J) → Fin (n+(m+J))
  | .inl i => Fin.castAdd (m+J) i
  | .inr (.inl e) => Fin.natAdd n (Fin.castAdd J e)
  | .inr (.inr j) => Fin.natAdd n (Fin.natAdd m j)

/-- Preserve the old flat signed words, the actual static head
indices, and the two already computed increment arrays. -/
def finishWordsInput (x : IpmIn V n m J L K) (p : PointData n m J)
    (P Q : List Parts) : FinishPrices.Input :=
  ((n,m),List.ofFn (fun e => (x.head e).val),List.ofFn (priceRead p),P,Q)

private theorem read_ofFn {A : Type} [Inhabited A] {d : ℕ} (f : Fin d → A) (i : Fin d) :
    Coordinates.read (List.ofFn f) i.val=f i := by
  simp [Coordinates.read,i.isLt]

-- Sketch: Each of the three prescribed position classes reads
-- just the corresponding old word and actual increment.
theorem finishWords_entry (x : IpmIn V n m J L K) (p : PointData n m J)
    (P Q : List Parts) (i : Fin n ⊕ Fin m ⊕ Fin J) :
    Coordinates.read (FinishPrices.output (finishWordsInput x p P Q)) (priceKey i).val =
      match i with
      | .inl u => FixedGrid.add p.yBal[u.val] (Coordinates.read P u.val)
      | .inr (.inl e) => FixedGrid.add p.yCap[e.val]
        (FixedGrid.sub (Coordinates.read P (n+e.val))
          (Coordinates.read P (x.head e).val))
      | .inr (.inr j) => FixedGrid.add p.yLoad[j.val] (Coordinates.read Q j.val) := by
  have hk : (priceKey i).val < (finishWordsInput x p P Q).2.2.1.length := by
    simpa [finishWordsInput] using (priceKey i).isLt
  change (FinishPrices.output (finishWordsInput x p P Q)).getD (priceKey i).val (0,0)=_
  rw [FinishPrices.output_entry _ _ hk]
  unfold FinishPrices.entry finishWordsInput
  rw [read_ofFn]
  rcases i with u | (e | j)
  · simp [priceKey,priceRead,u.isLt]
  · have hn : ¬ n+e.val < n := by omega
    have hm : n+e.val < n+m := by have := e.isLt; omega
    simp [priceKey,priceRead,hn,hm,read_ofFn]
  · have hn : ¬ n+(m+j.val) < n := by omega
    have hm : ¬ n+(m+j.val) < n+m := by omega
    have hj : n+(m+j.val)-(n+m)=j.val := by omega
    simp [priceKey,priceRead,hn,hm,hj]

/-- Primitive price assembly input after the compiled cut and
load quotient arrays and the sparse signed potential scatter. -/
def fullPriceWordsInput (x : IpmIn V n m J L K) (p : PointData n m J)
    (S N : ℕ) (ah : Fraction) (v : Fin (L+J) → Parts) : FinishPrices.Input :=
  let q := fun k : Fin L => (PriceWords.output (cutPriceWordsInput x p S N ah v)).getD k.val (0,0)
  finishWordsInput x p (PotentialWords.output (potentialWordsInput x q))
    (PriceWords.output (loadPriceWordsInput L p S N ah v))

-- Sketch: Instantiate the exact cut coefficient, potential and
-- load increment entry bridges, then read the matching source
-- persistent price family.
theorem fullPriceWords_entry (x : IpmIn V n m J L K) (p : PointData n m J)
    (S N : ℕ) (ah : Fraction) (v : Fin (L+J) → Parts)
    (i : Fin n ⊕ Fin m ⊕ Fin J) :
    Coordinates.read (FinishPrices.output (fullPriceWordsInput x p S N ah v)) (priceKey i).val=
      priceRead (priceMovePlan p x S N ah v).value (priceKey i) := by
  unfold fullPriceWordsInput
  rw [finishWords_entry]
  have hq : (fun k : Fin L => (PriceWords.output (cutPriceWordsInput x p S N ah v)).getD k.val (0,0))=
      fun k : Fin L => (coefficientsPlan S N ah (boundariesPlan x p).value v).value[k.val] := by
    funext k
    exact cutPriceWords_entry x p S N ah v k
  rw [hq]
  rcases i with u | (e | j)
  · have hpot := potentialWords_entry x (fun k : Fin L => (coefficientsPlan S N ah (boundariesPlan x p).value v).value[k.val]) (Fin.castAdd m u)
    simp only [Fin.val_castAdd] at hpot
    simp only []
    rw [hpot]
    simp [priceRead,priceKey,priceMovePlan,Charged.thenDo_value,tabulatePlan_value]
  · have hmid := potentialWords_entry x (fun k : Fin L => (coefficientsPlan S N ah (boundariesPlan x p).value v).value[k.val]) (Fin.natAdd n e)
    have hhead := potentialWords_entry x (fun k : Fin L => (coefficientsPlan S N ah (boundariesPlan x p).value v).value[k.val]) (Fin.castAdd m (x.head e))
    simp only [Fin.val_natAdd] at hmid
    simp only [Fin.val_castAdd] at hhead
    simp only []
    rw [hmid,hhead]
    simp [priceRead,priceKey,priceMovePlan,Charged.thenDo_value,tabulatePlan_value]
  · change FixedGrid.add _ ((PriceWords.output (loadPriceWordsInput L p S N ah v)).getD j.val (0,0))=_
    rw [loadPriceWords_entry]
    simp [priceRead,priceKey,priceMovePlan,Charged.thenDo_value,tabulatePlan_value]

end BlockFlow.Impl.Finite.Outer
