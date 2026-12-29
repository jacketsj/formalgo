import BlockFlow.Impl.Finite.ReadoutWords.FinishLink
import BlockFlow.Impl.Finite.ReadoutWords.Boundary
import BlockFlow.Impl.Finite.OuterUpdate

/-! The complete exact array-valued outer readout. The actual
weighted crossing output is fed to the cut quotient pass, and
its actual output to the potential scatter. The independent
primal pass reads only the old primal words. -/

namespace BlockFlow.Impl.Finite.Outer
open Engine Engine.FixedGrid Engine.Library Engine.Library.FlatRuns
open BlockFlow.Impl BlockFlow.Impl.Settings

variable {n m J L K : ℕ} {V : Type}

/-- Actual cut quotient input from the physical weighted event array. -/
def sparseCutWordsInput (x : IpmIn V n m J L K) (p : PointData n m J)
    (S N : ℕ) (ah : Fraction) (v : Fin (L+J) → Parts) : PriceWords.Input :=
  ((S,N,ah.num,ah.den,0),WeightedRows.output (boundaryWordsInput x p),List.ofFn v)

private theorem natSums_length (a : NatSums.Input) : (NatSums.output a).length=a.1 := by
  have h (rs : List (ℕ × ℕ)) (xs : List ℕ) :
      (rs.foldl NatSums.step xs).length=xs.length := by
    induction rs generalizing xs with
    | nil => rfl
    | cons r rs ih => simp [NatSums.step,ih]
  unfold NatSums.output
  rw [h,List.length_replicate]

private theorem eq_of_reads {A : Type} [Inhabited A] {d : ℕ}
    (a : List A) (q : Fin d → A) (hl : a.length=d)
    (h : ∀ k : Fin d,Coordinates.read a k.val=q k) :
    a=List.ofFn q := by
  apply List.ext_getElem
  · simp [hl]
  · intro i hi hj
    let k : Fin d := ⟨i,by simpa [hl] using hi⟩
    simpa [Coordinates.read,List.getElem?_eq_getElem hi,k] using h k

-- Sketch: Compare the actual output array of the weighted pass
-- entrywise with the source boundary plan.
theorem sparseCutWordsInput_eq (x : IpmIn V n m J L K) (p : PointData n m J)
    (hi : ∀ u e,e∈x.inc u ↔ x.tail e=u ∨ x.head e=u)
    (S N : ℕ) (ah : Fraction) (v : Fin (L+J) → Parts) :
    sparseCutWordsInput x p S N ah v=cutPriceWordsInput x p S N ah v := by
  have hl : (WeightedRows.output (boundaryWordsInput x p)).length=L :=
    natSums_length _
  have he := eq_of_reads (WeightedRows.output (boundaryWordsInput x p))
    (fun k : Fin L => (boundariesPlan x p).value[k.val]) hl (boundaryWords_entry x p hi)
  unfold sparseCutWordsInput cutPriceWordsInput
  rw [he]

/-- Actual full persistent price input. The coefficient array is
passed directly from the quotient output to the unique member
scatter, retaining the same original sparse query ordering. -/
def sparsePriceWordsInput (x : IpmIn V n m J L K) (p : PointData n m J)
    (S N : ℕ) (ah : Fraction) (v : Fin (L+J) → Parts) : FinishPrices.Input :=
  finishWordsInput x p
    (PotentialWords.output (n+m,CutEventsWords.eventQueries (CutEventsWords.sourceInput x),
      PriceWords.output (sparseCutWordsInput x p S N ah v)))
    (PriceWords.output (loadPriceWordsInput L p S N ah v))

-- Sketch: The actual quotient array has precisely one entry
-- per cut; its indexed re-enumeration equals the same array.
theorem sparsePriceWordsInput_eq (x : IpmIn V n m J L K) (p : PointData n m J)
    (hi : ∀ u e,e∈x.inc u ↔ x.tail e=u ∨ x.head e=u)
    (S N : ℕ) (ah : Fraction) (v : Fin (L+J) → Parts) :
    sparsePriceWordsInput x p S N ah v=fullPriceWordsInput x p S N ah v := by
  let q := PriceWords.output (cutPriceWordsInput x p S N ah v)
  have hq : q.length=L := by simp [q,PriceWords.output,cutPriceWordsInput]
  have hlist : q=List.ofFn (fun k : Fin L => q.getD k.val (0,0)) := by
    apply List.ext_getElem
    · simpa using hq
    · intro i hi hj
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  unfold sparsePriceWordsInput fullPriceWordsInput potentialWordsInput
  rw [sparseCutWordsInput_eq x p hi]
  change finishWordsInput x p (PotentialWords.output (n+m,CutEventsWords.eventQueries (CutEventsWords.sourceInput x),q)) _=
    finishWordsInput x p (PotentialWords.output (n+m,CutEventsWords.eventQueries (CutEventsWords.sourceInput x),List.ofFn (fun k : Fin L => q.getD k.val (0,0)))) _
  rw [←hlist]

/-- The two flat output arrays of the complete finite readout. -/
def sparseUpdateWords (x : IpmIn V n m J L K) (p : PointData n m J)
    (S N : ℕ) (α h : Fraction) (r : Fin (m+(m+J)) → Parts) (v : Fin (L+J) → Parts) :
    List ℕ × List Parts :=
  (PrimalWords.output (primalWordsInput p N h r),
    FinishPrices.output (sparsePriceWordsInput x p S N (α*h) v))

-- Sketch: The independent primal and price passes observe
-- exclusively the old point. The source move preserves old
-- primal counts in the price pass and the new price fields in
-- the primal pass, so read the exact two array results.
theorem sparseUpdateWords_entry (x : IpmIn V n m J L K) (p : PointData n m J)
    (hi : ∀ u e,e∈x.inc u ↔ x.tail e=u ∨ x.head e=u)
    (S N : ℕ) (α h : Fraction) (r : Fin (m+(m+J)) → Parts) (v : Fin (L+J) → Parts) :
    let z := sparseUpdateWords x p S N α h r v
    let q := (updatePlan p x S N α h r v).value
    (∀ i,Coordinates.read z.1 (primalKey i).val=q.primalNum i) ∧
    (∀ i,Coordinates.read z.2 (priceKey i).val=priceRead q (priceKey i)) := by
  intro z q
  constructor
  · intro i
    unfold z sparseUpdateWords q
    change (PrimalWords.output (primalWordsInput p N h r)).getD (primalKey i).val 0=_
    rw [primalWords_entry]
    rcases i with e | (e | j) <;> rfl
  · intro i
    unfold z sparseUpdateWords q
    rw [sparsePriceWordsInput_eq x p hi]
    rw [fullPriceWords_entry]
    rcases i with u | (e | j) <;> rfl

end BlockFlow.Impl.Finite.Outer
