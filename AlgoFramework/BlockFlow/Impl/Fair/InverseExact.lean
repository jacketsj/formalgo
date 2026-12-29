import BlockFlow.Impl.Fair.InverseWords
import BlockFlow.Spec.EvalRatGather
import Engine.RationalSparseMaxQuotient
import Engine.RationalSegmentCost

/-!
# Directed row scales from two sparse layouts

Only the boundary lookup map varies between the new progress row
and the fixed rows. The two-table lemma accepts any aligned layout
with the right ordered list of edge values.
-/

namespace BlockFlow.Impl.Fair.InverseWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {n m p L D d w l W : ℕ} (b : Fin n → ℚ) (c : Fin p → ℚ)
    (vs : Fin L → List (Fin n)) (es : Fin L → List (Fin p))

def input (W : ℕ) : SparseMaxQuotient.Input :=
  ((SegmentSums.pack vs b (2^W),SegmentSums.pack es c (2^W)),encode (1/3))

def value (i : Fin L) := scale ((vs i).map b).sum ((es i).map c).sum

-- Sketch: Read the canonical reductions at each index. The maximum
-- is an operand up to sign and the quotient fits by the inverse bound.
theorem output_eq (hb : Trace.Cells D w b) (hc : Trace.Cells D w c)
    (hd : GridSize d D) (hv : ∀ i, (vs i).length ≤ 2 ^ l)
    (he : ∀ i, (es i).length ≤ 2 ^ l) (hw : Trace.inverseBits d l w ≤ W) :
    (SparseMaxQuotient.output (input b c vs es W)).1 =
      (1,List.ofFn (encode ∘ value b c vs es)) := by
  have hf (i : Fin L) := fits b c (vs i) (es i) hb hc hd (hv i) (he i) hw
  unfold Trace.inverseBits at hw
  have ht : d + (l+w) + 1 ≤ W := by omega
  have hq : RatWidth W (1/3) :=
    RatWidth.mono (w := 2) (by rw [one_div]; apply RatWidth.inv; unfold RatWidth; decide) (by omega)
  let a := fun i => ((vs i).map b).sum
  let y := fun i => ((es i).map c).sum
  simp only [SparseMaxQuotient.output,SparseMaxQuotient.arrange,SparseMaxQuotient.both,input,
    SegmentSums.build_exact (RowWords.grid vs hb hd hv ht),
    SegmentSums.build_exact (RowWords.grid es hc hd he ht)]
  exact MaxQuotient.exact_output (2^W) (1/3) a y
    (Guard.within_of_fits (width_fits hq) le_rfl)
    (fun i => Guard.within_of_fits (width_fits (hf i).1) le_rfl)
    (fun i => Guard.within_of_fits (width_fits (hf i).2) le_rfl)

-- Sketch: Row-specific capacity arrays need only agree at their
-- actual sparse lookups. Repeated occurrences are retained.
theorem eval_eq (rows : RowData n m L) (caps : Fin L → Fin m → ℚ)
    (h : ∀ i, (es i).map c = (Buckets.row rows.edges i).map (caps i)) :
    evalRat (inversesM rows 0 1 3 b caps) =
      some (value b c (Buckets.row rows.vertices) es) := by
  apply evalRat_gather
  intro i
  rw [eval_row,value,h]

end BlockFlow.Impl.Fair.InverseWords
