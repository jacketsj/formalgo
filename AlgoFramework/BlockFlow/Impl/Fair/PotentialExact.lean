import BlockFlow.Impl.Fair.PotentialCost
import BlockFlow.Impl.Fair.CoeffRowsExact
import BlockFlow.Impl.Fair.RowWords
import Engine.RationalSegmentCost

/-!
# Semantic composition of the signed coefficient and transpose passes

The shared array delivered to the row program consists precisely of
the freshly computed coefficients. The input contains only the weights,
inverse scales and sparse transpose. No coefficient is supplied externally.
-/

namespace BlockFlow.Impl.Fair.PotentialWords

open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec

variable {n m L w v W : ℕ} (rows : RowData n m L)
  (ms : Vector (List (Fin L)) n) (z : Fin L → ℚ × ℚ) (inv : Fin L → ℚ)

def memberships (i : Fin n) := Buckets.row ms i

def pack (C : ℕ) : Input :=
  (CoeffRows.pack z inv C, (SegmentSums.data (memberships ms)).2, n,
    List.ofFn (SegmentSums.entry (memberships ms)))

def value (i : Fin n) :=
  ((memberships ms i).map (CoeffRows.result z inv)).sum

-- Sketch: The rational source program first gathers coefficients,
-- then adds the ones appearing in each membership list.
theorem eval_eq :
    evalRat (potentialM rows ms 0 inv z) = some (value ms z inv) := by
  rw [potentialM,evalRat_bind,CoeffRows.eval_eq]
  exact RowWords.gather_eval (memberships ms)

variable (hz : ∀ i, Trace.Pair w (z i)) (hi : ∀ i, RatWidth v (inv i))
  (hc : Registers.width (max w v) 2 ≤ W)
include hz hi hc

-- Sketch: The register proof establishes the exact encoded value
-- of every entry read by the transfer pass.
theorem column :
    let x := pack ms z inv (2 ^ W)
    let b := (CoeffRows.build x.1,x.2)
    (List.range (length b)).map (cell b) = SegmentSums.values (CoeffRows.result z inv) := by
  dsimp only
  apply List.ext_getElem
  · rw [List.length_map,List.length_range,SegmentSums.values,List.length_ofFn]
    rfl
  · intro i _ h
    have hL : i < L := by simpa [SegmentSums.values] using h
    rw [List.getElem_map, List.getElem_range]
    change (Coordinates.read (CoeffRows.build (CoeffRows.pack z inv (2 ^ W))).2.2 i).2 = _
    rw [CoeffRows.exact_rows z inv hz hi (Nat.pow_le_pow_right (by decide) hc)]
    simp [Coordinates.read,SegmentSums.values,hL]

-- Sketch: The intermediate table is precisely the value column of
-- the segmented summation input. Only the transpose was retained.
theorem output_eq :
    output (pack ms z inv (2 ^ W)) = SegmentSums.build
      (SegmentSums.pack (memberships ms) (CoeffRows.result z inv) (2 ^ W)) := by
  have he := column ms z inv hz hi hc
  dsimp only at he
  unfold output
  dsimp only
  rw [he]
  rfl

-- Sketch: The coefficient uses two weight operands and one inverse.
-- Invoke the short-row proof on the computed table.
theorem exact_rows (hb : w + w + 1 + v ≤ W)
    (hs : ∀ j, 1 + (memberships ms j).length * (w + w + 1 + v + 1) ≤ W) :
    (output (pack ms z inv (2 ^ W))).2 = List.ofFn (fun j => (1,encode (value ms z inv j))) := by
  have hf (i : Fin L) : RatWidth (w + w + 1 + v) (CoeffRows.result z inv i) := by
    simpa only [CoeffRows.result,sub_eq_add_neg] using
      ((hz i).2.add_tight (hz i).1.neg).mul_tight (hi i)
  rw [output_eq ms z inv hz hi hc]
  exact SegmentSums.build_exact (RowWords.short (memberships ms) hf hb hs)

end BlockFlow.Impl.Fair.PotentialWords
