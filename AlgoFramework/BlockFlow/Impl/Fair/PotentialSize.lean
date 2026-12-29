import BlockFlow.Impl.Fair.PotentialExact
import Engine.RationalSegmentMetric

/-! Sparse volume and timing including the coded input to both passes. -/

namespace BlockFlow.Impl.Fair.PotentialWords

open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open Formalgo Formalgo.Lib.IR MachineKit.Control

variable {n L : ℕ} (ms : Vector (List (Fin L)) n)
  (z : Fin L → ℚ × ℚ) (inv : Fin L → ℚ)

theorem count_eq : SegmentSums.count (memberships ms) = Buckets.size ms := by
  simp [SegmentSums.count, List.sum_ofFn, Buckets.size, memberships]

-- Sketch: Each row stores three rationals and each transpose
-- header stores an offset and a length.
theorem code_length (C : Nat) :
    (Code.encode (Value := Nat) (pack ms z inv C)).length =
      L * 9 + n * 2 + Buckets.size ms + 7 := by
  let r := memberships ms
  change (([C] ++ ([0] ++ ([L] ++ Code.encode (Value := Nat) (List.ofFn (CoeffRows.row z inv)))))
      ++ (Code.encode (Value := Nat) (SegmentSums.data r).2 ++
        ([n] ++ Code.encode (Value := Nat) (List.ofFn (SegmentSums.entry r))))).length = _
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [WordMetric.listLength _ (k := 9) (fun _ => rfl),
    WordMetric.listLength (SegmentSums.data r).2 (k := 1) (fun _ => rfl),
    WordMetric.listLength (List.ofFn (SegmentSums.entry r)) (k := 2) (fun _ => rfl),
    List.length_ofFn, List.length_ofFn, SegmentSums.payload]
  unfold r
  rw [count_eq]
  omega

-- Sketch: Substitute the exact sparse work and both arithmetic
-- instructions per signed row. Include the intermediate column.
theorem total_eq (C : Nat) :
    let g := Guard.work (C,0,zero,zero)
    total work (pack ms z inv C) =
      L * (2*g + 38) + n * (g + 11) + Buckets.size ms * (g + 5) + 36 := by
  let x := pack ms z inv C
  have hs : SegmentSums.work (shape x) =
      SegmentSums.work (SegmentSums.pack (memberships ms) (CoeffRows.result z inv) C) := rfl
  change work x + (Code.encode (Value := Nat) x).length + 1 = _
  rw [work,hs,SegmentSums.work_eq,count_eq]
  unfold x
  rw [code_length]
  simp only [pack,CoeffRows.work,CoeffRows.pack,RegisterBatch.buildWork]
  ring

open BlockFlow.Impl.Finite.RationalService (width_fits)

-- Sketch: Index words are bounded by the dimension and offsets
-- by the payload volume. The cap also covers the encoded fields.
theorem metric {w v W : ℕ} (hz : ∀ i, Trace.Pair w (z i)) (hi : ∀ i, RatWidth v (inv i))
    (hw : w ≤ W) (hv : v ≤ W) (hn : n ≤ 2 ^ W) (hL : L ≤ 2 ^ W)
    (hm : Buckets.size ms ≤ 2 ^ W) :
    inputMetric (pack ms z inv (2 ^ W)) ≤ 2 ^ (W + 5) := by
  have ha : 2 ^ W ≤ 2 ^ (W + 5) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp := (SegmentSums.payload (memberships ms)).le.trans
    ((count_eq ms).le.trans (hm.trans ha))
  apply WordMetric.metric_le
  · unfold pack CoeffRows.pack
    refine WordMetric.prod (WordMetric.prod (WordMetric.nat ha)
      (WordMetric.prod (WordMetric.nat (Nat.zero_le _))
        (WordMetric.prod (WordMetric.nat (hL.trans ha)) ?_)))
      (WordMetric.prod ?_ (WordMetric.prod (WordMetric.nat (hn.trans ha)) ?_))
    · apply WordMetric.ofFn (hL.trans ha)
      intro i
      exact WordMetric.prod (WordMetric.ratio (width_fits ((hz i).1.mono hw)) ha)
        (WordMetric.prod (WordMetric.ratio (width_fits ((hz i).2.mono hw)) ha)
          (WordMetric.ratio (width_fits ((hi i).mono hv)) ha))
    · exact WordMetric.list hp fun _ hk =>
        WordMetric.nat ((SegmentSums.key_bound hk).le.trans (hL.trans ha))
    · apply WordMetric.ofFn (hn.trans ha)
      intro j
      have hb := (SegmentSums.range_le (memberships ms) j).trans hp
      exact WordMetric.prod (WordMetric.nat ((Nat.le_add_right _ _).trans hb))
        (WordMetric.nat ((Nat.le_add_left _ _).trans hb))
  · rw [code_length, pow_add]
    have := Nat.pow_pos (by decide : 0 < 2) (n := W)
    omega

end BlockFlow.Impl.Fair.PotentialWords
