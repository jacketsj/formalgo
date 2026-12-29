import BlockFlow.Rbcd.Scalar.GridSampler.Encoding
import BlockFlow.Rbcd.Scalar.GridColumn
import Engine.FixedGridLeaves

/-! Exact correspondence between squared-grid leaf numerators and the
rounded two-level selection law. The definitions give the reference
value of the cache and each fixed column total; the dynamic machine
stores these totals, rather than recomputing the column each draw. -/

namespace BlockFlow.Rbcd.ScalarData
open BlockFlow BlockFlow.Impl BlockFlow.Rbcd.SaddleSystem Finset
open Engine.FixedGrid Engine.FixedGrid.Price

variable {S : SaddleSystem} {d : SysData ℝ S.N S.p S.q}

noncomputable def finiteColumnRows (S : SaddleSystem) (n : Nat) (r : Fin S.N → Parts)
    (j : Fin S.p) : List Dot.Row :=
  List.ofFn fun c => (truncateReal n (S.M c j),r c,r c)

noncomputable def finiteColumnCache (S : SaddleSystem) (n : Nat) (r : Fin S.N → Parts)
    (j : Fin S.p) : Dot.Totals := Dot.totals n (finiteColumnRows S n r j)

noncomputable def finiteColumnTotal (S : SaddleSystem) (n : Nat) (j : Fin S.p) : Nat :=
  ∑ c, magnitude (truncateReal n (S.M c j))

noncomputable def finitePriceHeader (S : SaddleSystem) (n : Nat) (v : Fin S.p → Parts) (j : Fin S.p) :
    Header := (n,v j,truncateReal n (S.g j),(0,0))

noncomputable def finiteLeafWeights (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (n : Nat) (r : Fin S.N → Parts) (v : Fin S.p → Parts) : Fin (S.p + S.q + S.p) → Nat :=
  Fin.addCases
    (Fin.addCases (fun j => rateRaw (finitePriceHeader S n v j) (finiteColumnCache S n r j))
      (fun i => blockLeaf n (r (d.coord i)) (truncateReal n (S.F 0 (d.coord i)))))
    (fun j => columnLeaf n (v j) (finiteColumnTotal S n j))

/-- The rounded system has the same singleton block map. -/
private theorem rounded_block_sums (hd : d.Rep S) {n : Nat} (hn : 0 < n)
    (r : Fin S.N → ℝ) (i : Fin S.q) (j : Fin S.p) :
    (SamplingMagnitudes.ofGrid S n hn).system.mBlock i j =
      |value n (truncateReal n (S.M (d.coord i) j))| ∧
    (SamplingMagnitudes.ofGrid S n hn).system.bCoef r i = 1 + |r (d.coord i)| := by
  change (∑ c with S.blk c=i, abs (abs (value n (truncateReal n (S.M c j))))) = _ ∧
    ((univ.filter fun c => S.blk c=i).card : ℝ) + (∑ c with S.blk c=i, |r c|) = _
  rw [rep_blk_filter_eq_singleton S d hd i,sum_singleton,sum_singleton,card_singleton]
  simp

theorem finiteColumn_weight (hd : d.Rep S) {n : Nat} (hn : 0 < n) (r : Fin S.N → Parts)
    (j : Fin S.p) : Dot.weightValue n (finiteColumnCache S n r j) =
      ∑ i, (SamplingMagnitudes.ofGrid S n hn).system.mBlock i j *
        (SamplingMagnitudes.ofGrid S n hn).system.bCoef (fun c => value n (r c)) i := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold Dot.weightValue finiteColumnCache
  rw [Dot.weight_real hn]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hn0)]
  unfold finiteColumnRows
  rw [List.map_ofFn,List.sum_ofFn]
  let e : Fin S.q ≃ Fin S.N := ⟨d.coord,S.blk,hd.1,hd.2.1⟩
  rw [← Equiv.sum_comp e]
  apply sum_congr rfl
  intro i _
  have h := rounded_block_sums hd hn (fun c => value n (r c)) i j
  rw [h.1,h.2]
  rfl

theorem finiteColumn_total (hd : d.Rep S) {n : Nat} (hn : 0 < n) (j : Fin S.p) :
    (finiteColumnTotal S n j : ℝ)/(n : ℝ) = (SamplingMagnitudes.ofGrid S n hn).system.colTotal j := by
  unfold finiteColumnTotal colTotal
  push_cast
  rw [sum_div]
  let e : Fin S.q ≃ Fin S.N := ⟨d.coord,S.blk,hd.1,hd.2.1⟩
  rw [← Equiv.sum_comp e]
  apply sum_congr rfl
  intro i _
  rw [(rounded_block_sums hd hn (0 : Fin S.N → ℝ) i j).1]
  rw [magnitude_eq_abs _ (truncateReal_canonical _ _)]
  unfold value
  rw [abs_div,abs_of_nonneg (show (0 : ℝ) ≤ n from Nat.cast_nonneg _)]
  rfl

/-- Each of the three finite leaf types is exactly the corresponding
rounded law weight on the same common squared grid. -/
theorem finiteLeafWeights_value (hd : d.Rep S) {n : Nat} (hn : 0 < n)
    (r : Fin S.N → Parts) (v : Fin S.p → Parts) (k : Fin (S.p+S.q+S.p)) :
    leafValue n (finiteLeafWeights S d n r v k) =
      (SamplingMagnitudes.ofGrid S n hn).system.leafWeight (fun c => value n (r c))
        (fun j => value n (v j)) k := by
  let A := (SamplingMagnitudes.ofGrid S n hn).system
  let r' := fun c => value n (r c)
  let v' := fun j => value n (v j)
  refine Fin.addCases (motive := fun k => leafValue n (finiteLeafWeights S d n r v k) =
    A.leafWeight r' v' k) ?_ ?_ k
  · intro l
    refine Fin.addCases (motive := fun l => leafValue n (finiteLeafWeights S d n r v (Fin.castAdd S.p l)) =
      A.leafWeight r' v' (Fin.castAdd S.p l)) ?_ ?_ l
    · intro j
      change leafValue n (finiteLeafWeights S d n r v (Fin.castAdd S.p (Fin.castAdd S.q j))) =
        A.leafWeight r' v' (Fin.castAdd A.p (Fin.castAdd A.q j))
      simp only [finiteLeafWeights,leafWeight,Fin.addCases_left]
      change leafValue n (rateRaw (finitePriceHeader S n v j) (finiteColumnCache S n r j)) = _
      rw [show leafValue n (rateRaw (finitePriceHeader S n v j) (finiteColumnCache S n r j)) =
        rateValue (finitePriceHeader S n v j) (finiteColumnCache S n r j) from priceLeaf_value _ _ hn]
      unfold rateValue priceRate finitePriceHeader
      change 200 * (1 + |v' j| + |value n (truncateReal n (S.g j))| +
        Dot.weightValue n (finiteColumnCache S n r j)) = _
      rw [finiteColumn_weight hd hn]
      change _ = 200 * (1 + |v' j| + abs (abs (value n (truncateReal n (S.g j)))) + _)
      rw [abs_abs]
    · intro i
      change leafValue n (finiteLeafWeights S d n r v (Fin.castAdd S.p (Fin.natAdd S.p i))) =
        A.leafWeight r' v' (Fin.castAdd A.p (Fin.natAdd A.p i))
      simp only [finiteLeafWeights,leafWeight,Fin.addCases_left,Fin.addCases_right]
      rw [blockLeaf_value hn]
      change 200 * (1+|r' (d.coord i)|+|value n (truncateReal n (S.F 0 (d.coord i)))|) =
        200 * (A.bCoef r' i + ∑ c with S.blk c=i, abs (abs (value n (truncateReal n (S.F 0 c)))))
      rw [rep_blk_filter_eq_singleton S d hd i,sum_singleton,abs_abs]
      have hb : A.bCoef r' i = 1+|r' (d.coord i)| := by
        change ((univ.filter fun c => S.blk c=i).card : ℝ) + (∑ c with S.blk c=i, |r' c|) = _
        rw [rep_blk_filter_eq_singleton S d hd i, card_singleton,sum_singleton,Nat.cast_one]
      rw [hb]
  · intro j
    change leafValue n (finiteLeafWeights S d n r v (Fin.natAdd (S.p + S.q) j)) =
      A.leafWeight r' v' (Fin.natAdd (A.p + A.q) j)
    simp only [finiteLeafWeights,leafWeight,Fin.addCases_right]
    rw [columnLeaf_value hn,finiteColumn_total hd hn]
    rfl

end BlockFlow.Rbcd.ScalarData
