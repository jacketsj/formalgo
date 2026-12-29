import BlockFlow.Rbcd.Scalar.GridSampler.Leaves
import BlockFlow.Gen.SparseNaturalSampler

/-! Instantiate the checked integer tree query at the actual dynamic
leaf weights and at each compact static column. Both calls realize the
rounded two-level sampler used in the finite trial law. Static column
entries may truncate to zero without changing the order or requiring
new storage. -/

namespace BlockFlow.Rbcd.ScalarData
open BlockFlow BlockFlow.Impl BlockFlow.Gen.NaturalSampler BlockFlow.Rbcd.SaddleSystem
open Engine.FixedGrid Engine.FixedGrid.Price Engine.NaturalMassTree Finset

variable {S : SaddleSystem} {d : SysData ℝ S.N S.p S.q}

/-- Decode the query's selected index if it is inside the unpadded
option array. -/
def treePick (n : Nat) (x : Engine.NaturalMassTree.Input) : Option (Fin n) :=
  if h : select x < n then some ⟨select x,h⟩ else none

/-- A top-tree query realizes the first draw at the actual exact
squared-grid leaf numerators. -/
theorem finiteTopPick_eq (hd : d.Rep S) {n : Nat} (hn : 0 < n) {B D h N : Nat} [NeZero D]
    (hB : 0 < B) (t : List Nat) (hN : N = 2^h) (hsize : 2*N ≤ t.length)
    (hN' : S.p+S.q+S.p ≤ N) (r : Fin S.N → Parts) (v : Fin S.p → Parts)
    (hv : Valid t (padded (finiteLeafWeights S d n r v)) h 1 0) (x : Fin D) :
    treePick (S.p+S.q+S.p) (h,N,t,B,D,x.val) =
      Gen.Selection.select D ((B : ℝ)/(n : ℝ)^2)
        ((SamplingMagnitudes.ofGrid S n hn).system.leafWeight (fun c => value n (r c))
          (fun j => value n (v j))) x := by
  have hnr : (0 : ℝ)<n := by exact_mod_cast hn
  have h := select_eq_threshold hB t (finiteLeafWeights S d n r v) hN hN' hsize hv
    (σ := (n : ℝ)^2) (by positivity) x
  have hw : (fun k => (finiteLeafWeights S d n r v k : ℝ)/(n : ℝ)^2) =
      (SamplingMagnitudes.ofGrid S n hn).system.leafWeight (fun c => value n (r c)) (fun j => value n (v j)) := by
    funext k
    exact finiteLeafWeights_value hd hn r v k
  unfold treePick
  rw [← hw]
  exact h

/-- The actual ordered compact column support uses the same signed
truncation as the arithmetic records. Its tree weights are the
absolute original-grid numerators. -/
noncomputable def finiteColumnWeights (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (n : Nat) (j : Fin S.p) (l : Fin (d.colLen j)) : Nat :=
  magnitude (truncateReal n (S.M (d.coord (d.colBlk j l)) j))

private theorem finiteColumnWeights_value (hd : d.Rep S) {n : Nat} (hn : 0<n)
    (j : Fin S.p) (l : Fin (d.colLen j)) :
    (finiteColumnWeights S d n j l : ℝ)/(n : ℝ) =
      (SamplingMagnitudes.ofGrid S n hn).system.mBlock (d.colBlk j l) j := by
  unfold finiteColumnWeights
  rw [magnitude_eq_abs _ (truncateReal_canonical _ _)]
  change _ = ∑ c with S.blk c=d.colBlk j l, abs (abs (value n (truncateReal n (S.M c j))))
  rw [rep_blk_filter_eq_singleton S d hd,sum_singleton,abs_abs]
  unfold value
  rw [abs_div,abs_of_nonneg (show (0 : ℝ)≤n from Nat.cast_nonneg _)]

/-- An integer query on the compact column selects exactly the original
rounded block index. The empty or zero-mass column is handled by the
outer idle branch; the positive-column branch uses the original
coefficient-sum denominator. -/
theorem finiteColumnPick_eq (hd : d.Rep S) {n : Nat} (hn : 0<n) {D h N : Nat} [NeZero D]
    (j : Fin S.p) (hcol : 0<finiteColumnTotal S n j) (t : List Nat)
    (hN : N=2^h) (hsize : 2*N≤t.length) (hN' : d.colLen j≤N)
    (hv : Valid t (padded (finiteColumnWeights S d n j)) h 1 0) (x : Fin D) :
    (treePick (d.colLen j) (h,N,t,finiteColumnTotal S n j,D,x.val)).map (d.colBlk j) =
      Gen.Selection.select D ((SamplingMagnitudes.ofGrid S n hn).system.colTotal j)
        (fun i => (SamplingMagnitudes.ofGrid S n hn).system.mBlock i j) x := by
  let mag := SamplingMagnitudes.ofGrid S n hn
  let f := d.colBlk j
  let w := fun i => mag.system.mBlock i j
  have hnr : (0 : ℝ)<n := by exact_mod_cast hn
  have hc : 0 < mag.system.colTotal j := by
    rw [← finiteColumn_total hd hn]
    exact div_pos (by exact_mod_cast hcol) hnr
  have h := select_eq_threshold hcol t (finiteColumnWeights S d n j) hN hN' hsize hv
    (σ := (n : ℝ)) hnr x
  have hw : (fun l => (finiteColumnWeights S d n j l : ℝ)/(n : ℝ)) = w ∘ f := by
    funext l
    exact finiteColumnWeights_value hd hn j l
  have hzero : ∀ i, (∀ l, f l ≠ i) → w i = 0 := by
    intro i hz
    have h0 : S.mBlock i j = 0 := by
      by_contra hne
      obtain ⟨l,hl⟩ := (hd.2.2.2.2.2.2.1 j i).mp hne
      exact hz l hl
    exact le_antisymm ((mag.mBlock_le i j).trans_eq h0) (by unfold w; exact mBlock_nonneg_gen _ _ _)
  have hmono : StrictMono f := hd.2.2.2.2.2.2.2.2.2.2.2.2 j
  unfold treePick
  rw [h,hw,finiteColumn_total hd hn]
  exact select_compressed hc (fun i => mBlock_nonneg_gen _ _ _) hmono hzero x

end BlockFlow.Rbcd.ScalarData
