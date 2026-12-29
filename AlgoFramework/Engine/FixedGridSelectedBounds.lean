import Engine.FixedGridLiveArithmetic
import Engine.FixedGridSelectedMetric

/-!
# An uncapped selected-step envelope

Bound the immutable coefficient/offset words and the number of
stored sparse entries. A whole selected call changes its live
cache cap additively by one local dot replacement bound; its norm
gains at most one primal and every emitted price magnitude; its
heap gains at most one block leaf and two leaves per emitted column.
-/

namespace Engine.FixedGrid.Storage

structure StaticWithin (C : Nat) (s : Static) : Prop where
  entries : s.2.1.length ≤ C
  coeff : ∀ i, magnitude (Storage.read s.2.1 i).2 ≤ C
  column : ∀ j, magnitude (Storage.read s.2.2 j).1 ≤ C ∧ (Storage.read s.2.2 j).2 ≤ C
  block : ∀ i, magnitude (blockAt s i).2.2.2.1 ≤ C

private theorem gathered_bounds {x : SelectedInput} {C P A L H : Nat}
    (hs : StaticWithin C x.1) (hd : LiveWithin P A L H x.2.2.2.1)
    {r : Updates.Row} (hr : r ∈ (gather (blockRequest x)).1) :
    magnitude r.2.1 ≤ C ∧ magnitude r.2.2.2.1 ≤ C ∧ r.2.2.2.2.1 ≤ C ∧
      magnitude r.2.2.2.2.2.1 ≤ A ∧ r.2.2.2.2.2.2 ≤ A := by
  change r ∈ (List.range (rowCount x.1 (selectedBlock x))).map (gatherRow (blockRequest x)) at hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  let e := Storage.read x.1.2.1 ((blockAt x.1 (selectedBlock x)).2.1+i)
  have hc := hs.coeff ((blockAt x.1 (selectedBlock x)).2.1+i)
  have hz := hs.column e.1
  have hcache := hd.readCache e.1
  exact ⟨hc,hz.1,hz.2,hcache.1,hcache.2⟩

/-- Every simultaneously computed block output has a bounded cache
and both sampler leaves, before it is scattered into shared storage. -/
theorem selectedColumnOutputs_bound {x : SelectedInput} {C P A L H : Nat}
    (hs : StaticWithin C x.1) (hd : LiveWithin P A L H x.2.2.2.1)
    (hn : x.2.1.1 ≤ C) (hp : priceNumeratorBound x.2.1 ≤ P)
    (hr : responseNumeratorBound x.2.1 ≤ P) :
    ∀ u ∈ (selectedBlockOutput x).2.1,
      magnitude u.2.1 ≤ P ∧ magnitude u.2.2.1.1 ≤ A+cacheAllowance C P ∧
        u.2.2.1.2 ≤ A+cacheAllowance C P ∧
        u.2.2.2.1 ≤ leafAllowance C P (A+cacheAllowance C P) ∧
        u.2.2.2.2 ≤ leafAllowance C P (A+cacheAllowance C P) := by
  intro u hu
  have hp' := selectedColumnPrices_le hd.coordinates hp u hu
  let input := gather (blockRequest x)
  let root := BlockTransition.solveRate (BlockTransition.solverInput input)
  let header := BlockTransition.updateHeader input.2 root
  change u ∈ input.1.map (Updates.blockRow header) at hu
  obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hu
  have hstatic := gathered_bounds hs hd hr'
  have hold : magnitude header.2.2.2.1 ≤ P := hd.coordinates.readPrimal _
  have hnew : magnitude header.2.2.2.2.1 ≤ P := (selectedRoot_le x).trans hr
  have hc := Dot.replaceTotals_bound (S := header.1) (C := C) (P := P) (A := A)
    (z := r.2.2.2.2.2) (m := r.2.1) (r := header.2.2.2.1) (t := header.2.2.2.2.1)
    hn hstatic.1 hold hnew ⟨hstatic.2.2.2.1,hstatic.2.2.2.2⟩
  change magnitude (Updates.newCache header r).1 ≤ A+cacheAllowance C P ∧
    (Updates.newCache header r).2 ≤ A+cacheAllowance C P at hc
  have hv : magnitude (Price.correctPrice (Updates.correctionInput header r)) ≤ P := hp'
  have hleaf := Updates.columnUpdate_leaf_bound (j := r.1) (S := header.1)
    (v := Price.correctPrice (Updates.correctionInput header r)) (g := r.2.2.2.1)
    (col := r.2.2.2.2.1) (z := Updates.newCache header r)
    hn hv hstatic.2.1 hstatic.2.2.1 hc.2
  exact ⟨hp',hc.1,hc.2,hleaf.1,hleaf.2⟩

theorem selectedBlockLeaf_bound {x : SelectedInput} {C P : Nat}
    (hs : StaticWithin C x.1) (hn : x.2.1.1 ≤ C)
    (hr : responseNumeratorBound x.2.1 ≤ P) (A : Nat) :
    (selectedBlockOutput x).2.2 ≤ leafAllowance C P A :=
  Price.blockLeaf_bound hn ((selectedRoot_le x).trans hr) (hs.block (selectedBlock x)) A

theorem selectedPriceOutput_bound {x : SelectedInput} {C P A L H : Nat}
    (hs : StaticWithin C x.1) (hd : LiveWithin P A L H x.2.2.2.1)
    (hn : x.2.1.1 ≤ C) (hp : priceNumeratorBound x.2.1 ≤ P) :
    let u := selectedPriceOutput x
    magnitude u.2.1 ≤ P ∧ magnitude u.2.2.1.1 ≤ A ∧ u.2.2.1.2 ≤ A ∧
      u.2.2.2.1 ≤ leafAllowance C P A ∧ u.2.2.2.2 ≤ leafAllowance C P A := by
  have hv := selectedPrice_le hd.coordinates hp
  have hc := hd.readCache x.2.2.2.2
  have hcol := hs.column x.2.2.2.2
  have hw := Updates.columnUpdate_leaf_bound (j := x.2.2.2.2) (S := x.2.1.1)
    (v := (selectedPriceOutput x).2.1)
    (g := (Storage.read x.1.2.2 x.2.2.2.2).1)
    (col := (Storage.read x.1.2.2 x.2.2.2.2).2)
    (z := (Storage.read x.2.2.2.1.1.2.1 x.2.2.2.2).2)
    hn hv hcol.1 hcol.2 hc.2
  exact ⟨hv,hc.1,hc.2,hw.1,hw.2⟩

/-- One uncapped transition has affine cache and norm growth, with
an additional heap increment affine in the incoming cache bound. -/
theorem selectedStep_live {x : SelectedInput} {C P A L H : Nat}
    (hs : StaticWithin C x.1) (hd : LiveWithin P A L H x.2.2.2.1)
    (hn : x.2.1.1 ≤ C) (hp : priceNumeratorBound x.2.1 ≤ P)
    (hr : responseNumeratorBound x.2.1 ≤ P) :
    LiveWithin P (A+cacheAllowance C P) (L+(C+1)*P)
      (H+2*(C+1)*leafAllowance C P (A+cacheAllowance C P)) (selectedStep x) := by
  let A' := A+cacheAllowance C P
  let W := leafAllowance C P A'
  have hA : A ≤ A' := Nat.le_add_right _ _
  have hd' := hd.widen le_rfl hA le_rfl le_rfl
  by_cases hsel : x.2.2.2.2 < x.2.2.1.1
  · rw [selectedStep,if_pos hsel]
    have hu := selectedPriceOutput_bound hs hd' hn hp
    have hl := hd'.applyPrice x.2.2.1 hu.1 ⟨hu.2.1,hu.2.2.1⟩ hu.2.2.2
    have hL : L+P ≤ L+(C+1)*P := by rw [Nat.add_mul]; omega
    have hH : H+2*W ≤ H+2*(C+1)*W :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    exact hl.widen le_rfl le_rfl hL hH
  · rw [selectedStep,if_neg hsel]
    split
    · have hroot := (selectedRoot_le x).trans hr
      have hleaf := selectedBlockLeaf_bound hs hn hr A'
      have hout := selectedColumnOutputs_bound hs hd hn hp hr
      have hl := LiveWithin.applyBlock (x := blockWriteInput x) hd' hroot hleaf hout
      have hm : (selectedBlockOutput x).2.1.length ≤ C := by
        rw [blockOutput_length]
        exact (rowCount_le_length x.1 _).trans hs.entries
      have hL := Nat.add_le_add_left (Nat.mul_le_mul_right P (Nat.add_le_add_right hm 1)) L
      have hH := Nat.add_le_add_left (Nat.mul_le_mul_right W
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm) 1)) H
      have hH' : H+(2*C+1)*W ≤ H+2*(C+1)*W :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      exact hl.widen le_rfl le_rfl hL (hH.trans hH')
    · exact hd'.widen le_rfl le_rfl (Nat.le_add_right _ _) (Nat.le_add_right _ _)

end Engine.FixedGrid.Storage
