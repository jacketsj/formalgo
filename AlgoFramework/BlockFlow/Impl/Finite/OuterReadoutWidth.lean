import BlockFlow.Impl.Finite.OuterPointGuard
import BlockFlow.Impl.Finite.OuterLocalWidth

/-! Physical readout width on any solver buffer satisfying the
raw checked numerator cap. Cut quality is immaterial: the number
of actual cut rows bounds each transposed potential list, and all
remaining integer operations have fixed degree. This also bounds
the candidate words before the output guard inspects them. -/

namespace BlockFlow.Impl.Finite.Outer
open Engine Engine.FixedGrid Engine.Library BlockFlow.Impl BlockFlow.Impl.Settings
open BlockFlow.Ipm.Saddle

variable {n m J L K W : ℕ} {V : Type}

/-- Every represented split numerator is one of the two original
primal vector words. -/
-- Sketch: Distinguish the two halves of the finite edge range.
theorem PointData.WordFits.splitNum {p : PointData n m J} (hp : p.WordFits W)
    (e : Fin (m+m)) : NatFits (p.splitNum e) W := by
  unfold PointData.splitNum
  split
  · rename_i he
    exact hp.1 (.inl ⟨e.val,he⟩)
  · rename_i he
    exact hp.1 (.inr (.inl ⟨e.val-m,by omega⟩))

/-- The actual potential at any split vertex has at most one
summand per supplied cut index, even for malformed family rows. -/
-- Sketch: The transposed row is filtered from the complete
-- finite enumeration, so its length is at most L.
theorem potentialPlan_count_bound (rows : Fin L → List (Fin n))
    (q : Fin L → Parts) (M : ℕ) (hM : ∀ k, magnitude (q k) ≤ M) (u : Fin n) :
    magnitude (potentialPlan rows q).value[u.val] ≤ L*M := by
  simp only [potentialPlan,Charged.thenDo_value,Buckets.transposePlan_value,tabulatePlan_value,
    Vector.getElem_ofFn,Buckets.row_transpose]
  have hl : ((List.finRange L).filter (fun k => decide (u∈rows k))).length ≤ L :=
    (List.length_filter_le ..).trans_eq List.length_finRange
  exact (sumSignedPlan_magnitude q _ M (fun k _ => hM k)).trans (Nat.mul_le_mul_right M hl)

/-- Any price quotient numerator is bounded by five base widths,
independently of its boundary or load denominator. -/
-- Sketch: Multiply the two parameter numerators, two copies of
-- the common scale, and the actual signed-coordinate magnitude.
theorem priceIndex_fits_any (S N w : ℕ) (α h : Fraction) (v : Parts)
    (hS : NatFits S W) (hα : α.Fits W) (hh : h.Fits W) (hv : NatFits (magnitude v) W) :
    NatFits (magnitude (priceIndex S N (α*h) v w)) (5*W) := by
  have hnum := (hα.mul hh).num
  have hb := ((hnum.mul hS).mul hS).mul hv
  exact (hb.mono (by omega)).of_le (priceIndex_magnitude S N (α*h) v w)

/-- The candidate price words after one actual sparse update fit
six base widths plus two bits, without cut validity premises. -/
-- Sketch: One cut quotient fits five widths, its transposed sum
-- fits six. The signed capacity difference and old-price
-- addition each need at most one further bit.
theorem priceMovePlan_fits (p : PointData n m J) (x : IpmIn V n m J L K)
    (S N : ℕ) (α h : Fraction) (v : Fin (L+J) → Parts)
    (hp : p.WordFits W) (hL : NatFits L W) (hS : NatFits S W)
    (hα : α.Fits W) (hh : h.Fits W) (hv : ∀ j, NatFits (magnitude (v j)) W) :
    (priceMovePlan p x S N (α*h) v).value.PriceBound (2^(6*W+2)) := by
  let w := (boundariesPlan x p).value
  let q := (coefficientsPlan S N (α*h) w v).value
  let z := (potentialPlan x.cuts (fun k => q[k.val])).value
  have hq (k : Fin L) : NatFits (magnitude q[k.val]) (5*W) := by
    simpa only [q,coefficientsPlan,tabulatePlan_value,Vector.getElem_ofFn,Charged.pay_value] using
      priceIndex_fits_any S N w[k.val] α h (v (l3a_pCut k)) hS hα hh (hv _)
  have hz (u : Fin (n+m)) : NatFits (magnitude z[u.val]) (6*W) := by
    have hb := potentialPlan_count_bound x.cuts (fun k => q[k.val]) (2^(5*W)) hq u
    exact ((hL.mul (show NatFits (2^(5*W)) (5*W) from le_rfl)).mono (by omega)).of_le hb
  intro i
  rcases i with u | (e | j)
  · have ha : NatFits (magnitude p.yBal[u.val]) W := hp.2 (.inl u)
    have hb := ha.add (hz (Fin.castAdd m u))
    have hf := hb.of_le (add_magnitude p.yBal[u.val] z[(Fin.castAdd m u).val])
    have h' := hf.mono (show max W (6*W)+1 ≤ 6*W+2 by omega)
    simpa only [priceMovePlan,Charged.thenDo_value,Charged.pay_value,tabulatePlan_value,
      Vector.getElem_ofFn,PointData.priceNum,Fin.eta,NatFits,z,q,w] using h'
  · let a := p.yCap[e.val]
    let b := z[(Fin.natAdd n e).val]
    have ha : NatFits (magnitude a) W := hp.2 (.inr (.inl e))
    have hs := ((hz (Fin.natAdd n e)).add (hz (Fin.castAdd m (x.head e)))).of_le
      (sub_magnitude b z[(Fin.castAdd m (x.head e)).val])
    have h' := (ha.add hs).of_le (add_magnitude a (FixedGrid.sub b z[(Fin.castAdd m (x.head e)).val]))
    have h'' := h'.mono (show max W (max (6*W) (6*W)+1)+1 ≤ 6*W+2 by omega)
    simpa only [priceMovePlan,Charged.thenDo_value,Charged.pay_value,tabulatePlan_value,
      Vector.getElem_ofFn,PointData.priceNum,Fin.eta,NatFits,a,b,z,q,w] using h''
  · let a := p.yLoad[j.val]
    let b := priceIndex S N (α*h) (v (l3a_pLoad j)) (4*p.load[j.val])
    have ha : NatFits (magnitude a) W := hp.2 (.inr (.inr j))
    have hb := priceIndex_fits_any S N (4*p.load[j.val]) α h (v (l3a_pLoad j)) hS hα hh (hv _)
    have h' := ((ha.add hb).of_le (add_magnitude a b)).mono (show max W (5*W)+1 ≤ 6*W+2 by omega)
    simpa only [priceMovePlan,Charged.thenDo_value,Charged.pay_value,tabulatePlan_value,
      Vector.getElem_ofFn,PointData.priceNum,Fin.eta,NatFits,a,b,z,q,w] using h'

/-- One actual primal move fits three base widths plus one bit. -/
-- Sketch: Each entry is the existing single quotient, whose
-- input products and output share the same word envelope.
theorem primalMovePlan_fits (p : PointData n m J) (N : ℕ) (h : Fraction)
    (r : Fin (m+(m+J)) → Parts)
    (hp : ∀ i, NatFits (p.primalNum i) W) (hN : NatFits N W) (hh : h.Fits W)
    (hr : ∀ i, NatFits (magnitude (r i)) W) :
    ∀ i, NatFits ((p.primalMovePlan N h r).value.primalNum i) (3*W+1) := by
  intro i
  rcases i with e | (e | j)
  · simp only [PointData.primalMovePlan,Charged.thenDo_value,tabulatePlan_value,Charged.pay_value,
      PointData.primalNum,Vector.getElem_ofFn,Fin.eta]
    exact (primalIndex_width hN (hp (.inl e)) hh (hr _)).2.2.2.2.2
  · simp only [PointData.primalMovePlan,Charged.thenDo_value,tabulatePlan_value,Charged.pay_value,
      PointData.primalNum,Vector.getElem_ofFn,Fin.eta]
    exact (primalIndex_width hN (hp (.inr (.inl e))) hh (hr _)).2.2.2.2.2
  · simp only [PointData.primalMovePlan,Charged.thenDo_value,tabulatePlan_value,Charged.pay_value,
      PointData.primalNum,Vector.getElem_ofFn,Fin.eta]
    exact (primalIndex_width hN (hp (.inr (.inr j))) hh (hr _)).2.2.2.2.2

/-- The full actual integer point update has bounded candidate
words before any output check. -/
-- Sketch: The first pass preserves primals and the second
-- preserves prices, so combine the two independent widths.
theorem updatePlan_fits (p : PointData n m J) (x : IpmIn V n m J L K)
    (S N : ℕ) (α h : Fraction) (r : Fin (m+(m+J)) → Parts) (v : Fin (L+J) → Parts)
    (hp : p.WordFits W) (hL : NatFits L W) (hS : NatFits S W)
    (hN : NatFits N W) (hα : α.Fits W) (hh : h.Fits W)
    (hr : ∀ i, NatFits (magnitude (r i)) W) (hv : ∀ j, NatFits (magnitude (v j)) W) :
    (updatePlan p x S N α h r v).value.WordFits (6*W+2) := by
  let q := (priceMovePlan p x S N (α*h) v).value
  have hpr (i : Fin m ⊕ Fin m ⊕ Fin J) : NatFits (q.primalNum i) W := by
    rw [priceMovePlan_primal]
    exact hp.1 i
  refine ⟨fun i => ?_,fun i => ?_⟩
  · change NatFits ((q.primalMovePlan N h r).value.primalNum i) (6*W+2)
    exact (primalMovePlan_fits q N h r hpr hN hh hr i).mono (by omega)
  · change magnitude ((q.primalMovePlan N h r).value.priceNum i) ≤ _
    rw [PointData.primalMovePlan_prices]
    exact priceMovePlan_fits p x S N α h v hp hL hS hα hh hv i

/-- All cut and load quotient intermediates fit ten base widths
plus ten bits, even when a boundary sum is zero. The wider
denominator width includes the complete finite boundary sum. -/
-- Sketch: The boundary accumulates at most twice m primal
-- words, while 4 times a load numerator needs two extra bits.
-- Apply the existing scalar quotient intermediate-width theorem.
theorem priceMove_intermediates (p : PointData n m J) (x : IpmIn V n m J L K)
    (S N : ℕ) (α h : Fraction) (v : Parts)
    (hp : p.WordFits W) (hm : NatFits (m+m) W)
    (hS : NatFits S W) (hN : NatFits N W) (hα : α.Fits W) (hh : h.Fits W)
    (hv : NatFits (magnitude v) W)
    (w : ℕ) (hw : (∃ k : Fin L, w=(boundariesPlan x p).value[k.val]) ∨
      ∃ j : Fin J, w=4*p.load[j.val]) :
    NatFits ((α*h).num*S) (10*W+10) ∧
    NatFits (magnitude (scale ((α*h).num*S) v)) (10*W+10) ∧
    NatFits (magnitude (scale S (FixedGrid.normalize (scale ((α*h).num*S) v)))) (10*W+10) ∧
    NatFits ((α*h).den*N*w) (10*W+10) ∧
    NatFits (magnitude (priceIndex S N (α*h) v w)) (10*W+10) := by
  have hwide : W ≤ 2*W+2 := by omega
  have hw' : NatFits w (2*W+2) := by
    rcases hw with ⟨k,rfl⟩ | ⟨j,rfl⟩
    · exact (boundariesPlan_width p x hm hp.splitNum k).mono (by omega)
    · exact ((show NatFits 4 2 from by unfold NatFits; decide).mul (hp.1 (.inr (.inr j)))).mono (by omega)
  have hq := priceIndex_width (hS.mono hwide) (hN.mono hwide) hw'
    ((hα.mul hh).mono (by omega)) (hv.mono hwide)
  simpa only [show 5*(2*W+2)=10*W+10 by omega] using hq

end BlockFlow.Impl.Finite.Outer
