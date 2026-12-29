import BlockFlow.Impl.Finite.OuterUpdate
import Engine.FixedGridBounds

/-! Explicit word envelopes for the persistent outer point. The
price increment depends only on the public solver coordinates
and parameter words. In particular price magnitude grows by
addition per refinement and by exact doubling at stage boundaries. -/

namespace BlockFlow.Impl.Finite.Outer

open Engine Engine.FixedGrid Engine.Library BlockFlow.Impl BlockFlow.Impl.Settings
open BlockFlow.Gen Finset

/-- Magnitude envelope for the two signed quotient numerators.
The denominator reduction only decreases this bound. -/
-- Sketch: Form and scale the numerator twice, normalize, and
-- use that the final truncation cannot increase magnitude.
theorem priceIndex_magnitude (S N : ℕ) (ah : Fraction) (v : Parts) (w : ℕ) :
    magnitude (priceIndex S N ah v w)  ≤  ah.num*S*S*magnitude v := by
  unfold priceIndex ofRatio
  apply (trunc_magnitude ..).trans
  rw [scale_magnitude]
  have hn := Nat.mul_le_mul_left S (normalize_magnitude (scale (ah.num*S) v))
  rw [scale_magnitude] at hn
  exact hn.trans_eq (by ring)

/-- Exact integer summation incurs additive numerator growth. -/
-- Sketch: Each signed addition obeys the numerator triangle bound.
theorem sumSignedPlan_magnitude {A : Type} (q : A → Parts) (xs : List A) (M : ℕ)
    (h : ∀ a ∈ xs, magnitude (q a) ≤ M) :
    magnitude (sumSignedPlan q xs).value  ≤  xs.length*M := by
  induction xs with
  | nil => simp [sumSignedPlan,Charged.free,magnitude]
  | cons a xs ih =>
    have ha := h a (by simp)
    have hx := ih (fun a ha => h a (by simp [ha]))
    simp only [sumSignedPlan,Charged.thenDo_value,Charged.pay_value,List.length_cons,Nat.succ_mul]
    exact (add_magnitude ..).trans (by omega)

/-- The exact integer potential magnitude is bounded by the
maximum coefficient magnitude times local cut overlap. -/
-- Sketch: The actual transposed row is the filtered enumeration
-- of containing cut indices, whose length is bounded by overlap.
theorem potentialPlan_magnitude {n D : ℕ} (cuts : List (Finset (Fin n)))
    (rows : Fin cuts.length → List (Fin n)) (hc : ∀ k, (rows k).toFinset=cuts.get k)
    (ho : CutCoords.Overlap cuts D) (q : Fin cuts.length → Parts) (M : ℕ)
    (hM : ∀ k, magnitude (q k) ≤ M) (u : Fin n) :
    magnitude (potentialPlan rows q).value[u.val]  ≤  D*M := by
  simp only [potentialPlan,Charged.thenDo_value,Buckets.transposePlan_value,tabulatePlan_value,
    Vector.getElem_ofFn,Buckets.row_transpose]
  have hl : ((List.finRange cuts.length).filter (fun k => decide (u ∈ rows k))).length  ≤  D := by
    rw [←List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    have he : ((List.finRange cuts.length).filter (fun k => decide (u ∈ rows k))).toFinset =
        univ.filter (fun k => u ∈ cuts.get k) := by
      ext k
      simp only [List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,
        mem_filter,mem_univ]
      rw [←hc k,List.mem_toFinset]
    rw [he]
    exact ho u
  exact (sumSignedPlan_magnitude q _ M (fun k _ => hM k)).trans (Nat.mul_le_mul_right M hl)

/-- Persistent prices are bounded by a common unsigned numerator cap. -/
def PointData.PriceBound {n m J : ℕ} (p : PointData n m J) (Y : ℕ) : Prop :=
  ∀ i, magnitude (p.priceNum i) ≤ Y

/-- Every finite refinement price pass adds at most one uniform
public increment to the previous numerator bound. This estimate
holds even if the solver output later fails its numerical check. -/
-- Sketch: Bound the cut quotient, aggregate by overlap, then pay
-- at most two potential increments for each capacity price and
-- one separate quotient for each load price.
theorem priceMovePlan_magnitude {V : Type} {I : BlockInstance}
    (p : PointData I.n I.m I.J) (cuts : List (Finset (Fin (I.n+I.m))))
    (x : IpmIn V I.n I.m I.J cuts.length I.K)
    (hc : ∀ k : Fin cuts.length, (x.cuts k).toFinset=cuts.get k)
    {D Y M : ℕ} (ho : CutCoords.Overlap cuts D) (hy : p.PriceBound Y)
    (S N : ℕ) (ah : Fraction) (v : Fin (cuts.length+I.J) → Parts)
    (hv : ∀ j, magnitude (v j) ≤ M) :
    (priceMovePlan p x S N ah v).value.PriceBound (Y+(2*D+1)*(ah.num*S*S*M)) := by
  let T := ah.num*S*S*M
  let w := (boundariesPlan x p).value
  let q := (coefficientsPlan S N ah w v).value
  let z := (potentialPlan x.cuts (fun k => q[k.val])).value
  have hq (k : Fin cuts.length) : magnitude q[k.val] ≤ T := by
    simpa only [q,coefficientsPlan,tabulatePlan_value,Vector.getElem_ofFn,Charged.pay_value,T] using
      (priceIndex_magnitude S N ah (v (l3a_pCut k)) w[k.val]).trans
      (Nat.mul_le_mul_left _ (hv _))
  have hz (u : Fin (I.n+I.m)) : magnitude z[u.val] ≤ D*T :=
    potentialPlan_magnitude cuts x.cuts hc ho (fun k => q[k.val]) T hq u
  intro i
  rcases i with u | (e | j)
  · let a := p.yBal[u.val]
    let b := z[(Fin.castAdd I.m u).val]
    have h : magnitude (FixedGrid.add a b) ≤ Y+D*T := (add_magnitude ..).trans
      (Nat.add_le_add (hy (.inl u)) (hz _))
    have hb : Y+D*T ≤ Y+(2*D+1)*T := Nat.add_le_add_left (Nat.mul_le_mul_right T (by omega)) Y
    simpa only [priceMovePlan,Charged.thenDo_value,Charged.pay_value,tabulatePlan_value,
      Vector.getElem_ofFn,PointData.priceNum,a,b,z,q,w,T] using h.trans hb
  · let a := p.yCap[e.val]
    let b := z[(Fin.natAdd I.n e).val]
    let c := z[(Fin.castAdd I.m (x.head e)).val]
    have hh := (sub_magnitude b c).trans (Nat.add_le_add (hz _) (hz _))
    have h := (add_magnitude a (FixedGrid.sub b c)).trans (Nat.add_le_add (hy (.inr (.inl e))) hh)
    have hb : Y+(D*T+D*T) ≤ Y+(2*D+1)*T := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
      omega
    simpa only [priceMovePlan,Charged.thenDo_value,Charged.pay_value,tabulatePlan_value,
      Vector.getElem_ofFn,PointData.priceNum,a,b,c,z,q,w,T] using h.trans hb
  · let a := p.yLoad[j.val]
    let b := priceIndex S N ah (v (l3a_pLoad j)) (4*p.load[j.val])
    have hh : magnitude b ≤ T := (priceIndex_magnitude ..).trans (Nat.mul_le_mul_left _ (hv _))
    have h := (add_magnitude a b).trans (Nat.add_le_add (hy (.inr (.inr j))) hh)
    have hb : Y+T ≤ Y+(2*D+1)*T := by rw [Nat.add_mul,Nat.one_mul]; omega
    simpa only [priceMovePlan,Charged.thenDo_value,Charged.pay_value,tabulatePlan_value,
      Vector.getElem_ofFn,PointData.priceNum,a,b,T] using h.trans hb

/-- Exact price doubling multiplies the bound by exactly two. -/
-- Sketch: Scale each signed pair and use magnitude homogeneity.
theorem doublePrices_bound {n m J Y : ℕ} (p : PointData n m J) (hy : p.PriceBound Y) :
    p.doublePricesPlan.value.PriceBound (2*Y) := by
  intro i
  rcases i with w | (e | j) <;>
    simp only [PointData.doublePricesPlan,Charged.thenDo_value,tabulatePlan_value,Charged.pay_value,
      PointData.priceNum,Vector.getElem_ofFn,scale_magnitude] <;>
    apply Nat.mul_le_mul_left
  · exact hy (.inl w)
  · exact hy (.inr (.inl e))
  · exact hy (.inr (.inr j))

/-- The full outer update has the same persistent price bound,
independent of the primal coordinates written afterwards. -/
-- Sketch: The primal pass retains each signed price word exactly.
theorem updatePlan_magnitude {V : Type} {I : BlockInstance}
    (p : PointData I.n I.m I.J) (cuts : List (Finset (Fin (I.n+I.m))))
    (x : IpmIn V I.n I.m I.J cuts.length I.K)
    (hc : ∀ k : Fin cuts.length, (x.cuts k).toFinset=cuts.get k)
    {D Y M : ℕ} (ho : CutCoords.Overlap cuts D) (hy : p.PriceBound Y)
    (S N : ℕ) (α h : Fraction) (r : Fin (I.m+(I.m+I.J)) → Parts)
    (v : Fin (cuts.length+I.J) → Parts) (hv : ∀ j, magnitude (v j) ≤ M) :
    (updatePlan p x S N α h r v).value.PriceBound (Y+(2*D+1)*((α*h).num*S*S*M)) := by
  intro i
  unfold updatePlan
  rw [Charged.thenDo_value,PointData.primalMovePlan_prices]
  exact priceMovePlan_magnitude p cuts x hc ho hy S N (α*h) v hv i

end BlockFlow.Impl.Finite.Outer
