import BlockFlow.Impl.Finite.OuterPotential

/-! Finite price update on a sparse cut representation. Compute one
signed quotient per cut and load coefficient. The split potentials,
capacity-price differences, and additions to persistent prices are
all exact integer arithmetic on the common outer grid. -/

namespace BlockFlow.Impl.Finite.Outer

open Engine Engine.FixedGrid Engine.GridBracket Engine.Library
open BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep
open BlockFlow.Gen Finset

variable {V : Type} {n m J L K : ℕ}

/-- Round each cut coefficient once using the actual integer boundary sum. -/
def coefficientsPlan (S N : ℕ) (ah : Fraction) (w : Vector ℕ L)
    (v : Fin (L+J) → Parts) : Charged (Vector Parts L) :=
  tabulatePlan (fun k => Charged.pay 15 (priceIndex S N ah (v (l3a_pCut k)) w[k.val]))

/-- Materialize the sparse rounded prices, retaining the primal point. -/
def priceMovePlan (p : PointData n m J) (x : IpmIn V n m J L K) (S N : ℕ)
    (ah : Fraction) (v : Fin (L+J) → Parts) : Charged (PointData n m J) :=
  (boundariesPlan x p).thenDo fun w =>
  (coefficientsPlan S N ah w v).thenDo fun q =>
  (potentialPlan x.cuts (fun k => q[k.val])).thenDo fun P =>
  (tabulatePlan (fun i : Fin n => Charged.pay 6
    (FixedGrid.add p.yBal[i.val] P[(Fin.castAdd m i).val]))).thenDo fun b =>
  (tabulatePlan (fun e : Fin m => Charged.pay 12
    (FixedGrid.add p.yCap[e.val] (FixedGrid.sub P[(Fin.natAdd n e).val]
      P[(Fin.castAdd m (x.head e)).val])))).thenDo fun c =>
  (tabulatePlan (fun j : Fin J => Charged.pay 22
    (FixedGrid.add p.yLoad[j.val] (priceIndex S N ah (v (l3a_pLoad j)) (4*p.load[j.val]))))).thenDo fun l =>
    Charged.pay 1 {p with yBal := b,yCap := c,yLoad := l}

/-- The supplied point is retained exactly in the price pass. -/
-- Sketch: The final record changes only the three price vectors.
theorem priceMovePlan_primal (p : PointData n m J) (x : IpmIn V n m J L K)
    (S N : ℕ) (ah : Fraction) (v : Fin (L+J) → Parts) (i : Fin m ⊕ Fin m ⊕ Fin J) :
    (priceMovePlan p x S N ah v).value.primalNum i = p.primalNum i := by
  rcases i with e | (e | j) <;> rfl

variable {I : BlockInstance}

/-- The exact conceptual price move can be regrouped as one split
potential and one load increment. -/
-- Sketch: Expand the three price types and sum the cut and load
-- columns separately; each load column contributes only its own index.
theorem movedPrices_fields (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (cuts : List (Finset (Fin (I.n+I.m)))) (α h : ℝ)
    (v : Fin cuts.length ⊕ Fin I.J → ℝ) :
    let a := fun k => α*h*v (.inl k)/(splitGraph I.G).boundary (splitWeights I X) (cuts.get k)
    let P := fun u => ∑ k, if u ∈ cuts.get k then a k else 0
    let l := fun j => α*h*v (.inr j)/(4*I.loadOf X j)
    movedPrices I X cuts y α h v = fun i => y i+priceOf I P i+loadPrice I l i := by
  intro a P l
  funext i
  rcases i with w | (e | j)
  · simp only [movedPrices,colQ,priceOf,loadPrice,Fintype.sum_sum_type,mul_zero,
      Finset.sum_const_zero,add_zero,Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro k _
    unfold a ind
    split <;> simp_all <;> ring
  · simp only [movedPrices,colQ,priceOf,loadPrice,Fintype.sum_sum_type,mul_zero,
      Finset.sum_const_zero,add_zero,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    congr 1 <;> apply sum_congr rfl <;> intro k _ <;>
      unfold a ind <;> split <;> simp_all <;> ring
  · simp only [movedPrices,colQ,priceOf,loadPrice,Fintype.sum_sum_type,mul_zero,
      Finset.sum_const_zero,zero_add,add_zero]
    rw [Finset.sum_eq_single j]
    · simp [l]; ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp

/-- The exact price move is approximated to two grid units times
cut overlap (or one grid unit on load prices). -/
-- Sketch: Decode the exact boundary sums, round each quotient
-- once, bound the split-potential sum by local cut overlap, then
-- apply the capacity-price subtraction and exact price additions.
theorem priceMovePlan_error (p : PointData I.n I.m I.J)
    (cuts : List (Finset (Fin (I.n+I.m))))
    (x : IpmIn V I.n I.m I.J cuts.length I.K)
    (hi : ∀ w e, e ∈ x.inc w ↔ x.tail e=w ∨ x.head e=w)
    (ht : x.tail=I.G.tail) (hh : x.head=I.G.head)
    (hc : ∀ k : Fin cuts.length, (x.cuts k).toFinset=cuts.get k)
    {D : ℕ} (ho : CutCoords.Overlap cuts D)
    (S N : ℕ) (hS : 0<S) (hN : 0<N) (α h : Fraction)
    (v : Fin (cuts.length+I.J) → Parts) (i : I.Row) :
    |movedPrices I (p.primal S) cuts (p.prices S) α.model h.model
        (fun j => value N (v (numP I cuts.length j))) i -
      (priceMovePlan p x S N (α*h) v).value.prices S i| ≤ (2*(D:ℝ)+1)/S := by
  let w := (boundariesPlan x p).value
  let q := (coefficientsPlan S N (α*h) w v).value
  let z := (potentialPlan x.cuts (fun k => q[k.val])).value
  let a := fun k : Fin cuts.length => α.model*h.model*value N (v (l3a_pCut k))/
    (splitGraph I.G).boundary (splitWeights I (p.primal S)) (cuts.get k)
  let P := fun u => ∑ k, if u ∈ cuts.get k then a k else 0
  have hq (k : Fin cuts.length) : |a k-value S q[k.val]| ≤ 1/(S:ℝ) := by
    have he := priceIndex_error S N hS hN (α*h) (v (l3a_pCut k)) w[k.val]
    rw [Fraction.model_mul,show point S w[k.val] = _ from boundariesPlan_value p S cuts x hi ht hh hc k] at he
    rw [abs_sub_comm]
    simpa [q,coefficientsPlan,tabulatePlan_value,a] using he.le
  have hz (u : Fin (I.n+I.m)) : |P u-value S z[u.val]| ≤ (D:ℝ)/S :=
    potentialPlan_error cuts x.cuts hc (D:=D) ho (fun k => q[k.val]) a S hq u
  have hs : 0 < (S:ℝ) := by exact_mod_cast hS
  have hD : 0 ≤ (D:ℝ)/S := by positivity
  rw [movedPrices_fields]
  rcases i with u | (e | j)
  · change |p.prices S (.inl u) + P (Fin.castAdd I.m u) + 0 - _| ≤ _
    have he : (priceMovePlan p x S N (α*h) v).value.prices S (.inl u) =
        p.prices S (.inl u)+value S z[(Fin.castAdd I.m u).val] := by
      simp only [priceMovePlan,Charged.thenDo_value,tabulatePlan_value,Charged.pay_value,
        PointData.prices,PointData.priceNum,Vector.getElem_ofFn,value_add,z,q,w]
    rw [he,show p.prices S (.inl u)+P (Fin.castAdd I.m u)+0-
      (p.prices S (.inl u)+value S z[(Fin.castAdd I.m u).val]) =
        P (Fin.castAdd I.m u)-value S z[(Fin.castAdd I.m u).val] by ring]
    exact (hz _).trans ((div_le_div_iff_of_pos_right hs).mpr (by linarith [show (0:ℝ) ≤ D by positivity]))
  · change |p.prices S (.inr (.inl e)) + (P (Fin.natAdd I.n e)-P (Fin.castAdd I.m (I.G.head e)))+0-_| ≤ _
    have he : (priceMovePlan p x S N (α*h) v).value.prices S (.inr (.inl e)) =
        p.prices S (.inr (.inl e))+
          (value S z[(Fin.natAdd I.n e).val]-value S z[(Fin.castAdd I.m (I.G.head e)).val]) := by
      simp only [priceMovePlan,Charged.thenDo_value,tabulatePlan_value,Charged.pay_value,
        PointData.prices,PointData.priceNum,Vector.getElem_ofFn,value_add,value_sub,z,q,w,hh]
    rw [he]
    have h₁ := hz (Fin.natAdd I.n e)
    have h₂ := hz (Fin.castAdd I.m (I.G.head e))
    let a₁ := P (Fin.natAdd I.n e)-value S z[(Fin.natAdd I.n e).val]
    let a₂ := P (Fin.castAdd I.m (I.G.head e))-value S z[(Fin.castAdd I.m (I.G.head e)).val]
    rw [show p.prices S (.inr (.inl e)) + (P (Fin.natAdd I.n e)-P (Fin.castAdd I.m (I.G.head e)))+0 -
      (p.prices S (.inr (.inl e))+(value S z[(Fin.natAdd I.n e).val]-value S z[(Fin.castAdd I.m (I.G.head e)).val])) =
      a₁-a₂ by dsimp [a₁,a₂]; ring]
    calc
      _ ≤ |a₁| + |a₂| := by simpa using abs_sub_le a₁ 0 a₂
      _ ≤ (D:ℝ)/S+(D:ℝ)/S := add_le_add h₁ h₂
      _ ≤ _ := by rw [← add_div]; apply (div_le_div_iff_of_pos_right hs).mpr; ring_nf; linarith
  · let wj := 4*p.load[j.val]
    let aj := α.model*h.model*value N (v (l3a_pLoad j))/(4*I.loadOf (p.primal S) j)
    let lj := priceIndex S N (α*h) (v (l3a_pLoad j)) wj
    change |p.prices S (.inr (.inr j))+0+aj - _| ≤ _
    have he : (priceMovePlan p x S N (α*h) v).value.prices S (.inr (.inr j)) =
        p.prices S (.inr (.inr j))+value S lj := by
      simp only [priceMovePlan,Charged.thenDo_value,tabulatePlan_value,Charged.pay_value,
        PointData.prices,PointData.priceNum,Vector.getElem_ofFn,value_add,lj,wj]
    rw [he,show p.prices S (.inr (.inr j))+0+aj-
      (p.prices S (.inr (.inr j))+value S lj) = aj-value S lj by ring]
    have hw : point S wj=4*I.loadOf (p.primal S) j := by
      simp [point,wj,BlockInstance.loadOf,PointData.primal,PointData.primalNum,mul_div_assoc]
    have he' := priceIndex_error S N hS hN (α*h) (v (l3a_pLoad j)) wj
    rw [Fraction.model_mul,hw,abs_sub_comm] at he'
    exact (show |aj-value S lj| ≤ _ from he'.le).trans
      ((div_le_div_iff_of_pos_right hs).mpr (by linarith [show (0:ℝ) ≤ D by positivity]))

/-- Each supplied cut entry is charged by the existing event
volume or the sparse potential transpose, and the remaining
passes have one constant callback per coordinate. -/
-- Sketch: Sum the two sparse scans, coefficient quotients and
-- three tabulations. The member count is at most the event volume.
theorem priceMovePlan_cost (p : PointData n m J) (x : IpmIn V n m J L K)
    (S N : ℕ) (ah : Fraction) (v : Fin (L+J) → Parts) :
    (priceMovePlan p x S N ah v).cost ≤ 100*(n+m+J+L+Point.volume x+1) := by
  have hb := boundariesPlan_cost x p
  have hp := potentialPlan_cost x.cuts
    (fun k => (coefficientsPlan S N ah (boundariesPlan x p).value v).value[k.val])
  unfold coefficientsPlan at hp
  have hl : ∑ k, (x.cuts k).length ≤ Point.volume x := by
    unfold Point.volume
    apply sum_le_sum
    intro k _
    induction x.cuts k with
    | nil => simp
    | cons u us ih => simp only [List.length_cons,List.map_cons,List.sum_cons]; omega
  simp only [priceMovePlan,Charged.thenDo_cost,coefficientsPlan,tabulatePlan_cost,
    Charged.pay_cost,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  omega

end BlockFlow.Impl.Finite.Outer
