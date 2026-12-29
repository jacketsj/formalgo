import BlockFlow.Ipm.Nonlinear.Oracle.ScaledProbe.Contract

namespace BlockFlow.Ipm.Nonlinear.Oracle.ScaledProbe
open Gen.Curvature Rbcd Rbcd.BlockSolver

-- Sketch: use the margin to bound the reciprocal, then the triangle inequality.
theorem other_bound : OtherClaim := by
  intro k d r ρ A P T hh hρ hb hm hA hP hT j
  have hz := movedValues_pos d r hb j
  have hB : 0 ≤ marginFactor d ρ := by unfold marginFactor; positivity
  have hratio : d.base j/movedValues d r j ≤ marginFactor d ρ :=
    (div_le_iff₀ hz).mpr (hm j)
  have ht : |d.base j*(d.mult j/movedValues d r j)| ≤ marginFactor d ρ*T := by
    rw [show d.base j*(d.mult j/movedValues d r j)=
      (d.base j/movedValues d r j)*d.mult j by ring,abs_mul]
    rw [abs_of_nonneg (div_nonneg (hb j).le hz.le)]
    exact (mul_le_mul_of_nonneg_right hratio (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hT j) hB)
  rw [show d.base j*(d.linear j-d.mult j/movedValues d r j-d.price j)=
    d.base j*d.linear j-d.base j*(d.mult j/movedValues d r j)-d.base j*d.price j by ring]
  have hsub (a b : ℝ) : |a-b| ≤ |a|+|b| := by
    simpa [sub_eq_add_neg] using abs_add_le a (-b)
  unfold otherBound
  linarith only [hsub (d.base j*d.linear j-d.base j*(d.mult j/movedValues d r j)) (d.base j*d.price j),
    hsub (d.base j*d.linear j) (d.base j*(d.mult j/movedValues d r j)),hA j,hP j,ht]

-- Sketch: Isolate the scaled cost gradient in terms of the true
-- residual and retained offset. Its absolute size controls the cost
-- via BCF193 and thus controls the weighted derivative error. The
-- final passage divides by the true scaled denominator.
theorem residual_error : ResidualClaim := by
  intro k d C g r o L rate R ρ G A P T D η N hload hc hh hα hτ hrate hρ hR hη hb hG
    hr hdom hA hP hT hD hN herr j
  let z := movedValues d r
  let M := displacement d R
  let B := marginFactor d ρ
  let Q := den d rate
  let H₀ := otherBound d ρ A P T
  have hQ : 0 < Q := by unfold Q den; positivity
  have hB : 0 ≤ B := by unfold B marginFactor; positivity
  have hM : 0 ≤ M := by unfold M displacement; positivity
  have hz : z ∈ posOrthant := movedValues_pos d r hb
  have hg := moved_bounds d r R ρ hh hρ hR hb hr hdom
  have ho := other_bound d r ρ A P T hh hρ hb (fun j => (hg j).2) hA hP hT
  have hsub (a b : ℝ) : |a-b| ≤ |a|+|b| := by
    simpa [sub_eq_add_neg] using abs_add_le a (-b)
  have hgrad (j : Fin k) : |d.base j*(d.tau*costGrad C z j)| ≤ H₀+Q*(D+N) := by
    let e := residualValues d rate r o (costGrad C) j
    let u := d.base j*(d.linear j-d.mult j/z j-d.price j)
    have he : d.base j*(d.tau*costGrad C z j)=Q*(e-o j)-u := by
      unfold e Q den u residualValues blockValue z
      simp only [hload,if_true]
      field_simp [hh.ne',hα.ne',hrate.ne']
      ring
    rw [he]
    calc
      _ ≤ |Q*(e-o j)|+|u| := hsub _ _
      _ ≤ Q*(|e|+|o j|)+H₀ := by
        rw [abs_mul,abs_of_pos hQ]
        exact add_le_add (mul_le_mul_of_nonneg_left (hsub _ _) hQ.le) (ho j)
      _ ≤ _ := by
        have hl := mul_le_mul_of_nonneg_left (add_le_add (hN j) (hD j)) hQ.le
        linarith only [hl]
  have hcost := probe_cost hc hb hz hτ hG hM hb (fun j => (hg j).1) hgrad
  have herror := probe_error hz hτ hη hB hb (fun j => (hg j).2)
    hcost (hc.2.2.1 _ hz) herr j
  have he : residualValues d rate r o g j-residualValues d rate r o (costGrad C) j =
      (d.base j*(d.tau*(g z j-costGrad C z j)))/Q := by
    unfold residualValues blockValue Q den z
    simp only [hload,if_true]
    field_simp [hh.ne',hα.ne',hrate.ne']
    ring
  rw [he,abs_div,abs_of_pos hQ]
  have hdivide := div_le_div_of_nonneg_right herror hQ.le
  refine hdivide.trans_eq ?_
  unfold absFee relFee
  change (η*B*(G+k*M*H₀)+(η*B*k*M)*(Q*(D+N)))/Q =
    η*B*(G+k*M*(H₀+Q*D))/Q+(η*B*k*M)*N
  field_simp [hQ.ne']
  ring

-- Sketch: reindex by the fiber bijection and sum the errors across selected axes.
theorem grouped_error : GroupedClaim := by
  intro S i k index d C g r v x L R ρ G A P T D η hload hc hh hα hτ hrate hρ hR hη hb hG
    hx hdom hlo hA hP hT hD hExact herr
  let q : Vec ℝ k := fun j => x (.inr (index.symm j))
  let o : Vec ℝ k := fun j => H (q j)-rhs S i r v (index.symm j).val
  let rate := S.blockRate r v i
  let N := ‖residual S i r v x‖
  have hcoord (g' : Vec ℝ k → Vec ℝ k) (j : Fin k) :
      groupedResidual index d g' r v x (.inr (index.symm j))=residualValues d rate q o g' j := by
    change H (q j)+(blockValue d g' q (index (index.symm j))/rate-rhs S i r v (index.symm j).val)=_
    rw [index.apply_symm_apply]
    unfold residualValues o
    ring
  have hq (j : Fin k) : |q j| ≤ R := (abs_coord x _).trans hx
  have hqdom (j : Fin k) : -1/d.h+ρ ≤ q j := by
    have hj := hdom (index.symm j)
    rw [hlo] at hj
    exact hj.le
  have hoffset (j : Fin k) : |o j| ≤ R+D := by
    have ht : |H (q j)-rhs S i r v (index.symm j).val| ≤
        |H (q j)|+|rhs S i r v (index.symm j).val| := by
      simpa [sub_eq_add_neg] using abs_add_le (H (q j)) (-rhs S i r v (index.symm j).val)
    exact ht.trans (add_le_add ((abs_H_le_abs _).trans (hq j)) (hD _))
  have hN (j : Fin k) : |residualValues d rate q o (costGrad C) j| ≤ N := by
    rw [← hcoord,hExact]
    exact abs_coord _ _
  have hloc := residual_error d C g q o L rate R ρ G A P T (R+D) η N
    hload hc hh hα hτ hrate hρ hR hη hb hG hq hqdom hA hP hT hoffset hN herr
  let e := groupedResidual index d g r v x-residual S i r v x
  have hpad (b : Bool) : e (.inl b)=0 := by
    unfold e
    rw [← hExact]
    change H (x (.inl b))+0-(H (x (.inl b))+0)=0
    ring
  have hcell (c : Fiber S i) : |e (.inr c)| ≤ absFee d rate R ρ G A P T (R+D) η+relFee d R ρ η*N := by
    have hh := hloc (index c)
    rw [← hcoord,← hcoord,hExact,index.symm_apply_apply] at hh
    exact hh
  calc
    ‖e‖ ≤ ∑ a : Axis S i, |e a| := norm_sum e
    _ = ∑ c : Fiber S i, |e (.inr c)| := by
      rw [Fintype.sum_sum_type]
      simp [hpad]
    _ ≤ ∑ _c : Fiber S i, (absFee d rate R ρ G A P T (R+D) η+relFee d R ρ η*N) :=
      Finset.sum_le_sum (fun c _ => hcell c)
    _ = _ := by
      have hcard := Fintype.card_congr index
      simp [hcard,N,rate]
      ring

end BlockFlow.Ipm.Nonlinear.Oracle.ScaledProbe
