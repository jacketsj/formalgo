import BlockFlow.Ipm.Nonlinear.Cache.Live.Bounds

/-! # Source magnitudes for the grouped oracle -/
namespace BlockFlow.Ipm.Nonlinear.Cache.Live
open Engine BlockFlow.Spec BlockFlow.Rbcd SaddleSystem BlockSolver
open BlockSolver.Arithmetic BlockSolver.Inexact Ellipsoid.Solver.Dense
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine Finset
open BlockFlow.Gen.Curvature Oracle.ScaledProbe
open BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap) (k : ℕ)

noncomputable def src {l : ℕ} (i : Fin c.saddle.q) (index : Fiber c.saddle i ≃ Fin l) :
    Oracle.Data ℝ l :=
  Oracle.sourceData (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le i index

noncomputable def localC {l : ℕ} (i : Fin c.saddle.q) (index : Fiber c.saddle i ≃ Fin l) :
    Oracle.Vec ℝ l → ℝ :=
  Oracle.localCost (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le i index

noncomputable def P := (5*d.L+1)*baseCost c + (I.m+1) +
  c.params.alpha*c.params.h*initialBound c

-- Sketch: The scaled price follows by rearranging F(0), using the
-- original gradient bound and the nonnegative trimmed stage cost.
theorem source_caps {l : ℕ} (i : Fin c.saddle.q) (index : Fiber c.saddle i ≃ Fin l) :
    (∀ j, |(src c i index).base j*(src c i index).linear j| ≤ baseCost c) ∧
    (∀ j, |(src c i index).base j*(src c i index).price j| ≤ P c) ∧
    (∀ j, |(src c i index).mult j| ≤ (I.m:ℝ)+1) ∧
    (src c i index).tau*localC c i index (src c i index).base ≤ baseCost c := by
  let X := c.trimmed.X
  let st := c.s.st
  have htrim := c.trimmedInv
  have hX : I.Pos X := c.hyp.pos
  have ht : 0 ≤ st.tau := c.active.ipm.1.tau_pos.le
  have hpos : I.loadOf X ∈ posOrthant := fun j=>hX _
  have hC := d.curvature.2.2.1 _ hpos
  have hG : st.tau * I.totalCost (I.loadOf X) ≤ baseCost c := baseCost_le c
  have hlin (j : I.Coord) : |X j*st.c j| ≤ baseCost c := by
    have hnonneg : 0 ≤ st.c j := htrim.stage.c_nonneg j
    rw [abs_of_nonneg (mul_nonneg (hX j).le hnonneg),mul_comm]
    have hterm := single_le_sum (f:=fun j=>st.c j*X j)
      (fun j _=>mul_nonneg (htrim.stage.c_nonneg j) (hX j).le) (mem_univ j)
    have hcost := htrim.cost
    change st.tau*I.totalCost (I.loadOf X) + ∑ j, st.c j*X j ≤ baseCost c at hcost
    linarith [mul_nonneg ht hC]
  have hg (j : Fin I.J) : |I.loadOf X j * (st.tau*costGrad I.totalCost (I.loadOf X) j)| ≤
      5*d.L*baseCost c := by
    have h1 := single_le_sum (f:=fun j=>|I.loadOf X j*costGrad I.totalCost (I.loadOf X) j|)
      (fun _ _=>abs_nonneg _) (mem_univ j)
    have h2 := h1.trans (l1_grad_bound d.curvature _ hpos)
    rw [show I.loadOf X j*(st.tau*costGrad I.totalCost (I.loadOf X) j)=
      st.tau*(I.loadOf X j*costGrad I.totalCost (I.loadOf X) j) by ring,
      abs_mul,abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left h2 ht).trans
      ((by rw [show st.tau*(5*d.L*I.totalCost (I.loadOf X))=
        (5*d.L)*(st.tau*I.totalCost (I.loadOf X)) by ring]
           exact mul_le_mul_of_nonneg_left hG (by positivity [d.curvature.1])) :
        st.tau*(5*d.L*I.totalCost (I.loadOf X)) ≤ 5*d.L*baseCost c)
  have hgrad (j : I.Coord) : |X j*I.gradPsi (costGrad I.totalCost) st X j| ≤
      (5*d.L+1)*baseCost c + (I.m+1) := by
    have hm := (mult_bounds j).2
    have hm0 := zero_le_one.trans (mult_bounds j).1
    have hG0 : 0≤baseCost c := (mul_nonneg ht hC).trans hG
    cases j with
    | inl j =>
      change |X (.inl j)*(st.c (.inl j)-1/X (.inl j))| ≤ _
      rw [show X (.inl j)*(st.c (.inl j)-1/X (.inl j))=X (.inl j)*st.c (.inl j)-1 by
        field_simp [(hX (.inl j)).ne']]
      have h1 := abs_sub (X (.inl j)*st.c (.inl j)) 1
      rw [abs_one] at h1
      linarith only [h1,hlin (.inl j),d.edges,mul_nonneg (show 0≤5*d.L by positivity [d.curvature.1]) hG0]
    | inr j =>
      cases j with
      | inl j =>
        change |X (.inr (.inl j))*(st.c (.inr (.inl j))-1/X (.inr (.inl j)))| ≤ _
        rw [show X (.inr (.inl j))*(st.c (.inr (.inl j))-1/X (.inr (.inl j)))=
          X (.inr (.inl j))*st.c (.inr (.inl j))-1 by field_simp [(hX (.inr (.inl j))).ne']]
        have h1 := abs_sub (X (.inr (.inl j))*st.c (.inr (.inl j))) 1
        rw [abs_one] at h1
        linarith only [h1,hlin (.inr (.inl j)),d.edges,mul_nonneg (show 0≤5*d.L by positivity [d.curvature.1]) hG0]
      | inr j =>
        let a := X (.inr (.inr j))
        let g := st.tau*costGrad I.totalCost (I.loadOf X) j
        let t := st.c (.inr (.inr j))
        let m := I.mult (.inr (.inr j))
        change |a*(g+t-m/a)| ≤ _
        rw [show a*(g+t-m/a)=a*g+a*t-m by
          have ha : a ≠ 0 := (hX (.inr (.inr j))).ne'
          field_simp [ha]]
        have h1 := abs_sub (a*g+a*t) m
        rw [abs_of_nonneg hm0] at h1
        have h2 := abs_add_le (a*g) (a*t)
        have h3 : |a*g| ≤ 5*d.L*baseCost c := hg j
        have h4 : |a*t| ≤ baseCost c := hlin _
        linarith only [h1,h2,h3,h4,hm]
  obtain ⟨rs,vs,_,hu⟩ := call_initial c
  have hp (a : Fin c.saddle.N) : |X ((Ipm.Saddle.coordNum I).symm a) * I.AT c.s.y ((Ipm.Saddle.coordNum I).symm a)| ≤ P c := by
    let j := (Ipm.Saddle.coordNum I).symm a
    have hb := (single_le_sum (f:=fun a=>|c.saddle.F 0 a|) (fun _ _=>abs_nonneg _) (mem_univ a)).trans hu.primal
    have he : (c.params.alpha*c.params.h)*c.saddle.F 0 a =
        X j*I.gradPsi (costGrad I.totalCost) st X j-X j*I.AT c.s.y j := by
      change _ * (X j/(c.params.alpha*c.params.h) *
        (I.gradPsi (costGrad I.totalCost) st (moved I X c.params.h
          (fun _=>0)) j - I.AT c.s.y j)) = _
      have hm : moved I X c.params.h (fun _=>0)=X := by funext j; simp [moved]
      rw [hm]
      field_simp [c.hyp.α_pos.ne',c.hyp.h_pos.ne']
    have ha : |(c.params.alpha*c.params.h)*c.saddle.F 0 a| ≤ c.params.alpha*c.params.h*initialBound c := by
      rw [abs_mul,abs_of_pos (mul_pos c.hyp.α_pos c.hyp.h_pos)]
      exact mul_le_mul_of_nonneg_left hb (mul_pos c.hyp.α_pos c.hyp.h_pos).le
    change |X j*I.AT c.s.y j| ≤ P c
    rw [show X j*I.AT c.s.y j=X j*I.gradPsi (costGrad I.totalCost) st X j-
      (c.params.alpha*c.params.h)*c.saddle.F 0 a by linarith only [he]]
    unfold P
    linarith only [abs_sub (X j*I.gradPsi (costGrad I.totalCost) st X j)
      ((c.params.alpha*c.params.h)*c.saddle.F 0 a),ha,hgrad j]
  refine ⟨fun j=>hlin _,fun j=>hp _,fun j=>?_,?_⟩
  · change |I.mult ((Ipm.Saddle.coordNum I).symm (index.symm j).val)| ≤ _
    rw [abs_of_nonneg (zero_le_one.trans (mult_bounds _).1)]
    exact (mult_bounds _).2
  · unfold localC Oracle.localCost
    split
    · simpa using (mul_nonneg ht hC).trans hG
    · simpa using (mul_nonneg ht hC).trans hG
    · rename_i B hB
      have hsame : I.cost B (Oracle.extendLoad (y:=c.s.y) c.hyp c.active.ipm.1.tau_pos.le i index (src c i index).base) =
          I.cost B (I.loadOf X) := by
        apply I.cost_local B
        intro j hj
        have hmem : c.saddle.blk (Ipm.Saddle.coordNum I (.inr (.inr j)))=i := by
          change Ipm.Saddle.blockNum I (blkOf I ((Ipm.Saddle.coordNum I).symm
            (Ipm.Saddle.coordNum I (.inr (.inr j)))))=i
          rw [Equiv.symm_apply_apply]
          change Ipm.Saddle.blockNum I (.inr (.inr (I.block j)) : Fin I.m ⊕ Fin I.m ⊕ Fin I.K)=i
          rw [hj,← hB]
          exact Equiv.apply_symm_apply _ _
        unfold Oracle.extendLoad
        dsimp only
        simp only [Call.saddle] at hmem
        rw [dif_pos hmem]
        change X ((Ipm.Saddle.coordNum I).symm (index.symm (index ⟨_,hmem⟩)).val)=I.loadOf X j
        simp [BlockInstance.loadOf]
      change st.tau*I.cost B _ ≤ baseCost c
      rw [hsame]
      have hterm := single_le_sum (f:=fun B=>I.cost B (I.loadOf X))
        (fun B _=>I.cost_nonneg B _ (fun j=>(hpos j).le)) (mem_univ B)
      exact (mul_le_mul_of_nonneg_left hterm ht).trans hG

end BlockFlow.Ipm.Nonlinear.Cache.Live
