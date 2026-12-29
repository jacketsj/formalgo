import BlockFlow.Word.BlockStep.Correct.Probe
import BlockFlow.Word.BlockStep.Sizes
import BlockFlow.Word.Refine

/-! # Pure mathematical helpers for the compiled residual estimator (WP4c)

Proves the proximity, margin, cost-growth, float-decoding, list-update and
sentinel-rejection lemmas consumed by `BlockFlow.Word.Residual`. -/

namespace BlockFlow.Word.Residual.Math

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode)
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Word.Eval BlockFlow.Word.BlockStep
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Nonlinear.Words.Runtime BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup Finset
open BlockFlow.Word BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver BlockFlow.Ipm.PriceRep
open SaddleSystem BlockSolver

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

/-! ## Proximity and local cost growth on the good event -/

/-- On the good event the iterate lies within `t.radius` of the reference solution. -/
theorem distance_le_radius_aux {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) {D K : ℕ} (t : Trial c.saddle D K)
    {r : Fin c.saddle.N → ℝ} {v : Fin c.saddle.p → ℝ}
    (hlive : (∑ a, |r a|) + ∑ j, |v j| < cutoff t.U)
    (hlyap : c.saddle.lyap t.rs t.vs r v ≤ t.ζ) :
    ∀ a, |r a - t.rs a| ≤ t.radius := by
  have hUY : t.U ≤ priceBound t.U := by
    have hc := t.region.cover
    unfold cutoff at hc
    linarith [t.initial.one_le]
  have hY : 0 ≤ priceBound t.U := by linarith [t.initial.one_le]
  have coord {n m : ℕ} {x : Fin n → ℝ} {y : Fin m → ℝ}
      (hn : (∑ a, |x a|) + ∑ j, |y j| ≤ priceBound t.U) (a : Fin n) : |x a| ≤ priceBound t.U := by
    have hx := single_le_sum (f := fun a => |x a|) (fun _ _ => abs_nonneg _) (mem_univ a)
    have hy : 0 ≤ ∑ j, |y j| := by positivity
    linarith
  have hn := hlive.le.trans t.region.cover
  have hsln := t.initial.norm.trans hUY
  have hbr (a : Fin c.saddle.N) : |r a| ≤ priceBound t.U ∧ |t.rs a| ≤ priceBound t.U :=
    ⟨coord hn a, coord hsln a⟩
  have hnear (a : Fin c.saddle.N) : |r a - t.rs a| ≤ Real.sqrt (2 * (1 + priceBound t.U) * t.ζ) := by
    have hsum : (∑ j, D1 (t.vs j) (v j)) + ∑ a, D1 (t.rs a) (r a) ≤ t.ζ := by
      simpa only [lyap, D_eq_sum_D1_gen] using hlyap
    have ht : D1 (t.rs a) (r a) ≤ t.ζ := by
      have hc := single_le_sum (f := fun a => D1 (t.rs a) (r a))
        (fun _ _ => D1_nonneg _ _) (mem_univ a)
      have hv : 0 ≤ ∑ j, D1 (t.vs j) (v j) := sum_nonneg fun _ _ => D1_nonneg _ _
      linarith
    have hden : 0 < 2 * (1 + max |t.rs a| |r a|) := by positivity
    have hm := max_le (hbr a).2 (hbr a).1
    have hsq : (t.rs a - r a) ^ 2 ≤ 2 * (1 + priceBound t.U) * t.ζ := calc
      _ ≤ D1 (t.rs a) (r a) * (2 * (1 + max |t.rs a| |r a|)) :=
        (div_le_iff₀ hden).mp (D1_lower _ _)
      _ ≤ t.ζ * (2 * (1 + priceBound t.U)) := mul_le_mul ht (by linarith) hden.le t.budget.gap.le
      _ = _ := by ring
    rw [abs_sub_comm, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hd := distance_le hY t.region.radius_pos t.budget.target t.region.lip_nonneg
    (zero_le_one.trans t.hs) t.budget.gap_le
  intro a
  exact (hnear a).trans (hd.trans (min_le_left _ _))

/-- A relative perturbation of size at most `1 / (24 L)` at most doubles a curved cost. -/
theorem cost_le_two_of_close {J : ℕ} {L : ℝ} {C : (Fin J → ℝ) → ℝ}
    (hc : CurvatureBound L C) {z w : Fin J → ℝ} (hz : z ∈ posOrthant)
    (hclose : ∀ j, |w j - z j| ≤ (1 / (24 * L)) * z j) :
    C w ≤ 2 * C z := by
  have hL : 1 ≤ L := hc.1
  have hL0 : 0 < L := by linarith
  have hC0 : 0 ≤ C z := hc.2.2.1 z hz
  set t : ℝ := 1 / (24 * L) with htdef
  set dir : Fin J → ℝ := (24 * L) • (w - z) with hdirdef
  have ht0 : 0 < t := by rw [htdef]; positivity
  have htle : t ≤ 1 / (4 * L) := by
    rw [htdef]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hdir : ∀ j, |dir j| ≤ z j := by
    intro j
    change |24 * L * (w j - z j)| ≤ z j
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 24 * L)]
    have h1 := mul_le_mul_of_nonneg_left (hclose j) (by positivity : (0 : ℝ) ≤ 24 * L)
    have h2 : 24 * L * (1 / (24 * L) * z j) = z j := by field_simp
    linarith
  have hw : z + t • dir = w := by
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, htdef, hdirdef]
    field_simp
    ring
  rw [← hw]
  have htay := line_taylor_upper hc z hz dir hdir ht0 htle
  have hder := (abs_le.mp (line_deriv_abs_bound hc z hz dir hdir)).2
  have h1 : t * (∑ j, costGrad C z j * dir j) ≤ (5 / 24) * C z := by
    have hmul := mul_le_mul_of_nonneg_left hder ht0.le
    have heq : t * (5 * L * C z) = (5 / 24) * C z := by rw [htdef]; field_simp
    linarith
  have h2 : 6 * L ^ 2 * t ^ 2 * C z = (1 / 96) * C z := by
    rw [htdef]
    field_simp
    ring
  linarith

/-- Total cost and coordinate margin on the good event. -/
theorem good_margin_totalCost {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) {D K : ℕ} (t : Trial c.saddle D K)
    (hU : t.U = initialBound c) (hradius : t.radius ≤ callRadius c)
    {r : Fin c.saddle.N → ℝ} {v : Fin c.saddle.p → ℝ}
    (hlive : (∑ a, |r a|) + ∑ j, |v j| < cutoff t.U)
    (hlyap : c.saddle.lyap t.rs t.vs r v ≤ t.ζ) :
    (∀ a : Fin c.saddle.N, 1 ≤ 2 * (progressBound c + 2) * (1 + c.params.h * r a)) ∧
      c.s.st.tau * I.totalCost (I.loadOf (Local.pointWith I (coordNum I) c.trimmed.X c.params.h r)) ≤
        2 * Local.growth d.L (progressBound c) (baseCost c) := by
  have hclose : ∀ a, |r a - t.rs a| ≤ callRadius c := fun a =>
    (distance_le_radius_aux c t hlive hlyap a).trans hradius
  have hu : Initial c.saddle t.rs t.vs (initialBound c) := hU ▸ t.initial
  have hj : I.Jmeas (costGrad I.totalCost) c.s.st c.trimmed.X
      (Local.pointWith I (coordNum I) c.trimmed.X c.params.h t.rs) ≤ progressBound c :=
    solution_progress_with c.s.y c.s.st c.cuts c.hyp c.active.ipm.1.tau_pos.le t.solution hu
  have hh : 0 < c.params.h := c.hyp.h_pos
  have hL : 1 ≤ d.L := d.curvature.1
  have hB : 0 ≤ progressBound c := by
    have := c.hyp.α_pos
    unfold progressBound
    positivity
  set Z := Local.pointWith I (coordNum I) c.trimmed.X c.params.h t.rs with hZd
  set W := Local.pointWith I (coordNum I) c.trimmed.X c.params.h r with hWd
  have hz : I.Pos Z := Local.point_pos_with (coordNum I) c.hyp.pos hh t.solution.1
  have hrat : ∀ k, c.trimmed.X k / Z k ≤ progressBound c + 2 := fun k =>
    (ratio_bounds_of_progress d.curvature c.s.st c.active.ipm.1.tau_pos c.hyp.pos hz hj k).2
  have hmargin : ∀ a : Fin c.saddle.N, 1 ≤ 2 * (progressBound c + 2) * (1 + c.params.h * r a) := by
    intro a
    let k := (coordNum I).symm a
    have hxle := (div_le_iff₀ (hz k)).mp (hrat k)
    rw [hZd, Local.point_eq_with (coordNum I) hh t.solution.1] at hxle
    have he : (coordNum I) k = a := Equiv.apply_symm_apply _ _
    rw [he] at hxle
    have hfac : 1 ≤ (progressBound c + 2) * (1 + c.params.h * t.rs a) := by
      apply le_of_mul_le_mul_right _ (c.hyp.pos k)
      convert hxle using 1 <;> ring
    have hδ := (abs_le.mp (hclose a)).1
    have hstep : (progressBound c + 2) * c.params.h * callRadius c ≤ 1 / 2 := by
      unfold callRadius Local.radius
      have hh' := hh.ne'
      have hL' : d.L ≠ 0 := by linarith
      have hB' : progressBound c + 2 ≠ 0 := by linarith
      field_simp [hh', hL', hB']
      nlinarith
    have hd := mul_le_mul_of_nonneg_left hδ (show 0 ≤ (progressBound c + 2) * c.params.h by positivity)
    nlinarith only [hd, hfac, hstep]
  refine ⟨hmargin, ?_⟩
  have hrdom : ∀ a, -1 / c.params.h < r a := by
    intro a
    have hpos : 0 < 1 + c.params.h * r a := by
      have hm := hmargin a
      have hBpos : 0 < 2 * (progressBound c + 2) := by linarith
      nlinarith
    rw [div_lt_iff₀ hh]
    linarith
  have hZcost : c.s.st.tau * I.totalCost (I.loadOf Z) ≤
      Local.growth d.L (progressBound c) (baseCost c) :=
    Local.cost_growth d.curvature c.active.ipm.1.tau_pos c.hyp.pos hz hB hj (baseCost_le c)
  have hWclose : ∀ j : Fin I.J,
      |I.loadOf W j - I.loadOf Z j| ≤ (1 / (24 * d.L)) * I.loadOf Z j := by
    intro j
    have hpc : |I.loadOf W j - I.loadOf Z j| ≤
        c.params.h * (progressBound c + 2) * callRadius c * I.loadOf Z j := by
      change |Local.pointWith I (coordNum I) c.trimmed.X c.params.h r (.inr (.inr j)) -
          Local.pointWith I (coordNum I) c.trimmed.X c.params.h t.rs (.inr (.inr j))| ≤
        c.params.h * (progressBound c + 2) * callRadius c *
          Local.pointWith I (coordNum I) c.trimmed.X c.params.h t.rs (.inr (.inr j))
      rw [Local.pointWith_eq, Local.pointWith_eq]
      exact Local.point_close c.hyp.pos hh (fun _ => hrdom _) (fun _ => t.solution.1 _)
        (fun k => by rw [← Local.pointWith_eq]; exact hrat k) (fun _ => hclose _) (.inr (.inr j))
    have hcoeff : c.params.h * (progressBound c + 2) * callRadius c = 1 / (24 * d.L) := by
      unfold callRadius Local.radius
      have hh' := hh.ne'
      have hL' : d.L ≠ 0 := by linarith
      have hB' : progressBound c + 2 ≠ 0 := by linarith
      field_simp [hh', hL', hB']
    rw [hcoeff] at hpc
    exact hpc
  have hWle := cost_le_two_of_close d.curvature (fun j => hz (.inr (.inr j))) hWclose
  have hτ : 0 ≤ c.s.st.tau := c.active.ipm.1.tau_pos.le
  calc c.s.st.tau * I.totalCost (I.loadOf W)
      ≤ c.s.st.tau * (2 * I.totalCost (I.loadOf Z)) := mul_le_mul_of_nonneg_left hWle hτ
    _ = 2 * (c.s.st.tau * I.totalCost (I.loadOf Z)) := by ring
    _ ≤ 2 * Local.growth d.L (progressBound c) (baseCost c) := by linarith

/-- Local block cost at moved coordinates is bounded by the total cost at the moved point. -/
theorem localC_le_totalCost {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) {r : Fin c.saddle.N → ℝ} (hr : c.saddle.Dom r)
    (i : Fin c.saddle.q) {l : ℕ} (order : Fiber c.saddle i ≃ Fin l) :
    localC c i order (Oracle.movedValues (src c i order) (fun j => r (order.symm j))) ≤
      I.totalCost (I.loadOf (Local.pointWith I (coordNum I) c.trimmed.X c.params.h r)) := by
  have hh := c.hyp.h_pos
  have hw : I.Pos (Local.pointWith I (coordNum I) c.trimmed.X c.params.h r) := Local.point_pos_with (coordNum I) c.hyp.pos hh hr
  have hwp : I.loadOf (Local.pointWith I (coordNum I) c.trimmed.X c.params.h r) ∈ posOrthant := fun j => hw (.inr (.inr j))
  unfold localC Oracle.localCost
  split
  · exact d.curvature.2.2.1 _ hwp
  · exact d.curvature.2.2.1 _ hwp
  · rename_i B hB
    have hsame : I.cost B (Oracle.extendLoad (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i order
        (Oracle.movedValues (src c i order) (fun j => r (order.symm j)))) =
        I.cost B (I.loadOf (Local.pointWith I (coordNum I) c.trimmed.X c.params.h r)) := by
      apply I.cost_local B
      intro j hj
      have hmem : c.saddle.blk (coordNum I (.inr (.inr j))) = i := by
        change blockNum I (blkOf I ((coordNum I).symm
          (coordNum I (.inr (.inr j))))) = i
        rw [Equiv.symm_apply_apply]
        change blockNum I (.inr (.inr (I.block j)) : Fin I.m ⊕ Fin I.m ⊕ Fin I.K) = i
        rw [hj, ← hB]
        exact Equiv.apply_symm_apply _ _
      unfold Oracle.extendLoad
      dsimp only
      simp only [Call.saddle] at hmem
      rw [dif_pos hmem]
      set idx : Fin l := order ⟨coordNum I (.inr (.inr j)), hmem⟩
      have hsymm : (order.symm idx).val = coordNum I (.inr (.inr j)) := by
        simp [idx]
      have h1 : 0 < 1 + (src c i order).h * r (order.symm idx).val := by
        have := (div_lt_iff₀ hh).mp (hr (order.symm idx).val)
        change 0 < 1 + c.params.h * r (order.symm idx).val
        linarith
      change Oracle.movedValues (src c i order) (fun j' => r (order.symm j').val) idx =
        Local.pointWith I (coordNum I) c.trimmed.X c.params.h r (.inr (.inr j))
      rw [Oracle.movedValues, if_pos h1, Local.point_eq_with (coordNum I) hh hr, hsymm]
      change c.trimmed.X ((coordNum I).symm (order.symm idx).val) *
          (1 + c.params.h * r (coordNum I (.inr (.inr j)))) = _
      rw [hsymm, Equiv.symm_apply_apply]
    rw [hsame]
    exact single_le_sum (f := fun B' => I.cost B' (I.loadOf (Local.pointWith I (coordNum I) c.trimmed.X c.params.h r)))
      (fun B' _ => I.cost_nonneg B' _ (fun j => (hwp j).le)) (mem_univ B)

theorem good_margin_cost_aux {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) {D K : ℕ} (t : Trial c.saddle D K)
    (hU : t.U = initialBound c) (hradius : t.radius ≤ callRadius c)
    {r : Fin c.saddle.N → ℝ} {v : Fin c.saddle.p → ℝ}
    (hlive : (∑ a, |r a|) + ∑ j, |v j| < cutoff t.U)
    (hlyap : c.saddle.lyap t.rs t.vs r v ≤ t.ζ)
    (i : Fin c.saddle.q) {l : ℕ} (order : Fiber c.saddle i ≃ Fin l) :
    let z := Oracle.movedValues (src c i order) (fun j => r (order.symm j))
    (∀ j, 1 ≤ 2 * (progressBound c + 2) * (1 + (src c i order).h * r (order.symm j))) ∧
      (src c i order).tau * localC c i order z ≤
        2 * Local.growth d.L (progressBound c) (baseCost c) := by
  obtain ⟨hm, htot⟩ := good_margin_totalCost c t hU hradius hlive hlyap
  have hh := c.hyp.h_pos
  have hrdom : c.saddle.Dom r := by
    intro a
    have hpos : 0 < 1 + c.params.h * r a := by
      have := hm a
      have hB : 0 ≤ progressBound c := by
        have := c.hyp.α_pos
        unfold progressBound
        positivity
      nlinarith
    change -1 / c.params.h < r a
    rw [div_lt_iff₀ hh]
    linarith
  refine ⟨fun j => hm (order.symm j).val, ?_⟩
  have hle := localC_le_totalCost c hrdom i order
  have hτ : 0 ≤ c.s.st.tau := c.active.ipm.1.tau_pos.le
  exact (mul_le_mul_of_nonneg_left hle hτ).trans htot

/-! ## Saddle `F` formula in terms of `src` and `localC` -/

/-- Exact value of `c.saddle.F r e` in terms of `src c i order` and `costGrad (localC c i order)`. -/
theorem saddle_F_eq_local {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) {r : Fin c.saddle.N → ℝ} (hr : c.saddle.Dom r)
    (i : Fin c.saddle.q) {l : ℕ} (order : Fiber c.saddle i ≃ Fin l) (j : Fin l) :
    let e := (order.symm j).val
    let s := src c i order
    let z := Oracle.movedValues s (fun j' => r (order.symm j'))
    let g := if s.loads then costGrad (localC c i order) z j else 0
    c.saddle.F r e =
      s.base j / (s.alpha * s.h) * (s.tau * g + s.linear j - s.mult j / z j - s.price j) := by
  intro e s z g
  let e' : Fiber c.saddle i := order.symm j
  let coord : I.Coord := (coordNum I).symm e
  have hh := c.hyp.h_pos
  have hzpos : ∀ j', 0 < z j' := by
    intro j'
    have h1 : 0 < 1 + s.h * r (order.symm j').val := by
      have := (div_lt_iff₀ hh).mp (hr (order.symm j').val)
      change 0 < 1 + c.params.h * r (order.symm j').val
      linarith
    change 0 < s.base j' * (if 0 < 1 + s.h * r (order.symm j').val then
      1 + s.h * r (order.symm j').val else 1)
    rw [if_pos h1]
    exact mul_pos (Oracle.source_base_pos c.hyp c.active.ipm.1.tau_pos.le i order j') h1
  have hz_eq (j' : Fin l) : z j' = s.base j' * (1 + s.h * r (order.symm j').val) := by
    have h1 : 0 < 1 + s.h * r (order.symm j').val := by
      have := (div_lt_iff₀ hh).mp (hr (order.symm j').val)
      change 0 < 1 + c.params.h * r (order.symm j').val
      linarith
    change s.base j' * (if 0 < 1 + s.h * r (order.symm j').val then
      1 + s.h * r (order.symm j').val else 1) = _
    rw [if_pos h1]
  have hmov : moved I c.trimmed.X c.params.h (fun a => r (coordNum I a)) coord = z j := by
    change Local.pointWith I (coordNum I) c.trimmed.X c.params.h r coord = _
    rw [Local.point_eq_with (coordNum I) hh hr, hz_eq j]
    change c.trimmed.X coord * (1 + c.params.h * r (coordNum I coord)) =
      c.trimmed.X coord * (1 + c.params.h * r e)
    rw [show coordNum I coord = e from Equiv.apply_symm_apply _ _]
  have hload : s.loads = Oracle.isLoadCoord I coord := (Oracle.load_key (y := c.s.y) c.hyp
    c.active.ipm.1.tau_pos.le i e').symm
  have hbase : s.base j = c.trimmed.X coord := rfl
  have hlin : s.linear j = c.s.st.c coord := rfl
  have hmult : s.mult j = I.mult coord := rfl
  have hprice : s.price j = I.AT c.s.y coord := rfl
  rw [hbase, hlin, hmult, hprice]
  change c.trimmed.X coord / (c.params.alpha * c.params.h) *
      (I.gradPsi (costGrad I.totalCost) c.s.st
        (moved I c.trimmed.X c.params.h (fun a => r (coordNum I a))) coord -
        I.AT c.s.y coord) =
    c.trimmed.X coord / (c.params.alpha * c.params.h) *
      (c.s.st.tau * g + c.s.st.c coord - I.mult coord / z j - I.AT c.s.y coord)
  rcases hco : coord with u | u | u
  · have hloadsF : s.loads = false := by rw [hload, hco]; rfl
    have hg0 : g = 0 := by simp [g, hloadsF]
    rw [hg0]
    simp [BlockInstance.gradPsi, BlockInstance.mult]
    have hm' : moved I c.trimmed.X c.params.h
        (fun a => r (coordNum I a)) (.inl u) = z j := by
      rw [← hco]; exact hmov
    rw [hm']; exact Or.inl rfl
  · have hloadsF : s.loads = false := by rw [hload, hco]; rfl
    have hg0 : g = 0 := by simp [g, hloadsF]
    rw [hg0]
    simp [BlockInstance.gradPsi, BlockInstance.mult]
    have hm' : moved I c.trimmed.X c.params.h
        (fun a => r (coordNum I a)) (.inr (.inl u)) = z j := by
      rw [← hco]; exact hmov
    rw [hm']; exact Or.inl rfl
  · have hloadsT : s.loads = true := by rw [hload, hco]; rfl
    have hg1 : g = costGrad (localC c i order) z j := by simp [g, hloadsT]
    rw [hg1]
    have hgrad : costGrad (localC c i order) z j =
        costGrad I.totalCost (Oracle.extendLoad (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i order z) u := by
      have hidx : order e' = j := Equiv.apply_symm_apply _ _
      rw [← hidx]
      exact Oracle.local_gradient (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le d.curvature i order z
        hzpos e' hco
    have hblock : Oracle.blockAt (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i = .inr (.inr (I.block u)) := by
      have hk := Oracle.fiber_key (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i e'
      rw [show Oracle.coordAt (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le e'.val = .inr (.inr u) from hco] at hk
      exact hk.symm
    -- Show costGrad I.totalCost agrees on extendLoad and loadOf (moved ...)
    have hext_eq : costGrad I.totalCost (Oracle.extendLoad (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i order z) u =
        costGrad I.totalCost (I.loadOf (moved I c.trimmed.X c.params.h (fun a => r (coordNum I a)))) u := by
      have hpos1 : Oracle.extendLoad (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i order z ∈ posOrthant :=
        Oracle.extendLoad_pos (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i order hzpos
      have hpos2 : I.loadOf (moved I c.trimmed.X c.params.h (fun a => r (coordNum I a))) ∈ posOrthant :=
        fun j' => Local.point_pos_with (coordNum I) c.hyp.pos hh hr (.inr (.inr j'))
      have hagree : ∀ j', I.block j' = I.block u →
          Oracle.extendLoad (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i order z j' =
          I.loadOf (moved I c.trimmed.X c.params.h (fun a => r (coordNum I a))) j' := by
        intro j' hj'
        have hmem : c.saddle.blk (coordNum I (.inr (.inr j'))) = i := by
          change blockNum I (blkOf I ((coordNum I).symm
            (coordNum I (.inr (.inr j'))))) = i
          rw [Equiv.symm_apply_apply]
          change blockNum I (.inr (.inr (I.block j')) : Fin I.m ⊕ Fin I.m ⊕ Fin I.K) = i
          rw [hj', ← hblock]
          exact Equiv.apply_symm_apply _ _
        unfold Oracle.extendLoad
        dsimp only
        simp only [Call.saddle] at hmem
        rw [dif_pos hmem]
        set idx : Fin l := order ⟨coordNum I (.inr (.inr j')), hmem⟩
        have hsymm : (order.symm idx).val = coordNum I (.inr (.inr j')) := by simp [idx]
        change z idx = Local.pointWith I (coordNum I) c.trimmed.X c.params.h r (.inr (.inr j'))
        rw [hz_eq idx, Local.point_eq_with (coordNum I) hh hr, hsymm]
        change c.trimmed.X ((coordNum I).symm (order.symm idx).val) *
            (1 + c.params.h * r (coordNum I (.inr (.inr j')))) = _
        rw [hsymm, Equiv.symm_apply_apply]
      -- Directional derivatives along e_u coincide because totalCost differs by a constant on other blocks
      have hD1 : DifferentiableAt ℝ I.totalCost
          (Oracle.extendLoad (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i order z) :=
        (contDiffAt_of_mem_posOrthant d.curvature hpos1).differentiableAt (by norm_num)
      have hD2 : DifferentiableAt ℝ I.totalCost
          (I.loadOf (moved I c.trimmed.X c.params.h (fun a => r (coordNum I a)))) :=
        (contDiffAt_of_mem_posOrthant d.curvature hpos2).differentiableAt (by norm_num)
      have hline (x : Fin I.J → ℝ) (hD : DifferentiableAt ℝ I.totalCost x) :
          HasDerivAt (fun t : ℝ => I.totalCost (x + t • Pi.single u (1 : ℝ)))
            (costGrad I.totalCost x u) 0 := by
        have ha : HasDerivAt (fun t : ℝ => x + t • Pi.single u (1 : ℝ)) (Pi.single u (1 : ℝ)) 0 := by
          simpa using ((hasDerivAt_id' (x := (0 : ℝ))).smul_const (Pi.single u (1 : ℝ))).const_add x
        have hF : HasFDerivAt I.totalCost (fderiv ℝ I.totalCost x) (x + (0 : ℝ) • Pi.single u (1 : ℝ)) := by
          simpa using hD.hasFDerivAt
        exact hF.comp_hasDerivAt 0 ha
      have hl1 := hline _ hD1
      have hl2 := hline _ hD2
      let x1 := Oracle.extendLoad (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i order z
      let x2 := I.loadOf (moved I c.trimmed.X c.params.h (fun a => r (coordNum I a)))
      let C1 := ∑ B' ∈ univ.erase (I.block u), I.cost B' x1
      let C2 := ∑ B' ∈ univ.erase (I.block u), I.cost B' x2
      have hdiff : (fun t : ℝ => I.totalCost (x1 + t • Pi.single u (1 : ℝ))) =
          fun t : ℝ => I.totalCost (x2 + t • Pi.single u (1 : ℝ)) + (C1 - C2) := by
        funext t
        have hB : I.cost (I.block u) (x1 + t • Pi.single u (1 : ℝ)) =
            I.cost (I.block u) (x2 + t • Pi.single u (1 : ℝ)) := by
          apply I.cost_local (I.block u)
          intro j' hj'
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact congrArg (· + t * (Pi.single u (1 : ℝ) : Fin I.J → ℝ) j') (hagree j' hj')
        have hO (x : Fin I.J → ℝ) : ∑ B' ∈ univ.erase (I.block u), I.cost B' (x + t • Pi.single u (1 : ℝ)) =
            ∑ B' ∈ univ.erase (I.block u), I.cost B' x := by
          apply sum_congr rfl
          intro B' hB'
          apply I.cost_local B'
          intro j' hj'
          have hne : j' ≠ u := fun h => (mem_erase.mp hB').1 (by rw [← hj', h])
          simp [Pi.single_eq_of_ne hne]
        unfold BlockInstance.totalCost
        rw [← Finset.sum_erase_add _ _ (mem_univ (I.block u)),
            ← Finset.sum_erase_add _ _ (mem_univ (I.block u)), hO x1, hO x2, hB]
        ring
      rw [hdiff] at hl1
      exact hl1.unique (hl2.add_const (C1 - C2))
    rw [hgrad, hext_eq]
    have hm' : moved I c.trimmed.X c.params.h (fun a => r (coordNum I a)) (.inr (.inr u)) = z j := by
      rw [← hco]; exact hmov
    simp only [BlockInstance.gradPsi, BlockInstance.mult, hm']

/-- On any load coordinate `u`, `costGrad (localC c i order)` at moved values equals
`costGrad I.totalCost` at `I.loadOf (Local.pointWith I (coordNum I) c.trimmed.X c.params.h r)`. -/
theorem localC_costGrad_eq_totalCost {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) {r : Fin c.saddle.N → ℝ} (hr : c.saddle.Dom r)
    (i : Fin c.saddle.q) {l : ℕ} (order : Fiber c.saddle i ≃ Fin l) (j : Fin l)
    {u : Fin I.J} (hu : (coordNum I).symm (order.symm j).val = .inr (.inr u)) :
    costGrad (localC c i order)
      (Oracle.movedValues (src c i order) (fun j' => r (order.symm j').val)) j =
      costGrad I.totalCost (I.loadOf (Local.pointWith I (coordNum I) c.trimmed.X c.params.h r)) u := by
  let e' : Fiber c.saddle i := order.symm j
  let s := src c i order
  let z := Oracle.movedValues s (fun j' => r (order.symm j').val)
  have hh := c.hyp.h_pos
  have hz_eq (j' : Fin l) : z j' = s.base j' * (1 + s.h * r (order.symm j').val) := by
    have h1 : 0 < 1 + s.h * r (order.symm j').val := by
      have := (div_lt_iff₀ hh).mp (hr (order.symm j').val)
      change 0 < 1 + c.params.h * r (order.symm j').val
      linarith
    change s.base j' * (if 0 < 1 + s.h * r (order.symm j').val then
      1 + s.h * r (order.symm j').val else 1) = _
    rw [if_pos h1]
  have hzpos : ∀ j', 0 < z j' := fun j' => by
    rw [hz_eq j']
    have := (div_lt_iff₀ hh).mp (hr (order.symm j').val)
    exact mul_pos (Oracle.source_base_pos c.hyp c.active.ipm.1.tau_pos.le i order j')
      (by change 0 < 1 + c.params.h * _; linarith)
  have hgrad : costGrad (localC c i order) z j =
      costGrad I.totalCost (Oracle.extendLoad (y := c.s.y) c.hyp
        c.active.ipm.1.tau_pos.le i order z) u := by
    have hidx : order e' = j := Equiv.apply_symm_apply _ _
    rw [← hidx]
    exact Oracle.local_gradient (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le d.curvature i order z
      hzpos e' hu
  have hblock : Oracle.blockAt (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i =
      .inr (.inr (I.block u)) := by
    have hk := Oracle.fiber_key (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i e'
    rw [show Oracle.coordAt (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le e'.val =
      .inr (.inr u) from hu] at hk
    exact hk.symm
  let x1 := Oracle.extendLoad (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i order z
  let x2 := I.loadOf (Local.pointWith I (coordNum I) c.trimmed.X c.params.h r)
  have hpos1 : x1 ∈ posOrthant :=
    Oracle.extendLoad_pos (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i order hzpos
  have hpos2 : x2 ∈ posOrthant := fun j' => Local.point_pos_with (coordNum I) c.hyp.pos hh hr (.inr (.inr j'))
  have hagree : ∀ j', I.block j' = I.block u → x1 j' = x2 j' := by
    intro j' hj'
    have hmem : c.saddle.blk (coordNum I (.inr (.inr j'))) = i := by
      change blockNum I (blkOf I ((coordNum I).symm
        (coordNum I (.inr (.inr j'))))) = i
      rw [Equiv.symm_apply_apply]
      change blockNum I (.inr (.inr (I.block j')) : Fin I.m ⊕ Fin I.m ⊕ Fin I.K) = i
      rw [hj', ← hblock]
      exact Equiv.apply_symm_apply _ _
    unfold x1 Oracle.extendLoad
    dsimp only
    simp only [Call.saddle] at hmem
    rw [dif_pos hmem]
    set idx : Fin l := order ⟨coordNum I (.inr (.inr j')), hmem⟩
    have hsymm : (order.symm idx).val = coordNum I (.inr (.inr j')) := by simp [idx]
    change z idx = Local.pointWith I (coordNum I) c.trimmed.X c.params.h r (.inr (.inr j'))
    rw [hz_eq idx, Local.point_eq_with (coordNum I) hh hr, hsymm]
    change c.trimmed.X ((coordNum I).symm (order.symm idx).val) *
        (1 + c.params.h * r (coordNum I (.inr (.inr j')))) = _
    rw [hsymm, Equiv.symm_apply_apply]
  have hD1 := (contDiffAt_of_mem_posOrthant d.curvature hpos1).differentiableAt (by norm_num)
  have hD2 := (contDiffAt_of_mem_posOrthant d.curvature hpos2).differentiableAt (by norm_num)
  have hline (x : Fin I.J → ℝ) (hD : DifferentiableAt ℝ I.totalCost x) :
      HasDerivAt (fun t : ℝ => I.totalCost (x + t • Pi.single u (1 : ℝ)))
        (costGrad I.totalCost x u) 0 := by
    have ha : HasDerivAt (fun t : ℝ => x + t • Pi.single u (1 : ℝ)) (Pi.single u (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id' (x := (0 : ℝ))).smul_const (Pi.single u (1 : ℝ))).const_add x
    have hF : HasFDerivAt I.totalCost (fderiv ℝ I.totalCost x)
        (x + (0 : ℝ) • Pi.single u (1 : ℝ)) := by
      simpa using hD.hasFDerivAt
    exact hF.comp_hasDerivAt 0 ha
  let C1 := ∑ B' ∈ univ.erase (I.block u), I.cost B' x1
  let C2 := ∑ B' ∈ univ.erase (I.block u), I.cost B' x2
  have hdiff : (fun t : ℝ => I.totalCost (x1 + t • Pi.single u (1 : ℝ))) =
      fun t : ℝ => I.totalCost (x2 + t • Pi.single u (1 : ℝ)) + (C1 - C2) := by
    funext t
    have hB : I.cost (I.block u) (x1 + t • Pi.single u (1 : ℝ)) =
        I.cost (I.block u) (x2 + t • Pi.single u (1 : ℝ)) := by
      apply I.cost_local (I.block u)
      intro j' hj'
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact congrArg (· + t * (Pi.single u (1 : ℝ) : Fin I.J → ℝ) j') (hagree j' hj')
    have hO (x : Fin I.J → ℝ) :
        ∑ B' ∈ univ.erase (I.block u), I.cost B' (x + t • Pi.single u (1 : ℝ)) =
        ∑ B' ∈ univ.erase (I.block u), I.cost B' x := by
      apply sum_congr rfl
      intro B' hB'
      apply I.cost_local B'
      intro j' hj'
      have hne : j' ≠ u := fun h => (mem_erase.mp hB').1 (by rw [← hj', h])
      simp [Pi.single_eq_of_ne hne]
    unfold BlockInstance.totalCost
    rw [← Finset.sum_erase_add _ _ (mem_univ (I.block u)),
        ← Finset.sum_erase_add _ _ (mem_univ (I.block u)), hO x1, hO x2, hB]
    ring
  have hl1 := hline x1 hD1
  rw [hdiff] at hl1
  exact hgrad.trans (hl1.unique ((hline x2 hD2).add_const (C1 - C2)))

/-- `localC c i order` is nonnegative on positive local points. -/
theorem localC_nonneg {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (i : Fin c.saddle.q) {l : ℕ} (order : Fiber c.saddle i ≃ Fin l)
    {z : Fin l → ℝ} (hz : z ∈ posOrthant) : 0 ≤ localC c i order z := by
  unfold localC Oracle.localCost
  split
  · exact le_rfl
  · exact le_rfl
  · rename_i B _
    exact I.cost_nonneg B _ fun u =>
      (Oracle.extendLoad_pos (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le i order hz u).le

/-! ## `List.foldl` of `List.set` over disjoint writes -/

theorem foldl_set_length {A : Type} (ws : List (ℕ × A)) (b : List A) :
    (ws.foldl (fun acc p => acc.set p.1 p.2) b).length = b.length := by
  induction ws generalizing b with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons, ih, List.length_set]

theorem foldl_set_getElem_of_not_mem {A : Type} (ws : List (ℕ × A)) (b : List A)
    {k : ℕ} (hk : k < b.length) (hnot : ∀ p ∈ ws, p.1 ≠ k) :
    (ws.foldl (fun acc p => acc.set p.1 p.2) b)[k]'(by rw [foldl_set_length]; exact hk) = b[k] := by
  induction ws generalizing b with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    have hne : p.1 ≠ k := hnot p (List.mem_cons_self ..)
    have hnot' : ∀ q ∈ ps, q.1 ≠ k := fun q hq => hnot q (List.mem_cons_of_mem p hq)
    rw [ih (b.set p.1 p.2) (by rw [List.length_set]; exact hk) hnot',
      List.getElem_set_ne hne]

theorem foldl_set_getElem_of_mem_unique {A : Type} (ws : List (ℕ × A)) (b : List A)
    {k : ℕ} {v : A} (hk : k < b.length)
    (hmem : (k, v) ∈ ws) (huniq : ∀ p ∈ ws, p.1 = k → p.2 = v) :
    (ws.foldl (fun acc p => acc.set p.1 p.2) b)[k]'(by rw [foldl_set_length]; exact hk) = v := by
  induction ws generalizing b with
  | nil => cases hmem
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | htail
    · by_cases hagain : ∃ q ∈ ps, q.1 = k
      · obtain ⟨q, hqm, hqk⟩ := hagain
        have hqv : q.2 = v := huniq q (List.mem_cons_of_mem _ hqm) hqk
        have hqeq : q = (k, v) := Prod.ext hqk hqv
        exact ih (b.set k v) (by rw [List.length_set]; exact hk) (hqeq ▸ hqm)
          (fun r hr => huniq r (List.mem_cons_of_mem _ hr))
      · have hnot : ∀ q ∈ ps, q.1 ≠ k := fun q hqm hqk => hagain ⟨q, hqm, hqk⟩
        rw [foldl_set_getElem_of_not_mem ps (b.set k v) (by rw [List.length_set]; exact hk) hnot,
          List.getElem_set_self]
    · exact ih (b.set p.1 p.2) (by rw [List.length_set]; exact hk) htail
        (fun r hr => huniq r (List.mem_cons_of_mem _ hr))

theorem foldl_blocks_length {A : Type} (is : List ℕ) (W : ℕ → List (ℕ × A)) (b : List A) :
    (is.foldl (fun bank i => (W i).foldl (fun acc p => acc.set p.1 p.2) bank) b).length =
      b.length := by
  induction is generalizing b with
  | nil => rfl
  | cons i rest ih =>
    rw [List.foldl_cons, ih, foldl_set_length]

theorem foldl_blocks_getElem_of_not_mem {A : Type} (is : List ℕ) (W : ℕ → List (ℕ × A))
    (b : List A) {k : ℕ} (hk : k < b.length)
    (hnot : ∀ i ∈ is, ∀ p ∈ W i, p.1 ≠ k) :
    (is.foldl (fun bank i => (W i).foldl (fun acc p => acc.set p.1 p.2) bank) b)[k]'(by
        rw [foldl_blocks_length]; exact hk) = b[k] := by
  induction is generalizing b with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (by rw [foldl_set_length]; exact hk) (fun j hj => hnot j (List.mem_cons_of_mem _ hj)),
      foldl_set_getElem_of_not_mem _ _ hk (hnot i (List.mem_cons_self ..))]

theorem foldl_blocks_getElem_unique {A : Type} {q : ℕ} (W : ℕ → List (ℕ × A)) (b : List A)
    {i₀ k : ℕ} {v : A} (hi₀ : i₀ < q) (hk : k < b.length)
    (hmem : (k, v) ∈ W i₀)
    (huniq_in : ∀ p ∈ W i₀, p.1 = k → p.2 = v)
    (huniq_out : ∀ i < q, i ≠ i₀ → ∀ p ∈ W i, p.1 ≠ k) :
    ((List.range q).foldl (fun bank i => (W i).foldl (fun acc p => acc.set p.1 p.2) bank) b)[k]'(by
        rw [foldl_blocks_length]; exact hk) = v := by
  have hsplit : List.range q =
      List.range i₀ ++ [i₀] ++ (List.range (q - (i₀ + 1))).map (· + (i₀ + 1)) := by
    have hq : q = (i₀ + 1) + (q - (i₀ + 1)) := by omega
    conv_lhs => rw [hq]
    rw [List.range_add, List.range_succ]
    simp [Nat.add_comm]
  have hfold : (List.range q).foldl
        (fun bank i => (W i).foldl (fun acc p => acc.set p.1 p.2) bank) b =
      ((List.range (q - (i₀ + 1))).map (· + (i₀ + 1))).foldl
        (fun bank i => (W i).foldl (fun acc p => acc.set p.1 p.2) bank)
        ((W i₀).foldl (fun acc p => acc.set p.1 p.2)
          ((List.range i₀).foldl
            (fun bank i => (W i).foldl (fun acc p => acc.set p.1 p.2) bank) b)) := by
    rw [hsplit, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  set b₁ := (List.range i₀).foldl (fun bank i => (W i).foldl (fun acc p => acc.set p.1 p.2) bank) b
  have hb₁ : k < b₁.length := by rw [foldl_blocks_length]; exact hk
  set b₂ := (W i₀).foldl (fun acc p => acc.set p.1 p.2) b₁
  have hb₂ : k < b₂.length := by rw [foldl_set_length]; exact hb₁
  have h1 : (((List.range (q - (i₀ + 1))).map (· + (i₀ + 1))).foldl
      (fun bank i => (W i).foldl (fun acc p => acc.set p.1 p.2) bank) b₂)[k]'(by
        rw [foldl_blocks_length]; exact hb₂) = v := by
    rw [foldl_blocks_getElem_of_not_mem _ _ b₂ hb₂]
    · exact foldl_set_getElem_of_mem_unique (W i₀) b₁ hb₁ hmem huniq_in
    · intro i hi
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hi
      rw [List.mem_range] at hm
      exact huniq_out _ (by omega) (by omega)
  simpa only [hfold] using h1

/-! ## Sentinel rejection in `PrimalTable.residual` -/

theorem sentinel_residual_gt {S : SaddleSystem} {D K n V : ℕ} {t : Trial S D K}
    (hn : 0 < n) (P : PrimalTable) (hp : P.Rep S n) (z : Mutable)
    (hlive : (∑ a, |(observe S n z).1 a|) + ∑ j, |(observe S n z).2 j| < cutoff t.U)
    (fs : List Parts) (e : Fin S.N)
    (hsent : Storage.read fs e.val = (V, 0))
    (hV : t.η + 6 * cutoff t.U + 1 ≤ (V : ℝ) / n) :
    FinalCheck.tolerance t <
      |value n (P.residual n (truncateReal n S.mu) z fs e.val)| := by
  let r := (observe S n z).1
  let v := (observe S n z).2
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1n : 1 / (n : ℝ) ≤ 1 := (div_le_one hnR).mpr (by exact_mod_cast hn)
  have hcut1 : 1 ≤ cutoff t.U := by
    unfold cutoff
    linarith [t.initial.one_le]
  have hvsum : ∑ j, |v j| < cutoff t.U := by
    have : 0 ≤ ∑ a, |r a| := sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hre : |r e| < cutoff t.U := by
    have h1 := single_le_sum (f := fun a => |r a|) (fun _ _ => abs_nonneg _) (mem_univ e)
    have h2 : 0 ≤ ∑ j, |v j| := sum_nonneg fun _ _ => abs_nonneg _
    linarith
  -- Bound the dot term
  have hdot : |Residual.squaredValue n (Residual.rowDot (P.rowInput z e.val))| ≤
      2 * cutoff t.U := by
    rw [P.row_dot_value hp z e]
    calc |∑ j, value n (truncateReal n (S.M e j)) * v j|
        ≤ ∑ j, |value n (truncateReal n (S.M e j)) * v j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, 2 * |v j| := by
          apply sum_le_sum
          intro j _
          rw [abs_mul]
          have hM : |S.M e j| ≤ 1 :=
            (single_le_sum (f := fun a => |S.M a j|) (fun _ _ => abs_nonneg _) (mem_univ e)).trans
              (S.col_sum j)
          have htr := (truncateReal_bound hn (S.M e j)).2
          have hval : |value n (truncateReal n (S.M e j))| ≤ 2 := by
            have := abs_sub_le (value n (truncateReal n (S.M e j))) (S.M e j) 0
            simp only [sub_zero] at this
            linarith
          exact mul_le_mul_of_nonneg_right hval (abs_nonneg _)
      _ = 2 * ∑ j, |v j| := by rw [← mul_sum]
      _ ≤ 2 * cutoff t.U := by linarith
  -- Bound the μ * H(r) term
  have hmuH : |FixedGrid.value n (truncateReal n S.mu) *
      FixedGrid.value n (Dyadic.forward n (Storage.read z.1.1 e.val))| ≤ 4 * cutoff t.U := by
    have hμ : |value n (truncateReal n S.mu)| ≤ 2 := by
      have h1 : |S.mu| ≤ 1 := by rw [abs_of_pos S.mu_pos]; exact S.mu_le_one
      have h2 := (truncateReal_bound hn S.mu).2
      have := abs_sub_le (value n (truncateReal n S.mu)) S.mu 0
      simp only [sub_zero] at this
      linarith
    have hfwd : |value n (Dyadic.forward n (Storage.read z.1.1 e.val))| ≤ 2 * cutoff t.U := by
      have h1 := BlockFlow.Gen.BregGrid.forward_error hn (Storage.read z.1.1 e.val)
      have h2 : |BlockFlow.H (FixedGrid.value n (Storage.read z.1.1 e.val))| ≤ |r e| :=
        BlockFlow.abs_H_le_abs _
      have := abs_sub_le (value n (Dyadic.forward n (Storage.read z.1.1 e.val)))
        (BlockFlow.H (value n (Storage.read z.1.1 e.val))) 0
      simp only [sub_zero] at this
      linarith
    rw [abs_mul]
    calc |FixedGrid.value n (truncateReal n S.mu)| *
          |FixedGrid.value n (Dyadic.forward n (Storage.read z.1.1 e.val))|
        ≤ 2 * (2 * cutoff t.U) := mul_le_mul hμ hfwd (abs_nonneg _) (by norm_num)
      _ = 4 * cutoff t.U := by ring
  -- Combine with downGrid_error
  set y := primalRawEstimate n (truncateReal n S.mu) (Storage.read fs e.val)
    (Storage.read z.1.1 e.val) (Residual.rowDot (P.rowInput z e.val)) with hyd
  have hsq : Residual.squaredValue n y = (V : ℝ) / n -
      Residual.squaredValue n (Residual.rowDot (P.rowInput z e.val)) +
      FixedGrid.value n (truncateReal n S.mu) *
        FixedGrid.value n (Dyadic.forward n (Storage.read z.1.1 e.val)) := by
    rw [hyd, primalRawEstimate_value hn, hsent]
    simp [FixedGrid.value, raw]
  have hdg := downGrid_error hn y
  have htol : FinalCheck.tolerance t ≤ t.η := by
    unfold FinalCheck.tolerance FinalCheck.toleranceHalf
    linarith [FinalCheck.slack_nonneg t]
  have hlow : FinalCheck.tolerance t < value n (downGrid n y) := by
    have h1 := (abs_lt.mp hdg).1
    have h2 := (abs_le.mp hdot).2
    have h3 := (abs_le.mp hmuH).1
    linarith
  exact hlow.trans_le (le_abs_self _)

end BlockFlow.Word.Residual.Math
