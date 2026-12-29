import BlockFlow.Ipm.Nonlinear.Refine.LocalProgress

/-!
# Uniform regularity for nonlinear block response search

Paper §5.2. Restricted responses have a common progress bound,
therefore their coordinatewise neighborhoods are interior and the
nonlinear saddle gradient has a common Lipschitz modulus.
-/

namespace BlockFlow.Ipm.Nonlinear.Refine

open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Ipm.Saddle
open BlockFlow.Gen.Curvature Finset

-- Sketch: Apply the J pairing at the restricted response and zero.
theorem response_progress_with {I : BlockInstance} {X : I.Coord → ℝ} (y : I.Row → ℝ) (st : I.Stage)
    (cuts : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}
    (hyp : Hyp I X cuts (costGrad I.totalCost) h α mu) (hτ : 0 ≤ st.tau)
    {U s k : ℝ}
    {rs : Fin (Fintype.card I.Coord) → ℝ}
    {vs : Fin (Fintype.card (Fin cuts.length ⊕ Fin I.J)) → ℝ}
    (hu : Initial (systemWith X y st (costGrad I.totalCost) cuts eC eP eB hyp hτ) rs vs U)
    (hs : ∀ c, ∑ j, |(systemWith X y st (costGrad I.totalCost) cuts eC eP eB hyp hτ).M c j| ≤ s)
    (hs0 : 0 ≤ s)
    (hk : ∀ i, ((systemWith X y st (costGrad I.totalCost) cuts eC eP eB hyp hτ).blockDim i : ℝ) ≤ k)
    (hk0 : 0 ≤ k)
    {r : Fin (Fintype.card I.Coord) → ℝ}
    {v : Fin (Fintype.card (Fin cuts.length ⊕ Fin I.J)) → ℝ}
    {i : Fin (Fintype.card (Fin I.m ⊕ Fin I.m ⊕ Fin I.K))}
    {w : Fin (Fintype.card I.Coord) → ℝ}
    (hr : (systemWith X y st (costGrad I.totalCost) cuts eC eP eB hyp hτ).Dom r)
    (hreg : (∑ c, |r c|) + ∑ j, |v j| < cutoff U)
    (hw : (systemWith X y st (costGrad I.totalCost) cuts eC eP eB hyp hτ).IsBlockResponse r v i w) :
    let S := systemWith X y st (costGrad I.totalCost) cuts eC eP eB hyp hτ
    I.Jmeas (costGrad I.totalCost) st X (Local.pointWith I eC X h (BlockSolver.restrict S i w)) ≤
      α * h^2 * localPairBound U s k := by
  let S := systemWith X y st (costGrad I.totalCost) cuts eC eP eB hyp hτ
  let z := BlockSolver.restrict S i w
  have hzdom : S.Dom z := restrict_domain hw.1
  have hzero : ∀ c : Fin (Fintype.card I.Coord), -1 / h < (0 : Fin (Fintype.card I.Coord) → ℝ) c := by
    intro c
    exact div_neg_of_neg_of_pos (by norm_num) hyp.h_pos
  have hz : moved I X h (fun d => (0 : Fin (Fintype.card I.Coord) → ℝ) (eC d)) = X := by
    funext d
    simp [moved]
  have hp := pairing_eq_J_with (eC := eC) (eP := eP) (eB := eB) (X := X) (y := y) (st := st)
    (gC := costGrad I.totalCost) (hyp := hyp) (hτ := hτ) z 0 hzdom hzero hz
  have hp' : (∑ c, (S.F z c - S.F 0 c) * z c) =
      I.Jmeas (costGrad I.totalCost) st X (Local.pointWith I eC X h z) / (α * h^2) := by
    have h0 (j : Fin (Fintype.card I.Coord)) : (0 : Fin (Fintype.card I.Coord) → ℝ) j = 0 := rfl
    convert hp using 1
    · apply sum_congr rfl
      intro c _
      rw [h0, sub_zero]
      rfl
    · rfl
  have hb : (∑ c, (S.F z c - S.F 0 c) * z c) ≤ localPairBound U s k :=
    response_pairing_bound hu hs hs0 hk hk0 hr hreg hw
  rw [hp'] at hb
  have hn := (div_le_iff₀ (mul_pos hyp.α_pos (pow_pos hyp.h_pos 2))).mp hb
  change I.Jmeas _ _ _ (Local.pointWith I eC X h z) ≤ _
  linear_combination hn

/-- `response_progress_with` in the arbitrary numbering. -/
theorem response_progress {I : BlockInstance} {X : I.Coord → ℝ} (y : I.Row → ℝ) (st : I.Stage)
    (cuts : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X cuts (costGrad I.totalCost) h α mu) (hτ : 0 ≤ st.tau)
    {U s k : ℝ}
    {rs : Fin (Fintype.card I.Coord) → ℝ}
    {vs : Fin (Fintype.card (Fin cuts.length ⊕ Fin I.J)) → ℝ}
    (hu : Initial (system X y st (costGrad I.totalCost) cuts hyp hτ) rs vs U)
    (hs : ∀ c, ∑ j, |(system X y st (costGrad I.totalCost) cuts hyp hτ).M c j| ≤ s)
    (hs0 : 0 ≤ s)
    (hk : ∀ i, ((system X y st (costGrad I.totalCost) cuts hyp hτ).blockDim i : ℝ) ≤ k)
    (hk0 : 0 ≤ k)
    {r : Fin (Fintype.card I.Coord) → ℝ}
    {v : Fin (Fintype.card (Fin cuts.length ⊕ Fin I.J)) → ℝ}
    {i : Fin (Fintype.card (Fin I.m ⊕ Fin I.m ⊕ Fin I.K))}
    {w : Fin (Fintype.card I.Coord) → ℝ}
    (hr : (system X y st (costGrad I.totalCost) cuts hyp hτ).Dom r)
    (hreg : (∑ c, |r c|) + ∑ j, |v j| < cutoff U)
    (hw : (system X y st (costGrad I.totalCost) cuts hyp hτ).IsBlockResponse r v i w) :
    let S := system X y st (costGrad I.totalCost) cuts hyp hτ
    I.Jmeas (costGrad I.totalCost) st X (Local.point I X h (BlockSolver.restrict S i w)) ≤
      α * h^2 * localPairBound U s k :=
  response_progress_with (eC := Fintype.equivFin _) (eP := Fintype.equivFin _) (eB := Fintype.equivFin _)
    y st cuts hyp hτ hu hs hs0 hk hk0 hr hreg hw

-- Sketch: The barrier ratio bound gives a lower bound on 1+hr.
-- The selected radius loses at most 1/(24L) of that margin.
theorem interior_of_progress {I : BlockInstance} {X : I.Coord → ℝ} {st : I.Stage}
    {L h B : ℝ} (hc : CurvatureBound L I.totalCost) (ht : 0 < st.tau)
    (hx : I.Pos X) (hh : 0 < h) (hB : 0 ≤ B)
    {w r : Local.Index I → ℝ} (hw : ∀ c, -1 / h < w c)
    (hj : I.Jmeas (costGrad I.totalCost) st X (Local.point I X h w) ≤ B)
    (hr : ∀ c, |r c - w c| ≤ Local.radius h L B) :
    ∀ c, -1 / h < r c := by
  intro c
  let j := (Fintype.equivFin I.Coord).symm c
  have hpos := Local.point_pos hx hh hw
  have hratio := (ratio_bounds_of_progress hc st ht hx hpos hj j).2
  have hxle := (div_le_iff₀ (hpos j)).mp hratio
  rw [Local.point_eq hh hw] at hxle
  have he : (Fintype.equivFin I.Coord) j = c := Equiv.apply_symm_apply _ _
  rw [he] at hxle
  have hfac : 1 ≤ (B + 2) * (1 + h * w c) := by
    apply le_of_mul_le_mul_right _ (hx j)
    convert hxle using 1 <;> ring
  have hL : 1 ≤ L := hc.1
  have hδ := (abs_le.mp (hr c)).1
  have hstep : (B + 2) * h * Local.radius h L B ≤ 1 / 2 := by
    unfold Local.radius
    have hh' := hh.ne'
    have hL' : L ≠ 0 := by linarith
    have hB' : B + 2 ≠ 0 := by linarith
    field_simp [hh', hL', hB']
    nlinarith
  have hd := mul_le_mul_of_nonneg_left hδ (show 0 ≤ (B + 2) * h by positivity)
  have hpos' : 0 < (B + 2) * (1 + h * r c) := by nlinarith only [hd, hfac, hstep]
  have hm : 0 < 1 + h * r c := pos_of_mul_pos_right hpos' (by linarith)
  rw [div_lt_iff₀ hh]
  nlinarith

/-- `interior_of_progress` in any numbering. -/
theorem interior_of_progress_with {I : BlockInstance} {X : I.Coord → ℝ} {st : I.Stage}
    {eC : CoordNum I} {L h B : ℝ} (hc : CurvatureBound L I.totalCost) (ht : 0 < st.tau)
    (hx : I.Pos X) (hh : 0 < h) (hB : 0 ≤ B)
    {w r : Local.Index I → ℝ} (hw : ∀ c, -1 / h < w c)
    (hj : I.Jmeas (costGrad I.totalCost) st X (Local.pointWith I eC X h w) ≤ B)
    (hr : ∀ c, |r c - w c| ≤ Local.radius h L B) :
    ∀ c, -1 / h < r c := by
  intro c
  rw [Local.pointWith_eq] at hj
  have := interior_of_progress hc ht hx hh hB (w := fun d => w (perm eC d))
    (r := fun d => r (perm eC d)) (fun _ => hw _) hj (fun _ => hr _) ((perm eC).symm c)
  simpa using this

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap)

/-- A uniform progress budget for the restricted block-response move. -/
noncomputable def blockProgress (k : ℕ) : ℝ :=
  c.params.alpha * c.params.h^2 * localPairBound (initialBound c) (2 * overlap + 1) k

noncomputable def blockRadius (k : ℕ) : ℝ := Local.radius c.params.h d.L (blockProgress c k)

noncomputable def blockLip (k : ℕ) : ℝ :=
  Local.lip I c.params.alpha d.L (blockProgress c k) (baseCost c)

-- Sketch: All public budget factors are nonnegative.
theorem blockProgress_nonneg (k : ℕ) : 0 ≤ blockProgress c k := by
  have hU : 0 ≤ initialBound c := by linarith [initialBound_one c]
  have hα := c.hyp.α_pos
  unfold blockProgress localPairBound rate responseBound cutoff
  positivity

-- Sketch: Apply the rate/response progress theorem to the native system,
-- and use the same explicit local smoothness estimate as for the
-- regularized saddle solution.
theorem call_regular (k : ℕ) (hk : BlockWidth I k)
    {r v} {i : Fin c.saddle.q} {w : Fin c.saddle.N → ℝ}
    (hr : c.saddle.Dom r)
    (hreg : (∑ c, |r c|) + ∑ j, |v j| < cutoff (initialBound c))
    (hw : c.saddle.IsBlockResponse r v i w) :
    BlockSolver.Regular c.saddle i w (blockRadius c k) (blockLip c k) := by
  obtain ⟨rs, vs, hsol, hu⟩ := call_initial c
  have hrow := system_rowSupport_with (X := c.trimmed.X) (y := c.s.y) (st := c.s.st) (gC := costGrad I.totalCost)
    (eC := Ipm.Saddle.coordNum I) (eP := Ipm.Saddle.cutNum I c.cuts.length) (eB := Ipm.Saddle.blockNum I) (hyp := c.hyp)
    (hτ := c.active.ipm.1.tau_pos.le) c.reply.property.overlap
  have hdim := system_blockDim_with (eC := Ipm.Saddle.coordNum I) (eP := Ipm.Saddle.cutNum I c.cuts.length)
      (eB := Ipm.Saddle.blockNum I) c.s.y c.s.st c.hyp c.active.ipm.1.tau_pos.le hk
  have hj := response_progress_with (s := (2 * overlap + 1 : ℝ)) (k := (k : ℝ)) c.s.y c.s.st c.cuts c.hyp c.active.ipm.1.tau_pos.le hu
    (fun j => by simpa using hrow.mass j) (by positivity)
    (fun j => by exact_mod_cast hdim j) (by positivity) hr hreg hw
  have hdom := restrict_domain (i := i) hw.1
  have hb := blockProgress_nonneg c k
  have hα := c.hyp.α_pos
  have hh := c.hyp.h_pos
  have hL := zero_lt_one.trans_le d.curvature.1
  have he := d.eps_pos
  have hg : 0 ≤ baseCost c := by unfold baseCost; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold blockRadius Local.radius
    positivity
  · unfold blockLip Local.lip Local.modulus Local.growth
    positivity
  · intro z hz
    exact interior_of_progress_with d.curvature c.active.ipm.1.tau_pos c.hyp.pos hh hb hdom hj hz
  · intro z hz hclose ε hdist j
    exact Local.F_local_with d.curvature c.active.ipm.1.tau_pos c.hyp hb hg (baseCost_le c)
      hdom hj z hz hclose ε hdist j

end BlockFlow.Ipm.Nonlinear.Refine
