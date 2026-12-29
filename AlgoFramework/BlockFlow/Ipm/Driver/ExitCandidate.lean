import BlockFlow.Ipm.Driver.Facts
import BlockFlow.Ipm.Exit
import BlockFlow.Ipm.Start

/-!
# L6: exit service at a sufficiently accurate objective stage

Paper §6, "Exact balance" and "Prices". The maximum spanning forest
and its balance correction exist by the L1 forest-routing lemmas.
A3e1 puts the corrected flow strictly inside its bounds; consequently
its group loads are positive. Convexity on the closed nonnegative
orthant and the gradient at these positive loads give a subgradient
valid even against comparison points on the boundary. For linear cost,
A3e3 supplies the certificate gap of the exit contract.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Start BlockFlow.Ipm.Loop BlockFlow.Ipm.Certificate
open BlockFlow.Ipm.Exit BlockFlow.Gen.ForestRouting BlockFlow.Gen.Curvature

variable {I : BlockInstance}

/-- At positive loads, the cost derivative is a subgradient on the entire
closed nonnegative orthant. -/
-- Sketch: For nonnegative w, restrict the convex cost to the segment
-- from positive z to w. The directional derivative at 0 is bounded
-- above by the secant slope to 1.
theorem subgradient_at_positive {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    (hgrad : Center.HasCostGrad I gC) {z : Fin I.J → ℝ} (hz : ∀ j, 0 < z j) :
    Subgradient I gC z := by
  refine ⟨fun j => (hz j).le, fun w hw => ?_⟩
  let γ : ℝ →ᵃ[ℝ] (Fin I.J → ℝ) := AffineMap.lineMap z w
  have hmem : Set.Icc (0 : ℝ) 1 ⊆ γ ⁻¹' Nonneg I.J := by
    intro t ht
    have ht0 := ht.1
    have ht1 := ht.2
    intro j
    simp only [γ, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (by linarith) (hz j).le) (mul_nonneg ht0 (hw j))
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t => I.totalCost (γ t)) :=
    ((Center.totalCost_convex I).comp_affineMap γ).subset hmem (convex_Icc _ _)
  have hline : HasDerivAt (fun t : ℝ => γ t) (w - z) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => t • (w - z)) (w - z) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (w - z)
    simpa [γ, AffineMap.lineMap_apply_module'] using hlin.add_const z
  have hcost : HasFDerivAt I.totalCost (Gen.AffineCenter.dotCLM (gC z)) (γ 0) := by
    simpa [γ, AffineMap.lineMap_apply_module'] using hgrad z hz
  have hderiv : HasDerivAt (fun t => I.totalCost (γ t))
      ((Gen.AffineCenter.dotCLM (gC z)) (w - z)) 0 := by
    simpa [Function.comp_def] using hcost.comp_hasDerivAt 0 hline
  have hle := hconv.le_slope_of_hasDerivAt (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
    (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) (by norm_num : (0 : ℝ) < 1) hderiv
  have hslope : slope (fun t => I.totalCost (γ t)) 0 1 = I.totalCost w - I.totalCost z := by
    simp [slope_def_field, γ, AffineMap.lineMap_apply_module']
  rw [hslope, Gen.AffineCenter.dotCLM_apply] at hle
  simp only [Pi.sub_apply] at hle
  linarith

/-- At a sufficiently accurate c=0 stage with linear cost, the exit
service can produce a result meeting the exact mathematical contract. -/
-- Sketch: Choose center/prices by Lemma 2.1, then a maximum spanning
-- forest and its unique balance correction. A3e3 gives the gap and
-- feasibility; A3e1 ensures strict feasibility, hence positive loads
-- and a globally valid tangent certificate.
theorem linear_exit_exists {L : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    {ε ξ δ R : ℝ} (hm : 1 ≤ (I.m : ℝ)) {s : IpmState I}
    (hinv : IpmInv I (costGrad I.totalCost) ε s) (hΓ : s.Γ ≤ ξ ^ 2)
    (hc : ∀ i, s.st.c i = 0)
    (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / (100 * ((I.m : ℝ) + 1))) (hδ : 0 < δ)
    (hR : 1 ≤ R) (hcapR : ∀ e, I.cap e ≤ R) (hcoefR : ∀ e, |I.coeff e| ≤ R)
    (hXsR : ∀ Xs, Center.IsCenter I s.st Xs → ∀ i, 1 / R ≤ Xs i)
    (hξδ : 10000 * (I.m : ℝ) ^ 3 * R ^ 3 * ξ ≤ δ * s.st.tau / 8) :
    ∃ out : ExitResult I, ExitOK (costGrad I.totalCost) δ s.st.tau out := by
  obtain ⟨⟨Xs, hXs⟩, hy⟩ := center_facts hinv
  obtain ⟨ys, hys⟩ := hy _ hXs
  obtain ⟨F, hF⟩ := exists_maxSpanningForest I.G
    (fun e => min (I.flowOf s.X e) (I.slackOf s.X e))
  obtain ⟨x, hx⟩ := exit_route_exists hXs.1 F hF
  have hτ := hinv.1.tau_pos
  have hgap := exit_gap hcurv w hlin hm s hinv hΓ hτ hc hξ0 hξ hδ hR hXs hys
    hcapR hcoefR (hXsR Xs hXs) hξδ F hF x hx
  have hg : costGrad I.totalCost = fun _ => w := funext hlin
  let fhat : Fin I.m → ℝ := fun e => blend s.X e + x e + I.lower e
  let out : ExitResult I := ⟨fhat, CenterGap.vertexPrices I s.y s.st.tau⟩
  change I.Feasible fhat ∧ I.objective fhat -
    certificateValue I (fun _ => w) fhat out.price ≤ I.nu / s.st.tau + δ / 8 at hgap
  rw [← hg] at hgap
  have hξ10 : ξ ≤ 1 / 10 := hξ.trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hclose := close_of_J hcurv s.st hτ hXs.2.1 hinv.2.1 hξ0 hξ10
    ((hinv.2.2.2.2.2.2 Xs hXs).trans hΓ)
  have hbal := exit_balance hXs.1 hXs.2.1 hinv.2.1 hξ0 hξ hclose F hF x hx
  have hstrict : I.StrictlyFeasible fhat := by
    refine ⟨fun e => ?_, hgap.1.2⟩
    have hb := hbal.2.2 e
    unfold BlockInstance.cap at hb
    change I.lower e < blend s.X e + x e + I.lower e ∧
      blend s.X e + x e + I.lower e < I.upper e
    constructor <;> linarith [hb.1, hb.2]
  have hload : ∀ j, 0 < I.load fhat j := fun j => liftStart_pos hstrict (.inr (.inr j))
  exact ⟨out, hgap.1, subgradient_at_positive hinv.1.grad hload, hgap.2⟩

end BlockFlow.Ipm.Driver
