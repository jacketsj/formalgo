import BlockFlow.Ipm.Balance

/-!
# L6: perturbation stability of a fixed forest repair

Paper §8 rounds the blended edge values before the exact
forest correction. Repairing the original and the rounded
blends on the same spanning forest preserves the target
inflow, and changes the resulting balanced flow by at most
(m+1) times the maximum perturbation of an edge. This bound
uses fundamental cuts, independent of the weights used to
choose the forest.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen.ForestRouting Finset

variable {n m : ℕ}

-- Sketch: Express subtraction as addition of a scalar multiple.
private theorem inflow_sub (G : Digraph n m) (f g : Fin m → ℝ) (v : Fin n) :
    G.inflow (f - g) v = G.inflow f v - G.inflow g v := by
  have heq : f - g = f + (-1 : ℝ) • g := by
    funext e
    simp [sub_eq_add_neg]
  rw [heq, G.inflow_add, G.inflow_smul]
  ring

/-- Any forest repair makes the blended flow exactly balanced. -/
-- Sketch: Add the repair inflow to the original inflow.
theorem repaired_inflow (G : Digraph n m) {F : Finset (Fin m)} {b : Fin n → ℝ}
    {f x : Fin m → ℝ} (hx : Routes G F (fun v => b v - G.inflow f v) x) :
    G.inflow (f + x) = b := by
  funext v
  rw [G.inflow_add, congr_fun hx.2 v]
  ring

/-- A spanning forest can repair an arbitrary perturbation of a
previously repairable blend, at the same target inflow. -/
-- Sketch: The existing balanced flow minus the new blend supplies a
-- feasible inflow witness for the new repair demand.
theorem repair_exists_perturbed (G : Digraph n m) {F : Finset (Fin m)}
    (hF : IsForest G F) (hspan : Spans G F)
    {b : Fin n → ℝ} {f g x : Fin m → ℝ}
    (hx : Routes G F (fun v => b v - G.inflow f v) x) :
    ∃ y : Fin m → ℝ, Routes G F (fun v => b v - G.inflow g v) y := by
  have hbal := repaired_inflow G hx
  have hd : ZeroSumPerComponent G (fun v => b v - G.inflow g v) := by
    apply (zeroSumPerComponent_iff_exists_inflow G _).mpr
    refine ⟨f + x - g, ?_⟩
    funext v
    rw [inflow_sub, hbal]
  exact (exists_unique_routes G hF hspan hd).exists

/-- The repaired flow is Lipschitz in its input blend on a fixed forest. -/
-- Sketch: The difference of the repairs routes the inflow of f−g
-- and vanishes off the forest. Each fundamental cut has at most m
-- crossing edges, so every correction difference is at most mη.
theorem repair_perturbation (G : Digraph n m) {F : Finset (Fin m)}
    (hF : IsForest G F) {b : Fin n → ℝ} {f g x y : Fin m → ℝ}
    (hx : Routes G F (fun v => b v - G.inflow f v) x)
    (hy : Routes G F (fun v => b v - G.inflow g v) y)
    {η : ℝ} (hη : 0 ≤ η) (hfg : ∀ e, |g e - f e| ≤ η) :
    ∀ e, |(g e + y e) - (f e + x e)| ≤ ((m : ℝ) + 1) * η := by
  have hroute : Routes G F (G.inflow (f - g)) (y - x) := by
    constructor
    · intro e he
      simp [hy.1 e he, hx.1 e he]
    · funext v
      rw [inflow_sub, inflow_sub, congr_fun hy.2 v, congr_fun hx.2 v]
      ring
  have hdiff (e : Fin m) : |y e - x e| ≤ (m : ℝ) * η := by
    by_cases he : e ∈ F
    · have hd := abs_route_le_fundamentalCut G hF he hroute rfl
      change |y e - x e| ≤ ∑ i with G.Crosses (fundamentalCut G F e) i, |f i - g i| at hd
      calc
        _ ≤ ∑ i with G.Crosses (fundamentalCut G F e) i, |f i - g i| := hd
        _ ≤ ∑ i with G.Crosses (fundamentalCut G F e) i, η :=
          sum_le_sum (fun i _ => by rw [abs_sub_comm]; exact hfg i)
        _ ≤ ∑ _i : Fin m, η := sum_le_univ_sum_of_nonneg (fun _ => hη)
        _ = _ := by simp
    · rw [hy.1 e he, hx.1 e he, sub_self, abs_zero]
      positivity
  intro e
  calc
    _ = |(g e - f e) + (y e - x e)| := by congr 1; ring
    _ ≤ |g e - f e| + |y e - x e| := abs_add_le _ _
    _ ≤ η + (m : ℝ) * η := add_le_add (hfg e) (hdiff e)
    _ = _ := by ring

end BlockFlow.Ipm.Driver
