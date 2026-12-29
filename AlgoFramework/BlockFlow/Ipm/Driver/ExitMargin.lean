import BlockFlow.Ipm.Driver.LinearFacts

/-!
# L6/L7: quantitative margin of the exactly balanced exit

Paper §6, "Exact balance". The balance correction and blend perturb
the center flow by at most 6(m+1)ξ min(f,s). With the specified
precision, this is at most one half of either center flow or center
slack. The uniform lower bound on center coordinates gives a
polynomial absolute margin at every returned objective stage.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Start BlockFlow.Ipm.Loop BlockFlow.Ipm.Exit
open BlockFlow.Gen.ForestRouting BlockFlow.Gen.Curvature

variable {I : BlockInstance}

/-- An exit result is at least θ inside both capacity bounds. -/
def Margin (θ : ℝ) (out : ExitResult I) : Prop :=
  ∀ e, I.lower e + θ ≤ out.flow e ∧ out.flow e ≤ I.upper e - θ

/-- The balanced flow retains at least half of each center flow/slack. -/
-- Sketch: Use the A3e1 distance bound, ξ(m+1)≤1/100, and the relative
-- closeness of the active point to the center on both flow and slack.
theorem exit_balance_margin {Xs X : I.Coord → ℝ}
    (hslice : I.OnSlice Xs) (hXs : I.Pos Xs) (hX : I.Pos X)
    {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / (100 * ((I.m : ℝ) + 1)))
    (hclose : ∀ i, |X i - Xs i| ≤ 3 * ξ * X i ∧ |X i - Xs i| ≤ 3 * ξ * Xs i)
    (F : Finset (Fin I.m))
    (hF : MaxSpanningForest I.G (fun e => min (I.flowOf X e) (I.slackOf X e)) F)
    (x : Fin I.m → ℝ)
    (hx : Routes I.G F (fun v => I.shiftedDemand v - I.G.inflow (blend X) v) x) :
    ∀ e, I.flowOf Xs e / 2 ≤ blend X e + x e ∧
      blend X e + x e ≤ I.cap e - I.slackOf Xs e / 2 := by
  have hbal := exit_balance hslice hXs hX hξ0 hξ hclose F hF x hx
  have hm1 : (1 : ℝ) ≤ I.m + 1 := by linarith [Nat.cast_nonneg (α := ℝ) I.m]
  have hcoef : 6 * ((I.m : ℝ) + 1) * ξ ≤ 6 / 100 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 100 * ((I.m : ℝ) + 1))] at hξ
    linarith only [hξ]
  have hξ1 : ξ ≤ 1 / 100 := by
    apply hξ.trans
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hclose' (i : I.Coord) : X i ≤ 2 * Xs i := by
    have hle := (abs_le.mp (hclose i).2).2
    have hh := mul_le_mul_of_nonneg_right (show 3 * ξ ≤ 1 by linarith) (hXs i).le
    linarith
  intro e
  have hd := hbal.2.1 e
  have hcf : 6 * ((I.m : ℝ) + 1) * ξ * min (I.flowOf X e) (I.slackOf X e) ≤
      I.flowOf Xs e / 2 := calc
    _ ≤ (6 / 100) * I.flowOf X e := by
      apply mul_le_mul hcoef (min_le_left _ _)
      · exact le_min (hX (.inl e)).le (hX (.inr (.inl e))).le
      · norm_num
    _ ≤ (6 / 100) * (2 * I.flowOf Xs e) :=
      mul_le_mul_of_nonneg_left (hclose' (.inl e)) (by norm_num)
    _ ≤ _ := by linarith [show 0 < I.flowOf Xs e from hXs (.inl e)]
  have hcs : 6 * ((I.m : ℝ) + 1) * ξ * min (I.flowOf X e) (I.slackOf X e) ≤
      I.slackOf Xs e / 2 := calc
    _ ≤ (6 / 100) * I.slackOf X e := by
      apply mul_le_mul hcoef (min_le_right _ _)
      · exact le_min (hX (.inl e)).le (hX (.inr (.inl e))).le
      · norm_num
    _ ≤ (6 / 100) * (2 * I.slackOf Xs e) :=
      mul_le_mul_of_nonneg_left (hclose' (.inr (.inl e))) (by norm_num)
    _ ≤ _ := by linarith [show 0 < I.slackOf Xs e from hXs (.inr (.inl e))]
  have hcap : I.flowOf Xs e + I.slackOf Xs e = I.cap e := by
    simpa [BlockInstance.A, BlockInstance.rhs, BlockInstance.flowOf, BlockInstance.slackOf,
      BlockInstance.cap] using hslice (.inr (.inl e))
  constructor
  · linarith [(abs_le.mp (hd.trans hcf)).1]
  · linarith [(abs_le.mp (hd.trans hcs)).2]

/-- The same exact balance and price witnesses certify the gap and a
quantitative margin at a sufficiently accurate linear objective stage. -/
-- Sketch: Choose the center, forest, and exact balance correction as in
-- A3e1/A3e3. Apply exit_balance_margin using the center lower bound.
theorem linear_exit_margin_exists {L : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    {ε ξ δ R : ℝ} (hm : 1 ≤ (I.m : ℝ)) {s : IpmState I}
    (hinv : IpmInv I (costGrad I.totalCost) ε s) (hΓ : s.Γ ≤ ξ ^ 2)
    (hc : ∀ i, s.st.c i = 0)
    (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / (100 * ((I.m : ℝ) + 1))) (hδ : 0 < δ)
    (hR : 1 ≤ R) (hcapR : ∀ e, I.cap e ≤ R) (hcoefR : ∀ e, |I.coeff e| ≤ R)
    (hXsR : ∀ Xs, Center.IsCenter I s.st Xs → ∀ i, 1 / R ≤ Xs i)
    (hξδ : 10000 * (I.m : ℝ) ^ 3 * R ^ 3 * ξ ≤ δ * s.st.tau / 8) :
    ∃ out : ExitResult I, ExitOK (costGrad I.totalCost) δ s.st.tau out ∧
      Margin (1 / (2 * R)) out := by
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
    Ipm.Certificate.certificateValue I (fun _ => w) fhat out.price ≤
      I.nu / s.st.tau + δ / 8 at hgap
  rw [← hg] at hgap
  have hξ10 : ξ ≤ 1 / 10 := hξ.trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hclose := close_of_J hcurv s.st hτ hXs.2.1 hinv.2.1 hξ0 hξ10
    ((hinv.2.2.2.2.2.2 Xs hXs).trans hΓ)
  have hbal := exit_balance_margin hXs.1 hXs.2.1 hinv.2.1 hξ0 hξ hclose F hF x hx
  have hmargin : Margin (1 / (2 * R)) out := by
    intro e
    have hk := hbal e
    have hlo : 1 / R ≤ I.flowOf Xs e := hXsR Xs hXs (.inl e)
    have hhi : 1 / R ≤ I.slackOf Xs e := hXsR Xs hXs (.inr (.inl e))
    have heq : 1 / (2 * R) = (1 / R) / 2 := by ring
    unfold BlockInstance.cap at hk
    change I.lower e + 1 / (2 * R) ≤ fhat e ∧ fhat e ≤ I.upper e - 1 / (2 * R)
    unfold fhat
    rw [heq]
    constructor <;> linarith only [hk.1, hk.2, hlo, hhi]
  have hstrict : I.StrictlyFeasible fhat := by
    refine ⟨fun e => ?_, hgap.1.2⟩
    have hmarg := hmargin e
    have hpos : 0 < 1 / (2 * R) := by positivity
    change I.lower e + _ ≤ fhat e ∧ fhat e ≤ I.upper e - _ at hmarg
    constructor <;> linarith [hmarg.1, hmarg.2]
  have hload : ∀ j, 0 < I.load fhat j := fun j => liftStart_pos hstrict (.inr (.inr j))
  exact ⟨out, ⟨hgap.1, subgradient_at_positive hinv.1.grad hload, hgap.2⟩, hmargin⟩

/-- The uniform scheduled exit margin. -/
noncomputable def exitMargin (R : ℝ) : ℝ := 1 / (2 * exitScale R)

/-- Every accurate objective-stage exit has the prescribed gap
and the uniform polynomial margin. -/
-- Sketch: Substitute the chosen stage bounds into linear_exit_margin_exists.
theorem chosen_linear_exit_margin {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    (hm : 1 ≤ (I.m : ℝ)) (hδ : 0 < δ) (h : DataBounds I f0 L ε δ R)
    (k : ℕ) (hk : k ≤ (chosenSchedule I f0 L R).doublings) (s : IpmState I)
    (hs : s.st = (chosenSchedule I f0 L R).stage (.objective k))
    (hinv : IpmInv I (costGrad I.totalCost) ε s) (hΓ : s.Γ ≤ precision R ^ 2) :
    ∃ out : ExitResult I, ExitOK (costGrad I.totalCost) δ s.st.tau out ∧
      Margin (exitMargin R) out := by
  have hp : (chosenSchedule I f0 L R).Valid (.objective k) := hk
  have hc : ∀ i, s.st.c i = 0 := by rw [hs]; exact fun _ => rfl
  have hξ := chosen_precision_bounds h
  have hR := chosen_exit_scale_bounds h
  have hXsR : ∀ Xs, Center.IsCenter I s.st Xs → ∀ i, 1 / exitScale R ≤ Xs i := by
    intro Xs hXs
    rw [hs] at hXs
    exact chosen_center_lower hf0 hcurv hm h (.objective k) hp hXs
  have hgap : 10000 * (I.m : ℝ) ^ 3 * exitScale R ^ 3 * precision R ≤ δ * s.st.tau / 8 := by
    rw [hs]
    exact chosen_gap_precision hf0 hcurv hδ h (.objective k) hp
  exact linear_exit_margin_exists hcurv w hlin hm hinv hΓ hc hξ.1.le hξ.2 hδ hR.1 hR.2.1
    hR.2.2 hXsR hgap

end BlockFlow.Ipm.Driver
