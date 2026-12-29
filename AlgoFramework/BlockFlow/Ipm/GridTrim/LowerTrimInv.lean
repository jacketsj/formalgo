import BlockFlow.Ipm.GridTrim.LowerPoint
import BlockFlow.Ipm.GridTrim.SharperTrimInv
import BlockFlow.Ipm.GridTrim.LinearPerturb
import BlockFlow.Ipm.GridTrim.PrecisionMargins

/-! The conservative sharp-grid trim satisfies the frozen `TrimmedInv`
interface with exactly the original fivefold progress budget. The refined
exact trim estimates, relative perturbation and strict load margin pay
for all numerical errors. -/

namespace BlockFlow.Ipm.GridTrim

open Engine Engine.GridBracket BlockFlow.Impl BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver Finset

variable {I : BlockInstance} {C : Nat}

/-- The stage and exact mathematical prices remain the same. The point
is reconstructed from its conservative finite numerators, and the
original refinement budget is multiplied by five. -/
noncomputable def lowerTrimState (s : IpmState I) (x : IpmIn Nat I.n I.m I.J C I.K)
    (S : Nat) (lam : Fin I.J → Nat) : IpmState I :=
  ⟨lowerPoint x S lam,s.y,s.st,5 * s.Γ⟩

/-- The rounded point can be consumed by the existing refinement theorem
with no change to its hypotheses or numerical budget. -/
theorem active_lower_trimmed_inv {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    {p : Phase} {r : Nat} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s)
    {x : IpmIn Nat I.n I.m I.J C I.K} (hr : Rounded I s.X x (sharpGrid R))
    (hg : x.group = I.group)
    (hslack : ∀ e, |point (sharpGrid R) (x.slack e) - I.slackOf s.X e| ≤ 1 / (sharpGrid R : ℝ))
    (lam : Fin I.J → Nat) (hlam : TrimOK s (fun j => point (sharpGrid R) (lam j)))
    (hmargin : ∀ j, I.P (I.flowOf (Trim.trimmed I s.X (fun k => point (sharpGrid R) (lam k)))) j
      ≤ (23 / 8 : ℝ) * I.loadOf s.X j) :
    TrimmedInv (costGrad I.totalCost) ε (lowerTrimState s x (sharpGrid R) lam) := by
  let B := dyadicScale R
  let S := sharpGrid R
  let η := 1 / B ^ 202
  let l := fun j => point S (lam j)
  let Y := Trim.trimmed I s.X l
  let Z := lowerPoint x S lam
  have hB := h.mono (le_dyadicScale R)
  have hBpos : 0 < B := by linarith [hB.two_le]
  have hη0 : 0 ≤ η := by dsimp [η]; positivity
  have hη : η ≤ 1 / 24 := eta_small hB.two_le
  have hηhalf : η ≤ 1 / 2 := by linarith
  have hΓ := hs.ipm.2.2.1
  have hΓ9 := active_gamma_le hs
  have hgconst : costGrad I.totalCost = (fun _ => w) := funext hlin
  have hX := hs.ipm.2.1
  have hY : I.Pos Y := Trim.trimmed_pos hX hlam.1
  obtain ⟨hZ, hclose⟩ := active_lowerPoint_bounds hf0 hcurv hm h hs hr hg hslack lam hlam
  have hdown : ∀ i, Z i ≤ Y i := fun i => (hclose i).1
  have hrel : ∀ i, |Z i / Y i - 1| ≤ η := fun i => (hclose i).2.2
  have hΓlo : 1 / B ^ 169 ≤ s.Γ := by
    rw [hs.gamma_eq]
    exact (chosen_gamma_bounds (f0 := f0) (L := L) h.two_le hm r).1
  have hbudget : η * I.nu ≤ s.Γ / 32 := eta_budget hB.two_le hB.edges_le hΓlo
  refine ⟨hs.ipm.1, hZ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0 < 5 * s.Γ
    linarith
  · change 5 * s.Γ ≤ 50 * I.m
    linarith
  · intro Xs hXs
    change I.Jmeas (costGrad I.totalCost) s.st Xs Z ≤ 5 * s.Γ
    have hJ := trimmed_J_three hcurv hs.ipm hlam.1 hXs
    have ht := Transfer.transfer_J w s.st hY hXs.2.1 hZ hη0 hηhalf hrel
    rw [← hgconst] at ht
    have hmul := mul_le_mul_of_nonneg_left hJ (by linarith : 0 ≤ 1 + 4 * η)
    have hfac : (1 + 4 * η) * (3 * s.Γ) ≤ 4 * s.Γ := by
      have hh := mul_le_mul_of_nonneg_right hη hΓ.le
      nlinarith
    linarith
  · change I.weightedResidual (costGrad I.totalCost) s.st Z s.y ≤
      12 * Real.sqrt (I.m * (5 * s.Γ))
    have hres := trimmed_residual_margin hcurv hs.ipm hΓ9 hlam.1
    have ht := weightedResidual_down w s.st s.y hY hZ hdown hrel
    rw [← hgconst] at ht
    let u := Real.sqrt (I.m * s.Γ)
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have hΓu : s.Γ ≤ 3 * u := by
      have hh : s.Γ ^ 2 ≤ 9 * (I.m * s.Γ) := by nlinarith
      have hroot := Real.sqrt_le_sqrt hh
      rw [Real.sqrt_sq hΓ.le, show (9:ℝ) * (I.m * s.Γ) = 3 ^ 2 * (I.m * s.Γ) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at hroot
      exact hroot
    have hroot : Real.sqrt (I.m * (5 * s.Γ)) = Real.sqrt 5 * u := by
      rw [show (I.m:ℝ) * (5 * s.Γ) = 5 * (I.m * s.Γ) by ring, Real.sqrt_mul (by norm_num)]
    have h5 : (2:ℝ) ≤ Real.sqrt 5 := by
      have hh := Real.sqrt_le_sqrt (show (2:ℝ) ^ 2 ≤ 5 by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at hh
    have hr := mul_le_mul_of_nonneg_right h5 hu0
    rw [hroot]
    change I.weightedResidual (costGrad I.totalCost) s.st Y s.y ≤ 19 * u at hres
    linarith
  · change I.Gval s.st Z ≤ 200 * I.m / ε
    exact (G_down_linear hcurv w hlin s.st hs.ipm.1.tau_pos.le hs.ipm.1.c_nonneg hY hZ hdown).trans
      ((Trim.trim_G_le s.st hs.ipm.1.c_nonneg hX hlam.1).trans hs.ipm.2.2.2.2.2.1)
  · intro j
    change I.P (I.flowOf Z) j ≤ 3 * I.loadOf Z j
    have hP : I.P (I.flowOf Z) j ≤ I.P (I.flowOf Y) j := by
      unfold BlockInstance.P
      apply sum_le_sum
      intro e _
      exact mul_le_mul_of_nonneg_left (hdown (.inl e)) (I.coeff_pos e).le
    have hYload : I.loadOf Y j = I.loadOf s.X j := rfl
    have hzpos : 0 < I.loadOf Y j := hY (.inr (.inr j))
    have hratio := (abs_le.mp (hrel (.inr (.inr j)))).1
    change -η ≤ I.loadOf Z j / I.loadOf Y j - 1 at hratio
    have hL : (23 / 24 : ℝ) * I.loadOf Y j ≤ I.loadOf Z j := by
      apply (le_div_iff₀ hzpos).mp
      linarith
    have hmarg := hmargin j
    change I.P (I.flowOf Y) j ≤ (23 / 8 : ℝ) * I.loadOf s.X j at hmarg
    rw [← hYload] at hmarg
    linarith

end BlockFlow.Ipm.GridTrim
