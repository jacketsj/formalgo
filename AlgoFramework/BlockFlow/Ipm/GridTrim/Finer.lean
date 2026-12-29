import BlockFlow.Ipm.GridTrim.Active

/-! Any finer common grid preserves the earlier trim correctness budget.
The original B ^ 52 contract stays available, and clients that need much
smaller perturbations can supply a larger integer denominator. -/

namespace BlockFlow.Ipm.GridTrim

open Engine Engine.GridBracket BlockFlow.Impl BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver

variable {I : BlockInstance} {C : Nat}

/-- A public grid at a chosen power of the dyadic data scale. -/
noncomputable def gridAt (R : ℝ) (k : Nat) : Nat := 2 ^ (k * scaleBits R)

theorem gridAt_pos (R : ℝ) (k : Nat) : 0 < gridAt R k := Nat.pow_pos (by decide : 0 < 2)

theorem gridAt_cast (R : ℝ) (k : Nat) : (gridAt R k : ℝ) = dyadicScale R ^ k := by
  rw [gridAt, Nat.cast_pow, Nat.cast_ofNat, ← dyadicScale_pow]

theorem gridAt_ge (R : ℝ) {k : Nat} (hk : 52 ≤ k) : gridScale R ≤ gridAt R k :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right (scaleBits R) hk)

/-- Product and load agreement on any grid at least as fine as B ^ 52.
The same common product and magnitude caps suffice for all such grids. -/
theorem agreement_finer {X : I.Coord → ℝ}
    {x : IpmIn Nat I.n I.m I.J C I.K} {S : Nat} {B : ℝ}
    (hB : 2 ≤ B) (hscale : B ^ 52 ≤ (S : ℝ))
    (hX : I.Pos X) (hc : ∀ e, I.coeff e ≤ B)
    (hf : ∀ e, I.flowOf X e ≤ B ^ 10) (hz : ∀ j, 1 / B ^ 25 ≤ I.loadOf X j)
    (hr : Rounded I X x S) :
    Agreement I X x S (fun _ => B ^ 12 / B ^ 52) (fun _ => B ^ 12) := by
  have hBpos : 0 < B := by linarith
  have hs : (0:ℝ) < S := (pow_pos hBpos _).trans_le hscale
  have hS : 0 < S := by exact_mod_cast hs
  let q := 1 / (S : ℝ)
  let q0 := 1 / B ^ 52
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq0 : 0 ≤ q0 := by dsimp [q0]; positivity
  have hqle : q ≤ q0 := div_le_div_of_nonneg_left zero_le_one (pow_pos hBpos _) hscale
  refine ⟨hr.members, hr.loadLower, ?_, ?_⟩
  · intro j
    have h := hr.loadError j
    change point S (x.load j) ≤ I.loadOf X j + q at h
    have hqnear := hqle.trans (grid_load_error B hB)
    linarith [hqnear, hz j]
  · intro j e _
    have hcoeff := (I.coeff_pos e).le
    have hflow : 0 ≤ I.flowOf X e := (hX (.inl e)).le
    have he := FixedGridFraction.product_error S hS (x.coeff e,x.flow e) (hr.coeff e) (hr.flow e)
    rw [abs_of_nonneg hcoeff, abs_of_nonneg hflow] at he
    change |point S (FixedGridFraction.product S (x.coeff e,x.flow e)) -
      I.coeff e * I.flowOf X e| ≤ q + q * q + I.coeff e * q + q * I.flowOf X e at he
    have he' : |point S (FixedGridFraction.product S (x.coeff e,x.flow e)) -
        I.coeff e * I.flowOf X e| ≤ B ^ 12 / B ^ 52 := by
      apply he.trans
      calc
        _ ≤ q0 + q0 * q0 + B * q0 + q0 * B ^ 10 :=
          add_le_add (add_le_add (add_le_add hqle (mul_le_mul hqle hqle hq hq0))
            (mul_le_mul (hc e) hqle hq hBpos.le))
            (mul_le_mul hqle (hf e) hflow hq0)
        _ ≤ _ := grid_product_error B hB
    have hp : I.coeff e * I.flowOf X e ≤ B ^ 11 := by
      rw [show B ^ 11 = B * B ^ 10 by ring]
      exact mul_le_mul (hc e) (hf e) hflow hBpos.le
    refine ⟨mul_nonneg hcoeff hflow, he', ?_⟩
    have hp' := (abs_le.mp he').2
    linarith [grid_product_cap B hB]

/-- Increasing the denominator reduces both grid-dependent error terms
while retaining the bisection-depth bound. -/
theorem Accuracy.finer {X : I.Coord → ℝ} {S T nb : Nat} {ep M : Fin I.J → ℝ}
    (h : Accuracy I X S nb ep M) (hST : S ≤ T) (hM : ∀ j, 0 ≤ M j) :
    Accuracy I X T nb ep M := by
  have hS : (0:ℝ) < S := by exact_mod_cast h.scale_pos
  have hcast : (S : ℝ) ≤ T := by exact_mod_cast hST
  refine ⟨h.scale_pos.trans_le hST, ?_, ?_, h.bisection⟩
  · intro j
    have he := div_le_div_of_nonneg_left (by linarith [hM j] : 0 ≤ 1 + M j) hS hcast
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl he)
      (Nat.cast_nonneg _)).trans (h.estimation j)
  · intro j
    exact (div_le_div_of_nonneg_left (sq_nonneg _) hS hcast).trans (h.spacing j)

/-- The active-state representation and accuracy premises can be obtained
on any finite grid at least as fine as the earlier baseline. -/
theorem active_agreement_accuracy {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    {p : Phase} {r : Nat} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s)
    {S : Nat} (hS : gridScale R ≤ S)
    {x : IpmIn Nat I.n I.m I.J C I.K} (hr : Rounded I s.X x S) :
    let B := dyadicScale R
    Agreement I s.X x S (fun _ => B ^ 12 / B ^ 52) (fun _ => B ^ 12) ∧
      Accuracy I s.X S (depth R) (fun _ => B ^ 12 / B ^ 52) (fun _ => B ^ 12) := by
  let B := dyadicScale R
  have hB := h.mono (le_dyadicScale R)
  have hx := active_point_bounds hf0 hcurv hm h hs
  have hX := hs.ipm.2.1
  have hz (j : Fin I.J) : 1 / B ^ 25 ≤ I.loadOf s.X j := (hx (.inr (.inr j))).1
  have hscale : B ^ 52 ≤ (S : ℝ) := by
    rw [← gridScale_cast R]
    exact_mod_cast hS
  have ha := agreement_finer hB.two_le hscale hX hB.coeff_le (fun e => (hx (.inl e)).2) hz hr
  have hnb := active_trimDepth_le hf0 hcurv hm h hs
  have hb (j : Fin I.J) : I.P (I.flowOf s.X) j ^ 2 * (I.groupSize j / I.loadOf s.X j) /
      2 ^ (75 * scaleBits R) ≤ I.loadOf s.X j := by
    have hp : (2:ℝ) ^ trimDepth s ≤ 2 ^ (75 * scaleBits R) := pow_le_pow_right₀ (by norm_num) hnb
    have hn : 0 ≤ I.P (I.flowOf s.X) j ^ 2 * (I.groupSize j / I.loadOf s.X j) := by
      have hzpos : 0 < I.loadOf s.X j := hX (.inr (.inr j))
      positivity
    exact (div_le_div_of_nonneg_left hn (by positivity) hp).trans (trimDepth_spec hX j)
  have hac := accuracy_of_bounds hB.two_le (gridScale_pos R) (gridScale_cast R) hX
    hB.edges_le hz (active_flow_load_upper hf0 hcurv hm h hs) hb
  exact ⟨ha, hac.finer hS (fun _ => by positivity)⟩

/-- Exact mathematical trim admissibility at any finer resolution. -/
theorem active_decode_finer {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    {p : Phase} {r : Nat} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s)
    {S : Nat} (hS : gridScale R ≤ S) {x : IpmIn Nat I.n I.m I.J C I.K}
    (hr : Rounded I s.X x S) : TrimOK s (decode x S (depth R)) := by
  obtain ⟨ha,hac⟩ := active_agreement_accuracy hf0 hcurv hm h hs hS hr
  exact decode_good hs.ipm.2.1 x S (depth R) ha hac

end BlockFlow.Ipm.GridTrim
