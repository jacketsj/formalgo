import BlockFlow.Applications.Circuit.Precision.Floating
import Engine.FixedGridRatioWord

/-! # Signed fixed-grid providers for the reverse pass

Use the existing toward-zero grid representation. A split in [0,1]
remains in that interval, and the other share is its exact
complement. Every transferred signed amount has absolute error
less than one grid unit, and subsequent accumulation on the common
grid is exact. For finite signed ratio inputs the existing software
quotient realizes this rounding with its already verified logarithmic
word cost.
-/
namespace BlockFlow.Applications.Circuit.Precision

open Engine.FixedGrid

noncomputable def gridRound (b : Nat) (x : ℝ) : ℝ :=
  Engine.FixedGrid.value (scale b) (truncateReal (scale b) x)

theorem gridRound_error (b : Nat) (x : ℝ) :
    |gridRound b x-x| < 1/(scale b : ℝ) :=
  (truncateReal_bound (show 0 < scale b by unfold scale; positivity) x).2

theorem grid_abs (b : Nat) : AbsRounds (2/(scale b : ℝ)) (gridRound b) := by
  intro x
  have hS : 0 < (scale b : ℝ) := by unfold scale; positivity
  exact (gridRound_error b x).le.trans (div_le_div_of_nonneg_right (by norm_num) hS.le)

theorem grid_nonneg (b : Nat) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ gridRound b x := by
  simp [gridRound,truncateReal,hx,Engine.FixedGrid.value,raw] <;> positivity

theorem grid_split (b : Nat) : Split (2/(scale b : ℝ)) (gridRound b) := by
  intro p hp hp'
  have h := grid_nonneg b p hp
  have h1 := (truncateReal_bound (show 0 < scale b by unfold scale; positivity) p).1
  change |gridRound b p| ≤ |p| at h1
  rw [abs_of_nonneg h,abs_of_nonneg hp] at h1
  exact ⟨h,h1.trans hp',grid_abs b p⟩

/-- Exact finite encoding of a signed ratio on the common grid.
Its provider is Engine.FixedGrid.ofRatioCompiled. -/
theorem ratio_grid (b : Nat) (p : Parts) (d : Nat) :
    Engine.FixedGrid.value (scale b) (ofRatio (scale b) p d) =
      gridRound b (raw p/(d : ℝ)) := by
  rw [ofRatio_eq_truncateReal]
  rfl

/-- The actual quotient's bound, given a b-bit scale and n-bit
signed numerator magnitude. No real-valued log or floor call is
used by the finite provider. -/
theorem ratio_grid_work (b n : Nat) (p : Parts) (d : Nat)
    (hp : magnitude p ≤ 2^n) :
    ofRatioWork (scale b,p,d) ≤ 4*(b+n)+8 :=
  ofRatio_work_le_bits (by rfl) hp

variable {J : Nat}

theorem dyadic_accuracy (c : Circuit J) (x : Fin J → ℝ)
    (hs : c.SafeAtZero) (hx : x ∈ Gen.Curvature.posOrthant)
    (Q : Nat) (hQ : 1 ≤ Q) (hdegree : ∀ i : Fin c.size, c.dag.degrees[i.val] ≤ Q)
    (R : ℝ) (hR : 1 ≤ R) (hn : (c.size : ℝ) ≤ R) (hQR : (Q : ℝ) ≤ R)
    (hmargin : ∀ j, 1/R ≤ x j) (b : Nat) (hb : 1 ≤ b)
    (hsmall : 2*(2/(scale b : ℝ))*R^2 ≤ 1) :
    |value c x (floatingRound b)-c.cost x| ≤ 3*(2/(scale b : ℝ))*R^2*c.cost x ∧
      ∀ j, |gradient c x (floatingRound b) (gridRound b) (gridRound b) j-
        Gen.Curvature.costGrad c.cost x j| ≤ 67*(2/(scale b : ℝ))*R^5*c.cost x :=
  common_accuracy c x hs hx Q hQ hdegree R hR hn hQR hmargin
    (floatingRound b) (gridRound b) (gridRound b) (by unfold scale; positivity)
    (floating_rounds b hb) (grid_split b) (grid_abs b) hsmall

end BlockFlow.Applications.Circuit.Precision
