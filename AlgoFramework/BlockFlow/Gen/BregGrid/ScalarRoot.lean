import BlockFlow.Gen.BregGrid.ScalarEquation
import Engine.FixedGridEquationSearch

/-! Robust finite bisection of the real scalar response equation.
Initial endpoint signs may already have a small residual error (for
example from rounding a bracket into the grid). All queried points
remain strictly above the mathematical and represented barrier. -/

namespace BlockFlow.Gen.BregGrid
open Engine.FixedGrid Engine.FixedGrid.Equation Engine.GridBracket

namespace EquationParams

noncomputable def lo (x : SearchInput) : ℝ := value x.1 (lower x)
noncomputable def hi (x : SearchInput) : ℝ := lo x + point x.1 (span x)

/-- A certified finite bracket. Parameter errors, lower denominator
margins and the endpoint residual allowances are explicit. -/
structure Region (p : EquationParams) (x : SearchInput) (e T d r endpointErr : ℝ) : Prop where
  scale_pos : 0 < x.1
  rounding : p.Rounded x.1 x.2.1 e
  h_nonneg : 0 ≤ p.h
  h_repr_nonneg : 0 ≤ value x.1 x.2.1.2.2.2.1
  d_pos : 0 < d
  r_pos : 0 < r
  rate : r ≤ p.R
  rate_repr : r ≤ value x.1 x.2.1.2.2.1
  lo_margin : d ≤ 1 + p.h * lo x
  lo_repr_margin : d ≤ 1 + value x.1 x.2.1.2.2.2.1 * lo x
  lo_bound : |lo x| ≤ T
  hi_bound : |hi x| ≤ T
  endpointErr_nonneg : 0 ≤ endpointErr
  lo_sign : p.phi (lo x) ≤ endpointErr
  hi_sign : -endpointErr ≤ p.phi (hi x)

/-- Actual grid width, observation error and the initial bracket rounding
allowance all contribute to the final real residual. -/
noncomputable def rootError (p : EquationParams) (x : SearchInput) (e T d r endpointErr : ℝ) : ℝ :=
  p.evalError x.1 e T d r + endpointErr +
    p.lip d r * (((span x : ℝ) / 2 ^ depth x + 1) / (x.1 : ℝ))

theorem Region.trial_mem {p : EquationParams} {x : SearchInput} {e T d r η : ℝ}
    (_ : p.Region x e T d r η) {i : Nat} (hi' : i ≤ span x) :
    lo x ≤ value x.1 (trial x i) ∧ value x.1 (trial x i) ≤ hi x := by
  rw [trial_value x hi']
  exact ⟨le_add_of_nonneg_right (point_nonneg _ _), add_le_add le_rfl (point_mono _ hi')⟩

theorem Region.trial_bounds {p : EquationParams} {x : SearchInput} {e T d r η : ℝ}
    (h : p.Region x e T d r η) {i : Nat} (hi' : i ≤ span x) :
    |value x.1 (trial x i)| ≤ T ∧ d ≤ 1 + p.h * value x.1 (trial x i) ∧
      d ≤ 1 + value x.1 x.2.1.2.2.2.1 * value x.1 (trial x i) := by
  have hm := h.trial_mem hi'
  refine ⟨abs_le.mpr ⟨(abs_le.mp h.lo_bound).1.trans hm.1,
    hm.2.trans (abs_le.mp h.hi_bound).2⟩,?_,?_⟩
  · exact h.lo_margin.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm.1 h.h_nonneg))
  · exact h.lo_repr_margin.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm.1 h.h_repr_nonneg))

/-- The finite root is in the bracket, lies in the mathematical open
barrier domain, and has the stated absolute equation residual. -/
theorem solve_approx {p : EquationParams} {x : SearchInput} {e T d r η : ℝ}
    (h : p.Region x e T d r η) :
    lo x ≤ value x.1 (solve x) ∧ value x.1 (solve x) ≤ hi x ∧
      d ≤ 1 + p.h * value x.1 (solve x) ∧
      |p.phi (value x.1 (solve x))| ≤ p.rootError x e T d r η := by
  let f (i : Nat) := p.phi (value x.1 (trial x i))
  let err := p.evalError x.1 e T d r + η
  have he := (abs_nonneg _).trans h.rounding.A
  have hT := (abs_nonneg _).trans h.lo_bound
  have heval := p.evalError_nonneg x.1 he hT h.d_pos h.r_pos
  have herr : 0 ≤ err := add_nonneg heval h.endpointErr_nonneg
  have hobs (i : Nat) (hi : i ≤ span x) :
      |value x.1 (eval (trialInput x i)) - f i| ≤ err := by
    obtain ⟨ht,hD,hD'⟩ := h.trial_bounds hi
    exact (p.eval_approx (trialInput x i) h.scale_pos h.rounding h.d_pos h.r_pos ht hD hD'
      h.rate h.rate_repr).trans (le_add_of_nonneg_right h.endpointErr_nonneg)
  have ha (i : Nat) (hi : i ≤ span x) (ha : accept x i = true) : -err ≤ f i := by
    unfold accept at ha
    have ht := (Engine.FixedGrid.le_value x.1 h.scale_pos _ _).mp ha
    have hz : value x.1 (0,0) = 0 := by simp [value,raw]
    rw [hz] at ht
    linarith [(abs_le.mp (hobs i hi)).2]
  have hb (i : Nat) (hi : i ≤ span x) (hb : accept x i = false) : f i ≤ err := by
    have ht : ¬ 0 ≤ value x.1 (eval (trialInput x i)) := by
      intro h'
      have hz : value x.1 (0,0) = 0 := by simp [value,raw]
      have htrue := (Engine.FixedGrid.le_value x.1 h.scale_pos (0,0) (eval (trialInput x i))).2
        (by rwa [hz])
      unfold accept at hb
      rw [hb] at htrue
      contradiction
    linarith [(abs_le.mp (hobs i hi)).1,lt_of_not_ge ht]
  have hl : f 0 ≤ err := by
    unfold f
    rw [trial_value x (Nat.zero_le _)]
    simp only [point,Nat.cast_zero,zero_div,add_zero]
    exact h.lo_sign.trans (le_add_of_nonneg_left heval)
  have hu : -err ≤ f (span x) := by
    unfold f
    rw [trial_value x le_rfl]
    have hs := h.hi_sign
    change -η ≤ p.phi (lo x + point x.1 (span x)) at hs
    change -(p.evalError x.1 e T d r + η) ≤ p.phi (lo x + point x.1 (span x))
    linarith
  have hlip (i j : Nat) (hij : i ≤ j) (hj : j ≤ span x) :
      f j - f i ≤ p.lip d r * point x.1 (j-i) := by
    have hh := p.phi_lip h.d_pos h.r_pos h.rate
      (h.trial_bounds hj).2.1 (h.trial_bounds (hij.trans hj)).2.1
    have hdiff : value x.1 (trial x j) - value x.1 (trial x i) = point x.1 (j-i) := by
      rw [trial_value x hj,trial_value x (hij.trans hj),← point_sub x.1 hij]
      ring
    rw [hdiff,abs_of_nonneg (point_nonneg _ _)] at hh
    exact (le_abs_self _).trans hh
  have hf := Engine.GridRoot.residual (accept x) f err (p.lip d r) x.1 (span x) (depth x)
    h.scale_pos herr (p.lip_nonneg h.d_pos h.r_pos) hl hu ha hb hlip
  let i := search (accept x) (span x) (depth x)
  have hmem := h.trial_mem hf.1
  have hd := (h.trial_bounds hf.1).2.1
  exact ⟨hmem.1,hmem.2,hd,hf.2⟩

end EquationParams
end BlockFlow.Gen.BregGrid
