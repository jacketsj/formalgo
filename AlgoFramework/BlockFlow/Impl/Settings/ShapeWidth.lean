import BlockFlow.Impl.Settings.ParameterWidth

/-!
# Common input magnitude envelope

The public step denominator is a power with exponent at most 169
times the scale bits. The shared quality polynomial and conditioning
log also fit constant multiples of the public shape word length.
-/

namespace BlockFlow.Impl.Settings
open BlockFlow.Impl.Sampling Engine Engine.Library

/-- The common shape width includes both the dyadic scale exponent
and the integer lengths of every other independent input. -/
def inputWidth (a : ℕ) (s : Shape) : ℕ :=
  20 + s.ell + Nat.clog 2 (s.m + 1) + Nat.clog 2 (s.count + 1) +
    Nat.clog 2 (s.left + 1) + Nat.clog 2 (a + 1)

/-- Public input fields and risk fit the shared word length. -/
theorem inputWidth_bounds (a : ℕ) (s : Shape) :
    20 ≤ inputWidth a s ∧ s.ell ≤ inputWidth a s ∧
      NatFits a (inputWidth a s) ∧ NatFits s.m (inputWidth a s) ∧
      NatFits s.count (inputWidth a s) := by
  let W := inputWidth a s
  have fits (x : ℕ) (hx : Nat.clog 2 (x + 1) ≤ W) : NatFits x W := by
    have h : NatFits (x + 1) (Nat.clog 2 (x + 1)) := Nat.le_pow_clog (by decide) _
    exact (h.of_le (Nat.le_succ x)).mono hx
  exact ⟨by unfold inputWidth; omega, by unfold inputWidth; omega,
    fits a (by unfold W inputWidth; omega), fits s.m (by unfold W inputWidth; omega),
    fits s.count (by unfold W inputWidth; omega)⟩

/-- The argument of the conditioning logarithm has a bounded width. -/
theorem refineLog_arg_width {m count W : ℕ} (hW : 20 ≤ W)
    (hm : NatFits m W) (hc : NatFits count W) :
    NatFits (1 + 1300 * m + dim m count) (4 * W) :=
  (((NatFits.const 1 W (by decide) hW).add
    ((NatFits.const 1300 W (by decide) hW).mul hm)).add
      (dim_width hW hm hc)).mono (by omega)

/-- The computed conditioning logarithm is at most a fixed multiple
of the shape width. -/
theorem refinementLogPlan_le {m count W : ℕ} (hW : 20 ≤ W)
    (hm : NatFits m W) (hc : NatFits count W) :
    (refinementLogPlan m count).value ≤ 5 * W := by
  have h := (refineLog_arg_width hW hm hc).clog_le
  simp only [refinementLogPlan, Charged.thenDo_value, Charged.pay_value, ceilLogPlan_value]
  exact max_le (by omega) (by omega)

/-- Every represented refinement parameter fits a common linear-width
bound before the scalar plan computes any trial count. -/
-- Sketch: The quality uses at most 128W, and the dyadic denominator
-- uses at most 169W. All arguments to the fixed fraction block fit
-- width 200W, to which its width theorem applies.
theorem parameterPlan_width (m k count q W : ℕ) (hW : 20 ≤ W)
    (hm : NatFits m W) (hc : NatFits count W)
    (hq : NatFits q (128 * W)) (hk : k ≤ 169 * W) :
    (parameterPlan m k count q).value.Fits (4000 * W) := by
  let e := (refinementLogPlan m count).value
  let H := 2 ^ (k / 2)
  let F := 200 * W
  have hE : NatFits e F := (NatFits.self e).mono (by
    have h := refinementLogPlan_le hW hm hc
    change e ≤ 5 * W at h
    omega)
  have hH : NatFits H F := by
    unfold NatFits H F
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h := paramBlock_width m count q e H F (by unfold F; omega)
    (hm.mono (by unfold F; omega)) (hc.mono (by unfold F; omega))
    (hq.mono (by unfold F; omega)) hE hH
  simp only [parameterPlan, Charged.thenDo_value, BlockFlow.MaxFlow.Input.powerTwoPlan_value]
  exact h.mono (by unfold F; omega)

end BlockFlow.Impl.Settings
