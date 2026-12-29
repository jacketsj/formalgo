import BlockFlow.Ipm.Nonlinear.Oracle.Exact
import BlockFlow.Ipm.Nonlinear.Oracle.ProbeCost
import BlockFlow.Rbcd.BlockSolver.Inexact.Margin
import BlockFlow.Rbcd.BlockSolver.Lipschitz

/-! Stored probe bounds. R is the search ball radius, ρ the domain margin,
G the reference cost budget. A,P,T bound the stored scaled linear,
price and multiplicity terms. D bounds the additive residual offset.
No uniform cost bound on the probe box is used. -/
namespace BlockFlow.Ipm.Nonlinear.Oracle.ScaledProbe
open Gen.Curvature Rbcd Rbcd.BlockSolver

variable {k : Nat}

noncomputable def displacement (d : Data ℝ k) (R : ℝ) : ℝ := d.h*R
noncomputable def marginFactor (d : Data ℝ k) (ρ : ℝ) : ℝ := 1/(d.h*ρ)
noncomputable def den (d : Data ℝ k) (rate : ℝ) : ℝ := d.alpha*d.h*rate
noncomputable def otherBound (d : Data ℝ k) (ρ A P T : ℝ) : ℝ := A+P+marginFactor d ρ*T

/-- The actual absolute and relative allowances for the scaled
block residual. An additive bounded offset contributes to the
absolute term. The current exact residual appears only in the
relative term. -/
noncomputable def absFee (d : Data ℝ k) (rate R ρ G A P T D η : ℝ) : ℝ :=
  η*marginFactor d ρ*(G+k*displacement d R*(otherBound d ρ A P T+den d rate*D))/den d rate
noncomputable def relFee (d : Data ℝ k) (R ρ η : ℝ) : ℝ :=
  η*marginFactor d ρ*k*displacement d R

/-- The positive moved values are precisely those passed to the
stored cost provider. A guard margin above the actual lower bound
−1/h yields the required bound on base/moved. -/
theorem moved_bounds (d : Data ℝ k) (r : Vec ℝ k) (R ρ : ℝ)
    (hh : 0 < d.h) (hρ : 0 < ρ) (hR : 0 ≤ R) (hb : ∀ j, 0 < d.base j)
    (hr : ∀ j, |r j| ≤ R) (hdom : ∀ j, -1/d.h+ρ ≤ r j) :
    ∀ j, |movedValues d r j-d.base j| ≤ displacement d R*d.base j ∧
      d.base j ≤ marginFactor d ρ*movedValues d r j := by
  intro j
  have hp : 0 < d.h*ρ := mul_pos hh hρ
  have he : d.h*(-1/d.h+ρ) = -1+d.h*ρ := by field_simp [hh.ne']
  have hf : d.h*ρ ≤ 1+d.h*r j := by
    have hm := mul_le_mul_of_nonneg_left (hdom j) hh.le
    rw [he] at hm
    linarith
  have hf' := hp.trans_le hf
  have hz : movedValues d r j=d.base j*(1+d.h*r j) := by simp [movedValues,hf']
  constructor
  · rw [hz,show d.base j*(1+d.h*r j)-d.base j=d.base j*(d.h*r j) by ring,
      abs_mul,abs_mul,abs_of_pos (hb j),abs_of_pos hh]
    unfold displacement
    calc
      _ ≤ d.base j*(d.h*R) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hr j) hh.le) (hb j).le
      _ = _ := by ring
  · rw [hz]
    unfold marginFactor
    calc
      d.base j = (1/(d.h*ρ))*(d.base j*(d.h*ρ)) := by field_simp [hp.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf (hb j).le) (by positivity)

/-- Lift component caps for the stored linear, price and barrier
multiplicity into the actual scaled non-cost contribution at a probe. -/
def OtherClaim : Prop :=
  ∀ {k : Nat} (d : Data ℝ k) (r : Vec ℝ k) (ρ A P T : ℝ),
    0 < d.h → 0 < ρ → (∀ j, 0 < d.base j) →
    (∀ j, d.base j ≤ marginFactor d ρ*movedValues d r j) →
    (∀ j, |d.base j*d.linear j| ≤ A) → (∀ j, |d.base j*d.price j| ≤ P) →
    (∀ j, |d.mult j| ≤ T) →
    ∀ j, |d.base j*(d.linear j-d.mult j/movedValues d r j-d.price j)| ≤ otherBound d ρ A P T

/-- The actual scalar residual with an arbitrary retained additive
correction. In the saddle consumer offset is H(x)−rhs and rate is
S.blockRate. Both callbacks use exactly the existing blockValue. -/
noncomputable def residualValues (d : Data ℝ k) (rate : ℝ) (r offset : Vec ℝ k)
    (g : Vec ℝ k → Vec ℝ k) : Vec ℝ k :=
  fun j => offset j+blockValue d g r j/rate

/-- Bound the error at every actual residual coordinate from the
circuit gradient guarantee at the moved local vector and the
observed exact residual size N. The cost at the probe is controlled
by BCF193, eliminating any global upper bound on C. -/
def ResidualClaim : Prop :=
  ∀ {k : Nat} (d : Data ℝ k) (C : Vec ℝ k → ℝ) (g : Vec ℝ k → Vec ℝ k)
    (r offset : Vec ℝ k) (L rate R ρ G A P T D η N : ℝ),
    d.loads = true → CurvatureBound L C → 0 < d.h → 0 < d.alpha → 0 ≤ d.tau →
    0 < rate → 0 < ρ → 0 ≤ R → 0 ≤ η →
    (∀ j, 0 < d.base j) → d.tau*C d.base ≤ G →
    (∀ j, |r j| ≤ R) → (∀ j, -1/d.h+ρ ≤ r j) →
    (∀ j, |d.base j*d.linear j| ≤ A) → (∀ j, |d.base j*d.price j| ≤ P) →
    (∀ j, |d.mult j| ≤ T) → (∀ j, |offset j| ≤ D) →
    (∀ j, |residualValues d rate r offset (costGrad C) j| ≤ N) →
    (∀ j, |g (movedValues d r) j-costGrad C (movedValues d r) j| *movedValues d r j ≤ η*C (movedValues d r)) →
    ∀ j, |residualValues d rate r offset g j-residualValues d rate r offset (costGrad C) j| ≤
      absFee d rate R ρ G A P T D η+relFee d R ρ η*N

/-- For non-load blocks, the grouped formula is exactly independent
of the cost callback. This includes empty blocks. -/
theorem no_load_exact (d : Data ℝ k) (rate : ℝ) (r o : Vec ℝ k)
    (g g' : Vec ℝ k → Vec ℝ k) (h : d.loads=false) :
    residualValues d rate r o g=residualValues d rate r o g' := by
  funext j
  simp [residualValues,blockValue,h]

/-- The actual padded residual returned by a grouped call, in its
original block space. Only a local cost-gradient callback differs
from its exact counterpart. -/
noncomputable def groupedResidual {S : SaddleSystem} {i : Fin S.q} (index : Fiber S i ≃ Fin k)
    (d : Data ℝ k) (g : Vec ℝ k → Vec ℝ k) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (x : Space S i) : Space S i :=
  let f := blockValue d g (fun j => x (.inr (index.symm j)))
  WithLp.toLp 2 (fun a => H (x a)+Sum.elim (fun _ => 0)
    (fun c => f (index c)/S.blockRate r v i-rhs S i r v c.val) a)

/-- Consumer statement for the guarded inexact block solver. The
source bridge is exactly the already proved blockMapM_spec, with
the source local gradient provider. The only additional hypotheses
are the physical arithmetic envelopes, cost guarantee, and actual
guard margin. Empty/non-load fibers are handled by no_load_exact. -/
def GroupedClaim : Prop :=
  ∀ {S : SaddleSystem} {i : Fin S.q} {k : Nat} (index : Fiber S i ≃ Fin k)
    (d : Data ℝ k) (C : Vec ℝ k → ℝ) (g : Vec ℝ k → Vec ℝ k)
    (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (x : Space S i)
    (L R ρ G A P T D η : ℝ),
    d.loads=true → CurvatureBound L C → 0 < d.h → 0 < d.alpha → 0 ≤ d.tau →
    0 < S.blockRate r v i → 0 < ρ → 0 ≤ R → 0 ≤ η →
    (∀ j, 0 < d.base j) → d.tau*C d.base ≤ G →
    ‖x‖ ≤ R → Inexact.Inside ρ x → (∀ c : Fiber S i, S.lo c.val = -1/d.h) →
    (∀ j, |d.base j*d.linear j| ≤ A) → (∀ j, |d.base j*d.price j| ≤ P) →
    (∀ j, |d.mult j| ≤ T) → (∀ c : Fiber S i, |rhs S i r v c.val| ≤ D) →
    groupedResidual index d (costGrad C) r v x = residual S i r v x →
    (let z := movedValues d (fun j => x (.inr (index.symm j)))
     ∀ j, |g z j-costGrad C z j| *z j ≤ η*C z) →
    ‖groupedResidual index d g r v x-residual S i r v x‖ ≤
      k*absFee d (S.blockRate r v i) R ρ G A P T (R+D) η+
      (k*relFee d R ρ η)*‖residual S i r v x‖

end BlockFlow.Ipm.Nonlinear.Oracle.ScaledProbe
