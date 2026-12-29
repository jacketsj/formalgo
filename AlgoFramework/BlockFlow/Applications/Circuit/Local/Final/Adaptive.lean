import BlockFlow.Applications.Circuit.Local.Weighted
import BlockFlow.Applications.Circuit.Precision.Ratio.Packet

/-! # Adaptive absolute precision of the scaled cost gradient

A residual check can evaluate an interior state very close to the
barrier. First obtain a coarse relative approximation to the actual
local circuit value, then request enough gradient precision using the
positive moved loads and the actual saddle scaling. -/

namespace BlockFlow.Applications.Circuit.Local.Final
open Engine BlockFlow.Spec BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Nonlinear
open Precision Precision.FloatWords Precision.FloatWords.Ratio
open Finset

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

variable {J : ℕ}

/-- Mathematical observation of the finite evaluator with prescribed leaf rounding. -/
noncomputable def roundedService (b : Nat) (c : Circuit J) (z : Fin J→ℝ) :=
  finiteService b c (literalRound b) (fun j=>literalRound b (z j))

-- Sketch: the correct finite service rounds the selected leaves.
theorem roundedService_rep (b : Nat) (z : Fin J→ℝ) :
    LeafRep b (literalRound b) (fun j=>literalRound b (z j)) z :=
  ⟨fun a _=>literal_valid b a,fun j=>literal_valid b (z j)⟩

-- Sketch: use the value component of the finite-service error and
-- the same scale budget already established for derivative error.
theorem roundedService_value (c : Circuit J) (hs : c.SafeAtZero)
    (z : Fin J→ℝ) (hz : z∈posOrthant)
    (Q : Nat) (hQ : 1≤Q) (hn : c.size≤Q)
    (hdeg : ∀ j : Fin c.size,c.dag.degrees[j.val]≤Q) (η : ℝ) (hη : 0<η) :
    let b := precisionBits Q η
    |real b (roundedService b c z).cost-c.cost z| ≤ min 1 η*c.cost z := by
  let b := precisionBits Q η
  have ⟨hb,hbits⟩ := precisionBits_enough (Q:=Q) hη
  have hS : 0 < (scale b : ℝ) := by unfold scale; positivity
  have ⟨hsmall,hval,_⟩ := error_budget (R:=(Q:ℝ)) (n:=(c.size:ℝ)) (d:=(c.formalDegree:ℝ))
    (S:=(scale b:ℝ)) (ε:=min 1 η) (by exact_mod_cast hQ) (by exact_mod_cast hn)
    (Nat.cast_nonneg _) (by exact_mod_cast hdeg c.out) (Nat.cast_nonneg _) hS (min_le_left _ _) hbits
  have h := (finite_service_error b hb c (literalRound b) (fun j=>literalRound b (z j)) z
    (roundedService_rep b z) hs hz Q hQ hdeg hsmall).1
  exact h.trans (mul_le_mul_of_nonneg_right hval (c.nonneg hs (fun j=>(hz j).le)))

noncomputable def coarseBits (Q : Nat) := precisionBits Q (1/2)
noncomputable def coarseUpper (Q : Nat) (c : Circuit J) (z : Fin J→ℝ) :=
  2*real (coarseBits Q) (roundedService (coarseBits Q) c z).cost

-- Sketch: a relative half-accurate value times two bounds the true cost.
theorem coarseUpper_bound (c : Circuit J) (hs : c.SafeAtZero) (z : Fin J→ℝ)
    (hz : z∈posOrthant) (Q : Nat) (hQ : 1≤Q) (hn : c.size≤Q)
    (hdeg : ∀ j : Fin c.size,c.dag.degrees[j.val]≤Q) :
    0≤c.cost z ∧ c.cost z≤coarseUpper Q c z := by
  refine ⟨c.nonneg hs (fun j=>(hz j).le),?_⟩
  have h := roundedService_value c hs z hz Q hQ hn hdeg (1/2) (by norm_num)
  have he : |real (coarseBits Q) (roundedService (coarseBits Q) c z).cost-c.cost z| ≤
    (1/2)*c.cost z := by
    change |real (coarseBits Q) (roundedService (coarseBits Q) c z).cost-c.cost z| ≤
      min 1 (1/2:ℝ)*c.cost z at h
    rw [min_eq_right (by norm_num : (1/2:ℝ)≤1)] at h
    exact h
  unfold coarseUpper
  linarith only [(abs_le.mp he).1]

/-- The nonnegative multiplier for the largest scaled gradient error,
using a sum of positive base-to-moved ratios as an upper bound. -/
noncomputable def weight (d : Oracle.Data ℝ J) (U : ℝ) (z : Fin J→ℝ) :=
  d.tau*U/(d.alpha*d.h)*(∑ j, d.base j/z j)

noncomputable def relativeNeed (d : Oracle.Data ℝ J) (U ε : ℝ) (z : Fin J→ℝ) :=
  ε/(1+weight d U z)

-- Sketch: every ratio is nonnegative and the extra one prevents a
-- zero denominator even when the circuit cost vanishes.
theorem relativeNeed_pos (d : Oracle.Data ℝ J) (U ε : ℝ) (z : Fin J→ℝ)
    (hU : 0≤U) (hε : 0<ε) (hτ : 0≤d.tau) (ha : 0<d.alpha) (hh : 0<d.h)
    (hb : ∀ j, 0≤d.base j) (hz : z∈posOrthant) :
    0<relativeNeed d U ε z := by
  unfold relativeNeed weight
  have hsum : 0≤∑ j,d.base j/z j := sum_nonneg (fun j _=>div_nonneg (hb j) (hz j).le)
  exact div_pos hε (by positivity)

-- Sketch: multiply the derivative error by the scaled base/moved
-- ratio and absorb the selected ratio into their nonnegative sum.
theorem scaled_error (d : Oracle.Data ℝ J) (C : (Fin J→ℝ)→ℝ)
    (U ε : ℝ) (z g : Fin J→ℝ)
    (hU : 0≤C z ∧ C z≤U) (hε : 0<ε) (hτ : 0≤d.tau) (ha : 0<d.alpha) (hh : 0<d.h)
    (hb : ∀ j, 0≤d.base j) (hz : z∈posOrthant)
    (herr : ∀ j, |g j-costGrad C z j| * z j≤relativeNeed d U ε z*C z) (j : Fin J) :
    |d.base j/(d.alpha*d.h)*(d.tau*(g j-costGrad C z j))| ≤ ε := by
  let η := relativeNeed d U ε z
  let M := weight d U z
  have hU0 := hU.1.trans hU.2
  have hη : 0<η := relativeNeed_pos d U ε z hU0 hε hτ ha hh hb hz
  have hden : 0<d.alpha*d.h := mul_pos ha hh
  have hnr : 0≤d.base j/z j := div_nonneg (hb j) (hz j).le
  have hM : 0≤M := by
    have hsum : 0≤∑ j,d.base j/z j := sum_nonneg (fun j _=>div_nonneg (hb j) (hz j).le)
    unfold M weight
    exact mul_nonneg (div_nonneg (mul_nonneg hτ hU0) hden.le) hsum
  have hsum : d.base j/z j≤∑ j,d.base j/z j :=
    single_le_sum (fun j _ => div_nonneg (hb j) (hz j).le) (mem_univ j)
  have heq : η*(1+M)=ε := by unfold η relativeNeed M; field_simp [show 1+weight d U z≠0 by linarith]
  rw [abs_mul,abs_of_nonneg (div_nonneg (hb j) hden.le),abs_mul,abs_of_nonneg hτ]
  calc
    _ = (d.tau*(d.base j/z j)/(d.alpha*d.h))*(|g j-costGrad C z j| * z j) := by
      field_simp [(ne_of_gt (hz j)),ha.ne',hh.ne']
    _ ≤ (d.tau*(d.base j/z j)/(d.alpha*d.h))*(η*C z) :=
      mul_le_mul_of_nonneg_left (herr j) (div_nonneg (mul_nonneg hτ hnr) hden.le)
    _ = η*(d.tau*C z/(d.alpha*d.h)*(d.base j/z j)) := by ring
    _ ≤ η*M := by
      apply mul_le_mul_of_nonneg_left _ hη.le
      unfold M weight
      exact mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hU.2 hτ) hden.le) hsum
        hnr (div_nonneg (mul_nonneg hτ hU0) hden.le)
    _ ≤ η*(1+M) := by gcongr; linarith
    _ = ε := heq

noncomputable def adaptiveBits (Q : Nat) (d : Oracle.Data ℝ J) (c : Circuit J)
    (ε : ℝ) (z : Fin J→ℝ) :=
  precisionBits Q (relativeNeed d (coarseUpper Q c z) ε z)

/-- The gradient returned by the second finite evaluation. -/
noncomputable def adaptiveGradient (Q : Nat) (d : Oracle.Data ℝ J) (c : Circuit J)
    (ε : ℝ) (z : Fin J→ℝ) : Fin J→ℝ :=
  let b := adaptiveBits Q d c ε z
  fun j=>signedReal b (roundedService b c z).gradient[j.val]

-- Sketch: choose the actual local precision from the coarse circuit
-- value and the saddle scalings, then transfer the weighted error.
theorem adaptiveGradient_error (Q : Nat) (d : Oracle.Data ℝ J) (c : Circuit J)
    (ε : ℝ) (z : Fin J→ℝ) (hs : c.SafeAtZero)
    (hQ : 1≤Q) (hn : c.size≤Q) (hdeg : ∀ j : Fin c.size,c.dag.degrees[j.val]≤Q)
    (hε : 0<ε) (hτ : 0≤d.tau) (ha : 0<d.alpha) (hh : 0<d.h)
    (hb : ∀ j, 0≤d.base j) (hz : z∈posOrthant) (j : Fin J) :
    |d.base j/(d.alpha*d.h)*(d.tau*(adaptiveGradient Q d c ε z j-costGrad c.cost z j))|≤ε := by
  let U := coarseUpper Q c z
  let η := relativeNeed d U ε z
  let b := adaptiveBits Q d c ε z
  have hU := coarseUpper_bound c hs z hz Q hQ hn hdeg
  have hη := relativeNeed_pos d U ε z (hU.1.trans hU.2) hε hτ ha hh hb hz
  have ⟨hbp,hscale⟩ := precisionBits_enough (Q:=Q) hη
  exact scaled_error d c.cost U ε z (adaptiveGradient Q d c ε z) hU hε hτ ha hh hb hz
    (weighted_finite c hs z hz Q hQ hn hdeg hη b hbp hscale
      (literalRound b) (fun j=>literalRound b (z j)) (roundedService_rep b z)) j

end BlockFlow.Applications.Circuit.Local.Final
