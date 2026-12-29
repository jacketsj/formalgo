import BlockFlow.Ipm.Nonlinear.Native.StartupRootCeil
import BlockFlow.Ipm.Nonlinear.Parameters.PublicCountFuel

/-! # Native computation of the public trial iteration count

The integer risk constant and declared block-width bound are public
schedule inputs. Network dimensions, curvature, accuracy and the
computed scale exponent are read from represented scalar cells.
The cap is built by field arithmetic and its square-root-divided
ceiling uses the runtime search proved in the preceding modules.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Startup.TrialCount

open Engine NativeReal IndexedExpr BlockFlow.Gen BlockFlow.Ipm.Nonlinear.Parameters
open BlockFlow.Ipm.Nonlinear

def region (r j : ℕ) : Prop := r ≤ j ∧ j < r+23

def expr (n m curvature ell k a : ℕ) : IndexedExpr :=
  .app .mul (.app .mul (.app .mul
    (.app .mul (.lit (hierarchyTrialConstantNat a : ℝ)) (.app .add (.reg n) (.reg m)))
    (.lit (k:ℝ))) (.reg curvature)) (Derived.power ell 24)

def capCode (r n m curvature ell k a : ℕ) : Code :=
  IndexedExpr.assign (r+1) (.lit (r:ℝ)) (expr n m curvature ell k a)

def code (r n m curvature ell eps k a : ℕ) : Code :=
  (capCode r n m curvature ell k a).thenDo (RootCeil.code (r+5) r eps)

variable {I : BlockInstance} (d : Problem I) (a : ℕ)
variable {r n m curvature ell eps : ℕ} {t : Memory}

-- Sketch: Evaluate the exact public polynomial cap with the
-- represented dyadic exponent and the original numerical inputs.
theorem cap_runs (hn : t.read n = I.n) (hm : t.read m = I.m)
    (hL : t.read curvature = d.L) (hell : t.read ell = (scaleBits d.R : ℝ))
    (hn' : ¬region r n) (hm' : ¬region r m) (hL' : ¬region r curvature) (hell' : ¬region r ell) :
    ∃ u, (capCode r n m curvature ell (Raw.width I) a).Runs sem t u 61 ∧
      u.read r = Raw.stepScale d a ∧ PreservesOutside t u (fun j => r ≤ j ∧ j < r+5) := by
  have hreg {j : ℕ} (hj : ¬region r j) : ¬scratch (r+1) 4 j := by
    unfold region at hj; unfold scratch; omega
  have hN : Computes t (fun j => ¬scratch (r+1) 4 j) (.reg n) (I.n:ℝ) := .reg (hreg hn') hn
  have hM : Computes t (fun j => ¬scratch (r+1) 4 j) (.reg m) (I.m:ℝ) := .reg (hreg hm') hm
  have hcurv : Computes t (fun j => ¬scratch (r+1) 4 j) (.reg curvature) d.L := .reg (hreg hL') hL
  have hexp : Computes t (fun j => ¬scratch (r+1) 4 j) (.reg ell) (scaleBits d.R:ℝ) := .reg (hreg hell') hell
  have h' := ((((Computes.lit (t := t) (R := fun j => ¬scratch (r+1) 4 j)
    (hierarchyTrialConstantNat a : ℝ)).mul (hN.add hM)).mul
    (Computes.lit (Raw.width I : ℝ))).mul hcurv).mul (Derived.power_computes hexp 24)
  have he : (hierarchyTrialConstantNat a:ℝ)*((I.n:ℝ)+I.m)*Raw.width I*d.L*
      (scaleBits d.R:ℝ)^24 = Raw.stepScale d a := by
    rw [hierarchyTrialConstantNat_cast]
    rfl
  have hcap : Computes t (fun j => ¬scratch (r+1) 4 j)
      (expr n m curvature ell (Raw.width I) a) (Raw.stepScale d a) := he ▸ h'
  obtain ⟨u,hu,hv,hf⟩ := IndexedExpr.assign_runs
    (Computes.lit (t := t) (R := fun j => ¬scratch (r+1) 4 j) (r:ℝ)) hcap
    (r+1) 4 (fun _ h => h) (by change 1 ≤ 4; decide) (by
      simp only [expr,space]
      have h := Derived.power_space ell 24
      omega)
  refine ⟨u,?_,hv,hf.mono ?_⟩
  · exact hu
  · intro j hj
    rcases hj with h|rfl
    · unfold scratch at h; omega
    · omega

-- Sketch: The existing bound on the public square-root-divided
-- ceiling also bounds the squared threshold by 2^(2*fuel). This
-- gives a uniform bound on the actual exponential upper search.
theorem squared_scaleBits : scaleBits ((Raw.stepScale d a)^2/d.ε) ≤
    2*trialStepsFuel a (scaleBits d.R) := by
  let fuel := trialStepsFuel a (scaleBits d.R)
  have h := trialSteps_funded d a
  have hc : (Tape.trialSteps d a : ℝ) ≤ (2:ℝ)^fuel := by exact_mod_cast h
  have hq : Raw.stepScale d a/Real.sqrt d.ε ≤ (2:ℝ)^fuel := (Nat.le_ceil _).trans hc
  have hs : 0 ≤ Raw.stepScale d a/Real.sqrt d.ε := div_nonneg (Raw.stepScale_nonneg d a) (Real.sqrt_nonneg _)
  apply (scaleBits_le_iff _ _).mpr
  change (Raw.stepScale d a)^2/d.ε ≤ (2:ℝ)^(2*fuel)
  rw [Nat.mul_comm 2 fuel,pow_mul]
  have he : (Raw.stepScale d a/Real.sqrt d.ε)^2 = (Raw.stepScale d a)^2/d.ε := by
    rw [div_pow,Real.sq_sqrt d.eps_pos.le]
  rw [← he]
  exact pow_le_pow_left₀ hs hq 2

/-- Exactly the second field of the public execution counts. Its
runtime work is bounded by the existing public count funding and
computed scale exponent. -/
theorem runs (hn : t.read n = I.n) (hm : t.read m = I.m) (hL : t.read curvature = d.L)
    (hell : t.read ell = (scaleBits d.R : ℝ)) (he : t.read eps = d.ε)
    (hn' : ¬region r n) (hm' : ¬region r m) (hL' : ¬region r curvature)
    (hell' : ¬region r ell) (he' : ¬region r eps) :
    ∃ u w, w ≤ 83+54*trialStepsFuel a (scaleBits d.R) ∧
      (code r n m curvature ell eps (Raw.width I) a).Runs sem t u w ∧
      u.read (r+11) = (Tape.trialSteps d a : ℝ) ∧ PreservesOutside t u (region r) := by
  obtain ⟨v,hv,hcap,hf⟩ := cap_runs d a hn hm hL hell hn' hm' hL' hell'
  have he'₀ : ¬(r ≤ eps ∧ eps < r+5) := fun h => he' (by unfold region; omega)
  have hε := (hf _ he'₀).trans he
  obtain ⟨u,hu,hval,hkeep⟩ := RootCeil.runs (r := r+5) (scale := r) (eps := eps) hcap hε
    (by unfold RootCeil.region; omega) (by unfold RootCeil.region region at *; omega)
    (Raw.stepScale_nonneg d a) d.eps_pos
  have hb := squared_scaleBits d a
  refine ⟨u,61+(27*scaleBits ((Raw.stepScale d a)^2/d.ε)+22),by omega,
    hv.thenDo hu,hval,?_⟩
  exact (hf.trans hkeep).mono fun j hj => by unfold RootCeil.region region at *; omega

end BlockFlow.Ipm.Nonlinear.Native.Startup.TrialCount
