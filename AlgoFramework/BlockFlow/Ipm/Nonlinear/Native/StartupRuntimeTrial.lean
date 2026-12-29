import BlockFlow.Ipm.Nonlinear.Native.StartupTrialCount

/-! # Native trial count with runtime width

The block-width bound is now an ordinary represented input cell.
Only the risk exponent determines a code literal; all graph sizes,
width, curvature and scale data are read at runtime.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Startup.RuntimeTrial

open Engine NativeReal IndexedExpr BlockFlow.Gen BlockFlow.Ipm.Nonlinear.Parameters
open BlockFlow.Ipm.Nonlinear

def region (r j : ℕ) : Prop := r ≤ j ∧ j < r+23

def expr (n m curvature ell k a : ℕ) : IndexedExpr :=
  .app .mul (.app .mul (.app .mul
    (.app .mul (.lit (hierarchyTrialConstantNat a : ℝ)) (.app .add (.reg n) (.reg m)))
    (.reg k)) (.reg curvature)) (Derived.power ell 24)

def capCode (r n m curvature ell k a : ℕ) : Code :=
  IndexedExpr.assign (r+1) (.lit (r:ℝ)) (expr n m curvature ell k a)

def code (r n m curvature ell eps k a : ℕ) : Code :=
  (capCode r n m curvature ell k a).thenDo (RootCeil.code (r+5) r eps)

variable {I : BlockInstance} (d : Problem I) (a : ℕ)
variable {r n m curvature ell eps width : ℕ} {t : Memory}

-- Sketch: Evaluate the exact public polynomial cap with the
-- represented dyadic exponent and the original numerical inputs.
theorem cap_runs (hn : t.read n = I.n) (hm : t.read m = I.m)
    (hL : t.read curvature = d.L) (hell : t.read ell = (scaleBits d.R : ℝ))
    (hk : t.read width = (Raw.width I : ℝ)) (hk' : ¬region r width)
    (hn' : ¬region r n) (hm' : ¬region r m) (hL' : ¬region r curvature) (hell' : ¬region r ell) :
    ∃ u, (capCode r n m curvature ell width a).Runs sem t u 61 ∧
      u.read r = Raw.stepScale d a ∧ PreservesOutside t u (fun j => r ≤ j ∧ j < r+5) := by
  have hreg {j : ℕ} (hj : ¬region r j) : ¬scratch (r+1) 4 j := by
    unfold region at hj; unfold scratch; omega
  have hN : Computes t (fun j => ¬scratch (r+1) 4 j) (.reg n) (I.n:ℝ) := .reg (hreg hn') hn
  have hM : Computes t (fun j => ¬scratch (r+1) 4 j) (.reg m) (I.m:ℝ) := .reg (hreg hm') hm
  have hcurv : Computes t (fun j => ¬scratch (r+1) 4 j) (.reg curvature) d.L := .reg (hreg hL') hL
  have hexp : Computes t (fun j => ¬scratch (r+1) 4 j) (.reg ell) (scaleBits d.R:ℝ) := .reg (hreg hell') hell
  have hW : Computes t (fun j => ¬scratch (r+1) 4 j) (.reg width) (Raw.width I : ℝ) :=
    .reg (hreg hk') hk
  have h' := ((((Computes.lit (t := t) (R := fun j => ¬scratch (r+1) 4 j)
    (hierarchyTrialConstantNat a : ℝ)).mul (hN.add hM)).mul
    hW).mul hcurv).mul (Derived.power_computes hexp 24)
  have he : (hierarchyTrialConstantNat a:ℝ)*((I.n:ℝ)+I.m)*Raw.width I*d.L*
      (scaleBits d.R:ℝ)^24 = Raw.stepScale d a := by
    rw [hierarchyTrialConstantNat_cast]
    rfl
  have hcap : Computes t (fun j => ¬scratch (r+1) 4 j)
      (expr n m curvature ell width a) (Raw.stepScale d a) := he ▸ h'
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

/-- Exactly the second field of the public execution counts. Its
runtime work is bounded by the existing public count funding and
computed scale exponent. -/
theorem runs (hn : t.read n = I.n) (hm : t.read m = I.m) (hL : t.read curvature = d.L)
    (hell : t.read ell = (scaleBits d.R : ℝ)) (he : t.read eps = d.ε)
    (hk : t.read width = (Raw.width I : ℝ)) (hk' : ¬region r width)
    (hn' : ¬region r n) (hm' : ¬region r m) (hL' : ¬region r curvature)
    (hell' : ¬region r ell) (he' : ¬region r eps) :
    ∃ u w, w ≤ 83+54*trialStepsFuel a (scaleBits d.R) ∧
      (code r n m curvature ell eps width a).Runs sem t u w ∧
      u.read (r+11) = (Tape.trialSteps d a : ℝ) ∧ PreservesOutside t u (region r) := by
  obtain ⟨v,hv,hcap,hf⟩ := cap_runs d a hn hm hL hell hk hk' hn' hm' hL' hell'
  have he'₀ : ¬(r ≤ eps ∧ eps < r+5) := fun h => he' (by unfold region; omega)
  have hε := (hf _ he'₀).trans he
  obtain ⟨u,hu,hval,hkeep⟩ := RootCeil.runs (r := r+5) (scale := r) (eps := eps) hcap hε
    (by unfold RootCeil.region; omega) (by unfold RootCeil.region region at *; omega)
    (Raw.stepScale_nonneg d a) d.eps_pos
  have hb := TrialCount.squared_scaleBits d a
  refine ⟨u,61+(27*scaleBits ((Raw.stepScale d a)^2/d.ε)+22),by omega,
    hv.thenDo hu,hval,?_⟩
  exact (hf.trans hkeep).mono fun j hj => by unfold RootCeil.region region at *; omega

end BlockFlow.Ipm.Nonlinear.Native.Startup.RuntimeTrial
