import BlockFlow.Ipm.Nonlinear.Tape.Attempt
import BlockFlow.Ipm.Nonlinear.Cap.Backend

/-! # The actual nonlinear capped saddle sampler on a flat bit tape

The sampler uses the live call's public Plan, including its
dyadic alphabet and trial length. This refines Cap.attemptLaw
without changing its residual proof or cap.
-/
namespace BlockFlow.Ipm.Nonlinear.Tape

open Engine Engine.Independent BlockFlow.Gen BinaryReplay Refine

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap) (k : ℕ)

/-- Exact number of bit slots reserved by the amplified call. -/
noncomputable abbrev allowance (t : ℕ) : ℕ :=
  retryBits (callPlan c k).bits (callPlan c k).K (2 * t)

noncomputable def callM (t : ℕ) : Method Ret (Option c.Accepted) :=
  cappedM (callPlan c k).bits (callPlan c k).K (Cap.process c k (Cap.update c k))
    (Cap.charge c k) (0,0) (Algo.Passes c.saddle c.params.eta) (2 / (k : ℝ)) t

theorem callM_law (t : ℕ) :
    (callM c k t).interpret fair = Cap.attemptLaw c k t :=
  cappedM_law _ _ _ _ _ _ _ _

theorem callM_within (t : ℕ) :
    (callM c k t).Within (fun _ => 1) (allowance c k t) :=
  cappedM_within _ _ _ _ _ _ _ _

theorem callM_offset (xs : List ℕ) (i t : ℕ) :
    (run xs (callM c k t) i).2 = i + allowance c k t := by
  unfold callM
  rw [cappedM_run]

/-- The input tape may include further digits allocated for later
adaptive calls. A funded prefix still realizes the same PMF. -/
theorem callM_tapeLaw (t N : ℕ) (h : allowance c k t ≤ N) :
    (tapePMF (Law.uniform (Fin 2)) N).map
      (fun xs => (run (xs.map Fin.val) (callM c k t) 0).1) =
        Cap.attemptLaw c k t :=
  cappedM_tapeLaw _ _ _ _ _ _ _ _ N h

theorem callM_almost (hk : BlockWidth I k) (t N : ℕ) (h : allowance c k t ≤ N) :
    Almost (tapePMF (Law.uniform (Fin 2)) N)
      (fun xs => (run (xs.map Fin.val) (callM c k t) 0).1 ≠ none)
      (ENNReal.ofReal ((1 / 4 : ℝ) ^ t)) := by
  have ha := Cap.attemptLaw_almost c k hk t
  rw [← callM_tapeLaw c k t N h] at ha
  unfold Almost at *
  rw [PMF.toOuterMeasure_map_apply] at ha
  exact ha

end BlockFlow.Ipm.Nonlinear.Tape
