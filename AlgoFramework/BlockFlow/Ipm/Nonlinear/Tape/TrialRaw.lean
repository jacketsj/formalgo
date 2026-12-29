import BlockFlow.Ipm.Nonlinear.Tape.Attempt
import BlockFlow.Ipm.Nonlinear.Raw.Refinement
import BlockFlow.Ipm.Nonlinear.Size.Sampling

/-! # Raw capped trial on a bounded bit source

The numerical process is the unchanged Raw.trial. Its fair
pair table now comes from the shared bit source. A further
guard limits the reserved bits before issuing any request.
The guard passes on every good reference job.
-/
namespace BlockFlow.Ipm.Nonlinear.Tape

open Engine Engine.Stochastic BlockFlow.Gen BinaryReplay Driver Loop Saddle Refine
open BlockFlow.Rbcd BlockFlow.Rbcd.Budget Raw Size BlockFlow.Spec

variable {I : BlockInstance} (d : Problem I) (a : ℕ)

/-- Extra bits only when there are more declared blocks than edges.
For a partition into nonempty blocks the exponent is one. -/
noncomputable def blockExponent (I : BlockInstance) :=
  if I.K ≤ I.m then 1 else scaleBits I.K

noncomputable def samplingWidth : ℕ :=
  (39 * cutDegree a + max (cutDegree a + 20) (blockExponent I) + 1023) * scaleBits d.R

theorem blocks_le : (I.K : ℝ) ≤ B (d := d) ^ blockExponent I := by
  unfold blockExponent
  split
  next hm =>
    rw [pow_one]
    exact (show (I.K : ℝ) ≤ I.m by exact_mod_cast hm).trans
      (d.data.edges_le.trans (le_dyadicScale d.R))
  next =>
    exact (le_dyadicScale I.K).trans (pow_le_pow_left₀ (by norm_num)
      (d.data.two_le.trans (le_dyadicScale d.R)) _)

noncomputable def trialSteps : ℕ := ⌈stepScale d a / Real.sqrt d.ε⌉₊

noncomputable def numericalBudget : ℕ :=
  retryBits (samplingWidth d a) (trialSteps d a) (2 * chosenRetries d.R a)

variable {s : IpmState I} (h : Ready d s) (cs : Cuts I)

noncomputable def requestedBits : ℕ :=
  retryBits (config d a h cs).b.bits (config d a h cs).b.K (2 * chosenRetries d.R a)

noncomputable def rawTrialM : Method Ret (Option (IpmState I)) :=
  let S := saddle d a h cs
  let p := params d s (cutQuality d.R a) cs
  let row : ℝ := 2 * cutOverlap d.R + 1
  let u := config d a h cs
  let U := u.initial
  let b := u.b
  let select := S.sel2 (rate U (row * width I)) b.D
  let fee := fun (z : Iter S) g => if Cap.IsBlock S (select z.1 z.2 g) then 1 else 0
  let P := S.genProcess select (Raw.response d h (qualityCert d a) cs (cutOverlap d.R) (width I)) (cutoff U)
  (Option.map fun z => refineResultNum (point d s) cs p z.val.1 z.val.2) <$>
    cappedM b.bits b.K P fee (0,0) (Algo.Passes S p.eta)
      (2 / (width I : ℝ)) (chosenRetries d.R a)

theorem rawTrialM_law :
    (rawTrialM d a h cs).interpret fair =
      Raw.trial d h (qualityCert d a) cs (cutOverlap d.R) (width I) (chosenRetries d.R a) := by
  unfold rawTrialM Raw.trial
  dsimp only
  rw [Method.interpret_pmf_map,cappedM_law]

theorem rawTrialM_within :
    (rawTrialM d a h cs).Within (fun _ => 1) (requestedBits d a h cs) := by
  unfold rawTrialM
  dsimp only
  exact (cappedM_within _ _ _ _ _ _ _ _).map _

/-- Numerical guards, including the actual required randomness. -/
def Funded : Prop := Fits d a h cs ∧ requestedBits d a h cs ≤ numericalBudget d a

-- Sketch: The chosen public precision and iteration bounds both
-- apply to a good reference job, so their product funds every
-- amplified retry table.
theorem fits_good (c : Work.ActiveJob d a) :
    Funded d a (ready d c.active) c.cuts := by
  have hf := Raw.fits d a c
  refine ⟨hf,?_⟩
  have hm : 1 ≤ I.m := by exact_mod_cast d.edges
  have hp := sampling_bits c.toCall (hierarchy_envelope a c.toCall) (Work.width_le hm) (blocks_le d)
  have hbits : (config d a (ready d c.active) c.cuts).b.bits ≤ samplingWidth d a := hp
  have hsteps : (config d a (ready d c.active) c.cuts).b.K ≤ trialSteps d a := by
    have hle := (step_test d a _).mp hf.steps
    exact_mod_cast hle.trans (Nat.le_ceil (stepScale d a / Real.sqrt d.ε))
  unfold requestedBits numericalBudget
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right 2 hsteps) hbits)

noncomputable def fundedTrialM : Method Ret (Option (IpmState I)) := by
  classical
  exact if Funded d a h cs then rawTrialM d a h cs else pure none

noncomputable def fundedTrial : PMF (Option (IpmState I)) := by
  classical
  exact if Funded d a h cs then
    Raw.trial d h (qualityCert d a) cs (cutOverlap d.R) (width I) (chosenRetries d.R a)
  else PMF.pure none

theorem fundedTrialM_law : (fundedTrialM d a h cs).interpret fair = fundedTrial d a h cs := by
  unfold fundedTrialM fundedTrial
  split
  · exact rawTrialM_law d a h cs
  · rfl

theorem fundedTrialM_within : (fundedTrialM d a h cs).Within (fun _ => 1) (numericalBudget d a) := by
  unfold fundedTrialM
  split
  · exact (rawTrialM_within d a h cs).mono (show Funded d a h cs from ‹_›).2
  · exact Method.within_pure _ _

end BlockFlow.Ipm.Nonlinear.Tape
