import BlockFlow.Impl.Finite.TrimmedCall
import BlockFlow.Impl.Finite.ReducedKernel
import BlockFlow.Ipm.Driver.RefineShape

/-!
# Rational reduced-instance parameters after a finite trim

Only the fivefold inflated target and the actual trimmed invariant
matter for the scalar call. The rational shape schedule still uses
the active countdown and observed family count, even when the
trimmed point is the output of the conservative grid machine.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Ipm.Driver
open BlockFlow.Ipm.Driver.LinearProblem BlockFlow.Ipm.Loop BlockFlow.Ipm.PriceRep
open BlockFlow.Approx.Level BlockFlow.Impl.Settings BlockFlow.Impl.Online
open BlockFlow.Algo

variable {I : BlockInstance} (d : LinearProblem I)
variable {phase : Phase} {r : ℕ} {s t : IpmState I}
variable (hJ : I.J = I.m) (hL : d.L = 1) (hε : d.ε = 1)
variable (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase r s)
variable (ht : TrimmedInv (costGrad I.totalCost) d.ε t) (hΓ : t.Γ = 5*s.Γ)
variable (cuts : List (Finset (Fin (I.n + I.m)))) (a : ℕ)
variable (hc : CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I t.X)
  cuts (cutQuality d.R a) (cutOverlap d.R))

include hs hΓ

/-- The actual grid trim has the same public inflated target
as the original exact trim. -/
-- Sketch: The active state's countdown fixes its Γ and trimming
-- multiplies it by exactly five.
theorem reduced_trimmed_gamma :
    t.Γ = gamma I.m (169*scaleBits d.R-r) := by
  rw [hΓ, hs.gamma_eq]
  unfold Schedule.gamma gamma
  change 5 * (9 * (I.m : ℝ) / 2 ^ (169*scaleBits d.R-r)) = _
  ring

include hJ hL hε

/-- The same rational settings are valid at the finite trimmed
point's actual inflated target. -/
-- Sketch: Substitute the exact target and the singleton dimensions.
theorem reduced_trimmed_params :
    (shapeParams a (reducedShape d r cuts.length)).Valid I.m
      t.Γ d.L d.ε (cutQuality d.R a) (refineDimension I cuts.length) := by
  rw [reduced_trimmed_gamma d hs hΓ, ← reduced_dim hJ cuts.length, hL, hε]
  have hm : 0 < I.m := by exact_mod_cast (show (0 : ℝ) < I.m by linarith [d.edges])
  exact params_valid I.m (169*scaleBits d.R-r) cuts.length
    (shapeQuality a (reducedShape d r cuts.length)) hm

/-- Prepare the actual finite trimmed point using the rational
shape parameters and represented sparse cut family. -/
noncomputable def reducedTrimmedCall :
    TrimmedCallInput t d.w d.L d.ε ht.stage.tau_pos.le :=
  prepareTrimmed d.curvature d.edges d.eps_pos d.eps_le d.w d.linear d.singleton ht
    cuts (by linarith [cutQuality_one d.R a]) hc (shapeParams a (reducedShape d r cuts.length))
    (reduced_trimmed_params d hJ hL hε hs hΓ cuts a)

/-- The actual prepared call has the shape-only trial plan. -/
-- Sketch: Its numbered dimensions and numerical parameters
-- alone determine the public solve plan.
theorem reducedTrimmed_plan (hK : I.K = I.m) :
    (reducedTrimmedCall d hJ hL hε hs ht hΓ cuts a hc).plan =
      shapePlan a (reducedShape d r cuts.length) := by
  let c := reducedTrimmedCall d hJ hL hε hs ht hΓ cuts a hc
  have he : (RefineShape.ofProblem I c.cuts.length).plan c.params c.overlap = c.plan := by
    rw [RefineShape.plan, RefineShape.dim_eq, TrimmedCallInput.plan,
      linearPlan, ← PublicPlan.settings_eq]
    rfl
  rw [← he]
  change (RefineShape.ofProblem I cuts.length).plan
    (shapeParams a (reducedShape d r cuts.length)) (cutOverlap d.R) = _
  unfold Settings.shapePlan RefineShape.ofProblem
  rw [hJ,hK]
  rfl

/-- The finite trimmed call inherits the public power envelope
for parameters independently of its actual point. -/
-- Sketch: Apply the represented sparse dimension and rational
-- settings sizes to this cut family's true number of columns.
theorem reducedTrimmed_sizes (sz : (I.n + I.m : ℝ) ≤ d.R) :
    ParameterSizes (reducedTrimmedCall d hJ hL hε hs ht hΓ cuts a hc).params
      (dyadicScale d.R) (cutDegree a) := by
  have hN := refineDimension_power d.data.two_le sz (cutOverlap_pow d.data.two_le a)
    cuts hc.overlap hc.nonempty
  rw [← reduced_dim hJ cuts.length] at hN
  have hm : 0 < I.m := by exact_mod_cast (show (0 : ℝ) < I.m by linarith [d.edges])
  exact params_sizes d.R I.m (169*scaleBits d.R-r) cuts.length
    (shapeQuality a (reducedShape d r cuts.length)) (cutDegree a) d.data.two_le hm
    (d.data.edges_le.trans (le_dyadicScale d.R)) (Nat.sub_le _ _)
    (cutQuality_pow d.data.two_le a) hN

/-- The actual finite scalar program is funded after the
represented grid trim, with the same solver scale and degree. -/
-- Sketch: Use the general trimmed-call funding theorem directly.
theorem reducedTrimmed_funded (sz : (I.n + I.m : ℝ) ≤ d.R) :
    ∃ rs vs ε ζ, (trimmedProgram d (reducedTrimmedCall d hJ hL hε hs ht hΓ cuts a hc)
      (cutDegree a)).Funded rs vs ε ζ :=
  trimmedProgram_funded d _ ht sz (cutOverlap_pow d.data.two_le a)
    (reducedTrimmed_sizes d hJ hL hε hs ht hΓ cuts a hc sz)

/-- The sampled word count agrees with the same public paired-bit
schedule at the observed family count. -/
-- Sketch: Both bit counts are the scalar plan's K and paired width.
theorem reducedTrimmed_bitCount (hK : I.K = I.m) :
    let c := reducedTrimmedCall d hJ hL hε hs ht hΓ cuts a hc
    let schedule := shapePlan a (reducedShape d r cuts.length)
    chosenRetries d.R a * (trimmedProgram d c (cutDegree a)).bitCount =
      chosenRetries d.R a * (schedule.K * (schedule.bits + schedule.bits)) := by
  intro c schedule
  have he : c.plan = schedule := reducedTrimmed_plan d hJ hL hε hs ht hΓ cuts a hc hK
  change chosenRetries d.R a * (c.plan.K * 2 * c.plan.bits) = _
  rw [he]
  ring

end BlockFlow.Impl.Finite
