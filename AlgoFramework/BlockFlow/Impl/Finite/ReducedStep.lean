import BlockFlow.Impl.Finite.OuterExecution

/-!
# One reduced refinement after a represented trim

The solver uses the counted retry program and the update reads the
actual rational parameter record. The input representation is fixed
here by the mathematical serializer. The schedule and total probability
are independent of the numerical values on the tape.
-/

namespace BlockFlow.Impl.Finite.Outer

open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver
open BlockFlow.Ipm.GridTrim BlockFlow.Ipm.PriceRep BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Approx.Level BlockFlow.Ipm.Driver.LinearProblem

variable {I : BlockInstance} {V : Type} (d : LinearProblem I)
variable {phase : Phase} {r : ℕ} {s : IpmState I}
variable (hJ : I.J = I.m) (hL : d.L = 1) (hε : d.ε = 1)
variable (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase (r + 1) s)
variable (p : PointData I.n I.m I.J) (S : ℕ) (st : I.Stage) (Γ : ℝ)
variable (ht : TrimmedInv (costGrad I.totalCost) d.ε (p.model S st Γ))
variable (hΓ : Γ = 5 * s.Γ)
variable (cuts : List (Finset (Fin (I.n + I.m)))) (a : ℕ)
variable (hc : CutCoords.SparseGuarantee (splitGraph I.G)
  (splitWeights I (p.model S st Γ).X) cuts (cutQuality d.R a) (cutOverlap d.R))
variable (x : IpmIn V I.n I.m I.J cuts.length I.K)

-- Sketch: The funded solver gives strict residual and progress margins.
-- Identify alpha and h by the public settings plan. Apply the readout
-- bound, and rewrite the tape length using the shape alone.
theorem reduced_step (hK : I.K = I.m) (hS : sharpGrid d.R ≤ S) (hst : st = s.st)
    (sz : (I.n + I.m : ℝ) ≤ d.R)
    (hi : ∀ w e, e ∈ x.inc w ↔ x.tail e = w ∨ x.head e = w)
    (htail : x.tail = I.G.tail) (hhead : x.head = I.G.head)
    (hcuts : ∀ j : Fin cuts.length, (x.cuts j).toFinset = cuts.get j) :
    let c := reducedTrimmedCall d hJ hL hε hs ht hΓ cuts a hc
    let z := trimmedProgram d c (cutDegree a)
    let shape := reducedShape d (r + 1) cuts.length
    let schedule := Settings.shapePlan a shape
    let retries := chosenRetries d.R a
    let params := (settingsPlan a shape).value.param
    StepSpec d S st Γ (fun xs => execute p x S z.n params (z.retryInput retries xs))
      phase r (retries * (schedule.K * (schedule.bits + schedule.bits))) retries
      (4 * (solverCoeff a * (I.n + I.m) * (scaleBits d.R : ℝ) ^ 27) +
        ((1 + 150 * (I.n + I.m + I.J + cuts.length + Point.volume x + 1) : ℕ) : ℝ)) := by
  intro c z shape schedule retries params
  have hsolve := reduced_owned d hJ hL hε hs ht hΓ cuts a hc hst sz
  have hbits : retries * z.bitCount =
      retries * (schedule.K * (schedule.bits + schedule.bits)) :=
    reducedTrimmed_bitCount d hJ hL hε hs ht hΓ cuts a hc hK
  rw [← hbits]
  have hu := settings_update_parameters a shape
  exact execute_spec d p S st Γ c (cutDegree a) x hs hS hst hΓ hi htail hhead hcuts
    (overlap_eight d.data.two_le) params hu.1 hu.2 retries _ hsolve

end BlockFlow.Impl.Finite.Outer
