import BlockFlow.Impl.Finite.Serialization.Concrete
import BlockFlow.Impl.Finite.OuterExecutionWidth

/-!
# Running the solver from serialized data

Separate preparation from execution. The cost here starts at a
prepared settings record and sparse payload, and includes every retry,
the acceptance decision and the represented primal and price updates.
-/

namespace BlockFlow.Impl.Finite.Serialization

open BlockFlow.Impl.Finite.Outer
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver
open BlockFlow.Ipm.GridTrim BlockFlow.Ipm.PriceRep BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Approx.Level BlockFlow.Ipm.Driver.LinearProblem

def kernel {n m J L K : ℕ} (p : PointData n m J) (x : IpmIn ℚ n m J L K)
    (S ell a : ℕ) (u : SettingsData) (rows : Payload) (xs : List (Fin 2)) :=
  execute p x S (grid ell (cutDegree a)) u.param (input ell a u rows xs)

variable {I : BlockInstance} (d : LinearProblem I)
variable {phase : Phase} {r : ℕ} {s : IpmState I}
variable (hJ : I.J = I.m) (hL : d.L = 1) (hε : d.ε = 1)
variable (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase (r + 1) s)
variable (p : PointData I.n I.m I.J) (S : ℕ) (st : I.Stage) (Γ : ℝ)
variable (ht : TrimmedInv (costGrad I.totalCost) d.ε (p.model S st Γ))
variable (hΓ : Γ = 5 * s.Γ)
variable (cuts : List (Finset (Fin (I.n + I.m)))) (a : ℕ)
variable (hc : CutCoords.SparseGuarantee (splitGraph I.G)
  (splitWeights I (p.model S st Γ).X) cuts (cutQuality d.R a) (cutOverlap d.R))
variable (x : IpmIn ℚ I.n I.m I.J cuts.length I.K)

variable (hx : let u := shapeParams a (reducedShape d (r + 1) cuts.length)
  x.real.Rep I (p.model S st Γ).X (p.model S st Γ).y st d.w cuts u.alpha u.h u.mu)
variable (data : SysData ℚ (I.m + (I.m + I.J)) (cuts.length + I.J) (I.m + (I.m + I.K)))
variable (f : FCoefs ℚ (I.m + (I.m + I.J)))
variable (he : data.real = (buildVal x.real).1) (hf : realCoefs f = (buildVal x.real).2)

include hJ hL hε hs ht hΓ hc hx he hf

-- Sketch: Recover the represented call on the very same sparse
-- arrays, then apply its universal tape law to the finite input.
theorem kernel_spec (hK : I.K = I.m) (hS : sharpGrid d.R ≤ S) (hst : st = s.st)
    (sz : (I.n + I.m : ℝ) ≤ d.R) :
    let ell := scaleBits d.R
    let u := (settingsPlan a (reducedShape d (r + 1) cuts.length)).value
    StepSpec d S st Γ (kernel p x S ell a u (payload data f (grid ell (cutDegree a))))
      phase r (tapeSize ell a u) ((a + 15) * ell)
      (4 * (solverCoeff a * (I.n + I.m) * (ell : ℝ) ^ 27) +
        ((1 + 150 * (I.n + I.m + I.J + cuts.length + Point.volume x + 1) : ℕ) : ℝ)) := by
  intro ell u
  let c := concrete d hJ hL hε hs ht hΓ cuts a hc x hx data he
  let z := trimmedProgram d c (cutDegree a)
  let retries := chosenRetries d.R a
  have hk : kernel p x S ell a u (payload data f (grid ell (cutDegree a))) =
      fun xs => execute p x S z.n u.param (z.retryInput retries xs) := by
    funext xs
    exact congrArg (execute p x S z.n u.param)
      (concrete_input d hJ hL hε hs ht hΓ cuts a hc x hx data he hK hf xs)
  have hm := concrete_matches d hJ hL hε hs ht hΓ cuts a hc x hx data he hK
  have hb : tapeSize ell a u = retries * z.bitCount := by
    unfold tapeSize
    rw [hm.iterations, hm.digits]
    change retries * (z.K * (c.plan.bits + c.plan.bits)) = retries * (z.K * 2 * c.plan.bits)
    ring
  rw [hk, hb]
  have hu := settings_update_parameters a (reducedShape d (r + 1) cuts.length)
  have hsolve := concrete_owned d hJ hL hε hs ht hΓ cuts a hc x hx data he hst sz
  have ht' : x.tail = I.G.tail := hx.1
  have hh' : x.head = I.G.head := hx.2.1
  have hi : ∀ w e, e ∈ x.inc w ↔ x.tail e = w ∨ x.head e = w := by
    rw [ht', hh']
    exact hx.2.2.2.2.2.2.2.1
  have hcuts : ∀ j, (x.cuts j).toFinset = cuts.get j :=
    fun j => (hx.2.2.2.2.2.2.2.2.2.2.2.1 j).1
  exact execute_spec d p S st Γ c (cutDegree a) x hs hS hst hΓ hi ht' hh' hcuts
    (overlap_eight d.data.two_le) u.param hu.1 hu.2 retries _ hsolve

end BlockFlow.Impl.Finite.Serialization
