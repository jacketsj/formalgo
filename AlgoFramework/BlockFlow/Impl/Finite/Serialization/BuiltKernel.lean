import BlockFlow.Impl.Finite.Serialization.Kernel
import BlockFlow.Impl.BuildRat.Measured

/-!
# From finite IPM data to the represented output

First evaluate the sparse builder. Then execute the solver with its
actual rows and the retained public settings. The kernel charge here
measures the solver and numerical update. Builder, serialization and
settings are accounted separately.
-/

namespace BlockFlow.Impl.Finite.Serialization

open BlockFlow.Spec BlockFlow.Impl.Finite.Outer
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver
open BlockFlow.Ipm.GridTrim BlockFlow.Ipm.PriceRep BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Approx.Level BlockFlow.Ipm.Driver.LinearProblem

def builtKernel {n m J L K : ℕ} (p : PointData n m J) (x : IpmIn ℚ n m J L K)
    (S ell a : ℕ) (u : SettingsData) :=
  match BuildRat.build x with
  | some s => kernel p x S ell a u (payload s.value.1 s.value.2 (grid ell (cutDegree a)))
  | none => fun _ => Charged.pay 0 none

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

include hJ hL hε hs ht hΓ hc hx

-- Sketch: Recover the represented call on the very same sparse
-- arrays, then apply its universal tape law to the finite input.
theorem builtKernel_spec (hK : I.K = I.m) (hS : sharpGrid d.R ≤ S) (hst : st = s.st)
    (sz : (I.n + I.m : ℝ) ≤ d.R) :
    let ell := scaleBits d.R
    let u := (settingsPlan a (reducedShape d (r + 1) cuts.length)).value
    StepSpec d S st Γ (builtKernel p x S ell a u)
      phase r (tapeSize ell a u) ((a + 15) * ell)
      (4 * (solverCoeff a * (I.n + I.m) * (ell : ℝ) ^ 27) +
        ((1 + 150 * (I.n + I.m + I.J + cuts.length + Point.volume x + 1) : ℕ) : ℝ)) := by
  intro ell u
  obtain ⟨z, hz, hd, hf, _⟩ := BuildRat.build_spec x
  rw [builtKernel, hz]
  exact kernel_spec d hJ hL hε hs p S st Γ ht hΓ cuts a hc x hx z.value.1 z.value.2
    hd hf hK hS hst sz

-- Sketch: Use the coordinate bound directly at the concrete
-- representation, so the width statement holds on every tape.
theorem builtKernel_prices (hK : I.K = I.m) (g : ℕ) (sz : (I.n + I.m : ℝ) ≤ d.R)
    (hS : S ≤ 2 ^ (g * scaleBits d.R))
    (hp : p.PriceBound (priceAllowance d.schedule (publicIncrement a (scaleBits d.R) g)
      phase (r + 1))) (xs : List (Fin 2)) (q : PointData I.n I.m I.J) :
    let ell := scaleBits d.R
    let u := (settingsPlan a (reducedShape d (r + 1) cuts.length)).value
    (builtKernel p x S ell a u xs).value = some q →
      q.PriceBound (priceAllowance d.schedule (publicIncrement a ell g) phase r) := by
  intro ell u hq
  obtain ⟨z, hz, hd, hf, _⟩ := BuildRat.build_spec x
  let c := concrete d hJ hL hε hs ht hΓ cuts a hc x hx z.value.1 hd
  have he := concrete_input d hJ hL hε hs ht hΓ cuts a hc x hx z.value.1 hd hK hf xs
  rw [builtKernel, hz] at hq
  change (execute p x S (grid ell (cutDegree a)) u.param
    (input ell a u (payload z.value.1 z.value.2 (grid ell (cutDegree a))) xs)).value = _ at hq
  rw [he] at hq
  obtain ⟨_, _, _, _, hsize⟩ := concrete_funded d hJ hL hε hs ht hΓ cuts a hc x hx z.value.1 hd sz
  have hu := reduced_shape_fit d hs sz cuts hc.overlap hc.nonempty a g
  have hp' : ∀ j, (x.cuts j).toFinset = cuts.get j :=
    fun j => (hx.2.2.2.2.2.2.2.2.2.2.2.1 j).1
  exact execute_priceBound d a g hs.refinements_le p S hS c hsize.toSized x hp'
    (overlap_eight d.data.two_le) u.param hu hp _ xs q hq

end BlockFlow.Impl.Finite.Serialization
