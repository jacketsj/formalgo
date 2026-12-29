import BlockFlow.Impl.Finite.ReducedOwned
import BlockFlow.Impl.Finite.Serialization.Input
import BlockFlow.Impl.Finite.Serialization.Coefficients

/-!
# Substituting a concrete sparse representation

Ordering within a sparse row can depend on the cut and incidence lists.
Preserve the solver contract for the data actually built, using only
its representation theorem. No equality with a chosen ordering is needed.
-/

namespace BlockFlow.Impl.Finite.Serialization

open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Ipm.Driver
open BlockFlow.Ipm.Driver.LinearProblem BlockFlow.Ipm.Loop BlockFlow.Ipm.PriceRep
open BlockFlow.Approx.Level BlockFlow.Impl.Settings BlockFlow.Impl.Online
open BlockFlow.Algo

variable {I : BlockInstance} (d : LinearProblem I)
variable {phase : Phase} {r : ℕ} {s t : IpmState I}
variable (hJ : I.J = I.m) (hL : d.L = 1) (hε : d.ε = 1)
variable (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase r s)
variable (ht : TrimmedInv (costGrad I.totalCost) d.ε t) (hΓ : t.Γ = 5 * s.Γ)
variable (cuts : List (Finset (Fin (I.n + I.m)))) (a : ℕ)
variable (hc : CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I t.X)
  cuts (cutQuality d.R a) (cutOverlap d.R))


variable (x : IpmIn ℚ I.n I.m I.J cuts.length I.K)
variable (hx : let p := shapeParams a (reducedShape d r cuts.length)
  x.real.Rep I t.X t.y t.st d.w cuts p.alpha p.h p.mu)
variable (data : SysData ℚ (I.m + (I.m + I.J)) (cuts.length + I.J) (I.m + (I.m + I.K)))
variable (he : data.real = (buildVal x.real).1)

noncomputable def concrete : TrimmedCallInput t d.w d.L d.ε ht.stage.tau_pos.le := by
  let c := reducedTrimmedCall d hJ hL hε hs ht hΓ cuts a hc
  refine { c with data := data.real, data_rep := ?_ }
  rw [he]
  exact hx.buildVal_rep c.hyp ht.stage.tau_pos.le

-- Sketch: Point, overlap, settings, and scalar plan are unchanged.
-- Only the representation proof is different.
theorem concrete_matches :
    let c := concrete d hJ hL hε hs ht hΓ cuts a hc x hx data he
    I.K = I.m → Matches (trimmedProgram d c (cutDegree a))
      (settingsPlan a (reducedShape d r cuts.length)).value := by
  intro c hK
  exact call_matches d c hJ hK a (cutDegree a) r rfl rfl
    (reducedTrimmed_plan d hJ hL hε hs ht hΓ cuts a hc hK)

theorem concrete_funded (sz : (I.n + I.m : ℝ) ≤ d.R) :
    let c := concrete d hJ hL hε hs ht hΓ cuts a hc x hx data he
    ∃ rs vs ε ζ, (trimmedProgram d c (cutDegree a)).Funded rs vs ε ζ := by
  intro c
  exact trimmedProgram_funded d c ht sz (cutOverlap_pow d.data.two_le a)
    (reducedTrimmed_sizes d hJ hL hε hs ht hΓ cuts a hc sz)

-- Sketch: Active stage bounds give the center cost, while the
-- trimmed state supplies the linear system and its budget.
theorem concrete_owned (hst : t.st = s.st) (sz : (I.n + I.m : ℝ) ≤ d.R) :
    let c := concrete d hJ hL hε hs ht hΓ cuts a hc x hx data he
    (trimmedProgram d c (cutDegree a)).Answers (chosenRetries d.R a)
      (trimmedRefines d c (cutDegree a))
      (4 * (solverCoeff a * (I.n + I.m) * (scaleBits d.R : ℝ) ^ 27)) := by
  intro c
  obtain ⟨_, _, _, _, hf⟩ := concrete_funded d hJ hL hε hs ht hΓ cuts a hc x hx data he sz
  have hcenter : ∀ Xs, BlockFlow.Ipm.Center.IsCenter I t.st Xs →
      I.Gval t.st Xs ≤ 20 * I.m / d.ε := by
    rw [hst, hs.stage_eq]
    exact d.facts.center_cost phase hs.valid hs.scale
  have hb : ((trimmedProgram d c (cutDegree a)).allowance (chosenRetries d.R a) : ℝ) ≤
      solverCoeff a * (I.n + I.m) * (scaleBits d.R : ℝ) ^ 27 := by
    apply trimmed_allowance d c a hL hε rfl rfl hf.toSized
      (reducedTrimmed_sizes d hJ hL hε hs ht hΓ cuts a hc sz) _ sz
    change (refinementLog I.m (dim I.m cuts.length) : ℝ) = _
    rw [reduced_dim hJ cuts.length]
    rfl
  apply AttemptSpec.answers _ hf _ _ hb
  exact fun z hz => trimmed_accepted_margin c d.curvature d.connected d.edges d.eps_pos
    d.eps_le d.linear ht hcenter _ hz

-- Sketch: The concrete record uses these exact arrays. Apply the
-- coefficient theorem and combine the four sparse payload laws.
theorem concrete_payload {f : FCoefs ℚ (I.m + (I.m + I.J))}
    (hf : realCoefs f = (buildVal x.real).2) :
    let c := concrete d hJ hL hε hs ht hΓ cuts a hc x hx data he
    let z := trimmedProgram d c (cutDegree a)
    payload data f z.n = z.header.1.1 := by
  intro c z
  have hb := coefficients_of_build c.hyp ht.stage.tau_pos.le x.real hx hf
  exact payload_eq z.a data f c.data_rep hb z.R z.k z.g z.n (2 ^ c.plan.bits)
    z.U z.s z.Bmin z.Bmax

-- Sketch: The integer retry input is identical for every bit tape.
theorem concrete_input (hK : I.K = I.m) {f : FCoefs ℚ (I.m + (I.m + I.J))}
    (hf : realCoefs f = (buildVal x.real).2) (xs : List (Fin 2)) :
    let c := concrete d hJ hL hε hs ht hΓ cuts a hc x hx data he
    let z := trimmedProgram d c (cutDegree a)
    let u := (settingsPlan a (reducedShape d r cuts.length)).value
    input (scaleBits d.R) a u (payload data f (grid (scaleBits d.R) (cutDegree a))) xs =
      z.retryInput (chosenRetries d.R a) xs := by
  intro c z u
  have hm := concrete_matches d hJ hL hε hs ht hΓ cuts a hc x hx data he hK
  have hp := concrete_payload d hJ hL hε hs ht hΓ cuts a hc x hx data he hf
  exact hm.input_eq hp a rfl rfl rfl xs

end BlockFlow.Impl.Finite.Serialization
