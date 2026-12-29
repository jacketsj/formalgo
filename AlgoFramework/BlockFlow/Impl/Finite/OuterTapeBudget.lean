import BlockFlow.Impl.Finite.OuterFamily
import BlockFlow.Impl.Settings.TrialCountsWork

/-! Executable upper bounds on the public iteration and tape counts.
A guard can reject an oversized observed schedule before allocating
even a single tape cell. On a valid represented trimmed call these
count guards always pass by the finite solver's sharp estimates. -/

namespace BlockFlow.Impl.Finite.Outer
open BlockFlow.Gen BlockFlow.Ipm.Driver

/-- Integral coefficient of the leading near-linear iteration bound. -/
def iterationCoeffNat (a : ℕ) : ℕ :=
  20000*220000*1244*8*(cutDegree a+115)^4*(24*cutDegree a+1106)*113^2*(qualityFactor a+1)

-- Sketch: Cast the natural coefficient and compare the same products.
theorem iterationCoeffNat_eq (a : ℕ) : (iterationCoeffNat a:ℝ)=iterationCoeff a := by
  unfold iterationCoeffNat iterationCoeff iterationConstant
  push_cast
  ring

/-- Public iteration and bit-width caps for the actual graph size. -/
def iterationCap (a ell size : ℕ) := iterationCoeffNat a*size*ell^24
def digitCap (a ell : ℕ) := (34*cutDegree a+1272)*ell
def tapeCap (a ell size : ℕ) :=
  (a+15)*ell*(iterationCap a ell size*(digitCap a ell+digitCap a ell))

end BlockFlow.Impl.Finite.Outer

namespace BlockFlow.Impl.Finite
open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop
open BlockFlow.Ipm.PriceRep BlockFlow.Impl.Settings BlockFlow.Impl.Finite.Outer
variable {I : BlockInstance} (d : LinearProblem I)
variable {phase : Phase} {r : ℕ} {s t : IpmState I}

/-- Public count caps of the actual dyadic shape settings, using
the generic singleton trimmed system. -/
-- Sketch: The funded trimmed call supplies the size hypotheses
-- and the generic leading iteration theorem. Project its exact
-- shape plan's counts and substitute the integral public coefficient.
theorem reducedActualCaps (hJ : I.J=I.m) (hK : I.K=I.m)
    (hL : d.L=1) (hε : d.ε=1)
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase r s)
    (ht : TrimmedInv (costGrad I.totalCost) d.ε t) (hΓ : t.Γ=5*s.Γ)
    (cuts : List (Finset (Fin (I.n+I.m)))) (a : ℕ)
    (hc : CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I t.X)
      cuts (cutQuality d.R a) (cutOverlap d.R))
    (sz : (I.n+I.m:ℝ) ≤ d.R) :
    let u := (reducedTrimmedCall d hJ hL hε hs ht hΓ cuts a hc).plan
    u.K ≤ iterationCap a (scaleBits d.R) (I.n+I.m) ∧
      u.bits ≤ digitCap a (scaleBits d.R) := by
  intro u
  let c := reducedTrimmedCall d hJ hL hε hs ht hΓ cuts a hc
  obtain ⟨_,_,_,_,hf⟩ := reducedTrimmed_funded d hJ hL hε hs ht hΓ cuts a hc sz
  have he : c.params.ell=refinementLog I.m (refineDimension I c.cuts.length) := by
    change (refinementLog I.m (dim I.m cuts.length):ℝ)=_
    rw [reduced_dim hJ cuts.length]
    rfl
  obtain ⟨hb,hk⟩ := trimmed_iterations d c hf.toSized
    (reducedTrimmed_sizes d hJ hL hε hs ht hΓ cuts a hc sz) he sz
    (cutOverlap_pow d.data.two_le a)
  have hD : 1≤(I.n+I.m:ℝ) := by linarith [d.edges,Nat.cast_nonneg (α:=ℝ) I.n]
  change (c.plan.K:ℝ) ≤ iterationConstant (cutDegree a) * (I.n+I.m) *
    ((cutOverlap d.R:ℝ)+1)^2 * (cutQuality d.R a+1)*(d.L/Real.sqrt d.ε)*(scaleBits d.R:ℝ)^5 at hk
  rw [show d.L/Real.sqrt d.ε=1 by rw [hL,hε,Real.sqrt_one,div_one],mul_one] at hk
  have hk' := hk.trans (iteration_le a d.data.two_le hD)
  have hcap : (iterationCap a (scaleBits d.R) (I.n+I.m):ℝ)=
      iterationCoeff a*(I.n+I.m)*(scaleBits d.R:ℝ)^24 := by
    unfold iterationCap
    push_cast
    rw [iterationCoeffNat_eq]
  have hkc : c.plan.K ≤ iterationCap a (scaleBits d.R) (I.n+I.m) :=
    (Nat.cast_le (α:=ℝ)).mp (hcap.symm ▸ hk')
  have hbc : c.plan.bits ≤ digitCap a (scaleBits d.R) := hb.draw_bits
  exact ⟨hkc,hbc⟩

/-- Transfer the actual system's opaque count bounds to its exact
shape-only trial plan. -/
-- Sketch: The shape and actual singleton plan are equal.
theorem reducedSettings_caps (hJ : I.J=I.m) (hK : I.K=I.m)
    (hL : d.L=1) (hε : d.ε=1)
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase r s)
    (ht : TrimmedInv (costGrad I.totalCost) d.ε t) (hΓ : t.Γ=5*s.Γ)
    (cuts : List (Finset (Fin (I.n+I.m)))) (a : ℕ)
    (hc : CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I t.X)
      cuts (cutQuality d.R a) (cutOverlap d.R))
    (sz : (I.n+I.m:ℝ) ≤ d.R) :
    let u := shapePlan a (reducedShape d r cuts.length)
    u.K ≤ iterationCap a (scaleBits d.R) (I.n+I.m) ∧
      u.bits ≤ digitCap a (scaleBits d.R) := by
  have h := reducedActualCaps d hJ hK hL hε hs ht hΓ cuts a hc sz
  simp only [reducedTrimmed_plan d hJ hL hε hs ht hΓ cuts a hc hK] at h
  exact h

-- Sketch: The numerical settings representation copies the trial count.
theorem settings_count_model (x : SettingsData) : x.model.it=x.trial.K := rfl

-- Sketch: The shape model copies the exact planning count.
theorem options_count (a : ℕ) (s : Sampling.Shape) : (modelOptions a s).it=(shapePlan a s).K := rfl

/-- Project the two exact natural counts from the charged shape settings. -/
-- Sketch: The SettingsData model and its shape plan share the same fields.
theorem shape_count_eq (a : ℕ) (s : Sampling.Shape) :
    let u := (settingsPlan a s).value
    u.trial.K=(shapePlan a s).K ∧ u.trial.bits=(shapePlan a s).bits := by
  intro u
  refine ⟨?_,settingsPlan_bits_eq a s⟩
  rw [←settings_count_model,show u.model=modelOptions a s from settingsPlan_model a s,options_count]

end BlockFlow.Impl.Finite

namespace BlockFlow.MaxFlow.Input
open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.PriceRep BlockFlow.Ipm.GridTrim
open BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Impl.Finite.Outer
open BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Serialization

variable (P : Input) (F : ℕ) (hF : F≤P.capSum) (hcap : ∀ e, 0<P.cap e)

/-- Both public count guards pass at any valid trimmed state and
represented sparse family, even before constructing numerical data. -/
-- Sketch: Specialize the generic singleton count theorem at the
-- reduced finite shape, using its exact static setup bit count.
theorem familySettings_caps (a g S : ℕ) (b : P.Setup) (hb : Setup.Rep P F b)
    (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges)
    (hs : P.FiniteLive F hF hcap a g S c) (ht : P.FiniteTrimReady F hF hcap a g S c q)
    (cuts : List (Finset (Fin (P.n+P.redEdges))))
    (hc : P.FamilySparse F hF hcap a S q cuts) :
    let u := (settingsPlan a (P.familyShape b c cuts.length)).value
    u.trial.K ≤ iterationCap a b.ell (P.n+P.redEdges) ∧
      u.trial.bits ≤ digitCap a b.ell := by
  intro u
  have h := shape_count_eq a (P.familyShape b c cuts.length)
  rw [h.1,h.2,P.familyShape_eq F hF hcap b hb c cuts.length,hb.bits]
  exact reducedSettings_caps (P.thresholdProblem F hF hcap) rfl rfl rfl rfl hs.1 ht.1 rfl
    cuts a hc (P.reduced_graphSize_le F hF hcap)

/-- The full requested list of binary digits has the public
near-linear polylogarithmic size on a valid trimmed call. -/
-- Sketch: Multiply the two count caps and the fixed retry count.
theorem familyTapeSize_bound (a g S : ℕ) (b : P.Setup) (hb : Setup.Rep P F b)
    (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges)
    (hs : P.FiniteLive F hF hcap a g S c) (ht : P.FiniteTrimReady F hF hcap a g S c q)
    (cuts : List (Finset (Fin (P.n+P.redEdges))))
    (hc : P.FamilySparse F hF hcap a S q cuts) :
    P.familyTapeSize b a c cuts.length ≤ tapeCap a b.ell (P.n+P.redEdges) := by
  obtain ⟨hk,hb'⟩ := P.familySettings_caps F hF hcap a g S b hb c q hs ht cuts hc
  unfold familyTapeSize tapeSize tapeCap
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hk (Nat.add_le_add hb' hb'))

end BlockFlow.MaxFlow.Input
