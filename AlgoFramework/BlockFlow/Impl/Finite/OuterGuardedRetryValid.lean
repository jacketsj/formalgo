import BlockFlow.Impl.Finite.OuterRetryBudget
import BlockFlow.Impl.Finite.Serialization.CheckedRetryValid

/-! Passing the concrete retry guard for the represented reduced
solver. Use the actual header's scalar and sparse representation,
the logarithmic local width, and the public leading iteration cap. -/

namespace BlockFlow.Impl.Finite.AttemptSpec
open Engine Engine.FixedGrid.Storage BlockFlow.Rbcd
variable {S : SaddleSystem} {b W V : ℕ} {c : AttemptSpec S (2^b)}

/-- Enlarge the common local arithmetic/support/depth allowance. -/
-- Sketch: Each field is a simple upper bound on a fixed control.
theorem LocalBounds.mono (h : c.LocalBounds W) (hW : W ≤ V) : c.LocalBounds V :=
  ⟨h.pos.trans hW,h.support.trans hW,h.arithmetic.trans hW,h.draw.trans hW,
    h.column.trans hW,h.top.trans hW,h.depth.trans hW⟩
end BlockFlow.Impl.Finite.AttemptSpec

namespace BlockFlow.Impl.Finite.Serialization
open Engine Engine.FixedGrid.Storage BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.PriceRep
open BlockFlow.Impl.Settings BlockFlow.Impl.Finite.Outer
variable {I : BlockInstance} (d : LinearProblem I)
variable {phase : Phase} {r : ℕ} {s t : IpmState I}
variable (hJ : I.J=I.m) (hK : I.K=I.m) (hL : d.L=1) (hε : d.ε=1)
variable (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase r s)
variable (ht : TrimmedInv (costGrad I.totalCost) d.ε t) (hΓ : t.Γ=5*s.Γ)
variable (cuts : List (Finset (Fin (I.n+I.m)))) (a : ℕ)
variable (hc : CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I t.X)
  cuts (cutQuality d.R a) (cutOverlap d.R))
variable (x : IpmIn ℚ I.n I.m I.J cuts.length I.K)
variable (hx : let u := shapeParams a (reducedShape d r cuts.length); x.real.Rep I t.X t.y t.st d.w cuts u.alpha u.h u.mu)
variable (data : SysData ℚ (I.m+(I.m+I.J)) (cuts.length+I.J) (I.m+(I.m+I.K)))
variable (f : FCoefs ℚ (I.m+(I.m+I.J)))
variable (he : data.real=(buildVal x.real).1) (hf : realCoefs f=(buildVal x.real).2)
include hJ hK hL hε hs ht hΓ hc hx he hf

/-- The represented concrete prepared header passes all retry
checks before receiving its fresh numerical tape. -/
-- Sketch: Match the exact actual header with the funded trimmed
-- call and its represented singleton dimensions. Enlarge the local
-- width using publicWidth's local factor. The count and cut-overlap
-- bounds fund the raw pre-execution retry estimate.
theorem concrete_retryCheck_valid (sz : (I.n+I.m:ℝ) ≤ d.R) :
    let ell := scaleBits d.R
    let u := (settingsPlan a (reducedShape d r cuts.length)).value
    let h := header ell (cutDegree a) (106*cutDegree a+3286) (grid ell (cutDegree a)) u
      (payload data f (grid ell (cutDegree a)))
    (retryCheck h ((a+15)*ell) (u.trial.K*2*u.trial.bits) u.geom.mass
      (localCoeff a*ell) (retryCap a ell (I.n+I.m))).value=true := by
  intro ell u h
  let c := concrete d hJ hL hε hs ht hΓ cuts a hc x hx data he
  let z := trimmedProgram d c (cutDegree a)
  have hm := concrete_matches d hJ hL hε hs ht hΓ cuts a hc x hx data he hK
  obtain ⟨_,_,_,_,funded⟩ := concrete_funded d hJ hL hε hs ht hΓ cuts a hc x hx data he sz
  have hp := reducedSettings_caps d hJ hK hL hε hs ht hΓ cuts a hc sz
  have hcounts := shape_count_eq a (reducedShape d r cuts.length)
  have hiter : z.K ≤ iterationCap a ell (I.n+I.m) := by
    rw [←hm.iterations]
    exact hcounts.1.trans_le hp.1
  have hbits : c.plan.bits ≤ digitCap a ell := by
    rw [←hm.digits]
    exact hcounts.2.trans_le hp.2
  have hw0 := z.localBounds funded.toSized le_rfl hbits
  have hw : z.LocalBounds (localCoeff a*ell) := hw0.mono (width_le a d.data.two_le)
  have hN : z.K + c.saddle.N + c.saddle.p + c.saddle.q + 1 ≤ iterationCap a ell (I.n+I.m)+(112*ell+7)*(I.n+I.m)+1 := by
    have hLcount := hc.overlap.length_le hc.nonempty
    have hd := cutOverlap_le d.data.two_le
    have hLc : cuts.length ≤ (112*ell)*(I.n+I.m) := hLcount.trans (Nat.mul_le_mul_right _ hd)
    change z.K+(I.m+(I.m+I.J))+(cuts.length+I.J)+(I.m+(I.m+I.K))+1 ≤ _
    have hdim : (I.m+(I.m+I.J))+(cuts.length+I.J)+(I.m+(I.m+I.K)) ≤ (112*ell+7)*(I.n+I.m) := by
      rw [hJ,hK,Nat.add_mul]
      omega
    omega
  have hcap : 2000*(((a+15)*ell)+1)*(z.K+c.saddle.N+c.saddle.p+c.saddle.q+1)*(localCoeff a*ell)^2 ≤ retryCap a ell (I.n+I.m) := by
    unfold retryCap
    gcongr
  have hv := z.retryCheck_valid funded.toSized hw ((a+15)*ell) _ hcap
  have hinput := concrete_input d hJ hL hε hs ht hΓ cuts a hc x hx data he hK hf ([] : List (Fin 2))
  have hh : h=z.header := congrArg Prod.fst hinput
  rw [hh,hm.iterations,hm.digits,hm.support]
  change (retryCheck z.header ((a+15)*ell) z.bitCount z.s (localCoeff a*ell)
    (retryCap a ell (I.n+I.m))).value=true
  exact hv

end BlockFlow.Impl.Finite.Serialization
