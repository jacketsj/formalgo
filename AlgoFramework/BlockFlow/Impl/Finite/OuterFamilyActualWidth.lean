import BlockFlow.Impl.Finite.OuterFamilyBuilderWidth
import BlockFlow.Impl.Finite.ReducedTrimmed

/-! Discharge the builder's public width premises from the actual
continuing finite cursor, post-trim point, and structural hierarchy
count/volume envelope. No hypothesis about hierarchy cut quality
is needed for this returned-record width. -/

namespace BlockFlow.MaxFlow.Input
open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop
open BlockFlow.Ipm.Saddle BlockFlow.Impl BlockFlow.Impl.Finite
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Serialization
open BlockFlow.Impl.Settings BlockFlow.Impl.Sampling BlockFlow.Impl.Online
open BlockFlow.Impl.Hierarchy BlockFlow.Approx.Level

variable (P : Input) (F : Nat) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
variable (a g S : Nat) (b : P.Setup) (hb : Setup.Rep P F b) (c : P.FiniteCursor)
variable (q : PointData P.n P.redEdges P.redEdges)
variable (cuts : List (Finset (Fin (P.n + P.redEdges))))
variable (rows : Vector (List (Fin (P.n + P.redEdges))) cuts.length) (hr : Layout.Rows cuts rows)

include hb hr in
theorem familyBuild_actualWidth
    (hs : P.FiniteLive F hF hcap a g S c) (ht : P.FiniteTrimReady F hF hcap a g S c q)
    (hst : P.PhysicalStage b.ell c) (hS : 0 < S) (hgrid : S ≤ 2 ^ (g * b.ell))
    (hcount : cuts.length ≤ levelCountBound (Online.bound b.ell) * Online.bound b.ell)
    (hvolume : familyWeight (P.familyWeightAt b) ⟨cuts.length, rows⟩ ≤
      levelCountBound (Online.bound b.ell) * (2 * P.n + 5 * P.redEdges))
    {z} (he : BuildRat.build (P.familyInput b S a c q rows) = some z) :
    PayloadWords.PackWidth z.value.1 z.value.2 (grid b.ell (cutDegree a))
      (builderPayloadWidth a b.ell g) := by
  let d := P.thresholdProblem F hF hcap
  let I := P.reduced F hcap
  let t := q.model S (d.schedule.stage c.phase) (5 * d.schedule.gamma c.left)
  let s := P.finiteModel F hF hcap S c
  let p := shapeParams a (reducedShape d c.left cuts.length)
  have ha : ActiveInv d.schedule (costGrad I.totalCost) d.ε c.phase c.left s := hs.1
  have htrim : TrimmedInv (costGrad I.totalCost) d.ε t := ht.1
  have hΓ : t.Γ = 5*s.Γ := rfl
  have hv : p.Valid I.m t.Γ d.L d.ε (cutQuality d.R a) (refineDimension I cuts.length) :=
    reduced_trimmed_params d rfl rfl rfl ha hΓ cuts a
  have hm : 0 < (I.m : ℝ) := by linarith [d.edges]
  have hq : 0 ≤ cutQuality d.R a := by linarith [cutQuality_one d.R a]
  have hyp' := refinement_hyp d.curvature hm d.eps_pos d.eps_le hq htrim cuts p hv
  have hg : costGrad I.totalCost = fun _ => d.w := funext d.linear
  have hyp : Hyp I t.X cuts (fun _ => d.w) p.h p.alpha p.mu := by rwa [hg] at hyp'
  have hτ : 0 ≤ (d.schedule.stage c.phase).tau := ht.1.stage.tau_pos.le
  have hcapacity := (P.familyInput_capacity b S a c q ⟨cuts.length, rows⟩
    (levelCountBound (Online.bound b.ell)) hvolume).trans
      (P.familyCapacity_width F hF hcap b hb)
  exact P.familyBuild_payloadWidth_public F hF hcap a g S b hb c q cuts rows hr
    hs ht hst hS hgrid hcount hcapacity hyp hτ he

end BlockFlow.MaxFlow.Input
