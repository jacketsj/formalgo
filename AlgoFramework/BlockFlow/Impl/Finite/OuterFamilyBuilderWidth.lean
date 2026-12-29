import BlockFlow.Impl.Finite.OuterBuilderPublicWidth
import BlockFlow.Impl.Finite.OuterFamilyVolumeWidth
import BlockFlow.Impl.Finite.Serialization.HeaderGridCap

/-! The actual per-family rational input has a common logarithmic
width, including on families that meet only the structural count
and volume bounds. Its actual measured builder output then fits
the complete sparse serializer's public width contract. -/

namespace BlockFlow.Impl.Finite.Outer

def builderPayloadWidth (a ell g : Nat) : Nat :=
  128 * (16 * (builderWordWidth a ell g + 1) + 1)

end BlockFlow.Impl.Finite.Outer

namespace BlockFlow.MaxFlow.Input

open Engine BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Ipm.Saddle
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Impl
open BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Serialization
open BlockFlow.Impl.Settings BlockFlow.Impl.Sampling BlockFlow.Impl.Online
open BlockFlow.Approx.Level

variable (P : Input) (F : Nat) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
variable (a g S : Nat) (b : P.Setup) (hb : Setup.Rep P F b) (c : P.FiniteCursor)
variable (q : PointData P.n P.redEdges P.redEdges)

include hb in
theorem familyInput_sourceWidth_public {L : Nat}
    (rows : Vector (List (Fin (P.n + P.redEdges))) L)
    (hs : P.FiniteLive F hF hcap a g S c) (ht : P.FiniteTrimReady F hF hcap a g S c q)
    (hst : P.PhysicalStage b.ell c) (hS : 0 < S) (hgrid : S ≤ 2 ^ (g * b.ell))
    (hcount : L ≤ levelCountBound (Online.bound b.ell) * Online.bound b.ell) :
    BuildRat.SourceWidth (P.familyInput b S a c q rows) S b.data.denom
      (16*(builderWordWidth a b.ell g+1)) := by
  let d := P.thresholdProblem F hF hcap
  let s := P.familyShape b c L
  have hℓ : b.ell = scaleBits d.R := hb.bits
  have he : 1 ≤ b.ell := by rw [hb.bits]; exact scaleBits_pos P.decisionScale_two_le
  have hsize := P.reduced_sizePow F hF hcap b hb
  have hm : s.m ≤ Online.bound s.ell := by
    change P.redEdges ≤ 2^(35*b.ell)
    exact ((Nat.le_add_left _ _).trans hsize).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hl : s.left ≤ 169*s.ell := by
    have h := hs.1.refinements_le
    change c.left ≤ 169 * scaleBits d.R at h
    rw [← hℓ] at h
    exact h
  have hu := settings_fit a g s he hm hl hcount
  have hp : q.PriceBound (priceAllowance d.schedule
      (publicIncrement a b.ell g) c.phase c.left) := by
    rw [hb.bits]
    exact ht.2
  have hprimal : ∀ i, q.primal S i ≤ (2:ℝ)^(10*b.ell) := by
    intro i
    have h := (trimmed_range d hs.1.valid rfl ht.1 i).2
    change q.primal S i ≤ _ at h
    rw [dyadicScale_pow, ← hℓ] at h
    exact h
  have hw := P.builderFields_public hF hcap hb a g hs.1.valid hS hgrid hprimal hp
    (P.physicalStage_width b.ell c hst) hu
  exact P.rationalInput_sourceWidth (P.rationalIndexPlan b).value rows hw

variable (cuts : List (Finset (Fin (P.n + P.redEdges))))
variable (rows : Vector (List (Fin (P.n + P.redEdges))) cuts.length)
variable (hr : Layout.Rows cuts rows)

include hb hr in
/-- Actual measured builder output on the represented family. A
valid numerical saddle hypothesis and the all-path sparse
capacity suffice; no cut-quality bound is used for the width. -/
theorem familyBuild_payloadWidth_public
    (hs : P.FiniteLive F hF hcap a g S c) (ht : P.FiniteTrimReady F hF hcap a g S c q)
    (hst : P.PhysicalStage b.ell c) (hS : 0 < S) (hgrid : S ≤ 2 ^ (g * b.ell))
    (hcount : cuts.length ≤ levelCountBound (Online.bound b.ell) * Online.bound b.ell)
    (hcapacity : Build.capacity (P.familyInput b S a c q rows) ≤ 2^(14*b.ell))
    (hyp : let d := P.thresholdProblem F hF hcap
      let u := shapeParams a (reducedShape d c.left cuts.length)
      Hyp (P.reduced F hcap) (q.primal S) cuts (fun _ => d.w) u.h u.alpha u.mu)
    (hτ : 0 ≤ ((P.thresholdProblem F hF hcap).schedule.stage c.phase).tau)
    {z} (he : BuildRat.build (P.familyInput b S a c q rows) = some z) :
    PayloadWords.PackWidth z.value.1 z.value.2 (grid b.ell (cutDegree a))
      (builderPayloadWidth a b.ell g) := by
  let d := P.thresholdProblem F hF hcap
  let I := P.reduced F hcap
  let W := 16*(builderWordWidth a b.ell g+1)
  have hsrc := P.familyInput_sourceWidth_public F hF hcap a g S b hb c q rows
    hs ht hst hS hgrid hcount
  have hrep := P.familyInput_rep F hF hcap a S b hb c q cuts rows hr hs.2.1
  have hsize := P.reduced_sizePow F hF hcap b hb
  have hm : P.redEdges ≤ 2^b.ell := (Nat.le_add_left _ _).trans hsize
  have hle : 44*b.ell ≤ W := by unfold W builderWordWidth; omega
  have hN : P.redEdges + (P.redEdges + P.redEdges) ≤ 2^W := by
    apply le_trans (b := 2^(b.ell+2))
    · rw [Nat.pow_add]; omega
    · apply Nat.pow_le_pow_right (by decide)
      have hp : 1 ≤ b.ell := by rw [hb.bits]; exact scaleBits_pos P.decisionScale_two_le
      omega
  have hL : cuts.length ≤ 2^(43*b.ell) := by
    have he : 1 ≤ b.ell := by rw [hb.bits]; exact scaleBits_pos P.decisionScale_two_le
    have h := hcount.trans (Nat.mul_le_mul_right (Online.bound b.ell) (levelCountBound_width _ he))
    change cuts.length ≤ 2^(8*b.ell)*2^(35*b.ell) at h
    rw [← Nat.pow_add, show 8*b.ell+35*b.ell=43*b.ell by omega] at h
    exact h
  have hp : cuts.length + P.redEdges ≤ 2^W := by
    have hM := hm.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show b.ell ≤ 43*b.ell by omega))
    apply le_trans (b := 2^(43*b.ell+1))
    · rw [Nat.pow_succ]; omega
    · apply Nat.pow_le_pow_right (by decide)
      have he : 1 ≤ b.ell := by rw [hb.bits]; exact scaleBits_pos P.decisionScale_two_le
      omega
  have hcap' : Build.capacity (P.familyInput b S a c q rows) ≤ 2^W :=
    hcapacity.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hn : grid b.ell (cutDegree a) ≤ 2^W := by
    unfold grid power
    apply Nat.pow_le_pow_right (by decide)
    have hh : (106 * cutDegree a + 3286) * b.ell ≤ publicWidth a b.ell g := by
      unfold publicWidth localCoeff
      ring_nf
      omega
    exact hh.trans (by unfold W builderWordWidth; omega)
  exact BuildRat.payloadWidth_of_source hsrc hrep hyp hτ hn hN hp hN hcap' he

end BlockFlow.MaxFlow.Input
