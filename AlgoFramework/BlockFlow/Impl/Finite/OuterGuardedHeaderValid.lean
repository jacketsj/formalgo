import BlockFlow.Impl.Finite.OuterFamilyBuilderWidth
import BlockFlow.Impl.Finite.OuterCanonicalStage
import BlockFlow.Impl.Finite.Serialization.CheckedPrepare
import BlockFlow.Impl.Finite.OuterGraphWork

/-! Valid live inputs always pass the raw serializer's width check.
Canonical rational stage fields allow the same theorem on every
representation satisfying StageRep, including redundant fraction
encodings. All reference representations below are proof-only. -/

namespace BlockFlow.Impl.Finite.Outer
open BlockFlow.Impl.Settings BlockFlow.Gen BlockFlow.Ipm.Driver
open BlockFlow.Impl.Finite.Serialization BlockFlow.Impl.Sampling BlockFlow.Approx.Level

/-- Public width for the packed raw serializer input, including
the fixed header controls and its code length. -/
def serializerWidth (a ell g : ℕ) : ℕ := builderPayloadWidth a ell g+6

set_option maxRecDepth 8192 in
-- Sketch: The fixed header controls use the same public settings
-- bound. Two grids multiply only their exponents.
theorem headerWidth_public (a g : ℕ) (s : Sampling.Shape) (he : 1 ≤ s.ell)
    (hm : s.m≤BlockFlow.Impl.Online.bound s.ell) (hl : s.left≤169*s.ell)
    (hc : s.count≤levelCountBound (BlockFlow.Impl.Online.bound s.ell)*BlockFlow.Impl.Online.bound s.ell) :
    let u := (settingsPlan a s).value
    let n := grid s.ell (cutDegree a)
    HeaderWords.PackWidth (max (n*n) (2^u.trial.bits)) s.ell (cutDegree a)
      (106*cutDegree a+3286) n u (builderPayloadWidth a s.ell g) := by
  intro u n
  let W := builderPayloadWidth a s.ell g
  let U := publicWidth a s.ell g
  have hU : U≤W := by unfold U W builderPayloadWidth builderWordWidth; omega
  have hlocal : localCoeff a*s.ell≤U := by
    unfold U publicWidth
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have hwidth : (settingsPlan a s).value.Fits W := by
    have h := hierarchy_settings_width a s he hm hl hc
    have hw : settingsWidthCoeff*(112*s.ell+Nat.clog 2 (a+1))≤W := by unfold U publicWidth at hU; omega
    exact ⟨h.param.mono hw,h.geom.mono hw,h.trial.mono hw⟩
  have hgrid : 2*((106*cutDegree a+3286)*s.ell)≤W := by
    unfold localCoeff at hlocal
    ring_nf at hlocal ⊢
    omega
  have hn : NatFits n W := by
    unfold NatFits n grid power
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hn2 : NatFits (n*n) W := by
    unfold NatFits n grid power
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hk : cutDegree a≤W := by
    have h := Nat.mul_le_mul_left (106*cutDegree a+3286) he
    omega
  have hg' : 106*cutDegree a+3286≤W := by
    have h := Nat.mul_le_mul_left (106*cutDegree a+3286) he
    rw [Nat.mul_one] at h
    exact h.trans (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0<2)) hgrid)
  have hD : NatFits (2^u.trial.bits) W := Nat.pow_le_pow_right (by decide) hwidth.trial.bits
  have hE : s.ell≤W := by
    have h := Nat.mul_le_mul_right s.ell (show 1≤106*cutDegree a+3286 by omega)
    simp only [Nat.one_mul] at h
    omega
  exact ⟨(hn2.max hD).mono (by omega),(NatFits.self s.ell).mono hE,
    (NatFits.self _).mono hk,(NatFits.self _).mono hg',hn,hwidth⟩

end BlockFlow.Impl.Finite.Outer

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.PriceRep BlockFlow.Ipm.GridTrim
open BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Impl.Sampling BlockFlow.Impl.Hierarchy
open BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Serialization
open BlockFlow.Approx.Level Formalgo.Lib.IR

variable (P : Input) (F : ℕ) (hF : F≤P.capSum) (hcap : ∀ e, 0<P.cap e)
variable (a g S : ℕ) (b : P.Setup) (hb : Setup.Rep P F b)
variable (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges)
variable (cuts : List (Finset (Fin (P.n+P.redEdges))))
variable (rows : Vector (List (Fin (P.n+P.redEdges))) cuts.length) (hr : Layout.Rows cuts rows)

include hb hr

/-- Every represented good sparse family obeys the same all-path
count and weighted-volume bound. -/
-- Sketch: Each listed row has its exact nodup cut set, so sum the
-- arbitrary degree weights with the cut overlap theorem.
theorem familyWithin_of_sparse (hc : P.FamilySparse F hF hcap a S q cuts) :
    P.FamilyWithin b ⟨cuts.length,rows⟩ := by
  have hd : cutOverlap P.decisionScale=levelCountBound (Online.bound b.ell) := by rw [hb.bits]; rfl
  unfold FamilyWithin
  refine ⟨hd ▸ hc.overlap.length_le hc.nonempty,?_⟩
  unfold familyWeight
  have hv (k : Fin cuts.length) :
      ((Buckets.row rows k).map (P.familyWeightAt b)).sum=∑ e ∈ cuts.get k, P.familyWeightAt b e := by
    rw [l3a_list_sum_toFinset _ (hr k).2,(hr k).1]
  simp only [hv]
  rw [←hd]
  exact (hc.overlap.weighted (P.familyWeightAt b)).trans (Nat.mul_le_mul_left _ (P.familyWeightAt_sum b))

set_option maxHeartbeats 1500000 in
/-- The actual rational sparse payload has the public width,
independently of redundant encodings of the retained stage. -/
-- Sketch: Select a mathematically equal bounded stage only in the
-- proof. Its canonical rational fields equal those of the actual
-- input, so the previously proved actual builder-width theorem
-- applies to the actual output without changing execution.
theorem familyBuild_width_canonical
    (hs : P.FiniteLive F hF hcap a g S c) (ht : P.FiniteTrimReady F hF hcap a g S c q)
    (hS : sharpGrid P.decisionScale≤S) (hW : S≤2^(g*b.ell))
    (hc : P.FamilySparse F hF hcap a S q cuts)
    {z} (hz : BuildRat.build (P.familyInput b S a c q rows)=some z) :
    PayloadWords.PackWidth z.value.1 z.value.2 (grid b.ell (cutDegree a))
      (builderPayloadWidth a b.ell g) := by
  let d := P.thresholdProblem F hF hcap
  let I := P.reduced F hcap
  let s := P.finiteModel F hF hcap S c
  let t := q.model S (d.schedule.stage c.phase) (5*d.schedule.gamma c.left)
  obtain ⟨st,hst,hfw⟩ := P.existsStageFits F hF hcap b hb c.phase hs.1.valid
  let c' := { c with stage:=st }
  have hphys : P.PhysicalStage b.ell c' := by
    refine ⟨?_,hfw,?_⟩
    · have h := hs.1.refinements_le
      change c.left ≤ 169*scaleBits d.R at h
      rw [hb.bits]
      exact h
    · have hv := hs.1.valid
      cases hp : c.phase with
      | penalty k =>
        change _≤8*b.ell
        rw [hb.bits]
        rw [hp] at hv
        exact hv
      | objective k =>
        change _≤12*b.ell
        rw [hb.bits]
        rw [hp] at hv
        exact hv
  have hsl : P.FiniteLive F hF hcap a g S c' := ⟨hs.1,hst,hs.2.2⟩
  have htl : P.FiniteTrimReady F hF hcap a g S c' q := ht
  have hinput : P.familyInput b S a c' q rows=P.familyInput b S a c q rows := by
    unfold familyInput rationalInput
    change Layout.fill _ _ st.rational _ _ _ _ _ = Layout.fill _ _ c.stage.rational _ _ _ _ _
    rw [P.stageRational_eq F hF hcap hst hs.2.1]
    rfl
  have hf := P.familyWithin_of_sparse F hF hcap a S b hb q cuts rows hr hc
  have hcapacity := (P.familyInput_capacity b S a c q ⟨cuts.length,rows⟩ _ hf.2).trans
    (P.familyCapacity_width F hF hcap b hb)
  have hcount : cuts.length≤levelCountBound (Online.bound b.ell)*Online.bound b.ell :=
    hf.1.trans (Nat.mul_le_mul_left _ ((P.reduced_sizePow F hF hcap b hb).trans
      (Nat.pow_le_pow_right (by decide : 0<2) (by change b.ell≤35*b.ell; omega))))
  have ha : ActiveInv d.schedule (costGrad I.totalCost) d.ε c.phase c.left s := hs.1
  have htrim : TrimmedInv (costGrad I.totalCost) d.ε t := ht.1
  let call := reducedTrimmedCall d rfl rfl rfl ha htrim rfl cuts a hc
  have hrep : let u := shapeParams a (reducedShape d c.left cuts.length)
      BlockFlow.Ipm.Saddle.Hyp I (q.primal S) cuts (fun _ => d.w) u.h u.alpha u.mu := call.hyp
  exact P.familyBuild_payloadWidth_public F hF hcap a g S b hb c' q cuts rows hr hsl htl hphys
    ((sharpGrid_pos P.decisionScale).trans_le hS) hW hcount (hinput.symm ▸ hcapacity)
    hrep ht.1.stage.tau_pos.le (hinput.symm ▸ hz)

/-- The actual packed serializer input passes its public metric
guard, without changing the sparse builder's arrays or ordering. -/
-- Sketch: Combine the canonical payload width with the public
-- scalar settings width. The packed length costs six extra bits.
theorem familyRawHeader_width
    (hs : P.FiniteLive F hF hcap a g S c) (ht : P.FiniteTrimReady F hF hcap a g S c q)
    (hS : sharpGrid P.decisionScale ≤ S) (hW : S ≤ 2^(g*b.ell))
    (hc : P.FamilySparse F hF hcap a S q cuts)
    {z} (hz : BuildRat.build (P.familyInput b S a c q rows)=some z) :
    let u := (settingsPlan a (P.familyShape b c cuts.length)).value
    inputMetric (rawHeaderPlan z.value.1 z.value.2 b.ell a u).value ≤
      2^(serializerWidth a b.ell g) := by
  intro u
  have hp := P.familyBuild_width_canonical F hF hcap a g S b hb c q cuts rows hr hs ht hS hW hc hz
  have hwithin := P.familyWithin_of_sparse F hF hcap a S b hb q cuts rows hr hc
  have hsize := P.reduced_sizePow F hF hcap b hb
  let shape := P.familyShape b c cuts.length
  have he : 1 ≤ b.ell := by rw [hb.bits]; exact scaleBits_pos P.decisionScale_two_le
  have hB : P.n+P.redEdges ≤ Online.bound b.ell := hsize.trans
    (Nat.pow_le_pow_right (by decide : 0<2) (by change b.ell ≤ 35*b.ell; omega))
  have hm : shape.m ≤ Online.bound shape.ell := (Nat.le_add_left _ _).trans hB
  have hl : shape.left ≤ 169*shape.ell := by
    have h := hs.1.refinements_le
    change c.left ≤ 169*scaleBits P.decisionScale at h
    change c.left ≤ 169*b.ell
    rw [hb.bits]
    exact h
  have hlc : shape.count ≤ levelCountBound (Online.bound shape.ell)*Online.bound shape.ell :=
    hwithin.1.trans (Nat.mul_le_mul_left _ hB)
  have hhead := headerWidth_public a g shape he hm hl hlc
  have hmet := PayloadHeader.pack_metric_le hp hhead
  unfold rawHeaderPlan
  dsimp only
  rw [powerTwoPlan_value,powerTwoPlan_value]
  exact hmet

end BlockFlow.MaxFlow.Input
