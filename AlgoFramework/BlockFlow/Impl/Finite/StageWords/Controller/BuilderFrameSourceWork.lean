import BlockFlow.Impl.Finite.StageWords.Controller.BuilderFrameWork
import BlockFlow.Impl.Finite.StageWords.Controller.RefineFamilyCorrect
import BlockFlow.Impl.Finite.StageWords.Controller.ReachableCap
import BlockFlow.Impl.Finite.StageWords.Controller.SourceSpan

/-! The preparation of the actual sparse builder's source frame
uses bounded words and linear sparse storage, including the
original member list without any re-enumeration of all cuts. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Frame
open Engine Engine.Library Formalgo Formalgo.Lib.IR Layout MachineKit.Control BlockFlow.Gen
open BlockFlow.Impl.Hierarchy BlockFlow.Impl.Settings BlockFlow.Impl.Sampling BlockFlow.Impl.BuildWords
open BlockFlow.MaxFlow.Input Controller

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

@[local simp] private theorem span_pair {A B : Type} [Code A ℕ] [Code B ℕ] (a : A) (b : B) :
    span (a,b)=span a+span b := List.length_append
@[local simp] private theorem span_nat (x : ℕ) : span x=1 := rfl
@[local simp] private theorem span_natlist (xs : List ℕ) : span xs=xs.length+1 := by
  change (Code.encode (Value:=ℕ) xs).length=_
  rw [show Code.encode (Value:=ℕ) xs=xs.length::(rows xs).2 from rfl,List.length_cons,length_payload]
  change 1*xs.length+1=xs.length+1
  omega

variable (P : BlockFlow.MaxFlow.Input) (b : P.Setup) (S a : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (f : Family (P.n+P.redEdges))

-- Sketch: The exact member lists keep their original lengths;
-- the weighted volume charges at least one unit per occurrence.
include S a c q in
theorem familyMembers_le : (Segments.encode (familyRows P f.rows)).2.length≤ familyWeight (P.familyWeightAt b) f := by
  rw [←P.familyInput_volume b S a c q f]
  unfold Segments.encode familyRows Point.volume
  rw [List.length_flatten,List.map_ofFn,Function.comp_def,List.sum_ofFn]
  apply Finset.sum_le_sum
  intro k _
  rw [List.length_map]
  change ((P.familyInput b S a c q f.rows).cuts k).length≤ _
  induction (P.familyInput b S a c q f.rows).cuts k with
  | nil => simp
  | cons u us ih => simp only [List.length_cons,List.map_cons,List.sum_cons]; omega

-- Sketch: All raw member indices are their original finite
-- vertex indices, regardless of repeated occurrences.
theorem familyMember_index {v : ℕ} (h : v∈(Segments.encode (familyRows P f.rows)).2) : v<P.n+P.redEdges := by
  unfold Segments.encode familyRows at h
  obtain ⟨r,hr,hv⟩ := List.mem_flatten.mp h
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
  exact w.isLt

-- Sketch: Encode only the actual boundary, four scalar
-- settings/cap words, and two natural arrays of the cut CSR.
theorem sourceSpan_le (C : ℕ) : span (sourceInput P b S a c q f.rows C)≤
    27+4*P.n+19*P.redEdges+f.count+familyWeight (P.familyWeightAt b) f := by
  let z := Segments.encode (familyRows P f.rows)
  let u := (settingsPlan a (P.familyShape b c f.count)).value.param
  change span (Boundary.sourceInput P b S {c with point:=q},(C,u.alpha,encodeFraction u.h),z)≤_
  have h := boundarySpan P b S {c with point:=q}
  have hz : span z=f.count+(Segments.encode (familyRows P f.rows)).2.length+2 := by
    change span (z.1,z.2)=_
    rw [span_pair,span_natlist,span_natlist]
    have h' : z.1.length=f.count := by simp [z,familyRows]
    rw [h']
    change f.count+1+(Segments.encode (familyRows P f.rows)).2.length+1=_
    omega
  rw [span_pair,h,span_pair,hz]
  change 21+4*P.n+19*P.redEdges+(4+_)≤_
  have hv := familyMembers_le P b S a c q f
  omega

variable (F : ℕ) (hF : F≤ P.capSum) (hcap : ∀ e,0<P.cap e) (hb : Setup.Rep P F b)
    (g C A : ℕ) (hc : P.PhysicalStage b.ell c) (hS : S≤2^(g*b.ell))
    (hq : (pointGuardPlan q (pointBits a b.ell g)).value=true) (hf : P.FamilyWithin b f)
    (hC : 2^(outerCapBits a b.ell g)≤ C) (hA : C≤2^A)

include hF hcap hb hc hS hq hf hC hA in
/-- The actual builder preparation's raw input fits a fixed
margin over the public arithmetic cap. This uses only physical
stage widths and the passing point guard. -/
-- Sketch: The old static and point frame has its independent
-- public width. Exact settings fractions fit the same cap.
-- Sparse family offsets and indices fit the public dimension
-- and weighted volume bounds. Sum the three packed metrics.
theorem sourceMetric_le : inputMetric (sourceInput P b S a c q f.rows C)≤2^(A+4) := by
  have he : 1≤ b.ell := by rw [hb.bits]; exact scaleBits_pos P.decisionScale_two_le
  have hsize := P.reduced_sizePow F hF hcap b hb
  have hwidth := outerCapBits_bounds a b.ell g he
  have h12 : 2^(12*b.ell)≤ C := (Nat.pow_le_pow_right (by decide) (show 12*b.ell≤ outerCapBits a b.ell g by have h := hwidth.staticGrid; omega)).trans hC
  obtain ⟨hcount,hvol⟩ := P.familyWithin_caps b hb.bits f hf
  have htotal := P.familySourceSpan_width F hF hcap b hb
  have hV : (112*b.ell)*(2*P.n+5*P.redEdges)≤ P.familySourceSpanCap b.ell := by unfold familySourceSpanCap; nlinarith
  have hfc : f.count≤ C := hcount.trans ((show P.familyCountCap b.ell≤ P.familySourceSpanCap b.ell by unfold familyCountCap familySourceSpanCap; nlinarith).trans (htotal.trans h12))
  have hrows : (Segments.encode (familyRows P f.rows)).2.length≤ C :=
    (familyMembers_le P b S a c q f).trans (hvol.trans (hV.trans (htotal.trans h12)))
  have hidx : P.n+P.redEdges≤ C := hsize.trans ((Nat.pow_le_pow_right (by decide) (show b.ell≤12*b.ell by omega)).trans h12)
  let z := Segments.encode (familyRows P f.rows)
  have hz₁ : WordMetric.Fits C z.1 := WordMetric.list (by simpa [z,familyRows] using hfc)
    (fun v hv=>WordMetric.nat ((Segments.ends_bounded hv).trans hrows))
  have hz₂ : WordMetric.Fits C z.2 := WordMetric.list hrows
    (fun v hv=>WordMetric.nat ((familyMember_index P f hv).le.trans hidx))
  have hz : inputMetric z≤2*C+2 := by
    apply WordMetric.metric_le (fun w hw=>(WordMetric.prod hz₁ hz₂ w hw).trans (by omega))
    change span z≤ _
    change span (z.1,z.2)≤ _
    rw [span_pair,span_natlist,span_natlist]
    have hl : z.1.length≤ C := by simpa [z,familyRows] using hfc
    have hl₂ : z.2.length≤ C := hrows
    omega
  have hpoint : P.PhysicalCursor a b.ell g {c with point:=q} := by
    refine ⟨hc,?_⟩
    apply ((pointGuardPlan_value q (pointBits a b.ell g)).mp hq).mono
    cases c.phase <;> simp [pointPhaseBits]
  have hboundary := Boundary.source_metric_public P F a g S hF hcap b hb {c with point:=q} hpoint hS
  have hbnd : inputMetric (Boundary.sourceInput P b S {c with point:=q})≤ C :=
    hboundary.trans ((Nat.pow_le_pow_right (by decide) (boundaryBits_le a b.ell g he)).trans hC)
  let s := P.familyShape b c f.count
  have hs : P.n+P.redEdges≤ Online.bound b.ell := hsize.trans (Nat.pow_le_pow_right (by decide) (show b.ell≤35*b.ell by omega))
  have hm : s.m≤ Online.bound s.ell := (Nat.le_add_left _ _).trans hs
  have hL : s.count≤ BlockFlow.Approx.Level.levelCountBound (Online.bound s.ell)*Online.bound s.ell := hf.1.trans (Nat.mul_le_mul_left _ hs)
  have hset := hierarchy_settings_width a s he hm hc.1 hL
  let u := (settingsPlan a s).value.param
  have hset' : ParameterData.Fits u (publicWidth a b.ell g) := by
    apply hset.param.mono
    change settingsWidthCoeff*(112*b.ell+Nat.clog 2 (a+1))≤ publicWidth a b.ell g
    unfold publicWidth
    omega
  have hcap' : 2^(publicWidth a b.ell g)≤ C := (Nat.pow_le_pow_right (by decide) (show publicWidth a b.ell g≤ outerCapBits a b.ell g by have h := hwidth.settings; omega)).trans hC
  have hα := hset'.alpha.trans hcap'
  have hh₁ := hset'.h.num.trans hcap'
  have hh₂ := hset'.h.den.trans hcap'
  have hf' : inputMetric (C,u.alpha,encodeFraction u.h)≤ C+4 := by
    apply WordMetric.metric_le (fun w hw=>(WordMetric.prod (WordMetric.nat (show C≤C from le_rfl))
      (WordMetric.prod (WordMetric.nat hα) (WordMetric.prod (WordMetric.nat hh₁) (WordMetric.nat hh₂))) w hw).trans (by omega))
    change 4≤ C+4
    omega
  have hpair := WordMetric.metric_pair_le (C,u.alpha,encodeFraction u.h) z
  have hwhole := WordMetric.metric_pair_le (Boundary.sourceInput P b S {c with point:=q}) ((C,u.alpha,encodeFraction u.h),z)
  change inputMetric (sourceInput P b S a c q f.rows C)≤ _ at hwhole
  rw [pow_add]
  have hpos : 1≤2^A := Nat.one_le_pow _ _ (by decide)
  omega

end BlockFlow.Impl.Finite.Outer.StageWords.Frame
