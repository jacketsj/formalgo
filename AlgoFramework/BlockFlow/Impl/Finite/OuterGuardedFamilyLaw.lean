import BlockFlow.Impl.Finite.OuterGuardedFamilyBranch
import BlockFlow.Impl.Finite.OuterGuardedRetryValid

/-! The complete checked finite family service has the original
conditional correctness law. Its actual preparation passes every
pre-execution guard on a represented trimmed point and good sparse
family, so the same independent tape law applies. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library Engine.FixedGrid Engine.FixedGrid.Storage Engine.Independent
open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.PriceRep BlockFlow.Ipm.GridTrim
open BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Impl.Sampling
open BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Serialization
open scoped ENNReal

variable (P : Input) {Q : Type} {R : Q → Type}

/-- The checked numerical preparation emits its retained data
if the width-capped header and pre-execution retry tests pass. -/
-- Sketch: At both actual tests substitute the passing observations.
theorem checkedNumericalPrepare_pass {L : ℕ} (b : P.Setup) (a g : ℕ)
    (x : IpmIn ℚ P.n P.redEdges P.redEdges L P.redEdges) (u : SettingsData) (h : Retry.Header)
    (hh : (prepareChecked x b.ell a (serializerWidth a b.ell g) u).value=some h)
    (hc : (retryCheck h ((a+15)*b.ell) (u.trial.K*2*u.trial.bits) u.geom.mass
      (localCoeff a*b.ell) (retryCap a b.ell (P.n+P.redEdges))).value=true) :
    (P.checkedNumericalPrepare b a g x u).value=some ⟨x,u,h⟩ := by
  unfold checkedNumericalPrepare
  dsimp only
  rw [hh]
  change (if (retryCheck h ((a+15)*b.ell) (u.trial.K*2*u.trial.bits) u.geom.mass
      (localCoeff a*b.ell) (retryCap a b.ell (P.n+P.redEdges))).value then
    some (⟨x,u,h⟩ : P.CheckedCall L) else none)=some ⟨x,u,h⟩
  rw [if_pos hc]

/-- Passing the countdown and count tests delegates to the actual
prepared numerical input unchanged. -/
-- Sketch: The two early guards do not modify the retained data.
theorem checkedFamilyPrepare_pass {L : ℕ} (b : P.Setup) (S a g : ℕ)
    (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges)
    (rows : Vector (List (Fin (P.n+P.redEdges))) L)
    (hl : c.left ≤ 169*b.ell)
    (hc : let u := (settingsPlan a (P.familyShape b c L)).value
      u.trial.K ≤ iterationCap a b.ell (P.n+P.redEdges) ∧ u.trial.bits ≤ digitCap a b.ell) :
    (P.checkedFamilyPrepare b S a g c q rows).value=
      (P.checkedNumericalPrepare b a g (P.familyInput b S a c q rows)
        (settingsPlan a (P.familyShape b c L)).value).value := by
  rw [P.checkedFamilyPrepare_positive b S a g c q rows hl]
  rw [P.checkedSettingsPrepare_positive b a g _ _ _ hc]
  rfl

variable (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0<P.cap e)
variable (a g S : ℕ) (b : P.Setup) (hb : Setup.Rep P F b)
variable (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges)
variable (cuts : List (Finset (Fin (P.n+P.redEdges))))
variable (rows : Vector (List (Fin (P.n+P.redEdges))) cuts.length) (hr : Layout.Rows cuts rows)
include hb hr

/-- Every represented trimmed point and good sparse family
successfully prepares its bounded numerical call. -/
-- Sketch: Each pre-execution guard has an independent valid-input
-- theorem: the countdown and leading iteration cap, canonical raw
-- payload width, and the concrete represented retry estimate.
theorem checkedFamilyPrepare_valid (hs : P.FiniteLive F hF hcap a g S c)
    (ht : P.FiniteTrimReady F hF hcap a g S c q)
    (hS : sharpGrid P.decisionScale ≤ S) (hW : S ≤ 2^(g*b.ell))
    (hc : P.FamilySparse F hF hcap a S q cuts) :
    let x := P.familyInput b S a c q rows
    let u := (settingsPlan a (P.familyShape b c cuts.length)).value
    ∃ h, (P.checkedFamilyPrepare b S a g c q rows).value=some ⟨x,u,h⟩ ∧
      (prepare x b.ell a u).value=some h := by
  intro x u
  obtain ⟨z,hz,hd,hf,_,_⟩ := BuildRat.build_spec x
  let hdr := header b.ell (cutDegree a) (106*cutDegree a+3286)
    (grid b.ell (cutDegree a)) u (payload z.value.1 z.value.2 (grid b.ell (cutDegree a)))
  have hl : c.left ≤ 169*b.ell := by
    have h := hs.1.refinements_le
    change c.left ≤ 169*scaleBits P.decisionScale at h
    rw [hb.bits]
    exact h
  have hcount := P.familySettings_caps F hF hcap a g S b hb c q hs ht cuts hc
  have hraw := P.familyRawHeader_width F hF hcap a g S b hb c q cuts rows hr hs ht hS hW hc hz
  have hh : (prepareChecked x b.ell a (serializerWidth a b.ell g) u).value=some hdr := by
    rw [prepareChecked_value x b.ell a _ u hz hraw,prepare_value,hz]
    rfl
  let d := P.thresholdProblem F hF hcap
  let I := P.reduced F hcap
  let s := P.finiteModel F hF hcap S c
  let t := q.model S (d.schedule.stage c.phase) (5*d.schedule.gamma c.left)
  have ha : ActiveInv d.schedule (costGrad I.totalCost) d.ε c.phase c.left s := hs.1
  have htrim : TrimmedInv (costGrad I.totalCost) d.ε t := ht.1
  have hx := P.familyInput_rep F hF hcap a S b hb c q cuts rows hr hs.2.1
  have hcheck := concrete_retryCheck_valid d rfl rfl rfl rfl ha htrim rfl cuts a hc x hx
    z.value.1 z.value.2 hd hf (P.reduced_graphSize_le F hF hcap)
  have hshape := P.familyShape_eq F hF hcap b hb c cuts.length
  have hguard : (retryCheck hdr ((a+15)*b.ell) (u.trial.K*2*u.trial.bits) u.geom.mass
      (localCoeff a*b.ell) (retryCap a b.ell (P.n+P.redEdges))).value=true := by
    unfold hdr u
    rw [hshape,hb.bits]
    exact hcheck
  rw [P.checkedFamilyPrepare_pass b S a g c q rows hl hcount]
  exact ⟨hdr,P.checkedNumericalPrepare_pass b a g x u hdr hh hguard,prepareChecked_present _ _ _ _ _ hh⟩

/-- The actual guarded numerical callback retains the conditional
quarter-power guarantee of the original concrete finite solver. -/
-- Sketch: At a good family, preparation succeeds and preserves the
-- actual settings, frame and ordinary header. Transfer the exact
-- solver law on the same independently drawn tape.
theorem familyCheckedM_almost (r : ℕ) (hl : c.left=r+1)
    (hs : P.FiniteLive F hF hcap a g S c) (ht : P.FiniteTrimReady F hF hcap a g S c q)
    (hS : sharpGrid P.decisionScale ≤ S) (hW : S ≤ 2^(g*b.ell))
    (hc : P.FamilySparse F hF hcap a S q cuts) (bit : Method R (Fin 2))
    (provide : ∀ j, PMF (R j)) (hbit : bit.interpret provide=PMF.uniformOfFintype (Fin 2)) :
    Almost ((P.familyCheckedM b S a g c q rows bit).interpret provide)
      (fun z => ∃ p, z.value=some p ∧ P.FiniteLive F hF hcap a g S (FiniteCursor.advance P c r p))
      (ENNReal.ofReal ((1/4:ℝ)^((a+15)*b.ell))) := by
  let pre := P.checkedFamilyPrepare b S a g c q rows
  let x := P.familyInput b S a c q rows
  let u := (settingsPlan a (P.familyShape b c cuts.length)).value
  obtain ⟨hdr,hv,hh⟩ := P.checkedFamilyPrepare_valid F hF hcap a g S b hb c q cuts rows hr hs ht hS hW hc
  unfold familyCheckedM
  dsimp only
  rw [hv,Method.interpret_bind,repeatDraw_law _ _ hbit]
  let f : List (Fin 2) → FiniteMeter (Option (PointData P.n P.redEdges P.redEdges)) := fun xs =>
    let out := preparedRun q x S b.ell a u hdr xs
    ⟨out.value,pre.work+⟨4*xs.length+4,0,out.cost⟩⟩
  have hgood := P.familyKernel_almost F hF hcap a g S b hb c q cuts rows hr r hl hs ht hS hW hc
  change Almost ((tapePMF (Law.uniform (Fin 2)) (P.familyTapeSize b a c cuts.length)).map f) _ _
  apply Almost.map
  exact hgood.monoOn (fun xs _ hx' => by
    obtain ⟨p,hp,hlive⟩ := hx'
    refine ⟨p,?_,hlive⟩
    change (preparedRun q x S b.ell a u hdr xs).value=some p
    rw [preparedRun_eq q x S b.ell a u xs hdr hh]
    exact hp)

end BlockFlow.MaxFlow.Input
