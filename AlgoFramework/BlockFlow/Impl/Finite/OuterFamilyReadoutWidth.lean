import BlockFlow.Impl.Finite.OuterReadoutWidth
import BlockFlow.Impl.Finite.OuterFamilyMachine
import BlockFlow.Impl.Finite.OuterGuardedBuilderWidth

/-! The actual prepared family readout fits a public word width
even before its output guard. A successful raw retry check bounds
the solver grid and every observed solver coordinate. The checked
outer input, exact settings and all-path family count fund the
remaining sparse integer arithmetic. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.WordMetric
open BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Impl
open BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Serialization
open BlockFlow.Impl.Settings BlockFlow.Impl.Sampling BlockFlow.Impl.Hierarchy BlockFlow.Approx.Level

variable (P : Input)

/-- All actual input words of a passing numerical readout share
the public point-bit envelope, including the solver grid and
arbitrary accepted primal/price coordinates. -/
-- Sketch: Recover the actual settings and passing retry test.
-- The family size and stage countdown fund the parameter width;
-- the raw test supplies the solver grid and coordinate cap.
theorem familyReadout_inputs (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0<P.cap e)
    (b : P.Setup) (hb : Setup.Rep P F b) (S a g : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (f : Family (P.n+P.redEdges))
    (hf : P.FamilyWithin b f) (hc : P.PhysicalStage b.ell c) (hgrid : S ≤ 2^(g*b.ell))
    (v : P.CheckedCall f.count) (hv : (P.checkedFamilyPrepare b S a g c q f.rows).value=some v)
    (xs : List (Fin 2)) (z : Storage.Dynamic)
    (hz : AttemptSpec.readFlag (Retry.flagResult
      (v.header,(a+15)*b.ell,v.settings.trial.K*2*v.settings.trial.bits,xs.map Fin.val))=some z) :
    let W := pointBits a b.ell g
    NatFits f.count W ∧ NatFits (P.redEdges+P.redEdges) W ∧
    NatFits S W ∧ NatFits v.header.1.2.1.1 W ∧
    (v.settings.param.alpha : Fraction).Fits W ∧ v.settings.param.h.Fits W ∧
    CoordinatesWithin (2^W) z := by
  intro W
  let u := (settingsPlan a (P.familyShape b c f.count)).value
  have he : 1 ≤ b.ell := by rw [hb.bits]; exact scaleBits_pos P.decisionScale_two_le
  have hsize := P.reduced_sizePow F hF hcap b hb
  have hwide : publicWidth a b.ell g ≤ W := by change publicWidth a b.ell g≤8*publicWidth a b.ell g+3; omega
  have hbound : P.n+P.redEdges ≤ Online.bound b.ell :=
    hsize.trans (Nat.pow_le_pow_right (by decide) (by change b.ell ≤ 35*b.ell; omega))
  have hcount : f.count ≤ levelCountBound (Online.bound b.ell)*Online.bound b.ell :=
    hf.1.trans (Nat.mul_le_mul_left _ hbound)
  have hm : P.redEdges ≤ Online.bound b.ell := (Nat.le_add_left _ _).trans hbound
  have hu := settings_fit a g (P.familyShape b c f.count) he hm hc.1 hcount
  obtain ⟨_,hu',_,hcheck⟩ := P.checkedFamilyPrepare_guards b S a g c q f.rows v hv
  change v.settings=u at hu'
  have hparams : v.settings.param.Fits (publicWidth a b.ell g) := by rw [hu']; exact hu
  have hlim := Retry.retryCheck_limits v.header ((a+15)*b.ell)
    (v.settings.trial.K*2*v.settings.trial.bits) v.settings.geom.mass (localCoeff a*b.ell)
    (retryCap a b.ell (P.n+P.redEdges)) hcheck
  have hn : NatFits v.header.1.2.1.1 (localCoeff a*b.ell) :=
    (WordMetric.nat_iff _ _).mp ((WordMetric.prod_iff _ _ _).mp hlim.params).1
  have hlc : localCoeff a*b.ell ≤ publicWidth a b.ell g := by
    unfold publicWidth
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have hlc' := hlc.trans hwide
  have hcoord := Retry.retryCheck_coordinates v.header ((a+15)*b.ell)
    (v.settings.trial.K*2*v.settings.trial.bits) v.settings.geom.mass (localCoeff a*b.ell)
    (retryCap a b.ell (P.n+P.redEdges)) hcheck _ hz
  have hL : f.count ≤ 2^(43*b.ell) := by
    have h := hcount.trans (Nat.mul_le_mul_right (Online.bound b.ell) (levelCountBound_width _ he))
    change f.count ≤ 2^(8*b.ell)*2^(35*b.ell) at h
    rw [←Nat.pow_add,show 8*b.ell+35*b.ell=43*b.ell by omega] at h
    exact h
  have hW : 43*b.ell ≤ W := by
    unfold W pointBits publicWidth
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have hm2 : NatFits (P.redEdges+P.redEdges) (b.ell+1) := by
    have hm' := (Nat.le_add_left _ _).trans hsize
    unfold NatFits
    rw [Nat.pow_succ]
    omega
  exact ⟨(show NatFits f.count (43*b.ell) from hL).mono hW,
    hm2.mono (by omega),(scale_fit a b.ell g S hgrid).mono hwide,hn.mono hlc',
    Fraction.fits_natCast (hparams.alpha.mono hwide),hparams.h.mono hwide,
    hcoord.widen (Nat.pow_le_pow_right (by decide) hlc')⟩

/-- Every actual integer numerical candidate readout is bounded,
including an inaccurate accepted solver buffer that is later
rejected by the output point guard. -/
-- Sketch: Specialize the generic arithmetic update theorem to
-- the exact prepared settings, raw observed coordinates, and
-- already passing outer point guard.
theorem familyReadout_fits (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0<P.cap e)
    (b : P.Setup) (hb : Setup.Rep P F b) (S a g : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (f : Family (P.n+P.redEdges))
    (hf : P.FamilyWithin b f) (hc : P.PhysicalStage b.ell c) (hgrid : S ≤ 2^(g*b.ell))
    (hq : q.WordFits (pointBits a b.ell g))
    (v : P.CheckedCall f.count) (hv : (P.checkedFamilyPrepare b S a g c q f.rows).value=some v)
    (xs : List (Fin 2)) (p : PointData P.n P.redEdges P.redEdges)
    (hp : (preparedRun q v.input S b.ell a v.settings v.header xs).value=some p) :
    p.WordFits (6*pointBits a b.ell g+2) := by
  let y := Retry.flagResult (v.header,(a+15)*b.ell,v.settings.trial.K*2*v.settings.trial.bits,xs.map Fin.val)
  let N := v.header.1.2.1.1
  let u := v.settings.param
  change (readout q v.input S N u y).value=some p at hp
  rw [readout_value] at hp
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨hL,_,hS,hN,hα,hh,hcoord⟩ :=
    P.familyReadout_inputs F hF hcap b hb S a g c q f hf hc hgrid v hv xs z hz
  exact updatePlan_fits q v.input S N u.alpha u.h _ _ hq hL hS hN hα hh
    (fun i => hcoord.readPrimal i.val) (fun j => hcoord.readPrice j.val)

end BlockFlow.MaxFlow.Input
