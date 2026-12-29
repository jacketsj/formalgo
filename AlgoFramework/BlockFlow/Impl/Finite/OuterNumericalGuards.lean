import BlockFlow.Impl.Finite.OuterGuardedFamilyPresent
import BlockFlow.Impl.Finite.OuterGuardedFamilyWork
import BlockFlow.Impl.Finite.OuterBuilderRecords
import BlockFlow.Impl.Finite.Serialization.GuardedHeaderWord
import BlockFlow.Impl.Finite.Serialization.GuardedRetryMachine

/-! Extract the actually executed raw numerical guards without
introducing mathematical invariants. In particular, the returned
header of a passing preparation came from exactly the observed
sparse rational builder, and the subsequent owned retry passes
its pre-execution checks. These observations link the two compiled
word regions to the source controller. -/

namespace BlockFlow.Impl.Finite.Serialization
open Engine Engine.FixedGrid.Storage BlockFlow.Impl.Settings BlockFlow.Impl.Finite.Outer

variable {n m J L K : ℕ}

/-- A passing sparse preparation has the actual builder output,
raw header width guard, and exact serialized header. -/
-- Sketch: Erase the counted builder, then inspect the Boolean
-- check before the actual serializer.
theorem prepareChecked_guards (x : IpmIn ℚ n m J L K) (ell a W : ℕ) (u : SettingsData)
    (h : Retry.Header) (hh : (prepareChecked x ell a W u).value=some h) :
    ∃ z, BuildRat.build x=some z ∧
      (checkMetricPlan (rawHeaderPlan z.value.1 z.value.2 ell a u).value W).value=true ∧
      h=PayloadHeader.build (rawHeaderPlan z.value.1 z.value.2 ell a u).value := by
  obtain ⟨z,hz,_,_,_,_⟩ := BuildRat.build_spec x
  unfold prepareChecked at hh
  dsimp only at hh
  rw [BuildRat.counted_value,hz] at hh
  change (headerChecked z.value.1 z.value.2 ell a W u).value=some h at hh
  let raw := (rawHeaderPlan z.value.1 z.value.2 ell a u).value
  by_cases hc : (checkMetricPlan raw W).value=true
  · refine ⟨z,hz,hc,?_⟩
    unfold headerChecked at hh
    rw [if_pos hc] at hh
    exact (Option.some.inj hh).symm
  · unfold headerChecked at hh
    rw [if_neg hc] at hh
    contradiction

end BlockFlow.Impl.Finite.Serialization

namespace BlockFlow.MaxFlow.Input
open Engine Engine.FixedGrid.Storage BlockFlow.Impl BlockFlow.Impl.Settings
open BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Serialization BlockFlow.Gen

variable (P : Input)

/-- A present numerical preparation exposes its exact guarded
header and the passing raw test of the complete retry. -/
-- Sketch: A present result uses the two positive guard branches;
-- no retry can run on a rejected header or estimate.
theorem checkedNumericalPrepare_guards {L : ℕ} (b : P.Setup) (a g : ℕ)
    (x : IpmIn ℚ P.n P.redEdges P.redEdges L P.redEdges) (u : SettingsData)
    (v : P.CheckedCall L) (hv : (P.checkedNumericalPrepare b a g x u).value=some v) :
    v.input=x ∧ v.settings=u ∧
      (prepareChecked x b.ell a (serializerWidth a b.ell g) u).value=some v.header ∧
      (retryCheck v.header ((a+15)*b.ell) (u.trial.K*2*u.trial.bits) u.geom.mass
        (localCoeff a*b.ell) (retryCap a b.ell (P.n+P.redEdges))).value=true := by
  unfold checkedNumericalPrepare at hv
  dsimp only at hv
  cases hh : (prepareChecked x b.ell a (serializerWidth a b.ell g) u).value with
  | none => rw [hh] at hv; contradiction
  | some hdr =>
    let ck := retryCheck hdr ((a+15)*b.ell) (u.trial.K*2*u.trial.bits) u.geom.mass
      (localCoeff a*b.ell) (retryCap a b.ell (P.n+P.redEdges))
    rw [hh] at hv
    change (if ck.value then some ⟨x,u,hdr⟩ else none)=some v at hv
    by_cases hc : ck.value=true
    · rw [if_pos hc] at hv
      rw [←Option.some.inj hv]
      exact ⟨rfl,rfl,rfl,hc⟩
    · rw [if_neg hc] at hv
      contradiction

/-- The present family preparation retained the actual finite
frame, settings, serialized header and complete retry checks. -/
-- Sketch: Follow first the countdown guard, then the two count
-- guards, and finally the actual positive header and retry tests.
theorem checkedFamilyPrepare_guards {L : ℕ} (b : P.Setup) (S a g : ℕ)
    (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges)
    (rows : Vector (List (Fin (P.n+P.redEdges))) L)
    (v : P.CheckedCall L) (hv : (P.checkedFamilyPrepare b S a g c q rows).value=some v) :
    v.input=P.familyInput b S a c q rows ∧
      v.settings=(settingsPlan a (P.familyShape b c L)).value ∧
      (prepareChecked v.input b.ell a (serializerWidth a b.ell g) v.settings).value=some v.header ∧
      (retryCheck v.header ((a+15)*b.ell) (v.settings.trial.K*2*v.settings.trial.bits) v.settings.geom.mass
        (localCoeff a*b.ell) (retryCap a b.ell (P.n+P.redEdges))).value=true := by
  by_cases hl : c.left ≤ 169*b.ell
  · rw [P.checkedFamilyPrepare_positive b S a g c q rows hl] at hv
    let u := (settingsPlan a (P.familyShape b c L)).value
    let x := P.familyInput b S a c q rows
    let fee : FiniteWork := ⟨(P.rationalIndexPlan b).cost+8,0,(settingsPlan a (P.familyShape b c L)).cost⟩
    change (P.checkedSettingsPrepare b a g x u fee).value=some v at hv
    unfold checkedSettingsPrepare at hv
    dsimp only at hv
    split at hv
    · obtain ⟨hx,hu,hheader,hcheck⟩ := P.checkedNumericalPrepare_guards b a g x u v hv
      rw [←hx,←hu] at hheader
      rw [←hu] at hcheck
      exact ⟨hx,hu,hheader,hcheck⟩
    · contradiction
  · rw [P.checkedFamilyPrepare_negative b S a g c q rows hl] at hv
    contradiction

end BlockFlow.MaxFlow.Input
