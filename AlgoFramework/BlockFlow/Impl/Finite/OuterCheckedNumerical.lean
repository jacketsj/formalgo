import BlockFlow.Impl.Finite.OuterRetryBudget
import BlockFlow.Impl.Finite.OuterGuardedHeaderValid
import BlockFlow.Impl.Finite.Serialization.CheckedBuild
import BlockFlow.Impl.Finite.Serialization.CheckedRetryValid

/-! The checked numerical callback consumes only bounded public
settings, passes the actual raw payload through a width guard,
and verifies a tape-independent retry allowance before drawing.
Every rejected guard retains preceding work. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library Engine.FixedGrid Engine.FixedGrid.Storage Engine.Independent
open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.PriceRep BlockFlow.Ipm.GridTrim
open BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Impl.Sampling
open BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Serialization
open scoped ENNReal

variable (P : Input) {Q : Type} {R : Q → Type}

/-- Retained actual numerical preparation before any bit draw. -/
structure CheckedCall (L : ℕ) where
  input : IpmIn ℚ P.n P.redEdges P.redEdges L P.redEdges
  settings : SettingsData
  header : Retry.Header

/-- Check the actual measured sparse header and raw retry estimate
at an already computed public settings record. -/
def checkedNumericalPrepare {L : ℕ} (b : P.Setup) (a g : ℕ)
    (x : IpmIn ℚ P.n P.redEdges P.redEdges L P.redEdges) (u : SettingsData) :
    FiniteMeter (Option (P.CheckedCall L)) :=
  let h := prepareChecked x b.ell a (serializerWidth a b.ell g) u
  match h.value with
  | none => ⟨none,h.work⟩
  | some hdr =>
    let check := retryCheck hdr ((a+15)*b.ell) (u.trial.K*2*u.trial.bits)
      u.geom.mass (localCoeff a*b.ell) (retryCap a b.ell (P.n+P.redEdges))
    ⟨if check.value then some ⟨x,u,hdr⟩ else none,h.work+⟨check.cost,0,0⟩⟩

/-- A present checked numerical preparation carries the exact
ordinary header and a uniform retry-work certificate. -/
-- Sketch: A passing header guard preserves its value; the final
-- pre-execution cost test certifies every subsequent tape.
theorem checkedNumericalPrepare_present {L : ℕ} (b : P.Setup) (a g : ℕ)
    (x : IpmIn ℚ P.n P.redEdges P.redEdges L P.redEdges) (u : SettingsData)
    (v : P.CheckedCall L) (hv : (P.checkedNumericalPrepare b a g x u).value=some v) :
    v.input=x ∧ v.settings=u ∧ (prepare v.input b.ell a v.settings).value=some v.header ∧
    ∀ xs : List (Fin 2), Retry.controllerWork
      (v.header,(a+15)*b.ell,v.settings.trial.K*2*v.settings.trial.bits,xs.map Fin.val) ≤
        retryCap a b.ell (P.n+P.redEdges) := by
  unfold checkedNumericalPrepare at hv
  dsimp only at hv
  cases hh : (prepareChecked x b.ell a (serializerWidth a b.ell g) u).value with
  | none => rw [hh] at hv; contradiction
  | some hdr =>
    let check := retryCheck hdr ((a+15)*b.ell) (u.trial.K*2*u.trial.bits)
      u.geom.mass (localCoeff a*b.ell) (retryCap a b.ell (P.n+P.redEdges))
    rw [hh] at hv
    change (if check.value then some ⟨x,u,hdr⟩ else none)=some v at hv
    by_cases hcheck : check.value=true
    · rw [if_pos hcheck] at hv
      have hV : v=⟨x,u,hdr⟩ := (Option.some.inj hv).symm
      rw [hV]
      refine ⟨rfl,rfl,prepareChecked_present _ _ _ _ _ hh,?_⟩
      intro xs
      exact retryCheck_work hdr ((a+15)*b.ell) (u.trial.K*2*u.trial.bits)
        u.geom.mass (localCoeff a*b.ell) (retryCap a b.ell (P.n+P.redEdges)) (xs.map Fin.val) hcheck
    · rw [if_neg hcheck] at hv
      contradiction

end BlockFlow.MaxFlow.Input
