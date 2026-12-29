import BlockFlow.Impl.Finite.StageWords.Controller.RefineReplay

/-! Replay the whole actual family-local guarded provider. No
arithmetic operation consumes randomness, and a numerical tape
is allocated only after all source preparation tests have passed. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage BlockFlow.Gen BinaryReplay
open BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Impl.Sampling BlockFlow.Impl.Finite.Serialization
open BlockFlow.MaxFlow.Input
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
attribute [local irreducible] prepareChecked retryCheck settingsPlan preparedRun
attribute [local irreducible] BlockFlow.MaxFlow.Input.rationalIndexPlan BlockFlow.MaxFlow.Input.rationalInput
attribute [local irreducible] BlockFlow.MaxFlow.Input.familyShape BlockFlow.MaxFlow.Input.checkedSettingsPrepare

variable (P : BlockFlow.MaxFlow.Input) (b : P.Setup) (S : ℕ)
    (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges)
    (cfg : Config) (xs : List ℕ) (i : ℕ) (f : Family (P.n+P.redEdges))

def familyMethod := P.familyCheckedM b S cfg.1 cfg.2.1 c q f.rows finiteBit

def familyObserved : Option (PointData P.n P.redEdges P.redEdges) × ℕ :=
  let z := run xs ((familyMethod P b S c q cfg f).link drawRandom) i
  (pointFilter (pointBits cfg.1 b.ell cfg.2.1) z.1.value,z.2)

/-- The source settings guard and checked numerical preparation
retain precisely the observed header, with the same final
retry test. Keep the actual settings and input abstract. -/
-- Sketch: Inspect the two source guards and the optional
-- prepared header, without expanding its physical builder.
theorem checkedSettings_value {L : ℕ} (a g : ℕ)
    (x : IpmIn ℚ P.n P.redEdges P.redEdges L P.redEdges) (u : SettingsData) (fee : FiniteWork) :
    (P.checkedSettingsPrepare b a g x u fee).value=
      if u.trial.K ≤ iterationCap a b.ell (P.n+P.redEdges) ∧ u.trial.bits ≤ digitCap a b.ell then
        (prepareChecked x b.ell a (serializerWidth a b.ell g) u).value.bind (fun hdr =>
          if (retryCheck hdr ((a+15)*b.ell) (u.trial.K*2*u.trial.bits) u.geom.mass
            (localCoeff a*b.ell) (retryCap a b.ell (P.n+P.redEdges))).value then some ⟨x,u,hdr⟩ else none)
      else none := by
  unfold BlockFlow.MaxFlow.Input.checkedSettingsPrepare
  dsimp only
  by_cases hcount : u.trial.K ≤ iterationCap a b.ell (P.n+P.redEdges) ∧ u.trial.bits ≤ digitCap a b.ell
  · rw [if_pos hcount,if_pos hcount]
    unfold BlockFlow.MaxFlow.Input.checkedNumericalPrepare FiniteMeter.prepend
    dsimp only
    cases (prepareChecked x b.ell a (serializerWidth a b.ell g) u).value <;> rfl
  · rw [if_neg hcount,if_neg hcount]


end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
