import BlockFlow.Impl.Finite.OuterCheckedSettings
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

/-- Shared preparation with all three pre-execution guards.
The countdown guard precedes deterministic settings, then
the counts guard precedes sparse numerical construction.
The final retry guard precedes every tape allocation. -/
def checkedFamilyPrepare {L : ℕ} (b : P.Setup) (S a g : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (rows : Vector (List (Fin (P.n+P.redEdges))) L) :
    FiniteMeter (Option (P.CheckedCall L)) :=
  if c.left ≤ 169*b.ell then
    let t := P.rationalIndexPlan b
    let z := settingsPlan a (P.familyShape b c L)
    let fee : FiniteWork := ⟨t.cost+8,0,z.cost⟩
    let x := P.rationalInput b t.value q S c.stage rows z.value.param
    P.checkedSettingsPrepare b a g x z.value fee
  else ⟨none,⟨1,0,0⟩⟩

/-- Execute the bounded prepared header on precisely its independent
numerical tape; preparation failures make no random requests. -/
def familyCheckedM {L : ℕ} (b : P.Setup) (S a g : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (rows : Vector (List (Fin (P.n+P.redEdges))) L)
    (bit : Method R (Fin 2)) : Method R (FiniteMeter (Option (PointData P.n P.redEdges P.redEdges))) := do
  let pre := P.checkedFamilyPrepare b S a g c q rows
  match pre.value with
  | none => pure ⟨none,pre.work⟩
  | some v =>
    let xs ← repeatDraw bit (tapeSize b.ell a v.settings)
    let out := preparedRun q v.input S b.ell a v.settings v.header xs
    pure ⟨out.value,pre.work+⟨4*xs.length+4,0,out.cost⟩⟩

end BlockFlow.MaxFlow.Input
