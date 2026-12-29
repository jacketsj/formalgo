import BlockFlow.Impl.Finite.OuterGuardedFamilyPresent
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

/-- The checked family callback's fair-bit requests fit the public
tape cap on all inputs and all replies. -/
-- Sketch: Only a passing preparation draws digits, and its
-- count guard already proves the exact tape bound.
theorem familyCheckedM_within {L : ℕ} (b : P.Setup) (S a g : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (rows : Vector (List (Fin (P.n+P.redEdges))) L)
    (bit : Method R (Fin 2)) (price : Q → ℕ) (hbit : bit.Within price 1) :
    (P.familyCheckedM b S a g c q rows bit).Within price (tapeCap a b.ell (P.n+P.redEdges)) := by
  unfold familyCheckedM
  dsimp only
  split
  · exact Method.within_pure _ _
  · rename_i v hv
    have h := P.checkedFamilyPrepare_limits b S a g c q rows v hv
    exact ((repeatDraw_within bit hbit (tapeSize b.ell a v.settings)).bind (m:=0)
      (fun _ => Method.within_pure _ _)).mono (by rw [Nat.mul_one,Nat.add_zero]; exact h.1)

end BlockFlow.MaxFlow.Input
