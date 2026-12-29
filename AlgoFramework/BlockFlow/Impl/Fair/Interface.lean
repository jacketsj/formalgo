import BlockFlow.Approx.Fair.Primitive
import BlockFlow.Approx.Fair.IterationState
import BlockFlow.Spec.EvalGather

/-!
# Opaque residual fair-provider interface

A directed call receives the requested inflow vector, forward/backward
box bounds, the fixed rows' capacity vector, one extra row mask, and
the accuracy. The cut family is fixed by the provider. A represented
reply is either a violated cut or a fitted flow, with an optional
failure branch for arbitrary scalar answers.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Spec BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ}

/-- Indexed directed residual bounds. -/
structure BoxData (V : Type) (m : ℕ) where
  fwd : Fin m → V
  back : Fin m → V

/-- Interpret the real box data. -/
def BoxData.model (d : BoxData ℝ m) : Approx.Fair.Box m := ⟨d.fwd, d.back⟩

/-- Interpret an indexed cut mask. -/
def cutSet (S : Vector Bool n) : Finset (Fin n) :=
  univ.filter fun v => S[v.val] = true

/-- The directed numerical primitive interface. -/
abbrev RouteCall (V : Type) (n m : ℕ) :=
  (Fin n → V) → BoxData V m → (Fin m → V) → Vector Bool n → V →
    Method (OpRet V) (Option (Sum (Vector Bool n) (Fin m → V)))

/-- Mathematical reply of a represented directed solve. -/
def replyModel (r : Sum (Vector Bool n) (Fin m → ℝ)) : Sum (Finset (Fin n)) (Fin m → ℝ) :=
  r.map cutSet id

/-- Exact-linked provider contract for all admissible demands and boxes.
The fixed rows use the passed capacity vector, which may change by a
common scale in the correction calls. The extra cut uses box widths. -/
def RouteCall.Correct (G : Digraph n m) (cuts : List (Finset (Fin n)))
    (call : RouteCall ℝ n m) : Prop :=
  ∀ (b : Fin n → ℝ) (u : BoxData ℝ m) (c : Fin m → ℝ) (S : Vector Bool n) (η : ℝ),
    u.model.Valid c → ZeroSum b → 0 < η → η ≤ 1 →
    ∃ out, evalExact (call b u c S η) = some out ∧
      Approx.Fair.RoutingAnswer G b u.model (Approx.Fair.constraints c cuts u.model (cutSet S))
        η (replyModel out)

/-- Represented outer residual iteration state. -/
structure IterationData (V : Type) (n m : ℕ) where
  cut : Vector Bool n
  flow : Fin m → V
  value : V
  count : ℕ

/-- Mathematical observation of the actual state. -/
def IterationData.model (d : IterationData ℝ n m) : Approx.Fair.IterationState n m :=
  ⟨cutSet d.cut, d.flow, d.value, d.count⟩

end BlockFlow.Impl.Fair
