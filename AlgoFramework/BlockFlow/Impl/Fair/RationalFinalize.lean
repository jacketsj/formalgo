import BlockFlow.Impl.Fair.RationalCorrection
import BlockFlow.Impl.Fair.RationalIteration
import BlockFlow.Impl.Fair.Finalize

/-!
# Rational final flow

Both the residual correction and the final capacity rescaling
commute with the rational embedding.
-/

namespace BlockFlow.Impl.Fair.Rational

open Engine BlockFlow.Spec BlockFlow.Gen.CutCoords

variable {n m L : ℕ}

open Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

open BlockFlow.Gen.ForestRouting

theorem rescale (ε : ℚ) (f r : Fin m → ℚ) :
    Mapped (tableMap real) (rescaleM ε f r)
      (rescaleM (real ε) (tableMap real f) (tableMap real r)) := by
  unfold rescaleM
  refine (const 1).bind fun o => ?_
  refine (const 8).bind fun e => ?_
  refine (div ε e).bind fun p => ?_
  refine (add o p).bind fun d => ?_
  refine (div o d).bind fun i => ?_
  exact gatherReal fun j => (add (f j) (r j)).bind fun a => mul i a

theorem finish (x : Euler.Input n m) (p : Postorder n m) (c : Fin m → ℚ)
    {f : RouteCall ℚ n m} {g : RouteCall ℝ n m} (h : Routes f g)
    (s t : Fin n) (ε q : ℚ) (a : IterationData ℚ n m) :
    Mapped (Option.map (tableMap real)) (finalizeM x p c f s t ε q a)
      (finalizeM x p (tableMap real c) g s t (real ε) (real q) (iter a)) := by
  unfold finalizeM
  refine (target s t a.value).bind fun u => ?_
  refine (remainder (storedGraph x) u a.flow).bind fun b => ?_
  refine (const 24).bind fun d => ?_
  refine (div ε d).bind fun κ => ?_
  refine (correct x p c h q κ (Nat.clog 2 m) b).bind fun y => ?_
  cases y with
  | none => exact Mapped.pure _
  | some r => exact (rescale ε a.flow r).bind fun _ => Mapped.pure _

end BlockFlow.Impl.Fair.Rational
