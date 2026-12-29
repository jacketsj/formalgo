import BlockFlow.Impl.Fair.RationalForest
import BlockFlow.Impl.Fair.RationalRouting
import BlockFlow.Impl.Fair.CorrectFlow

/-!
# Rational residual contraction and correction

The input demand halves its box scale at each recursive correction.
The final represented forest route closes the remaining demand. A
missing routing reply returns failure on both sides.
-/

namespace BlockFlow.Impl.Fair.Rational

open Engine BlockFlow.Spec BlockFlow.Gen.CutCoords

variable {n m L : ℕ}

open Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

open BlockFlow.Gen.ForestRouting

variable (x : Euler.Input n m) (p : Postorder n m) (c : Fin m → ℚ)
variable {f : RouteCall ℚ n m} {g : RouteCall ℝ n m} (h : Routes f g)

theorem scaled (κ : ℚ) :
    Mapped (tableMap real) (scaleCapsM κ c) (scaleCapsM (real κ) (tableMap real c)) :=
  gatherReal fun e => mul κ (c e)

include h

theorem contraction (κ η : ℚ) (b : Fin n → ℚ) :
    Mapped (Option.map (tableMap real)) (contractM f c κ η b)
      (contractM g (tableMap real c) (real κ) (real η) (tableMap real b)) := by
  unfold contractM
  refine (scaled c κ).bind fun a => ?_
  refine (h b ⟨a, a⟩ a (Vector.replicate n false) η).bind fun y => ?_
  rcases y with _ | (S | z) <;> exact Mapped.pure _

theorem correction (t η : ℚ) (k : ℕ) (κ : ℚ) (b : Fin n → ℚ) :
    Mapped (Option.map (tableMap real)) (correctLoopM x p c f t η k κ b)
      (correctLoopM x p (tableMap real c) g (real t) (real η) k (real κ) (tableMap real b)) := by
  induction k generalizing κ b with
  | zero =>
    rw [correctLoopM, correctLoopM]
    unfold Mapped
    refine (route x p b).bind fun u v hv => RatLink.pure ?_
    exact congrArg some (show tableMap real (vectorFn u.value) = vectorFn v.value from funext hv)
  | succ k ih =>
    rw [correctLoopM, correctLoopM]
    refine (contraction c h κ η b).bind fun r => ?_
    cases r with
    | none => exact Mapped.pure _
    | some a =>
      refine (remainder (storedGraph x) b a).bind fun d => ?_
      refine (div κ t).bind fun l => ?_
      refine (ih l d).bind fun y => ?_
      cases y with
      | none => exact Mapped.pure _
      | some v =>
        refine (gatherReal fun e => add (a e) (v e)).bind fun w => ?_
        exact Mapped.pure _

theorem correct (q κ : ℚ) (k : ℕ) (b : Fin n → ℚ) :
    Mapped (Option.map (tableMap real)) (correctFlowM x p c f q κ k b)
      (correctFlowM x p (tableMap real c) g (real q) (real κ) k (tableMap real b)) := by
  unfold correctFlowM
  refine (const 2).bind fun t => ?_
  refine (const 1).bind fun o => ?_
  refine (mul t q).bind fun d => ?_
  refine (div o d).bind fun η => ?_
  exact correction x p c h t η k κ b

end BlockFlow.Impl.Fair.Rational
