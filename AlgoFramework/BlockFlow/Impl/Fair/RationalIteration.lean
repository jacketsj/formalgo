import BlockFlow.Impl.Fair.RationalAdvance
import BlockFlow.Impl.Fair.RationalBox
import BlockFlow.Impl.Fair.RationalRouting
import BlockFlow.Impl.Fair.Iteration

/-!
# Simulating all fair iterations with a represented route call

Stop, failure and continuation branch at the same step. A recursive
call consumes only the updated finite record.
-/

namespace BlockFlow.Impl.Fair.Rational

open Engine BlockFlow.Spec BlockFlow.Gen.CutCoords

variable {n m L : ℕ}

variable (G : Digraph n m) (c : Fin m → ℚ) (s t : Fin n) (θ η : ℚ)
variable {p : RouteCall ℚ n m} {q : RouteCall ℝ n m} (h : Routes p q)
include h

theorem step (a : IterationData ℚ n m) :
    Mapped (Option.map (Sum.map iter iter)) (stepM G c s t θ η p a)
      (stepM G (tableMap real c) s t (real θ) (real η) q (iter a)) := by
  unfold stepM
  refine (boxes G c a.flow a.cut θ).bind fun u => ?_
  refine (residual G u a.cut).bind fun r => ?_
  refine (const 0).bind fun z => ?_
  refine (le r z).bind fun e => ?_
  cases e
  · refine (const 2).bind fun w => ?_
    refine (div r w).bind fun τ => ?_
    refine (target s t τ).bind fun b => ?_
    refine (h b u c a.cut η).bind fun y => ?_
    cases y with
    | none => exact Mapped.pure _
    | some f => exact (advance G u a τ f).bind fun v => Mapped.pure _
  · exact Mapped.pure _

theorem loop (k : ℕ) (a : IterationData ℚ n m) :
    Mapped (Option.map iter) (iterateM G c s t θ η p k a)
      (iterateM G (tableMap real c) s t (real θ) (real η) q k (iter a)) := by
  induction k generalizing a with
  | zero => exact Mapped.pure _
  | succ k ih =>
    rw [iterateM, iterateM]
    refine (step G c s t θ η h a).bind fun y => ?_
    rcases y with _ | (stop | next)
    · exact Mapped.pure _
    · exact Mapped.pure _
    · exact ih next

theorem iteration (k : ℕ) :
    Mapped (Option.map iter) (iterationM G c s t θ η p k)
      (iterationM G (tableMap real c) s t (real θ) (real η) q k) :=
  (const 0).bind fun z => loop G c s t θ η h k (initialData s z)

end BlockFlow.Impl.Fair.Rational
