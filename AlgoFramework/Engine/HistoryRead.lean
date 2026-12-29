import Engine.History
import Engine.VisitPairing
import Engine.CenteredSums
import Engine.PrefixExtrema

/-! Observing the states of a deterministic history converts pointwise
update laws into time-indexed mathematical accounting. -/

namespace Engine.History

variable {S V : Type*}

/-- Infer the observation type from the field. A surrounding coercion
changes the observed value without changing the history or the field. -/
@[elab_without_expected_type]
def watch (next : S → S) (init : S) (v : S → V) (t : Nat) : V :=
  v (atStep next init t)

@[simp] theorem watch_zero (next : S → S) (init : S) (v : S → V) :
    watch next init v 0 = v init := rfl

@[simp] theorem watch_succ (next : S → S) (init : S) (v : S → V) (t : Nat) :
    watch next init v (t + 1) = v (next (atStep next init t)) := by
  simp [watch]

/-- A coordinate can be observed before or after taking a history step. -/
theorem watch_succ_apply {ι : Type*} (next : S → S) (init : S) (v : S → ι → V)
    (t : Nat) (i : ι) : watch next init v (t + 1) i = v (next (atStep next init t)) i := by
  rw [watch_succ]

/-- A local equation for one update yields a recurrence of observations. -/
theorem watch_eq (next : S → S) (init : S) (v rhs : S → V)
    (localEq : ∀ s, v (next s) = rhs s) (t : Nat) :
    watch next init v (t + 1) = watch next init rhs t := by
  rw [watch_succ, localEq]
  rfl

section Extrema

variable {α : Type*} [LinearOrder α] {next : S → S} {init : S} {v sample : S → α}

/-- A local minimum update bounds every earlier observed sample. -/
theorem watch_min_le_sample (step : ∀ s, v (next s) = min (v s) (sample s))
    {i j : Nat} (h : i < j) : watch next init v j ≤ watch next init sample i :=
  min_le_sample (fun t => watch_eq next init v (fun s => min (v s) (sample s)) step t) h

/-- A local maximum update bounds every earlier observed sample. -/
theorem watch_sample_le_max (step : ∀ s, v (next s) = max (v s) (sample s))
    {i j : Nat} (h : i < j) : watch next init sample i ≤ watch next init v j :=
  sample_le_max (fun t => watch_eq next init v (fun s => max (v s) (sample s)) step t) h

/-- Local minimum updates are antitone along a history. -/
theorem watch_min_antitone (step : ∀ s, v (next s) = min (v s) (sample s)) :
    Antitone (watch next init v) :=
  min_antitone (fun t => watch_eq next init v (fun s => min (v s) (sample s)) step t)

/-- Local maximum updates are monotone along a history. -/
theorem watch_max_monotone (step : ∀ s, v (next s) = max (v s) (sample s)) :
    Monotone (watch next init v) :=
  max_monotone (fun t => watch_eq next init v (fun s => max (v s) (sample s)) step t)

end Extrema
end Engine.History

namespace Engine.Visits

variable {S ι : Type*} [DecidableEq ι]

/-- A coordinate increment implemented by a state transition agrees with
the mathematical visit counts along its history. -/
theorem watch_count (next : S → S) (init : S) (x : S → ι) (c : S → ι → Nat)
    (T : Nat) (zero : ∀ i, c init i = 0)
    (step : ∀ s i, c (next s) i = c s i + if x s = i then 1 else 0) :
    History.watch next init c T = count (History.watch next init x) T := by
  apply history_pointwise _ _ _ zero
  intro k _ i
  rw [History.watch_succ_apply]
  exact step _ i

end Engine.Visits

namespace Engine.Quadratic

open scoped BigOperators
open FinitePairing History

variable {S ι : Type*} [Fintype ι]

/-- A centered cumulative bound follows from local state-update laws,
without supplying the time-indexed trajectories separately. -/
theorem centered_watch (next : S → S) (init : S) (w inc : S → ι → Nat) (fee : S → Nat)
    {B T : Nat} (initial : ∀ i, w init i = 0)
    (update : ∀ s i, w (next s) i = w s i + inc s i - fee s)
    (center : ∀ s, fee s = Grid.roundUp (pair (w s) (inc s)) (total (w s)))
    (size : ∀ s i, inc s i ≤ B) (rate : Fintype.card ι * B ^ 2 ≤ T) :
    ∀ i, (∑ t ∈ Finset.range T, watch next init inc t i) ≤
      (∑ t ∈ Finset.range T, watch next init fee t) + T := by
  apply centered (w := watch next init w) initial _ _ _ rate
  · intro t _ i
    rw [watch_succ_apply]
    exact update _ i
  · intro t _
    exact center _
  · intro t _ i
    exact size _ i

end Engine.Quadratic
