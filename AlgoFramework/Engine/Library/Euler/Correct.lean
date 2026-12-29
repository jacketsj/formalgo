import Engine.Library.Euler.Parity
import Engine.Duration

/-!
# Euler orientation: logarithm-free duration and correctness

A pop consumes exactly one list cell, a root advance consumes
exactly one root index, and marking changes neither quantity.
The rank is therefore the number of still-unconsumed incidences
plus remaining roots. Its initial value is n+2m. The finite
executable run reaches a finished state within that budget.
-/

namespace Engine.Library.Euler

open Engine Finset

variable {n m : ℕ}

/-- Removing a row head decreases the number of remaining records
by exactly one. -/
-- Sketch: Only the selected vector entry changes, with length one smaller.
theorem State.pop_size (z : State n m) {v : Fin n} {a : Arc m} {rest : List (Arc m)}
    (hrow : Buckets.row z.remaining v = a :: rest) :
    Buckets.size (z.pop v rest).remaining + 1 = Buckets.size z.remaining := by
  calc
    _ = ∑ u : Fin n, ((Buckets.row (z.pop v rest).remaining u).length +
        if v = u then 1 else 0) := by
      simp [Buckets.size, sum_add_distrib]
    _ = _ := by
      apply sum_congr rfl
      intro u _
      rw [State.pop_row]
      by_cases h : v = u
      · subst u
        simp [hrow]
      · simp [h]

/-- A pop consumes one rank unit. -/
-- Sketch: The root index is unchanged and pop_size counts the row cell.
theorem State.pop_rank (z : State n m) {v : Fin n} {a : Arc m} {rest : List (Arc m)}
    (hrow : Buckets.row z.remaining v = a :: rest) : (z.pop v rest).rank + 1 = z.rank := by
  change n - z.root + Buckets.size (z.pop v rest).remaining + 1 = _
  rw [Nat.add_assoc, z.pop_size hrow, State.rank]

/-- Recording a mark does not consume an additional rank unit. -/
-- Sketch: It changes only the mark table and current index.
theorem State.mark_rank (x : Input n m) (z : State n m) (a : Arc m) :
    (z.mark x a).rank = z.rank := rfl

/-- Moving to the next root consumes one rank unit. -/
-- Sketch: The row table stays fixed and the root increases by one.
theorem State.nextRoot_rank (z : State n m) (hroot : z.root < n) :
    z.nextRoot.rank + 1 = z.rank := by
  change n - (z.root + 1) + Buckets.size z.remaining + 1 =
    n - z.root + Buckets.size z.remaining
  omega

/-- On every valid nonfinished state, each tick consumes exactly one unit. -/
-- Sketch: In a nonempty row apply pop_rank, with optional mark_rank.
-- In an empty row apply nextRoot_rank.
theorem advance_rank {x : Input n m} {z : State n m} (hz : Valid x z)
    (hc : z.current < n) : (advance x z).rank + 1 = z.rank := by
  let v : Fin n := ⟨z.current, hc⟩
  have hroot : z.root < n := by
    by_contra hn
    have he : z.root = n := by have := hz.root_le; omega
    have := hz.finished he
    omega
  cases hr : Buckets.row z.remaining v with
  | nil => simpa [advance, hc, v, hr] using z.nextRoot_rank hroot
  | cons a rest =>
    have hpop := z.pop_rank hr
    simp only [advance, hc, ↓reduceDIte, v, hr]
    split <;> simpa [State.mark_rank] using hpop

/-- The initial rank equals the full traversal budget. -/
-- Sketch: The constructed rows contain exactly 2m records.
theorem start_rank (x : Input n m) : (start x).rank = tickBudget n m := by
  simp [start, State.rank, x.rows_size, tickBudget]

/-- A finished valid state absorbs further ticks. -/
-- Sketch: Its current index is the sentinel n.
theorem advance_finished {x : Input n m} {z : State n m} (hz : Valid x z)
    (h : z.root = n) : advance x z = z := by
  simp [advance, hz.finished h]

/-- The successor equation of the executable iteration. -/
-- Sketch: Unfold iterate_succ_apply'.
theorem run_succ (x : Input n m) (k : ℕ) : run x (k + 1) = advance x (run x k) := by
  unfold run
  exact Function.iterate_succ_apply' _ _ _

/-- All finite prefixes satisfy the orientation invariant. -/
-- Sketch: Induct on the ticks using advance_valid.
theorem run_valid (x : Input n m) (hEven : x.EvenNet) (k : ℕ) :
    Valid x (run x k) := by
  induction k with
  | zero => exact start_valid x
  | succ k ih =>
    rw [run_succ]
    exact advance_valid ih hEven

/-- A valid state with the final root index contains a complete
balanced orientation of the enabled edges. -/
-- Sketch: All rows are then exhausted, so consumed certifies every
-- enabled edge was marked. The trail endpoints both equal n.
theorem Valid.finished_orientation {x : Input n m} {z : State n m} (hz : Valid x z)
    (h : z.root = n) : OrientationOK x z.marks := by
  constructor
  · intro e
    constructor
    · exact hz.marked_enabled e
    · intro hu
      apply hz.consumed (e, true) _ hu
      have hr := hz.earlier_empty (x.graph.tail (e, true))
        (by rw [h]; exact (x.graph.tail (e, true)).isLt)
      simp [hr]
  · intro v
    rw [hz.balance]
    simp [State.endpointNet, h, hz.finished h]

/-- After the prescribed number of ticks the traversal has finished. -/
-- Sketch: Before finishing, each tick decreases the rank by one;
-- the initial rank is exactly the tick budget.
theorem run_finished (x : Input n m) (hEven : x.EvenNet) :
    (run x (tickBudget n m)).root = n := by
  have hprogress : ∀ k, (run x k).root = n ∨
      (run x k).rank + k ≤ tickBudget n m := by
    intro k
    induction k with
    | zero => exact Or.inr (by simpa [run] using (start_rank x).le)
    | succ k ih =>
      rw [run_succ]
      have hz := run_valid x hEven k
      by_cases hdone : (run x k).root = n
      · rw [advance_finished hz hdone]
        exact Or.inl hdone
      · have hr : (run x k).root < n := lt_of_le_of_ne hz.root_le hdone
        have hc := hz.current_lt hr
        have hstep := advance_rank hz hc
        have hb := ih.resolve_left hdone
        exact Or.inr (by omega)
  rcases hprogress (tickBudget n m) with h | h
  · exact h
  · have hv := run_valid x hEven (tickBudget n m)
    have hr : (run x (tickBudget n m)).rank = 0 := by omega
    unfold State.rank at hr
    have hl := hv.root_le
    omega

/-- The actual executable orientation satisfies its complete contract. -/
-- Sketch: Combine run_valid and run_finished at the tick budget.
theorem orient_correct (x : Input n m) (hEven : x.EvenNet) : OrientationOK x (orient x) :=
  (run_valid x hEven _).finished_orientation (run_finished x hEven)

/-- Framework dynamics for the valid traversal states. -/
def dynamics (x : Input n m) : Dynamics (State n m) (Marks m) where
  step z w := Valid x z ∧ z.current < n ∧ w = advance x z
  returns z marks := Valid x z ∧ z.root = n ∧ marks = z.marks

/-- Every returned orientation of the dynamics meets the contract. -/
-- Sketch: Its return condition contains the completed invariant.
theorem dynamics_correct (x : Input n m) :
    (dynamics x).Correct (fun _ marks => OrientationOK x marks) := by
  intro _ _ _ marks hret
  obtain ⟨hz, hdone, rfl⟩ := hret
  exact hz.finished_orientation hdone

/-- The framework duration holds for every finite prefix of the
valid traversal dynamics. -/
-- Sketch: Apply byRank using advance_rank.
theorem dynamics_duration (x : Input n m) : (dynamics x).Duration State.rank := by
  apply Dynamics.byRank
  intro z w h
  obtain ⟨hz, hc, rfl⟩ := h
  have := advance_rank hz hc
  omega

end Engine.Library.Euler
