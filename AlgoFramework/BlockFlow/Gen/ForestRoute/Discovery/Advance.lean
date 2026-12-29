import BlockFlow.Gen.ForestRoute.Discovery.Descend

/-!
# Correct bounded traversal dynamics

Every actual DFS tick preserves the discovery invariant.
A nonterminal tick consumes one unit of rank: a root
index, one pending incidence, or a completed vertex.
Thus the fixed bound 2n+2m suffices for all inputs.
-/

namespace BlockFlow.Gen.ForestRoute.Discovery

open Engine Engine.Library BlockFlow.Gen.BinaryRounding

variable {n m : ℕ}

/-- One executable DFS tick preserves all invariants. -/
-- Sketch: Inspect the root/row guards and apply the corresponding
-- transition invariant. For a fresh child, first establish its
-- visit mark, then prove the disjoint row update.
theorem advance_valid {x : Euler.Input n m} {s : State n m} (h : Valid x s) :
    Valid x (advance x s) := by
  cases hs : s.stack with
  | nil =>
    simp only [advance, hs]
    split
    next hr =>
      split
      next hv => exact h.skipRoot hr hv
      next hv => exact h.pushRoot hr hs (Bool.eq_false_of_not_eq_true hv)
    next => exact h
  | cons v vs =>
    simp only [advance, hs]
    split
    next hr => exact h.finish hs hr
    next a rest hr =>
      split
      next hnew =>
        have hp : x.use a.1 = true ∧ s.seen (x.graph.head a) = false := by
          simpa using hnew
        obtain ⟨huse, hf⟩ := hp
        have ht := h.row_tail v a (by rw [hr]; exact List.mem_cons_self)
        rw [descend_popRow]
        apply (h.descend hs ht huse hf).popRow hr
        intro _
        rw [State.descend_seen, if_pos rfl]
      next hskip =>
        apply h.popRow hr
        intro he
        by_contra hn
        have hf := Bool.eq_false_of_not_eq_true hn
        apply hskip
        simp [he, hf]

/-- Popping one nonempty incidence row consumes exactly one cell. -/
-- Sketch: Reuse the Euler row-pop identity for the identical
-- underlying indexed row replacement.
theorem State.popRow_size (s : State n m) {v : Fin n} {a : Euler.Arc m}
    {rest : List (Euler.Arc m)} (hr : Buckets.row s.remaining v = a :: rest) :
    Buckets.size (s.popRow v rest).remaining + 1 = Buckets.size s.remaining := by
  let z : Euler.State n m := ⟨0, 0, s.remaining, Vector.replicate m none⟩
  exact z.pop_size hr

/-- Every nonterminal tick decreases the rank by one. -/
-- Sketch: Descending changes no rank field. Row consumption, a
-- root increment and a vertex completion each decrease the
-- corresponding rank summand exactly once.
theorem advance_rank {x : Euler.Input n m} {s : State n m} (h : Valid x s)
    (hm : s.more = true) : (advance x s).rank + 1 = s.rank := by
  cases hs : s.stack with
  | nil =>
    have hr : s.root < n := by simpa [State.more, hs] using hm
    simp only [advance, hs, dif_pos hr]
    split <;> change n - (s.root + 1) + Buckets.size s.remaining +
      (n - s.doneRev.length) + 1 = _ <;> unfold State.rank <;> omega
  | cons v vs =>
    simp only [advance, hs]
    split
    next hr =>
      have hlt := h.done_length_lt hs
      change n - s.root + Buckets.size s.remaining + (n - (s.doneRev.length + 1)) + 1 = _
      unfold State.rank
      omega
    next a rest hr =>
      have hp := s.popRow_size hr
      split <;> change n - s.root + Buckets.size (s.popRow v rest).remaining +
        (n - s.doneRev.length) + 1 = _ <;> unfold State.rank <;> omega

/-- The terminal guard is equivalent to an empty stack and
exhausted root scan, on valid states. -/
-- Sketch: Decode the local Boolean guard and use root_le.
theorem Valid.finished_of_more_false {x : Euler.Input n m} {s : State n m}
    (h : Valid x s) (hm : s.more = false) : s.root = n ∧ s.stack = [] := by
  cases hs : s.stack with
  | nil =>
    have hn : ¬ s.root < n := by simpa [State.more, hs] using hm
    exact ⟨Nat.le_antisymm h.root_le (Nat.le_of_not_gt hn), rfl⟩
  | cons v vs => simp [State.more, hs] at hm

/-- A terminal traversal is absorbing. -/
-- Sketch: With an empty stack and no remaining root index,
-- the executable step takes its idle branch.
theorem advance_stopped {x : Euler.Input n m} {s : State n m}
    (h : Valid x s) (hm : s.more = false) : advance x s = s := by
  obtain ⟨hr, hs⟩ := h.finished_of_more_false hm
  simp [advance, hs, hr]

/-- Once the root scan is exhausted every vertex is visited. -/
-- Sketch: Each vertex index is strictly below n.
theorem Valid.seen_all {x : Euler.Input n m} {s : State n m}
    (h : Valid x s) (hr : s.root = n) (v : Fin n) : s.seen v = true :=
  h.scanned v (by rw [hr]; exact v.isLt)

/-- On termination every vertex has completed. -/
-- Sketch: Its visit mark belongs to the completed list or the
-- stack, and the stack is empty.
theorem Valid.done_all {x : Euler.Input n m} {s : State n m}
    (h : Valid x s) (hr : s.root = n) (hs : s.stack = []) (v : Fin n) :
    v ∈ s.doneRev.reverse := by
  exact List.mem_reverse.mpr (by simpa [hs] using (h.seen_lists v).mp (h.seen_all hr v))

/-- A finished traversal's completion list has exactly n entries. -/
-- Sketch: Its reverse is duplicate-free and contains every vertex.
theorem Valid.done_length {x : Euler.Input n m} {s : State n m} (h : Valid x s)
    (hr : s.root = n) (hs : s.stack = []) : s.doneRev.length = n := by
  classical
  have hnd : s.doneRev.reverse.Nodup := by simpa [State.orderList, hs] using h.nodup
  have hset : s.doneRev.reverse.toFinset = Finset.univ := by
    ext v
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact h.done_all hr hs v
  rw [← List.length_reverse (as := s.doneRev), ← List.toFinset_card_of_nodup hnd,
    hset, Finset.card_univ, Fintype.card_fin]

/-- A terminal state has rank zero. -/
-- Sketch: All vertices have completed, all rows are empty and
-- there are no remaining root indices.
theorem Valid.stopped_rank {x : Euler.Input n m} {s : State n m} (h : Valid x s)
    (hm : s.more = false) : s.rank = 0 := by
  obtain ⟨hr, hs⟩ := h.finished_of_more_false hm
  have hrows : ∀ v, Buckets.row s.remaining v = [] := fun v =>
    h.done_empty v (List.mem_reverse.mp (h.done_all hr hs v))
  simp [State.rank, hr, Buckets.size, hrows, h.done_length hr hs]

/-- All executable prefixes satisfy the traversal invariant. -/
-- Sketch: Induct on ticks using advance_valid.
theorem run_valid (x : Euler.Input n m) (k : ℕ) : Valid x (run x k) := by
  induction k with
  | zero => exact start_valid x
  | succ k ih =>
    rw [run_succ]
    exact advance_valid ih

/-- The rank of an executable prefix is the initial allowance
minus its tick count, truncated at zero. -/
-- Sketch: Nonterminal ticks subtract one. Once stopped, rank
-- is zero and all subsequent ticks are absorbing.
theorem run_rank (x : Euler.Input n m) (k : ℕ) :
    (run x k).rank = ticks n m - k := by
  induction k with
  | zero => exact start_rank x
  | succ k ih =>
    rw [run_succ]
    have h := run_valid x k
    cases hm : (run x k).more with
    | false =>
      have hz := h.stopped_rank hm
      rw [advance_stopped h hm, hz]
      omega
    | true =>
      have hh := advance_rank h hm
      omega

/-- The fixed-duration traversal has exhausted its guard. -/
-- Sketch: At the specified tick count rank is zero. A
-- further nonterminal tick would strictly reduce rank.
theorem run_finished (x : Euler.Input n m) :
    (run x (ticks n m)).more = false := by
  cases hm : (run x (ticks n m)).more with
  | false => rfl
  | true =>
    have hz := run_rank x (ticks n m)
    have hh := advance_rank (run_valid x _) hm
    omega

end BlockFlow.Gen.ForestRoute.Discovery
