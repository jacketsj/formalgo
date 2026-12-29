import BlockFlow.Applications.Scaling.Search.Invariant

/-! # Relative correctness of the adaptive method

Each solver call may produce a different admissible candidate.
The loop invariant therefore applies to every answer path of the
open Method, including repeated scales with different replies.
-/
namespace BlockFlow.Applications.Scaling.Search

open Engine

variable {α ι Q : Type} [Fintype ι] {R : Q → Type}
variable {Feasible : α → Prop} {base : α → ι → ℝ} {p : ℕ}
  {ε lower upper : ℝ}

-- Sketch: The next query is positive since it lies above the
-- positive initial lower endpoint. One valid reply preserves
-- validity and halves the allowed width.
theorem loop_ensures (solve : ℝ → Method R α)
    (hsolve : ∀ r, 0 < r → (solve r).Ensures (Good Feasible base p ε r))
    {l w : ℝ} (hl : 0 < l) (n : ℕ) {s : Bracket α}
    (hs : Valid Feasible base p ε l w s) :
    (loop base p solve n s).Ensures
      (Valid Feasible base p ε l (w / (2 : ℝ)^n)) := by
  induction n generalizing w s with
  | zero => simpa [loop] using hs
  | succ n ih =>
    rw [loop,Method.ensures_bind]
    have hm := hl.trans_le (hs.lower.trans (s.mid_mem hs.order).1)
    refine (hsolve s.mid hm).weaken fun x hx => ?_
    have hn := ih (hs.record hx)
    simpa only [pow_succ,div_div,mul_comm (2 : ℝ)] using hn

theorem start_ensures (solve : ℝ → Method R α)
    (hsolve : ∀ r, 0 < r → (solve r).Ensures (Good Feasible base p ε r))
    (h : ScaleBounds Feasible base p lower upper)
    (hn : ∀ z, Feasible z → ∀ i, 0 ≤ base z i)
    (hp : 1 ≤ p) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    (start solve lower upper).Ensures
      (Valid Feasible base p ε (lower / 2) (4 * upper - lower / 2)) := by
  unfold start
  rw [Method.ensures_bind]
  have hl : 0 < lower / 2 := by linarith [h.lower_pos]
  have hu : 0 < 4 * upper := by linarith [h.lower_pos,h.order]
  refine (hsolve _ hl).weaken fun x hx => ?_
  rw [Method.ensures_bind]
  refine (hsolve _ hu).weaken fun y hy => ?_
  exact initial_valid h hn hp he he' hx hy

-- Sketch: Establish the initial endpoint certificates, run the
-- prescribed number of halvings, and return the cached upper
-- candidate. The width schedule makes the final additive error
-- absorbable for all feasible comparison costs.
theorem search_ensures (solve : ℝ → Method R α)
    (hsolve : ∀ r, 0 < r → (solve r).Ensures (Good Feasible base p ε r))
    (h : ScaleBounds Feasible base p lower upper)
    (hn : ∀ z, Feasible z → ∀ i, 0 ≤ base z i)
    (hp : 1 ≤ p) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    (search base p solve lower upper).Ensures (Relative Feasible base p ε) := by
  unfold search
  rw [Method.ensures_bind]
  refine (start_ensures solve hsolve h hn hp he he').weaken fun s hs => ?_
  rw [Method.ensures_bind]
  have hl : 0 < lower / 2 := by linarith [h.lower_pos]
  refine (loop_ensures solve hsolve hl (steps p lower upper) hs).weaken fun t ht => ?_
  exact ht.relative hn h.lower_pos hp he he' (width_bound hp h.lower_pos h.order)

end BlockFlow.Applications.Scaling.Search
