import BlockFlow.Applications.Scaling.SmoothClip.SearchInvariant

/-! # The original adaptive search with quadratic-clipped replies

The search itself is unchanged. Its midpoint calls use the
quadratic solver's guarantee via PowerGood, while the acceptance
test remains the inexpensive linear clipped value.
-/
namespace BlockFlow.Applications.Scaling.SmoothClip

open Engine Search

variable {α ι Q : Type} [Fintype ι] {R : Q → Type}
variable {Feasible : α → Prop} {base : α → ι → ℝ} {p : ℕ}
  {ε lower upper : ℝ}

theorem power_loop_ensures (solve : ℝ → Method R α)
    (hsolve : ∀ r, 0 < r → (solve r).Ensures (PowerGood Feasible base p ε r))
    {l w : ℝ} (hl : 0 < l) (n : ℕ) {s : Bracket α}
    (hs : PowerValid Feasible base p ε l w s) :
    (loop base p solve n s).Ensures
      (PowerValid Feasible base p ε l (w / (2 : ℝ)^n)) := by
  induction n generalizing w s with
  | zero => simpa [loop] using hs
  | succ n ih =>
    rw [loop,Method.ensures_bind]
    have hm := hl.trans_le (hs.lower.trans (s.mid_mem hs.order).1)
    refine (hsolve s.mid hm).weaken fun x hx => ?_
    have ht := ih (hs.record hx)
    simpa only [pow_succ,div_div,mul_comm (2 : ℝ)] using ht

theorem power_start_ensures (solve : ℝ → Method R α)
    (hsolve : ∀ r, 0 < r → (solve r).Ensures (PowerGood Feasible base p ε r))
    (h : ScaleBounds Feasible base p lower upper)
    (hn : ∀ z, Feasible z → ∀ i, 0 ≤ base z i)
    (hp : 1 ≤ p) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    (start solve lower upper).Ensures
      (PowerValid Feasible base p ε (lower / 2) (4 * upper - lower / 2)) := by
  unfold start
  rw [Method.ensures_bind]
  have hl : 0 < lower / 2 := by linarith [h.lower_pos]
  have hu : 0 < 4 * upper := by linarith [h.lower_pos,h.order]
  refine (hsolve _ hl).weaken fun x hx => ?_
  rw [Method.ensures_bind]
  refine (hsolve _ hu).weaken fun y hy => ?_
  exact power_initial h hn hp he he' hx hy

-- Sketch: All successful replies maintain the endpoint
-- certificates. The same width schedule gives the relative
-- endpoint spacing needed in power_relative.
theorem power_search_ensures (solve : ℝ → Method R α)
    (hsolve : ∀ r, 0 < r → (solve r).Ensures (PowerGood Feasible base p ε r))
    (h : ScaleBounds Feasible base p lower upper)
    (hn : ∀ z, Feasible z → ∀ i, 0 ≤ base z i)
    (hp : 1 ≤ p) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    (search base p solve lower upper).Ensures (Relative Feasible base p ε) := by
  unfold search
  rw [Method.ensures_bind]
  refine (power_start_ensures solve hsolve h hn hp he he').weaken fun s hs => ?_
  rw [Method.ensures_bind]
  have hl : 0 < lower / 2 := by linarith [h.lower_pos]
  refine (power_loop_ensures solve hsolve hl (steps p lower upper) hs).weaken fun t ht => ?_
  exact ht.relative hn h.lower_pos hp he he' (width_bound hp h.lower_pos h.order)

theorem quadratic_search_ensures (solve : ℝ → Method R α)
    (hsolve : ∀ r, 0 < r → (solve r).Ensures (QuadraticGood Feasible base p ε r))
    (h : ScaleBounds Feasible base p lower upper)
    (hn : ∀ z, Feasible z → ∀ i, 0 ≤ base z i)
    (hp : 1 ≤ p) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    (search base p solve lower upper).Ensures (Relative Feasible base p ε) :=
  power_search_ensures solve
    (fun r hr => (hsolve r hr).weaken fun _ hq => hq.power he) h hn hp he he'

end BlockFlow.Applications.Scaling.SmoothClip
