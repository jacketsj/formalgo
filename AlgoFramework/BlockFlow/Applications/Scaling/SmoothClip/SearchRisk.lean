import BlockFlow.Applications.Scaling.SmoothClip.SearchInvariant
import Engine.Randomized
import BlockFlow.Applications.Scaling.Search.Work
import Engine.BinaryLawContract

/-! # Conditional failure budgets for adaptive scale changes

Each midpoint depends on earlier replies. The risk argument
applies the local solver guarantee at that actual midpoint,
conditioned on the valid bracket from the preceding calls.
The total budget includes both endpoint queries.
-/
namespace BlockFlow.Applications.Scaling.SmoothClip

open Engine Search
open scoped ENNReal

variable {α ι : Type} [Fintype ι]
variable {Feasible : α → Prop} {base : α → ι → ℝ} {p : ℕ}
  {ε lower upper : ℝ} {δ : ℝ≥0∞}

-- Sketch: Almost.bind uses the distribution at the chosen
-- midpoint. Given a good reply, its continuation maintains the
-- invariant. Add one local failure budget per halving.
theorem power_loop_almost (solve : ℝ → PMF α)
    (hsolve : ∀ r, 0 < r → Almost (solve r) (PowerGood Feasible base p ε r) δ)
    {l w : ℝ} (hl : 0 < l) (n : ℕ) {s : Bracket α}
    (hs : PowerValid Feasible base p ε l w s) :
    Almost (loop base p solve n s) (PowerValid Feasible base p ε l (w / (2 : ℝ)^n))
      ((n : ℝ≥0∞)*δ) := by
  induction n generalizing w s with
  | zero =>
    simp only [loop,pow_zero,div_one,Nat.cast_zero,zero_mul]
    exact Almost.pure_of hs _
  | succ n ih =>
    have hm := hl.trans_le (hs.lower.trans (s.mid_mem hs.order).1)
    have hq := (hsolve s.mid hm).bind
      (Q := PowerValid Feasible base p ε l (w / (2 : ℝ)^(n+1)))
      (ε := (n : ℝ≥0∞)*δ) (f := fun x => loop base p solve n (s.record base p x))
      (fun x _ hx => by
        have hn := ih (hs.record hx)
        simpa only [pow_succ,div_div,mul_comm (2 : ℝ)] using hn)
    simpa [loop,Nat.cast_succ,add_mul,add_comm] using hq

theorem power_start_almost (solve : ℝ → PMF α)
    (hsolve : ∀ r, 0 < r → Almost (solve r) (PowerGood Feasible base p ε r) δ)
    (h : ScaleBounds Feasible base p lower upper)
    (hn : ∀ z, Feasible z → ∀ i, 0 ≤ base z i)
    (hp : 1 ≤ p) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    Almost (start solve lower upper)
      (PowerValid Feasible base p ε (lower / 2) (4 * upper - lower / 2)) (δ+δ) := by
  unfold start
  have hl : 0 < lower / 2 := by linarith [h.lower_pos]
  have hu : 0 < 4 * upper := by linarith [h.lower_pos,h.order]
  apply (hsolve _ hl).bind
  intro x _ hx
  have htail := (hsolve _ hu).bind (ε := 0)
    (Q := PowerValid Feasible base p ε (lower / 2) (4 * upper - lower / 2))
    (f := fun y => PMF.pure ⟨lower / 2,x,4 * upper,y⟩)
    (fun y _ hy => Almost.pure_of (power_initial h hn hp he he' hx hy) 0)
  rw [add_zero] at htail
  exact htail

-- Sketch: The cache begins with two successful endpoint queries,
-- and the conditional loop bound applies from that event onward.
-- Selecting the certified upper candidate introduces no failure.
theorem power_search_almost (solve : ℝ → PMF α)
    (hsolve : ∀ r, 0 < r → Almost (solve r) (PowerGood Feasible base p ε r) δ)
    (h : ScaleBounds Feasible base p lower upper)
    (hn : ∀ z, Feasible z → ∀ i, 0 ≤ base z i)
    (hp : 1 ≤ p) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    Almost (search base p solve lower upper) (Relative Feasible base p ε)
      ((calls p lower upper : ℝ≥0∞)*δ) := by
  have hl : 0 < lower / 2 := by linarith [h.lower_pos]
  unfold search calls
  rw [Nat.cast_add,add_mul,show (↑(2 : ℕ) : ℝ≥0∞) * δ = δ+δ by simp [two_mul],
    add_comm]
  apply (power_start_almost solve hsolve h hn hp he he').bind
  intro s _ hs
  have hmid := power_loop_almost solve hsolve hl (steps p lower upper) hs
  have htail := hmid.bind (ε := 0) (Q := Relative Feasible base p ε)
    (f := fun t => PMF.pure t.accepted) (fun t _ ht =>
      Almost.pure_of (ht.relative hn h.lower_pos hp he he'
        (width_bound hp h.lower_pos h.order)) 0)
  rw [add_zero] at htail
  exact htail

theorem quadratic_search_almost (solve : ℝ → PMF α)
    (hsolve : ∀ r, 0 < r → Almost (solve r) (QuadraticGood Feasible base p ε r) δ)
    (h : ScaleBounds Feasible base p lower upper)
    (hn : ∀ z, Feasible z → ∀ i, 0 ≤ base z i)
    (hp : 1 ≤ p) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    Almost (search base p solve lower upper) (Relative Feasible base p ε)
      ((calls p lower upper : ℝ≥0∞)*δ) :=
  power_search_almost solve
    (fun r hr => (hsolve r hr).monoOn fun _ _ hq => hq.power he)
    h hn hp he he'

end BlockFlow.Applications.Scaling.SmoothClip
