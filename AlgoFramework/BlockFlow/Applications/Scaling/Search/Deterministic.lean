import BlockFlow.Applications.Scaling.Search.Invariant

/-! # Deterministic specialization

The same cached controller can run in the identity monad. With
a fixed oracle its numerical interval is also precisely the
standard bisection interval, even for a nonmonotone predicate.
-/
namespace BlockFlow.Applications.Scaling.Search

variable {α ι : Type} [Fintype ι]
variable {Feasible : α → Prop} {base : α → ι → ℝ} {p : ℕ}
  {ε lower upper : ℝ}

noncomputable def deterministic (base : α → ι → ℝ) (p : ℕ)
    (solve : ℝ → α) (lower upper : ℝ) : α :=
  Id.run (search (M := Id) base p solve lower upper)

theorem record_interval (solve : ℝ → α) (s : Bracket α) :
    let t := s.record base p (solve s.mid)
    (t.a,t.b) = Gen.Bisection.bisectStep
      (fun r => 1 / 2 < trial p r (base (solve r))) (s.a,s.b) := by
  simp only [Bracket.record, Gen.Bisection.bisectStep, Bracket.mid]
  split_ifs with h₁ h₂ h₂
  · exact False.elim (not_lt_of_ge h₁ h₂)
  · rfl
  · rfl
  · exact False.elim (h₁ (le_of_not_gt h₂))

theorem loop_interval (solve : ℝ → α) (n : ℕ) (s : Bracket α) :
    let t := Id.run (loop (M := Id) base p solve n s)
    (t.a,t.b) = Gen.Bisection.bisectInterval s.a s.b
      (fun r => 1 / 2 < trial p r (base (solve r))) n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change (let t := Id.run (loop (M := Id) base p solve n (s.record base p (solve s.mid)))
            ; (t.a,t.b)) = _
    rw [Gen.Bisection.bisectInterval,Function.iterate_succ_apply,← record_interval solve s]
    exact ih (s.record base p (solve s.mid))

theorem loop_id_valid (solve : ℝ → α)
    (hsolve : ∀ r, 0 < r → Good Feasible base p ε r (solve r))
    {l w : ℝ} (hl : 0 < l) (n : ℕ) {s : Bracket α}
    (hs : Valid Feasible base p ε l w s) :
    Valid Feasible base p ε l (w / (2 : ℝ)^n)
      (Id.run (loop (M := Id) base p solve n s)) := by
  induction n generalizing w s with
  | zero => simpa [loop] using hs
  | succ n ih =>
    have hm := hl.trans_le (hs.lower.trans (s.mid_mem hs.order).1)
    have ht := ih (hs.record (hsolve s.mid hm))
    change Valid Feasible base p ε l (w / (2 : ℝ)^(n+1))
      (Id.run (loop (M := Id) base p solve n (s.record base p (solve s.mid))))
    simpa only [pow_succ,div_div,mul_comm (2 : ℝ)] using ht

theorem deterministic_correct (solve : ℝ → α)
    (hsolve : ∀ r, 0 < r → Good Feasible base p ε r (solve r))
    (h : ScaleBounds Feasible base p lower upper)
    (hn : ∀ z, Feasible z → ∀ i, 0 ≤ base z i)
    (hp : 1 ≤ p) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    Relative Feasible base p ε (deterministic base p solve lower upper) := by
  have hl : 0 < lower / 2 := by linarith [h.lower_pos]
  have hu : 0 < 4 * upper := by linarith [h.lower_pos,h.order]
  have hi := initial_valid h hn hp he he' (hsolve _ hl) (hsolve _ hu)
  exact (loop_id_valid solve hsolve hl (steps p lower upper) hi).relative
    hn h.lower_pos hp he he' (width_bound hp h.lower_pos h.order)

end BlockFlow.Applications.Scaling.Search
