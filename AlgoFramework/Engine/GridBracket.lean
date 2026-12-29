import Mathlib.Tactic
import Mathlib.Logic.Function.Iterate

/-! Bisection on natural grid indices with a Boolean acceptance test.
The midpoint is rounded down; the upper endpoint stays accepted and
the lower endpoint stays rejected. No monotonicity of the test is
needed for these endpoint invariants. -/

namespace Engine.GridBracket

abbrev Interval := Nat × Nat

/-- Avoid the potentially overflowing sum of the two endpoints. -/
def mid (s : Interval) : Nat := s.1 + (s.2 - s.1) / 2

def step (accept : Nat → Bool) (s : Interval) : Interval :=
  let m := mid s
  if accept m then (s.1, m) else (m, s.2)

def iterate (accept : Nat → Bool) (n lo hi : Nat) : Interval :=
  (step accept)^[n] (lo, hi)

def width (s : Interval) : Nat := s.2 - s.1

theorem mid_mem (s : Interval) (h : s.1 ≤ s.2) : s.1 ≤ mid s ∧ mid s ≤ s.2 := by
  unfold mid
  omega

theorem step_mem (accept : Nat → Bool) (s : Interval) (h : s.1 ≤ s.2) :
    s.1 ≤ (step accept s).1 ∧ (step accept s).1 ≤ (step accept s).2 ∧
      (step accept s).2 ≤ s.2 := by
  have hm := mid_mem s h
  dsimp only [step]
  split <;> omega

/-- Bisection never changes an endpoint outside its original interval. -/
theorem iterate_mem (accept : Nat → Bool) (n lo hi : Nat) (h : lo ≤ hi) :
    lo ≤ (iterate accept n lo hi).1 ∧
      (iterate accept n lo hi).1 ≤ (iterate accept n lo hi).2 ∧
      (iterate accept n lo hi).2 ≤ hi := by
  induction n with
  | zero => exact ⟨le_rfl, h, le_rfl⟩
  | succ n ih =>
    have hs := step_mem accept (iterate accept n lo hi) ih.2.1
    have he : iterate accept (n + 1) lo hi = step accept (iterate accept n lo hi) := by
      simp [iterate, Function.iterate_succ_apply']
    rw [he]
    exact ⟨ih.1.trans hs.1, hs.2.1, hs.2.2.trans ih.2.2⟩

/-- The accepted/rejected endpoint facts survive even inconsistent
approximate comparisons elsewhere in the interval. -/
theorem iterate_endpoints (accept : Nat → Bool) (n lo hi : Nat)
    (hl : accept lo = false) (hu : accept hi = true) :
    accept (iterate accept n lo hi).1 = false ∧ accept (iterate accept n lo hi).2 = true := by
  induction n with
  | zero => exact ⟨hl, hu⟩
  | succ n ih =>
    have he : iterate accept (n + 1) lo hi = step accept (iterate accept n lo hi) := by
      simp [iterate, Function.iterate_succ_apply']
    rw [he]
    dsimp only [step]
    by_cases h : accept (mid (iterate accept n lo hi)) = true
    · simp [h, ih.1]
    · have hf : accept (mid (iterate accept n lo hi)) = false := Bool.eq_false_iff.mpr h
      simp [hf, ih.2]

/-- Each integer halving loses at most one half of a grid index compared
to exact field bisection. -/
theorem step_width (accept : Nat → Bool) (s : Interval) (h : s.1 ≤ s.2) :
    2 * width (step accept s) ≤ width s + 1 := by
  dsimp only [width, step, mid]
  split <;> omega

/-- The remaining grid-index width after n halvings is at most the
usual exact bisection width plus one index. -/
theorem iterate_width (accept : Nat → Bool) (n lo hi : Nat) (h : lo ≤ hi) :
    (width (iterate accept n lo hi) : ℝ) ≤ ((hi - lo : Nat) : ℝ) / 2 ^ n + 1 := by
  induction n with
  | zero =>
    change ((hi - lo : Nat) : ℝ) ≤ ((hi - lo : Nat) : ℝ) / 2 ^ 0 + 1
    norm_num
  | succ n ih =>
    have hm := iterate_mem accept n lo hi h
    have hs := step_width accept (iterate accept n lo hi) hm.2.1
    have hs' : 2 * (width (step accept (iterate accept n lo hi)) : ℝ) ≤
        (width (iterate accept n lo hi) : ℝ) + 1 := by exact_mod_cast hs
    have he : iterate accept (n + 1) lo hi = step accept (iterate accept n lo hi) := by
      simp [iterate, Function.iterate_succ_apply']
    rw [he, pow_succ]
    have hpow : ((hi - lo : Nat) : ℝ) / ((2 : ℝ)^n * 2) =
        (((hi - lo : Nat) : ℝ) / 2 ^ n) / 2 := by ring
    rw [hpow]
    linarith

/-- An accepted zero yields the exact zero result. Otherwise keep the
accepted upper endpoint of a bounded integer bisection from zero. -/
def search (accept : Nat → Bool) (hi n : Nat) : Nat :=
  if accept 0 then 0 else (iterate accept n 0 hi).2

theorem search_le (accept : Nat → Bool) (hi n : Nat) : search accept hi n ≤ hi := by
  unfold search
  split
  · omega
  · exact (iterate_mem accept n 0 hi (Nat.zero_le _)).2.2

theorem search_accepted (accept : Nat → Bool) (hi n : Nat) (hhi : accept hi = true) :
    accept (search accept hi n) = true := by
  unfold search
  by_cases h : accept 0 = true
  · simp [h]
  · have hf : accept 0 = false := Bool.eq_false_iff.mpr h
    simp [hf, (iterate_endpoints accept n 0 hi hf hhi).2]

end Engine.GridBracket
