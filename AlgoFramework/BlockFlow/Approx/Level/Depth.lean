import BlockFlow.Approx.Level.Params

/-!
# L10: depth limit and zero-volume termination

LRW §5.4, Claim 5.13. Use one common upper bound for a cell at depth j.
Every 12T recursive steps halve the bound, so at the depth limit no
vertex of an active cell can have positive degree. This also handles
parents with isolated vertices and empty cells.
-/

namespace BlockFlow.Approx.Level.Params

open BlockFlow.Gen BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ} (p : Params G c)

/-- Permitted mass at recursion depth j. -/
noncomputable def budget (j : ℕ) : ℝ := (1 - p.loss) ^ j * p.M

-- Sketch: Take the uniform vertex-degree estimate with exponent zero.
theorem budget_root : (p.game univ).volume univ ≤ p.budget 0 := by
  simpa [budget] using p.volume_le univ

-- Sketch: Each child loses at least the indicated fraction of the volume.
theorem budget_next {u v : ℝ} {j : ℕ} (h : u ≤ p.budget j)
    (hstep : v ≤ (1 - p.loss) * u) : v ≤ p.budget (j + 1) := by
  have he : p.budget (j + 1) = (1 - p.loss) * p.budget j := by
    unfold budget
    rw [pow_succ']
    ring
  rw [he]
  exact hstep.trans (mul_le_mul_of_nonneg_left h (by linarith [p.loss_le]))

-- Sketch: Use a batch of 12T steps and the dyadic rounding lemma.
theorem budget_depth : p.budget p.depth ≤ 1 / 2 := by
  have ht : 0 < (p.T : ℝ) := by linarith [p.rounds_real]
  have hM : 0 ≤ p.M := mul_nonneg (by positivity) p.W_nonneg
  have hb : 1 ≤ ((12 * p.T : ℕ) : ℝ) * p.loss := by
    unfold loss
    push_cast
    field_simp
    exact le_rfl
  exact (mul_le_mul_of_nonneg_right
    (geometric_halvings p.loss_pos (by linarith [p.loss_le]) _ _ _
      hb (le_refl p.depth)) hM).trans (halvingsFor_spec (by norm_num))

-- Sketch: Outside A the weight is zero by definition. Inside A a positive
-- term alone would exceed the entire volume bound.
theorem terminal_weight {A : Finset (Fin n)} (h : (p.game A).volume A ≤ p.budget p.depth)
    (v : Fin n) : dW G c p.top A v = 0 := by
  let C := p.game A
  change C.weight v = 0
  by_cases hv : v ∈ A
  · by_contra hn
    have h1 := C.degree_gap v (lt_of_le_of_ne (C.weight_nonneg v) (Ne.symm hn))
    have h2 : C.weight v ≤ C.volume A :=
      single_le_sum (f := C.weight) (fun u _ => C.weight_nonneg u) hv
    exact absurd (h1.trans (h2.trans (h.trans p.budget_depth))) (by norm_num)
  · exact C.weight_outside hv

end BlockFlow.Approx.Level.Params
