import BlockFlow.Impl.Stage.Seed

/-!
# Exact semantics of half-integral initialization

Given doubled numerators, the initial penalties are reciprocal
coordinates and the objective scale is computed from the same
doubled total. Neither identity requires a sign assumption.
-/

namespace BlockFlow.Impl.Stage

open Engine BlockFlow.Spec

variable {V : Type} [Inhabited V] {n m J : ℕ}

-- Sketch: A numerator of 2f leaves 2(U-f) in the slack. Divide
-- both by two, and use the reversed ratios for their reciprocals.
theorem entry_eval (u x : ℤ) (f : ℝ) (hx : (x : ℝ) = 2 * f) :
    evalExact (entry (2 : ℝ) u x) =
      ⟨f, u - f, 1 / f, 1 / (u - f)⟩ := by
  simp only [entry, evalExact_bind, evalExact_ask, evalExact_pure, evalOp]
  push_cast
  rw [hx, ← mul_sub]
  have h (q : ℝ) : 2 / (2 * q) = 1 / q := by
    rw [← mul_div_mul_left 1 q (by norm_num : (2 : ℝ) ≠ 0), mul_one]
  rw [h, h]
  congr 1 <;> ring

/-- The first stage of a decision problem with unit group sizes. -/
noncomputable def startView (n : ℕ) (u f : Fin m → ℝ) (cost : ℝ) : Frame ℝ n m m :=
  ⟨⟨fun e => 1 / f e, fun e => 1 / (u e - f e), fun e => 1 / f e,
    1 / (10 * (1 + cost))⟩,
    f, fun e => u e - f e, f, fun _ => 0, fun _ => 0, fun _ => 0⟩

-- Sketch: Read the exact entry at each gathered index. Factoring
-- two from the integer objective gives the required scale.
theorem seed_eval (n : ℕ) (u x : Vector ℤ m) (c : ℤ) (f : Fin m → ℝ) (cost : ℝ)
    (hx : ∀ i : Fin m, (x[i.val] : ℝ) = 2 * f i) (hc : (c : ℝ) = 2 * cost) :
    evalExact (seed (V := ℝ) n u x c) =
      startView n (fun i => (u[i.val] : ℝ)) f cost := by
  have he (i : Fin m) := entry_eval u[i.val] x[i.val] (f i) (hx i)
  simp only [seed, evalExact_bind, evalExact_pure, evalExact_ask, evalOp, eval_gather]
  push_cast
  rw [hc, show 5 * (2 + 2 * cost) = 10 * (1 + cost) by ring]
  simp only [he, startView]

end BlockFlow.Impl.Stage
