import BlockFlow.Applications.Problem
import BlockFlow.Applications.Power.Basic
import BlockFlow.Ipm.Center

/-! # Sums of powers of overlapping load totals

Inside a block, each row of a nonnegative matrix defines one weighted
total. Rows may overlap, so a group can contribute to several powers
without duplicating any flow variable. The support condition prevents
a row from reading a load outside its block.
-/
namespace BlockFlow.Applications

variable {n m J K r : ℕ}

/-- A block-local matrix with r rows per block. Zero rows are allowed. -/
structure Weights (P : Partition m J K) (r : ℕ) where
  row : Fin K → Fin r → Fin J → ℝ
  nonneg : ∀ B i j, 0 ≤ row B i j
  support : ∀ B i j, P.block j ≠ B → row B i j = 0

variable {P : Partition m J K} (W : Weights P r) (N : Network n m) (p : ℕ)

/-- The application objective, directly in terms of the edge flows. -/
noncomputable def Weights.energy (f : Fin m → ℝ) : ℝ :=
  ∑ B, ∑ i, (∑ j, W.row B i j * P.load N f j) ^ p

-- Sketch: Off the block the coefficient vanishes. On it the two inputs agree.
theorem Weights.local_cost (B : Fin K) (i : Fin r) (x y : Fin J → ℝ)
    (he : ∀ j, P.block j = B → x j = y j) :
    Power.cost (W.row B i) p x = Power.cost (W.row B i) p y := by
  unfold Power.cost
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : P.block j = B
  · rw [he j h]
  · rw [W.support B i j h, zero_mul, zero_mul]

-- Sketch: Add the closed-orthant convexity and continuity facts row by row.
noncomputable def Weights.problem : BlockInstance :=
  P.problem N (fun B x => ∑ i, Power.cost (W.row B i) p x)
    (fun B x y he => Finset.sum_congr rfl fun i _ => W.local_cost p B i x y he)
    (fun B _ hx => Finset.sum_nonneg fun i _ => Power.nonneg _ p (W.nonneg B i) hx)
    (fun B => Ipm.Center.convexOn_finset_sum_fun Finset.univ
      (Ipm.Center.convex_nonneg J) (fun i => Power.cost (W.row B i) p)
      (fun i _ => Power.convex _ p (W.nonneg B i)))
    (fun B =>
      (continuous_finsetSum _ (fun i _ => Power.continuous_cost (W.row B i) p)).continuousOn)

theorem Weights.objective (f : Fin m → ℝ) :
    (W.problem N p).objective f = W.energy N p f := rfl

theorem Weights.feasible (f : Fin m → ℝ) :
    (W.problem N p).Feasible f ↔ N.Feasible f := Iff.rfl

theorem Weights.interior (f : Fin m → ℝ) :
    (W.problem N p).StrictlyFeasible f ↔ N.Interior f := Iff.rfl

end BlockFlow.Applications
