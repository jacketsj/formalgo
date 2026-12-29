import BlockFlow.Ipm.Nonlinear.Exit.Gradient
import BlockFlow.Ipm.Nonlinear.Exit.Pairing

/-! # Direct certificate bound from a lifted iterate

The worst box competitor may be far from the current point. Only
the residual and the gradient error pay this ratio. The logarithmic
barrier pays only for the movement of the candidate.
-/
namespace BlockFlow.Ipm.Nonlinear.Exit

open Gen.Curvature Finset Loop Driver CenterGap Certificate Start

variable {I : BlockInstance}

variable {s : IpmState I} {L η D : ℝ} {f : Fin I.m → ℝ}

-- Sketch: Pair an arbitrary vector with a displacement bounded by D
-- in each relative coordinate and sum the resulting scalar inequalities.
theorem pair_le {ι : Type*} [Fintype ι] (a x y : ι → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, |y i| ≤ D * x i) :
    ∑ i, a i * y i ≤ D * ∑ i, |x i * a i| := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (hx i)]
  calc
    _ ≤ |a i| * (D * x i) := mul_le_mul_of_nonneg_left (hy i) (abs_nonneg _)
    _ = _ := by ring

-- Sketch: Drop the nonnegative comparison point in the barrier part.
theorem force_bound (hx : I.Pos s.X)
    (hf : ∀ i, |liftStart I f i - s.X i| ≤ η * s.X i)
    {v : Fin I.m → ℝ} (hv : ∀ i, 0 ≤ liftStart I v i)
    (hd : ∀ i, |liftStart I f i - liftStart I v i| ≤ D * s.X i) :
    ∑ i, force I s i * (liftStart I f i - liftStart I v i) ≤
      (1 + η) * I.nu + D * I.weightedResidual (costGrad I.totalCost) s.st s.X s.y := by
  unfold force
  simp_rw [add_mul (I.mult _ / _)]
  rw [sum_add_distrib]
  refine add_le_add ?_ (pair_le (I.residual (costGrad I.totalCost) s.st s.X s.y)
    s.X (fun i => liftStart I f i - liftStart I v i) hx hd)
  rw [← I.sum_mult, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have he : liftStart I f i - liftStart I v i ≤ (1 + η) * s.X i := by
    linarith only [(abs_le.mp (hf i)).2, hv i]
  apply (mul_le_mul_of_nonneg_left he (div_nonneg (I.mult_pos i).le (hx i).le)).trans
  exact le_of_eq (by field_simp [(hx i).ne'])

-- Sketch: Use the residual identity for the worst competitor. Relative
-- closeness of the lift gives the gradient estimate on its load coordinates.
theorem direct_gap (hc : CurvatureBound L I.totalCost)
    (ht : 0 < s.st.tau) (hzero : ∀ i, s.st.c i = 0) (hx : I.Pos s.X)
    (hη : 0 ≤ η) (hsmall : 24 * L * η ≤ 1) (hD : 0 ≤ D)
    (hf : I.StrictlyFeasible f)
    (hclose : ∀ i, |liftStart I f i - s.X i| ≤ η * s.X i)
    (hbox : ∀ v, InBounds I v → ∀ i, 0 ≤ liftStart I v i ∧ liftStart I v i ≤ D * s.X i) :
    s.st.tau * (I.objective f - I.lowerBound f (vertexPrices I s.y s.st.tau)) ≤
      (1 + η) * I.nu + D * I.weightedResidual (costGrad I.totalCost) s.st s.X s.y +
      s.st.tau * (D * (576 * L ^ 2 * η * I.totalCost (I.loadOf s.X))) := by
  obtain ⟨v,hv,he⟩ := gap_identity s ht hzero f
  have hd (i : I.Coord) : |liftStart I f i - liftStart I v i| ≤ D * s.X i := by
    obtain ⟨a,b⟩ := hbox v hv i
    obtain ⟨c,d⟩ := hbox f hf.feasible.1 i
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [he]
  refine add_le_add (force_bound hx hclose (fun i => (hbox v hv i).1) hd)
    (mul_le_mul_of_nonneg_left ?_ ht.le)
  have hz : I.loadOf s.X ∈ posOrthant := fun j => hx (.inr (.inr j))
  have hg := relative_gradient hc hz hf.positive hη hsmall
    (fun j => hclose (.inr (.inr j)))
  exact (pair_le (fun j => costGrad I.totalCost (I.load f) j -
    costGrad I.totalCost (I.loadOf s.X) j) (I.loadOf s.X) (fun j => I.load f j - I.load v j)
      hz (fun j => hd (.inr (.inr j)))).trans (mul_le_mul_of_nonneg_left hg hD)

end BlockFlow.Ipm.Nonlinear.Exit
