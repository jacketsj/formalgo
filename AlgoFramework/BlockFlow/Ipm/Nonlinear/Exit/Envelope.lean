import BlockFlow.Ipm.Nonlinear.Exit.Balance
import BlockFlow.Ipm.Nonlinear.Exit.Gap

/-! # Uniform bounds for the nonlinear exit

B denotes the dyadic enlargement of the input scale. Lifted box points
have coordinates at most B³. At a scheduled iterate these are within a
factor 2 B²¹ of the corresponding coordinates, using the center margin.
-/
namespace BlockFlow.Ipm.Nonlinear.Exit

open Gen.Curvature Finset Loop Driver CenterGap Certificate Start

variable {I : BlockInstance}

variable {f₀ : Fin I.m → ℝ} {L ε δ B ξ : ℝ}

-- Sketch: Every term of a load is at most B² and there are at most B edges.
theorem box_upper (h : DataBounds I f₀ L ε δ B) (v : Fin I.m → ℝ)
    (hv : InBounds I v) (i : I.Coord) : 0 ≤ liftStart I v i ∧ liftStart I v i ≤ B ^ 3 := by
  have hb := h.two_le
  have hb' : B ≤ B ^ 3 := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ B) (by decide : 1 ≤ 3)
  have flow (e) : 0 ≤ v e - I.lower e ∧ v e - I.lower e ≤ B :=
    ⟨sub_nonneg.mpr (hv e).1, (sub_le_sub (hv e).2 le_rfl).trans (h.cap_le e)⟩
  rcases i with e | e | j
  · exact ⟨(flow e).1, (flow e).2.trans hb'⟩
  · change 0 ≤ I.upper e - v e ∧ I.upper e - v e ≤ B ^ 3
    have he := h.cap_le e
    unfold BlockInstance.cap at he
    constructor <;> linarith [(hv e).1, (hv e).2]
  · refine ⟨I.load_nonneg (fun e => (hv e).1) j, ?_⟩
    change I.load v j ≤ B ^ 3
    unfold BlockInstance.load
    have hB : 0 ≤ B := by linarith
    calc
      _ ≤ ∑ _e : Fin I.m, B ^ 2 := by
        rw [sum_filter]
        refine sum_le_sum fun e _ => ?_
        split
        · rw [sq]
          exact mul_le_mul (h.coeff_le e) (flow e).2 (flow e).1 hB
        · positivity
      _ = I.m * B ^ 2 := by simp
      _ ≤ B * B ^ 2 := mul_le_mul_of_nonneg_right h.edges_le (sq_nonneg _)
      _ = B ^ 3 := by ring

-- Sketch: Relative closeness gives U ≤ 2 X, so the same box bound
-- can be compared to X without inverting an approximate coordinate.
theorem box_ratio (h : DataBounds I f₀ L ε δ B) {U X : I.Coord → ℝ}
    (hx : I.Pos X) (hu : ∀ i, 1 / B ^ 18 ≤ U i) (hξ : ξ ≤ 1 / 10)
    (hclose : ∀ i, |X i - U i| ≤ 3 * ξ * X i ∧ |X i - U i| ≤ 3 * ξ * U i)
    (v : Fin I.m → ℝ) (hv : InBounds I v) (i : I.Coord) :
    0 ≤ liftStart I v i ∧ liftStart I v i ≤ 2 * B ^ 21 * X i := by
  have hb : 0 < B := by linarith [h.two_le]
  have hd : U i ≤ 2 * X i := by nlinarith [hx i, (abs_le.mp (hclose i).1).1]
  have he := (div_le_iff₀ (by positivity : 0 < B ^ 18)).mp ((hu i).trans hd)
  obtain ⟨a,b⟩ := box_upper h v hv i
  have hn := mul_le_mul_of_nonneg_left he (show 0 ≤ B ^ 3 by positivity)
  exact ⟨a, b.trans (by linarith only [hn])⟩

-- Sketch: Use the IPM invariant and Γ ≤ ξ² to remove the square root.
theorem residual_bound {s : IpmState I} (hinv : IpmInv I (costGrad I.totalCost) ε s)
    (hm : 1 ≤ (I.m : ℝ)) (hξ : 0 ≤ ξ) (hΓ : s.Γ ≤ ξ ^ 2) :
    I.weightedResidual (costGrad I.totalCost) s.st s.X s.y ≤ 2 * I.m * ξ := by
  apply hinv.2.2.2.2.1.trans
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩) (by norm_num)
  rw [mul_pow]
  exact mul_le_mul (by nlinarith) hΓ hinv.2.2.1.le (sq_nonneg _)

end BlockFlow.Ipm.Nonlinear.Exit
