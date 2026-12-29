import BlockFlow.Ipm.Nonlinear.Transfer

/-! # Transferring an approximate point to a new stage

The exact-center jump controls the ratio of new to old center.
Combined with the old relative precision, it controls both
displacements in the two cost-error pairings. No feasibility of
the approximate point is required.
-/
namespace BlockFlow.Ipm.Nonlinear

open BlockFlow Finset

variable {I : BlockInstance}

-- Sketch: Every nonnegative barrier summand is at most the total;
-- multiplicities are at least one. The reciprocal is at most j+2.
theorem reciprocal_bound {U V : I.Coord → ℝ} (hU : I.Pos U) (hV : I.Pos V)
    {M : ℝ} (hB : Progress.barrierPart I V U ≤ M) (i : I.Coord) : V i / U i ≤ M + 2 := by
  have hp := div_pos (hU i) (hV i)
  have hj := Gen.Barrier.j_nonneg hp
  have hs : I.mult i * Gen.Barrier.j (U i / V i) ≤ Progress.barrierPart I V U := by
    unfold Progress.barrierPart
    exact single_le_sum (fun k _ => mul_nonneg (I.mult_pos k).le
      (Gen.Barrier.j_nonneg (div_pos (hU k) (hV k)))) (mem_univ i)
  have hm := mul_le_mul_of_nonneg_right (Start.mult_ge_one I i) hj
  have hb : Gen.Barrier.j (U i / V i) ≤ M := (by simpa using hm : _ ≤ _).trans (hs.trans hB)
  unfold Gen.Barrier.j at hb
  rw [inv_div] at hb
  linarith

-- Sketch: Multiply the two-sided relative ratio bound by U_i.
theorem displacement_bound {U X : I.Coord → ℝ} (hU : I.Pos U) {δ : ℝ}
    (hclose : ∀ i, |X i / U i - 1| ≤ δ) (i : I.Coord) :
    |X i - U i| ≤ δ * U i := by
  have h := abs_le.mp (hclose i)
  have h1 : 1 - δ ≤ X i / U i := by linarith
  have h2 : X i / U i ≤ 1 + δ := by linarith
  have hl := (le_div_iff₀ (hU i)).mp h1
  have hh := (div_le_iff₀ (hU i)).mp h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

-- Sketch: The new exact center is at most (M+2)U and the
-- approximate point at most (1+δ)U. Both are positive.
theorem displacement_jump {U V X : I.Coord → ℝ} (hU : I.Pos U) (hV : I.Pos V)
    {δ M : ℝ} (hδ : δ ≤ 1) (hB : Progress.barrierPart I V U ≤ M)
    (hclose : ∀ i, |X i / U i - 1| ≤ δ) (i : I.Coord) :
    |X i - V i| ≤ (M + 4) * U i := by
  have hr := reciprocal_bound hU hV hB i
  have hvl := (div_le_iff₀ (hU i)).mp hr
  have hx := abs_le.mp (displacement_bound hU hclose i)
  have hδu := mul_le_mul_of_nonneg_right hδ (hU i).le
  exact abs_le.mpr ⟨by linarith [hV i], by linarith [hV i]⟩

-- Sketch: Nonnegative symmetrized cost terms imply that the old
-- and jump barriers satisfy their respective J bounds. Transfer
-- the barrier and add the two weighted cost errors. The exact jump
-- is multiplied by the larger factor, including its nonnegative cost.
theorem stage_transfer (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st st' : I.Stage)
    {U V X : I.Coord → ℝ} (hU : I.Pos U) (hV : I.Pos V) (hX : I.Pos X)
    (hτ : 0 ≤ st.tau) (hτ' : 0 ≤ st'.tau)
    (hcu : 0 ≤ symCost gC U X) (hcv : 0 ≤ symCost gC V U)
    {ξ M : ℝ} (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 20)
    (hJ : I.Jmeas gC st U X ≤ ξ ^ 2) (hjump : I.Jmeas gC st' V U ≤ M) :
    I.Jmeas gC st' V X ≤ (1 + 8 * ξ) * M + 16 * ξ * I.nu +
      st'.tau * ((M + 4) * gradError gC U X + 2 * ξ * gradError gC U V) := by
  rw [J_eq gC st hU hX] at hJ
  rw [J_eq gC st' hV hU] at hjump
  have hbu : Progress.barrierPart I U X ≤ ξ ^ 2 := by
    linarith [mul_nonneg hτ hcu]
  have hbv : Progress.barrierPart I V U ≤ M := by
    linarith [mul_nonneg hτ' hcv]
  have hc := ratio_close st hU hX hξ0 (by linarith) hbu
  have hb := barrier_transfer st' hU hV hX (δ := 2 * ξ) (by linarith) (by linarith) hc
  have hd := cost_transfer gC hU (δ := 2 * ξ) (H := M + 4)
    (fun j => displacement_bound hU hc (.inr (.inr j)))
    (fun j => displacement_jump hU hV (by linarith) hbv hc (.inr (.inr j)))
  rw [J_eq gC st' hV hX]
  have hcost := mul_le_mul_of_nonneg_left hd hτ'
  have hjump' := mul_le_mul_of_nonneg_left hjump (show 0 ≤ 1 + 8 * ξ by linarith)
  have hn := mul_nonneg (show 0 ≤ 8 * ξ by linarith) (mul_nonneg hτ' hcv)
  nlinarith only [hb, hcost, hjump', hn]

end BlockFlow.Ipm.Nonlinear
