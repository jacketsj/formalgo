import BlockFlow.Ipm.StageChange

/-! # Exact-center jumps for nonlinear costs

The stage-change identities hold for an arbitrary cost gradient.
Their bounds use only positivity and the stated linear-term
budget, so they are the jump inputs to nonlinear precision transfer.
-/
namespace BlockFlow.Ipm.Nonlinear

open BlockFlow Finset

variable {I : BlockInstance}

-- Sketch: Keep the exact identity and discard the nonnegative old
-- center contribution. The new linear budget enters with factor 1/2.
theorem jump_halve_c (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage)
    (hc : ∀ i, 0 ≤ st.c i) {U V : I.Coord → ℝ} {y yV : I.Row → ℝ}
    (hU : I.OnSlice U) (hUpos : I.Pos U) (hV : I.OnSlice V)
    (hres : ∀ i, I.residual gC st U y i = 0)
    (hresV : ∀ i, I.residual gC ⟨st.tau, fun i => st.c i / 2⟩ V yV i = 0)
    {M : ℝ} (hcV : ∑ i, st.c i * V i ≤ M) :
    I.Jmeas gC ⟨st.tau, fun i => st.c i / 2⟩ V U ≤ M / 2 := by
  rw [(StageChange.halve_c gC st hc hU hUpos hV (y := y) (yV := yV) hres hresV).2]
  calc
    _ ≤ ∑ i, (st.c i * V i) / 2 := by
      apply sum_le_sum
      intro i _
      have hh := mul_nonneg (hc i) (hUpos i).le
      linarith only [hh]
    _ = (∑ i, st.c i * V i) / 2 := (sum_div _ _ _).symm
    _ ≤ _ := by linarith

-- Sketch: After dropping c the old center contribution is again
-- nonnegative. The entire remaining linear budget bounds the jump.
theorem jump_drop_c (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage)
    (hc : ∀ i, 0 ≤ st.c i) {U V : I.Coord → ℝ} {y yV : I.Row → ℝ}
    (hU : I.OnSlice U) (hUpos : I.Pos U) (hV : I.OnSlice V)
    (hres : ∀ i, I.residual gC st U y i = 0)
    (hresV : ∀ i, I.residual gC ⟨st.tau, fun _ => 0⟩ V yV i = 0)
    {M : ℝ} (hcV : ∑ i, st.c i * V i ≤ M) :
    I.Jmeas gC ⟨st.tau, fun _ => 0⟩ V U ≤ M := by
  rw [(StageChange.drop_c gC st hc hU hUpos hV (y := y) (yV := yV) hres hresV).2]
  refine (sum_le_sum (fun i _ => ?_)).trans hcV
  have hh := mul_nonneg (hc i) (hUpos i).le
  linarith only [hh]

-- Sketch: Every reciprocal-ratio contribution in the exact jump
-- is bounded by its positive multiplicity, which sums to ν.
theorem jump_double_tau (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage)
    (hc : ∀ i, st.c i = 0) {U V : I.Coord → ℝ} {y yV : I.Row → ℝ}
    (hU : I.OnSlice U) (hUpos : I.Pos U) (hV : I.OnSlice V) (hVpos : I.Pos V)
    (hres : ∀ i, I.residual gC st U y i = 0)
    (hresV : ∀ i, I.residual gC ⟨2 * st.tau, fun _ => 0⟩ V yV i = 0) :
    I.Jmeas gC ⟨2 * st.tau, fun _ => 0⟩ V U ≤ I.nu := by
  rw [(StageChange.double_tau gC st hc hU hUpos hV (y := y) (yV := yV) hres hresV).2.1,
    ← I.sum_mult]
  apply sum_le_sum
  intro i _
  have hh := mul_nonneg (I.mult_pos i).le (div_pos (hVpos i) (hUpos i)).le
  linarith only [hh]

end BlockFlow.Ipm.Nonlinear
