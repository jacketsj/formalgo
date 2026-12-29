import BlockFlow.Core.System

/-!
# Changing the stage at an exact center (paper §6 "Changing stage"), task P10c

`U` is an exact center of stage `st` (on the slice, positive, residual zero with prices `y`),
and `V` an exact center of the new stage (residual zero with some prices). The price terms
cancel because `U` and `V` lie on the slice, so these are identities, valid for any cost
gradient parameter `gC`:
* halving `c`: keep `U, y`; residual `= Σ c_i U_i / 2`, `J(U) = Σ (c_i/2)(V_i − U_i)`;
* dropping `c` (`c' = 0`): residual `= Σ c_i U_i`, `J(U) = Σ c_i (V_i − U_i)`;
* doubling `τ` with `c = 0`: prices `2y`; residual `= ν`, `J(U) = Σ k_i (1 − V_i/U_i)`, and
  `G(U)` doubles.

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Ipm.StageChange

open BlockFlow Finset

variable {I : BlockInstance}

/-- Two points on the slice: `⟨Aᵀ w, U − V⟩ = 0` for any prices `w` (used by all three). -/
theorem pairing_slice {U V : I.Coord → ℝ} (hU : I.OnSlice U) (hV : I.OnSlice V)
    (w : I.Row → ℝ) : ∑ i, I.AT w i * (U i - V i) = 0 := by
  -- Sketch: `I.pairing_AT` for U and V separately; A U = A V = rhs.
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [I.pairing_AT U w, I.pairing_AT V w]
  have h1 : ∑ r, w r * I.A U r = ∑ r, w r * I.rhs r :=
    Finset.sum_congr rfl fun r _ => by rw [hU r]
  have h2 : ∑ r, w r * I.A V r = ∑ r, w r * I.rhs r :=
    Finset.sum_congr rfl fun r _ => by rw [hV r]
  rw [h1, h2, sub_self]

private lemma AT_two {I : BlockInstance} (y : I.Row → ℝ) :
    I.AT (fun r => 2 * y r) = fun i => 2 * I.AT y i := by
  funext i
  rcases i with e | e | j <;> simp [BlockInstance.AT] <;> ring

private lemma AT_sub {I : BlockInstance} (y z : I.Row → ℝ) :
    I.AT (fun r => y r - z r) = fun i => I.AT y i - I.AT z i := by
  funext i
  rcases i with e | e | j <;> simp [BlockInstance.AT] <;> ring

private lemma gradPsi_halve {I : BlockInstance}
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (tau : ℝ) (c : I.Coord → ℝ) (X : I.Coord → ℝ) :
    I.gradPsi gC ⟨tau, fun i => c i / 2⟩ X
      = fun i => I.gradPsi gC ⟨tau, c⟩ X i - c i / 2 := by
  funext i
  rcases i with e | e | j <;> simp [BlockInstance.gradPsi] <;> ring

private lemma gradPsi_drop {I : BlockInstance}
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (tau : ℝ) (c : I.Coord → ℝ) (X : I.Coord → ℝ) :
    I.gradPsi gC ⟨tau, fun _ => 0⟩ X
      = fun i => I.gradPsi gC ⟨tau, c⟩ X i - c i := by
  funext i
  rcases i with e | e | j <;> simp [BlockInstance.gradPsi] <;> ring

private lemma gradPsi_double {I : BlockInstance}
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage) (hc : ∀ i, st.c i = 0)
    (X : I.Coord → ℝ) :
    I.gradPsi gC ⟨2 * st.tau, fun _ => 0⟩ X
      = fun i => 2 * I.gradPsi gC st X i + I.mult i / X i := by
  funext i
  rcases i with e | e | j <;> simp [BlockInstance.gradPsi, BlockInstance.mult, hc] <;> ring

-- Sketch: gradPsi for ⟨τ, c/2⟩ at U is gradPsi(st) − c/2, so the residual with prices y is −c/2
-- coordinatewise; weighted: Σ |U_i c_i/2| = Σ c_i U_i/2 (c ≥ 0, U > 0). For J: with V's prices yV,
-- gradPsi'(U) − gradPsi'(V) = (AT y − c/2) − AT yV; pair with U − V; `pairing_slice` kills the
-- AT terms; −⟨c/2, U − V⟩ = Σ (c_i/2)(V_i − U_i).
/-- Halving `c` at an exact center. -/
theorem halve_c (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage) (hc : ∀ i, 0 ≤ st.c i)
    {U V : I.Coord → ℝ} {y yV : I.Row → ℝ} (hU : I.OnSlice U) (hUpos : I.Pos U)
    (hV : I.OnSlice V) (hres : ∀ i, I.residual gC st U y i = 0)
    (hresV : ∀ i, I.residual gC ⟨st.tau, fun i => st.c i / 2⟩ V yV i = 0) :
    I.weightedResidual gC ⟨st.tau, fun i => st.c i / 2⟩ U y = ∑ i, st.c i * U i / 2 ∧
      I.Jmeas gC ⟨st.tau, fun i => st.c i / 2⟩ V U = ∑ i, st.c i / 2 * (V i - U i) := by
  have hgradOld : ∀ i, I.gradPsi gC st U i = I.AT y i := by
    intro i
    have h := hres i
    unfold BlockInstance.residual at h
    linarith
  have hgradNewU : ∀ i,
      I.gradPsi gC ⟨st.tau, fun i => st.c i / 2⟩ U i = I.AT y i - st.c i / 2 := by
    intro i
    have h := congrFun (gradPsi_halve gC st.tau st.c U) i
    rw [h, hgradOld i]
  have hgradNewV : ∀ i,
      I.gradPsi gC ⟨st.tau, fun i => st.c i / 2⟩ V i = I.AT yV i := by
    intro i
    have h := hresV i
    unfold BlockInstance.residual at h
    linarith
  have hresNewU : ∀ i,
      I.residual gC ⟨st.tau, fun i => st.c i / 2⟩ U y i = -(st.c i / 2) := by
    intro i
    unfold BlockInstance.residual
    rw [hgradNewU i]
    ring
  constructor
  · unfold BlockInstance.weightedResidual
    apply Finset.sum_congr rfl
    intro i _
    rw [hresNewU i]
    rw [show U i * -(st.c i / 2) = -(U i * st.c i / 2) by ring]
    rw [abs_neg, abs_of_nonneg]
    · ring
    · exact div_nonneg (mul_nonneg (le_of_lt (hUpos i)) (hc i)) (by norm_num)
  · unfold BlockInstance.Jmeas
    have hterm : ∀ i,
        (I.gradPsi gC ⟨st.tau, fun i => st.c i / 2⟩ U i -
            I.gradPsi gC ⟨st.tau, fun i => st.c i / 2⟩ V i) * (U i - V i)
          = I.AT (fun r => y r - yV r) i * (U i - V i)
            - (st.c i / 2) * (U i - V i) := by
      intro i
      rw [hgradNewU i, hgradNewV i]
      have hsub := congrFun (AT_sub (I := I) y yV) i
      rw [hsub]
      ring
    calc
      ∑ i, (I.gradPsi gC ⟨st.tau, fun i => st.c i / 2⟩ U i -
            I.gradPsi gC ⟨st.tau, fun i => st.c i / 2⟩ V i) * (U i - V i)
          = ∑ i, (I.AT (fun r => y r - yV r) i * (U i - V i)
              - (st.c i / 2) * (U i - V i)) :=
            Finset.sum_congr rfl fun i _ => hterm i
      _ = ∑ i, I.AT (fun r => y r - yV r) i * (U i - V i)
            - ∑ i, (st.c i / 2) * (U i - V i) := by rw [Finset.sum_sub_distrib]
      _ = 0 - ∑ i, (st.c i / 2) * (U i - V i) := by
            rw [pairing_slice hU hV (fun r => y r - yV r)]
      _ = ∑ i, st.c i / 2 * (V i - U i) := by
            rw [zero_sub, ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro i _
            ring

-- Sketch: as for `halve_c` with c' = 0 (the new residual is −c).
/-- Dropping `c` at an exact center. -/
theorem drop_c (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage) (hc : ∀ i, 0 ≤ st.c i)
    {U V : I.Coord → ℝ} {y yV : I.Row → ℝ} (hU : I.OnSlice U) (hUpos : I.Pos U)
    (hV : I.OnSlice V) (hres : ∀ i, I.residual gC st U y i = 0)
    (hresV : ∀ i, I.residual gC ⟨st.tau, fun _ => 0⟩ V yV i = 0) :
    I.weightedResidual gC ⟨st.tau, fun _ => 0⟩ U y = ∑ i, st.c i * U i ∧
      I.Jmeas gC ⟨st.tau, fun _ => 0⟩ V U = ∑ i, st.c i * (V i - U i) := by
  have hgradOld : ∀ i, I.gradPsi gC st U i = I.AT y i := by
    intro i
    have h := hres i
    unfold BlockInstance.residual at h
    linarith
  have hgradNewU : ∀ i,
      I.gradPsi gC ⟨st.tau, fun _ => 0⟩ U i = I.AT y i - st.c i := by
    intro i
    have h := congrFun (gradPsi_drop gC st.tau st.c U) i
    rw [h, hgradOld i]
  have hgradNewV : ∀ i,
      I.gradPsi gC ⟨st.tau, fun _ => 0⟩ V i = I.AT yV i := by
    intro i
    have h := hresV i
    unfold BlockInstance.residual at h
    linarith
  have hresNewU : ∀ i,
      I.residual gC ⟨st.tau, fun _ => 0⟩ U y i = -st.c i := by
    intro i
    unfold BlockInstance.residual
    rw [hgradNewU i]
    ring
  constructor
  · unfold BlockInstance.weightedResidual
    apply Finset.sum_congr rfl
    intro i _
    rw [hresNewU i]
    rw [show U i * -st.c i = -(U i * st.c i) by ring]
    rw [abs_neg, abs_of_nonneg]
    · ring
    · exact mul_nonneg (le_of_lt (hUpos i)) (hc i)
  · unfold BlockInstance.Jmeas
    have hterm : ∀ i,
        (I.gradPsi gC ⟨st.tau, fun _ => 0⟩ U i -
            I.gradPsi gC ⟨st.tau, fun _ => 0⟩ V i) * (U i - V i)
          = I.AT (fun r => y r - yV r) i * (U i - V i)
            - st.c i * (U i - V i) := by
      intro i
      rw [hgradNewU i, hgradNewV i]
      have hsub := congrFun (AT_sub (I := I) y yV) i
      rw [hsub]
      ring
    calc
      ∑ i, (I.gradPsi gC ⟨st.tau, fun _ => 0⟩ U i -
            I.gradPsi gC ⟨st.tau, fun _ => 0⟩ V i) * (U i - V i)
          = ∑ i, (I.AT (fun r => y r - yV r) i * (U i - V i)
              - st.c i * (U i - V i)) :=
            Finset.sum_congr rfl fun i _ => hterm i
      _ = ∑ i, I.AT (fun r => y r - yV r) i * (U i - V i)
            - ∑ i, st.c i * (U i - V i) := by rw [Finset.sum_sub_distrib]
      _ = 0 - ∑ i, st.c i * (U i - V i) := by
            rw [pairing_slice hU hV (fun r => y r - yV r)]
      _ = ∑ i, st.c i * (V i - U i) := by
            rw [zero_sub, ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro i _
            ring

-- Sketch: with c = 0, gradPsi(2τ) at U = 2τ gC − k/U on loads and −1/U on flows/slacks, and
-- AT(2y) = 2 AT y = 2 gradPsi(τ)(U) (zero residual). So the new residual is k/U coordinatewise
-- (2τ gC − k/U − 2τ gC + 2k/U), weighted Σ U·k/U = Σ k = ν (`sum_mult`). For J: gradPsi'(U) −
-- gradPsi'(V) = AT(2y) + k/U − AT yV'; `pairing_slice` leaves ⟨k/U, U − V⟩ = Σ k(1 − V/U).
-- Gval with c = 0 is τ C(z): doubling τ doubles it.
/-- Doubling `τ` (with `c = 0`) at an exact center, doubling the prices. -/
theorem double_tau (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage) (hc : ∀ i, st.c i = 0)
    {U V : I.Coord → ℝ} {y yV : I.Row → ℝ} (hU : I.OnSlice U) (hUpos : I.Pos U)
    (hV : I.OnSlice V) (hres : ∀ i, I.residual gC st U y i = 0)
    (hresV : ∀ i, I.residual gC ⟨2 * st.tau, fun _ => 0⟩ V yV i = 0) :
    I.weightedResidual gC ⟨2 * st.tau, fun _ => 0⟩ U (fun r => 2 * y r) = I.nu ∧
      I.Jmeas gC ⟨2 * st.tau, fun _ => 0⟩ V U = ∑ i, I.mult i * (1 - V i / U i) ∧
      I.Gval ⟨2 * st.tau, fun _ => 0⟩ U = 2 * I.Gval st U := by
  have hresOld : ∀ i, I.gradPsi gC st U i = I.AT y i := by
    intro i
    have h := hres i
    unfold BlockInstance.residual at h
    linarith
  have hresDouble : ∀ i,
      I.residual gC ⟨2 * st.tau, fun _ => 0⟩ U (fun r => 2 * y r) i = I.mult i / U i := by
    intro i
    unfold BlockInstance.residual
    have hg := congrFun (gradPsi_double gC st hc U) i
    have hat := congrFun (AT_two (I := I) y) i
    rw [hg, hat, ← hresOld i]
    ring
  have hgradNewU : ∀ i,
      I.gradPsi gC ⟨2 * st.tau, fun _ => 0⟩ U i = I.AT (fun r => 2 * y r) i + I.mult i / U i := by
    intro i
    have h := hresDouble i
    unfold BlockInstance.residual at h
    linarith
  have hgradNewV : ∀ i,
      I.gradPsi gC ⟨2 * st.tau, fun _ => 0⟩ V i = I.AT yV i := by
    intro i
    have h := hresV i
    unfold BlockInstance.residual at h
    linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold BlockInstance.weightedResidual
    trans ∑ i, I.mult i
    · apply Finset.sum_congr rfl
      intro i _
      rw [hresDouble i]
      have hUi : U i ≠ 0 := ne_of_gt (hUpos i)
      rw [show U i * (I.mult i / U i) = I.mult i by field_simp]
      exact abs_of_pos (I.mult_pos i)
    · exact I.sum_mult
  · unfold BlockInstance.Jmeas
    have hterm : ∀ i,
        (I.gradPsi gC ⟨2 * st.tau, fun _ => 0⟩ U i -
            I.gradPsi gC ⟨2 * st.tau, fun _ => 0⟩ V i) * (U i - V i)
          = I.AT (fun r => 2 * y r - yV r) i * (U i - V i)
            + (I.mult i / U i) * (U i - V i) := by
      intro i
      rw [hgradNewU i, hgradNewV i]
      have hsub := congrFun (AT_sub (I := I) (fun r => 2 * y r) yV) i
      rw [hsub]
      ring
    calc
      ∑ i, (I.gradPsi gC ⟨2 * st.tau, fun _ => 0⟩ U i -
            I.gradPsi gC ⟨2 * st.tau, fun _ => 0⟩ V i) * (U i - V i)
          = ∑ i, (I.AT (fun r => 2 * y r - yV r) i * (U i - V i)
              + (I.mult i / U i) * (U i - V i)) :=
            Finset.sum_congr rfl fun i _ => hterm i
      _ = ∑ i, I.AT (fun r => 2 * y r - yV r) i * (U i - V i)
            + ∑ i, (I.mult i / U i) * (U i - V i) := by rw [Finset.sum_add_distrib]
      _ = 0 + ∑ i, (I.mult i / U i) * (U i - V i) := by
            rw [pairing_slice hU hV (fun r => 2 * y r - yV r)]
      _ = ∑ i, I.mult i * (1 - V i / U i) := by
            rw [zero_add]
            apply Finset.sum_congr rfl
            intro i _
            have hUi : U i ≠ 0 := ne_of_gt (hUpos i)
            field_simp
  · unfold BlockInstance.Gval
    simp only [hc, zero_mul, Finset.sum_const_zero, add_zero]
    ring

end BlockFlow.Ipm.StageChange
