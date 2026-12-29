import BlockFlow.Approx.CMGRoundedGrid

/-!
# The dyadic grid meets the unchanged CMG failure allowance

For n,m≤B and capacities ≤B+1 the active mass is at most (B+1)^3.
The public grid has D≥64(T+1)^3(B+1)^(r+5). Setting τ=1/D makes
4T³τ² d(A)≤ζδ/4 for δ=(B+1)^(-r), as required by the robust tail.
-/

namespace BlockFlow.Approx

open Engine

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

-- Sketch: The capacity envelope controls d(A), and ζ⁻¹≤4(B+1)².
-- Since D≥1, replacing τ² by τ suffices. Expand the public grid
-- inequality to pay every remaining factor.
theorem cmgGrid_error (C : CMGContext G c) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hc : ∀ e, c e ≤ (B : ℝ) + 1) :
    (C.T : ℝ) * (4 * ((C.T : ℝ) * (1 / (cmgGrid B r C.T : ℝ))) ^ 2 * C.volume C.A) ≤
      cmgZeta n * (1 / ((B : ℝ) + 1) ^ r) / 4 := by
  let D : ℝ := cmgGrid B r C.T
  let X : ℝ := (B : ℝ) + 1
  let T : ℝ := C.T
  have hDnat := cmgGrid_ge B r C.T
  have hD : 0 < D := by unfold D cmgGrid; positivity
  have hD1 : 1 ≤ D := by
    unfold D
    have hh : 0 < cmgGrid B r C.T := by unfold cmgGrid; positivity
    exact_mod_cast (Nat.one_le_of_lt hh)
  have hDlow : 64 * (T + 1) ^ 3 * X ^ (r + 5) ≤ D := by
    dsimp [D, X, T]
    exact_mod_cast hDnat
  have hX : 0 < X := by unfold X; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  have hW := cmg_volume_le C X hX.le hc
  have hn' : (n : ℝ) ≤ (B : ℝ) := by exact_mod_cast hn
  have hm' : (m : ℝ) ≤ (B : ℝ) := by exact_mod_cast hm
  have hW3 : C.volume C.A ≤ X ^ 3 := by
    refine hW.trans ?_
    rw [pow_succ, pow_two]
    gcongr <;> linarith [show X = (B : ℝ) + 1 from rfl]
  have hζ : 1 / (2 * X) ^ 2 ≤ cmgZeta n := by
    unfold cmgZeta
    rw [div_pow, one_pow]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    unfold X
    linarith
  have hDsmall : 64 * T ^ 3 * X ^ (r + 5) ≤ D :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hT (by linarith : T ≤ T + 1) 3) (by norm_num)) (by positivity)).trans hDlow
  change T * (4 * (T * (1 / D)) ^ 2 * C.volume C.A) ≤ _
  have he : T * (4 * (T * (1 / D)) ^ 2 * C.volume C.A) ≤ 4 * T ^ 3 * X ^ 3 / D := by
    calc
      _ ≤ T * (4 * (T * (1 / D)) ^ 2 * X ^ 3) := by gcongr
      _ = (4 * T ^ 3 * X ^ 3 / D) * (1 / D) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hD).mpr hD1)
  refine he.trans ?_
  have hratio : 4 * T ^ 3 * X ^ 3 / D ≤ (1 / (2 * X) ^ 2) * (1 / X ^ r) / 4 := by
    have hh : 64 * T ^ 3 * X ^ 3 * X ^ (r + 2) ≤ D := by
      rw [mul_assoc (64 * T ^ 3), ← pow_add]
      simpa [show 3 + (r + 2) = r + 5 by omega] using hDsmall
    have hden : 0 < 16 * X ^ (r + 2) := by positivity
    rw [show (1 / (2 * X) ^ 2) * (1 / X ^ r) / 4 = 1 / (16 * X ^ (r + 2)) by
      rw [pow_add]; field_simp [hX.ne']; ring]
    rw [div_le_div_iff₀ hD hden]
    calc
      _ = 64 * T ^ 3 * X ^ 3 * X ^ (r + 2) := by ring
      _ ≤ _ := by simpa using hh
  apply hratio.trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hζ (by positivity)) (by norm_num)

-- Sketch: The real specification of the executable grid floor
-- meets the robust rounding and numerical budget with the same δ.
theorem cmgRoundedGrid_almost (C : CMGContext G c) (p : CMGPrepared C) (oracle : CMGScalarOracle C p)
    (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B) (hc : ∀ e, c e ≤ (B : ℝ) + 1)
    (hT : cmgRoundBudget n (C.volume C.A) (1 / ((B : ℝ) + 1) ^ r) ≤ C.T) :
    Almost (cmgTape C) (fun xs => CMGResult C ((cmgRoundedProcess (gridFloorReal (cmgGrid B r C.T))
      C p oracle).run xs (CMGSparseState.initial C)).removed)
      (ENNReal.ofReal (1 / ((B : ℝ) + 1) ^ r)) := by
  have hD : 0 < cmgGrid B r C.T := by unfold cmgGrid; positivity
  apply cmgRoundedTape_almost _ C p oracle (τ := 1 / (cmgGrid B r C.T : ℝ)) (by positivity)
    (gridFloor_near _ hD) (by positivity) ?_ hT (cmgGrid_error C B r hn hm hc)
  apply (div_le_one (by positivity)).mpr
  exact one_le_pow₀ (by linarith [show (0 : ℝ) ≤ B by positivity])

end BlockFlow.Approx
