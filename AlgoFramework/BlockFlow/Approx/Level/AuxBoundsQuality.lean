import BlockFlow.Approx.Level.AuxBoundsScale

/-!
# Auxiliary approximator quality envelope

The auxiliary graph inherits the lower hierarchy's quality 16 L² α β.
LRW Lemma 5.5 multiplies this by a coefficient bounded by 3+2β' and by
1/γ. The preceding scale bounds therefore give a polynomial in r+8 and
logCount B, with logarithmic exponent 17+5+9=31.
-/

namespace BlockFlow.Approx.Level

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- Uniform bound on the auxiliary quality in both round and repair calls. -/
def auxQualityBound (B r : ℕ) : ℕ :=
  1 + (3 + 2 * auxβBound B r) * (qualityBound B r + 1) * invGammaBound B r

-- Sketch: Bound 1+2β'+2γ by 3+2 times the (⋆) envelope, the hierarchy quality
-- by its previously proved envelope, and the inverse scale by invGammaBound.
theorem Params.auxQuality_le_bound (p : Params G c) (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r)
    {L : ℕ} {α β β' : ℝ} (hL : L ≤ levelCountBound B)
    (hα1 : 1 ≤ α) (hβ1 : 1 ≤ β) (hβ'1 : 1 ≤ β') (hα : α ≤ alphaBound B r) (hβ : β ≤ betaBound B r)
    (hβ' : β' ≤ auxβBound B r) : p.auxQuality L α β β' ≤ (auxQualityBound B r : ℝ) := by
  have hα0 : 0 ≤ α := by linarith
  have hβ0 : 0 ≤ β := by linarith
  have hcore := quality_le_bound hL hα0 hβ0 hα hβ
  have hcore' : 16 * (L : ℝ) ^ 2 * α * β + 1 ≤ (qualityBound B r : ℝ) + 1 := by linarith only [hcore]
  have hcoef : 1 + 2 * β' + 2 * p.γ ≤ 3 + 2 * (auxβBound B r : ℝ) := by linarith [p.γ_le_one]
  have hcore0 : 0 ≤ 16 * (L : ℝ) ^ 2 * α * β + 1 := by positivity
  have hcoef0 : 0 ≤ 3 + 2 * (auxβBound B r : ℝ) :=
    (show 0 ≤ 1 + 2 * β' + 2 * p.γ by linarith [p.γ_pos]).trans hcoef
  have hprod := mul_le_mul hcoef hcore' hcore0 hcoef0
  have hprod0 : 0 ≤ (3 + 2 * (auxβBound B r : ℝ)) * ((qualityBound B r : ℝ) + 1) :=
    mul_nonneg hcoef0 (by linarith [Nat.cast_nonneg (α := ℝ) (qualityBound B r)])
  have hfinal := mul_le_mul hprod (p.invGamma_le B r hn hm hW hδ)
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) p.γ_pos.le) hprod0
  unfold Params.auxQuality auxQualityBound
  push_cast
  rw [div_eq_mul_inv]
  simp only [one_div] at hfinal
  exact add_le_add le_rfl hfinal

-- Sketch: The round coefficient satisfies the common (⋆) bound and is ≥1.
theorem Params.roundQuality_le_bound (p : Params G c) (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r)
    {L : ℕ} {α β : ℝ} (hL : L ≤ levelCountBound B) (hα1 : 1 ≤ α) (hβ1 : 1 ≤ β)
    (hα : α ≤ alphaBound B r) (hβ : β ≤ betaBound B r) :
    p.auxQuality L α β p.roundβ ≤ (auxQualityBound B r : ℝ) :=
  p.auxQuality_le_bound B r hn hm hW hδ hL hα1 hβ1 p.roundβ_ge_one hα hβ
    (p.roundβ_le_bound B r hn hm hW hδ)

-- Sketch: The repair coefficient satisfies the same common bound and is ≥1.
theorem Params.repairQuality_le_bound (p : Params G c) (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r)
    {L : ℕ} {α β : ℝ} (hL : L ≤ levelCountBound B) (hα1 : 1 ≤ α) (hβ1 : 1 ≤ β)
    (hα : α ≤ alphaBound B r) (hβ : β ≤ betaBound B r) :
    p.auxQuality L α β p.repairβ ≤ (auxQualityBound B r : ℝ) :=
  p.auxQuality_le_bound B r hn hm hW hδ hL hα1 hβ1 p.repairβ_ge_one hα hβ
    (p.repairβ_le_bound B r hn hm hW hδ)

-- Sketch: All three envelopes are at least one, so 3+2β'≤5β' and Q+1≤2Q,
-- with the leading one absorbed into their product. Multiply the degree 5, 17,
-- and 9 logarithmic bounds to obtain degree 31.
theorem auxQualityBound_polylog (B r : ℕ) : auxQualityBound B r ≤
    (11 * 364 * 256 * 3234816 * 360 * 36 * 14976 * 829440 ^ 12) *
      (r + 8) ^ 12 * logCount B ^ 31 := by
  have hbest : 1 ≤ auxβBound B r := by unfold auxβBound; omega
  have hA : 0 < alphaBound B r := by unfold alphaBound; omega
  have hB : 0 < betaBound B r := by unfold betaBound; omega
  have hL : 0 < levelCountBound B := by unfold levelCountBound; omega
  have hq : 1 ≤ qualityBound B r := by
    unfold qualityBound
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos (by decide : 0 < 16) (pow_pos hL _)) hA) hB)
  have hT : 0 < roundBound B r := by have := roundBound_ge B r; omega
  have hE : 0 < invEpsBound B r := Nat.mul_pos (by decide : 0 < 18) (pow_pos hT _)
  have hPhi : 0 < invPhiBound B r := Nat.mul_pos
    (Nat.mul_pos (by decide : 0 < 208) (Nat.succ_pos _)) hT
  have hg : 1 ≤ invGammaBound B r := Nat.succ_le_of_lt
    (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hE) hPhi)
  have hone : 1 ≤ auxβBound B r * qualityBound B r * invGammaBound B r :=
    Nat.mul_le_mul (Nat.mul_le_mul hbest hq) hg
  unfold auxQualityBound
  calc
    _ ≤ 1 + (5 * auxβBound B r) * (2 * qualityBound B r) * invGammaBound B r :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))) _
    _ ≤ auxβBound B r * qualityBound B r * invGammaBound B r +
        (5 * auxβBound B r) * (2 * qualityBound B r) * invGammaBound B r := Nat.add_le_add hone le_rfl
    _ = 11 * auxβBound B r * qualityBound B r * invGammaBound B r := by ring
    _ ≤ 11 * ((364 * 829440 ^ 2) * (r + 8) ^ 2 * logCount B ^ 5) *
        ((256 * 3234816 * 360 * 829440 ^ 6) * (r + 8) ^ 6 * logCount B ^ 17) *
        ((36 * 14976 * 829440 ^ 4) * (r + 8) ^ 4 * logCount B ^ 9) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (auxβBound_polylog B r))
        (qualityBound_polylog B r)) (invGammaBound_polylog B r)
    _ = _ := by ring

end BlockFlow.Approx.Level
