import BlockFlow.Gen.ForestRouting
import BlockFlow.Ipm.Balance

/-!
# A4a: exact dyadic rounding of a strictly feasible real flow (task A4a; part of C-A4)

Paper §6/§8 ("round flows down to the grid", then restore balance on a forest). A real flow with
integral demands and margin `θ` inside integral bounds becomes a dyadic flow `N / 2^b` with
EXACT balance, the same bounds, and within `(m+1)/2^b` of the original, once `(m+1)/2^b ≤ θ`.
This feeds `MaxFlow.Input.feasible_of_dyadic` (C-A4's decision step).

Frozen (manager-written).
-/

namespace BlockFlow.Gen.DyadicRound

open BlockFlow BlockFlow.Gen.ForestRouting

variable {n m : ℕ}

-- Sketch: g_e := ⌊f_e 2^b⌋/2^b (`Ipm.Balance.grid_round`: 0 ≤ f − g < 2^{-b}); residual
-- r := d − inflow g = inflow (f − g), zero-sum per component; take a maximum spanning forest F
-- for unit weights (`exists_maxSpanningForest`) and its route x of r (`exists_unique_routes`);
-- |x_e| ≤ m 2^{-b} (`abs_route_le_card`, ρ = 2^{-b}, w ≡ 1); x_e = −Σ_{v ∈ cut} r_v
-- (`Ipm.Balance.route_eq_subtree`) ∈ 2^{-b} ℤ since g ∈ 2^{-b}ℤ and d ∈ ℤ. N := 2^b (g + x) ∈ ℤ:
-- inflow N = 2^b d; |N/2^b − f| ≤ (m+1)/2^b; bounds from the margin θ ≥ (m+1)/2^b.
private lemma inflow_int_cast_r {n m : ℕ} (G : Digraph n m) (y : Fin m → ℤ) (v : Fin n) :
    G.inflow (fun e : Fin m => (y e : ℝ)) v = ((G.inflow y v : ℤ) : ℝ) := by
  unfold Digraph.inflow
  push_cast
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp

private lemma inflow_sub_real {n m : ℕ} (G : Digraph n m) (u w : Fin m → ℝ) (v : Fin n) :
    G.inflow (u - w) v = G.inflow u v - G.inflow w v := by
  unfold Digraph.inflow
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Pi.sub_apply]
  split_ifs <;> ring

theorem dyadic_round (G : Digraph n m) (lo hi : Fin m → ℤ) (d : Fin n → ℤ) (f : Fin m → ℝ)
    (hbal : ∀ v, G.inflow f v = d v) {θ : ℝ}
    (hθ : ∀ e, (lo e : ℝ) + θ ≤ f e ∧ f e ≤ (hi e : ℝ) - θ) (b : ℕ)
    (hb : ((m : ℝ) + 1) / 2 ^ b ≤ θ) :
    ∃ N : Fin m → ℤ, (∀ e, 2 ^ b * lo e ≤ N e ∧ N e ≤ 2 ^ b * hi e) ∧
      (∀ v, G.inflow N v = 2 ^ b * d v) ∧
      ∀ e, |(N e : ℝ) / 2 ^ b - f e| ≤ ((m : ℝ) + 1) / 2 ^ b := by
  classical
  let μ : ℝ := (2 : ℝ) ^ b
  have hμ : 0 < μ := by dsimp [μ]; positivity
  let M : Fin m → ℤ := fun e => ⌊f e * μ⌋
  let g : Fin m → ℝ := fun e => (M e : ℝ) / μ
  have hg_grid : ∀ e, |g e - f e| ≤ 1 / μ := by
    intro e
    simpa [g, M, μ] using BlockFlow.Ipm.Balance.grid_round (f e) b
  have hg_le : ∀ e, |f e - g e| ≤ 1 / μ := by
    intro e
    simpa [abs_sub_comm] using hg_grid e
  have hg_eq : ∀ e, μ * g e = (M e : ℝ) := by
    intro e
    dsimp [g]
    field_simp [ne_of_gt hμ]
  -- residual demand
  let r : Fin n → ℝ := fun v => (d v : ℝ) - G.inflow g v
  have hr_inflow : G.inflow (f - g) = r := by
    funext v
    rw [inflow_sub_real, hbal v]
  have hr_zero : ZeroSumPerComponent G r := by
    rw [zeroSumPerComponent_iff_exists_inflow]
    exact ⟨f - g, hr_inflow⟩
  -- maximum spanning forest with unit weights
  obtain ⟨F, hmax⟩ := exists_maxSpanningForest G (fun _ : Fin m => (1 : ℝ))
  have hforest : IsForest G F := hmax.1
  have hspans : Spans G F := hmax.2.1
  obtain ⟨x, hx, _⟩ := exists_unique_routes G hforest hspans hr_zero
  have hxr : G.inflow x = r := hx.2
  -- exact balance with ρ = 1/μ
  let ρ : ℝ := 1 / μ
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hclose : ∀ e, |f e - g e| ≤ ρ * (fun _ : Fin m => (1 : ℝ)) e := by
    intro e
    simpa [ρ] using hg_le e
  obtain ⟨hbal_gx, hclose_gx⟩ :=
    BlockFlow.Ipm.Balance.exact_balance G hmax (fun _ => zero_le_one) hρ
      (b := fun v => (d v : ℝ)) (fs := f) (fbar := g) (x := x)
      (by funext v; simpa using hbal v) hclose hx
  -- integrality of N := μ (g + x)
  let K : Fin m → Fin n → ℤ := fun e v =>
    (2 : ℤ) ^ b * d v - G.inflow M v
  let N : Fin m → ℤ := fun e =>
    if h : e ∈ F then
      M e - ∑ v ∈ fundamentalCut G F e, K e v
    else M e
  have hN_cast : ∀ e, (N e : ℝ) = μ * (g e + x e) := by
    intro e
    by_cases heF : e ∈ F
    · have hNe : N e = M e - ∑ v ∈ fundamentalCut G F e, K e v := by
        dsimp [N]
        simp [heF]
      have hsub := BlockFlow.Ipm.Balance.route_eq_subtree G hforest heF hx
      rw [hNe]
      have hKcast : ∀ v ∈ fundamentalCut G F e,
          ((K e v : ℤ) : ℝ) = μ * r v := by
        intro v _
        have hmul : G.inflow (fun k : Fin m => (M k : ℝ)) v =
            ((G.inflow M v : ℤ) : ℝ) := inflow_int_cast_r G M v
        have hμg : G.inflow (fun k : Fin m => (M k : ℝ)) v = μ * G.inflow g v := by
          have hfun : (fun k : Fin m => (M k : ℝ)) = μ • g := by
            funext k
            rw [Pi.smul_apply, smul_eq_mul, hg_eq k]
          rw [hfun, G.inflow_smul]
        have hdcast : μ * (d v : ℝ) = (((2 : ℤ) ^ b * d v : ℤ) : ℝ) := by
          dsimp [μ]
          push_cast
          ring
        dsimp [K, r]
        push_cast
        rw [mul_sub, hdcast, ← hμg, ← hmul]
      have hxsum : x e = -∑ v ∈ fundamentalCut G F e, r v := hsub
      rw [hxsum]
      have hsc : (∑ v ∈ fundamentalCut G F e, ((K e v : ℤ) : ℝ)) =
          ∑ v ∈ fundamentalCut G F e, μ * r v :=
        Finset.sum_congr rfl (fun v hv => hKcast v hv)
      push_cast
      rw [hsc, ← Finset.mul_sum, mul_add, hg_eq e]
      ring
    · have hNe : N e = M e := by
        dsimp [N]
        simp [heF]
      rw [hNe, hx.1 e heF]
      dsimp [M]
      rw [← hg_eq e]
      ring
  have herr_cast : ∀ e, |g e + x e - f e| ≤ ((m : ℝ) + 1) / (2 : ℝ) ^ b := by
    intro e
    have herr := hclose_gx e
    have heq : (1 + (m : ℝ)) * ρ * 1 = ((m : ℝ) + 1) / (2 : ℝ) ^ b := by
      dsimp [ρ, μ]
      field_simp
      ring
    rw [heq] at herr
    exact herr
  have hNdiv : ∀ e, (N e : ℝ) / (2 : ℝ) ^ b = g e + x e := by
    intro e
    rw [hN_cast e]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    field_simp [ne_of_gt hpos]
    dsimp [μ]
    ring
  refine ⟨N, ?_, ?_, ?_⟩
  · intro e
    -- bounds in ℤ from the real error bound
    have hμpos : 0 < (2 : ℝ) ^ b := by positivity
    have h1 := herr_cast e
    have hlow_real : (lo e : ℝ) ≤ (N e : ℝ) / (2 : ℝ) ^ b := by
      have hle : -(((m : ℝ) + 1) / 2 ^ b) ≤ g e + x e - f e := (abs_le.mp h1).1
      have hθle := hθ e
      rw [← hNdiv e] at hle
      have hlow : (lo e : ℝ) + θ ≤ f e := hθle.1
      have hb' : ((m : ℝ) + 1) / 2 ^ b ≤ θ := hb
      linarith
    have hhigh_real : (N e : ℝ) / (2 : ℝ) ^ b ≤ (hi e : ℝ) := by
      have hle : (g e + x e - f e) ≤ ((m : ℝ) + 1) / 2 ^ b := (abs_le.mp h1).2
      have hθle := hθ e
      rw [← hNdiv e] at hle
      have hhigh : f e ≤ (hi e : ℝ) - θ := hθle.2
      have hb' : ((m : ℝ) + 1) / 2 ^ b ≤ θ := hb
      linarith
    have hlow_mul : (2 : ℝ) ^ b * (lo e : ℝ) ≤ (N e : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlow_real (le_of_lt hμpos)
      field_simp [ne_of_gt hμpos] at this
      linarith
    have hhigh_mul : (N e : ℝ) ≤ (2 : ℝ) ^ b * (hi e : ℝ) := by
      have := mul_le_mul_of_nonneg_left hhigh_real (le_of_lt hμpos)
      field_simp [ne_of_gt hμpos] at this
      linarith
    constructor
    · have hcast : ((2 ^ b * lo e : ℤ) : ℝ) ≤ (N e : ℝ) := by
        push_cast
        exact hlow_mul
      exact_mod_cast hcast
    · have hcast : (N e : ℝ) ≤ ((2 ^ b * hi e : ℤ) : ℝ) := by
        push_cast
        exact hhigh_mul
      exact_mod_cast hcast
  · intro v
    have hreal : ((G.inflow N v : ℤ) : ℝ) = ((2 : ℤ) ^ b * d v : ℤ) := by
      rw [← inflow_int_cast_r G N v]
      have hNfun : (fun e : Fin m => (N e : ℝ)) =
          fun e => μ * (g e + x e) := by
        funext e
        exact hN_cast e
      rw [hNfun]
      have hsmul : (fun e : Fin m => μ * (g e + x e)) = μ • (g + x) := by
        funext e
        simp [smul_eq_mul]
      rw [hsmul, G.inflow_smul]
      change μ * G.inflow (fun e : Fin m => g e + x e) v = _
      have hv := congr_fun hbal_gx v
      rw [hv]
      dsimp [μ]
      push_cast
      ring
    exact_mod_cast hreal
  · intro e
    rw [hNdiv e]
    exact herr_cast e

end BlockFlow.Gen.DyadicRound
