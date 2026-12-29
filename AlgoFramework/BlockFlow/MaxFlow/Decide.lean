import BlockFlow.MaxFlow.Search
import BlockFlow.MaxFlow.Integral
import BlockFlow.Gen.DyadicRound

/-!
# A4b: the decision step is sound (task A4b; part of C-A4)

The block-convex solver at `ε = 1`, `δ = 1/4` returns, for the reduced instance of target value
`F`, an exactly balanced real flow `f` strictly inside its bounds (margin `θ`, A3e3) with
objective (= total auxiliary flow) `≤ 2·OPT + 1/4`. Decide `F` by `objective f < 1/2`:
* yes ⇒ an integral flow of value `F` exists (A4a dyadic rounding + `feasible_of_dyadic`);
* no ⇒ `OPT ≥ 1/8 > 0`, so no real flow of value `F` (`OPT_eq_zero_real`).
This is exactly `SoundDec` for `searchMax` (F2).

Frozen (manager-written).
-/

namespace BlockFlow.MaxFlow.Input

open BlockFlow BlockFlow.Gen.DyadicRound

variable (P : Input)

-- Sketch: yes: `dyadic_round` (G = redGraph, lo = 0, hi = redHi, d = demandInt) gives N with
-- |N/2^b − f| ≤ (M+1)/2^b, so Σ_aux N/2^b ≤ objective f + (2n+2)(M+1)/2^b < 1/2 + 1/8 < 1
-- (`objective_eq`), i.e. Σ_aux N < 2^b; `feasible_of_dyadic`. no: 1/2 ≤ obj ≤ 2 OPT + 1/4 gives
-- OPT ≥ 1/8; RealFeasible F would give OPT = 0 (`OPT_eq_zero_real`).
theorem decide_sound (F : ℕ) (hcap : ∀ e, 0 < P.cap e)
    (f : Fin (P.m + (2 * P.n + 2)) → ℝ)
    (hbal : ∀ v, P.redGraph.inflow f v = (demandInt P F v : ℝ)) {θ : ℝ}
    (hθ : ∀ e, θ ≤ f e ∧ f e ≤ (redHi P F e : ℝ) - θ)
    (hgap : (P.reduced F hcap).objective f ≤ 2 * (P.reduced F hcap).OPT + 1 / 4) (b : ℕ)
    (hb : (((P.m + (2 * P.n + 2) : ℕ) : ℝ) + 1) / 2 ^ b ≤ θ)
    (hb2 : (2 * (P.n : ℝ) + 2) * ((((P.m + (2 * P.n + 2) : ℕ) : ℝ) + 1) / 2 ^ b) ≤ 1 / 8) :
    ((P.reduced F hcap).objective f < 1 / 2 → P.Feasible F) ∧
      (1 / 2 ≤ (P.reduced F hcap).objective f → ¬ P.RealFeasible F) := by
  constructor
  · intro hlt
    classical
    let M : ℕ := P.m + (2 * P.n + 2)
    let D : ℝ := ((M : ℝ) + 1) / (2 : ℝ) ^ b
    have hθ' : ∀ e, ((fun _ => (0 : ℤ)) e : ℝ) + θ ≤ f e ∧
        f e ≤ (redHi P F e : ℝ) - θ := by
      intro e
      simpa using hθ e
    have hbal' : ∀ v : Fin P.n,
        P.redGraph.inflow f v = ((demandInt P F v : ℤ) : ℝ) := by
      intro v
      simpa using hbal v
    obtain ⟨N, hNb, hNbal, hNdev⟩ :=
      dyadic_round P.redGraph (fun _ => (0 : ℤ)) (redHi P F) (demandInt P F) f hbal' hθ' b hb
    have hlo : ∀ e, 0 ≤ N e := by
      intro e
      have h := (hNb e).1
      simpa using h
    have hhi : ∀ e, N e ≤ 2 ^ b * redHi P F e := by
      intro e
      exact (hNb e).2
    have hin : ∀ v, P.redGraph.inflow N v = 2 ^ b * demandInt P F v := hNbal
    have hdev : ∀ k : Fin (2 * P.n + 2),
        (N (Fin.natAdd P.m k) : ℝ) / (2 : ℝ) ^ b ≤
          f (Fin.natAdd P.m k) + D := by
      intro k
      have h := hNdev (Fin.natAdd P.m k)
      have h2 := (abs_le.mp h).2
      dsimp only [D, M]
      linarith
    have hscale : (2 : ℝ) ^ b ≠ 0 := pow_ne_zero b (by norm_num)
    have hsum_le : (∑ k : Fin (2 * P.n + 2), (N (Fin.natAdd P.m k) : ℝ)) / (2 : ℝ) ^ b ≤
        (P.reduced F hcap).objective f + (2 * (P.n : ℝ) + 2) * D := by
      rw [Finset.sum_div, objective_eq (P := P) F hcap f]
      calc
        ∑ k : Fin (2 * P.n + 2), (N (Fin.natAdd P.m k) : ℝ) / (2 : ℝ) ^ b
            ≤ ∑ k : Fin (2 * P.n + 2), (f (Fin.natAdd P.m k) + D) :=
              Finset.sum_le_sum (fun k _ => hdev k)
        _ = (∑ k : Fin (2 * P.n + 2), f (Fin.natAdd P.m k)) +
              ∑ _k : Fin (2 * P.n + 2), D := by rw [Finset.sum_add_distrib]
        _ = (∑ k : Fin (2 * P.n + 2), f (Fin.natAdd P.m k)) +
              (2 * (P.n : ℝ) + 2) * D := by
              congr 1
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              norm_num [nsmul_eq_mul]
    have hD : D = (((P.m + (2 * P.n + 2) : ℕ) : ℝ) + 1) / 2 ^ b := by
      simp [D, M]
    have hprod : (2 * (P.n : ℝ) + 2) * D ≤ 1 / 8 := by
      rw [hD]
      exact hb2
    have hsum_lt : (∑ k : Fin (2 * P.n + 2), (N (Fin.natAdd P.m k) : ℝ)) /
        (2 : ℝ) ^ b < 1 := by
      have := hsum_le
      nlinarith
    have hsum_lt' : (∑ k : Fin (2 * P.n + 2), (N (Fin.natAdd P.m k) : ℝ)) <
        (2 : ℝ) ^ b := by
      have := mul_lt_mul_of_pos_right hsum_lt (pow_pos (by norm_num : (0 : ℝ) < 2) b)
      field_simp [hscale] at this
      linarith
    have hsum_cast :
        (((∑ k : Fin (2 * P.n + 2), N (Fin.natAdd P.m k)) : ℤ) : ℝ) =
          ∑ k : Fin (2 * P.n + 2), (N (Fin.natAdd P.m k) : ℝ) := by
      push_cast
      rfl
    have hcost : (∑ k : Fin (2 * P.n + 2), N (Fin.natAdd P.m k)) < (2 : ℤ) ^ b := by
      have hR : (((∑ k : Fin (2 * P.n + 2), N (Fin.natAdd P.m k)) : ℤ) : ℝ) <
          ((2 ^ b : ℕ) : ℝ) := by
        rw [hsum_cast]
        have hpow : ((2 ^ b : ℕ) : ℝ) = (2 : ℝ) ^ b := by push_cast; ring
        rwa [hpow]
      exact_mod_cast hR
    exact feasible_of_dyadic F hcap b N hlo hhi hin hcost
  · intro hge hRF
    have hOPT := OPT_eq_zero_real (P := P) F hcap hRF
    linarith

end BlockFlow.MaxFlow.Input
