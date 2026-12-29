import BlockFlow.Approx.Level.AuxWeights
import BlockFlow.Approx.Repair.AuxBound

/-!
# Auxiliary cut-family quality in a clustering level

Use LRW Lemma 5.5 with the two existing estimates of its assumption (⋆).
The round coefficient comes from the Diamond condition, and the repair
coefficient additionally pays for the removed-side certificate. Round
and repair share the auxiliary scale γ and the level's Diamond bound.
-/

namespace BlockFlow.Approx.Level.Params

open BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ} (p : Params G c)

/-- The exact round assumption (⋆) coefficient, enlarged to at least one. -/
noncomputable def roundβ : ℝ := max 1 ((14 * p.φ + p.γ) * (2 * p.depth * p.K + 2))

/-- The repair (⋆) coefficient using the D19 sink and congestion certificate. -/
noncomputable def repairβ : ℝ := max 1
  (2 * p.T + (26 * p.φ * p.T + 13 * p.φ + p.γ) * (2 * p.depth * p.K + 2))

-- Sketch: The maximum in the round coefficient includes one.
theorem roundβ_ge_one : 1 ≤ p.roundβ := le_max_left _ _

-- Sketch: The maximum in the repair coefficient includes one.
theorem repairβ_ge_one : 1 ≤ p.repairβ := le_max_left _ _

-- Sketch: Apply the LRW round bound, specialize its parameters to this level,
-- then enlarge the coefficient to at least one using nonnegative boundaries.
theorem round_star_bound {P : ℕ → Fin n → ℕ} {L : ℕ} (hL : 0 < L)
    (htop : p.top = P (L - 1)) (A Ap Ar : Finset (Fin n))
    (hdia : Diamond G c p.top A (2 * p.depth * p.K)) (C : Finset (Fin n))
    (hC : C ∈ cutFamily P L) : cutDemand (p.roundSource A Ap Ar) (C ∩ A) +
      cutDemand (p.roundSink A Ar) (C ∩ A) + p.γ * G.boundary c (C ∩ A) ≤
        p.roundβ * G.boundary c C := by
  have hκ : 0 ≤ 2 * (p.depth : ℝ) * p.K := by
    exact mul_nonneg (by positivity) p.K_pos.le
  have hdia' : Diamond G c (P (L - 1)) A (2 * p.depth * p.K) := htop ▸ hdia
  have h := cmg_star G c hL p.pos A Ap Ar p.ε_pos.le (p.ε_le.trans (by norm_num))
    p.φ_pos.le hκ hdia' C hC
  rw [← htop] at h
  have hbd : 0 ≤ G.boundary c C := by
    unfold Digraph.boundary
    exact sum_nonneg fun e _ => by split_ifs; exacts [(p.pos e).le, le_rfl]
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hbd)

-- Sketch: Use the D19 boundary certificate in the D22 repair inequality, and
-- allow the larger coefficient obtained by taking its maximum with one.
theorem repair_star_bound {P : ℕ → Fin n → ℕ} {L : ℕ} (hL : 0 < L)
    (htop : p.top = P (L - 1)) (A R : Finset (Fin n))
    (hdia : Diamond G c p.top A (2 * p.depth * p.K))
    (cert : CMGBoundaryCert G c A R (dW G c p.top A) (26 * p.φ * p.T) (2 * p.T))
    (C : Finset (Fin n)) (hC : C ∈ cutFamily P L) :
    cutDemand (Repair.source G c p.top A R p.ε p.φ) (C ∩ A) +
      cutDemand (Repair.sink G c p.top A R p.φ) (C ∩ A) + p.γ * G.boundary c (C ∩ A) ≤
        p.repairβ * G.boundary c C := by
  have hκ : 0 ≤ 2 * (p.depth : ℝ) * p.K := mul_nonneg (by positivity) p.K_pos.le
  have hη : 0 ≤ 26 * p.φ * p.T := mul_nonneg (mul_nonneg (by norm_num) p.φ_pos.le) (by positivity)
  have hK : 0 ≤ 2 * (p.T : ℝ) := by positivity
  have hdia' : Diamond G c (P (L - 1)) A (2 * p.depth * p.K) := htop ▸ hdia
  have cert' : CMGBoundaryCert G c A R (dW G c (P (L - 1)) A) (26 * p.φ * p.T) (2 * p.T) :=
    htop ▸ cert
  have h := Repair.repair_star G c hL p.pos p.ε_pos.le (p.ε_le.trans (by norm_num)) p.φ_pos.le
    hκ hη hK hdia' cert' C hC
  rw [← htop] at h
  have hbd : 0 ≤ G.boundary c C := by
    unfold Digraph.boundary
    exact sum_nonneg fun e _ => by split_ifs; exacts [(p.pos e).le, le_rfl]
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hbd)

/-- Quality of the auxiliary approximator from LRW Lemma 5.5. -/
noncomputable def auxQuality (L : ℕ) (α β β' : ℝ) : ℝ :=
  1 + (1 + 2 * β' + 2 * p.γ) * (16 * L ^ 2 * α * β + 1) / p.γ

-- Sketch: Nonnegative hierarchy factors and positive γ make the added term nonnegative.
theorem auxQuality_ge_one (L : ℕ) {α β β' : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hβ' : 1 ≤ β') :
    1 ≤ p.auxQuality L α β β' := by
  have hγ := p.γ_pos
  unfold auxQuality
  apply le_add_of_nonneg_right
  positivity

end BlockFlow.Approx.Level.Params
