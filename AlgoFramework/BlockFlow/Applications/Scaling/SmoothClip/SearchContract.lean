import BlockFlow.Applications.Scaling.Search.Contract
import BlockFlow.Applications.Scaling.SmoothClip.Basic

/-! # Sufficient oracle guarantee for the existing scale search

The quadratic clipped solver gives an approximation to the
quadratic clipped total. Since that total lies between the
linear trial and the normalized energy, it implies the weaker
comparison inequality that is sufficient for the same scale
search.
-/
namespace BlockFlow.Applications.Scaling.SmoothClip

open Search

variable {α ι : Type*} [Fintype ι]

def PowerGood (Feasible : α → Prop) (base : α → ι → ℝ) (p : ℕ)
    (ε r : ℝ) (y : α) : Prop :=
  Feasible y ∧ ∀ z, Feasible z →
    trial p r (base y) ≤ (1+ε/2)*(energy p (base z)/r^p)+ε/16

def QuadraticGood (Feasible : α → Prop) (base : α → ι → ℝ) (p : ℕ)
    (ε r : ℝ) (y : α) : Prop :=
  Feasible y ∧ ∀ z, Feasible z →
    total p r (base y) ≤ (1+ε/2)*total p r (base z)+ε/16

variable {Feasible : α → Prop} {base : α → ι → ℝ} {p : ℕ}
  {ε r : ℝ} {y : α}

theorem QuadraticGood.power (h : QuadraticGood Feasible base p ε r y) (he : 0 ≤ ε) :
    PowerGood Feasible base p ε r y := by
  refine ⟨h.1,fun z hz => ?_⟩
  exact ((trial_le_total p r (base y)).trans (h.2 z hz)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (total_le_energy p r (base z))
      (by linarith : 0 ≤ 1+ε/2)) _)

theorem linear_good_power (h : Good Feasible base p ε r y) (he : 0 ≤ ε) (hr : 0 < r)
    (hn : ∀ z, Feasible z → ∀ i, 0 ≤ base z i) : PowerGood Feasible base p ε r y := by
  refine ⟨h.1,fun z hz => ?_⟩
  exact (h.2 z hz).trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (trial_le p hr (hn z hz)) (by linarith : 0 ≤ 1+ε/2)) _)

-- Sketch: Rejection contradicts normalized energy at most 1/4,
-- even if the local solver guarantee uses normalized energy
-- directly as the competitor cost.
theorem power_rejected {z : α} (hz : Feasible z) (hr : 0 < r)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hy : PowerGood Feasible base p ε r y)
    (hj : 1 / 2 < trial p r (base y)) : r^p < 4*energy p (base z) := by
  by_contra! hn
  have hb : energy p (base z)/r^p ≤ 1/4 := by
    rw [div_le_iff₀ (pow_pos hr _)]
    linarith
  have h := (hy.2 z hz).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 1+ε/2)) _)
  linarith

-- Sketch: At the accepted upper endpoint the original and linear
-- clipped energies coincide. The rejected nearby lower endpoint
-- bounds the additive error by half the desired relative error.
theorem power_relative {a b : ℝ} {x : α}
    (ha : 0 < a) (hb : 0 < b) (hp : 1 ≤ p)
    (hle : b / a ≤ 1 + 1 / (2 * (p : ℝ))) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hn : ∀ z, Feasible z → ∀ i, 0 ≤ base z i)
    (hx : PowerGood Feasible base p ε a x) (hy : PowerGood Feasible base p ε b y)
    (hja : 1 / 2 < trial p a (base x)) (hjb : trial p b (base y) ≤ 1 / 2) :
    Relative Feasible base p ε y := by
  refine ⟨hy.1,fun z hz => ?_⟩
  have hc : b^p ≤ 8*energy p (base z) := by
    linarith only [nearby ha hb hp hle,power_rejected hz ha he he' hx hja]
  have ht := hy.2 z hz
  rw [accepted_exact hb (hn y hy.1) (by linarith : trial p b (base y) < 1)] at ht
  have hu := mul_le_mul_of_nonneg_right ht (pow_nonneg hb.le p)
  have hb0 := (pow_pos hb p).ne'
  field_simp [hb0] at hu
  nlinarith only [hu,mul_le_mul_of_nonneg_left hc he]

end BlockFlow.Applications.Scaling.SmoothClip
