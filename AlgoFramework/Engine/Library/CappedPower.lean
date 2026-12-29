import Engine.Algorithm
import Mathlib.Tactic

/-! Powers of two with an explicit finite cap. This reusable execution
plan computes the capped mathematical power using a constant number of
natural words. Its accumulator never exceeds the supplied cap, including
when the exponent is much larger than the machine's input bit length. -/

namespace Engine.Library

/-- Capped dyadic exponentiation. -/
def cappedPower (e cap : Nat) : Nat := min cap (2 ^ e)

private abbrev State := Nat × Nat × Nat
private def start (x : Nat × Nat) : State := (x.1, x.2, min x.2 1)
private def guard (s : State) : Prop := 0 < s.1 ∧ s.2.2 < s.2.1
private def next (s : State) : State :=
  (s.1 - 1, s.2.1, s.2.1 - (s.2.1 - s.2.2 - s.2.2))

private theorem clipped_double (cap p : Nat) :
    cap - (cap - p - p) = min cap (2 * p) := by omega

private theorem double_min (cap p : Nat) :
    min cap (2 * min cap p) = min cap (2 * p) := by omega

private def invariant (x : Nat × Nat) (s : State) : Prop :=
  s.1 ≤ x.1 ∧ s.2.1 = x.2 ∧ s.2.2 = cappedPower (x.1 - s.1) x.2

private theorem initial (x : Nat × Nat) : invariant x (start x) := by
  simp [invariant, start, cappedPower]

private theorem advance (x : Nat × Nat) (s : State) (hi : invariant x s) (hg : guard s) :
    invariant x (next s) := by
  obtain ⟨r,c,p⟩ := s
  obtain ⟨hr,hc,hp⟩ := hi
  obtain ⟨hpos,hlt⟩ := hg
  change r ≤ x.1 at hr
  change c = x.2 at hc
  change p = min x.2 (2 ^ (x.1-r)) at hp
  change 0 < r at hpos
  change r - 1 ≤ x.1 ∧ c = x.2 ∧
    c - (c - p - p) = min x.2 (2 ^ (x.1-(r-1)))
  rw [hc, hp, clipped_double, double_min,
    show x.1-(r-1) = (x.1-r)+1 by omega, Nat.pow_succ, Nat.mul_comm (2 ^ (x.1-r))]
  exact ⟨by omega,rfl,rfl⟩

private theorem finish (x : Nat × Nat) (s : State) (hi : invariant x s) (hg : ¬ guard s) :
    s.2.2 = cappedPower x.1 x.2 := by
  obtain ⟨hr,hc,hp⟩ := hi
  have hsat : s.1 = 0 ∨ s.2.2 = x.2 := by
    by_cases hr0 : s.1 = 0
    · exact Or.inl hr0
    · right
      have hp' : s.2.2 ≤ x.2 := hp ▸ min_le_left _ _
      unfold guard at hg
      omega
  rcases hsat with hs | hs
  · simpa [hs] using hp
  · rw [hs]
    unfold cappedPower at hp ⊢
    have hcap : x.2 ≤ 2 ^ (x.1-s.1) := by omega
    exact (min_eq_left (hcap.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))).symm

private def rankedPlan (rank : (Nat × Nat) → State → Nat)
    (h : ∀ x s, invariant x s → guard s → rank x (next s) < rank x s) :
    Algorithm (fun x : Nat × Nat => cappedPower x.1 x.2) where
  kernel := ((Kernel.loop guard (Kernel.act next)).prepare start).map (fun s => s.2.2)
  cost x := 2 * rank x (start x) + 3
  correct := by
    intro x
    have work := Kernel.meets_rank_loop (g := guard) next (invariant x) (rank x)
      (fun s hi hg => ⟨advance x s hi hg, h x s hi hg⟩) (initial x)
    refine ((work.prepare start).map (fun s => s.2.2) (fun s hs => finish x s hs.1 hs.2)).weaken
      (fun _ h => h) ?_
    change 1 + (2 * rank x (start x) + 1) + 1 ≤ 2 * rank x (start x) + 3
    omega

/-- Work bounded by the requested exponent. -/
def cappedPowerPlan : Algorithm (fun x : Nat × Nat => cappedPower x.1 x.2) :=
  rankedPlan (fun _ s => s.1) (by
    intro x s _ hs
    change 0 < s.1 ∧ _ at hs
    change s.1 - 1 < s.1
    omega)

@[simp] theorem cappedPowerPlan_cost (e cap : Nat) :
    cappedPowerPlan.cost (e,cap) = 2 * e + 3 := rfl

/-- A second price for the same code, bounded by the cap bit length.
Whenever the guard is true the exact power still fits strictly below
the cap, so fewer than `log2 cap + 1` doublings have occurred. -/
def cappedPowerLogPlan : Algorithm (fun x : Nat × Nat => cappedPower x.1 x.2) :=
  (rankedPlan (fun x s => x.2.log2 + 1 - (x.1 - s.1)) (by
    intro x s hi hg
    have hr := hi.1
    have hp := hi.2.2
    have hc := hi.2.1
    have hpos := hg.1
    have hlt := hg.2
    unfold cappedPower at hp
    have hpow : 2 ^ (x.1 - s.1) < x.2 := by omega
    have hcap : x.2 ≠ 0 := by omega
    have hk := (Nat.le_log2 hcap).2 hpow.le
    change x.2.log2 + 1 - (x.1 - (s.1 - 1)) < x.2.log2 + 1 - (x.1 - s.1)
    omega)).bound (fun x => 2 * (x.2.log2 + 1) + 3) (by
      intro x
      change 2 * (x.2.log2 + 1 - (x.1 - x.1)) + 3 ≤ _
      omega)

@[simp] theorem cappedPowerLogPlan_cost (e cap : Nat) :
    cappedPowerLogPlan.cost (e,cap) = 2 * (cap.log2 + 1) + 3 := rfl

theorem cappedPower_of_le {e cap : Nat} (h : 2 ^ e ≤ cap) : cappedPower e cap = 2 ^ e :=
  min_eq_right h

theorem cappedPower_le (e cap : Nat) : cappedPower e cap ≤ cap := min_le_left _ _

end Engine.Library
