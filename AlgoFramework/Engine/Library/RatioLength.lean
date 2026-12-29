import Engine.Algorithm
import Mathlib.Data.Nat.Log

/-! The logarithm of the natural quotient can be computed without division.
Each guarded doubling of the divisor removes one bit from that quotient. -/

namespace Engine.Library

/-- The binary logarithm of the natural quotient, with the usual natural
conventions for zero dividend and zero divisor. -/
def ratioLength (n d : Nat) : Nat := Nat.log2 (n / d)

private abbrev RatioState := Nat × Nat × Nat

private def ratioStart (x : Nat × Nat) : RatioState := (x.1, x.2, 0)

private def ratioGuard (s : RatioState) : Prop := 0 < s.2.1 ∧ s.2.1 ≤ s.1 - s.2.1

private def ratioNext (s : RatioState) : RatioState :=
  (s.1, s.1 - (s.1 - s.2.1 - s.2.1), s.2.2 + 1)

private def ratioRank (s : RatioState) : Nat := ratioLength s.1 s.2.1

private theorem ratioAdvance (s : RatioState) (h : ratioGuard s) :
    ratioRank s = ratioRank (ratioNext s) + 1 := by
  obtain ⟨n, d, k⟩ := s
  obtain ⟨hp, hg⟩ := h
  change 0 < d at hp
  change d ≤ n - d at hg
  have hd : n - (n - d - d) = d * 2 := by omega
  have hq : 2 ≤ n / d := (Nat.le_div_iff_mul_le hp).2 (by omega)
  change Nat.log2 (n / d) = Nat.log2 (n / (n - (n - d - d))) + 1
  rw [hd, ← Nat.div_div_eq_div_mul, Nat.log2_def (n / d), if_pos hq]

private theorem ratioFinish (s : RatioState) (h : ¬ ratioGuard s) : ratioRank s = 0 := by
  obtain ⟨n, d, k⟩ := s
  change ¬ (0 < d ∧ d ≤ n - d) at h
  change Nat.log2 (n / d) = 0
  by_cases hz : d = 0
  · simp [hz]
  · have hq : ¬ 2 ≤ n / d := by
      intro hq
      have hm := (Nat.le_div_iff_mul_le (show 0 < d by omega)).1 hq
      exact h ⟨by omega, by omega⟩
    rw [Nat.log2_def, if_neg hq]

/-- Compute the quotient logarithm by doubling the divisor within the
original dividend and counting the successful doublings. -/
def ratioLengthPlan : Algorithm (fun x : Nat × Nat => ratioLength x.1 x.2) where
  kernel := ((Kernel.loop ratioGuard (Kernel.act ratioNext)).prepare ratioStart).map
    (fun s => s.2.2)
  cost x := 2 * ratioLength x.1 x.2 + 3
  correct := by
    intro x
    let I (s : RatioState) : Prop := ratioRank s + s.2.2 = ratioLength x.1 x.2
    have initial : I (ratioStart x) := by simp [I, ratioRank, ratioStart]
    have work := Kernel.meets_rank_loop (g := ratioGuard) ratioNext I ratioRank (by
      intro s hi hg
      have h := ratioAdvance s hg
      change ratioRank s + s.2.2 = ratioLength x.1 x.2 at hi
      change ratioRank (ratioNext s) + (s.2.2 + 1) = ratioLength x.1 x.2 ∧
        ratioRank (ratioNext s) < ratioRank s
      omega) initial
    refine ((work.prepare ratioStart).map (fun s => s.2.2) (fun s hs => ?_)).weaken
      (fun _ h => h) ?_
    · have hi := hs.1
      change ratioRank s + s.2.2 = ratioLength x.1 x.2 at hi
      have hz := ratioFinish s hs.2
      omega
    · change 1 + (2 * ratioLength x.1 x.2 + 1) + 1 ≤ 2 * ratioLength x.1 x.2 + 3
      omega

@[simp] theorem ratioLengthPlan_cost (n d : Nat) :
    ratioLengthPlan.cost (n, d) = 2 * ratioLength n d + 3 := rfl

/-- The quotient logarithm is no greater than the difference of the two
binary logarithms, including when either argument is zero. -/
theorem ratioLength_le (n d : Nat) : ratioLength n d ≤ n.log2 - d.log2 := by
  unfold ratioLength
  by_cases hq : n / d = 0
  · simp [hq]
  have hn : n ≠ 0 := by
    intro he
    subst n
    simp at hq
  have hd : d ≠ 0 := by
    intro he
    subst d
    simp at hq
  have hmul : 2 ^ (Nat.log2 (n / d) + Nat.log2 d) ≤ n := by
    rw [Nat.pow_add]
    exact (Nat.mul_le_mul (Nat.log2_self_le hq) (Nat.log2_self_le hd)).trans
      (Nat.div_mul_le_self n d)
  have hlog := (Nat.le_log2 hn).2 hmul
  omega

end Engine.Library
