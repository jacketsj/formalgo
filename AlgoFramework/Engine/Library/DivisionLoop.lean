import Engine.Library.Division

/-! Stackless binary long division. Descend by doubling the divisor
while it fits, then rewind by halving the doubled divisor. Rewind
recovers one quotient bit per iteration using comparison and subtraction.
The only division in the executable kernel is by the fixed literal 2,
which is the right shift on the natural-word target. All arithmetic is
bounded by the original operands; no frame stack is allocated. -/

namespace Engine.Library.DivisionLoop

private abbrev Down := Nat × Nat × Nat
private abbrev Up := Nat × Nat × Nat × Nat × Nat

private def rank (x : Nat × Nat) := (x.1 / x.2).log2

private def start (x : Nat × Nat) : Down := (x.1, x.2, 0)
private def grows (s : Down) : Prop := 0 < s.2.1 ∧ s.2.1 ≤ s.1 - s.2.1
private def grow (s : Down) : Down :=
  (s.1, s.1 - (s.1 - s.2.1 - s.2.1), s.2.2 + 1)

private def downInv (x : Nat × Nat) (s : Down) : Prop :=
  s.1 = x.1 ∧ s.2.1 = x.2 * 2 ^ s.2.2 ∧ s.2.2 ≤ rank x

private theorem downStart (x : Nat × Nat) : downInv x (start x) := by
  simp [downInv, start]

private theorem downStep (x : Nat × Nat) (s : Down) (hi : downInv x s)
    (hg : grows s) :
    downInv x (grow s) ∧ rank x - (grow s).2.2 < rank x - s.2.2 := by
  rcases s with ⟨n, d, k⟩
  rcases hi with ⟨hn, hd, hk⟩
  change n = x.1 at hn
  change d = x.2 * 2 ^ k at hd
  change k ≤ rank x at hk
  change 0 < d ∧ d ≤ n - d at hg
  have hp : 0 < x.2 := by
    change d = x.2 * 2^k at hd
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hd
    omega
  have hdouble : n - (n - d - d) = 2 * d := by omega
  have hpow : 2 ^ (k+1) ≤ x.1 / x.2 := by
    apply (Nat.le_div_iff_mul_le hp).2
    change n = x.1 at hn
    change d = x.2 * 2^k at hd
    rw [Nat.pow_succ, ← hn, Nat.mul_comm (2^k * 2) x.2, ← Nat.mul_assoc, ← hd]
    omega
  have hq : x.1 / x.2 ≠ 0 := by
    have : 0 < 2 ^ (k+1) := Nat.pow_pos (by decide)
    omega
  have hl : k+1 ≤ rank x := (Nat.le_log2 hq).2 hpow
  change (n = x.1 ∧ n - (n - d - d) = x.2 * 2 ^ (k+1) ∧ k+1 ≤ rank x) ∧
    rank x - (k+1) < rank x - k
  refine ⟨⟨hn, ?_, hl⟩, by omega⟩
  rw [hdouble, Nat.pow_succ, ← Nat.mul_assoc, ← hd]
  exact Nat.mul_comm _ _

private def seed (s : Down) : Up :=
  let n := s.1
  let d := s.2.1
  if d = 0 ∨ n < d then (n, d, s.2.2, 0, n) else (n, d, s.2.2, 1, n-d)

private def upInv (x : Nat × Nat) (s : Up) : Prop :=
  s.1 = x.1 ∧ s.2.1 = x.2 * 2 ^ s.2.2.1 ∧ s.2.2.1 ≤ rank x ∧
    s.2.2.2.1 = s.1 / s.2.1 ∧ s.2.2.2.2 = s.1 % s.2.1

/-- At the largest fitting doubled divisor the quotient is 0 or 1. -/
private theorem seed_valid (x : Nat × Nat) (s : Down) (hi : downInv x s) (hg : ¬ grows s) :
    upInv x (seed s) := by
  rcases s with ⟨n, d, k⟩
  rcases hi with ⟨hn, hd, hk⟩
  change n = x.1 at hn
  change d = x.2 * 2 ^ k at hd
  change k ≤ rank x at hk
  change ¬ (0 < d ∧ d ≤ n-d) at hg
  unfold seed
  by_cases hz : d = 0
  · rw [if_pos (Or.inl hz)]
    exact ⟨hn, hd, hk, by simp [hz], by simp [hz]⟩
  by_cases ht : n < d
  · rw [if_pos (Or.inr ht)]
    exact ⟨hn, hd, hk, (Nat.div_eq_of_lt ht).symm, (Nat.mod_eq_of_lt ht).symm⟩
  · rw [if_neg (not_or.mpr ⟨hz, ht⟩)]
    have hp : 0 < d := Nat.pos_of_ne_zero hz
    have h : n / d = 1 ∧ n % d = n-d :=
      (Nat.div_mod_unique (a := n) (b := d) (c := n-d) (d := 1) hp).2
        ⟨by omega, by omega⟩
    exact ⟨hn, hd, hk, h.1.symm, h.2.symm⟩

private def shrinks (s : Up) : Prop := 0 < s.2.2.1

private def shrink (s : Up) : Up :=
  let n := s.1
  let d := s.2.1 / 2
  let k := s.2.2.1 - 1
  let q := s.2.2.2.1
  let r := s.2.2.2.2
  if d ≤ r then (n, d, k, n - (n-q-q-1), r-d)
  else (n, d, k, n - (n-q-q), r)

/-- Recover the next lower bit from the remainder. The quotient
doubling is saturated at the original numerator, a redundant guard
on every reachable state. -/
private theorem upStep (x : Nat × Nat) (s : Up) (hi : upInv x s) (hg : shrinks s) :
    upInv x (shrink s) ∧ (shrink s).2.2.1 < s.2.2.1 := by
  rcases s with ⟨n, d, k, q, r⟩
  rcases hi with ⟨hn, hd, hk, hq, hr⟩
  change n = x.1 at hn
  change d = x.2 * 2 ^ k at hd
  change k ≤ rank x at hk
  change q = n / d at hq
  change r = n % d at hr
  change 0 < k at hg
  have hp : 0 < x.2 := by
    by_contra! hz
    simp [rank, Nat.eq_zero_of_le_zero hz] at hk
    omega
  let v := x.2 * 2 ^ (k-1)
  have hv : 0 < v := Nat.mul_pos hp (Nat.pow_pos (by decide))
  have hdv : d = v * 2 := by
    change d = x.2 * 2 ^ k at hd
    rw [hd, show k = (k-1)+1 by omega, Nat.pow_succ, Nat.mul_assoc]
  have he : d / 2 = v := by rw [hdv, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have hsum : r + d * q = n := by rw [hq, hr]; exact Nat.mod_add_div _ _
  have hrlt : r < d := by rw [hr]; exact Nat.mod_lt _ (by omega)
  unfold shrink
  rw [he]
  have hk' : k-1 ≤ rank x := by omega
  have hqle : 2*q ≤ n := by
    have hd' : 2 ≤ d := by omega
    have h := Nat.mul_le_mul_right q hd'
    omega
  by_cases ht : v ≤ r
  · rw [if_pos ht]
    have hqle' : 2*q + 1 ≤ n := by
      have hm := Nat.mul_le_mul_right q (show 2 ≤ d by omega)
      omega
    have hqq : n-(n-q-q-1) = 2*q+1 := by omega
    have hrr : r-v+v = r := Nat.sub_add_cancel ht
    have hresult : n / v = 2*q+1 ∧ n % v = r-v :=
      (Nat.div_mod_unique (a := n) (b := v) (c := r-v) (d := 2*q+1) hv).2
        ⟨by nlinarith, by omega⟩
    refine ⟨⟨hn, rfl, hk', hqq.trans hresult.1.symm, hresult.2.symm⟩, ?_⟩
    change k - 1 < k
    omega
  · rw [if_neg ht]
    have hqq : n-(n-q-q) = 2*q := by omega
    have hresult : n / v = 2*q ∧ n % v = r :=
      (Nat.div_mod_unique (a := n) (b := v) (c := r) (d := 2*q) hv).2
        ⟨by nlinarith, by omega⟩
    refine ⟨⟨hn, rfl, hk', hqq.trans hresult.1.symm, hresult.2.symm⟩, ?_⟩
    change k - 1 < k
    omega

private def descend : Kernel Down Down := Kernel.loop grows (Kernel.act grow)
private def rewind : Kernel Up Up := Kernel.loop shrinks (Kernel.act shrink)
private def result (s : Up) : Nat × Nat := s.2.2.2

/-- Both passes are charged by the quotient bit length. The algorithm
handles zero denominators, returning (0,n) exactly as Nat.div/mod. -/
def divMod : Algorithm (fun x : Nat × Nat => (x.1 / x.2, x.1 % x.2)) where
  kernel := (((descend.prepare start).map seed).thenDo rewind).map result
  cost x := 4 * rank x + 5
  correct x := by
    have d := Kernel.meets_rank_loop (g := grows) grow (downInv x)
      (fun s => rank x - s.2.2) (downStep x) (downStart x)
    have d' := (d.prepare start).map seed (fun s hs => seed_valid x s hs.1 hs.2)
    have up (s : Up) (hs : upInv x s) :
        rewind.Meets s (fun s => upInv x s ∧ ¬ shrinks s) (2 * rank x + 1) :=
      (Kernel.meets_rank_loop (g := shrinks) shrink (upInv x)
        (fun s => s.2.2.1) (upStep x) hs).weaken (fun _ h => h)
        (by have := hs.2.2.1; omega)
    have d'' := d'.thenDo up
    refine (d''.map result (fun s hs => ?_)).weaken (fun _ h => h) ?_
    · rcases hs with ⟨⟨hn, hd, _, hq, hr⟩, hstop⟩
      have hz : s.2.2.1 = 0 := by unfold shrinks at hstop; omega
      have he : s.2.1 = x.2 := by simpa [hz] using hd
      rw [hn, he] at hq hr
      exact Prod.ext hq hr
    · change (1 + (2 * (rank x - 0) + 1) + 1) +
        (2 * rank x + 1) + 1 ≤ 4 * rank x + 5
      omega

def quotient : Algorithm (fun x : Nat × Nat => x.1 / x.2) := divMod.map Prod.fst

@[simp] theorem quotient_cost (n d : Nat) :
    quotient.cost (n, d) = 4 * (n / d).log2 + 6 := rfl

theorem quotient_cost_le (n d : Nat) :
    quotient.cost (n, d) ≤ 4 * (n.log2 - d.log2) + 6 := by
  simpa using Engine.Library.quotient_cost_le n d

end Engine.Library.DivisionLoop
