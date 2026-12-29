import Engine.Algorithm
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic

/-! Binary greatest common divisor using only comparison, subtraction, addition
and division by the fixed literal two. The common factor is retained explicitly.
Each live step reduces the sum of the remaining operand bit lengths. -/

namespace Engine.Library.BinaryGcd

private abbrev State := Nat × Nat × Nat × Nat

private def start (x : Nat × Nat) : State := (max 1 (max x.1 x.2), x.1, x.2, 1)
private def live (s : State) : Prop := 0 < s.2.1 ∧ 0 < s.2.2.1
private def evenTest (n : Nat) : Prop := n / 2 * 2 = n
private instance (n : Nat) : Decidable (evenTest n) := inferInstanceAs (Decidable (_ = _))

private def step (s : State) : State :=
  let (cap, a, b, k) := s
  if evenTest a then
    if evenTest b then (cap, a/2, b/2, cap - (cap-k-k))
    else (cap, a/2, b, k)
  else if evenTest b then (cap, a, b/2, k)
  else if b ≤ a then (cap, (a-b)/2, b, k)
  else (cap, a, (b-a)/2, k)

private def finish (s : State) : Nat := s.2.2.2 * (s.2.1 + s.2.2.1)

private def invariant (x : Nat × Nat) (s : State) : Prop :=
  s.1 = (start x).1 ∧
  s.2.2.2 * Nat.gcd s.2.1 s.2.2.1 = Nat.gcd x.1 x.2 ∧
  s.2.2.2 * s.2.1 ≤ s.1 ∧ s.2.2.2 * s.2.2.1 ≤ s.1

private def bits (n : Nat) := if n = 0 then 0 else n.log2 + 1
private def rank (s : State) := bits s.2.1 + bits s.2.2.1

private theorem bits_mono {m n : Nat} (h : m ≤ n) : bits m ≤ bits n := by
  unfold bits
  by_cases hz : m = 0
  · simp [hz]
  · rw [if_neg hz, if_neg (by omega : n ≠ 0)]
    have hlog : m.log2 ≤ n.log2 := by
      simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) h
    omega

private theorem half_bits_lt {n : Nat} (h : 0 < n) : bits (n / 2) < bits n := by
  unfold bits
  rw [if_neg (Nat.ne_of_gt h)]
  by_cases hlarge : 2 ≤ n
  · rw [if_neg (by omega : n / 2 ≠ 0)]
    rw [Nat.log2_def n]
    rw [if_pos hlarge]
    omega
  · rw [if_pos (by omega : n / 2 = 0)]
    omega

private theorem odd_of_not_evenTest {n : Nat} (h : ¬ evenTest n) : Odd n := by
  have ht : n % 2 = 1 := by unfold evenTest at h; omega
  exact ⟨n / 2, by omega⟩

private theorem half_gcd_of_odd {a b : Nat} (ha : evenTest a) (hb : Odd b) :
    Nat.gcd (a / 2) b = Nat.gcd a b := by
  have he : 2 * (a / 2) = a := by unfold evenTest at ha; omega
  have hc := hb.coprime_two_right
  change b.gcd 2 = 1 at hc
  calc
    (a / 2).gcd b = b.gcd (a / 2) := Nat.gcd_comm _ _
    _ = b.gcd (2 * (a / 2)) := (Nat.gcd_mul_right_right_of_gcd_eq_one hc).symm
    _ = a.gcd b := by rw [he, Nat.gcd_comm]

private theorem step_valid (x : Nat × Nat) (s : State) (hi : invariant x s)
    (hl : live s) : invariant x (step s) ∧ rank (step s) < rank s := by
  rcases s with ⟨cap, a, b, k⟩
  rcases hi with ⟨hcap, hval, ha, hb⟩
  change cap = _ at hcap
  change k * a.gcd b = _ at hval
  change k * a ≤ cap at ha
  change k * b ≤ cap at hb
  change 0 < a ∧ 0 < b at hl
  have ha' : a/2 ≤ a := Nat.div_le_self _ _
  have hb' : b/2 ≤ b := Nat.div_le_self _ _
  have hba := half_bits_lt hl.1
  have hbb := half_bits_lt hl.2
  unfold step
  dsimp only
  by_cases ea : evenTest a
  · rw [if_pos ea]
    by_cases eb : evenTest b
    · rw [if_pos eb]
      have hA : 2 * (a / 2) = a := by unfold evenTest at ea; omega
      have hB : 2 * (b / 2) = b := by unfold evenTest at eb; omega
      have h2 : 2 ≤ a := by omega
      have hk : k*2 ≤ cap := (Nat.mul_le_mul_left k h2).trans ha
      have hdouble : cap-(cap-k-k) = k*2 := by omega
      have hg : a.gcd b = 2 * (a / 2).gcd (b / 2) := by
        calc
          a.gcd b = (2*(a/2)).gcd (2*(b/2)) := by rw [hA,hB]
          _ = _ := Nat.gcd_mul_left 2 _ _
      refine ⟨⟨hcap, ?_, ?_, ?_⟩, ?_⟩
      · change (cap-(cap-k-k)) * (a / 2).gcd (b / 2) = _
        rw [hdouble, Nat.mul_assoc, ← hg, hval]
      · change (cap-(cap-k-k)) * (a / 2) ≤ cap
        rw [hdouble, Nat.mul_assoc, hA]; exact ha
      · change (cap-(cap-k-k)) * (b / 2) ≤ cap
        rw [hdouble, Nat.mul_assoc, hB]; exact hb
      · change bits (a/2) + bits (b/2) < bits a + bits b
        omega
    · rw [if_neg eb]
      refine ⟨⟨hcap, ?_, (Nat.mul_le_mul_left k ha').trans ha, hb⟩, ?_⟩
      · change k * (a / 2).gcd b = _
        rw [half_gcd_of_odd ea (odd_of_not_evenTest eb), hval]
      · change bits (a/2) + bits b < bits a + bits b; omega
  · rw [if_neg ea]
    by_cases eb : evenTest b
    · rw [if_pos eb]
      refine ⟨⟨hcap, ?_, ha, (Nat.mul_le_mul_left k hb').trans hb⟩, ?_⟩
      · change k * a.gcd (b / 2) = _
        rw [Nat.gcd_comm a (b/2), half_gcd_of_odd eb (odd_of_not_evenTest ea), Nat.gcd_comm, hval]
      · change bits a + bits (b/2) < bits a + bits b; omega
    · rw [if_neg eb]
      have oda := odd_of_not_evenTest ea
      have odb := odd_of_not_evenTest eb
      by_cases hle : b ≤ a
      · rw [if_pos hle]
        have esub : evenTest (a-b) := by
          obtain ⟨i,hi⟩ := oda; obtain ⟨j,hj⟩ := odb
          unfold evenTest; omega
        have hs : (a-b)/2 ≤ a/2 := by omega
        refine ⟨⟨hcap, ?_, (Nat.mul_le_mul_left k (hs.trans ha')).trans ha, hb⟩, ?_⟩
        · change k * ((a-b)/2).gcd b = _
          rw [half_gcd_of_odd esub odb, Nat.gcd_sub_self_left hle, hval]
        · change bits ((a-b)/2) + bits b < bits a + bits b
          have := bits_mono hs; omega
      · rw [if_neg hle]
        have esub : evenTest (b-a) := by
          obtain ⟨i,hi⟩ := oda; obtain ⟨j,hj⟩ := odb
          unfold evenTest; omega
        have hs : (b-a)/2 ≤ b/2 := by omega
        refine ⟨⟨hcap, ?_, ha, (Nat.mul_le_mul_left k (hs.trans hb')).trans hb⟩, ?_⟩
        · change k * a.gcd ((b-a)/2) = _
          rw [Nat.gcd_comm a ((b-a)/2), half_gcd_of_odd esub oda, Nat.gcd_comm,
            Nat.gcd_sub_self_right (by omega : a ≤ b), hval]
        · change bits a + bits ((b-a)/2) < bits a + bits b
          have := bits_mono hs; omega

private theorem start_valid (x : Nat × Nat) : invariant x (start x) := by
  unfold invariant start
  simp only [Nat.one_mul, true_and]
  exact And.intro ((le_max_left x.1 x.2).trans (le_max_right 1 _))
    ((le_max_right x.1 x.2).trans (le_max_right 1 _))

private theorem finish_valid (x : Nat × Nat) (s : State)
    (h : invariant x s ∧ ¬ live s) : finish s = Nat.gcd x.1 x.2 := by
  rcases s with ⟨cap,a,b,k⟩
  -- At termination at least one remaining operand is zero.
  rcases h with ⟨⟨_,hg,_,_⟩,hstop⟩
  change k * a.gcd b = _ at hg
  change ¬ (0 < a ∧ 0 < b) at hstop
  change k * (a+b) = _
  by_cases hz : a = 0
  · simpa [hz] using hg
  · have hb : b = 0 := by omega
    simpa [hb] using hg

/-- Each iteration consumes two kernel steps (a guard and an update).
The live common factor is capped at the larger source operand, with a
lower bound of one to accommodate the input `(0,0)`. -/
def algorithm : Algorithm (fun x : Nat × Nat => Nat.gcd x.1 x.2) where
  kernel := ((Kernel.loop live (Kernel.act step)).prepare start).map finish
  cost x := 2 * (x.1.log2 + x.2.log2 + 2) + 3
  correct x := by
    have h := Kernel.meets_rank_loop (g := live) step (invariant x) rank
      (step_valid x) (start_valid x)
    refine ((h.prepare start).map finish (finish_valid x)).weaken (fun _ h => h) ?_
    change 1 + (2 * (bits x.1 + bits x.2) + 1) + 1 ≤
      2 * (x.1.log2 + x.2.log2 + 2) + 3
    unfold bits
    split <;> split <;> omega

theorem cost_le_bits {x : Nat × Nat} {w : Nat}
    (ha : x.1 ≤ 2 ^ w) (hb : x.2 ≤ 2 ^ w) : algorithm.cost x ≤ 4 * w + 7 := by
  have hl := Nat.log_mono_right (b := 2) ha
  have hr := Nat.log_mono_right (b := 2) hb
  rw [← Nat.log2_eq_log_two, ← Nat.log2_eq_log_two, Nat.log2_two_pow] at hl hr
  change 2 * (x.1.log2 + x.2.log2 + 2) + 3 ≤ _
  omega

end Engine.Library.BinaryGcd
