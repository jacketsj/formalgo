import Engine.PathBudget
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-! A bounded logarithmic potential controls the aggregate fee of any
tracked trajectory, including individually varying and zero-cost steps. -/
namespace Engine.Dynamics.Tracks

variable {I S O R : Type*} {d : Dynamics S O} {init : I → S}
  {P : I → Nat → S → Prop} {tracked : S → S → Nat}

/-- Telescope a potential on the same trajectory while charging a different
fee. The local comparison may use tracked facts at both ends of each edge. -/
theorem telescope [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    (h : d.Tracks init P tracked) (fee : S → S → Nat) (unit : I → R)
    (potential : I → S → R)
    (drop : ∀ i n s t, P i n s → d.step s t → P i (n + tracked s t) t →
      fee s t • unit i + potential i t ≤ potential i s) :
    ∀ ⦃i t k⦄, d.Path fee (init i) t k → ∃ n, d.Path tracked (init i) t n ∧
      k • unit i + potential i t ≤ potential i (init i) := by
  intro i t k path
  have pay : ∀ {s t k}, d.Path fee s t k → ∀ {j}, d.Path tracked (init i) s j →
      ∃ n, d.Path tracked (init i) t n ∧ k • unit i + potential i t ≤ potential i s := by
    intro s t k p
    induction p with
    | nil s =>
      intro j prior
      exact ⟨j, prior, by simp⟩
    | @cons s t u k move _ ih =>
      intro j prior
      have next : d.Path tracked (init i) t (j + tracked s t) :=
        prior.append (.cons move (.nil _))
      obtain ⟨n, pu, tail⟩ := ih next
      refine ⟨n, pu, ?_⟩
      rw [add_nsmul, add_assoc]
      exact (add_le_add le_rfl tail).trans (drop i j s t (h prior) move (h next))
  exact pay path (.nil _)

/-- Convert a positive real-valued charge unit and potential bounds to a
natural budget. The initial upper bound may depend on the original input. -/
theorem budgetReal (h : d.Tracks init P tracked) (fee : S → S → Nat)
    (potential : I → S → ℝ) (lower upper δ : I → ℝ) (positive : ∀ i, 0 < δ i)
    (start : ∀ i, potential i (init i) ≤ upper i)
    (floor : ∀ i n s, P i n s → lower i ≤ potential i s)
    (drop : ∀ i n s t, P i n s → d.step s t → P i (n + tracked s t) t →
      (fee s t : ℝ) * δ i + potential i t ≤ potential i s) :
    d.Budget init fee (fun i => ⌈(upper i - lower i) / δ i⌉₊) := by
  intro i t k path
  obtain ⟨n, p, hp⟩ := h.telescope fee δ potential
    (fun i n s t hs move ht => by simpa only [nsmul_eq_mul] using drop i n s t hs move ht)
    path
  rw [nsmul_eq_mul] at hp
  have hl := floor i n t (h p)
  have hu := start i
  have hd : (k : ℝ) ≤ (upper i - lower i) / δ i :=
    (le_div_iff₀ (positive i)).2 (by linarith)
  exact Nat.cast_le.mp (hd.trans (Nat.le_ceil _))

/-- Multiplicative progress increasing an observation from a positive
initial floor to a finite ceiling. Each edge grows by at least the
factor raised to that edge's fee. -/
theorem geometricGrowth (h : d.Tracks init P tracked) (fee : S → S → Nat)
    (value : I → S → ℝ) (lower upper ratio : I → ℝ) (expands : ∀ i, 1 < ratio i)
    (start : ∀ i, 0 < lower i ∧ lower i ≤ value i (init i))
    (bound : ∀ i n s, P i n s → 0 < value i s ∧ value i s ≤ upper i)
    (advance : ∀ i n s t, P i n s → d.step s t →
      ratio i ^ fee s t * value i s ≤ value i t) :
    d.Budget init fee (fun i => ⌈(Real.log (upper i) - Real.log (lower i)) /
      Real.log (ratio i)⌉₊) := by
  have hlog := h.budgetReal fee (fun i s => -Real.log (value i s))
    (fun i => -Real.log (upper i)) (fun i => -Real.log (lower i))
    (fun i => Real.log (ratio i)) (fun i => Real.log_pos (expands i))
    (fun i => by
      obtain ⟨hp, hl⟩ := start i
      exact neg_le_neg ((Real.log_le_log_iff hp (hp.trans_le hl)).2 hl))
    (fun i n s hs => by
      obtain ⟨hp, hl⟩ := bound i n s hs
      exact neg_le_neg ((Real.log_le_log_iff hp (hp.trans_le hl)).2 hl))
    (fun i n s t hs move ht => by
      have hr := zero_lt_one.trans (expands i)
      have hp := (bound i n s hs).1
      have hq := (bound i (n + tracked s t) t ht).1
      have hl := (Real.log_le_log_iff (mul_pos (pow_pos hr _) hp) hq).2
        (advance i n s t hs move)
      rw [Real.log_mul (pow_ne_zero _ hr.ne') hp.ne', Real.log_pow] at hl
      linarith)
  simpa only [neg_sub_neg] using hlog

/-- Multiplicative progress decreasing an observation from an initial
ceiling toward a positive floor. The value may be an input-dependent
shift of another observation, as for an affine contraction. -/
theorem geometricDecay (h : d.Tracks init P tracked) (fee : S → S → Nat)
    (value : I → S → ℝ) (lower upper ratio : I → ℝ) (expands : ∀ i, 1 < ratio i)
    (positive : ∀ i, 0 < lower i) (start : ∀ i, value i (init i) ≤ upper i)
    (bound : ∀ i n s, P i n s → lower i ≤ value i s)
    (advance : ∀ i n s t, P i n s → d.step s t →
      ratio i ^ fee s t * value i t ≤ value i s) :
    d.Budget init fee (fun i => ⌈(Real.log (upper i) - Real.log (lower i)) /
      Real.log (ratio i)⌉₊) := by
  apply h.budgetReal fee (fun i s => Real.log (value i s))
    (fun i => Real.log (lower i)) (fun i => Real.log (upper i)) (fun i => Real.log (ratio i))
    (fun i => Real.log_pos (expands i))
  · intro i
    have hp := (positive i).trans_le (bound i 0 (init i) (h (.nil _)))
    exact (Real.log_le_log_iff hp (hp.trans_le (start i))).2 (start i)
  · intro i n s hs
    exact (Real.log_le_log_iff (positive i) ((positive i).trans_le (bound i n s hs))).2
      (bound i n s hs)
  · intro i n s t hs move ht
    have hr := zero_lt_one.trans (expands i)
    have hp := (positive i).trans_le (bound i n s hs)
    have hq := (positive i).trans_le (bound i (n + tracked s t) t ht)
    have hl := (Real.log_le_log_iff (mul_pos (pow_pos hr _) hq) hp).2
      (advance i n s t hs move)
    rw [Real.log_mul (pow_ne_zero _ hr.ne') hq.ne', Real.log_pow] at hl
    exact hl

/-- An inexact contraction can absorb an additive error into a fixed
input-dependent slack. The logarithmic budget then measures distances
from that slack. -/
theorem geometricDecayWithError (h : d.Tracks init P tracked) (fee : S → S → Nat)
    (value : I → S → ℝ) (lower upper ratio slack : I → ℝ) (expands : ∀ i, 1 < ratio i)
    (positive : ∀ i, slack i < lower i) (start : ∀ i, value i (init i) ≤ upper i)
    (bound : ∀ i n s, P i n s → lower i ≤ value i s)
    (advance : ∀ i n s t, P i n s → d.step s t →
      ratio i ^ fee s t * value i t ≤ value i s + (ratio i ^ fee s t - 1) * slack i) :
    d.Budget init fee (fun i => ⌈(Real.log (upper i - slack i) - Real.log (lower i - slack i)) /
      Real.log (ratio i)⌉₊) := by
  apply h.geometricDecay fee (fun i s => value i s - slack i)
    (fun i => lower i - slack i) (fun i => upper i - slack i) ratio expands
  · exact fun i => sub_pos.mpr (positive i)
  · exact fun i => sub_le_sub_right (start i) _
  · exact fun i n s hs => sub_le_sub_right (bound i n s hs) _
  · intro i n s t hs move
    have ha := advance i n s t hs move
    rw [sub_mul, one_mul] at ha
    rw [mul_sub]
    linarith

end Engine.Dynamics.Tracks
