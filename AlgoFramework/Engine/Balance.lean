import Engine.DiscreteDecay
import Engine.LowerPairing
import Engine.Running

/-! Account for decreases in a quantity and changes in observations.
A local gain can be compared with a potential without choosing any
representation for the history. -/

namespace Engine
open FinitePairing

/-- Deducting a finite sequence of natural charges is equivalent to
deducting the sum, even when one deduction exhausts the supply. -/
theorem History.Running.sub_eq {v fee : Nat → Nat} (h : Running (· - ·) v fee)
    (T : Nat) : v T = v 0 - ∑ t ∈ Finset.range T, fee t := by
  induction T with
  | zero => simp
  | succ t ih => rw [h.next, ih, Nat.sub_sub, Finset.sum_range_succ]

/-- A gain each step pays for a fixed fraction of the potential.
Both the gain and the potential can be chosen by the analysis. -/
theorem History.Contracts.of_gain {S : Type*} (next : S → S) (init : S)
    (value gain : S → Nat) {k : Nat} (hk : 0 < k)
    (decrease : ∀ s, value (next s) + gain s ≤ value s)
    (rate : ∀ s, value s ≤ k * gain s) :
    Contracts (fun t => value (atStep next init t)) k := by
  apply observe next init value hk
  intro s
  have h := Nat.mul_le_mul_left k (decrease s)
  rw [Nat.mul_add] at h
  exact (Nat.add_le_add_right (rate s) _).trans (by rwa [Nat.add_comm])

variable {I : Type*} [Fintype I]

/-- Total after a coordinate change, including an independently chosen
lower bound for the gain in each coordinate. -/
theorem FinitePairing.total_gain (old new gain : I → Nat)
    (step : ∀ i, new i + gain i ≤ old i) : total new + total gain ≤ total old := by
  rw [← total_eq_add (fun i => new i + gain i) new gain (fun _ => rfl)]
  exact Finset.sum_le_sum (fun i _ => step i)

/-- Reading a row along a sequence of choices and subtracting it from
a balance gives the row times the histogram in a single deduction. -/
theorem Visits.balance [DecidableEq I] (choice : Nat → I) (T : Nat) (row : I → Nat)
    (v : Nat → Nat) (step : ∀ t, v (t + 1) = v t - row (choice t)) :
    v T = v 0 - pair row (count choice T) := by
  rw [count_pair]
  exact (show History.Running (· - ·) v (fun t => row (choice t)) from ⟨step⟩).sub_eq T

/-- The additive variant is useful for tracking independently stored totals. -/
theorem Visits.accrual [DecidableEq I] (choice : Nat → I) (T : Nat) (row : I → Nat)
    (v : Nat → Nat) (step : ∀ t, v (t + 1) = v t + row (choice t)) :
    v T = v 0 + pair row (count choice T) := by
  rw [count_pair]
  exact (show History.Running (· + ·) v (fun t => row (choice t)) from ⟨step⟩).sum_eq T

end Engine
