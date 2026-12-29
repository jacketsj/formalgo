import BlockFlow.Ipm.Driver.Retry
import BlockFlow.Algo.Ipm

/-!
# L6: pathwise charged work

Paper §6. Each driver action spends at least one unit of the schedule
rank, and every successor of an invariant state is invariant. Hence
a uniform fee bound on legal active states controls the work of every
finite prefix. This is a weighted Dynamics.Path bound, independent of
the distribution used to choose the transitions.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen Engine

variable {I : BlockInstance}

/-- The driver has at most 4000·ceil(log₂ R)² actions. -/
-- Sketch: With ℓ≥1, the two factors in the action limit are at most 22ℓ and 170ℓ.
theorem actionLimit_logSquare {f0 : Fin I.m → ℝ} {L R : ℝ} (hR : 2 ≤ R) :
    (actionLimit (chosenSchedule I f0 L R) : ℝ) ≤ 4000 * (scaleBits R : ℝ) ^ 2 := by
  have hbits : (1 : ℝ) ≤ scaleBits R := by exact_mod_cast scaleBits_pos hR
  unfold actionLimit chosenSchedule
  push_cast
  have hh := mul_le_mul
    (show 8 * (scaleBits R : ℝ) + 12 * scaleBits R + 2 ≤ 22 * scaleBits R by linarith)
    (show 169 * (scaleBits R : ℝ) + 1 ≤ 170 * scaleBits R by linarith)
    (by positivity) (by positivity)
  nlinarith only [hh, sq_nonneg (scaleBits R : ℝ)]

/-- For each valid prefix the charged work is bounded by its initial
rank times a uniform per-action fee bound. -/
-- Sketch: Invariant preservation permits induction on the tail of
-- the path; rank_step pays for the next move.
theorem work_of_inv {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {X0 : I.Coord → ℝ} {ε δ ξ W : ℝ}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    {fee : State I → State I → ℕ} (hW : 0 ≤ W)
    (hfee : ∀ s t, Inv a gC ε δ s → Move a gC ε δ s t → (fee s t : ℝ) ≤ W)
    {s t : State I} {n : ℕ} (p : (dynamics a gC ε δ).Path fee s t n)
    (hs : Inv a gC ε δ s) : (n : ℝ) ≤ W * rank a s := by
  induction p with
  | nil =>
    simpa only [Nat.cast_zero] using mul_nonneg hW (Nat.cast_nonneg (rank a _))
  | @cons s u t n hm p ih =>
    have ht := inv_step bounds facts hs hm
    have htail := ih ht
    have hr : (rank a u : ℝ) + 1 ≤ rank a s := by
      exact_mod_cast Nat.succ_le_of_lt (rank_step hm)
    push_cast
    calc
      _ ≤ W + W * rank a u := add_le_add (hfee s u hs hm) htail
      _ = W * ((rank a u : ℝ) + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr hW

/-- From the initial state the total charged work is at most the
action limit times the uniform per-action fee. -/
-- Sketch: Apply work_of_inv at the initial invariant, and count its rank.
theorem work_from_start {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {X0 : I.Coord → ℝ} {ε δ ξ W : ℝ}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    {fee : State I → State I → ℕ} (hW : 0 ≤ W)
    (hfee : ∀ s t, Inv a gC ε δ s → Move a gC ε δ s t → (fee s t : ℝ) ≤ W)
    {t : State I} {n : ℕ} (p : (dynamics a gC ε δ).Path fee (initialState a X0) t n) :
    (n : ℝ) ≤ (actionLimit a : ℝ) * W := by
  have hh := work_of_inv bounds facts hW hfee p (initial_inv bounds facts)
  change (n : ℝ) ≤ W * (a.rank (.penalty 0) a.refinements : ℝ) at hh
  rw [a.rank_initial, ← actionLimit, mul_comm] at hh
  exact hh

/-- With the numerical schedule the same path bound is quadratic in
the input logarithm times the per-action fee. -/
-- Sketch: Replace the action limit by actionLimit_logSquare.
theorem work_from_start_logSquare {f0 : Fin I.m → ℝ} {L R : ℝ}
    {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} {X0 : I.Coord → ℝ} {ε δ ξ W : ℝ}
    (hR : 2 ≤ R)
    (bounds : ScheduleBounds (chosenSchedule I f0 L R) ε δ ξ)
    (facts : StageFacts (chosenSchedule I f0 L R) gC X0 ε δ ξ)
    {fee : State I → State I → ℕ} (hW : 0 ≤ W)
    (hfee : ∀ s t, Inv (chosenSchedule I f0 L R) gC ε δ s →
      Move (chosenSchedule I f0 L R) gC ε δ s t → (fee s t : ℝ) ≤ W)
    {t : State I} {n : ℕ}
    (p : (dynamics (chosenSchedule I f0 L R) gC ε δ).Path fee
      (initialState (chosenSchedule I f0 L R) X0) t n) :
    (n : ℝ) ≤ 4000 * (scaleBits R : ℝ) ^ 2 * W := by
  exact (work_from_start bounds facts hW hfee p).trans
    (mul_le_mul_of_nonneg_right (actionLimit_logSquare hR) hW)

end BlockFlow.Ipm.Driver
