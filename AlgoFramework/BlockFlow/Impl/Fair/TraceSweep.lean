import BlockFlow.Spec.RationalSortTrace
import BlockFlow.Impl.Fair.TraceSums
import BlockFlow.Impl.Fair.Sweep

/-!
# A full residual sweep, including early exits

Potential comparisons preserve their own width. Each prefix
sum uses the error grid and gains only the log of the number
of vertices in its magnitude bound.
-/

namespace BlockFlow.Impl.Fair.Trace

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E w v d l W : ℕ}

variable {p err : Fin n → ℚ}

-- Sketch: A nonempty suffix needs a single comparison.
theorem gap (hp : ∀ i, RatWidth W (p i)) (i : Fin n) (xs : List (Fin n)) :
    RatWidthTrace W (endGroupM p i xs) := by
  cases xs with
  | nil => exact RatTrace.pure _
  | cons j xs =>
    rw [endGroupM]
    exact (ratWidthTrace_ask W (.le (p j) (p i)) ⟨hp j, hp i⟩).next
      fun _ => RatTrace.pure _

-- Sketch: Count how many vertices have already entered the
-- accumulator. Either the gap test terminates the scan or one
-- additional vertex is charged before the suffix is visited.
theorem scan (hp : ∀ i, RatWidth W (p i)) (he : Cells D w err) (hd : GridSize d D)
    (hw : d + (l+w) + 1 ≤ W) (xs : List (Fin n)) (flags : Vector Bool n)
    (j : ℕ) (hj : j + xs.length ≤ 2 ^ l) {a : ℚ} (ha : GridBound D (j * 2 ^ w) a) :
    RatWidthTrace W (scanM p err 0 xs flags a) := by
  induction xs generalizing flags j a with
  | nil => exact RatTrace.pure _
  | cons i xs ih =>
    rw [scanM]
    rw [List.length_cons] at hj
    have hlen : j+1 + xs.length ≤ 2 ^ l := by omega
    have hmag : j*2^w + 2^w ≤ 2^(l+w) := by
      rw [← Nat.succ_mul, pow_add]
      exact Nat.mul_le_mul_right _ (by omega)
    have hval : ∀ {M : ℕ} {x : ℚ}, GridBound D M x → M ≤ 2^(l+w) → RatWidth W x := by
      intro M x hx hm
      exact (hx.1.width hd.1 hx.2 hd.2 hm).mono hw
    have hi : GridBound D (2^w) (err i) :=
      ⟨(he i).grid, by exact_mod_cast (he i).mag⟩
    have hx := ha.add hi
    have ht : OpWidth W (.add a (err i)) :=
      ⟨hval ha ((Nat.le_add_right _ _).trans hmag),
        hval hi ((Nat.le_add_left _ _).trans hmag)⟩
    refine (ratWidthTrace_ask W (.add a (err i)) ht).atValue (a := a + err i) rfl ?_
    have recStep := ih (flags.set i.val true) (j+1) hlen
      (a := a + err i) (by simpa only [Nat.succ_mul] using hx)
    refine (gap hp i xs).next fun b => ?_
    cases b
    · exact recStep
    · have hz := hval (GridBound.zero D 0) (Nat.zero_le _)
      refine (ratWidthTrace_ask W (.le 0 (a+err i)) ⟨hz, hval hx hmag⟩).next fun g => ?_
      cases g
      · exact RatTrace.pure _
      · exact recStep

-- Sketch: The sorted indices are a permutation of all vertices.
theorem sweep (hp : ∀ i, RatWidth W (p i)) (he : Cells D w err) (hd : GridSize d D)
    (hn : n ≤ 2 ^ l) (hw : d + (l+w) + 1 ≤ W) :
    RatWidthTrace W (sweepM p err 0) := by
  unfold sweepM
  have hs := sortByM_run hp (List.finRange n)
  refine hs.trace.bind hs.post fun xs hx => scan hp he hd hw xs _ 0 ?_ ?_
  · simpa only [Nat.zero_add, hx.length_eq, List.length_finRange] using hn
  · exact GridBound.zero _ _

end BlockFlow.Impl.Fair.Trace
