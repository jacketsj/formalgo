import BlockFlow.Impl.CMGPrep.RationalWeights
import BlockFlow.Spec.GridScan

/-!
# Width of the sparse endpoint scans

Each edge updates two vertex cells. The accumulator stays on the
input common denominator, with magnitude growing by at most twice
the edge bound per visited edge. This controls both weighted degrees
and signed inflows without multiplying width by the edge count.
-/

namespace BlockFlow.Impl.CMGPrep

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m D M N K : ℕ} (G : Digraph n m)

-- Sketch: The two degree additions update checked vector cells.
-- The unselected case keeps the previous, smaller bound.
theorem degreeStep_bound (c : Fin m → ℚ) (selected : Fin m → Bool)
    (v : Vector ℚ n) (e : Fin m) (hv : VectorGrid D N v) (hc : GridBound D M (c e))
    (hD : 0 < D) (hK : N+M+M ≤ K) :
    WidthBounded (gridWidth D K) (degreeStep G c selected v e) (VectorGrid D (N+M+M)) := by
  unfold degreeStep
  split
  · refine (gridAdd (hv (G.tail e)) hc hD (by omega : N+M ≤ K)).bind fun x hx => ?_
    have hnext := (hv.mono (by omega : N ≤ N+M)).set (G.tail e) hx
    exact (gridAdd (hnext (G.head e)) hc hD hK).bind fun y hy =>
      RatBounded.pure ((hnext.mono (by omega : N+M ≤ N+M+M)).set (G.head e) hy)
  · exact RatBounded.pure (hv.mono (by omega))

-- Sketch: The signed incidence scan subtracts at the tail and
-- adds at the head, preserving the same magnitude allowance.
theorem inflowStep_bound (c : Fin m → ℚ)
    (v : Vector ℚ n) (e : Fin m) (hv : VectorGrid D N v) (hc : GridBound D M (c e))
    (hD : 0 < D) (hK : N+M+M ≤ K) :
    WidthBounded (gridWidth D K) (inflowStep G c v e) (VectorGrid D (N+M+M)) := by
  unfold inflowStep
  refine (gridSub (hv (G.tail e)) hc hD (by omega : N+M ≤ K)).bind fun x hx => ?_
  have hnext := (hv.mono (by omega : N ≤ N+M)).set (G.tail e) hx
  exact (gridAdd (hnext (G.head e)) hc hD hK).bind fun y hy =>
    RatBounded.pure ((hnext.mono (by omega : N+M ≤ N+M+M)).set (G.head e) hy)

-- Sketch: Starting at zero, each edge contributes at most 2M to
-- the prefix magnitude, retaining the same denominator throughout.
theorem degreeM_bound (c : Fin m → ℚ) (selected : Fin m → Bool)
    (hc : ∀ e, GridBound D M (c e)) (hD : 0 < D) :
    WidthBounded (gridWidth D (m*(2*M))) (degreeM G c selected)
      (fun out => ∀ v, GridBound D (m*(2*M)) (out v)) := by
  unfold degreeM
  refine (widthBounded_ask _ (.const 0) (gridWidth_of (GridBound.zero D (m*(2*M))) hD) rfl).bind
    fun z hz => ?_
  subst z
  have h := RatBounded.foldCount (P := OpWidth (gridWidth D (m*(2*M))))
    (inv := fun j => VectorGrid D (j*(2*M))) m 0 (List.finRange m) (by simp)
    (fun j hj v e hv => (degreeStep_bound G c selected v e hv (hc e) hD (by
      have h := Nat.mul_le_mul_right (2*M) (show j+1 ≤ m by omega)
      rw [Nat.succ_mul] at h; omega)).mono
      (fun out ho => ho.mono (by rw [Nat.add_mul,Nat.one_mul]; omega)))
    (a := Vector.replicate n 0) (by simpa using VectorGrid.zero n D)
  refine h.bind fun out hout => RatBounded.pure ?_
  intro v
  simpa only [Nat.zero_add,List.length_finRange,Method.readVector] using hout v

-- Sketch: The same prefix invariant prices signed incidence scans.
theorem inflowM_bound (c : Fin m → ℚ) (hc : ∀ e, GridBound D M (c e)) (hD : 0 < D) :
    WidthBounded (gridWidth D (m*(2*M))) (inflowM G c)
      (fun out => ∀ v, GridBound D (m*(2*M)) (out v)) := by
  unfold inflowM
  refine (widthBounded_ask _ (.const 0) (gridWidth_of (GridBound.zero D (m*(2*M))) hD) rfl).bind
    fun z hz => ?_
  subst z
  have h := RatBounded.foldCount (P := OpWidth (gridWidth D (m*(2*M))))
    (inv := fun j => VectorGrid D (j*(2*M))) m 0 (List.finRange m) (by simp)
    (fun j hj v e hv => (inflowStep_bound G c v e hv (hc e) hD (by
      have h := Nat.mul_le_mul_right (2*M) (show j+1 ≤ m by omega)
      rw [Nat.succ_mul] at h; omega)).mono
      (fun out ho => ho.mono (by rw [Nat.add_mul,Nat.one_mul]; omega)))
    (a := Vector.replicate n 0) (by simpa using VectorGrid.zero n D)
  refine h.bind fun out hout => RatBounded.pure ?_
  intro v
  simpa only [Nat.zero_add,List.length_finRange,Method.readVector] using hout v

end BlockFlow.Impl.CMGPrep
