import BlockFlow.Impl.Projection.RationalStepBound
import BlockFlow.Approx.CMGRoundedGrid
import BlockFlow.Spec.RationalScanMembers
import BlockFlow.Gen.RatWidthOps

/-!
# Width of one rounded projection update

The accumulator uses a common denominator formed from the degree,
old projection and matching grids. There is only one division per
output vertex. Rounding immediately restores the public projection
grid, so divisions never accumulate unrelated denominators across
vertices or later matchings.
-/

namespace BlockFlow.Impl.Projection

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx

variable {n D E F L M R Z : ℕ}

/-- Common grid during one matching accumulation. -/
def replayGrid (D E F : ℕ) : ℕ := ((E*2)*F)*D

/-- Magnitude envelope per unit of the old projection magnitude. -/
def replayMass (L M R : ℕ) : ℕ := L + 4*M*R + M + 2

/-- Each replay step may multiply the old projection magnitude
by this conservative factor, also covering the final rounding. -/
def replayGrowth (D L M R : ℕ) : ℕ := replayMass L M R * D + 1

-- Sketch: The rational floor agrees with the exact real floor.
-- Its rounding error has magnitude at most 1/D, hence at most one.
theorem gridFloorRat_abs (D : ℕ) (hD : 0 < D) {a : ℚ} {M : ℕ} (ha : |a| ≤ M) :
    |gridFloorRat D a| ≤ (M+1 : ℕ) := by
  have hh := gridFloor_near D hD (a : ℝ)
  have hc := gridFloor_cast D (show ScalarRep a (a : ℝ) from rfl)
  unfold ScalarRep at hc
  rw [← hc] at hh
  have hr : |(gridFloorRat D a : ℝ) - (a : ℝ)| ≤ 1 := hh.trans
    (div_le_self (by norm_num) (by exact_mod_cast hD : (1:ℝ) ≤ D))
  have hr' : |gridFloorRat D a - a| ≤ 1 := by exact_mod_cast hr
  have h := abs_add_le (gridFloorRat D a-a) a
  rw [sub_add_cancel] at h
  rw [Nat.cast_add]
  exact h.trans (by exact add_le_add hr' ha |>.trans_eq (add_comm _ _))

-- Sketch: All old-coordinate and matching contributions use the
-- accumulator grid. The old degree contributes L·Z initially,
-- and every visited record adds at most 4MZ to the bound.
set_option maxHeartbeats 500000 in
theorem normalizedUpdate_bound (d p : Fin n → ℚ) (es : List (Edge ℚ n))
    (hd : ∀ i, GridBound D L (d i)) (hp : ∀ i, GridBound F Z (p i))
    (he : ∀ e ∈ es, GridBound E M e.amount) (hlen : es.length ≤ R)
    (hD : 0 < D) (hE : 0 < E) (hF : 0 < F) (hZ : 1 ≤ Z) :
    WidthBounded (gridWidth (replayGrid D E F) (replayMass L M R*Z))
      (normalizedUpdateM (fun a => pure (gridFloorRat F a)) d p es)
      (fun out => ∀ v, GridBound F (replayGrowth D L M R*Z) (out v)) := by
  let A := replayGrid D E F
  let K := replayMass L M R*Z
  have hA : 0 < A := by unfold A replayGrid; positivity
  have hDvd : D ∣ A := by unfold A replayGrid; exact dvd_mul_left _ _
  have hFvd : F ∣ A := by unfold A replayGrid; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have hbasevd : D*F ∣ A := by
    unfold A replayGrid
    rw [show E*2*F*D = (E*2)*(D*F) by ring]
    exact dvd_mul_left _ _
  have hdelta : E*2*F ∣ A := by unfold A replayGrid; exact dvd_mul_right _ _
  have hL : L ≤ K := by
    have h1 : L ≤ replayMass L M R := by unfold replayMass; omega
    exact h1.trans (Nat.le_mul_of_pos_right _ hZ)
  have h2Z : 2*Z ≤ K := by
    apply Nat.mul_le_mul_right
    unfold replayMass; omega
  have hZ' : Z ≤ K := (by omega : Z ≤ 2*Z).trans h2Z
  have hM : M ≤ K := by
    have h1 : M ≤ replayMass L M R := by unfold replayMass; omega
    exact h1.trans (Nat.le_mul_of_pos_right _ hZ)
  have hK2 : 2 ≤ K := (by omega : 2 ≤ 2*Z).trans h2Z
  unfold normalizedUpdateM
  have hb (u : Fin n) : WidthBounded (gridWidth A K)
      (Method.ask (R := OpRet ℚ) (.mul (d u) (p u))) (GridBound A (L*Z)) :=
    (widthBounded_ask _ (.mul (d u) (p u))
      ⟨gridWidth_of ((hd u).mono hDvd hL) hA,gridWidth_of ((hp u).mono hFvd hZ') hA⟩ rfl).mono
      (fun x hx => hx.symm ▸ ((hd u).mul (hp u)).mono hbasevd le_rfl)
  refine (RatBounded.gather (by exact GridBound.zero A (L*Z)) hb).bind fun base hbase => ?_
  have hprefix (j : ℕ) (hj : j ≤ R) : L*Z+j*(4*M*Z) ≤ K := by
    have h1 := Nat.mul_le_mul_right (4*M*Z) hj
    have h2 : L*Z+R*(4*M*Z) ≤ K := by
      unfold K replayMass
      calc
        _ = (L+4*M*R)*Z := by ring
        _ ≤ _ := Nat.mul_le_mul_right Z (by omega)
    omega
  have hscan := RatBounded.foldCount_mem
    (P := OpWidth (gridWidth A K))
    (inv := fun j => VectorGrid A (L*Z+j*(4*M*Z))) R 0 es (by simpa using hlen)
    (fun j hj acc e he' hacc => (normalizedStep_bound p acc e hp hacc (he e he') hA hdelta
      (by rw [show L*Z+j*(4*M*Z)+4*M*Z = L*Z+(j+1)*(4*M*Z) by ring]
          exact hprefix (j+1) (by omega)) hM h2Z hK2).mono
      (fun v hv => hv.mono (by rw [Nat.add_mul, Nat.one_mul]; omega)))
    (a := Vector.ofFn base) (by simpa using VectorGrid.ofFn base hbase)
  refine hscan.bind fun acc hacc => ?_
  have ha : VectorGrid A K acc := hacc.mono (by simpa using hprefix es.length hlen)
  refine RatBounded.gather (post := GridBound F (replayGrowth D L M R*Z))
    (by exact GridBound.zero _ _) fun v => ?_
  refine (widthBounded_ask _ (.div acc[v.val] (d v))
    ⟨gridWidth_of (ha v) hA,gridWidth_of ((hd v).mono hDvd hL) hA⟩ rfl).bind
    fun x hx => ?_
  subst x
  have hx : |acc[v.val] / d v| ≤ ((K*D : ℕ) : ℚ) := by
    rw [div_eq_mul_inv,abs_mul]
    exact (mul_le_mul (ha v).2 ((hd v).inv hD).2 (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq
      (Nat.cast_mul K D).symm
  refine RatBounded.pure ⟨gridFloor_denom _ _, (gridFloorRat_abs F hF hx).trans ?_⟩
  exact_mod_cast (show K*D+1 ≤ replayGrowth D L M R*Z by
    unfold K replayGrowth
    calc
      _ ≤ replayMass L M R*Z*D + Z := by omega
      _ = _ := by ring)

end BlockFlow.Impl.Projection
