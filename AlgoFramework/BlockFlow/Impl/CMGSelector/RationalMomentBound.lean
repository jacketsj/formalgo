import BlockFlow.Impl.CMGSelector.Scan
import BlockFlow.Spec.GridWidthBounds

/-!
# Width of the weighted moment scan

The two accumulators sum weights and weight-coordinate products.
All products have one shared denominator and each contributes a
bounded magnitude. The prefix length grows only the magnitude
allowance.
-/

namespace BlockFlow.Impl.CMGSelector

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n D F M N K I J R : ℕ}

-- Sketch: The mass and moment increments share grid D*F.
-- The three actual queries use bounded accumulator, weight and
-- coordinate operands.
theorem momentStep_bound (d p : Fin n → ℚ) (acc : ℚ × ℚ) (v : Fin n)
    (hd : GridBound D M (d v)) (hp : GridBound F N (p v))
    (ha : GridBound (D*F) J acc.1 ∧ GridBound (D*F) J acc.2)
    (hD : 0 < D) (hF : 0 < F) (hM : M ≤ I) (hMN : M*N ≤ I)
    (hK : J+I ≤ K) (hN : N ≤ K) :
    WidthBounded (gridWidth (D*F) K) (momentStep d p acc v)
      (fun out => GridBound (D*F) (J+I) out.1 ∧ GridBound (D*F) (J+I) out.2) := by
  have hA := Nat.mul_pos hD hF
  have hd' : GridBound (D*F) I (d v) := hd.mono (dvd_mul_right _ _) hM
  have hp' : GridBound (D*F) N (p v) := hp.mono (dvd_mul_left _ _) (le_refl N)
  unfold momentStep
  refine (gridAdd ha.1 hd' hA hK).bind fun mass hmass => ?_
  refine (widthBounded_ask _ (.mul (d v) (p v))
    ⟨gridWidth_of (hd'.mono dvd_rfl (by omega : I ≤ K)) hA,
      gridWidth_of (hp'.mono dvd_rfl hN) hA⟩ rfl).bind fun term ht => ?_
  subst term
  have hterm := (hd.mul hp).mono dvd_rfl hMN
  exact (gridAdd ha.2 hterm hA hK).bind fun moment hm => RatBounded.pure ⟨hmass,hm⟩

/-- The common bound for each moment increment. -/
def momentIncrement (M N : ℕ) : ℕ := max M (M*N)

/-- The magnitude envelope of a scan with at most R vertices. -/
def momentMass (M N R : ℕ) : ℕ := (R+1)*momentIncrement M N+N

-- Sketch: The prefix invariant uses j times the maximum increment.
-- The full scan's public length supplies a uniform operand width.
theorem momentScan_bound (d p : Fin n → ℚ) (active : List (Fin n))
    (hd : ∀ v, GridBound D M (d v)) (hp : ∀ v, GridBound F N (p v))
    (hD : 0 < D) (hF : 0 < F) (hlen : active.length ≤ R) :
    WidthBounded (gridWidth (D*F) (momentMass M N R))
      (active.foldlM (momentStep d p) (0,0))
      (fun out => GridBound (D*F) (momentMass M N R) out.1 ∧
        GridBound (D*F) (momentMass M N R) out.2) := by
  let I := momentIncrement M N
  let K := momentMass M N R
  have hbound (j : ℕ) (hj : j ≤ R+1) : j*I ≤ K := by
    unfold K momentMass
    exact (Nat.mul_le_mul_right _ hj).trans (Nat.le_add_right _ _)
  have hN : N ≤ K := by unfold K momentMass; omega
  have h := RatBounded.foldCount (P := OpWidth (gridWidth (D*F) K))
    (inv := fun j (acc : ℚ × ℚ) => GridBound (D*F) (j*I) acc.1 ∧
      GridBound (D*F) (j*I) acc.2)
    R 0 active (by simpa using hlen)
    (fun j hj acc v ha => (momentStep_bound (I := I) d p acc v (hd v) (hp v) ha hD hF
      (show M ≤ I from le_max_left ..) (show M*N ≤ I from le_max_right ..) (by
        rw [← Nat.succ_mul]
        exact hbound (j+1) (by omega)) hN).mono
      (fun out ho => by simpa only [Nat.add_mul, Nat.one_mul] using ho))
    (a := (0,0)) (by exact ⟨GridBound.zero _ _,GridBound.zero _ _⟩)
  exact h.mono fun out ho =>
    ⟨ho.1.mono dvd_rfl (by simpa using hbound active.length (by omega)),
      ho.2.mono dvd_rfl (by simpa using hbound active.length (by omega))⟩

end BlockFlow.Impl.CMGSelector
