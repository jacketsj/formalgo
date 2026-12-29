import BlockFlow.Impl.Projection.RoundedReplay
import BlockFlow.Spec.GridScan

/-!
# Width of one normalized matching record

The old coordinate vector is fixed during the scan. Each record's
endpoint difference uses the old projection grid; the record's half
weight uses its own matching grid. Their product lies on the
accumulator's common denominator.
-/

namespace BlockFlow.Impl.Projection

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n A D E M N Z K : ℕ}

-- Sketch: Division by two introduces at most its denominator
-- factor and does not increase magnitude. The endpoint difference
-- has twice the coordinate magnitude; multiplying the two gives
-- a common-grid contribution. Both vector writes then add at most
-- that amount to the accumulator's previous magnitude.
theorem normalizedStep_bound (p : Fin n → ℚ) (v : Vector ℚ n) (e : Edge ℚ n)
    (hp : ∀ i, GridBound D Z (p i)) (hv : VectorGrid A N v)
    (he : GridBound E M e.amount) (hA : 0 < A)
    (hdiv : (E*2)*D ∣ A) (hK : N+4*M*Z ≤ K)
    (hM : M ≤ K) (hZ : 2*Z ≤ K) (h2 : 2 ≤ K) :
    WidthBounded (gridWidth A K) (normalizedStep p v e)
      (VectorGrid A (N+4*M*Z)) := by
  have hEA : E ∣ A := (dvd_mul_right E 2).trans ((dvd_mul_right (E*2) D).trans hdiv)
  have hDA : D ∣ A := (dvd_mul_left _ _).trans hdiv
  have hE2A : E*2 ∣ A := (dvd_mul_right _ _).trans hdiv
  have ht : GridBound A K (2 : ℚ) := ⟨Denom.natCast 2 A,by exact_mod_cast h2⟩
  have hew := gridWidth_of (he.mono hEA hM) hA
  unfold normalizedStep
  refine (widthBounded_ask _ (.const 2) (gridWidth_of ht hA) rfl).bind fun two htwo => ?_
  subst two
  refine (widthBounded_ask _ (.div e.amount 2) ⟨hew,gridWidth_of ht hA⟩ rfl).bind fun w hw => ?_
  subst w
  have hhalf : GridBound (E*2) M (e.amount/2) := by
    refine ⟨he.1.div_nat 2, ?_⟩
    rw [abs_div, abs_of_nonneg (by norm_num : (0:ℚ) ≤ 2)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans he.2
  have hZ' : Z ≤ K := by omega
  refine (widthBounded_ask _ (.sub (p e.head) (p e.tail))
    ⟨gridWidth_of ((hp e.head).mono hDA hZ') hA,
      gridWidth_of ((hp e.tail).mono hDA hZ') hA⟩ rfl).bind fun dif hdif => ?_
  subst dif
  have hdiff : GridBound D (2*Z) (p e.head-p e.tail) := by
    simpa [two_mul] using (hp e.head).sub (hp e.tail)
  refine (widthBounded_ask _ (.mul (e.amount/2) (p e.head-p e.tail))
    ⟨gridWidth_of (hhalf.mono hE2A hM) hA,
      gridWidth_of (hdiff.mono hDA hZ) hA⟩ rfl).bind fun δ hδ => ?_
  subst δ
  let delta := (e.amount/2)*(p e.head-p e.tail)
  have hδ : GridBound A (2*M*Z) delta := (hhalf.mul hdiff).mono hdiv (by ring_nf; rfl)
  have hK1 : N+2*M*Z ≤ K := by
    have hh : 2*M*Z ≤ 4*M*Z := by gcongr <;> omega
    omega
  refine (gridAdd (hv e.tail) hδ hA hK1).bind fun x hx => ?_
  have hnext := (hv.mono (by omega : N ≤ N+2*M*Z)).set e.tail hx
  refine (gridSub (hnext e.head) hδ hA (by
    have h : N+2*M*Z+2*M*Z = N+4*M*Z := by ring
    rw [h]; exact hK)).bind fun y hy => RatBounded.pure ?_
  have hEq : N+2*M*Z+2*M*Z = N+4*M*Z := by ring
  rw [← hEq]
  exact (hnext.mono (by omega : N+2*M*Z ≤ N+2*M*Z+2*M*Z)).set e.head hy

end BlockFlow.Impl.Projection
