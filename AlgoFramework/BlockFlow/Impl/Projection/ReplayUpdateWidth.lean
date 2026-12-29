import BlockFlow.Impl.Projection.ReplayUpdateLink
import BlockFlow.Impl.Projection.RationalUpdateBound
import BlockFlow.Impl.Projection.RationalFloorWidth

/-! # Public guard width for a physical projection update

The same degree, matching, and coordinate grids as in the
original replay control every sparse accumulation. The physical
guard additionally covers the completed normalization and its
rounded result. The enlargement is additive in bit lengths.
-/

namespace BlockFlow.Impl.Projection.ReplayWords

open Engine Engine.RationalWords BlockFlow.Approx BlockFlow.Spec BlockFlow.Gen

variable {n D E F L M R Z : Nat}

def mass (L M R Z : Nat) : Nat := replayMass L M (R+1)*Z

def baseWidth (D E F L M R Z : Nat) : Nat :=
  gridWidth (replayGrid D E F) (mass L M R Z)

def finalWidth (D E F L M R Z : Nat) : Nat :=
  2*baseWidth D E F L M R Z+2*Nat.clog 2 F+6

def guardMass (D E F L M R Z : Nat) : Nat :=
  mass L M R Z+2^(finalWidth D E F L M R Z)

def guardWidth (D E F L M R Z : Nat) : Nat :=
  gridWidth (replayGrid D E F) (guardMass D E F L M R Z)

-- Sketch: The larger integer cap contains the target dyadic
-- power, so its ceiling logarithm covers the final result width.
theorem finalWidth_le (D E F L M R Z : Nat) :
    finalWidth D E F L M R Z ≤ guardWidth D E F L M R Z := by
  have h : 2^(finalWidth D E F L M R Z) ≤ guardMass D E F L M R Z := by
    unfold guardMass
    omega
  have hlog := Nat.clog_mono_right 2 h
  rw [Nat.clog_pow 2 _ (by decide)] at hlog
  unfold guardWidth gridWidth
  omega

-- Sketch: The original mass is bounded by the public base width,
-- and adding the final-width power costs one more ceiling-log bit.
theorem guardWidth_upper (D E F L M R Z : Nat) :
    guardWidth D E F L M R Z ≤ Nat.clog 2 (replayGrid D E F)+
      finalWidth D E F L M R Z+2 := by
  let w := finalWidth D E F L M R Z
  have hm : mass L M R Z ≤ 2^w := by
    refine (Nat.le_pow_clog (by decide : 1 < 2) (mass L M R Z)).trans ?_
    apply Nat.pow_le_pow_right (by decide)
    unfold w finalWidth baseWidth gridWidth
    omega
  have hK : guardMass D E F L M R Z ≤ 2^(w+1) := by
    unfold guardMass
    rw [pow_succ]
    change mass L M R Z+2^w ≤ 2^w*2
    omega
  have hlog := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hK
  unfold guardWidth gridWidth
  unfold w at hlog
  omega

-- Sketch: The original common-grid replay proof bounds the
-- base product and each delta. Their prefix magnitude is below
-- the physical mass bound. One final division and floor use
-- the enlarged width, so every guard succeeds.
set_option maxHeartbeats 1000000 in
theorem guarded_update_exact (d p : Fin n → ℚ) (es : List (Edge ℚ n))
    (hd : ∀ i, GridBound D L (d i)) (hp : ∀ i, GridBound F Z (p i))
    (he : ∀ e ∈ es, GridBound E M e.amount) (hlen : es.length ≤ R)
    (hD : 0 < D) (hE : 0 < E) (hF : 0 < F) (hZ : 1 ≤ Z) :
    ∃ out, evalRat (normalizedUpdateM (fun a => pure (gridFloorRat F a)) d p es) = some out ∧
      ReplayUpdate.output (updateSource (guardWidth D E F L M R Z) F d p es) =
        (1,List.ofFn (encode ∘ out)) := by
  let A := replayGrid D E F
  let K₀ := mass L M R Z
  let K := guardMass D E F L M R Z
  let w₀ := gridWidth A K₀
  let w := gridWidth A K
  have hA : 0 < A := by unfold A replayGrid; positivity
  have hdiv : E*2*F ∣ A := dvd_mul_right _ _
  have hDvd : D ∣ A := dvd_mul_left _ _
  have hFvd : F ∣ A := (dvd_mul_left _ _).trans hdiv
  have hEvd : E ∣ A := (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans hdiv)
  have hbasevd : F*D ∣ A := by
    unfold A replayGrid
    rw [show E*2*F*D = (E*2)*(F*D) by ring]
    exact dvd_mul_left _ _
  have hL : L ≤ K₀ := by
    have h : L ≤ replayMass L M (R+1) := by unfold replayMass; omega
    exact h.trans (Nat.le_mul_of_pos_right _ hZ)
  have hM : M ≤ K₀ := by
    have h : M ≤ replayMass L M (R+1) := by unfold replayMass; omega
    exact h.trans (Nat.le_mul_of_pos_right _ hZ)
  have hZ₂ : 2*Z ≤ K₀ := by
    apply Nat.mul_le_mul_right
    unfold replayMass
    omega
  have hprod : 2*M*Z ≤ K₀ := by
    apply Nat.mul_le_mul_right
    unfold replayMass
    have h := Nat.le_mul_of_pos_right (4*M) (show 0 < R+1 by omega)
    omega
  have hprefix : L*Z+es.length*(2*(2*M*Z)) ≤ K₀ := by
    have h := Nat.mul_le_mul_right (2*(2*M*Z)) hlen
    calc
      _ ≤ L*Z+R*(2*(2*M*Z)) := Nat.add_le_add_left h _
      _ = (L+4*M*R)*Z := by ring
      _ ≤ K₀ := by
        unfold K₀ mass replayMass
        apply Nat.mul_le_mul_right
        rw [Nat.mul_succ]
        omega
  have hK₀ : K₀ ≤ K := by
    change K₀ ≤ K₀ + 2^(finalWidth D E F L M R Z)
    exact Nat.le_add_right _ _
  have hwide : 2*w₀+2*Nat.clog 2 F+6 ≤ w :=
    finalWidth_le D E F L M R Z
  have hwsub : w₀ ≤ w-1 := by omega
  apply update_exact (A := A) (J := L*Z) (M := 2*M*Z) (K := K) d p es hA
    (hprefix.trans hK₀)
  · intro i
    exact ((hp i).mul (hd i)).mono hbasevd (by rw [Nat.mul_comm Z L])
  · intro e hem
    exact (delta_grid p e hp (he e hem)).mono hdiv le_rfl
  · intro i
    exact (gridWidth_of ((hp i).mono hFvd (by omega : Z ≤ K₀)) hA).mono hwsub
  · intro i
    exact (gridWidth_of ((hd i).mono hDvd hL) hA).mono (by omega)
  · intro e hem
    have hh : GridBound F (2*Z) (p e.head-p e.tail) := by
      simpa [two_mul] using (hp e.head).sub (hp e.tail)
    exact ⟨(gridWidth_of ((he e hem).mono hEvd hM) hA).mono hwsub,
      (gridWidth_of (hh.mono hFvd hZ₂) hA).mono hwsub,
      (gridWidth_of ((delta_grid p e hp (he e hem)).mono hdiv hprod) hA).mono hwsub⟩
  · intro i a ha
    have ha' := gridWidth_of (ha.mono dvd_rfl hprefix) hA
    have hd' := gridWidth_of ((hd i).mono hDvd hL) hA
    have hq : RatWidth (2*w₀) (a/d i) := by
      rw [div_eq_mul_inv]
      exact (ha'.mul_tight hd'.inv).mono (by omega)
    have hf := (gridFloorRat_temporary_width F hq (Nat.le_pow_clog (by decide) F)).2.2
    exact ⟨hq.mono (by omega),hf.mono (by omega)⟩

end BlockFlow.Impl.Projection.ReplayWords
