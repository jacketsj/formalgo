import BlockFlow.Impl.Projection.ReplayUpdateWidth

/-! A uniformly larger public replay width is transparent.
Select a mathematical mass envelope with the prescribed
ceiling logarithm, then apply the same sparse accumulation
proof. The runtime retains the supplied guard cap. -/

namespace BlockFlow.Impl.Projection.ReplayWords

open Engine Engine.RationalWords BlockFlow.Approx BlockFlow.Spec BlockFlow.Gen

variable {n D E F L M R Z : Nat}

-- Sketch: Every integer-grid value covered by the original
-- guard is also covered by the enlarged mass envelope.
-- Its width is exactly the supplied uniform width, so the
-- existing exact update theorem applies with that cap.
set_option maxHeartbeats 1500000 in
theorem guarded_update_at (width : Nat) (hw : guardWidth D E F L M R Z ≤ width) (d p : Fin n → ℚ) (es : List (Edge ℚ n))
    (hd : ∀ i, GridBound D L (d i)) (hp : ∀ i, GridBound F Z (p i))
    (he : ∀ e ∈ es, GridBound E M e.amount) (hlen : es.length ≤ R)
    (hD : 0 < D) (hE : 0 < E) (hF : 0 < F) (hZ : 1 ≤ Z) :
    ∃ out, evalRat (normalizedUpdateM (fun a => pure (gridFloorRat F a)) d p es) = some out ∧
      ReplayUpdate.output (updateSource width F d p es) =
        (1,List.ofFn (encode ∘ out)) := by
  let A := replayGrid D E F
  let K₀ := mass L M R Z
  let K' := guardMass D E F L M R Z
  let K := 2^(width-Nat.clog 2 A-1)
  let w₀ := gridWidth A K₀
  let w := gridWidth A K
  have hw' : Nat.clog 2 A+Nat.clog 2 K'+1 ≤ width := hw
  have hK' : K' ≤ K := (Nat.le_pow_clog (by decide) K').trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hwEq : w=width := by
    unfold w gridWidth K
    rw [Nat.clog_pow 2 _ (by decide)]
    omega
  rw [← hwEq]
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
  have hK₀ : K₀ ≤ K := (show K₀ ≤ K' by
    change K₀ ≤ K₀+2^(finalWidth D E F L M R Z)
    exact Nat.le_add_right _ _).trans hK'
  have hwide : 2*w₀+2*Nat.clog 2 F+6 ≤ w :=
    (finalWidth_le D E F L M R Z).trans (hw.trans_eq hwEq.symm)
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
