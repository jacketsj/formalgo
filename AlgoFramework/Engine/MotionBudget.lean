import Engine.FamilyBudget
import Engine.GeometricBudget

/-! Additive progress on real-valued markers bounds the number of
charged events. Different markers may account for different events
along the same underlying trajectory. -/
namespace Engine.Dynamics.Tracks

open scoped BigOperators

variable {I S O J : Type*} {d : Dynamics S O} {init : I → S}
  {P : I → Nat → S → Prop} {tracked : S → S → Nat}

/-- Every unit of fee requires a positive amount of forward motion.
Zero-fee edges must still preserve or increase the marker. The
integrality of the fee gives the exact floor of the available motion. -/
theorem motion (h : d.Tracks init P tracked) (fee : S → S → Nat)
    (marker : I → S → ℝ) (lower upper δ : I → ℝ)
    (positive : ∀ i, 0 < δ i)
    (start : ∀ i, lower i ≤ marker i (init i))
    (bound : ∀ i n s, P i n s → marker i s ≤ upper i)
    (advance : ∀ i n s t, P i n s → d.step s t →
      (fee s t : ℝ) * δ i + marker i s ≤ marker i t) :
    d.Budget init fee (fun i => ⌊(upper i - lower i) / δ i⌋₊) := by
  intro i t k path
  obtain ⟨n, prior, pay⟩ := h.telescope fee δ (fun i s => -marker i s)
    (fun i n s t hs move _ => by
      rw [nsmul_eq_mul]
      have hp := advance i n s t hs move
      linarith) path
  rw [nsmul_eq_mul] at pay
  have hl := start i
  have hu := bound i n t (h prior)
  exact Nat.le_floor ((le_div_iff₀ (positive i)).2 (by linarith))

/-- Combine a finite family of independently moving markers, with
input-dependent thresholds and charges. Each edge's fee is covered by
the weighted sum of its counts at the designated markers. -/
theorem motionFamily (h : d.Tracks init P tracked) (keys : I → Finset J)
    (weight : I → J → Nat) (charge : I → J → S → S → Nat) (fee : S → S → Nat)
    (marker : I → J → S → ℝ) (lower upper δ : I → J → ℝ)
    (positive : ∀ i j, j ∈ keys i → 0 < δ i j)
    (start : ∀ i j, j ∈ keys i → lower i j ≤ marker i j (init i))
    (bound : ∀ i j, j ∈ keys i → ∀ n s, P i n s → marker i j s ≤ upper i j)
    (advance : ∀ i j, j ∈ keys i → ∀ n s t, P i n s → d.step s t →
      (charge i j s t : ℝ) * δ i j + marker i j s ≤ marker i j t)
    (pay : ∀ i n s t, P i n s → d.step s t →
      fee s t ≤ ∑ j ∈ keys i, weight i j * charge i j s t) :
    d.Budget init fee (fun i => ∑ j ∈ keys i, weight i j * ⌊(upper i j - lower i j) / δ i j⌋₊) := by
  apply Budget.weightedFamily keys weight charge (fun i j => ⌊(upper i j - lower i j) / δ i j⌋₊)
  · intro i j hj t k path
    have one : d.Tracks (fun _ : Unit => init i) (fun _ n s => P i n s) tracked :=
      fun _ _ _ p => h p
    have b := one.motion (charge i j) (fun _ => marker i j) (fun _ => lower i j)
      (fun _ => upper i j) (fun _ => δ i j) (fun _ => positive i j hj)
      (fun _ => start i j hj) (fun _ => bound i j hj) (fun _ => advance i j hj)
    exact b (i := ()) path
  · intro i s t reach move
    obtain ⟨n, hs⟩ := h.reached reach
    exact pay i n s t hs move

end Engine.Dynamics.Tracks
