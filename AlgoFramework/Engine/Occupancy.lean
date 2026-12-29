import Engine.Weight
import Engine.Decrease

namespace Engine.Access

def occupied := totalWeight (fun x => if x = 0 then 0 else 1)

/-- A local balance equation, also valid for absent keys and repeated writes. -/
theorem occupied_write (a : Array ℕ) (i v : ℕ) :
    (occupied (a.setIfInBounds i v) : ℤ) = (occupied a : ℤ) +
      (if i < a.size ∧ v ≠ 0 then 1 else 0) - (if cell a i = 0 then 0 else 1) := by
  unfold occupied
  have h := weight_write (fun x => if x = 0 then 0 else 1) a i v
  by_cases hi : i < a.size
  · by_cases hv : v = 0 <;> by_cases hc : cell a i = 0 <;> simp [hi, hv, hc] at h ⊢ <;> omega
  · have hc : cell a i = 0 := by simp [cell, hi]
    simp [hi, hc, Array.setIfInBounds]

theorem Traversal.byOccupancy (p : Traversal) (K : ℕ)
    (start : ∀ n i x a, (occupied ((p.start n i x).run a).2 : ℤ) ≤ occupied a + (K : ℤ))
    (step : ∀ n i x a, i ≠ 0 → let r := (p.step n i x).run a;
      (occupied r.2 : ℤ) ≤ occupied a + (K : ℤ) ∧
      (r.1 ≠ 0 → (occupied r.2 : ℤ) < occupied a))
    (finish : ∀ n i x a, (occupied ((p.finish n i x).run a).2 : ℤ) ≤ occupied a + (K : ℤ)) :
    p.Linear := by
  apply p.byProgress occupied K
  · intro n
    simp [occupied]
  · intro n i x a
    have := start n i x a
    omega
  · intro n i x a hi
    obtain ⟨hle, hlt⟩ := step n i x a hi
    exact ⟨by omega, fun h => by have := hlt h; omega⟩
  · intro n i x a
    have := finish n i x a
    omega

end Engine.Access
