import Engine.Bernoulli
import Engine.EventBounds
import Engine.GeometricBounds

/-! Convert rates per draw to confidence bounds. All counts include
repeated occurrences of the same outcome. No independence is required
between distinct predicates on a draw. -/

namespace Engine.Independent.Law

variable {Ω : Type*} [Fintype Ω] (d : Law Ω) (P : Ω → Prop) [DecidablePred P]

/-- One expected hit per block suffices to halve the chance of no hits. -/
theorem no_hits_le_halves {m : Nat} (l : Nat) (h : 1 ≤ (m : ℚ) * d.event P) :
    d.probability (m*l) (fun xs => hits P xs = 0) ≤ 1 / 2^l := by
  rw [d.no_hits P, pow_mul]
  have hb := GeometricBounds.decay (d.event_nonneg P) (d.event_le_one P) h
  simpa only [div_pow, one_pow] using pow_le_pow_left₀
    (pow_nonneg (sub_nonneg.mpr (d.event_le_one P)) m) hb l

/-- A count exceeding twice its expected upper bound has an exponential tail. -/
theorem hits_tail_le_halves {n k : Nat} (l : Nat) (h : (n : ℚ) * d.event P ≤ k) :
    d.probability n (fun xs => 2*k+l ≤ hits P xs) ≤ 1 / 2^l := by
  apply (d.hits_tail P n (2*k+l)).trans
  have hb := GeometricBounds.growth (d.event_nonneg P) h
  rw [pow_add, ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr hb) (by positivity)

end Engine.Independent.Law
