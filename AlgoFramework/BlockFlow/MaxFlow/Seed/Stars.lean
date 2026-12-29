import BlockFlow.MaxFlow.Start.Stars
import BlockFlow.MaxFlow.Seed.Incidence

/-!
# Auxiliary starting values from unsigned totals

A positive part is unsigned subtraction. The extra unit of flow
is encoded as two at the shared denominator. For the terminal
bypasses, keep the positive and negative parts of the comparison
separate until the last subtraction.
-/

namespace BlockFlow.MaxFlow.Seed

open Engine Engine.Library

variable (P : Input) (F : Nat)

-- Sketch: Split at the truncation point of unsigned subtraction.
theorem positive (x y : Nat) (z : ℝ) (h : (x : ℝ) - y = 2 * z) :
    ((x - y + 2 : Nat) : ℝ) = 2 * (max z 0 + 1) := by
  by_cases hxy : y ≤ x
  · have h' : (y : ℝ) ≤ x := by exact_mod_cast hxy
    rw [Nat.cast_add, Nat.cast_sub hxy, max_eq_left (by linarith : 0 ≤ z)]
    norm_num
    linarith
  · have h' : (x : ℝ) ≤ y := by exact_mod_cast (by omega : x ≤ y)
    rw [Nat.sub_eq_zero_of_le (by omega : x ≤ y), max_eq_right (by linarith : z ≤ 0)]
    norm_num

-- Sketch: Exchange outgoing and incoming for the negative imbalance.
theorem fromSource_eq (v : Fin P.n) :
    (fromSource (state P F) v.val : ℝ) = 2 * P.inVal v := by
  change (↑(if v.val = P.s.val ∨ v.val = P.t.val then 2
    else outgoing (state P F) v.val - incoming (state P F) v.val + 2 : Nat) : ℝ) = _
  simp only [Input.inVal, Fin.val_inj]
  split
  · norm_num
  · apply positive
    linarith [imbalance P F v]
-- Sketch: Use the positive imbalance directly for the sink star.
theorem toSink_eq (v : Fin P.n) :
    (toSink (state P F) v.val : ℝ) = 2 * P.outVal v := by
  change (↑(if v.val = P.s.val ∨ v.val = P.t.val then 2
    else incoming (state P F) v.val - outgoing (state P F) v.val + 2 : Nat) : ℝ) = _
  simp only [Input.outVal, Fin.val_inj]
  split
  · norm_num
  · apply positive
    linarith [imbalance P F v]

-- Sketch: Sum over the non-sink positions of the second star.
theorem stars_eq :
    (stars (state P F) : ℝ) = 2 * ∑ v with v ≠ P.t, P.outVal v := by
  have h : stars (state P F) =
      ∑ v : Fin P.n, if v = P.t then 0 else toSink (state P F) v.val := by
    refine Check.fold_sum (addStar (state P F)) id (fun _ => True)
      (fun v : Fin P.n => if v = P.t then 0 else toSink (state P F) v.val)
      (by simp) ?_ 0 trivial rfl
    intro a _ v
    change a + (if v.val = P.t.val then _ else _) = _
    simp [Fin.val_inj]
  rw [h, Finset.mul_sum, Finset.sum_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v = P.t <;> simp [hv, toSink_eq]

-- Sketch: Collect the terminal imbalance, the incident star flow
-- and one unit from the source star before comparing with F.
theorem difference :
    (Seed.over (prepare (Check.graph P,F)) : ℝ) - Seed.under (prepare (Check.graph P,F)) =
      2 * (P.preT - F) := by
  change ((incoming (state P F) P.t.val + stars (state P F) + 2 : Nat) : ℝ) -
    ((outgoing (state P F) P.t.val + 2 * F : Nat) : ℝ) = _
  push_cast
  unfold Input.preT
  linarith [imbalance P F P.t, stars_eq P F]

-- Sketch: Separate the two star ranges from the two bypass positions.
-- The latter use opposite differences of the same unsigned totals.
theorem auxFlow_eq (k : Fin (2 * P.n + 2)) :
    (auxFlow (prepare (Check.graph P,F)) k.val : ℝ) = 2 * P.auxStart F k := by
  let z := prepare (Check.graph P,F)
  change (↑(if k.val < P.n then fromSource (state P F) k.val
    else if k.val < 2 * P.n then toSink (state P F) (k.val - P.n)
    else if k.val = 2 * P.n then Seed.under z - Seed.over z + 2 else Seed.over z - Seed.under z + 2 : Nat) : ℝ) = _
  unfold Input.auxStart
  split_ifs with h h' hh
  · exact fromSource_eq P F ⟨k.val, h⟩
  · exact toSink_eq P F ⟨k.val - P.n, by omega⟩
  · apply positive
    dsimp [z]
    linarith [difference P F]
  · exact positive _ _ _ (difference P F)

end BlockFlow.MaxFlow.Seed
