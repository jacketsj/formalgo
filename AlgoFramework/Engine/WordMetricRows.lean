import Engine.WordMetric
import Engine.RationalWords

/-!
# Word bounds for flat arrays of fixed-size records

Each list stores a length and concatenated element codes. These
estimates cover arbitrary fixed-size products and rational arrays.
-/

namespace Engine.WordMetric

open Formalgo

variable {A : Type} [Code A Nat] {n cap k : Nat}

-- Sketch: Sum the identical widths and add the list header.
theorem listLength (xs : List A) (h : ∀ a : A, (Code.encode (Value := Nat) a).length = k) :
    (Code.encode (Value := Nat) xs).length = xs.length * k + 1 := by
  change (xs.length :: xs.flatMap (Code.encode (Value := Nat))).length = _
  simp only [List.length_cons, List.length_flatMap, h, List.map_const',
    List.sum_replicate, nsmul_eq_mul, Nat.cast_id]

-- Sketch: Each entry is a value at a valid index.
theorem ofFn {f : Fin n → A} (hn : n ≤ cap) (h : ∀ i, Fits cap (f i)) :
    Fits cap (List.ofFn f) := by
  apply list (by simpa using hn)
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact h i

-- Sketch: Both signed parts are bounded by their magnitude.
theorem ratio {x : RationalWords.Words} {w : Nat} (h : SignedRatio.Fits x w)
    (hc : 2 ^ w ≤ cap) : Fits cap x :=
  prod (prod (nat ((FixedGrid.part_le_magnitude x.1).1.trans (h.num.trans hc)))
    (nat ((FixedGrid.part_le_magnitude x.1).2.trans (h.num.trans hc)))) (nat (h.den.trans hc))

end Engine.WordMetric
