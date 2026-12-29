import Engine.FixedGrid

/-! Directed integer rounding on the signed natural representation.
The floor quotient uses only canonical natural differences and one
natural division. Unlike the truncating fractional conversion, a
negative noninteger quotient rounds down. -/

namespace Engine.FixedGrid

/-- Signed integer interpretation of the two natural words. -/
def integer (p : Parts) : ℤ := (p.1:ℤ)-p.2

/-- Exact downward integer division, including a zero divisor in
the same total convention used by natural and integer division. -/
def floorParts (p : Parts) (d : ℕ) : Parts :=
  if d=0 then (0,0)
  else if p.2≤p.1 then ((p.1-p.2)/d,0)
  else (0,(p.2-p.1-1)/d+1)

/-- Floor division on raw signed parts agrees with integer Euclidean
division at every natural divisor. -/
-- Sketch: Nonnegative differences reduce to natural division.
-- A strictly negative difference is one less than a negated
-- natural number; the negSucc division identity gives its floor.
theorem integer_floorParts (p : Parts) (d : ℕ) :
    integer (floorParts p d)=integer p/(d:ℤ) := by
  unfold floorParts integer
  split
  · rename_i hd
    simp [hd]
  · rename_i hd
    split
    · rename_i hp
      simp [Int.natCast_ediv,Int.natCast_sub hp]
    · rename_i hp
      have h : (p.1:ℤ)-p.2=Int.negSucc (p.2-p.1-1) := by
        rw [Int.negSucc_eq,Int.natCast_sub,Int.natCast_sub] <;> omega
      rw [h,Int.negSucc_ediv _ (by exact_mod_cast (Nat.pos_of_ne_zero hd))]
      simp [Int.natCast_ediv]
      rfl

-- Sketch: Each branch stores only one nonzero sign part.
theorem floorParts_canonical (p : Parts) (d : ℕ) : canonical (floorParts p d) := by
  unfold floorParts
  split
  · simp [canonical]
  · split <;> simp [canonical]

-- Sketch: Product of natural scaled words distributes across
-- the signed difference exactly.
theorem integer_scale (s : ℕ) (p : Parts) :
    integer (scale s p)=(s:ℤ)*integer p := by
  simp only [integer,scale,Int.natCast_mul]
  ring

-- Sketch: The normalized difference retains the mathematical
-- signed integer difference.
theorem integer_sub (p q : Parts) : integer (sub p q)=integer p-integer q := by
  apply Int.cast_injective (α:=ℝ)
  simpa [integer,raw] using raw_sub p q

end Engine.FixedGrid
