import Engine.FixedGridFloor
import Engine.Coordinates

/-! Exact integer-array interpretation of signed natural parts.
The representation is independent of any fixed-grid denominator
and therefore applies to arbitrary common-denominator routing,
integer certificates, and integral flow recovery. -/

namespace Engine.FixedGrid

/-- Canonical signed representation of an arbitrary integer. -/
def integerParts (z : ℤ) : Parts :=
  if 0 ≤ z then (z.toNat,0) else (0,(-z).toNat)

-- Sketch: Decode the sign branch using integer-to-natural conversion.
theorem integer_integerParts (z : ℤ) : integer (integerParts z)=z := by
  unfold integerParts integer
  split
  · rename_i hz
    simp [Int.toNat_of_nonneg hz]
  · rename_i hz
    have h : 0≤-z := by omega
    simp [Int.toNat_of_nonneg h]

-- Sketch: Normalized addition preserves the mathematical signed sum.
theorem integer_add (a b : Parts) : integer (add a b)=integer a+integer b := by
  apply Int.cast_injective (α:=ℝ)
  simpa [integer,raw] using raw_add a b

-- Sketch: Swapping sign parts negates the integer.
theorem integer_negate (a : Parts) : integer (negate a)=-integer a := by
  unfold integer negate
  ring

@[simp] theorem integer_zero : integer (0,0)=0 := rfl

/-- Exact integer interpretation of a fixed-length raw array. -/
structure IntVectorRep {n : ℕ} (xs : List Parts) (v : Vector ℤ n) : Prop where
  length : xs.length=n
  entry : ∀ i : Fin n, integer (Coordinates.read xs i.val)=v[i.val]

-- Sketch: Naturalizing the original vector preserves length and
-- decodes each original integer at its actual index.
theorem IntVectorRep.ofVector {n : ℕ} (v : Vector ℤ n) :
    IntVectorRep (List.ofFn (fun i : Fin n => integerParts v[i.val])) v := by
  refine ⟨by simp,?_⟩
  intro i
  simp [Coordinates.read,i.isLt,integer_integerParts]

-- Sketch: The shared indexed-write theorem and the vector update
-- semantics change precisely the same selected cell.
theorem IntVectorRep.set {n : ℕ} {xs : List Parts} {v : Vector ℤ n}
    (h : IntVectorRep xs v) (i : Fin n) (a : Parts) (b : ℤ) (ha : integer a=b) :
    IntVectorRep (xs.set i.val a) (v.set i.val b) := by
  refine ⟨by rw [List.length_set,h.length],?_⟩
  intro j
  change integer (Coordinates.vector n (xs.set i.val a) j)=_
  rw [Coordinates.vector_set h.length]
  by_cases he : j=i
  · subst j
    simpa using ha
  · have hn : i.val≠j.val := fun h => he (Fin.ext h.symm)
    simp only [he,if_false,Vector.getElem_set,hn]
    exact h.entry j

-- Sketch: A zero-initialized raw array represents a zero vector.
theorem IntVectorRep.zeros (n : ℕ) : IntVectorRep (List.replicate n (0,0)) (Vector.replicate n 0) := by
  refine ⟨by simp,?_⟩
  intro i
  simp [Coordinates.read,i.isLt]

end Engine.FixedGrid
