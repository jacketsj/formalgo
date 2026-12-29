import BlockFlow.Approx.AuxList

/-!
# Restricting a global sparse family to one packed auxiliary graph

Each nonempty restricted cut keeps its identity as a row, even if
two rows become equal. Add one singleton for each auxiliary terminal
and for the optional collapsed exterior vertex.
-/

namespace BlockFlow.Approx.PackedCuts

open BlockFlow.Gen.CutCoords

variable {n k : ℕ}

/-- Restrict first, then translate active labels and lift into the auxiliary graph. -/
def lift (A : Finset (Fin n)) (pack : Fin n → Fin k) (C : Finset (Fin n)) :=
  ((C ∩ A).image pack).map (Fin.castAddEmb 3)

/-- The contract of a local cut list, including sizes with multiplicity. -/
structure Valid (cuts : List (Finset (Fin n))) (A : Finset (Fin n))
    (pack : Fin n → Fin k) (localA : Finset (Fin k)) (L : ℕ)
    (out : List (Finset (Fin (k + 3)))) : Prop where
  mem (D : Finset (Fin (k + 3))) :
    D ∈ out ↔ D.Nonempty ∧ ((∃ C ∈ cuts, lift A pack C = D) ∨ D ∈ auxSingletons localA)
  overlap : Overlap out (L + 1)
  cover : ∀ v : Fin (k + 3), {v} ∈ out
  nonempty : ∀ D ∈ out, D.Nonempty
  total : (∑ i, (out.get i).card) ≤ L * A.card + 4
  length : out.length ≤ L * A.card + 4

end BlockFlow.Approx.PackedCuts
