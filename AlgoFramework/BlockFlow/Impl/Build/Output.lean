import BlockFlow.Impl.Build.Tables
import Engine.Library.IndexRows

/-!
# Array-backed saddle-system output

Freeze every sparse row, every sorted column and every prefix table
once. The dependent length fields use stored array sizes. Later reads
therefore need no list traversals.
-/

namespace BlockFlow.Impl.Build

open Engine BlockFlow.Spec

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

variable (zero lo : V) (coefs : Fin (m + (m + J)) → V × V × V)
    (f0 : Fin (m + (m + K)) → V) (g : Fin (L + J) → V)

def output (rows : IndexRows.Table (Fin (L + J) × V × V) (m + (m + J)))
    (cols : IndexRows.Table (Fin (m + (m + K)) × V) (L + J))
    (pre : IndexRows.Table V (L + J)) :
    SysData V (m + (m + J)) (L + J) (m + (m + K)) × FCoefs V (m + (m + J)) :=
  ({ coord := l3a_coordOfBlock x
     rowLen := IndexRows.length rows
     rowCol := fun c i => (IndexRows.get rows c i).1
     rowVal := fun c i => (IndexRows.get rows c i).2.1
     rowAbs := fun c i => (IndexRows.get rows c i).2.2
     colLen := IndexRows.length cols
     colBlk := fun j i => (IndexRows.get cols j i).1
     colPre := fun j i => IndexRows.getD pre j i.val zero
     g := g
     F0 := f0
     lo := fun _ => lo
     mu := x.mu },
   (fun c => (coefs c).1), (fun c => (coefs c).2.1), fun c => (coefs c).2.2)

-- Sketch: Rewrite the optional prefix lookup, then identify all
-- bounded reads at their common dependent lengths.
theorem output_eq (rows : IndexRows.Table (Fin (L + J) × V × V) (m + (m + J)))
    (cols : IndexRows.Table (Fin (m + (m + K)) × V) (L + J))
    (pre : IndexRows.Table V (L + J)) :
    output x zero lo coefs f0 g rows cols pre =
      l3a_mkOut x zero lo coefs f0 g (IndexRows.view rows) (IndexRows.view cols)
        (IndexRows.view pre) := by
  simp only [output, l3a_mkOut, IndexRows.getD_view]
  rfl

-- Sketch: Pack the three tables once, retaining every exposed field.
theorem pack_eq (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
    (pre : Fin (L + J) → List V) :
    output x zero lo coefs f0 g (IndexRows.pack rows) (IndexRows.pack cols)
        (IndexRows.pack pre) = l3a_mkOut x zero lo coefs f0 g rows cols pre := by
  rw [output_eq, IndexRows.view_pack, IndexRows.view_pack, IndexRows.view_pack]

end BlockFlow.Impl.Build
