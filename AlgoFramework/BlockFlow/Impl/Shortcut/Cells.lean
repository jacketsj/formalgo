import Engine.MethodGather
import Mathlib.Data.Fin.Basic

/-!
# Indexed vertex cells for the opaque shortcut service

A vertex embedding addresses a finite vector. Reads and updates use the
index directly, and injectivity proves that an update changes exactly
its intended logical coordinate. The degree, active, and adjacency
tables can share this indexing without linear searches over vertices.
-/

namespace BlockFlow.Impl.Shortcut

variable {V A : Type} {k : ℕ}

/-- Read the addressed vector cell of a vertex. -/
def readCell (idx : V ↪ Fin k) (a : Vector A k) (v : V) : A := a[(idx v).val]

/-- Write one addressed vector cell. -/
def writeCell (idx : V ↪ Fin k) (a : Vector A k) (v : V) (x : A) : Vector A k :=
  a.set (idx v).val x

-- Sketch: Injectivity of the index converts equality of indices to equality
-- of their vertices. A single vector write yields the logical function update.
theorem readCell_write [DecidableEq V] (idx : V ↪ Fin k) (a : Vector A k) (v : V) (x : A) :
    readCell idx (writeCell idx a v x) = Function.update (readCell idx a) v x := by
  funext w
  unfold readCell writeCell
  rw [Vector.getElem_set]
  by_cases h : w = v
  · subst w; simp
  · have hi : (idx v).val ≠ (idx w).val :=
      fun he => h (idx.injective (Fin.ext he.symm))
    simp [hi, Function.update_of_ne h]

-- Sketch: Every address in a replicated vector has its replicated value.
theorem readCell_replicate (idx : V ↪ Fin k) (x : A) :
    readCell idx (Vector.replicate k x) = fun _ => x := by
  funext v
  exact Vector.getElem_replicate _

end BlockFlow.Impl.Shortcut
