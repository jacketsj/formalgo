import Engine.MethodListFold
import Mathlib.Logic.Function.Basic

/-!
# Indexed output of a sequential method

A vector of results replaces the chain of functional updates. The
equation is an equality of methods, so it preserves all requests,
including their order and dependencies on earlier replies.
-/

namespace Engine.Method

variable {n : ℕ} {α Q : Type} {R : Q → Type}

/-- Expose the finished vector as a function. -/
def readVector (a : Vector α n) (i : Fin n) : α := a[i.val]

/-- Process the listed indices in order, writing a slot after each reply. -/
def gatherFrom (f : Fin n → Method R α) (l : List (Fin n)) (a : Vector α n) :
    Method R (Fin n → α) := do
  let v ← l.foldlM (fun t i => do
    let x ← f i
    pure (t.set i.val x)) a
  pure (readVector v)

-- Sketch: A read at a different key ignores the replacement.
theorem readVector_set (a : Vector α n) (i : Fin n) (x : α) :
    readVector (a.set i.val x) = Function.update (readVector a) i x := by
  funext j
  simp only [readVector, Vector.getElem_set, Fin.val_inj, Function.update_apply]
  by_cases h : i = j
  · subst j; simp
  · simp [h, Ne.symm h]

-- Sketch: Reassociate binds so both executions ask the same question.
-- The two seeds for the remaining fold agree at every slot.
theorem gatherFrom_eq (f : Fin n → Method R α) (l : List (Fin n)) (a : Vector α n) :
    gatherFrom f l a =
      l.foldlM (fun t i => do
        let x ← f i
        pure (Function.update t i x)) (readVector a) := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    unfold gatherFrom at *
    simp only [List.foldlM_cons, bind_assoc, pure_bind, ih, readVector_set]

/-- Compute one value for each index, in ascending order. -/
def gather [Inhabited α] (f : Fin n → Method R α) : Method R (Fin n → α) :=
  gatherFrom f (List.finRange n) (Vector.replicate n default)

-- Sketch: The replicated seed implements the constant initial function.
theorem gather_eq [Inhabited α] (f : Fin n → Method R α) :
    gather f = (List.finRange n).foldlM (fun t i => do
        let x ← f i
        pure (Function.update t i x)) (fun _ => default) := by
  rw [gather, gatherFrom_eq]
  congr 1
  funext i
  simp [readVector]

end Engine.Method
