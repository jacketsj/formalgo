import BlockFlow.Impl.Build.Tables

/-!
# Vector gathers and initial block sums

All arrays written before the cut sweeps have explicit initial values.
The block sum accumulator also handles repeated block indices.
-/

namespace BlockFlow.Impl.Build

open Engine BlockFlow.Spec

variable {V A : Type} {N q : ℕ}

/-- Compute a table with an explicitly supplied fallback. -/
def gather (f : Fin N → Method (OpRet V) A) (init : A) :
    Method (OpRet V) (Fin N → A) :=
  Method.gatherFrom f (List.finRange N) (Vector.replicate N init)

-- Sketch: Peel the same service request and implement the functional
-- replacement with an indexed write.
theorem gatherFrom_eq (f : Fin N → Method (OpRet V) A) (is : List (Fin N))
    (a : Vector A N) :
    Method.gatherFrom f is a = l3a_buildFinArray f (Method.readVector a) is := by
  induction is generalizing a with
  | nil => rfl
  | cons i is ih =>
    unfold Method.gatherFrom at *
    simp only [List.foldlM_cons, bind_assoc, pure_bind, ih, Method.readVector_set,
      l3a_buildFinArray]

-- Sketch: Every slot initially contains the same fallback.
theorem gather_eq (f : Fin N → Method (OpRet V) A) (init : A) :
    gather f init = l3a_buildFinArray f (fun _ => init) (List.finRange N) := by
  rw [gather, gatherFrom_eq]
  have h : Method.readVector (Vector.replicate N init) = fun _ => init := by
    funext i
    simp [Method.readVector]
  rw [h]

def blocks (block : Fin N → Fin q) (vals : Fin N → V)
    (cs : List (Fin N)) (a : Vector V q) : Method (OpRet V) (Fin q → V) := do
  let s ← cs.foldlM (fun t c => do
    let v ← l3a_add t[(block c).val] (vals c)
    pure (t.set (block c).val v)) a
  pure (Method.readVector s)

-- Sketch: Read the current sum before writing the chosen slot.
theorem blocks_eq (block : Fin N → Fin q) (vals : Fin N → V)
    (cs : List (Fin N)) (a : Vector V q) :
    blocks block vals cs a = l3a_f0Loop block vals cs (Method.readVector a) := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih =>
    unfold blocks at *
    simp only [List.foldlM_cons, bind_assoc, pure_bind, ih, Method.readVector_set, l3a_f0Loop]
    rfl

end BlockFlow.Impl.Build
