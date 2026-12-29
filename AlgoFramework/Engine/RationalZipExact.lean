import Engine.RationalZipFold

/-!
# Pointwise correctness for aligned guarded rational operations

The caller supplies a single successful local reply for each index.
This covers any scalar tag, and makes no assumption on relations
among distinct cells of either column.
-/

namespace Engine.RationalWords.ZipFold

variable {n cap tag : Nat} (a b c : Fin n → Words)

def table (a c : Fin n → Words) (k : Nat) :=
  List.ofFn (fun j => if j.val < k then c j else a j)

-- Sketch: Cells below the cursor have already been updated. The
-- next request reads the untouched left operand and the aligned right.
theorem advance (h : ∀ i, Guard.run (cap, tag, a i, b i) = Service.scalar (c i))
    {k : Nat} (hk : k < n) :
    ScatterFold.step term (cap,n,tag,List.ofFn b) (1,table a c k) k =
      (1,table a c (k+1)) := by
  let i : Fin n := ⟨k,hk⟩
  have hl : ScatterFold.read (table a c k) k = a i := by
    simp [ScatterFold.read,table,i,hk]
  have hr : ScatterFold.read (List.ofFn b) k = b i := by
    simp [ScatterFold.read,i,hk]
  unfold ScatterFold.step ScatterFold.request term
  dsimp only
  rw [hl,hr,h]
  change (1,(table a c k).set k (c i)) = _
  congr 1
  apply List.ext_getElem
  · simp [table]
  · intro j hj hj'
    by_cases hje : j = k
    · subst j
      simp [table,i]
    · have he : j ≤ k ↔ j < k := by omega
      rw [List.getElem_set_ne (Ne.symm hje)]
      simp [table,he]

-- Sketch: Induct on the length of the visited range and specialize
-- to the complete table. No successful cell clears the live flag.
theorem output_of_run (h : ∀ i, Guard.run (cap, tag, a i, b i) = Service.scalar (c i)) :
    (output ((cap,n,tag,List.ofFn b),1,List.ofFn a)).2 = (1,List.ofFn c) := by
  let step := ScatterFold.step term (cap,n,tag,List.ofFn b)
  have hf (k : Nat) (hk : k ≤ n) :
      (List.range k).foldl step (1,List.ofFn a) = (1,table a c k) := by
    induction k with
    | zero => simp [table]
    | succ k ih =>
      have hk' : k < n := hk
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih hk'.le]
      exact advance a b c h hk'
  change (List.range n).foldl step (1,List.ofFn a) = _
  simpa [table] using hf n le_rfl

end Engine.RationalWords.ZipFold
