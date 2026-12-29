import BlockFlow.Spec.Eval

/-! # Additive indexed writes and linear pairing

Adjoint writes accumulate on their current value, including repeated
writes to the same index. These elementary pairing identities do
not require disjoint destinations.
-/
namespace BlockFlow.Applications.Circuit.Reverse

open Engine BlockFlow.Spec
open scoped BigOperators

variable {n : ℕ} {V : Type}

def addAtM (v : Vector V n) (i : Fin n) (a : V) : Method (OpRet V) (Vector V n) := do
  let z ← Method.ask (R := OpRet V) (.add v[i.val] a)
  pure (v.set i.val z)

def subAtM (v : Vector V n) (i : Fin n) (a : V) : Method (OpRet V) (Vector V n) := do
  let z ← Method.ask (R := OpRet V) (.sub v[i.val] a)
  pure (v.set i.val z)

noncomputable def dot (v : Vector ℝ n) (h : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, v[i.val] * h i

theorem dot_set (v : Vector ℝ n) (h : Fin n → ℝ) (i : Fin n) (a : ℝ) :
    dot (v.set i.val a) h = dot v h + (a - v[i.val]) * h i := by
  classical
  unfold dot
  rw [← Finset.sum_erase_add _ (fun j : Fin n => (v.set i.val a)[j.val] * h j)
    (Finset.mem_univ i),← Finset.sum_erase_add _ (fun j : Fin n => v[j.val] * h j)
    (Finset.mem_univ i)]
  have hs : ∑ j ∈ Finset.univ.erase i, (v.set i.val a)[j.val] * h j =
      ∑ j ∈ Finset.univ.erase i, v[j.val] * h j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Vector.getElem_set_ne _ _ (fun he => (Finset.ne_of_mem_erase hj) (Fin.ext he.symm))]
  rw [hs,Vector.getElem_set_self]
  ring

theorem dot_addAtM (v : Vector ℝ n) (h : Fin n → ℝ) (i : Fin n) (a : ℝ) :
    dot (evalExact (addAtM v i a)) h = dot v h + a * h i := by
  simp only [addAtM,evalExact_bind,evalExact_ask,evalExact_pure,evalOp,dot_set]
  ring

theorem dot_subAtM (v : Vector ℝ n) (h : Fin n → ℝ) (i : Fin n) (a : ℝ) :
    dot (evalExact (subAtM v i a)) h = dot v h - a * h i := by
  simp only [subAtM,evalExact_bind,evalExact_ask,evalExact_pure,evalOp,dot_set]
  ring

theorem addAtM_work (v : Vector V n) (i : Fin n) (a : V) (hCost : ℕ) :
    (addAtM v i a).Within (opFee hCost) 1 :=
  (Method.within_ask _ _).bind (m := 0) fun _ => Method.within_pure _ _

theorem subAtM_work (v : Vector V n) (i : Fin n) (a : V) (hCost : ℕ) :
    (subAtM v i a).Within (opFee hCost) 1 :=
  (Method.within_ask _ _).bind (m := 0) fun _ => Method.within_pure _ _

theorem dot_pop (v : Vector ℝ (n + 1)) (h : Fin (n + 1) → ℝ) :
    dot v h = dot v.pop (fun i => h i.castSucc) + v[n] * h (Fin.last n) := by
  unfold dot
  rw [Fin.sum_univ_castSucc]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg (fun z => z * h i.castSucc)
    (Vector.getElem_pop' (xs := v) (i := i.val) i.isLt).symm

theorem dot_zero (h : Fin n → ℝ) :
    dot (Vector.replicate n 0) h = 0 := by simp [dot]

theorem dot_seed (h : Fin n → ℝ) (i : Fin n) :
    dot ((Vector.replicate n 0).set i.val 1) h = h i := by
  rw [dot_set,dot_zero]
  simp

end BlockFlow.Applications.Circuit.Reverse
