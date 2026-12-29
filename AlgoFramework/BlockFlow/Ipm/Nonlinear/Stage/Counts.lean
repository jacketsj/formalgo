import BlockFlow.Ipm.Nonlinear.Stage.Fields

/-!
# Actual group multiplicity scan

Each edge contributes one unit to its stored group. The resulting
opaque scalar counts supply the barrier multiplicities of the
initial load coordinates without a separate scan for each group.
-/
namespace BlockFlow.Ipm.Nonlinear.Stage
open Engine BlockFlow.Spec Finset

/-- Increment the selected group count by the supplied unit. -/
def countStepM {V : Type} {m J : ℕ} (group : Fin m → Fin J) (one : V)
    (acc : Vector V J) (e : Fin m) : Method (OpRet V) (Vector V J) := do
  let x ← Method.ask (R := OpRet V) (.add acc[(group e).val] one)
  pure (acc.set (group e).val x)

/-- Count every group's members by one edge traversal. -/
def countsM {V : Type} {m J : ℕ} (group : Fin m → Fin J) (zero one : V) :
    Method (OpRet V) (Fin J → V) := do
  let acc ← (List.finRange m).foldlM (countStepM group one) (Vector.replicate J zero)
  pure (Method.readVector acc)

-- Sketch: A count update increments precisely its stored group.
theorem countStepM_eval {m J : ℕ} (group : Fin m → Fin J) (acc : Vector ℝ J) (e : Fin m) :
    Method.readVector (evalExact (countStepM group 1 acc e)) =
      Function.update (Method.readVector acc) (group e) (Method.readVector acc (group e)+1) := by
  simp only [countStepM,evalExact_bind,evalExact_ask,evalOp,evalExact_pure,Method.readVector_set]
  rfl

-- Sketch: Induct over the edge list, recording how many of its
-- edges belong to the queried group.
theorem countFold_eq {m J : ℕ} (group : Fin m → Fin J) (xs : List (Fin m))
    (a : Fin J → ℝ) (j : Fin J) :
    xs.foldl (fun acc e => Function.update acc (group e) (acc (group e)+1)) a j =
      a j+(xs.map (fun e => if group e=j then (1:ℝ) else 0)).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons e xs ih =>
    rw [List.foldl_cons,ih,List.map_cons,List.sum_cons]
    by_cases he : group e=j <;> simp [Function.update_apply, he, Ne.symm, add_assoc]

-- Sketch: The represented fold visits every edge exactly once;
-- its observed count is the cardinality of the corresponding fiber.
theorem countsM_eval (I : BlockInstance) : evalExact (countsM I.group (0:ℝ) 1) =
    fun j => (I.groupSize j : ℝ) := by
  unfold countsM
  simp only [evalExact_bind,evalExact_pure]
  rw [eval_fold_sim (countStepM I.group 1)
    (fun acc e => Function.update acc (I.group e) (acc (I.group e)+1))
    Method.readVector id (countStepM_eval I.group),List.map_id]
  funext j
  rw [countFold_eq]
  simp only [Method.readVector,Vector.getElem_replicate,zero_add]
  rw [← List.sum_toFinset _ (List.nodup_finRange I.m),List.toFinset_finRange]
  unfold BlockInstance.groupSize
  rw [← sum_filter]
  simp

-- Sketch: One addition per edge, and no scalar work in initialization.
theorem countsM_within {V : Type} {m J : ℕ} (group : Fin m → Fin J) (zero one : V) (hCost : ℕ) :
    (countsM group zero one).Within (opFee hCost) m := by
  unfold countsM
  have h := Method.Within.foldlM (fun (_ : Fin m) => 1) (fun acc e =>
    ((Method.within_ask (R := OpRet V) (.add acc[(group e).val] one) (opFee hCost)).bind (m := 0)
      (fun v => Method.within_pure (acc.set (group e).val v) (opFee hCost))))
    (Vector.replicate J zero) (List.finRange m)
  have he : ((List.finRange m).map (fun _ => 1)).sum = m := by simp
  rw [he] at h
  exact h.bind (m := 0) (fun _ => Method.within_pure _ _)

end BlockFlow.Ipm.Nonlinear.Stage
