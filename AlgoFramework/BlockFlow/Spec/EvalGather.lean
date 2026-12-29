import BlockFlow.Spec.Eval
import Engine.MethodGather

/-!
# Sequential scalar folds and indexed gathers

D12. Evaluate an indexed loop by a simulation to its mathematical
accumulator. Scalar charges are bounded uniformly for all replies
before linking to exact arithmetic.
-/

namespace BlockFlow.Spec

open Engine

variable {A B C D : Type} {n : ℕ}

-- Sketch: Match the first step using the simulation equation, then
-- apply the induction hypothesis at the new accumulator.
theorem eval_fold_sim (f : B → A → Method (OpRet ℝ) B) (g : C → D → C)
    (read : B → C) (decode : A → D)
    (step : ∀ b a, read (evalExact (f b a)) = g (read b) (decode a))
    (l : List A) (b : B) :
    read (evalExact (l.foldlM f b)) = (l.map decode).foldl g (read b) := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldlM_cons, evalExact_bind, ih, step, List.map_cons, List.foldl_cons]

-- Sketch: A fold of independent writes agrees with the last write
-- at each visited index.
private theorem read_fold (f : Fin n → A) (seed : Fin n → A)
    (l : List (Fin n)) (i : Fin n) :
    l.foldl (fun a j => Function.update a j (f j)) seed i =
      if i ∈ l then f i else seed i := by
  induction l generalizing seed with
  | nil => simp
  | cons j l ih =>
    rw [List.foldl_cons, ih]
    by_cases h : i = j
    · subst j; simp
    · simp [h, Function.update_of_ne]

-- Sketch: Evaluate the functional form of the gather and use the
-- fact that the enumeration visits all indices.
theorem eval_gather [Inhabited A] (f : Fin n → Method (OpRet ℝ) A) :
    evalExact (Method.gather f) = fun i => evalExact (f i) := by
  rw [Method.gather_eq]
  have hs := eval_fold_sim
    (fun (t : Fin n → A) i => do
      let x ← f i
      pure (Function.update t i x))
    (fun (t : Fin n → A) i => Function.update t i (evalExact (f i)))
    id id (by intros; simp only [id_eq, evalExact_bind, evalExact_pure])
    (List.finRange n) (fun _ => default)
  simp only [id_eq, List.map_id] at hs
  rw [hs]
  funext i
  rw [read_fold, if_pos (List.mem_finRange i)]

-- Sketch: Charge the actual list of indices at a uniform scalar fee.
theorem gather_within {V : Type} [Inhabited A] {f : Fin n → Method (OpRet V) A}
    {hCost b : ℕ} (hf : ∀ i, (f i).Within (opFee hCost) b) :
    (Method.gather f).Within (opFee hCost) (n * b) := by
  rw [Method.gather_eq]
  refine (Method.Within.foldlM (fun _ => b) ?_ _ _).mono ?_
  · intro t i
    exact (hf i).bind (m := 0) fun _ => Method.within_pure _ _
  · simp

end BlockFlow.Spec
