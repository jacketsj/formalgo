import BlockFlow.Ipm.Nonlinear.Cache.Tree
import Engine.Allowance

/-!
# Opaque arithmetic on sparse coefficient lists

Each entry of a sparse row contributes one charged multiplication
and one addition. The list traversal is independent of scalar
answers and its exact evaluation is the sparse mathematical dot
product.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Spec

/-- Sparse dot product, with a supplied accumulator. -/
def weightedSumM {V ι : Type} (es : Entries V ι) (f : ι → V) (z : V) :
    Method (OpRet V) V :=
  es.foldlM (fun acc e => do
    let p ← Method.ask (R := OpRet V) (.mul e.2 (f e.1))
    Method.ask (R := OpRet V) (.add acc p)) z

-- Sketch: A list fold accumulates the sum of the exact coefficient products.
theorem weightedSumM_eval {ι : Type} (es : Entries ℝ ι) (f : ι → ℝ) (z : ℝ) :
    evalExact (weightedSumM es f z) = z + (es.map fun e => e.2 * f e.1).sum := by
  induction es generalizing z with
  | nil => simp [weightedSumM, List.foldlM]
  | cons a es ih =>
    unfold weightedSumM at *
    rw [List.foldlM_cons, evalExact_bind]
    simp only [evalExact_bind, evalExact_ask, evalOp]
    rw [ih]
    change (z + a.2 * f a.1) + (es.map fun e => e.2*f e.1).sum =
      z + (a.2*f a.1 + (es.map fun e => e.2*f e.1).sum)
    ring

-- Sketch: A represented sparse row is a dense dot product at exact replies.
theorem weightedSumM_spec {ι : Type} [Fintype ι] [DecidableEq ι]
    {es : Entries ℝ ι} {coeff : ι → ℝ} (h : EntriesRep es coeff) (f : ι → ℝ) :
    evalExact (weightedSumM es f 0) = ∑ j, coeff j * f j := by
  rw [weightedSumM_eval, zero_add, h.sum_mul]

-- Sketch: One multiply and one add for every stored entry.
theorem weightedSumM_within {V ι : Type} (es : Entries V ι) (f : ι → V) (z : V) (hCost : ℕ) :
    (weightedSumM es f z).Within (opFee hCost) (2*es.length) := by
  unfold weightedSumM
  refine (Method.Within.foldlM (fun (_ : ι × V) => 2) ?_ z es).mono ?_
  · intro acc e
    exact (Method.within_ask (R := OpRet V) (.mul e.2 (f e.1)) (opFee hCost)).bind fun x =>
      Method.within_ask (R := OpRet V) (.add acc x) (opFee hCost)
  · simp [Nat.mul_comm]

-- Sketch: An indexed initialization pays the sum of the per-index
-- bills, including when different sparse columns have different sizes.
theorem gather_within_sum {V A : Type} [Inhabited A] {n : ℕ}
    {f : Fin n → Method (OpRet V) A} {fee : Fin n → ℕ} {hCost : ℕ}
    (hf : ∀ i, (f i).Within (opFee hCost) (fee i)) :
    (Method.gather f).Within (opFee hCost) (∑ i, fee i) := by
  rw [Method.gather_eq]
  refine (Method.Within.foldlM fee (fun t i => (hf i).bind (m := 0)
    (fun _ => Method.within_pure _ _)) _ _).mono ?_
  rw [← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]

-- Sketch: Exact evaluation commutes with an ordinary postprocessing map.
@[simp] theorem evalExact_map {A B : Type} (f : A → B) (m : Method (OpRet ℝ) A) :
    evalExact (f <$> m) = f (evalExact m) := by
  change evalExact (m >>= fun a => pure (f a)) = _
  rw [evalExact_bind]
  rfl

-- Sketch: Charge one request and the continuation at its supplied
-- bound. Keeping the target budget explicit avoids dependent
-- metavariables in successive opaque-service calls.
theorem ask_then_within {V A : Type} {q : OpQ V}
    {f : OpRet V q → Method (OpRet V) A} {hCost n m : ℕ}
    (hle : opFee hCost q + n ≤ m) (h : ∀ x, (f x).Within (opFee hCost) n) :
    (Method.ask (R := OpRet V) q >>= f).Within (opFee hCost) m :=
  ((Method.within_ask (R := OpRet V) q (opFee hCost)).bind h).mono hle

end BlockFlow.Ipm.Nonlinear.Cache
