import BlockFlow.Impl.Projection.Replay

/-!
# Scalar price of the sparse projection

D12. The two vertex loops pay three scalar questions per vertex in
total. Each matching record pays eight, independent of the replies.
The structural projection plan counts the per-matching copies separately.
-/

namespace BlockFlow.Impl.Projection

open Engine BlockFlow.Spec

variable {V : Type} {n : ℕ} (d z : Fin n → V)

-- Sketch: One constant, three divisions, two subtractions, one
-- multiplication and one addition. Every question costs one.
theorem step_within (acc : Vector V n) (e : Edge V n) (hCost : ℕ) :
    (step d z acc e).Within (opFee hCost) 8 :=
  fun _ _ _ _ _ _ _ _ => Nat.le_refl _

-- Sketch: Charge the actual input list, including repetitions.
theorem update_within (es : List (Edge V n)) (hCost : ℕ) :
    (update d z es).Within (opFee hCost) (es.length * 8) := by
  unfold update
  have h := Method.Within.foldlM (fun _ => 8) (fun a e => step_within d z a e hCost)
    (Vector.ofFn z) es
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at h
  exact h.bind (m := 0) fun _ => Method.within_pure _ _

-- Sketch: Gather the signed diagonal, charge each matching by its
-- record count and gather all normalized coordinates.
theorem replay_within [Inhabited V] (history : List (List (Edge V n)))
    (σ : Fin n → Bool) (hCost : ℕ) :
    (replay d history σ).Within (opFee hCost)
      (3 * n + (history.map fun es => es.length * 8).sum) := by
  have hs : ∀ i, (start d σ i).Within (opFee hCost) 2 :=
    fun _ _ _ => Nat.le_refl _
  unfold replay
  let b := (history.map fun es => es.length * 8).sum
  refine ((gather_within hs).bind (m := b + n * 1) ?_).mono (by unfold b; omega)
  intro z
  have hu := Method.Within.foldlM (fun es => es.length * 8)
    (fun v es => update_within d v es hCost) z history
  refine hu.bind ?_
  intro u
  exact gather_within (b := 1) fun _ => Method.within_ask _ _

end BlockFlow.Impl.Projection
