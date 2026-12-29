import BlockFlow.Impl.Projection.Correct
import BlockFlow.Impl.Projection.Work

/-!
# Sparse history interface

Use the directed records of the routing proof as undirected matching
updates. The exact scalar replay computes the projection used by the
round law, with a uniform price per record.
-/

namespace BlockFlow.Impl.Projection

open Engine BlockFlow.Spec BlockFlow.Gen.Shortcut BlockFlow.Approx

variable {n : ℕ}

/-- Change the record type without changing endpoints or weight. -/
def ofArc (a : Arc (Fin n)) : Edge ℝ n := ⟨a.tail, a.head, a.amount⟩

-- Sketch: Mapping to opaque records and decoding back cancels pointwise.
theorem replay_arcs (d : Fin n → ℝ) (history : List (List (Arc (Fin n))))
    (σ : Fin n → Bool) :
    ((replay d (history.map (List.map ofArc)) σ).link exact).Ensures
      (fun r => r = fmProj d (historyMatrix d history) σ) := by
  have hi : (Edge.arc ∘ ofArc : Arc (Fin n) → Arc (Fin n)) = id := rfl
  have he : (List.map Edge.arc ∘ List.map ofArc :
      List (Arc (Fin n)) → List (Arc (Fin n))) = id := by
    funext l
    simp only [Function.comp_apply, List.map_map, hi, List.map_id, id_eq]
  simpa only [List.map_map, he, List.map_id] using
    replay_correct d (history.map (List.map ofArc)) σ

-- Sketch: A uniform bound on the stored record count pays for the
-- history scan. Reads from the old vector require no extra scalar asks.
theorem replay_bounded {V : Type} [Inhabited V] (d : Fin n → V)
    (history : List (List (Edge V n))) (σ : Fin n → Bool)
    (hCost M : ℕ) (hM : ∀ es ∈ history, es.length ≤ M) :
    (replay d history σ).Within (opFee hCost) (3 * n + history.length * (M * 8)) := by
  refine (replay_within d history σ hCost).mono (Nat.add_le_add_left ?_ _)
  induction history with
  | nil => simp
  | cons es l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have he := Nat.mul_le_mul_right 8 (hM es (by simp))
    have ht := ih (fun f hf => hM f (by simp [hf]))
    omega

end BlockFlow.Impl.Projection
