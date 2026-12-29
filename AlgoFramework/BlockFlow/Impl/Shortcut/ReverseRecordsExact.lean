import BlockFlow.Impl.Shortcut.ReversePipelineExact
import Engine.Library.ShortcutRecordsWord
import BlockFlow.Impl.Shortcut.RationalDecompose

/-! Canonical physical matching records agree with the
literal rational record data whenever the product grid
represents the reference arcs. No real-valued equality
or finite-index coercion is needed by the word program. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.RationalWords Engine.Library Engine.Library.ShortcutStoreWords BlockFlow.Gen.Shortcut BlockFlow.Spec

variable {n : Nat}

def recordWords (r : BlockFlow.Impl.Shortcut.Record ℚ (Fin n)) : ShortcutRecordsWord.Row :=
  (r.tail.val,r.head.val,encode r.amount)

-- Sketch: The represented endpoint indices are identical.
-- Exact amount equality after a rational cast identifies
-- the canonical reduced physical amount uniquely.
theorem item_eq {D : Nat} {r : Engine.Library.ShortcutStoreWords.Record} {a : BlockFlow.Impl.Shortcut.Record ℚ (Fin n)}
    (h : ArcRep D (Function.Embedding.refl (Fin n)) r a.toReal.arc) :
    ShortcutRecordsWord.item D r = recordWords a := by
  unfold ShortcutRecordsWord.item recordWords
  rw [scaleGrid_encode,Nat.cast_one,one_mul]
  have he : (amount r : ℚ)/D = a.amount := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact h.2.2
  rw [he]
  exact Prod.ext h.1 (Prod.ext h.2.1 rfl)

-- Sketch: Matching rows occur in exactly the same order,
-- preserving each even if its pruned amount is zero.
theorem rows_eq {D : Nat} {rs : List Engine.Library.ShortcutStoreWords.Record}
    {as : List (BlockFlow.Impl.Shortcut.Record ℚ (Fin n))}
    (h : List.Forall₂ (ArcRep D (Function.Embedding.refl (Fin n))) rs (as.map (fun a => a.toReal.arc))) :
    rs.map (ShortcutRecordsWord.item D) = as.map recordWords := by
  induction as generalizing rs with
  | nil => cases h; rfl
  | cons a as ih =>
    cases h with
    | cons he ht => simp only [List.map_cons,item_eq he,ih ht]

-- Sketch: The output count is the full logical list
-- length. Padded unused cells are excluded by the physical
-- prefix scan, and exact record reduction applies to the
-- remaining cells.
theorem records_output_eq {D F : Nat} {target : Fin n → Nat} {z : ShortcutPipeline.Output} {out : IndexedDecomposition n}
    (h : PipelineExact D F target z out) (as : List (BlockFlow.Impl.Shortcut.Record ℚ (Fin n)))
    (ha : as.map (fun a => a.toReal.arc) = greedyPrune (fun v => (target v:ℝ)/F) out.records) :
    (ShortcutRecordsWord.output z).1 = as.map recordWords := by
  have hr := h.records
  rw [← ha] at hr
  have hlen := hr.length_eq
  rw [List.length_take] at hlen
  have haLen := congrArg List.length ha
  rw [List.length_map] at haLen
  have hl (xs : List (Arc (Fin n))) (r : Fin n → ℝ) : (greedyPrune r xs).length=xs.length := by
    induction xs generalizing r with
    | nil => rfl
    | cons a as ih => simp [greedyPrune,ih]
  rw [hl,← h.count] at haLen
  rw [List.length_map,haLen] at hlen
  have hcap : z.2.1≤z.2.2.1.length := by omega
  unfold ShortcutRecordsWord.output
  dsimp only
  rw [ShortcutRecordsWord.rows_take z hcap,h.grid]
  exact rows_eq hr

end BlockFlow.Impl.Shortcut.StoreWords
