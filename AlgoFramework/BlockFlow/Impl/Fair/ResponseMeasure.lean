import BlockFlow.Impl.Fair.Response
import Engine.Library.MergeSort.Work

/-!
# Structural meter of one sparse weighted response

Use the actual charged opaque merge-sort for the potential sweep, then
retain its local traversal count. The remaining response scans read the
stored sparse membership transpose, all vertices and all original
edges. Their explicit local allowances count array fills, list folds
and fixed-size record/branch operations separately from scalar fees.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Spec

variable {V : Type} {n : ℕ}

/-- Measured threshold sweep, with the actual charged sort. -/
def sweepMeasured (p err : Fin n → V) (zero : V) :
    Method (OpRet V) (Charged (Option (Vector Bool n))) := do
  let sorted ← Method.sortPlanM (fun a b => Method.ask (R := OpRet V) (.le (p a) (p b)))
    (List.finRange n)
  let cut ← scanM p err zero sorted.value (Vector.replicate n false) zero
  pure ⟨cut, sorted.cost + 16 * (sorted.value.length + 1)⟩

-- Sketch: Erasing the charged sort gives sortByM, and erasing the
-- linear mask/sweep charge leaves the same prefix scan.
theorem sweepMeasured_value (p err : Fin n → V) (zero : V) :
    Charged.value <$> sweepMeasured p err zero = sweepM p err zero := by
  unfold sweepMeasured sweepM sortByM Method.sortM
  rw [← bind_pure_comp, bind_assoc, bind_assoc]
  congr 1
  funext sorted
  simp only [pure_bind, bind_assoc]
  rw [bind_pure]

/-- Complete sort and prefix scan's structural budget. -/
def sweepBudget (n : ℕ) : ℕ := Method.sortLocalBudget n + 16 * (n + 1)

-- Sketch: The actual charged sort has its uniform work and
-- permutation contracts on every comparison reply. The sweep
-- scans a list of exactly n vertices with indexed flag writes.
theorem sweepMeasured_work (p err : Fin n → V) (zero : V) :
    (sweepMeasured p err zero).Ensures (fun out => out.cost ≤ sweepBudget n) := by
  unfold sweepMeasured
  rw [Method.ensures_bind]
  let cmp := fun a b : Fin n => Method.ask (R := OpRet V) (.le (p a) (p b))
  have h := Method.ensures_both (Method.sortPlanM_work cmp (List.finRange n))
    (Method.sortPlanM_perm cmp (List.finRange n))
  refine h.weaken ?_
  intro sorted hs
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro cut
  apply (Method.ensures_pure _ _).mpr
  have hlen := hs.2.length_eq
  simp only [List.length_finRange] at hlen
  change sorted.cost + 16 * (sorted.value.length + 1) ≤ _
  unfold sweepBudget
  rw [hlen]
  exact Nat.add_le_add_right (by simpa only [List.length_finRange] using hs.1) _

variable [Inhabited V] {m L : ℕ} (G : Digraph n m)

/-- Structural charge of row coefficient gather, inverse membership
potential fold, directed edge optimizer, and inflow remainder gather. -/
def responseScanBudget (n m L memberships : ℕ) : ℕ :=
  32 * (n + m + L + memberships + 1)

/-- Actual measured weighted response. -/
def responseMeasured (d : RowData n m L) (members : Vector (List (Fin L)) n)
    (u : BoxData V m) (b : Fin n → V) (zero : V) (inv : Fin L → V) (w : Fin L → V × V) :
    Method (OpRet V) (Charged (Sum (Vector Bool n) (Action V n m))) := do
  let p ← potentialM d members zero inv w
  let f ← optimizerM G u zero p
  let err ← remainderM G b f
  let cut ← sweepMeasured p err zero
  let bill := responseScanBudget n m L (Buckets.size members) + cut.cost
  match cut.value with
  | some S => pure ⟨.inl S, bill⟩
  | none => pure ⟨.inr ⟨f, err⟩, bill⟩

-- Sketch: Only the sweep adds an observed sort meter. Removing
-- that meter and the scan allowances leaves identical numerical
-- responses and cut/flow alternatives.
theorem responseMeasured_value (d : RowData n m L) (members : Vector (List (Fin L)) n)
    (u : BoxData V m) (b : Fin n → V) (zero : V) (inv : Fin L → V) (w : Fin L → V × V) :
    Charged.value <$> responseMeasured G d members u b zero inv w =
      responseM G d members u b zero inv w := by
  unfold responseMeasured responseM
  rw [← bind_pure_comp, bind_assoc]
  apply congrArg (fun h => potentialM d members zero inv w >>= h)
  funext p
  rw [bind_assoc]
  apply congrArg (fun h => optimizerM G u zero p >>= h)
  funext f
  rw [bind_assoc]
  apply congrArg (fun h => remainderM G b f >>= h)
  funext err
  rw [bind_assoc]
  conv_rhs => rw [← sweepMeasured_value p err zero, ← bind_pure_comp, bind_assoc]
  apply congrArg (fun h => sweepMeasured p err zero >>= h)
  funext cut
  cases h : cut.value <;> rfl

/-- Structural allowance of one actual response. -/
def responseStructuralBudget (n m L memberships : ℕ) : ℕ :=
  responseScanBudget n m L memberships + sweepBudget n

-- Sketch: Charge each explicit numerical scan by its finite size or
-- stored membership count, and add the actual sweep's structural bound.
theorem responseMeasured_work (d : RowData n m L) (members : Vector (List (Fin L)) n)
    (u : BoxData V m) (b : Fin n → V) (zero : V) (inv : Fin L → V) (w : Fin L → V × V) :
    (responseMeasured G d members u b zero inv w).Ensures (fun out =>
      out.cost ≤ responseStructuralBudget n m L (Buckets.size members)) := by
  unfold responseMeasured
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro p
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro f
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro err
  rw [Method.ensures_bind]
  refine (sweepMeasured_work p err zero).weaken ?_
  intro cut hc
  cases h : cut.value
  all_goals
    apply (Method.ensures_pure _ _).mpr
    change responseScanBudget n m L (Buckets.size members) + cut.cost ≤ _
    exact Nat.add_le_add_left hc _

end BlockFlow.Impl.Fair
