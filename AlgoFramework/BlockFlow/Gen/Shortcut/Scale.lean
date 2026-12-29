import BlockFlow.Gen.Shortcut.PairRecords

/-!
# Pruning endpoint records by a source fraction

The sparse endpoint decomposition can be pruned without reconstructing
a dense path or flow matrix. Multiply the amount of every record by a
factor determined by its source endpoint. Factors in [0,1] preserve
nonnegativity, do not increase sink masses or routing loads, and realize
the requested reduced source masses exactly.
-/

namespace BlockFlow.Gen.Shortcut

open Finset

variable {n m : ℕ}

/-- Scale each endpoint record by the factor at its source. -/
def scaleRecords (fraction : Fin n → ℝ) (es : List (Arc (Fin n))) : List (Arc (Fin n)) :=
  es.map fun a => { a with amount := fraction a.tail * a.amount }

-- Sketch: Multiplying nonnegative factors and amounts preserves nonnegativity.
theorem scaleRecords_nonneg (fraction : Fin n → ℝ) (es : List (Arc (Fin n)))
    (hFraction : ∀ v, 0 ≤ fraction v) (h : ∀ a ∈ es, 0 ≤ a.amount) :
    ∀ a ∈ scaleRecords fraction es, 0 ≤ a.amount := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (hFraction b.tail) (h b hb)

-- Sketch: Scaling changes only amounts and keeps every endpoint position.
theorem scaleRecords_endpoints (fraction : Fin n → ℝ) (es : List (Arc (Fin n)))
    {P Q : Fin n → Prop} (h : ∀ a ∈ es, P a.tail ∧ Q a.head) :
    ∀ a ∈ scaleRecords fraction es, P a.tail ∧ Q a.head := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact h b hb

-- Sketch: The common factor for all terms in a row can be factored out
-- of its sparse list sum.
theorem scaleRecords_rows (fraction : Fin n → ℝ) (es : List (Arc (Fin n))) (v : Fin n) :
    rowMass (scaleRecords fraction es) v = fraction v * rowMass es v := by
  induction es with
  | nil => simp [scaleRecords, rowMass, mass]
  | cons a es ih =>
    change (if a.tail = v then fraction a.tail * a.amount else 0) + rowMass (scaleRecords fraction es) v =
      fraction v * ((if a.tail = v then a.amount else 0) + rowMass es v)
    rw [ih]
    by_cases h : a.tail = v <;> simp [h, mul_add]

-- Sketch: Every included column term becomes no larger, and the other terms
-- are still zero. Sum this termwise inequality over the records.
theorem scaleRecords_cols_le (fraction : Fin n → ℝ) (es : List (Arc (Fin n)))
    (hFraction : ∀ v, fraction v ≤ 1) (h : ∀ a ∈ es, 0 ≤ a.amount) (v : Fin n) :
    colMass (scaleRecords fraction es) v ≤ colMass es v := by
  unfold scaleRecords colMass mass
  rw [List.map_map]
  apply List.sum_le_sum
  intro a ha
  change (if a.head = v then fraction a.tail * a.amount else 0) ≤ if a.head = v then a.amount else 0
  split_ifs
  · exact mul_le_of_le_one_left (h a ha) (hFraction a.tail)
  · exact le_rfl

variable (G : Digraph n m)

-- Sketch: The signed inflow equation is linear in both the routed vector
-- and the endpoint amount, including when the original amount is zero.
theorem Route.scaleAmount {a : Arc (Fin n)} {f : Fin m → ℝ} (h : Route G id a f) (fraction : Fin n → ℝ) :
    Route G id {a with amount := fraction a.tail * a.amount} (fraction a.tail • f) := by
  intro v
  rw [G.inflow_smul, h]
  unfold Arc.demand
  split_ifs <;> ring

-- Sketch: Scale each occurrence's routing by its source fraction. Every
-- absolute edge load weakly decreases. Concatenate the scaled witnesses.
theorem Routed.scaleRecords {cap : Fin m → ℝ} {es : List (Arc (Fin n))}
    (h : Routed G id cap es) (fraction : Fin n → ℝ) (hFraction : ∀ v, 0 ≤ fraction v ∧ fraction v ≤ 1) :
    Routed G id cap (Shortcut.scaleRecords fraction es) := by
  obtain ⟨fs, hf, hload⟩ := h
  have H : ∃ gs, List.Forall₂ (Route G id) (Shortcut.scaleRecords fraction es) gs ∧ ∀ e, load gs e ≤ load fs e := by
    clear hload
    induction hf with
    | nil => exact ⟨[], .nil, fun _ => le_rfl⟩
    | @cons a f es fs hr ht ih =>
      obtain ⟨gs, hg, hl⟩ := ih
      refine ⟨(fraction a.tail • f) :: gs, .cons (Route.scaleAmount G hr fraction) hg, fun e => ?_⟩
      change |(fraction a.tail • f) e| + load gs e ≤ |f e| + load fs e
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (hFraction a.tail).1]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (hFraction a.tail).2) (hl e)
  obtain ⟨gs, hg, hgl⟩ := H
  exact ⟨gs, hg, fun e => (hgl e).trans (hload e)⟩

/-- Retain exactly the desired fraction of each source's current supply. -/
noncomputable def sourceFraction (desired supply : Fin n → ℝ) (v : Fin n) : ℝ := desired v / supply v

/-- Sparse pruned list; zero records may remain and cost at most one original record. -/
noncomputable def pruneRecords (desired supply : Fin n → ℝ) (es : List (Arc (Fin n))) : List (Arc (Fin n)) :=
  scaleRecords (sourceFraction desired supply) es

-- Sketch: Positive supply permits division and the desired mass is between zero
-- and supply. Zero supply forces zero desired mass and Lean division yields zero.
theorem sourceFraction_bounds {desired supply : Fin n → ℝ} (h : ∀ v, 0 ≤ desired v ∧ desired v ≤ supply v) :
    ∀ v, 0 ≤ sourceFraction desired supply v ∧ sourceFraction desired supply v ≤ 1 := by
  intro v
  have hsup := (h v).1.trans (h v).2
  rcases hsup.eq_or_lt with hz | hp
  · simp [sourceFraction, ← hz]
  · exact ⟨div_nonneg (h v).1 hp.le, (div_le_one₀ hp).mpr (h v).2⟩

-- Sketch: Source scaling factors out of row mass and cancels the original
-- positive supply; if supply is zero then both the target and result are zero.
theorem pruneRecords_rows {desired supply : Fin n → ℝ} {es : List (Arc (Fin n))}
    (h : ∀ v, 0 ≤ desired v ∧ desired v ≤ supply v) (hrows : ∀ v, rowMass es v = supply v) :
    ∀ v, rowMass (pruneRecords desired supply es) v = desired v := by
  intro v
  unfold pruneRecords
  rw [scaleRecords_rows, hrows]
  have hp := (h v).1.trans (h v).2
  rcases hp.eq_or_lt with hz | hpos
  · have hd : desired v = 0 := le_antisymm (by rw [hz]; exact (h v).2) (h v).1
    simp [sourceFraction, ← hz, hd]
  · exact div_mul_cancel₀ _ hpos.ne'

-- Sketch: The source fractions lie in [0,1], so the pruned columns and routing
-- loads are bounded by their original values. The rows are exactly desired.
theorem Decomposition.prune {f : Fin m → ℝ} {s t desired : Fin n → ℝ} {es : List (Arc (Fin n))} {work : ℕ}
    (h : Decomposition G f s t es work) (hd : ∀ v, 0 ≤ desired v ∧ desired v ≤ s v) :
    (∀ a ∈ pruneRecords desired s es, 0 ≤ a.amount) ∧
      (∀ v, rowMass (pruneRecords desired s es) v = desired v) ∧
      (∀ v, colMass (pruneRecords desired s es) v ≤ t v) ∧
      Routed G id (fun e => |f e|) (pruneRecords desired s es) ∧
      (pruneRecords desired s es).length ≤ m + 2 * n := by
  have hFraction := sourceFraction_bounds hd
  have he : ∀ a ∈ es, 0 ≤ a.amount := fun a ha => (h.positive a ha).le
  refine ⟨scaleRecords_nonneg _ _ (fun v => (hFraction v).1) he,
    pruneRecords_rows hd h.rows, ?_, Routed.scaleRecords G h.routed _ hFraction, ?_⟩
  · intro v
    exact (scaleRecords_cols_le _ _ (fun v => (hFraction v).2) he v).trans (h.cols v).le
  · simpa [pruneRecords, scaleRecords] using h.size

end BlockFlow.Gen.Shortcut
