import BlockFlow.Gen.Shortcut.Scale

/-!
# Exact greedy pruning of endpoint flow records

Traverse the sparse decomposition records once. Keep a remaining
supply target per source and retain the smaller of that target and
this record's amount. This preserves the common denominator of the
amounts and targets, attains all feasible source targets, and uses
no divisions in the algorithm.
-/

namespace BlockFlow.Gen.Shortcut

open Finset

variable {n m : ℕ}

/-- Retain an amount up to the source's remaining target. -/
noncomputable def greedyRecord (remaining : Fin n → ℝ) (a : Arc (Fin n)) : Arc (Fin n) :=
  { a with amount := min (remaining a.tail) a.amount }

/-- Decrease only this record's source target. -/
noncomputable def greedyRemaining (remaining : Fin n → ℝ) (a : Arc (Fin n)) : Fin n → ℝ :=
  Function.update remaining a.tail (remaining a.tail - (greedyRecord remaining a).amount)

/-- A single record scan with source-indexed residual targets. -/
noncomputable def greedyPrune (remaining : Fin n → ℝ) : List (Arc (Fin n)) → List (Arc (Fin n))
  | [] => []
  | a :: es => greedyRecord remaining a :: greedyPrune (greedyRemaining remaining a) es

/-- The retained record has the same endpoints and a reduced
nonnegative amount, compared to the old record. -/
def PrunedRecord (a b : Arc (Fin n)) : Prop :=
  a.tail = b.tail ∧ a.head = b.head ∧ 0 ≤ b.amount ∧ b.amount ≤ a.amount

-- Sketch: A minimum of nonnegative amounts is nonnegative and
-- at most either argument. Updating the residual preserves nonnegativity.
theorem greedyRemaining_nonneg (remaining : Fin n → ℝ) (a : Arc (Fin n))
    (h : ∀ v, 0 ≤ remaining v) : ∀ v, 0 ≤ greedyRemaining remaining a v := by
  intro v
  by_cases hv : v = a.tail
  · subst v
    simp only [greedyRemaining, Function.update_self, greedyRecord]
    exact sub_nonneg.mpr (min_le_left _ _)
  · simpa [greedyRemaining, Function.update_of_ne hv] using h v

-- Sketch: Induct over the record scan, coupling each retained
-- endpoint record to the original occurrence.
theorem greedyPrune_records (remaining : Fin n → ℝ) (es : List (Arc (Fin n)))
    (hr : ∀ v, 0 ≤ remaining v) (he : ∀ a ∈ es, 0 ≤ a.amount) :
    List.Forall₂ PrunedRecord es (greedyPrune remaining es) := by
  induction es generalizing remaining with
  | nil => exact .nil
  | cons a es ih =>
    exact .cons ⟨rfl, rfl, le_min (hr a.tail) (he a (by simp)), min_le_right _ _⟩
      (ih _ (greedyRemaining_nonneg remaining a hr) fun b hb => he b (List.mem_cons_of_mem a hb))

-- Sketch: When the source matches v, greedily choosing the first
-- amount then filling the residual is the minimum of the old total
-- supply and target. Other sources leave that target unchanged.
theorem greedyPrune_row (remaining : Fin n → ℝ) (es : List (Arc (Fin n)))
    (hr : ∀ v, 0 ≤ remaining v) (he : ∀ a ∈ es, 0 ≤ a.amount) (v : Fin n) :
    rowMass (greedyPrune remaining es) v = min (remaining v) (rowMass es v) := by
  induction es generalizing remaining with
  | nil => simp [greedyPrune, rowMass, mass, min_eq_right (hr v)]
  | cons a es ih =>
    have ha := he a (by simp)
    have ht : ∀ b ∈ es, 0 ≤ b.amount := fun b hb => he b (List.mem_cons_of_mem a hb)
    have hh := ih (greedyRemaining remaining a) (greedyRemaining_nonneg remaining a hr) ht
    change (if a.tail = v then (greedyRecord remaining a).amount else 0) +
      rowMass (greedyPrune (greedyRemaining remaining a) es) v =
      min (remaining v) ((if a.tail = v then a.amount else 0) + rowMass es v)
    rw [hh]
    by_cases hv : a.tail = v
    · subst v
      simp only [greedyRecord, greedyRemaining, Function.update_self, if_true]
      have hz : 0 ≤ rowMass es a.tail := by
        rw [← pairMass_row es a.tail]
        exact sum_nonneg fun w _ => pairMass_nonneg ht _ _
      rcases le_total (remaining a.tail) a.amount with h | h
      · rw [min_eq_left h, sub_self, min_eq_left hz, add_zero, min_eq_left (by linarith)]
      · rw [min_eq_right h, add_min]
        congr 1
        ring
    · have hv' : v ≠ a.tail := Ne.symm hv
      simp [hv, greedyRemaining, Function.update_of_ne hv']

-- Sketch: Couple each corresponding record and use its amount
-- inequality in the column list sum. Nonnegativity and length are
-- likewise immediate from the coupling.
theorem PrunedRecord.facts {es out : List (Arc (Fin n))}
    (h : List.Forall₂ PrunedRecord es out) :
    (∀ a ∈ out, 0 ≤ a.amount) ∧ (∀ v, colMass out v ≤ colMass es v) ∧ out.length = es.length := by
  induction h with
  | nil => simp [colMass, mass]
  | @cons a b es out hab h ih =>
    refine ⟨?_, ?_, by simp [ih.2.2]⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hab.2.2.1
      · exact ih.1 z hz
    · intro v
      change (if b.head = v then b.amount else 0) + colMass out v ≤
        (if a.head = v then a.amount else 0) + colMass es v
      rw [hab.2.1]
      exact add_le_add (by split_ifs <;> simp [hab.2.2.2]) (ih.2.1 v)

variable (G : Digraph n m)

-- Sketch: Use one proof-only scaling fraction for each record
-- occurrence. The new amount is feasible even when the old amount
-- is zero. Its original route scales and cannot increase a load.
theorem Routed.prunedRecords {cap : Fin m → ℝ} {es out : List (Arc (Fin n))}
    (h : Routed G id cap es) (hp : List.Forall₂ PrunedRecord es out) : Routed G id cap out := by
  obtain ⟨fs, hf, hl⟩ := h
  have hh : ∃ gs, List.Forall₂ (Route G id) out gs ∧ ∀ e, load gs e ≤ load fs e := by
    clear hl
    induction hp generalizing fs with
    | nil =>
      cases hf
      exact ⟨[], .nil, fun _ => le_rfl⟩
    | @cons a b es out hab hp ih =>
      cases hf with
      | cons hfa hfr =>
        rename_i f fs
        obtain ⟨gs, hg, hload⟩ := ih _ hfr
        let k : ℝ := b.amount / a.amount
        have ha : 0 ≤ a.amount := hab.2.2.1.trans hab.2.2.2
        have hk : 0 ≤ k ∧ k ≤ 1 := sourceFraction_bounds
          (desired := fun _ : Fin n => b.amount) (supply := fun _ => a.amount)
          (fun _ => hab.2.2) a.tail
        have hamount : k * a.amount = b.amount := by
          rcases ha.eq_or_lt with hzero | hpos
          · have hb : b.amount = 0 := le_antisymm (hab.2.2.2.trans_eq hzero.symm) hab.2.2.1
            simp [← hzero, hb]
          · exact div_mul_cancel₀ _ hpos.ne'
        have hb : { a with amount := k * a.amount } = b := by
          cases a; cases b
          simp_all [PrunedRecord]
        refine ⟨(k • f) :: gs, .cons (hb ▸ Route.scaleAmount G hfa (fun _ => k)) hg, fun e => ?_⟩
        change |(k • f) e| + load gs e ≤ |f e| + load fs e
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hk.1]
        exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hk.2) (hload e)
  obtain ⟨gs, hg, hload⟩ := hh
  exact ⟨gs, hg, fun e => (hload e).trans (hl e)⟩

-- Sketch: Feasible source targets are exactly the minimum computed by
-- the greedy scan. The coupled record theorem supplies the column,
-- route and length bounds from the same decomposition witness.
theorem Decomposition.greedyPrune {f : Fin m → ℝ} {s t desired : Fin n → ℝ}
    {es : List (Arc (Fin n))} {work : ℕ} (h : Decomposition G f s t es work)
    (hd : ∀ v, 0 ≤ desired v ∧ desired v ≤ s v) :
    (∀ a ∈ greedyPrune desired es, 0 ≤ a.amount) ∧
      (∀ v, rowMass (greedyPrune desired es) v = desired v) ∧
      (∀ v, colMass (greedyPrune desired es) v ≤ t v) ∧
      Routed G id (fun e => |f e|) (greedyPrune desired es) ∧
      (greedyPrune desired es).length ≤ m + 2 * n := by
  have he : ∀ a ∈ es, 0 ≤ a.amount := fun a ha => (h.positive a ha).le
  have hr := greedyPrune_records desired es (fun v => (hd v).1) he
  obtain ⟨hn, hc, hs⟩ := PrunedRecord.facts hr
  refine ⟨hn, ?_, fun v => (hc v).trans (h.cols v).le, Routed.prunedRecords G h.routed hr, hs.trans_le h.size⟩
  intro v
  rw [greedyPrune_row desired es (fun v => (hd v).1) he, h.rows, min_eq_left (hd v).2]

end BlockFlow.Gen.Shortcut
