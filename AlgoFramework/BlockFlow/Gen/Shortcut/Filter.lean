import BlockFlow.Gen.Shortcut.Routing

/-!
# Remove zero-amount records and self-loops

A nonnegative arc list can be cleaned by deleting zero amounts and
self-loops. Deletion preserves every balance and removes only routing
load, while decreasing the number of live records. Parallel occurrences
are retained independently.
-/

namespace BlockFlow.Gen.Shortcut

variable {V : Type*} [DecidableEq V]

/-- Keep the positive nonloop arc occurrences. -/
noncomputable def clean (es : List (Arc V)) : List (Arc V) := by
  classical
  exact es.filter fun a => decide a.Valid

-- Sketch: The predicate of the filter is exactly arc validity.
omit [DecidableEq V] in
theorem clean_mem (es : List (Arc V)) (a : Arc V) : a ∈ clean es ↔ a ∈ es ∧ a.Valid := by
  classical
  simp [clean]

-- Sketch: Filtering never increases the record count.
omit [DecidableEq V] in
theorem clean_length_le (es : List (Arc V)) : (clean es).length ≤ es.length := by
  classical
  exact List.length_filter_le ..

-- Sketch: The filter keeps a valid head record, leaving the cleaned tail unchanged.
omit [DecidableEq V] in
theorem clean_cons_valid {a : Arc V} (ha : a.Valid) (es : List (Arc V)) :
    clean (a :: es) = a :: clean es := by classical simp [clean, ha]

-- Sketch: An invalid head record is filtered out.
omit [DecidableEq V] in
theorem clean_cons_invalid {a : Arc V} (ha : ¬ a.Valid) (es : List (Arc V)) :
    clean (a :: es) = clean es := by classical simp [clean, ha]

-- Sketch: A nonnegative invalid arc has zero amount or is a self-loop.
-- In each case its signed contribution vanishes at every vertex.
theorem contribution_zero_of_invalid {a : Arc V} (h0 : 0 ≤ a.amount) (h : ¬ a.Valid) (v : V) :
    a.contribution v = 0 := by
  by_cases hpos : 0 < a.amount
  · have he : a.tail = a.head := by
      by_contra hn
      exact h ⟨hpos, hn⟩
    simp [Arc.contribution, he]
  · have hz : a.amount = 0 := le_antisymm (le_of_not_gt hpos) h0
    simp [Arc.contribution, hz]

-- Sketch: Induct over the records. Every discarded record has zero net
-- contribution and every retained record contributes identically.
theorem clean_balance (es : List (Arc V)) (h : ∀ a ∈ es, 0 ≤ a.amount) (v : V) :
    balance (clean es) v = balance es v := by
  classical
  induction es with
  | nil => simp [clean, balance]
  | cons a es ih =>
    have h0 := h a (by simp)
    have htail := ih (fun x hx => h x (by simp [hx]))
    by_cases ha : a.Valid
    · rw [clean_cons_valid ha]
      change a.contribution v + balance (clean es) v = a.contribution v + balance es v
      rw [htail]
    · have hz := contribution_zero_of_invalid h0 ha v
      rw [clean_cons_invalid ha]
      change balance (clean es) v = a.contribution v + balance es v
      rw [htail, hz, zero_add]

variable {n m : ℕ} (G : Digraph n m) (loc : V → Fin n)

-- Sketch: Traverse paired occurrences, retaining the routing vector exactly
-- when its arc is retained. Dropping any other vector can only reduce its load.
omit [DecidableEq V] in
private theorem filter_routed_rel {es : List (Arc V)} {fs : List (Fin m → ℝ)}
    (h : List.Forall₂ (Route G loc) es fs) :
    ∃ gs, List.Forall₂ (Route G loc) (clean es) gs ∧ ∀ e, load gs e ≤ load fs e := by
  classical
  induction h with
  | nil => exact ⟨[], .nil, fun _ => le_rfl⟩
  | @cons a f es fs hf hr ih =>
    obtain ⟨gs, hg, hl⟩ := ih
    by_cases ha : a.Valid
    · refine ⟨f :: gs, ?_, fun e => ?_⟩
      · rw [clean_cons_valid ha]
        exact List.Forall₂.cons hf hg
      · change |f e| + load gs e ≤ |f e| + load fs e
        exact add_le_add le_rfl (hl e)
    · refine ⟨gs, by rw [clean_cons_invalid ha]; exact hg, fun e => ?_⟩
      change load gs e ≤ |f e| + load fs e
      linarith [hl e, abs_nonneg (f e)]

-- Sketch: The retained routing list has the same occurrencewise relation and
-- no greater load, so it satisfies the original edge load bounds.
omit [DecidableEq V] in
theorem Routed.clean {cap : Fin m → ℝ} {es : List (Arc V)} (h : Routed G loc cap es) :
    Routed G loc cap (clean es) := by
  obtain ⟨fs, hf, hl⟩ := h
  obtain ⟨gs, hg, hgl⟩ := filter_routed_rel G loc hf
  exact ⟨gs, hg, fun e => (hgl e).trans (hl e)⟩

end BlockFlow.Gen.Shortcut
