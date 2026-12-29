import BlockFlow.Impl.CMGPrep.GreedyMatching

/-!
# Greedy matching bounds without a fair-cut certificate

Even when a fair answer fails its mathematical guarantee, raw
signed incidence supplies a feasible terminal decomposition. The
prune caps every retained amount by its source's prescribed quota.
This yields an unconditional magnitude bound on each actual record
for every exact scalar execution with bounded nonnegative degrees.
-/
namespace BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Gen.Shortcut
open BlockFlow.Impl.CMGPrep BlockFlow.Impl.Shortcut

variable {n m : ℕ}

-- Sketch: The chosen minimum cannot exceed the remaining quota,
-- and subtracting its nonnegative amount leaves a quota in the
-- original interval. Induct over the record list.
theorem greedyPrune_abs (d : Fin n → ℝ) (es : List (Arc (Fin n))) (M : ℝ)
    (hd : ∀ v, 0 ≤ d v ∧ d v ≤ M) (he : ∀ a ∈ es, 0 ≤ a.amount) :
    ∀ a ∈ greedyPrune d es, 0 ≤ a.amount ∧ a.amount ≤ M := by
  induction es generalizing d with
  | nil => simp [greedyPrune]
  | cons a es ih =>
    have ha : 0 ≤ (greedyRecord d a).amount := le_min (hd a.tail).1 (he a (by simp))
    have hle : (greedyRecord d a).amount ≤ d a.tail := min_le_left _ _
    have ht : ∀ v, 0 ≤ greedyRemaining d a v ∧ greedyRemaining d a v ≤ M := by
      intro v
      refine ⟨greedyRemaining_nonneg d a (fun v => (hd v).1) v, ?_⟩
      by_cases h : v = a.tail
      · subst v
        simp only [greedyRemaining, Function.update_self]
        linarith [(hd a.tail).2]
      · simpa [greedyRemaining, Function.update_of_ne h] using (hd v).2
    intro e he'
    change e ∈ greedyRecord d a :: greedyPrune (greedyRemaining d a) es at he'
    rcases List.mem_cons.mp he' with rfl | h
    · exact ⟨ha,hle.trans (hd a.tail).2⟩
    · exact ih _ ht (fun a ha => he a (List.mem_cons_of_mem _ ha)) _ h

-- Sketch: The exact source and sink arrays are the signed inflow's
-- positive and negative parts, regardless of the supplied flow.
-- Decomposition therefore has positive records. The greedy prune
-- then bounds all retained amounts by the supplied degree cap.
theorem greedyMatchingM_abs (G : Digraph n m) (φ : ℝ)
    (f : Fin (m+(n+(n+n))) → ℝ) (blocked left : Fin n → Bool) (d : Fin n → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hd : ∀ v, 0 ≤ d v ∧ d v ≤ M) :
    ∀ r, evalExact (greedyMatchingM G φ f blocked left d) = some r →
      ∀ a ∈ r.records, 0 ≤ a.amount ∧ a.amount ≤ M := by
  let raw := evalExact (rawFlowM G φ f blocked)
  have hraw : evalExact (rawM G φ f blocked) =
      RawReply.mk raw (roundRawSource G raw) (roundRawSink G raw) := by
    unfold rawM
    rw [evalExact_bind]
    change evalExact (((fun a => RawReply.mk raw a.1 a.2) <$> supplyM G raw)) = _
    rw [show ((fun a => RawReply.mk raw a.1 a.2) <$> supplyM G raw) =
      (supplyM G raw >>= fun a => pure (RawReply.mk raw a.1 a.2)) from rfl,
      evalExact_bind, supplyM_eval]
    rfl
  obtain ⟨dec,he,hspec⟩ := evalExact_of_link (decompose_correct G raw
    (fun v => le_max_right _ _) (fun v => le_max_right _ _) (roundRaw_balance G raw))
  change evalExact (decompose G raw (roundRawSource G raw) (roundRawSink G raw)) = some dec at he
  have hposit : ∀ a ∈ dec.records, 0 < a.amount := by
    intro a ha
    exact hspec.decomposition.positive a.arc (List.mem_map.mpr ⟨a,ha,rfl⟩)
  let es := dec.records.take (m+2*n)
  let out := evalExact (greedyPruneM d left es)
  have hprune : out.map Record.arc =
      greedyPrune (fun v => if left v then d v/24 else 0) (es.map Record.arc) :=
    greedyPruneM_eval d left es
  have htargets (v : Fin n) : 0 ≤ (if left v then d v/24 else 0) ∧
      (if left v then d v/24 else 0) ≤ M := by
    split
    · constructor
      · exact div_nonneg (hd v).1 (by norm_num)
      · exact (div_le_self (hd v).1 (by norm_num)).trans (hd v).2
    · exact ⟨le_rfl,hM⟩
  have hrecords : ∀ a ∈ es.map Record.arc, 0 ≤ a.amount := by
    intro a ha
    obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
    exact (hposit a' (List.mem_of_mem_take ha')).le
  have hr := greedyPrune_abs _ (es.map Record.arc) M htargets hrecords
  intro r hr'
  unfold greedyMatchingM at hr'
  simp only [evalExact_bind,hraw,he,evalExact_pure,Option.some.injEq] at hr'
  subst r
  intro a ha
  have hh : a.arc ∈ out.map Record.arc := List.mem_map.mpr ⟨a,ha,rfl⟩
  rw [hprune] at hh
  exact hr _ hh

end BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
