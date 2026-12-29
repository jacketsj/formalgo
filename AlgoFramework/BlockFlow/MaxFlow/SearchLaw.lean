import BlockFlow.Algo.MaxFlow
import BlockFlow.MaxFlow.DecisionLaw

/-!
# L7: adaptive randomized binary search

Starting at the zero-flow witness, a nontrivial interval draws
its own certified threshold reply. Failed replies abort the run;
a singleton interval is absorbing. The conditional risk adds at
each query, and the logarithmic rank ensures the surviving run
has returned an exact maximum flow.
-/

namespace BlockFlow.MaxFlow.Input

open Engine
open scoped ENNReal

variable {P : Input} {risk : ℝ≥0∞}

/-- One adaptive query, absorbing a finished interval. -/
noncomputable def DecisionOracle.advance (oracle : P.DecisionOracle risk) (s : P.SearchState) :
    PMF (Option P.SearchState) :=
  if hmore : s.lo < s.hi then
    (oracle.draw s.mid (s.mid_le_capSum hmore)).map fun
      | none => none
      | some reply => some (s.update hmore reply)
  else PMF.pure (some s)

/-- The next state exists and decreases the rank by one unless the
interval is already a singleton; failure has probability at most risk. -/
-- Sketch: For a query map the conditional decision law and use update_rank.
-- In the absorbing case the current rank is zero.
theorem DecisionOracle.advance_almost (oracle : P.DecisionOracle risk) (s : P.SearchState) :
    Almost (oracle.advance s)
      (fun out => ∃ t : P.SearchState, out = some t ∧ t.rank ≤ s.rank - 1) risk := by
  unfold DecisionOracle.advance
  split
  next hmore =>
    apply Almost.map
    refine (oracle.almost s.mid (s.mid_le_capSum hmore)).monoOn ?_
    intro o _ ho
    cases o with
    | none => exact False.elim (ho rfl)
    | some reply =>
      exact ⟨_, rfl, by have := s.update_rank hmore reply; omega⟩
  next hdone =>
    have heq : s.hi = s.lo := le_antisymm (le_of_not_gt hdone) s.ordered
    have hr : s.rank = 0 := by simp [SearchState.rank, SearchState.span, heq]
    unfold Almost
    rw [PMF.toOuterMeasure_pure_apply]
    simp [hr]

/-- A bounded search propagates failure and absorbs completed intervals. -/
noncomputable def DecisionOracle.run (oracle : P.DecisionOracle risk) :
    ℕ → P.SearchState → PMF (Option P.SearchState)
  | 0, s => PMF.pure (some s)
  | n + 1, s => (oracle.advance s).bind fun
    | none => PMF.pure none
    | some t => oracle.run n t

/-- After n queries a surviving interval has consumed n rank units, or
finished earlier. Its failure risk is at most n times the conditional risk. -/
-- Sketch: Induct on n, using advance_almost and Almost.bind.
theorem DecisionOracle.run_almost (oracle : P.DecisionOracle risk) (n : ℕ) (s : P.SearchState) :
    Almost (oracle.run n s)
      (fun out => ∃ t : P.SearchState, out = some t ∧ t.rank ≤ s.rank - n)
      ((n : ℝ≥0∞) * risk) := by
  induction n generalizing s with
  | zero =>
    unfold Almost
    simp [DecisionOracle.run, PMF.toOuterMeasure_pure_apply]
  | succ n ih =>
    have hh : Almost (oracle.run (n + 1) s)
        (fun out => ∃ t : P.SearchState, out = some t ∧ t.rank ≤ s.rank - (n + 1))
        (risk + (n : ℝ≥0∞) * risk) := by
      rw [DecisionOracle.run]
      refine (oracle.advance_almost s).bind ?_
      intro out _ ho
      obtain ⟨t, rfl, ht⟩ := ho
      refine (ih t).monoOn ?_
      intro o _ hg
      obtain ⟨z, hz, hrank⟩ := hg
      exact ⟨z, hz, by omega⟩
    simpa [Nat.cast_succ, add_mul, one_mul, add_comm] using hh

/-- Read a flow only when the interval has contracted to a singleton. -/
def SearchState.output : Option P.SearchState → Option P.FlowResult
  | none => none
  | some s => if s.lo = s.hi then some s.result else none

/-- The full adaptive search law from the initial zero-flow witness. -/
noncomputable def DecisionOracle.searchLaw (oracle : P.DecisionOracle risk) :
    PMF (Option P.FlowResult) :=
  (oracle.run P.searchBudget SearchState.start).map SearchState.output

/-- Every returned result is an exact maximum flow. -/
-- Sketch: A supported return is the image of a singleton state;
-- its stored endpoint certificates imply result_solved.
theorem DecisionOracle.searchLaw_sound (oracle : P.DecisionOracle risk) {out : P.FlowResult}
    (ho : some out ∈ oracle.searchLaw.support) : P.FlowSolved out := by
  rw [DecisionOracle.searchLaw, PMF.mem_support_map_iff] at ho
  obtain ⟨o, _, h⟩ := ho
  cases o with
  | none => cases h
  | some s =>
    change (if s.lo = s.hi then some s.result else none) = some out at h
    by_cases hd : s.lo = s.hi
    · rw [if_pos hd] at h
      cases h
      exact s.result_solved hd
    · rw [if_neg hd] at h
      cases h

/-- The full search succeeds except with probability at most its
logarithmic query budget times the conditional decision risk. -/
-- Sketch: searchBudget is the initial rank; the run guarantee makes
-- the surviving rank zero, so the interval is a singleton.
theorem DecisionOracle.searchLaw_almost (oracle : P.DecisionOracle risk) :
    Almost oracle.searchLaw
      (fun out => ∃ sol, out = some sol ∧ P.FlowSolved sol)
      ((P.searchBudget : ℝ≥0∞) * risk) := by
  unfold DecisionOracle.searchLaw
  apply Almost.map
  refine (oracle.run_almost P.searchBudget SearchState.start).monoOn ?_
  intro o _ ho
  obtain ⟨t, rfl, hr⟩ := ho
  change t.rank ≤ P.searchBudget - P.searchBudget at hr
  have hz : t.rank = 0 := by omega
  have hd := t.eq_of_rank_zero hz
  exact ⟨t.result, by simp [SearchState.output, hd], t.result_solved hd⟩

end BlockFlow.MaxFlow.Input
