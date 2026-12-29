import BlockFlow.MaxFlow.DecisionReply
import Engine.Duration

/-!
# L7: max-flow binary search as a Dynamics

The interval starts at [0, Σu] with the zero flow witness. A
certified positive midpoint reply replaces the lower endpoint
and its flow. A certified negative reply replaces the upper
endpoint by mid−1; scaling an integral flow rules out any larger
value. The state stores the lower endpoint's witness and the
upper bound on all integral flow values. The interval halves
each query, giving a logarithmic duration bound.
-/

namespace BlockFlow.MaxFlow.Input

open Engine

variable (P : Input)

/-- Search output, retaining the integral flow witness. -/
structure FlowResult where
  value : ℕ
  flow : Fin P.m → ℕ

/-- Exact maximum integral flow with its stated value. -/
def FlowSolved (out : P.FlowResult) : Prop :=
  P.IsMaxFlow out.flow ∧ P.value out.flow = out.value

/-- Search state with its two endpoint certificates. -/
structure SearchState where
  lo : ℕ
  hi : ℕ
  flow : Fin P.m → ℕ
  ordered : lo ≤ hi
  hi_le : hi ≤ P.capSum
  valid : P.IsFlow flow
  value_eq : P.value flow = lo
  upper : ∀ g, P.IsFlow g → P.value g ≤ hi

namespace SearchState

variable {P}

/-- Initially the zero flow certifies the lower endpoint, and the
total capacity bounds all flow values. -/
def start : P.SearchState where
  lo := 0
  hi := P.capSum
  flow := fun _ => 0
  ordered := Nat.zero_le _
  hi_le := le_rfl
  valid := ⟨fun _ => Nat.zero_le _, fun _ _ _ => by simp [Digraph.inflow]⟩
  value_eq := by simp [Input.value, Digraph.inflow]
  upper _ hg := value_le_capSum hg

/-- Upper midpoint of a nontrivial search interval. -/
def mid (s : P.SearchState) : ℕ := (s.lo + s.hi + 1) / 2

/-- When the interval is nontrivial, its midpoint lies strictly above
the lower endpoint and at most the upper endpoint. -/
-- Sketch: Integer division by two with lo<hi gives both inequalities.
theorem mid_bounds (s : P.SearchState) (hmore : s.lo < s.hi) :
    s.lo < s.mid ∧ s.mid ≤ s.hi := by
  unfold mid
  omega

/-- Every queried midpoint is within the permitted threshold range. -/
-- Sketch: Apply mid_bounds and the upper endpoint's input bound.
theorem mid_le_capSum (s : P.SearchState) (hmore : s.lo < s.hi) : s.mid ≤ P.capSum :=
  (s.mid_bounds hmore).2.trans s.hi_le

/-- One query replaces the appropriate endpoint and retains a
certified integral flow at the lower endpoint. -/
def update (s : P.SearchState) (hmore : s.lo < s.hi) (reply : P.DecisionReply s.mid) :
    P.SearchState :=
  match reply with
  | .yes f hf hv => {
      lo := s.mid
      hi := s.hi
      flow := f
      ordered := (s.mid_bounds hmore).2
      hi_le := s.hi_le
      valid := hf
      value_eq := hv
      upper := s.upper }
  | .no hn => {
      lo := s.lo
      hi := s.mid - 1
      flow := s.flow
      ordered := by have := (s.mid_bounds hmore).1; omega
      hi_le := (Nat.sub_le _ _).trans (s.mid_le_capSum hmore)
      valid := s.valid
      value_eq := s.value_eq
      upper := fun g hg => by
        by_contra hbad
        have hm : (s.mid : ℤ) ≤ P.value g := by
          have := (s.mid_bounds hmore).1
          omega
        have hmR : (s.mid : ℝ) ≤ (P.value g : ℝ) := by exact_mod_cast hm
        exact hn (realFeasible_of_le hg (by positivity) hmR) }

/-- Number of candidate integral values remaining in the interval. -/
def span (s : P.SearchState) : ℕ := s.hi - s.lo + 1

/-- Each update keeps at most the ceiling of half the candidate values. -/
-- Sketch: Substitute the upper midpoint in each endpoint update.
theorem update_span (s : P.SearchState) (hmore : s.lo < s.hi)
    (reply : P.DecisionReply s.mid) :
    2 * (s.update hmore reply).span ≤ s.span + 1 := by
  cases reply <;> simp only [span, update, mid] <;> omega

/-- Logarithmic rank counting the remaining queries. -/
def rank (s : P.SearchState) : ℕ := Nat.clog 2 s.span

/-- A nontrivial interval has positive rank. -/
-- Sketch: Its span is at least two.
theorem rank_pos (s : P.SearchState) (hmore : s.lo < s.hi) : 0 < s.rank := by
  apply Nat.clog_pos (by decide)
  unfold span
  omega

/-- Each query decreases the logarithmic rank. -/
-- Sketch: If span≤2^k and k≥1, half the candidates fit within 2^(k−1),
-- so the next ceiling logarithm is at most k−1.
theorem update_rank (s : P.SearchState) (hmore : s.lo < s.hi)
    (reply : P.DecisionReply s.mid) : (s.update hmore reply).rank < s.rank := by
  have hr := s.rank_pos hmore
  have hspan := s.update_span hmore reply
  have hpow : s.span ≤ 2 ^ s.rank := Nat.le_pow_clog (by decide) _
  have heq : 2 ^ s.rank = 2 ^ (s.rank - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hr]
  rw [heq] at hpow
  have hnew : (s.update hmore reply).span ≤ 2 ^ (s.rank - 1) := by omega
  change Nat.clog 2 (s.update hmore reply).span < s.rank
  exact (Nat.clog_le_of_le_pow hnew).trans_lt (by omega)

/-- The rank is zero only at a singleton search interval. -/
-- Sketch: A zero logarithmic rank bounds the candidate count by one.
theorem eq_of_rank_zero (s : P.SearchState) (h : s.rank = 0) : s.lo = s.hi := by
  by_contra hn
  have hh : s.lo < s.hi := lt_of_le_of_ne s.ordered hn
  exact (Nat.ne_of_gt (s.rank_pos hh)) h

/-- Read the witnessed lower-endpoint flow and value. -/
def result (s : P.SearchState) : P.FlowResult := ⟨s.lo, s.flow⟩

/-- The witness is optimal when the interval contains only one value. -/
-- Sketch: Its value equals lo=hi, the certified upper bound.
theorem result_solved (s : P.SearchState) (h : s.lo = s.hi) : P.FlowSolved s.result := by
  refine ⟨⟨s.valid, fun g hg => ?_⟩, s.value_eq⟩
  change P.value g ≤ P.value s.flow
  rw [s.value_eq, h]
  exact s.upper g hg

end SearchState

/-- Mathematical search transition system with certified replies. -/
def searchDynamics : Dynamics P.SearchState P.FlowResult where
  step s t := ∃ (hmore : s.lo < s.hi) (reply : P.DecisionReply s.mid),
    t = s.update hmore reply
  returns s out := s.lo = s.hi ∧ out = s.result

/-- Any returned flow of the search Dynamics is exact. -/
-- Sketch: All state types carry the endpoint invariant, so the singleton
-- return condition yields result_solved.
theorem search_correct : (P.searchDynamics).Correct (fun _ out => P.FlowSolved out) := by
  intro _ t _ out hret
  obtain ⟨h, rfl⟩ := hret
  exact t.result_solved h

/-- Every prefix of the search fits its remaining logarithmic rank. -/
-- Sketch: Apply the framework rank theorem to update_rank.
theorem search_duration : (P.searchDynamics).Duration SearchState.rank := by
  apply Dynamics.byRank
  intro s t hm
  obtain ⟨hmore, reply, rfl⟩ := hm
  exact s.update_rank hmore reply

/-- Initial number of allowed threshold queries. -/
def searchBudget : ℕ := Nat.clog 2 (P.capSum + 1)

/-- Every prefix from the start uses at most ceil(log₂(Σu+1)) queries. -/
-- Sketch: Evaluate search_duration at the zero-flow start interval.
theorem search_duration_from_start {s : P.SearchState} {n : ℕ}
    (path : (P.searchDynamics).Steps SearchState.start s n) : n ≤ P.searchBudget := by
  have hh := P.search_duration path
  simpa [SearchState.rank, SearchState.span, SearchState.start, searchBudget] using hh

end BlockFlow.MaxFlow.Input
