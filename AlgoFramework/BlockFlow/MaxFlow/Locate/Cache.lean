import BlockFlow.MaxFlow.Locate.Method

/-!
# Cache representation and its search invariant

Store a witness vector for the lower endpoint. The rank includes
one final readout. Threshold responses require no stored proofs.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

/-- A represented view of the mathematical search interval. -/
def cached (s : P.SearchState) : Cache P.m := ⟨s.lo, s.hi, Vector.ofFn s.flow⟩

def Cached (c : Cache P.m) := ∃ s, c = P.cached s

def Cache.rank {m : ℕ} (c : Cache m) := Nat.clog 2 (c.hi - c.lo + 1) + 1

def decode (f : Proposal P.m) : P.FlowResult := ⟨f.1, vectorFn f.2⟩

def Located (o : Option (Proposal P.m)) : Prop :=
  ∃ f, o = some f ∧ P.FlowSolved (P.decode f)

-- Sketch: At a closed interval, array materialization preserves
-- every edge value of the exact maximum flow.
theorem cached_solved (s : P.SearchState) (h : s.lo = s.hi) :
    P.Located (some ((P.cached s).lo, (P.cached s).flow)) := by
  refine ⟨_, rfl, ?_⟩
  have he : vectorFn (Vector.ofFn s.flow) = s.flow := by
    funext i
    simp [vectorFn]
  simp only [cached, decode, he]
  exact s.result_solved h

-- Sketch: No capacity means a closed initial interval. Otherwise
-- the predecessor used for the ceiling logarithm is the capacity sum.
theorem queryLimit_eq (c : ℕ) : queryLimit c = Nat.clog 2 (c + 1) + 1 := by
  by_cases h : c = 0
  · simp [h, queryLimit]
  · rw [queryLimit, if_neg h, ← ceil_bits_eq (by omega : 1 < c + 1)]
    simp [Nat.add_assoc]

-- Sketch: The charged sum sets the upper endpoint. Every initial
-- witness entry is zero, matching the mathematical start.
theorem searchInit_value (cap : Vector ℕ P.m) (hc : vectorFn cap = P.cap) :
    (P.searchInit cap).value = (P.searchBudget + 1, P.cached SearchState.start) := by
  have he : Vector.replicate P.m (0 : ℕ) = Vector.ofFn (fun _ => 0) := by
    apply Vector.ext
    intro i hi
    simp
  simp only [searchInit, Charged.thenDo_value, Charged.pay_value, P.capSumPlan_value cap hc,
    queryLimit_eq, searchBudget, cached, SearchState.start, he]

-- Sketch: The first interval includes all values from zero to the sum.
theorem cache_start_rank :
    (P.cached SearchState.start).rank = P.searchBudget + 1 := by
  simp [Cache.rank, cached, SearchState.start, searchBudget]

end BlockFlow.MaxFlow.Input
