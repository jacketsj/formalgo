import BlockFlow.Impl.Fair.RationalProvider
import BlockFlow.Impl.Hierarchy.RationalHierarchyLink

/-!
# Reliability of the finite sign-only hierarchy

Every numerical operation in the rounded builder can be interpreted
over rationals. After deterministic scalar evaluation, only independent
sign requests remain. The original sparse-family event and error bound
are preserved.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine BlockFlow.Spec BlockFlow.Impl.Fair

theorem fairLink (B r : ℕ) : FairLink B r := by
  intro k l u x rows a b a' b' ha hb
  exact hierarchyFairCall_rat x rows B r ha hb

-- Sketch: Instantiate both directed schedules in the actual fair
-- provider and apply the existing sign-method coupling.
theorem finiteBuilder_almost {n m : ℕ} (G : Digraph n m) (c : Fin m → ℚ) (B a : ℕ)
    (hB : 1 ≤ B) (hn : n ≤ B) (hm : m ≤ B)
    (hc : ∀ e, 1 ≤ c e) (hcap : ∀ e, c e ≤ (B : ℚ) + 1) :
    Almost ((finiteBuilder G c B a).interpret Level.signProvide)
      (fun x => ∃ y, x = some y ∧ Services.Constructed G (fun e => (c e : ℝ)) B a y)
      (ENNReal.ofReal (1 / ((B : ℝ) + 1) ^ a)) :=
  finiteBuilder_almost_of_fair G c B a (fairLink _ _) hB hn hm hc hcap

end BlockFlow.Impl.Hierarchy
