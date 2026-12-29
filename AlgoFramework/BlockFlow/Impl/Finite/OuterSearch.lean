import BlockFlow.Impl.Finite.OuterThreshold
import BlockFlow.MaxFlow.Locate.Update

/-! The complete adaptive value search uses the actual finite
threshold controller at each strict interval. It keeps the
certified lower-end witness, asks only the necessary current
midpoint, and returns the existing exact maximum-flow proposal
when the interval has closed. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Impl.Finite.Outer
open scoped ENNReal

variable (P : Input) {Q : Type} {R : Q → Type}

/-- One actual finite midpoint decision. A closed interval simply
returns its retained witness without running another threshold. -/
def finiteSearchStep (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m) (g : ℕ)
    (call : P.FiniteProvider R) (s : Cache P.m) : Method R
      (FiniteMeter (Cache P.m ⊕ Option (Proposal P.m))) := do
  if s.lo < s.hi then
    let out ← P.finiteThreshold orig cap s.mid g call
    pure ((out.map (P.record s)).prepend ⟨4,0,0⟩)
  else pure ⟨.inr (some (s.lo,s.flow)),⟨1,0,0⟩⟩

/-- Bounded finite search on the stored endpoints and capacities.
The search uses the public initial cap sum and logarithmic fuel;
no list of all candidate threshold values is ever allocated. -/
def finiteSearch (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m) (g : ℕ)
    (call : P.FiniteProvider R) : Method R (FiniteMeter (Option (Proposal P.m))) := do
  let x := (P.searchInit cap)
  let z ← meterLoop (P.finiteSearchStep orig cap g call) none x.value.1 x.value.2
  pure (z.prepend ⟨1,0,x.cost⟩)

variable (hcap : ∀ e, 0 < P.cap e) (a g : ℕ)

/-- On the support of a good numerical threshold answer, the
actual cached interval update is the original rank-decreasing
search transition. A terminal interval returns a certified flow. -/
-- Sketch: Rewrite each live cache to the corresponding SearchState,
-- then use the conditional finite threshold guarantee and the
-- represented cache progress theorem.
theorem finiteSearchStep_almost (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (ho : storedGraph orig=P.G) (hc : vectorFn cap=P.cap) (hg : 240 ≤ g)
    (call : P.FiniteProvider R) (provide : ∀ q, PMF (R q)) {risk : ℝ≥0∞}
    (hcall : FiniteProvider.Correct P hcap a g call provide risk)
    (s : Cache P.m) (hs : P.Cached s) :
    Almost ((P.finiteSearchStep orig cap g call s).interpret provide)
      (fun z => P.Shrinks s z.value) ((loopLimits (scaleBits P.decisionScale)).fuel*risk) := by
  obtain ⟨s',rfl⟩ := hs
  by_cases h : s'.lo<s'.hi
  · have hmid : (P.cached s').lo<(P.cached s').hi := h
    have hstep := P.finiteThreshold_almost s'.mid (s'.mid_le_capSum h) hcap a g orig cap ho hc hg call provide hcall
    simp only [finiteSearchStep,if_pos hmid,Method.interpret_bind]
    let f : FiniteMeter (Option P.Answer) → FiniteMeter (Cache P.m ⊕ Option (Proposal P.m)) :=
      fun out => (out.map (P.record (P.cached s'))).prepend ⟨4,0,0⟩
    have hf : Almost ((P.finiteThreshold orig cap s'.mid g call).interpret provide)
        (fun z => P.Shrinks (P.cached s') (f z).value) ((loopLimits (scaleBits P.decisionScale)).fuel*risk) :=
      hstep.monoOn (fun z _ hz => P.record_shrinks s' h z.value hz)
    exact Almost.map f hf
  · have he : s'.lo=s'.hi := le_antisymm s'.ordered (by omega)
    have hmid : ¬(P.cached s').lo<(P.cached s').hi := h
    simp only [finiteSearchStep,if_neg hmid]
    change Almost (PMF.pure (⟨.inr (some ((P.cached s').lo,(P.cached s').flow)),⟨1,0,0⟩⟩ :
      FiniteMeter (Cache P.m ⊕ Option (Proposal P.m)))) _ _
    apply Almost.pure_of
    exact P.cached_solved s' he

/-- The actual finite value search returns the exact maximum-flow
proposal except on a union of the bounded conditional local
failure events. -/
-- Sketch: The cache starts with the certified zero flow and full
-- capacity upper bound. Apply the ranked actual metered loop, and
-- then erase only the returned work field.
theorem finiteSearch_almost (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (ho : storedGraph orig=P.G) (hc : vectorFn cap=P.cap) (hg : 240 ≤ g)
    (call : P.FiniteProvider R) (provide : ∀ q, PMF (R q)) {risk : ℝ≥0∞}
    (hcall : FiniteProvider.Correct P hcap a g call provide risk) :
    Almost ((P.finiteSearch orig cap g call).interpret provide) (fun z => P.Located z.value)
      ((P.searchBudget+1)*((loopLimits (scaleBits P.decisionScale)).fuel*risk)) := by
  have hstep := P.finiteSearchStep_almost hcap a g orig cap ho hc hg call provide hcall
  have hl := meterLoop_almost (P.finiteSearchStep orig cap g call) none provide P.Cached Cache.rank P.Located
    (fun s _ => Nat.succ_pos _) hstep (P.searchBudget+1) (P.cached SearchState.start)
    ⟨_,rfl⟩ (P.cache_start_rank.le)
  unfold finiteSearch
  rw [Method.interpret_bind]
  change Almost (((meterLoop (P.finiteSearchStep orig cap g call) none (P.searchInit cap).value.1
    (P.searchInit cap).value.2).interpret provide).map (FiniteMeter.prepend ⟨1,0,(P.searchInit cap).cost⟩)) _ _
  rw [P.searchInit_value cap hc]
  rw [←Nat.cast_one (R:=ℝ≥0∞),←Nat.cast_add]
  exact Almost.map _ hl

end BlockFlow.MaxFlow.Input
