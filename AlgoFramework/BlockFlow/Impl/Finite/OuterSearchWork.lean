import BlockFlow.Impl.Finite.OuterSearch
import BlockFlow.Impl.Finite.OuterThresholdWork
import BlockFlow.Impl.Finite.OuterMeterInvariant
import BlockFlow.MaxFlow.Locate.Budget

/-! All-reply work of the finite search. Its numerical interval
bounds are preserved even by an incorrect yes/no threshold reply.
Thus every actual threshold remains within the public capacity
sum, and the uniform callback work never needs a successful-flow
assumption. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Impl.Finite.Outer

variable (P : Input) {Q : Type} {R : Q → Type}

/-- Arithmetic cache bounds that do not assert a valid witness. -/
def CacheBounds (s : Cache P.m) : Prop := s.lo ≤ s.hi ∧ s.hi ≤ P.capSum

/-- Any actual strict midpoint obeys the static threshold bound. -/
-- Sketch: The integer upper midpoint lies at most at hi.
theorem cache_mid_le (s : Cache P.m) (hs : P.CacheBounds s) (h : s.lo<s.hi) : s.mid ≤ P.capSum := by
  unfold Cache.mid
  exact le_trans (show (s.lo+s.hi+1)/2 ≤ s.hi by omega) hs.2

/-- Any observable threshold reply preserves the arithmetic bounds
of a continuing cache, regardless of its numerical validity. -/
-- Sketch: A yes advances lo to the midpoint; a no sets hi to
-- one below it. Both remain ordered and at most the old hi.
theorem record_cacheBounds (s : Cache P.m) (hs : P.CacheBounds s) (h : s.lo<s.hi)
    (o : Option P.Answer) : continues P.CacheBounds (P.record s o) := by
  have hm : s.lo<s.mid ∧ s.mid ≤ s.hi := by unfold Cache.mid; omega
  cases o with
  | none => trivial
  | some a =>
    cases a with
    | none => exact ⟨by change s.lo ≤ s.mid-1; omega,(Nat.sub_le _ _).trans (hm.2.trans hs.2)⟩
    | some f => exact ⟨hm.2,hs.2⟩

/-- One midpoint step adds a constant-size cache control allowance
to the full threshold work. -/
def finiteSearchStepBill (ell g : ℕ) (B : FiniteWork) : FiniteWork :=
  ⟨4,0,0⟩+P.finiteThresholdBill ell g B

set_option maxHeartbeats 2000000 in
/-- Every reply path through a bounded arithmetic cache has the
uniform finite midpoint work and preserves the cache bounds. -/
-- Sketch: A strict interval calls a threshold within capSum,
-- and its actual result is recorded by the arithmetic update.
theorem finiteSearchStep_work (hcap : ∀ e, 0<P.cap e)
    (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m) (ho : storedGraph orig=P.G)
    (hc : vectorFn cap=P.cap) (g : ℕ) (hg : 240 ≤ g) (call : P.FiniteProvider R)
    (B : FiniteWork) (hcall : FiniteProvider.Bounded P g call B) (s : Cache P.m)
    (hs : P.CacheBounds s) : (P.finiteSearchStep orig cap g call s).Ensures
      (fun z => z.work ≤ P.finiteSearchStepBill (scaleBits P.decisionScale) g B ∧ continues P.CacheBounds z.value) := by
  by_cases h : s.lo<s.hi
  · have hl := P.finiteThreshold_work s.mid (P.cache_mid_le s hs h) hcap orig cap ho hc g hg call B hcall
    have hh : (P.finiteThreshold orig cap s.mid g call).Ensures
        (fun z => ((z.map (P.record s)).prepend ⟨4,0,0⟩).work ≤
          P.finiteSearchStepBill (scaleBits P.decisionScale) g B ∧ continues P.CacheBounds (P.record s z.value)) :=
      hl.weaken (fun z hz => ⟨FiniteWork.add_le_add (FiniteWork.le_refl _) hz,P.record_cacheBounds s hs h z.value⟩)
    simp only [finiteSearchStep,if_pos h,Method.ensures_bind,Method.ensures_pure]
    exact hh
  · simp only [finiteSearchStep,if_neg h,Method.ensures_pure]
    refine ⟨?_,trivial⟩
    rw [finiteSearchStepBill,←FiniteWork.add_zero (⟨1,0,0⟩ : FiniteWork)]
    exact FiniteWork.add_le_add (show (⟨1,0,0⟩ : FiniteWork) ≤ ⟨4,0,0⟩ from ⟨by decide,le_rfl,le_rfl⟩) (FiniteWork.zero_le _)

/-- Total finite search records one initial cache allocation and
at most the original logarithmic number of midpoint steps. -/
def finiteSearchBill (ell g : ℕ) (B : FiniteWork) : FiniteWork :=
  ⟨1,0,4*P.m+2*P.capSum.log2+8⟩+
    FiniteWork.scale (P.searchBudget+1) (P.finiteSearchStepBill ell g B)

/-- Uniform three-counter work of the complete finite search,
including any failed hierarchy or solver replies. -/
-- Sketch: Thread the independent arithmetic cache bounds through
-- the same executed loop and include the actual initial cache work.
theorem finiteSearch_work (hcap : ∀ e, 0<P.cap e)
    (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m) (ho : storedGraph orig=P.G)
    (hc : vectorFn cap=P.cap) (g : ℕ) (hg : 240 ≤ g) (call : P.FiniteProvider R)
    (B : FiniteWork) (hcall : FiniteProvider.Bounded P g call B) :
    (P.finiteSearch orig cap g call).Ensures (fun z => z.work ≤ P.finiteSearchBill (scaleBits P.decisionScale) g B) := by
  have hstep := P.finiteSearchStep_work hcap orig cap ho hc g hg call B hcall
  have hl := meterLoop_work_on (P.finiteSearchStep orig cap g call) none _ P.CacheBounds hstep
    (P.searchBudget+1) (P.cached SearchState.start) ⟨Nat.zero_le _,le_rfl⟩
  unfold finiteSearch
  rw [Method.ensures_bind,P.searchInit_value cap hc]
  refine hl.weaken ?_
  intro out hout
  apply (Method.ensures_pure _ _).mpr
  unfold finiteSearchBill
  apply FiniteWork.add_le_add _ hout
  exact ⟨le_rfl,le_rfl,(P.searchInit_cost cap hc).le⟩

set_option maxHeartbeats 2000000 in
/-- Every midpoint transition has a uniform random request
allowance as long as its arithmetic cache bounds hold. -/
-- Sketch: The actual threshold context is always within the
-- cap sum; deterministic cache control needs no random replies.
theorem finiteSearchStep_within (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (ho : storedGraph orig=P.G) (hc : vectorFn cap=P.cap) (g : ℕ) (hg : 240 ≤ g)
    (call : P.FiniteProvider R) (price : Q → ℕ) (B : ℕ)
    (hcall : ∀ F, F ≤ P.capSum → ∀ b, Setup.Rep P F b → ∀ S, S ≤ 2^(g*b.ell) →
      ∀ c q, (call F b S c q).Within price B) (s : Cache P.m) (hs : P.CacheBounds s) :
    (P.finiteSearchStep orig cap g call s).Within price ((loopLimits (scaleBits P.decisionScale)).fuel*B) := by
  by_cases h : s.lo<s.hi
  · have hl := P.finiteThreshold_within s.mid orig cap ho hc g hg call price B hcall (P.cache_mid_le s hs h)
    simp only [finiteSearchStep,if_pos h]
    exact hl.bind (m:=0) (fun _ => Method.within_pure _ _)
  · simp only [finiteSearchStep,if_neg h]
    exact Method.within_pure _ _

/-- The complete finite search has the product request bound.
Each threshold consumes its public stage fuel, and an arithmetic
cache invariant holds on every actual continuing reply. -/
-- Sketch: Bound requests through the independent cache invariant;
-- only an actual strict interval invokes a threshold.
theorem finiteSearch_within (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (ho : storedGraph orig=P.G) (hc : vectorFn cap=P.cap) (g : ℕ) (hg : 240 ≤ g)
    (call : P.FiniteProvider R) (price : Q → ℕ) (B : ℕ)
    (hcall : ∀ F, F ≤ P.capSum → ∀ b, Setup.Rep P F b → ∀ S, S ≤ 2^(g*b.ell) →
      ∀ c q, (call F b S c q).Within price B) :
    (P.finiteSearch orig cap g call).Within price
      ((P.searchBudget+1)*((loopLimits (scaleBits P.decisionScale)).fuel*B)) := by
  have hstep := P.finiteSearchStep_within orig cap ho hc g hg call price B hcall
  have hp (s : Cache P.m) (hs : P.CacheBounds s) :
      (P.finiteSearchStep orig cap g call s).Ensures (fun z => continues P.CacheBounds z.value) := by
    unfold finiteSearchStep
    split
    · rename_i h
      simp only [Method.ensures_bind,Method.ensures_pure]
      exact Method.any_reply _ _ (fun z => P.record_cacheBounds s hs h z.value)
    · exact trivial
  have hl := meterLoop_within_on (P.finiteSearchStep orig cap g call) none price _ P.CacheBounds hstep hp
    (P.searchBudget+1) (P.cached SearchState.start) ⟨Nat.zero_le _,le_rfl⟩
  simp only [finiteSearch,P.searchInit_value cap hc]
  exact hl.bind (m:=0) (fun _ => Method.within_pure _ _)

end BlockFlow.MaxFlow.Input
