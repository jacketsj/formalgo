import BlockFlow.Impl.Fair.Pair

/-!
# Separate numerical budgets for the two fair-pair phases

The actual outer iteration and the exact correction request
different fixed accuracies. Supply separately bounded directed
callbacks over the same represented row data, so each phase
uses its own publicly chosen multiplicative-weights count.
-/

namespace BlockFlow.Impl.Fair

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRoute BlockFlow.Gen.ForestRouting
open BlockFlow.Approx BlockFlow.Approx.Fair Finset

variable {n m : ℕ}

/-- Actual fair-pair execution with separately budgeted callbacks. A callback
or iteration failure returns none. A completed result contains
the actual cut mask and exactly corrected flow. -/
def pairMWith {V : Type} [Inhabited V] (x : Euler.Input n m) (c : Fin m → V)
    (outer correction : RouteCall V n m) (s t : Fin n) (ε q : V) (N : ℕ) :
    Method (OpRet V) (Option (Vector Bool n × (Fin m → V))) := do
  let params ← pairParamsM ε q N
  match ← iterationM (storedGraph x) c s t params.1 params.2 outer N with
  | none => pure none
  | some a =>
    let forest ← maxForestM x c
    match ← finalizeM x forest.value c correction s t ε q a with
    | none => pure none
    | some f => pure (some (a.cut, f))

/-- Separate outer/correction allowances induce an explicit uniform
fair-pair scalar allowance, including comparison sorting. -/
def pairFeeWith (n m N outerFee correctionFee : ℕ) : ℕ :=
  8 + N * stepFee m outerFee + m * Nat.clog 2 m +
    (15 + 4 * m + 3 * n + Nat.clog 2 m * (correctionFee + 4 * m + n + 2))

/-- Every scalar reply path of the represented fair pair is
within the common budget when every directed call is so bounded. -/
-- Sketch: The parameter and outer loop fees are uniform.
-- The maximum forest's postorder length is always n, even
-- on arbitrary comparisons; use its length postcondition
-- to specialize the final correction allowance.
theorem pairMWith_within {V : Type} [Inhabited V] (x : Euler.Input n m) (c : Fin m → V)
    (outer correction : RouteCall V n m) (s t : Fin n) (ε q : V) (N hCost outerFee correctionFee : ℕ)
    (houter : ∀ b u caps S η, (outer b u caps S η).Within (opFee hCost) outerFee)
    (hcorrection : ∀ b u caps S η, (correction b u caps S η).Within (opFee hCost) correctionFee) :
    (pairMWith x c outer correction s t ε q N).Within (opFee hCost) (pairFeeWith n m N outerFee correctionFee) := by
  let finishFee := 15 + 4 * m + 3 * n + Nat.clog 2 m * (correctionFee + 4 * m + n + 2)
  unfold pairMWith
  refine ((pairParamsM_within ε q N hCost).bind
    (m := (1 + N * stepFee m outerFee) + (m * Nat.clog 2 m + finishFee)) ?_).mono ?_
  · intro params
    refine (iterationM_within (storedGraph x) c s t params.1 params.2 outer
      N hCost outerFee houter).bind ?_
    intro out
    cases out with
    | none => exact Method.within_pure _ _
    | some a =>
      refine (maxForestM_within x c hCost).bind_ensures (maxForestM_length x c)
        (m := finishFee) ?_
      intro forest hlen
      have h := finalizeM_within x forest.value c correction s t ε q a hCost correctionFee hcorrection
      have he : finalizeBudget forest.value correctionFee = finishFee := by
        unfold finalizeBudget correctLoopBudget finishFee
        rw [hlen]
        omega
      rw [he] at h
      exact h.bind (m := 0) (fun z => by cases z <;> exact Method.within_pure _ _)
  · unfold pairFeeWith finishFee
    omega

/-- The actual represented fair-pair method returns a fair pair
under the fixed-family contract and the two prescribed directed
routing guarantees. Its outer iteration count is supplied as
a public bound and is positive. -/
-- Sketch: Evaluate the shared coefficients and obtain the
-- certified iteration result. Exact comparison sorting and
-- Kruskal supply a represented maximum forest. Finalize using
-- the correction guarantee at its own fixed accuracy.
theorem pairMWith_correctAt (x : Euler.Input n m) {G : Digraph n m} (hx : storedGraph x = G)
    {c : Fin m → ℝ} {cuts : List (Finset (Fin n))} {q ε δ : ℝ} {s t : Fin n} {N : ℕ}
    (h : BlockFlow.Approx.Fair.Fixed G c cuts q) (hc : ∀ e, 0 ≤ c e) (hq : 1 ≤ q)
    (hst : s ≠ t) (he : 0 < ε) (he1 : ε ≤ 1) (hδ : 0 < δ)
    (hgap : ∀ e, 0 < c e → δ ≤ c e) (hN0 : 0 < N)
    (hN : iterationBudget c (ε / 4) δ ≤ N)
    (outer correction : RouteCall ℝ n m)
    (hcallIteration : RouteCall.CorrectAt G cuts outer (accuracy ε q N))
    (hcallCorrection : RouteCall.CorrectAt G cuts correction (1 / (2 * q))) :
    ∃ S f, evalExact (pairMWith x c outer correction s t ε q N) = some (S, f) ∧
      FairPair G c s t (1 + ε) (cutSet S) f := by
  obtain ⟨ha0, ha1, ha2⟩ := accuracy_bounds he he1 hq hN0
  obtain ⟨a, heval, ha⟩ :=
    iterationM_correctAt G c cuts s t (ε / 4) (accuracy ε q N) outer
      hcallIteration hst hc hδ hgap (by positivity) ha0 ha1 ha2 hN
  let p := (evalExact (maxForestM x c)).value
  obtain ⟨F, hp, hF⟩ := maxForestM_correct x c
  change p.Rep x F at hp
  rw [hx] at hF
  obtain ⟨f, hf, hfair⟩ :=
    finalizeM_correctAt hp hx h hc hq hF he he1 hN0 correction hcallCorrection a ha
  refine ⟨a.cut, f, ?_, hfair⟩
  change evalExact (finalizeM x (evalExact (maxForestM x c)).value c correction s t ε q a) =
    some f at hf
  simp only [pairMWith, evalExact_bind, pairParamsM_eval, hx, heval, hf, evalExact_pure]

end BlockFlow.Impl.Fair
