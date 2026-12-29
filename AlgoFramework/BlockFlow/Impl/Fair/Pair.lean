import BlockFlow.Impl.Fair.FinalizeAt
import BlockFlow.Impl.Fair.IterationAt
import BlockFlow.Impl.Fair.MaxForest

/-!
# L8: represented fair-pair method

Compute the two outer iteration coefficients once, perform
the bounded actual residual iteration, construct the maximum
spanning forest using opaque capacity comparisons, and finish
with the exact-conservation correction and rescaling. The
directed routing callback is fixed across both phases, and its
proof obligations concern only their two prescribed accuracies.
-/

namespace BlockFlow.Impl.Fair

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRoute BlockFlow.Gen.ForestRouting
open BlockFlow.Approx BlockFlow.Approx.Fair Finset

variable {n m : ℕ}

/-- The outer freezing margin and fixed-row accuracy, computed
by opaque requests from the public iteration count. -/
def pairParamsM {V : Type} (ε q : V) (N : ℕ) : Method (OpRet V) (V × V) := do
  let four ← Method.ask (R := OpRet V) (.const 4)
  let θ ← Method.ask (R := OpRet V) (.div ε four)
  let twentyfour ← Method.ask (R := OpRet V) (.const 24)
  let n ← Method.ask (R := OpRet V) (.const N)
  let a ← Method.ask (R := OpRet V) (.mul twentyfour n)
  let den ← Method.ask (R := OpRet V) (.mul a q)
  let η ← Method.ask (R := OpRet V) (.div ε den)
  pure (θ, η)

/-- The exact coefficients are the mathematical iteration parameters. -/
-- Sketch: Evaluate the seven scalar requests.
theorem pairParamsM_eval (ε q : ℝ) (N : ℕ) :
    evalExact (pairParamsM ε q N) = (ε / 4, accuracy ε q N) := by
  simp only [pairParamsM, evalExact_bind, evalExact_ask, evalOp, Rat.cast_ofNat,
    Rat.cast_natCast, evalExact_pure, accuracy]

/-- Coefficient preparation uses seven scalar requests on every path. -/
-- Sketch: All seven questions are linear scalar operations.
theorem pairParamsM_within {V : Type} (ε q : V) (N hCost : ℕ) :
    (pairParamsM ε q N).Within (opFee hCost) 7 :=
  fun _ _ _ _ _ _ _ => le_rfl

/-- Actual fair-pair execution on stored endpoints. A callback
or iteration failure returns none. A completed result contains
the actual cut mask and exactly corrected flow. -/
def pairM {V : Type} [Inhabited V] (x : Euler.Input n m) (c : Fin m → V)
    (call : RouteCall V n m) (s t : Fin n) (ε q : V) (N : ℕ) :
    Method (OpRet V) (Option (Vector Bool n × (Fin m → V))) := do
  let params ← pairParamsM ε q N
  match ← iterationM (storedGraph x) c s t params.1 params.2 call N with
  | none => pure none
  | some a =>
    let forest ← maxForestM x c
    match ← finalizeM x forest.value c call s t ε q a with
    | none => pure none
    | some f => pure (some (a.cut, f))

/-- A fixed callback allowance induces an explicit uniform
fair-pair scalar allowance, including comparison sorting. -/
def pairFee (n m N routeFee : ℕ) : ℕ :=
  8 + N * stepFee m routeFee + m * Nat.clog 2 m +
    (15 + 4 * m + 3 * n + Nat.clog 2 m * (routeFee + 4 * m + n + 2))

/-- Every scalar reply path of the represented fair pair is
within the common budget when every directed call is so bounded. -/
-- Sketch: The parameter and outer loop fees are uniform.
-- The maximum forest's postorder length is always n, even
-- on arbitrary comparisons; use its length postcondition
-- to specialize the final correction allowance.
theorem pairM_within {V : Type} [Inhabited V] (x : Euler.Input n m) (c : Fin m → V)
    (call : RouteCall V n m) (s t : Fin n) (ε q : V) (N hCost routeFee : ℕ)
    (hcall : ∀ b u caps S η, (call b u caps S η).Within (opFee hCost) routeFee) :
    (pairM x c call s t ε q N).Within (opFee hCost) (pairFee n m N routeFee) := by
  let finishFee := 15 + 4 * m + 3 * n + Nat.clog 2 m * (routeFee + 4 * m + n + 2)
  unfold pairM
  refine ((pairParamsM_within ε q N hCost).bind
    (m := (1 + N * stepFee m routeFee) + (m * Nat.clog 2 m + finishFee)) ?_).mono ?_
  · intro params
    refine (iterationM_within (storedGraph x) c s t params.1 params.2 call
      N hCost routeFee hcall).bind ?_
    intro out
    cases out with
    | none => exact Method.within_pure _ _
    | some a =>
      refine (maxForestM_within x c hCost).bind_ensures (maxForestM_length x c)
        (m := finishFee) ?_
      intro forest hlen
      have h := finalizeM_within x forest.value c call s t ε q a hCost routeFee hcall
      have he : finalizeBudget forest.value routeFee = finishFee := by
        unfold finalizeBudget correctLoopBudget finishFee
        rw [hlen]
        omega
      rw [he] at h
      exact h.bind (m := 0) (fun z => by cases z <;> exact Method.within_pure _ _)
  · unfold pairFee finishFee
    omega

/-- The actual represented fair-pair method returns a fair pair
under the fixed-family contract and the two prescribed directed
routing guarantees. Its outer iteration count is supplied as
a public bound and is positive. -/
-- Sketch: Evaluate the shared coefficients and obtain the
-- certified iteration result. Exact comparison sorting and
-- Kruskal supply a represented maximum forest. Finalize using
-- the correction guarantee at its own fixed accuracy.
theorem pairM_correctAt (x : Euler.Input n m) {G : Digraph n m} (hx : storedGraph x = G)
    {c : Fin m → ℝ} {cuts : List (Finset (Fin n))} {q ε δ : ℝ} {s t : Fin n} {N : ℕ}
    (h : BlockFlow.Approx.Fair.Fixed G c cuts q) (hc : ∀ e, 0 ≤ c e) (hq : 1 ≤ q)
    (hst : s ≠ t) (he : 0 < ε) (he1 : ε ≤ 1) (hδ : 0 < δ)
    (hgap : ∀ e, 0 < c e → δ ≤ c e) (hN0 : 0 < N)
    (hN : iterationBudget c (ε / 4) δ ≤ N)
    (call : RouteCall ℝ n m)
    (hcallIteration : RouteCall.CorrectAt G cuts call (accuracy ε q N))
    (hcallCorrection : RouteCall.CorrectAt G cuts call (1 / (2 * q))) :
    ∃ S f, evalExact (pairM x c call s t ε q N) = some (S, f) ∧
      FairPair G c s t (1 + ε) (cutSet S) f := by
  obtain ⟨ha0, ha1, ha2⟩ := accuracy_bounds he he1 hq hN0
  obtain ⟨a, heval, ha⟩ :=
    iterationM_correctAt G c cuts s t (ε / 4) (accuracy ε q N) call
      hcallIteration hst hc hδ hgap (by positivity) ha0 ha1 ha2 hN
  let p := (evalExact (maxForestM x c)).value
  obtain ⟨F, hp, hF⟩ := maxForestM_correct x c
  change p.Rep x F at hp
  rw [hx] at hF
  obtain ⟨f, hf, hfair⟩ :=
    finalizeM_correctAt hp hx h hc hq hF he he1 hN0 call hcallCorrection a ha
  refine ⟨a.cut, f, ?_, hfair⟩
  change evalExact (finalizeM x (evalExact (maxForestM x c)).value c call s t ε q a) =
    some f at hf
  simp only [pairM, evalExact_bind, pairParamsM_eval, hx, heval, hf, evalExact_pure]

end BlockFlow.Impl.Fair
