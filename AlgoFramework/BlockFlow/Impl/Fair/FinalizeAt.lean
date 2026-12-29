import BlockFlow.Impl.Fair.Finalize
import BlockFlow.Impl.Fair.InterfaceAt

/-!
# Fair correction at its fixed numerical accuracy

The symmetric correction keeps the same accuracy 1/(2q)
throughout the recursion. Thus the actual bounded provider
only needs to certify that accuracy. The mathematical
extension at other accuracies leaves all executed calls
unchanged, and the existing exact-finalization theorem applies.
-/

namespace BlockFlow.Impl.Fair

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen.ForestRoute BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRouting BlockFlow.Approx BlockFlow.Approx.Fair Finset

variable {n m : ℕ}

/-- Two callbacks agreeing at η give the same partial-routing
method at that accuracy. -/
-- Sketch: The scaled box is independent of the callback.
theorem contractM_congr_at {V : Type} [Inhabited V] (call call' : RouteCall V n m)
    (c : Fin m → V) (κ η : V) (b : Fin n → V)
    (h : ∀ b u caps S, call b u caps S η = call' b u caps S η) :
    contractM call c κ η b = contractM call' c κ η b := by
  simp only [contractM, h]

/-- The correction loop agrees for any two callbacks that agree
at its fixed accuracy, even on arbitrary scalar replies. -/
-- Sketch: Every recursion changes κ and the demand, never η.
theorem correctLoopM_congr_at {V : Type} [Inhabited V] (x : Euler.Input n m)
    (p : Postorder n m) (c : Fin m → V) (call call' : RouteCall V n m)
    (two η : V) (k : ℕ) (κ : V) (b : Fin n → V)
    (h : ∀ b u caps S, call b u caps S η = call' b u caps S η) :
    correctLoopM x p c call two η k κ b = correctLoopM x p c call' two η k κ b := by
  induction k generalizing κ b with
  | zero => rfl
  | succ k ih =>
    simp only [correctLoopM, contractM_congr_at call call' c κ η b h, ih]

/-- Exact evaluation of the prepared correction depends on the
callback only at η=1/(2q). -/
-- Sketch: Its shared scalar operations produce precisely that η,
-- and the recursive method uses the fixed-accuracy congruence.
theorem correctFlowM_eval_congr_at (x : Euler.Input n m) (p : Postorder n m)
    (c : Fin m → ℝ) (call call' : RouteCall ℝ n m) (q κ : ℝ) (k : ℕ)
    (b : Fin n → ℝ)
    (h : ∀ b u caps S, call b u caps S (1 / (2 * q)) = call' b u caps S (1 / (2 * q))) :
    evalExact (correctFlowM x p c call q κ k b) =
      evalExact (correctFlowM x p c call' q κ k b) := by
  simp only [correctFlowM, evalExact_bind, evalExact_ask, evalOp, Rat.cast_one, Rat.cast_ofNat]
  rw [correctLoopM_congr_at x p c call call' 2 (1 / (2 * q)) k κ b h]

/-- The exact finalization uses its directed callback only at
the fixed correction accuracy. -/
-- Sketch: The remainder and rescale are independent of the
-- callback; the correction has the preceding congruence.
theorem finalizeM_eval_congr_at (x : Euler.Input n m) (p : Postorder n m)
    (c : Fin m → ℝ) (call call' : RouteCall ℝ n m) (s t : Fin n) (ε q : ℝ)
    (a : IterationData ℝ n m)
    (h : ∀ b u caps S, call b u caps S (1 / (2 * q)) = call' b u caps S (1 / (2 * q))) :
    evalExact (finalizeM x p c call s t ε q a) =
      evalExact (finalizeM x p c call' s t ε q a) := by
  simp only [finalizeM, evalExact_bind, correctFlowM_eval_congr_at x p c call call' q _ _ _ h]

/-- The actual bounded directed callback only has to guarantee
the fixed correction accuracy to finish a successful iteration. -/
-- Sketch: Extend it mathematically to a uniform provider,
-- apply finalizeM_correct and transfer the evaluated method
-- back using the fixed-accuracy congruence.
theorem finalizeM_correctAt {x : Euler.Input n m} {p : Postorder n m}
    {F : Finset (Fin m)} (hp : p.Rep x F) {G : Digraph n m} (hx : storedGraph x = G)
    {c : Fin m → ℝ} {cuts : List (Finset (Fin n))} {q ε : ℝ} {s t : Fin n} {N : ℕ}
    (h : BlockFlow.Approx.Fair.Fixed G c cuts q) (hc : ∀ e, 0 ≤ c e) (hq : 1 ≤ q)
    (hF : MaxSpanningForest G c F) (he : 0 < ε) (he1 : ε ≤ 1) (hN : 0 < N)
    (call : RouteCall ℝ n m) (hcall : RouteCall.CorrectAt G cuts call (1 / (2 * q)))
    (a : IterationData ℝ n m)
    (ha : IterationSuccess G c cuts s t (ε / 4) (accuracy ε q N) N a.model) :
    ∃ f, evalExact (finalizeM x p c call s t ε q a) = some f ∧
      FairPair G c s t (1 + ε) (cutSet a.cut) f := by
  let ext := call.extendAt G cuts (1 / (2 * q))
  obtain ⟨f, hf, hfair⟩ :=
    finalizeM_correct hp hx h hc hq hF he he1 hN ext
      (RouteCall.extendAt_correct hcall) a ha
  have hsame := finalizeM_eval_congr_at x p c ext call s t ε q a
    (fun b u caps S => RouteCall.extendAt_apply G cuts call (1 / (2 * q)) b u caps S)
  exact ⟨f, hsame.symm.trans hf, hfair⟩

end BlockFlow.Impl.Fair
