import BlockFlow.Impl.Fair.CorrectFlow
import BlockFlow.Impl.Fair.Advance
import BlockFlow.Approx.Fair.Finalize

/-!
# L8: represented fair-pair finalization

A successful residual iteration supplies the cut, accumulated
flow and requested terminal demand. Compute the remaining
demand by one incidence scan, correct it using the fixed-capacity
callback and maximum forest, then apply the common final scaling.
-/

namespace BlockFlow.Impl.Fair

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRoute BlockFlow.Gen.ForestRouting
open BlockFlow.Approx BlockFlow.Approx.Fair Finset

variable {n m : ℕ}

/-- Compute the common rescaling scalar and gather the sums of
the original flow and its exact correction. -/
def rescaleM {V : Type} [Inhabited V] (ε : V) (f r : Fin m → V) :
    Method (OpRet V) (Fin m → V) := do
  let one ← Method.ask (R := OpRet V) (.const 1)
  let eight ← Method.ask (R := OpRet V) (.const 8)
  let part ← Method.ask (R := OpRet V) (.div ε eight)
  let denominator ← Method.ask (R := OpRet V) (.add one part)
  let inv ← Method.ask (R := OpRet V) (.div one denominator)
  Method.gather fun e => do
    let sum ← Method.ask (R := OpRet V) (.add (f e) (r e))
    Method.ask (R := OpRet V) (.mul inv sum)

/-- The exact rescale gather agrees with the mathematical final flow. -/
-- Sketch: Substitute the common scalar inverse and per-edge sums.
theorem rescaleM_eval (ε : ℝ) (f r : Fin m → ℝ) :
    evalExact (rescaleM ε f r) = rescale ε f r := by
  simp only [rescaleM, evalExact_bind, evalExact_ask, evalOp, eval_gather]
  funext e
  change (((1 : ℚ) : ℝ) / (((1 : ℚ) : ℝ) + ε / ((8 : ℚ) : ℝ))) * (f e + r e) = _
  norm_num only [Rat.cast_one, Rat.cast_ofNat]
  rw [one_div, rescale]
  rfl

/-- Five shared scalar requests and two per edge suffice to rescale. -/
-- Sketch: Charge the common inverse computation and indexed sum/product.
theorem rescaleM_within {V : Type} [Inhabited V] (ε : V) (f r : Fin m → V)
    (hCost : ℕ) : (rescaleM ε f r).Within (opFee hCost) (5 + 2 * m) := by
  unfold rescaleM
  refine ((Method.within_ask (R := OpRet V) (.const 1) (opFee hCost)).bind
    (m := 1 + (1 + (1 + (1 + m * 2)))) ?_).mono (by simp [opFee]; omega)
  intro one
  refine (Method.within_ask (R := OpRet V) (.const 8) (opFee hCost)).bind ?_
  intro eight
  refine (Method.within_ask (R := OpRet V) (.div ε eight) (opFee hCost)).bind ?_
  intro part
  refine (Method.within_ask (R := OpRet V) (.add one part) (opFee hCost)).bind ?_
  intro denominator
  refine (Method.within_ask (R := OpRet V) (.div one denominator) (opFee hCost)).bind ?_
  intro inv
  exact gather_within (hCost := hCost) (b := 2) (fun e : Fin m =>
    (Method.within_ask (R := OpRet V) (.add (f e) (r e)) (opFee hCost)).bind
      (m := 1) fun sum => Method.within_ask (R := OpRet V) (.mul inv sum) (opFee hCost))

/-- Finish an outer iteration by exact correction on the retained
forest. Its cut mask is returned by the caller. -/
def finalizeM {V : Type} [Inhabited V] (x : Euler.Input n m) (p : Postorder n m)
    (c : Fin m → V) (call : RouteCall V n m) (s t : Fin n) (ε q : V)
    (a : IterationData V n m) : Method (OpRet V) (Option (Fin m → V)) := do
  let target ← targetM s t a.value
  let b ← remainderM (storedGraph x) target a.flow
  let twentyfour ← Method.ask (R := OpRet V) (.const 24)
  let κ ← Method.ask (R := OpRet V) (.div ε twentyfour)
  match ← correctFlowM x p c call q κ (Nat.clog 2 m) b with
  | none => pure none
  | some r =>
    let f ← rescaleM ε a.flow r
    pure (some f)

/-- Full finalization allowance given a uniform directed callback budget. -/
def finalizeBudget (p : Postorder n m) (B : ℕ) :=
  14 + 4 * m + n + correctLoopBudget p (Nat.clog 2 m) B

/-- Every scalar reply path of finalization meets the stated allowance. -/
-- Sketch: Compose terminal demand, residual scan, correction parameters
-- and bounded correction, followed by the possible rescaling.
theorem finalizeM_within {V : Type} [Inhabited V] (x : Euler.Input n m) (p : Postorder n m)
    (c : Fin m → V) (call : RouteCall V n m) (s t : Fin n) (ε q : V)
    (a : IterationData V n m) (hCost B : ℕ)
    (hcall : ∀ b u caps S η, (call b u caps S η).Within (opFee hCost) B) :
    (finalizeM x p c call s t ε q a).Within (opFee hCost) (finalizeBudget p B) := by
  unfold finalizeM finalizeBudget
  refine ((targetM_within s t a.value hCost).bind
    (m := (1 + 2 * m + n) + (1 + (1 + ((4 + correctLoopBudget p (Nat.clog 2 m) B) +
      (5 + 2 * m))))) ?_).mono (by omega)
  intro target
  refine (remainderM_within (storedGraph x) target a.flow hCost).bind ?_
  intro b
  refine (Method.within_ask (R := OpRet V) (.const 24) (opFee hCost)).bind ?_
  intro twentyfour
  refine (Method.within_ask (R := OpRet V) (.div ε twentyfour) (opFee hCost)).bind ?_
  intro κ
  refine (correctFlowM_within x p c call q κ (Nat.clog 2 m) b hCost B hcall).bind ?_
  intro out
  cases out with
  | none => exact Method.within_pure _ _
  | some r =>
    exact (rescaleM_within ε a.flow r hCost).bind (m := 0)
      (fun _ => Method.within_pure _ _)

/-- Exact finalization produces a fair pair from any successful
outer iteration and any represented maximum spanning forest. -/
-- Sketch: Fixed-row accuracy certifies residual routability at ε/24.
-- The represented correction achieves exact conservation and congestion
-- ε/8. The rescale theorem supplies all fair-pair conditions.
theorem finalizeM_correct {x : Euler.Input n m} {p : Postorder n m}
    {F : Finset (Fin m)} (hp : p.Rep x F) {G : Digraph n m} (hx : storedGraph x = G)
    {c : Fin m → ℝ} {cuts : List (Finset (Fin n))} {q ε : ℝ} {s t : Fin n} {N : ℕ}
    (h : BlockFlow.Approx.Fair.Fixed G c cuts q) (hc : ∀ e, 0 ≤ c e) (hq : 1 ≤ q)
    (hF : MaxSpanningForest G c F) (he : 0 < ε) (he1 : ε ≤ 1) (hN : 0 < N)
    (call : RouteCall ℝ n m) (hcall : RouteCall.Correct G cuts call)
    (a : IterationData ℝ n m)
    (ha : IterationSuccess G c cuts s t (ε / 4) (accuracy ε q N) N a.model) :
    ∃ f, evalExact (finalizeM x p c call s t ε q a) = some f ∧
      FairPair G c s t (1 + ε) (cutSet a.cut) f := by
  have het := (accuracy_bounds he he1 hq hN).1
  have hq0 : 0 < q := by linarith
  have hr := h.remainder_route (target_zeroSum s t a.value)
    (by positivity : 0 < (N : ℝ) * accuracy ε q N) ha.accurate
  rw [show (N : ℝ) * accuracy ε q N * q = ε / 24 by unfold accuracy; field_simp] at hr
  obtain ⟨r, hroute, hbal, hcost⟩ :=
    correctFlowM_exact hp hx h hc hq hF call hcall (by positivity : 0 < ε / 24) hr
  rw [show 3 * (ε / 24) = ε / 8 by ring] at hcost
  refine ⟨rescale ε a.flow r, ?_, ?_⟩
  · change evalExact (correctFlowM x p c call q (ε / 24) (Nat.clog 2 m)
      (remainder G (target s t a.value) a.flow)) = some r at hroute
    simp only [finalizeM, evalExact_bind, targetM_eval, remainderM_eval, hx,
      evalExact_ask, evalOp, Rat.cast_ofNat, hroute, rescaleM_eval, evalExact_pure]
  · exact rescale_fair G c he he1 ha.source ha.sink ha.feasible hcost
      (fun v => congrFun hbal v) ha.saturated

end BlockFlow.Impl.Fair
