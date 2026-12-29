import BlockFlow.Impl.Fair.Advance
import BlockFlow.Approx.Fair.IterationModel

/-!
# Opaque bounded outer residual iteration

Each step gathers a directed box and evaluates the current residual
capacity. If positive, route half that residual's terminal demand
or uncross with the returned violated cut. The actual call count is
bounded by explicit fuel, and every exact admissible provider reply
preserves the existing geometric and cumulative-accuracy invariant.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Spec BlockFlow.Approx.Fair BlockFlow.Gen.CutCoords Finset

variable {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)

/-- A left result stops the iteration; a right result advances one call. -/
def stepM (c : Fin m → V) (s t : Fin n) (θ η : V) (call : RouteCall V n m)
    (a : IterationData V n m) :
    Method (OpRet V) (Option (Sum (IterationData V n m) (IterationData V n m))) := do
  let u ← boxM G c a.flow a.cut θ
  let residual ← residualM G u a.cut
  let zero ← Method.ask (R := OpRet V) (.const 0)
  let stopped : Bool ← Method.ask (R := OpRet V) (.le residual zero)
  if stopped then pure (some (.inl a))
  else
    let two ← Method.ask (R := OpRet V) (.const 2)
    let τ ← Method.ask (R := OpRet V) (.div residual two)
    let b ← targetM s t τ
    let out ← call b u c a.cut η
    match out with
    | none => pure none
    | some r =>
      let next ← advanceM G a u τ r
      pure (some (.inr next))

/-- Uniform scalar fee, including the residual provider's separately
supplied bound. -/
def stepFee (m routeFee : ℕ) : ℕ :=
  (3 + 5 * m) + ((1 + m) + (1 + (1 + (1 + (1 + (2 + (routeFee + (2 * m + 3))))))))

-- Sketch: Box and residual scans precede the stop comparison.
-- A continuing branch pays the half-target arithmetic, the provider
-- charge, and the larger of the two possible advance charges.
theorem stepM_within (c : Fin m → V) (s t : Fin n) (θ η : V) (call : RouteCall V n m)
    (a : IterationData V n m) (hCost routeFee : ℕ)
    (hcall : ∀ b u c S η, (call b u c S η).Within (opFee hCost) routeFee) :
    (stepM G c s t θ η call a).Within (opFee hCost) (stepFee m routeFee) := by
  unfold stepM stepFee
  refine (boxM_within G c a.flow a.cut θ hCost).bind (fun u => ?_)
  refine (residualM_within G u a.cut hCost).bind (fun residual => ?_)
  refine (Method.within_ask _ _).bind (fun zero => ?_)
  refine (Method.within_ask _ _).bind (fun stopped => ?_)
  cases stopped with
  | true => exact Method.within_pure _ _
  | false =>
    refine (Method.within_ask _ _).bind (fun two => ?_)
    refine (Method.within_ask _ _).bind (fun τ => ?_)
    refine (targetM_within s t τ hCost).bind (fun b => ?_)
    refine (hcall b u c a.cut η).bind ?_
    intro out
    cases out with
    | none => exact Method.within_pure _ _
    | some r =>
      exact (advanceM_within G a u τ r hCost).bind (m := 0) (fun _ => Method.within_pure _ _)

variable (c : Fin m → V) (s t : Fin n) (θ η : V) (call : RouteCall V n m)

/-- Run at most the supplied number of calls. A stop does not consume
another call, and malformed provider replies propagate failure. -/
def iterateM : ℕ → IterationData V n m → Method (OpRet V) (Option (IterationData V n m))
  | 0, a => pure (some a)
  | k + 1, a => do
    let out ← stepM G c s t θ η call a
    match out with
    | none => pure none
    | some (.inl stopped) => pure (some stopped)
    | some (.inr next) => iterateM k next

-- Sketch: Each recursive branch consumes one unit of explicit fuel,
-- so summing the uniform step allowance needs no numerical assumption.
theorem iterateM_within (N : ℕ) (a : IterationData V n m) (hCost routeFee : ℕ)
    (hcall : ∀ b u c S η, (call b u c S η).Within (opFee hCost) routeFee) :
    (iterateM G c s t θ η call N a).Within (opFee hCost) (N * stepFee m routeFee) := by
  induction N generalizing a with
  | zero => exact Method.within_pure _ _
  | succ N ih =>
    unfold iterateM
    refine ((stepM_within G c s t θ η call a hCost routeFee hcall).bind
      (m := N * stepFee m routeFee) ?_).mono (by rw [Nat.succ_mul]; omega)
    intro out
    cases out with
    | none => exact Method.within_pure _ _
    | some r =>
      cases r with
      | inl _ => exact Method.within_pure _ _
      | inr a => exact ih a

/-- Initial singleton source cut, zero signed flow and target. -/
def initialData (s : Fin n) (zero : V) : IterationData V n m :=
  ⟨Vector.ofFn (fun v => decide (v = s)), fun _ => zero, zero, 0⟩

/-- Start and run the bounded outer iteration. -/
def iterationM (N : ℕ) : Method (OpRet V) (Option (IterationData V n m)) := do
  let zero ← Method.ask (R := OpRet V) (.const 0)
  iterateM G c s t θ η call N (initialData s zero)

-- Sketch: The singleton initial state costs one zero constant.
theorem iterationM_within (N hCost routeFee : ℕ)
    (hcall : ∀ b u c S η, (call b u c S η).Within (opFee hCost) routeFee) :
    (iterationM G c s t θ η call N).Within (opFee hCost) (1 + N * stepFee m routeFee) := by
  unfold iterationM
  exact (Method.within_ask _ _).bind (fun zero =>
    iterateM_within G c s t θ η call N (initialData s zero) hCost routeFee hcall)

end BlockFlow.Impl.Fair
