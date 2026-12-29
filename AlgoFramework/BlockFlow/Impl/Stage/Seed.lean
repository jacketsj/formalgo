import BlockFlow.Impl.Stage.Change

/-!
# Creating the first stage from half-integral data

For a singleton group with unit coefficient and zero lower bound
the load equals the flow. Each coordinate uses the reciprocal initial
penalty. Integer inputs are injected by constant queries. Every
division is an explicit scalar request.
-/

namespace BlockFlow.Impl.Stage

open Engine BlockFlow.Spec

variable {V : Type} [Inhabited V] {n m J : ℕ}

/-- The two shifted coordinates and their initial penalties. -/
structure Entry (V : Type) where
  flow : V
  slack : V
  flowCost : V
  slackCost : V
  deriving Inhabited

/-- Halve the flow and slack numerators and invert the results. -/
def entry (two : V) (u x : ℤ) : Method (OpRet V) (Entry V) := do
  let f ← Method.ask (R := OpRet V) (.const x)
  let s ← Method.ask (R := OpRet V) (.const (2 * u - x : ℤ))
  let a ← Method.ask (R := OpRet V) (.div f two)
  let b ← Method.ask (R := OpRet V) (.div s two)
  let c ← Method.ask (R := OpRet V) (.div two f)
  let d ← Method.ask (R := OpRet V) (.div two s)
  pure ⟨a, b, c, d⟩

/-- The denominator of the initial scale is 10(1+C) where c = 2C. -/
def seed (n : ℕ) (u x : Vector ℤ m) (c : ℤ) : Method (OpRet V) (Frame V n m m) := do
  let zero ← Method.ask (R := OpRet V) (.const 0)
  let one ← Method.ask (R := OpRet V) (.const 1)
  let two ← Method.ask (R := OpRet V) (.const 2)
  let den ← Method.ask (R := OpRet V) (.const (5 * (2 + c) : ℤ))
  let tau ← Method.ask (R := OpRet V) (.div one den)
  let a ← Method.gather fun i : Fin m => entry two u[i.val] x[i.val]
  let flow := fun i => (a i).flow
  let cost := fun i => (a i).flowCost
  pure ⟨⟨cost, fun i => (a i).slackCost, cost, tau⟩,
    flow, fun i => (a i).slack, flow, fun _ => zero, fun _ => zero, fun _ => zero⟩

omit [Inhabited V] in
-- Sketch: Two injections and four divisions per reduced edge.
theorem entry_within (two : V) (u x : ℤ) (hCost : ℕ) :
    (entry two u x).Within (opFee hCost) 6 := by
  unfold entry
  refine (Method.within_ask _ _).bind (m := 5) fun _ => ?_
  refine (Method.within_ask _ _).bind (m := 4) fun _ => ?_
  refine (Method.within_ask _ _).bind (m := 3) fun _ => ?_
  refine (Method.within_ask _ _).bind (m := 2) fun _ => ?_
  refine (Method.within_ask _ _).bind (m := 1) fun _ => ?_
  exact (Method.within_ask _ _).bind (m := 0) fun _ => Method.within_pure _ _

-- Sketch: Five shared requests and one bounded scan over the entries.
theorem seed_within (n : ℕ) (u x : Vector ℤ m) (c : ℤ) (hCost : ℕ) :
    (seed (V := V) n u x c).Within (opFee hCost) (m * 6 + 5) := by
  unfold seed
  refine Method.Within.mono (n := 1 + (1 + (1 + (1 + (1 + m * 6))))) ?_ (by omega)
  refine (Method.within_ask _ _).bind fun _ => ?_
  refine (Method.within_ask _ _).bind fun _ => ?_
  refine (Method.within_ask _ _).bind fun _ => ?_
  refine (Method.within_ask _ _).bind fun _ => ?_
  refine (Method.within_ask _ _).bind fun _ => ?_
  refine Method.Within.bind (m := 0) ?_ (fun _ => Method.within_pure _ _)
  exact gather_within (fun _ => entry_within _ _ _ _)

end BlockFlow.Impl.Stage
