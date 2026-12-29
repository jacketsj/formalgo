import BlockFlow.Spec.Ops

/-!
# Exact evaluation of scalar-service methods (task G20)

At `ℝ`, linking with `exact` makes a method over `OpRet ℝ` deterministic. `evalExact p` runs it
with exact arithmetic; `link_exact_eval` states that the linked method returns exactly that
value. This turns correctness of an implementation into a statement about an ordinary value,
which can be split into independent lemmas.

Frozen (manager-written).
-/

namespace BlockFlow.Spec

open Engine

/-- The exact answer to a scalar question. -/
noncomputable def evalOp : (q : OpQ ℝ) → OpRet ℝ q
  | .const c => ((c : ℝ) : ℝ)
  | .add a b => (a + b : ℝ)
  | .sub a b => (a - b : ℝ)
  | .mul a b => (a * b : ℝ)
  | .div a b => (a / b : ℝ)
  | .abs a => (|a| : ℝ)
  | .le a b => (decide (a ≤ b) : Bool)
  | .H a => (H a : ℝ)
  | .Hinv a => (Hinv a : ℝ)

/-- Run a method with exact answers. -/
noncomputable def evalExact {A : Type} : Method (OpRet ℝ) A → A
  | .done a => a
  | .call q k => evalExact (k (evalOp q))

-- Sketch: induction on the method; for `call q k`, `exact q` asks the exact service once and
-- returns `.val`, whose defining equation is `evalOp q` (case on `q`); unfold `Method.link`,
-- `Method.Ensures`, `exact`.
/-- **The linked method returns the exact evaluation.** -/
theorem link_exact_eval {A : Type} (p : Method (OpRet ℝ) A) :
    (p.link exact).Ensures (fun a => a = evalExact p) := by
  induction p with
  | done a => exact rfl
  | call q k ih =>
    cases q <;>
      simp [Method.link, exact, Method.ask, OpR, OpRet] <;>
      intro z <;>
      exact (ih z.val).weaken (fun a ha => by rw [ha, z.2]; rfl)

-- Sketch: At every call the exact provider has a reply carrying the
-- defining equality. Follow those replies through the finite method.
/-- An exact-service postcondition holds at the evaluated result. -/
theorem evalExact_of_link {A : Type} {p : Method (OpRet ℝ) A} {P : A → Prop}
    (h : (p.link exact).Ensures P) : P (evalExact p) := by
  induction p with
  | done a => exact h
  | call q k ih =>
    apply ih (evalOp q)
    cases q <;> exact h ⟨_, rfl⟩

-- Sketch: The converse is by determinism of exact evaluation.
theorem link_exact_iff {A : Type} (p : Method (OpRet ℝ) A) (P : A → Prop) :
    (p.link exact).Ensures P ↔ P (evalExact p) :=
  ⟨evalExact_of_link, fun h => (link_exact_eval p).weaken fun _ he => he.symm ▸ h⟩

@[simp] theorem evalExact_pure {A : Type} (a : A) : evalExact (pure a : Method (OpRet ℝ) A) = a :=
  rfl

-- Sketch: induction on `p` (`Method.thenDo`).
@[simp] theorem evalExact_bind {A B : Type} (p : Method (OpRet ℝ) A) (f : A → Method (OpRet ℝ) B) :
    evalExact (p >>= f) = evalExact (f (evalExact p)) := by
  induction p with
  | done a => rfl
  | call q k ih =>
    exact ih (evalOp q)

@[simp] theorem evalExact_ask (q : OpQ ℝ) :
    evalExact (Method.ask (R := OpRet ℝ) q) = evalOp q := rfl

end BlockFlow.Spec
