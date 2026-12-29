import BlockFlow.Gen.Breg
import Engine.Method
import Engine.Allowance

/-!
# L0 services: scalar operations (PLAN §3B, D12)

**Honesty by construction (D12).** Implementations are written generically over an *opaque*
scalar type `V` with no arithmetic instances, against the reply interface `OpRet V` (a scalar,
or a Boolean for comparisons). Pure Lean code therefore cannot do scalar arithmetic: every
scalar operation is an `ask`, and `Method.Within (opFee hCost)` counts them. Correctness is
proved at `V = ℝ` after linking with `exact`, which answers each question by its defining
equation (`OpR`). Pattern: `Applications/PortableMethod.lean`, `Object.link`,
`Within.link`.

Frozen (manager-written, PLAN D11/D12).
-/

namespace BlockFlow.Spec

open Engine

/-- Scalar questions over a scalar type `V`. -/
inductive OpQ (V : Type) where
  | const (c : ℚ)
  | add (a b : V)
  | sub (a b : V)
  | mul (a b : V)
  | div (a b : V)
  | abs (a : V)
  | le (a b : V)
  | H (a : V)
  | Hinv (a : V)

/-- Reply shapes (no semantics): comparisons give a Boolean, everything else a scalar. -/
def OpRet (V : Type) : OpQ V → Type
  | .le _ _ => Bool
  | _ => V

/-- Exact real replies: the defining equation. -/
def OpR : OpQ ℝ → Type
  | .const c => {z : ℝ // z = c}
  | .add a b => {z : ℝ // z = a + b}
  | .sub a b => {z : ℝ // z = a - b}
  | .mul a b => {z : ℝ // z = a * b}
  | .div a b => {z : ℝ // z = a / b}
  | .abs a => {z : ℝ // z = |a|}
  | .le a b => {t : Bool // t = decide (a ≤ b)}
  | .H a => {z : ℝ // z = H a}
  | .Hinv a => {z : ℝ // z = Hinv a}

/-- Answer a shape question at `ℝ` by asking the exact service and forgetting the proof. -/
def exact : Method.Reduction (OpRet ℝ) OpR
  | .const c => do let z ← Method.ask (R := OpR) (.const c); pure z.val
  | .add a b => do let z ← Method.ask (R := OpR) (.add a b); pure z.val
  | .sub a b => do let z ← Method.ask (R := OpR) (.sub a b); pure z.val
  | .mul a b => do let z ← Method.ask (R := OpR) (.mul a b); pure z.val
  | .div a b => do let z ← Method.ask (R := OpR) (.div a b); pure z.val
  | .abs a => do let z ← Method.ask (R := OpR) (.abs a); pure z.val
  | .le a b => do let z ← Method.ask (R := OpR) (.le a b); pure z.val
  | .H a => do let z ← Method.ask (R := OpR) (.H a); pure z.val
  | .Hinv a => do let z ← Method.ask (R := OpR) (.Hinv a); pure z.val

/-- Fee of one scalar operation: 1, and `hCost` for `H`/`Hinv` (the `G1c` kernels on the
polynomially bounded range used; the provider level justifies the constant). -/
def opFee {V : Type} (hCost : ℕ) : OpQ V → ℕ
  | .H _ => hCost
  | .Hinv _ => hCost
  | _ => 1

end BlockFlow.Spec
