import BlockFlow.Gen.SignTape
import BlockFlow.Impl.Level.Node

/-!
# A shared scalar and binary interface

A hierarchy run and a numerical solve can consume the same scalar
operations and individual fair bits. A local projection receives
its required list of signs through a reduction on that interface.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Spec

inductive Ask (V : Type) where
  | scalar (q : OpQ V)
  | bit

def Reply (V : Type) : Ask V → Type
  | .scalar q => OpRet V q
  | .bit => Fin 2

variable {V : Type}

def fee (hCost : ℕ) : Ask V → ℕ
  | .scalar q => opFee hCost q
  | .bit => 1

noncomputable def exactService : ∀ q, PMF (Reply ℝ q)
  | .scalar q => PMF.pure (evalOp q)
  | .bit => PMF.uniformOfFintype (Fin 2)

def bit : Method (Reply V) (Fin 2) :=
  Method.ask (R := Reply V) .bit

def scalar : Method.Reduction (OpRet V) (Reply V) :=
  fun q => Method.ask (R := Reply V) (.scalar q)

def hierarchy : Method.Reduction (Level.Ret V) (Reply V)
  | .scalar q => scalar q
  | .signs n t => Gen.signTape bit n t

-- Sketch: A scalar operation is forwarded once. Each local tape
-- requests one bit per sign, in row order.
theorem hierarchy_fee (hCost : ℕ) (q : Level.Query V) :
    (hierarchy q).Within (fee hCost) (Level.queryFee hCost q) := by
  cases q with
  | scalar q => exact Method.within_ask _ _
  | signs n t =>
    exact Gen.signTape_within bit
      (Method.within_ask (R := Reply V) .bit (fee hCost)) n t

-- Sketch: Evaluate the single-bit question under the fixed model.
theorem bit_law : bit.interpret exactService = PMF.uniformOfFintype (Fin 2) := by
  exact Method.interpret_ask (R := Reply ℝ) .bit exactService

-- Sketch: Every local call uses fresh bits. The generated tape
-- has the same conditional law as the level's sign interface.
theorem hierarchy_law {A : Type} (p : Method (Level.Ret ℝ) A) :
    (p.link hierarchy).interpret exactService = p.interpret Level.provide := by
  rw [Method.interpret_link]
  apply congrArg (fun give => p.interpret give)
  funext q
  cases q with
  | scalar q => exact Method.interpret_ask (R := Reply ℝ) (.scalar q) exactService
  | signs n t => exact Gen.signTape_law bit exactService bit_law n t

end BlockFlow.Impl.Services
