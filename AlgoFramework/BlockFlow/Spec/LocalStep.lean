import BlockFlow.Spec.Ops
import BlockFlow.Rbcd.LocalSolve

/-!
# S1: services for a local block step (PLAN §3B, D12)

A local step needs scalar operations (L0) and evaluations of the system's block function `F`.
For a one-coordinate block `{c}`, `F r c` depends only on `r c` (`SaddleSystem.F_local`), so
the oracle question is `(c, t)` and the exact reply is `F (fun _ => t) c`. (Linear costs: a
closed form with O(1) scalar operations, so `fCost = O(1)`.)

Frozen (manager-written, PLAN D11/D12).
-/

namespace BlockFlow.Spec

open Engine BlockFlow.Rbcd

/-- Questions: a scalar operation, or an `F` evaluation on a one-coordinate block. -/
abbrev LQ (V : Type) (N : ℕ) := OpQ V ⊕ (Fin N × V)

/-- Reply shapes. -/
def LRet (V : Type) (N : ℕ) : LQ V N → Type
  | .inl q => OpRet V q
  | .inr _ => V

/-- Exact real replies for a saddle system. -/
def LR (S : SaddleSystem) : LQ ℝ S.N → Type
  | .inl q => OpR q
  | .inr (c, t) => {z : ℝ // z = S.F (fun _ => t) c}

/-- The exact reduction. -/
def exactL (S : SaddleSystem) : Method.Reduction (LRet ℝ S.N) (LR S)
  | .inl q => (exact q).link (fun q' => (Method.ask (R := LR S) (.inl q') : Method (LR S) _))
  | .inr (c, t) => do let z ← Method.ask (R := LR S) (.inr (c, t)); pure z.val

/-- Fees: scalar operations as in `opFee`, an `F` evaluation `fCost`. -/
def lFee {V : Type} {N : ℕ} (hCost fCost : ℕ) : LQ V N → ℕ
  | .inl q => opFee hCost q
  | .inr _ => fCost

end BlockFlow.Spec
