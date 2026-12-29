import BlockFlow.Applications.Circuit.Reverse.Gradient
import Engine.Charged

/-! # Structural and scalar work of circuit evaluation

This bill uses an indexed table model, with unit charges for
indexed reads, writes, append within reserved capacity, logical
shrink, and gate dispatch. Input loads and represented constants
are available through indexed access. The two table initializations,
forward reservation, and output read are charged explicitly.
Provider arithmetic and physical storage implementation have
their own costs.
-/
namespace BlockFlow.Applications.Circuit.Reverse

open Engine BlockFlow.Spec

variable {J n : ℕ} {V : Type}

/-- Gate dispatch, source or predecessor reads, and append. -/
def forwardStepWork (g : Gate J n) : Nat :=
  match g with
  | .input _ | .constant _ _ => 4
  | .add _ _ | .mul _ _ | .div _ _ => 5

/-- Gate dispatch, two logical shrinks, adjoint read, saved-value
reads, and input or predecessor read/write updates. -/
def backwardStepWork (g : Gate J n) : Nat :=
  match g with
  | .input _ => 8
  | .constant _ _ => 6
  | .add _ _ => 10
  | .mul _ _ => 12
  | .div _ _ => 13

def traversalWork : {n : Nat} → DAG J n → Nat
  | _, .empty => 0
  | _, .snoc d g => traversalWork d + forwardStepWork g + backwardStepWork g

def structuralWork (c : Circuit J) : Nat :=
  traversalWork c.dag + 2*c.size + J + 6

-- Sketch: The passes visit each stored gate once and have a
-- uniformly bounded structural charge per gate.
theorem traversalWork_le (d : DAG J n) : traversalWork d ≤ 18*n := by
  induction d with
  | empty => simp [traversalWork]
  | snoc earlier gate ih =>
    cases gate <;> simp only [traversalWork,forwardStepWork,backwardStepWork] <;> omega

theorem structuralWork_le (c : Circuit J) : structuralWork c ≤ 20*c.size+J+6 := by
  have h := traversalWork_le c.dag
  unfold structuralWork
  omega

-- The structural charge is a function of the stored topology.
-- It therefore applies to the original method for every sequence
-- of scalar replies, including those that are inexact.
def valueGradientCountedM (c : Circuit J) (literal : ℝ → V) (x : Fin J → V) :
    Method (OpRet V) (Charged (V × Vector V J)) := do
  let r ← valueGradientM c literal x
  pure (Charged.pay (structuralWork c) r)

theorem valueGradientCounted_exact (c : Circuit J) (x : Fin J → ℝ) :
    (evalExact (valueGradientCountedM c id x)).value = evalExact (valueGradientM c id x) := by
  unfold valueGradientCountedM
  rw [evalExact_bind,evalExact_pure]
  rfl

theorem valueGradientCounted_work (c : Circuit J) (literal : ℝ → V) (x : Fin J → V)
    (hCost : ℕ) :
    (valueGradientCountedM c literal x).Accounts (opFee hCost)
      (fun r t => r.cost+t ≤ 26*c.size+J+8) := by
  unfold valueGradientCountedM
  rw [Method.accounts_bind]
  refine (valueGradientM_work c literal x hCost).weaken fun r t ht => ?_
  change structuralWork c + (t+0) ≤ 26*c.size+J+8
  have hs := structuralWork_le c
  omega

end BlockFlow.Applications.Circuit.Reverse
