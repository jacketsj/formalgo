import BlockFlow.Spec.Budgeted
import BlockFlow.Impl.Runtime.Trim

/-!
# A prepaid solve after the public-depth trim

The layout fixes the length of every trim scan. A ticket can change
the numerical solver's dimensions and iteration counts, so guard its
entire dispatch with a separate allowance of scalar operations.
-/

namespace BlockFlow.Impl.Runtime

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Algo

variable {V : Type} [Inhabited V] {N p q : ℕ}

variable {n m J K : ℕ} (b : Context V n m J K) (f : Stage.Frame V n m J)

/-- Abort with no proposal before exceeding the dispatch allowance. -/
def limited (hCost budget depth : ℕ) (t : Option (Ticket V)) :
    Method (OpRet V) (Option (IpmPoint V n m J)) := do
  let lam ← trimLamM (trimInput b f) depth
  let g ← adjust b f lam
  match t with
  | none => pure none
  | some a => Method.budgeted (opFee hCost) budget none (dispatch b g a)

-- Sketch: The two trim scans have fixed bounds. The solver consumes
-- at most its prepaid fee regardless of the scalar replies.
theorem limited_within (hCost budget depth : ℕ) (t : Option (Ticket V)) :
    (limited b f hCost budget depth t).Within (opFee hCost)
      (20 * (J + 1) + 20 * (depth + 2) * ∑ j, (((trimInput b f).members j).length + 1)
        + (1 + m * 4 + budget)) := by
  unfold limited
  refine (trimLamM_within _ _ _).bind fun lam => ?_
  refine (adjust_within _ _ lam _).bind fun g => ?_
  cases t with
  | none => exact (Method.within_pure _ _).mono (Nat.zero_le _)
  | some a => exact Method.budgeted_within _ _ _ _

end BlockFlow.Impl.Runtime
