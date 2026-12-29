import BlockFlow.Impl.Runtime.Attempt
import BlockFlow.Algo.Solve

/-!
# The numerical retry service without any ghost system argument

Run each supplied attempt until its iterate passes the same residual
test as the verified solver. The equality below holds on the entire
request tree, even for providers with no algebraic guarantees.
-/

namespace BlockFlow.Impl.Runtime

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Algo

variable {V : Type} [Inhabited V] {N p q : ℕ}

/-- Select the first acceptable attempt. -/
def solve (d : SysData V N p q) (cf : FCoefs V N)
    (h eta rate cut : V) (D up down bis K : ℕ) :
    List (Fin K → Fin D × Fin D) →
      Method (OpRet V) (Option ((Fin N → V) × (Fin p → V)))
  | [] => pure none
  | g :: gs => do
    let z ← (attempt d rate cut D up down bis (List.ofFn g)).link (fProv cf h)
    let ok ← (residualCheckM d eta z.1 z.2).link (fProv cf h)
    if ok then pure (some z) else solve d cf h eta rate cut D up down bis K gs

omit [Inhabited V] in
-- Sketch: A pure response requests nothing under any reduction.
private theorem pure_link {Q A : Type} {R : Q → Type}
    (f : Method.Reduction R (OpRet V)) (x : A) :
    (pure x : Method R A).link f = pure x := rfl

-- Sketch: Each attempt always returns a state. Substitute that identity
-- under the scalar reduction and recurse in the failed test branch.
theorem solve_eq (S : SaddleSystem) (d : SysData V S.N S.p S.q) (cf : FCoefs V S.N)
    (h eta rate cut : V) (D up down bis K : ℕ) (gs : List (Fin K → Fin D × Fin D)) :
    solveM S d cf h eta rate cut D up down bis K gs =
      solve d cf h eta rate cut D up down bis K gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [solveM, solve, attempt_eq, Method.link_bind]
    simp only [bind_assoc, pure_link, pure_bind, ih]

end BlockFlow.Impl.Runtime
