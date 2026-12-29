import BlockFlow.Impl.Runtime.Step

/-!
# Untagged trial execution

After the stop branch or the end of the list, the read request
exposes the two arrays already stored in the solver state. The
iteration itself only needs the dimensions in the data.
-/

namespace BlockFlow.Impl.Runtime

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Algo

variable {V : Type} [Inhabited V] {N p q : ℕ}

/-- Advance until stopping or exhaustion. -/
def advance (d : SysData V N p q) (rate cut : V) (D up down bis : ℕ) :
    List (Fin D × Fin D) → SolverSt V N p q → Method (LRet V N) (SolverSt V N p q)
  | [], s => pure s
  | x :: xs, s => do
    let z ← stepM d rate cut D up down bis s x
    if z.1 then advance d rate cut D up down bis xs z.2 else pure z.2

/-- Initialize, execute one trial, and read the two state arrays. -/
def attempt (d : SysData V N p q) (rate cut : V) (D up down bis : ℕ)
    (xs : List (Fin D × Fin D)) :
    Method (LRet V N) ((Fin N → V) × (Fin p → V)) := do
  let init ← buildM d
  let s ← advance d rate cut D up down bis xs init
  pure (s.r, s.v)

variable (S : SaddleSystem) (d : SysData V S.N S.p S.q) (rate cut : V)
    (D up down bis : ℕ)

-- Sketch: Interpret one client action using step_eq. In the stopping
-- case the object simply reads the current state. Otherwise recurse.
theorem advance_eq (init : SolverSt V S.N S.p S.q) (xs : List (Fin D × Fin D))
    (s : SolverSt V S.N S.p S.q) :
    (solverObj S d rate cut D up down bis init).runWith (trial (V := V) S xs) s =
      (do
        let t ← advance d rate cut D up down bis xs s
        pure (Resp.state t.r t.v, t)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [trial, Object.runWith_bind, step_eq, advance, bind_assoc]
    congr 1
    funext z
    rcases z with ⟨b, s'⟩
    cases b
    · rfl
    · exact ih s'

-- Sketch: Remove the final object state after the read operation.
theorem attempt_eq (xs : List (Fin D × Fin D)) :
    trialRun S d rate cut D up down bis xs =
      (do
        let z ← attempt d rate cut D up down bis xs
        pure (Resp.state z.1 z.2)) := by
  simp only [trialRun, advance_eq, attempt, bind_assoc, pure_bind]

end BlockFlow.Impl.Runtime
