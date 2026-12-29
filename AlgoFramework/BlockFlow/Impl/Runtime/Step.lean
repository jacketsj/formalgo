import BlockFlow.Gen.ObjectSubstitution
import BlockFlow.Algo.Trial

/-!
# The per-draw action on numerical state only

The executable action has no saddle-system argument. It dispatches
to the verified numerical operations, retaining the exact order of
service queries, including short-circuiting on a stop or empty choice.
-/

namespace BlockFlow.Impl.Runtime

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Algo

variable {V : Type} [Inhabited V] {N p q : ℕ}

def updateM (d : SysData V N p q) (up down bis : ℕ)
    (s : SolverSt V N p q) (k : Fin (p + q)) : Method (LRet V N) (SolverSt V N p q) :=
  Fin.addCases (fun j => priceM d s j) (fun i => blockM d up down bis s i) k

def stepM (d : SysData V N p q) (rate cut : V) (D up down bis : ℕ)
    (s : SolverSt V N p q) (x : Fin D × Fin D) :
    Method (LRet V N) (Bool × SolverSt V N p q) := do
  let stopped ← stopM d cut s
  if stopped then pure (false, s)
  else
    match ← optM d rate D s x with
    | none => pure (true, s)
    | some k =>
      let s' ← updateM d up down bis s k
      pure (true, s')

variable (S : SaddleSystem) (d : SysData V S.N S.p S.q) (rate cut : V)
    (D up down bis : ℕ) (init s : SolverSt V S.N S.p S.q)

-- Sketch: The ignored acknowledgment can be erased on either branch.
theorem update_eq (k : Fin (S.p + S.q)) :
    (do
      let z ← (solverObj S d rate cut D up down bis init).update
        (Fin.addCases (fun j => Req.price j) (fun i => Req.block i) k) s
      pure (true, z.2)) = (do
        let s' ← updateM d up down bis s k
        pure (true, s')) := by
  refine Fin.addCases ?_ ?_ k <;> intro i <;>
    simp only [updateM, Fin.addCases_left, Fin.addCases_right, solverObj, bind_assoc, pure_bind]

-- Sketch: Expand the stop and choice calls in order, then split their
-- returned control tags, without interpreting the numerical questions.
theorem step_eq (x : Fin D × Fin D) :
    (solverObj S d rate cut D up down bis init).runWith
      (trialStep (V := V) S x) s = stepM d rate cut D up down bis s x := by
  simp only [trialStep, Object.runWith_bind, Object.runWith_ask, solverObj, bind_assoc,
    pure_bind, stepM]
  congr 1
  funext stopped
  cases stopped with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, if_false, Object.runWith_bind, Object.runWith_ask,
      bind_assoc, pure_bind]
    congr 1
    funext k
    cases k with
    | none => rfl
    | some k =>
      simp only [Object.runWith_bind, Object.runWith_ask, Object.runWith_pure]
      exact update_eq S d rate cut D up down bis init s k

end BlockFlow.Impl.Runtime
