import MachineKit.HandleRouteIsolation

/-!
# Finite register transfers

Moving a statically known number of fields has constant cost. Source
expressions may depend on any registers outside the destination set.
An empty transfer is a single skip.
-/

namespace MachineKit.Control.Handles.Isolation
open Formalgo.Lib.IR

def overlay (e : Env) (dst val : Nat → Nat) : Nat → Env
  | 0 => e
  | k+1 => (overlay e dst val k).set (dst k) (val k)

variable {e : Env} {dst val : Nat → Nat} {k i : Nat}

theorem outside (h : ∀ j, j < k → i ≠ dst j) : overlay e dst val k i = e i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [overlay,Env.set_ne _ _ (h k (by omega))]
    exact ih fun j hj => h _ (by omega)

theorem inside (hinj : Function.Injective dst) (hi : i < k) :
    overlay e dst val k (dst i) = val i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [overlay]
    by_cases he : i = k
    · subst i
      exact Env.set_self ..
    · rw [Env.set_ne _ _ (fun h => he (hinj h))]
      exact ih (by omega)

def moves (dst : Nat → Var) (rhs : Nat → Expr) : Nat → Stmt
  | 0 => .skip
  | k+1 => .seq (moves dst rhs k) (.setVar (dst k) (rhs k))

theorem moves_formed (dst : Nat → Var) (rhs : Nat → Expr) (k : Nat) :
    (moves dst rhs k).wfCalls [] := by
  induction k <;> simp_all [moves,Stmt.wfCalls]

-- Sketch: At step i the environment is exactly the prefix overlay.
theorem moves_exec {W : Nat} {t : State} {rhs : Nat → Expr}
    (h : ∀ i, i < k → evalExpr W (overlay t.env dst val i) (rhs i) = some (val i)) :
    Exec [] W (moves dst rhs k) t {t with env := overlay t.env dst val k} (k+1) := by
  induction k with
  | zero => exact .skip _
  | succ k ih =>
    exact .seq (ih fun i hi => h i (by omega)) (.setVar _ (h k (by omega)))

theorem copy_exec {W : Nat} {t : State} {src : Nat → Var}
    (disjoint : ∀ i j, i < k → j < i → src i ≠ dst j)
    (read : ∀ i, i < k → t.env (src i) = val i)
    (fits : ∀ i, i < k → val i < W) :
    Exec [] W (moves dst (fun i => .var (src i)) k) t
      {t with env := overlay t.env dst val k} (k+1) := by
  apply moves_exec
  intro i hi
  simp [evalExpr,outside (fun j hj => disjoint i j hi hj),read i hi,fits i hi]

end MachineKit.Control.Handles.Isolation
