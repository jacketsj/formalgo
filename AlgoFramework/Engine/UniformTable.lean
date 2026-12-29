import Mathlib.Data.Fintype.Pi
import Engine.UniformPair

/-!
# Uniform vectors built by appending fresh draws

The most recent outcome is written once at the end of a vector.
The resulting index function has the uniform finite law, including
at dimension zero. No chain of deferred functional updates is used.
-/

namespace Engine.Coin

variable {A Q : Type} {R : Q → Type} (p : Method R A)

/-- Store one independent outcome per cell. -/
def collect : (n : ℕ) → Method R (Vector A n)
  | 0 => pure #v[]
  | n + 1 => do
    let t ← collect n
    let a ← p
    pure (t.push a)

/-- Read the completed table by index. -/
def table (n : ℕ) : Method R (Fin n → A) := do
  let t ← collect p n
  pure (Method.readVector t)

-- Sketch: The old prefix is unchanged, and the last index holds
-- the new result. These are the two cases of the tuple equivalence.
theorem read_push {n : ℕ} (v : Vector A n) (x : A) :
    Method.readVector (v.push x) =
      (Fin.snocEquiv (fun _ : Fin (n + 1) => A)) (x, Method.readVector v) := by
  change _ = Fin.snoc (α := fun _ => A) (Method.readVector v) x
  funext i
  cases i using Fin.lastCases with
  | last => simp [Method.readVector]
  | cast i => simp [Method.readVector, Vector.getElem_push_lt i.isLt]

-- Sketch: The observable table extension pairs the smaller table
-- with the next draw by appending a coordinate.
theorem table_succ (n : ℕ) :
    table p (n + 1) = pair (table p n) p
      ((Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (n + 1) => A))) := by
  simp only [table, collect, pair, bind_assoc, pure_bind, read_push]
  rfl

-- Sketch: Exactly one draw per cell, including the empty table.
theorem table_within {price : Q → ℕ} {b : ℕ} (hp : p.Within price b) (n : ℕ) :
    (table p n).Within price (n * b) := by
  induction n with
  | zero => exact Method.within_pure _ _
  | succ n ih =>
    rw [table_succ, Nat.succ_mul]
    exact pair_within ih hp _

-- Sketch: The empty function is unique. The successor case uses
-- independent product mass transported through the tuple equivalence.
theorem table_uniform [Fintype A] [Nonempty A] (provide : ∀ q, PMF (R q))
    (h : p.interpret provide = PMF.uniformOfFintype A) (n : ℕ) :
    (table p n).interpret provide = PMF.uniformOfFintype (Fin n → A) := by
  induction n with
  | zero => exact pure_uniform _
  | succ n ih =>
    rw [table_succ]
    exact pair_uniform provide ih h _

end Engine.Coin
