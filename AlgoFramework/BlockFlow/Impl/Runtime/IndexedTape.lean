import BlockFlow.Impl.Runtime.Solve

/-!
# Lazy indexed traversal of represented trial tapes

A supplied trial already supports indexed access. Iterate only the
requested positions until the stopping comparison or exhaustion,
avoiding an eager conversion of the full tape into a list. The
same numerical requests are issued on every reply path, including
the partial prefix of a prepaid, aborted attempt.
-/

namespace BlockFlow.Impl.Runtime

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Algo

variable {V : Type} [Inhabited V] {N p q K : ℕ}

/-- Visit a bounded consecutive suffix of the actual indexed tape.
The current offset and remaining fuel are the only local cursors. -/
def advanceIndexed (d : SysData V N p q) (rate cut : V) (D up down bis : ℕ)
    (g : Fin K → Fin D × Fin D) : (fuel i : ℕ) → i + fuel ≤ K →
      SolverSt V N p q → Method (LRet V N) (SolverSt V N p q)
  | 0, _, _, s => pure s
  | fuel + 1, i, hi, s => do
      let z ← stepM d rate cut D up down bis s (g ⟨i, by omega⟩)
      if z.1 then advanceIndexed d rate cut D up down bis g fuel (i + 1) (by omega) z.2
      else pure z.2

/-- The indexed cursor visits precisely the consecutive list
specified by the original trial only as far as its stop branch. -/
-- Sketch: Split the mathematical suffix into its head and tail;
-- the successor offset indexes the same finite positions.
theorem advanceIndexed_eq (d : SysData V N p q) (rate cut : V) (D up down bis : ℕ)
    (g : Fin K → Fin D × Fin D) (fuel i : ℕ) (hi : i + fuel ≤ K)
    (s : SolverSt V N p q) :
    advanceIndexed d rate cut D up down bis g fuel i hi s =
      advance d rate cut D up down bis
        (List.ofFn fun j : Fin fuel => g ⟨i + j.val, by omega⟩) s := by
  induction fuel generalizing i s with
  | zero => rfl
  | succ fuel ih =>
    rw [advanceIndexed, List.ofFn_succ, advance]
    congr 1
    funext z
    split
    · have he : (fun j : Fin fuel => g ⟨i + 1 + j.val, by omega⟩) =
          (fun j : Fin fuel => g ⟨i + j.succ.val, by omega⟩) := by
        funext j
        congr 1
        apply Fin.ext
        simp only [Fin.val_succ]
        omega
      rw [ih _ _ z.2, he]
    · rfl

/-- Initialize one actual trial and traverse the indexed tape
without materializing a list of its entries. -/
def attemptIndexed (d : SysData V N p q) (rate cut : V) (D up down bis : ℕ)
    (g : Fin K → Fin D × Fin D) :
    Method (LRet V N) ((Fin N → V) × (Fin p → V)) := do
  let init ← buildM d
  let s ← advanceIndexed d rate cut D up down bis g K 0 (by omega) init
  pure (s.r, s.v)

/-- The indexed trial has exactly the existing method's service trace. -/
-- Sketch: Substitute the suffix equality at offset zero.
theorem attemptIndexed_eq (d : SysData V N p q) (rate cut : V) (D up down bis : ℕ)
    (g : Fin K → Fin D × Fin D) :
    attemptIndexed d rate cut D up down bis g =
      attempt d rate cut D up down bis (List.ofFn g) := by
  unfold attemptIndexed attempt
  congr 1
  funext init
  rw [advanceIndexed_eq]
  simp only [Nat.zero_add, Fin.eta]

/-- Execute the retry list using indexed draws and the same numerical
acceptance checks. -/
def solveIndexed (d : SysData V N p q) (cf : FCoefs V N)
    (h eta rate cut : V) (D up down bis : ℕ)
    (K : ℕ) : List (Fin K → Fin D × Fin D) →
      Method (OpRet V) (Option ((Fin N → V) × (Fin p → V)))
  | [] => pure none
  | g :: gs => do
      let z ← (attemptIndexed d rate cut D up down bis g).link (fProv cf h)
      let ok ← (residualCheckM d eta z.1 z.2).link (fProv cf h)
      if ok then pure (some z) else solveIndexed d cf h eta rate cut D up down bis K gs

/-- The changed retry loop preserves all original numerical queries,
so existing exact correctness and prepaid scalar bounds transport
even on arbitrary replies. -/
-- Sketch: Substitute the indexed attempt identity at each retry.
theorem solveIndexed_eq (d : SysData V N p q) (cf : FCoefs V N)
    (h eta rate cut : V) (D up down bis K : ℕ)
    (gs : List (Fin K → Fin D × Fin D)) :
    solveIndexed d cf h eta rate cut D up down bis K gs =
      solve d cf h eta rate cut D up down bis K gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [solveIndexed, solve, attemptIndexed_eq, ih]

end BlockFlow.Impl.Runtime
