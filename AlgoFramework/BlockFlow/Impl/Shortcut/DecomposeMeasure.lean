import BlockFlow.Impl.Shortcut.RunMeasureWork
import BlockFlow.Impl.Shortcut.Decompose

/-!
# Eager measured sparse matching decomposition

Run the actual signed-flow embedding, measured eager elimination,
and the allocated-slot extraction. The last scan is charged by the
returned physical array extent, which is bounded on every successful
path. A failed elimination retains its accumulated structural work
and performs no extraction. Erasing the meter gives exactly the
original opaque decomposition.
-/

namespace BlockFlow.Impl.Shortcut

open Engine BlockFlow.Spec BlockFlow.Gen.Shortcut

variable {A : Type} {n m : ℕ}

/-- Measured decomposition with actual eager storage in the bounded
loop. The embedding and terminal copy enumeration have a linear
structural visitation allowance. -/
def decomposeMeasured (G : Digraph n m) (f : Fin m → A) (s t : Fin n → A) :
    Method (OpRet A) (Charged (Option (DecompositionReply A n))) := do
  let es ← initialRecords G f s t
  let out ← GlobalState.runMeasured (terminalIndex n) (TerminalVertex.originalList n) es
  pure ⟨out.value.map ofState, 16 * (m + 3 * n + 1) + out.cost +
    (out.value.map (fun z => 4 * z.store.slots.size + 4)).getD 0⟩

-- Sketch: The signed-flow embedding is unchanged, and erasing the
-- actual eager elimination gives the original successful or failed
-- result. The endpoint projection scans the same retained records.
theorem decomposeMeasured_value (G : Digraph n m) (f : Fin m → A) (s t : Fin n → A) :
    Charged.value <$> decomposeMeasured G f s t = decompose G f s t := by
  unfold decomposeMeasured decompose
  rw [← bind_pure_comp, bind_assoc]
  apply congrArg (fun next => initialRecords G f s t >>= next)
  funext es
  rw [bind_assoc]
  simp only [pure_bind]
  conv_rhs => rw [← GlobalState.runMeasured_value, ← bind_pure_comp, bind_assoc]
  congr 1

/-- Structural decomposition allowance, including a scan of every
allocated record handle on successful extraction. -/
def decomposeBudget (n m : ℕ) : ℕ :=
  let R := m + 2 * n
  let P := GlobalStore.pairingBudget n R
  16 * (m + 3 * n + 1) + GlobalState.eliminationBudget (3 * n) n R +
    (4 * (R + 2 * P) + 4)

-- Sketch: The actual embedding emits at most R records. Its local
-- elimination and physical extent are monotone in that record
-- envelope. Pay the final extraction only on successful results.
theorem decomposeMeasured_work (G : Digraph n m) (f : Fin m → A) (s t : Fin n → A) :
    (decomposeMeasured G f s t).Ensures (fun out => out.cost ≤ decomposeBudget n m) := by
  unfold decomposeMeasured
  rw [Method.ensures_bind]
  refine (initialRecords_size G f s t).weaken ?_
  intro es he
  rw [Method.ensures_bind]
  refine (GlobalState.runMeasured_work (terminalIndex n) (TerminalVertex.originalList n) es).weaken ?_
  intro out hout
  apply (Method.ensures_pure _ _).mpr
  rw [TerminalVertex.originalList_length] at hout
  have hcost := hout.1.trans (GlobalState.eliminationBudget_mono (3 * n) n he)
  have hp : GlobalStore.pairingBudget n es.length ≤ GlobalStore.pairingBudget n (m + 2 * n) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 he)
  cases h : out.value with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    unfold decomposeBudget
    dsimp only
    omega
  | some z =>
    simp only [Option.map_some, Option.getD_some]
    have hsize := hout.2 z h
    unfold decomposeBudget
    dsimp only
    omega

/-- The executable eager decomposition without the optional meter
in its result type. -/
def decomposeEager (G : Digraph n m) (f : Fin m → A) (s t : Fin n → A) :
    Method (OpRet A) (Option (DecompositionReply A n)) :=
  Charged.value <$> decomposeMeasured G f s t

-- Sketch: Projection equality preserves every opaque reply path.
theorem decomposeEager_eq (G : Digraph n m) (f : Fin m → A) (s t : Fin n → A) :
    decomposeEager G f s t = decompose G f s t := decomposeMeasured_value G f s t

end BlockFlow.Impl.Shortcut
