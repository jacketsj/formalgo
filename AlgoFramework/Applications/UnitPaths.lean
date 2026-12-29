import Engine.ReleaseOrder
import Trials.BFS

namespace UnitPaths

open Engine
open scoped BigOperators

variable {n : Nat}

abbrev Graph (n : Nat) := Fin n → List (Fin n)

def edge (adj : Graph n) (u v : Fin n) : Bool := decide (v ∈ adj u)

def routing (adj : Graph n) (root : Fin n) : Routing (Fin n) Nat (Fin n) where
  seeds := [(root, 0)]
  rules := adj
  fire := fun d v => (v, d + 1)

theorem realizes (adj : Graph n) (root : Fin n) :
    (routing adj root).Realizes id (fun v d => BFSTrial.Walk (edge adj) root d v) := by
  apply Routing.Realizes.of_induction
  · intro a b _ h
    exact ⟨rfl, Nat.succ_le_succ h⟩
  · intro d _
    exact Nat.le_succ d
  · intro v d h
    simp only [routing, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .zero
  · intro _ _ _ h he
    exact .hop h (by simpa [edge, routing] using he)
  · intro P seed step v d h
    induction h with
    | zero => exact seed (by simp [routing])
    | hop _ he ih => exact step ih (by simpa [edge, routing] using he)

def bfs (adj : Graph n) (root : Fin n) (store : Routing.Store (Fin n) Nat) :=
  (routing adj root).fifoOutput store

/-- Each reachable vertex gets its shortest hop count. Unreachable vertices get `none`. -/
theorem shortest (adj : Graph n) (root : Fin n) (store : Routing.Store (Fin n) Nat) :
    Optimum (fun v d => BFSTrial.Walk (edge adj) root d v) (· ≤ ·) (bfs adj root store) := by
  apply (realizes adj root).fifo store Nat.succ (fun _ _ h => Nat.succ_le_succ h) Nat.le_succ
  · intro x hx y hy
    change x ∈ [(root, 0)] at hx
    change y ∈ [(root, 0)] at hy
    rw [List.mem_singleton.mp hx, List.mem_singleton.mp hy]
  · exact fun _ _ => rfl

/-- Pushes and successful pops are each bounded by one per adjacency
list entry plus the source seed. The FIFO meter counts elements moved during
reversals. Store operations and edge processing are outside these counters. -/
theorem queue_work (adj : Graph n) (root : Fin n) (store : Routing.Store (Fin n) Nat) :
    let run := (routing adj root).fifoRun store
    run.pushes ≤ 1 + ∑ v, (adj v).length ∧
    run.pops ≤ 1 + ∑ v, (adj v).length ∧
    run.charge ≤ run.pushes :=
  (routing adj root).fifo_work store

theorem agrees_heap (adj : Graph n) (root : Fin n) (store heapStore : Routing.Store (Fin n) Nat) :
    bfs adj root store = (routing adj root).output id heapStore (.heap _) :=
  Optimum.unique (shortest adj root store) ((realizes adj root).heap heapStore).1
    (fun _ _ => Nat.le_antisymm)

end UnitPaths
