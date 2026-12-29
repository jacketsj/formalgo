import Engine.Dictionary
import Mathlib.Data.Nat.Basic

namespace Applications.BufferedMap
open Engine.Dictionary

universe u v w

variable {Key : Type u} {Value : Type v} [DecidableEq Key]
variable (base : Implementation Key Value)

structure State where
  stored : base.State
  pending : List (Key × Value)

def empty : State base := ⟨base.empty, []⟩

private def lookupPending (fallback : Key → Option Value) (query : Key) :
    List (Key × Value) → Option Value
  | [] => fallback query
  | (key, value) :: rest =>
    if key = query then some value else lookupPending fallback query rest

def lookup (state : State base) (query : Key) : Option Value :=
  lookupPending (base.lookup state.stored) query state.pending

/-- Commit the oldest entries first so the newest entry for a key wins.
Each recursive update contributes one to the count, including overwrites. -/
def flush (stored : base.State) : List (Key × Value) → base.State × Nat
  | [] => (stored, 0)
  | (key, value) :: rest =>
    let older := flush stored rest
    (base.update older.1 key value, older.2 + 1)

theorem flush_count (stored : base.State) (pending : List (Key × Value)) :
    (flush base stored pending).2 = pending.length := by
  induction pending with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨key, value⟩
    simp only [flush, List.length_cons, ih]

private theorem lookup_flush (stored : base.State) (pending : List (Key × Value))
    (query : Key) :
    base.lookup (flush base stored pending).1 query =
      lookupPending (base.lookup stored) query pending := by
  induction pending with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨key, value⟩
    simp only [flush, Implementation.lookup_update, lookupPending, ih]

/-- Return the new state and the number of entries actually committed. -/
def put (capacity : Nat) (state : State base) (key : Key) (value : Value) :
    State base × Nat :=
  let pending := (key, value) :: state.pending
  if pending.length < capacity then
    (⟨state.stored, pending⟩, 0)
  else
    let committed := flush base state.stored pending
    (⟨committed.1, []⟩, committed.2)

theorem lookup_put (capacity : Nat) (state : State base) (key : Key) (value : Value)
    (query : Key) :
    lookup base (put base capacity state key value).1 query =
      if key = query then some value else lookup base state query := by
  unfold put
  dsimp only
  split
  · rfl
  · simp only [lookup, lookupPending, lookup_flush]

def implementation (capacity : Nat) : Implementation Key Value where
  State := State base
  empty := empty base
  lookup := lookup base
  update state key value := (put base capacity state key value).1
  lookup_empty := base.lookup_empty
  lookup_update := lookup_put base capacity

/-- The functional dictionary provides a base with no additional assumptions
on keys or values. -/
def buffered (capacity : Nat) : Implementation Key Value :=
  implementation functional capacity

/-- The same adaptive client receives the same answers and leaves the same
observable map when started from either empty implementation. -/
theorem run_refines {Result : Type w} (capacity : Nat)
    (client : Program Key Value Result) :
    ((client.run (implementation base capacity) (empty base)).1,
      lookup base (client.run (implementation base capacity) (empty base)).2) =
    client.run functional (fun _ => none) :=
  client.run_from_empty (implementation base capacity)

theorem put_preserves_capacity {capacity : Nat} (positive : 0 < capacity)
    (state : State base) (key : Key) (value : Value) :
    (put base capacity state key value).1.pending.length < capacity := by
  unfold put
  dsimp only
  split
  · rename_i fits
    exact fits
  · exact positive

theorem put_balance (capacity : Nat) (state : State base) (key : Key) (value : Value) :
    (put base capacity state key value).2 + (put base capacity state key value).1.pending.length =
      state.pending.length + 1 := by
  unfold put
  dsimp only
  split
  · simp
  · simp [flush_count]

inductive Request (Key : Type u) (Value : Type v) where
  | read (key : Key)
  | put (key : Key) (value : Value)

def puts : List (Request Key Value) → Nat
  | [] => 0
  | .read _ :: rest => puts rest
  | .put _ _ :: rest => puts rest + 1

/-- Project a finite execution onto its final state and total flush count.
A read leaves both projections unchanged. -/
def run (capacity : Nat) : List (Request Key Value) → State base → State base × Nat
  | [], state => (state, 0)
  | .read _ :: rest, state => run capacity rest state
  | .put key value :: rest, state =>
    let first := put base capacity state key value
    let later := run capacity rest first.1
    (later.1, first.2 + later.2)

theorem run_preserves_capacity {capacity : Nat} (positive : 0 < capacity)
    (requests : List (Request Key Value)) (state : State base)
    (fits : state.pending.length < capacity) :
    (run base capacity requests state).1.pending.length < capacity := by
  induction requests generalizing state with
  | nil => exact fits
  | cons request rest ih =>
    cases request with
    | read _ => exact ih state fits
    | put key value => exact ih _ (put_preserves_capacity base positive state key value)

theorem buffer_below_capacity {capacity : Nat} (positive : 0 < capacity)
    (requests : List (Request Key Value)) :
    (run base capacity requests (empty base)).1.pending.length < capacity :=
  run_preserves_capacity base positive requests (empty base) positive

theorem run_balance (capacity : Nat) (requests : List (Request Key Value))
    (state : State base) :
    (run base capacity requests state).2 + (run base capacity requests state).1.pending.length =
      state.pending.length + puts requests := by
  induction requests generalizing state with
  | nil => simp [run, puts]
  | cons request rest ih =>
    cases request with
    | read _ => exact ih state
    | put key value =>
      have first := put_balance base capacity state key value
      have later := ih (put base capacity state key value).1
      simp only [run, puts]
      omega

theorem total_flushed_le_puts (capacity : Nat) (requests : List (Request Key Value)) :
    (run base capacity requests (empty base)).2 ≤ puts requests := by
  have balance := run_balance base capacity requests (empty base)
  change _ + _ = 0 + puts requests at balance
  omega

end Applications.BufferedMap
