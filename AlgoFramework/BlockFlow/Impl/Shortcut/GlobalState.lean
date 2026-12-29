import BlockFlow.Impl.Shortcut.Local
import BlockFlow.Gen.Shortcut.Store.Initialize

/-!
# Opaque global state and initialized heap

The actual record array and the vertex vectors share an injective
index. Active membership is stored in a Boolean vector. The leftist
heap and its measured comparison counts depend only on integer degrees,
so the same verified heap operations serve both the opaque service and
the mathematical indexed model.
-/

namespace BlockFlow.Impl.Shortcut

open BlockFlow.Gen.Shortcut Engine.Priority

variable {A V : Type} [DecidableEq V] {k : ℕ}

/-- Actual global state. Scalar values occur only in the record array. -/
structure GlobalState (A V : Type) (k : ℕ) where
  store : Store A V k
  active : Vector Bool k
  remainingCount : ℕ
  heap : (heapQ V).Rep
  queueLen : ℕ
  pairs : ℕ
  skipped : ℕ
  pushes : ℕ
  pops : ℕ
  charge : ℕ

namespace GlobalState

/-- Initialize designated vertex membership using direct cell writes. -/
def activate (idx : V ↪ Fin k) (vs : List V) : Vector Bool k :=
  vs.foldr (fun v a => writeCell idx a v true) (Vector.replicate k false)

-- Sketch: Each cell write corresponds to setting the logical active bit.
theorem activate_interpret (idx : V ↪ Fin k) (vs : List V) :
    readCell idx (activate idx vs) = GlobalStore.activate vs := by
  induction vs with
  | nil => exact readCell_replicate idx false
  | cons v vs ih =>
    change readCell idx (writeCell idx (activate idx vs) v true) =
      Function.update (GlobalStore.activate vs) v true
    rw [readCell_write, ih]

/-- Interpret the exact scalar records and active-cell vector. -/
def interpret (idx : V ↪ Fin k) (s : GlobalState ℝ V k) : GlobalStore V :=
  ⟨s.store.interpret idx, readCell idx s.active, s.remainingCount, s.heap, s.queueLen,
    s.pairs, s.skipped, s.pushes, s.pops, s.charge⟩

/-- Build the initial record store and seed the integer priority queue. -/
def start (idx : V ↪ Fin k) (vs : List V) (es : List (Record A V)) : GlobalState A V k :=
  let store := Store.insertAll idx es Store.empty
  let xs := vs.map fun v => (v, store.degree idx v)
  let heap := (heapQ V).pushAllMeasured (heapM V).push xs (heapQ V).empty
  ⟨store, activate idx vs, vs.length, heap.1, vs.length, 0, 0, vs.length, 0, heap.2⟩

-- Sketch: The slot initialization and active bits commute with interpretation.
-- The queue sees the same degree cells and seeds, and all counters coincide.
theorem start_interpret (idx : V ↪ Fin k) (vs : List V) (es : List (Record ℝ V)) :
    (start idx vs es).interpret idx = GlobalStore.start vs (es.map Record.arc) := by
  let st := Store.insertAll idx es Store.empty
  have hs : st.interpret idx = ArcStore.insertAll (es.map Record.arc) ArcStore.empty := by
    rw [show st = Store.insertAll idx es Store.empty from rfl, Store.interpret_insertAll,
      Store.interpret_empty]
  have hd : st.degree idx = (ArcStore.insertAll (es.map Record.arc) ArcStore.empty).degrees :=
    congrArg ArcStore.degrees hs
  change GlobalStore.mk (st.interpret idx) (readCell idx (activate idx vs)) vs.length
    (((heapQ V).pushAllMeasured (heapM V).push (vs.map fun v => (v, st.degree idx v)) (heapQ V).empty).1)
    vs.length 0 0 vs.length 0
    (((heapQ V).pushAllMeasured (heapM V).push (vs.map fun v => (v, st.degree idx v)) (heapQ V).empty).2) = _
  rw [hs, activate_interpret, hd]
  rfl

/-- Read live minimum-degree snapshot, using the maintained heap length. -/
def select (idx : V ↪ Fin k) (s : GlobalState A V k) : Option (SelectResult (heapQ V)) :=
  takeLiveFuel (heapM V) (readCell idx s.active) (s.store.degree idx) s.queueLen s.heap

-- Sketch: Queue selection depends only on the active and degree cells,
-- not on scalar weights.
omit [DecidableEq V] in
theorem select_interpret (idx : V ↪ Fin k) (s : GlobalState ℝ V k) :
    select idx s = takeLiveFuel (heapM V) (s.interpret idx).active
      (s.interpret idx).store.degrees (s.interpret idx).queueLen (s.interpret idx).heap := rfl

/-- Commit a completed local elimination and push current snapshots only
for the still-active endpoints on its notification list. -/
def commit (idx : V ↪ Fin k) (s : GlobalState A V k) (sel : SelectResult (heapQ V))
    (loc : LocalReply A V k) : GlobalState A V k :=
  let active := writeCell idx s.active sel.vertex false
  let xs := GlobalStore.notifications (readCell idx active) (loc.store.degree idx) loc.touched
  let batch := (heapQ V).pushAllMeasured (heapM V).push xs sel.queue
  ⟨loc.store, active, s.remainingCount - 1, batch.1,
    s.queueLen - sel.pops + xs.length, s.pairs + loc.pairs, s.skipped + loc.skipped,
    s.pushes + xs.length, s.pops + sel.pops, s.charge + sel.charge + batch.2⟩

-- Sketch: A single Boolean vector write implements removal from the active
-- set. The notification and degree observations agree, so identical heap
-- batches and exact counter changes appear in both states.
theorem commit_interpret (idx : V ↪ Fin k) (s : GlobalState ℝ V k)
    (sel : SelectResult (heapQ V)) (loc : LocalReply ℝ V k) :
    (commit idx s sel loc).interpret idx = (s.interpret idx).commit sel (loc.interpret idx) := by
  simp only [commit, GlobalStore.commit, interpret, LocalReply.interpret, readCell_write]
  rfl

end GlobalState
end BlockFlow.Impl.Shortcut
