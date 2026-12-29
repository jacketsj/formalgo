import BlockFlow.Impl.Shortcut.LocalMeasure
import BlockFlow.Impl.Shortcut.SelectMeasure
import BlockFlow.Impl.Shortcut.GlobalState

/-!
# Measured global initialization and commit

The initialized store actually uses eager batch insertion. Heap
construction and commit reuse the existing integer-degree measured
queue operations. The population cap covers every possible inserted
notification, while successful local elimination reports exactly the
pairing count that pays its bounded notification list.
-/

namespace BlockFlow.Impl.Shortcut.GlobalState

open Engine Engine.Priority BlockFlow.Gen.Shortcut

variable {A V : Type} [DecidableEq V] {k : ℕ}

/-- Structural charge of a measured heap insertion batch. -/
def batchBill (xs : List (Snapshot V)) (cost : ℕ) : ℕ :=
  8 * (cost + xs.length)

-- Sketch: The batch returns the same heap as pushAll, with the
-- sum of its measured per-insertion comparison counts. Bound each
-- at the public population cap and pay its constant local work.
omit [DecidableEq V] in
theorem batch_work (xs : List (Snapshot V)) (q : (heapQ V).Rep) (cap : ℕ)
    (hq : (heapQ V).Valid q) (hc : xs.length + ((heapQ V).contents q).length ≤ cap) :
    let out := (heapQ V).pushAllMeasured (heapM V).push xs q
    (heapQ V).Valid out.1 ∧
      ((heapQ V).contents out.1).length = ((heapQ V).contents q).length + xs.length ∧
      batchBill xs out.2 ≤ heapUnit cap * xs.length := by
  rw [Queue.pushAllMeasured_eq _ _ (heapM V).push_eq]
  have hs := (heapQ V).pushAll_spec xs hq
  have hlen := (heapQ V).length_pushAll xs hq
  have hcost := (heapQ V).pushAllCost_le (fun x q => ((heapM V).push x q).2)
    (unit := 1 + (cap + 1).log2) (fun x q hq hc => heap_push_bound x q hq hc) xs hq hc
  refine ⟨hs.1, ?_, ?_⟩
  · change ((heapQ V).contents ((heapQ V).pushAll xs q)).length = _
    omega
  unfold batchBill heapUnit
  calc
    _ ≤ 8 * ((1 + (cap + 1).log2) * xs.length + xs.length) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right hcost _)
    _ ≤ _ := by
      have h : 8 * ((1 + (cap + 1).log2) * xs.length + xs.length) =
        (8 * ((cap + 1).log2 + 2)) * xs.length := by ring
      rw [h]
      exact Nat.mul_le_mul_right _ (by omega)

/-- Actual eager initialization with the measured heap batch. The
fixed linear block pays the slot/adjacency insertions, allocating
the indexed vectors, and constructing the seed snapshots. -/
def startMeasured (idx : V ↪ Fin k) (vs : List V) (es : List (Record A V)) :
    Charged (GlobalState A V k) :=
  let store := Store.insertAllEager idx es Store.emptyEager
  let xs := vs.map fun v => (v, store.degree idx v)
  let heap := (heapQ V).pushAllMeasured (heapM V).push xs (heapQ V).empty
  ⟨⟨store, activate idx vs, vs.length, heap.1, vs.length, 0, 0, vs.length, 0, heap.2⟩,
    16 * (k + es.length + vs.length + 1) + batchBill xs heap.2⟩

-- Sketch: The eager slot batch equals the original store batch;
-- identical degree snapshots therefore produce the same heap.
omit [DecidableEq V] in
theorem startMeasured_value (idx : V ↪ Fin k) (vs : List V) (es : List (Record A V)) :
    (startMeasured idx vs es).value = start idx vs es := by
  simp only [startMeasured, start, Store.insertAllEager_eq, Store.emptyEager_eq]

-- Sketch: The initial slot/stack lengths follow their insertion
-- identities. The measured heap starts empty and inserts one snapshot
-- per designated vertex, giving validity, length and work at the cap.
theorem startMeasured_work (idx : V ↪ Fin k) (vs : List V) (es : List (Record A V))
    (cap : ℕ) (hc : vs.length ≤ cap) :
    let out := startMeasured idx vs es
    out.value.store.credit = 2 * es.length ∧
    out.value.store.slots.size = es.length ∧
    out.value.queueLen = vs.length ∧ (heapQ V).Valid out.value.heap ∧
    ((heapQ V).contents out.value.heap).length = out.value.queueLen ∧
    out.cost ≤ 16 * (k + es.length + vs.length + 1) + heapUnit cap * vs.length := by
  let store := Store.insertAllEager idx es Store.emptyEager
  let xs := vs.map fun v => (v, store.degree idx v)
  have hxs : xs.length = vs.length := by simp [xs]
  have hcap : xs.length + ((heapQ V).contents (heapQ V).empty).length ≤ cap := by
    rw [hxs, (heapQ V).empty_contents]
    simpa using hc
  have hb := batch_work xs (heapQ V).empty cap (heapQ V).empty_valid hcap
  refine ⟨?_, ?_, rfl, hb.1, ?_, ?_⟩
  · change store.credit = _
    simp [store, Store.credit_insertAllEager, Store.credit_emptyEager]
  · change store.slots.size = _
    simp [store, Store.slots_insertAllEager, Store.emptyEager]
  · change ((heapQ V).contents ((heapQ V).pushAllMeasured (heapM V).push xs (heapQ V).empty).1).length = vs.length
    rw [hb.2.1, (heapQ V).empty_contents, List.length_nil, Nat.zero_add, hxs]
  · change 16 * (k + es.length + vs.length + 1) +
      batchBill xs ((heapQ V).pushAllMeasured (heapM V).push xs (heapQ V).empty).2 ≤ _
    exact Nat.add_le_add_left (by rw [← hxs]; exact hb.2.2) _

/-- Commit with the actual measured insertion batch. The cost of
collecting endpoint notifications is linear in the retained touched
list, including notifications which are filtered out as inactive. -/
def commitMeasured (idx : V ↪ Fin k) (s : GlobalState A V k) (sel : SelectResult (heapQ V))
    (loc : LocalReply A V k) : Charged (GlobalState A V k) :=
  let active := writeCell idx s.active sel.vertex false
  let xs := GlobalStore.notifications (readCell idx active) (loc.store.degree idx) loc.touched
  let batch := (heapQ V).pushAllMeasured (heapM V).push xs sel.queue
  ⟨⟨loc.store, active, s.remainingCount - 1, batch.1,
    s.queueLen - sel.pops + xs.length, s.pairs + loc.pairs, s.skipped + loc.skipped,
    s.pushes + xs.length, s.pops + sel.pops, s.charge + sel.charge + batch.2⟩,
    batchBill xs batch.2 + 4 * loc.touched.length + 12⟩

-- Sketch: The actual store, notifications, counters and heap
-- batch are those of the original commit.
omit [DecidableEq V] in
theorem commitMeasured_value (idx : V ↪ Fin k) (s : GlobalState A V k)
    (sel : SelectResult (heapQ V)) (loc : LocalReply A V k) :
    (commitMeasured idx s sel loc).value = s.commit idx sel loc := rfl

-- Sketch: Filtering notifications cannot increase their number.
-- The bounded pair count pays all newly inserted snapshots.
-- Charge both their insertion cost and their added live-queue
-- credit, retaining the exact queue length and heap validity.
theorem commitMeasured_work (idx : V ↪ Fin k) (s : GlobalState A V k)
    (sel : SelectResult (heapQ V)) (loc : LocalReply A V k) (cap : ℕ)
    (hq : (heapQ V).Valid sel.queue)
    (hlen : ((heapQ V).contents sel.queue).length + sel.pops = s.queueLen)
    (htouch : loc.touched.length ≤ 2 * loc.pairs)
    (hc : ((heapQ V).contents sel.queue).length + 2 * loc.pairs ≤ cap) :
    let out := commitMeasured idx s sel loc
    (heapQ V).Valid out.value.heap ∧
    ((heapQ V).contents out.value.heap).length = out.value.queueLen ∧
    out.value.queueLen ≤ ((heapQ V).contents sel.queue).length + 2 * loc.pairs ∧
    out.cost + heapUnit cap * out.value.queueLen ≤
      heapUnit cap * ((heapQ V).contents sel.queue).length + (4 * heapUnit cap + 8) * loc.pairs + 12 := by
  let active := writeCell idx s.active sel.vertex false
  let xs := GlobalStore.notifications (readCell idx active) (loc.store.degree idx) loc.touched
  let batch := (heapQ V).pushAllMeasured (heapM V).push xs sel.queue
  have hx : xs.length ≤ loc.touched.length := GlobalStore.notifications_length_le _ _ _
  have hb := batch_work xs sel.queue cap hq (by omega)
  have hqLen : s.queueLen - sel.pops = ((heapQ V).contents sel.queue).length := by omega
  refine ⟨hb.1, ?_, ?_, ?_⟩
  · change ((heapQ V).contents batch.1).length = s.queueLen - sel.pops + xs.length
    rw [hb.2.1, hqLen]
  · change s.queueLen - sel.pops + xs.length ≤ _
    omega
  · change batchBill xs batch.2 + 4 * loc.touched.length + 12 +
      heapUnit cap * (s.queueLen - sel.pops + xs.length) ≤ _
    rw [hqLen]
    have hp := Nat.mul_le_mul_left (heapUnit cap) (hx.trans htouch)
    have ht := Nat.mul_le_mul_left 4 htouch
    have he : heapUnit cap * (((heapQ V).contents sel.queue).length + xs.length) =
        heapUnit cap * ((heapQ V).contents sel.queue).length + heapUnit cap * xs.length := by rw [Nat.mul_add]
    rw [he]
    have hcoef : (4 * heapUnit cap + 8) * loc.pairs =
        2 * (heapUnit cap * (2 * loc.pairs)) + 4 * (2 * loc.pairs) := by ring
    rw [hcoef]
    have hbatch := hb.2.2
    change batchBill xs batch.2 ≤ heapUnit cap * xs.length at hbatch
    omega

end BlockFlow.Impl.Shortcut.GlobalState
