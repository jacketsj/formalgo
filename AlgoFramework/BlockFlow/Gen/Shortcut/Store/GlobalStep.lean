import BlockFlow.Gen.Shortcut.Store.GlobalState

/-!
# Refinement and counted work of one indexed elimination

The pure minimum-incidence step follows from queue selection and the
local pairing path. Endpoint notifications restore the snapshot cover.
Fresh handles and stale incidence scans are bounded by the local pairing
count, and every heap comparison is charged to the counted pops and
insertions using the actual leftist-heap comparison lemmas.
-/

namespace BlockFlow.Gen.Shortcut.GlobalStore

open Engine.Priority Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Refinement and resource changes for a successful indexed global step. -/
structure StepSpec (s out : GlobalStore V) : Prop where
  valid : out.Valid
  refines : GlobalStep s.logical out.logical
  count : out.remainingCount + 1 = s.remainingCount
  pairs_mono : s.pairs ≤ out.pairs
  fresh : out.store.slots.next ≤ s.store.slots.next + 2 * (out.pairs - s.pairs)
  stale : out.store.adjSize + out.skipped ≤ s.store.adjSize + s.skipped + 4 * (out.pairs - s.pairs)
  push_mono : s.pushes ≤ out.pushes
  push_le : out.pushes ≤ s.pushes + 2 * (out.pairs - s.pairs)
  pop_mono : s.pops ≤ out.pops
  charge : out.charge ≤ s.charge + (1 + (out.pushes + 1).log2) * (out.pushes - s.pushes) +
    (2 * (out.pushes + 1).log2) * (out.pops - s.pops)

-- Sketch: Every active vertex other than the selected one retains its
-- snapshot if its degree is unchanged; if notified, a new snapshot is
-- inserted. Queue length and active cardinality match their maintained
-- counters, and queue length plus cumulative pops equals pushes.
theorem valid_commit {s : GlobalStore V} (hs : s.Valid)
    {sel : SelectResult (heapQ V)} (hr : SelectSpec s.active s.store.degrees s.heap sel)
    {loc : ArcStore.LocalRunResult V} (hl : ArcStore.LocalRunSpec s.store sel.vertex loc) :
    (s.commit sel loc).Valid := by
  let active := Function.update s.active sel.vertex false
  let xs := notifications active loc.store.degrees loc.touched
  have hbatch := (heapQ V).pushAll_spec xs hr.valid
  have he := (heapQ V).pushAllMeasured_eq (heapM V).push (heapM V).push_eq xs sel.queue
  have hperm := hbatch.2
  have hlen := hperm.length_eq
  simp only [List.length_append] at hlen
  have hpop := hr.length_pops
  rw [← hs.queueLen] at hpop
  have hsel : sel.vertex ∈ s.activeSet := (s.mem_activeSet _).mpr hr.live
  refine ⟨hl.valid, ?_, ?_, ?_, ?_, ?_⟩
  · rw [commit_activeSet, card_erase_of_mem hsel]
    change s.remainingCount - 1 = _
    rw [hs.count]
  · change (heapQ V).Valid (((heapQ V).pushAllMeasured (heapM V).push xs sel.queue).1)
    rw [he]
    exact hbatch.1
  · change s.queueLen - sel.pops + xs.length =
      ((heapQ V).contents (((heapQ V).pushAllMeasured (heapM V).push xs sel.queue).1)).length
    rw [he]
    change s.queueLen - sel.pops + xs.length = ((heapQ V).contents ((heapQ V).pushAll xs sel.queue)).length
    omega
  · intro w hw
    change active w = true at hw
    have hn : w ≠ sel.vertex := by
      intro hh
      subst w
      simp [active] at hw
    have ha : s.active w = true := by simpa [active, Function.update_of_ne hn] using hw
    change (w, loc.store.degrees w) ∈
      (heapQ V).contents (((heapQ V).pushAllMeasured (heapM V).push xs sel.queue).1)
    rw [he]
    apply hperm.mem_iff.mpr
    apply List.mem_append.mpr
    by_cases ht : w ∈ loc.touched
    · exact Or.inl (mem_notifications active loc.store.degrees hw ht)
    · exact Or.inr (hl.degree_other w hn ht ▸ hr.cover w ha hn)
  · have hc := hs.accounting
    change s.queueLen - sel.pops + xs.length + (s.pops + sel.pops) = s.pushes + xs.length
    omega

-- Sketch: The selected minimum uses exactly the indexed degree of each
-- reference vertex. The local path refines the resulting live list and the
-- active cell update removes the selected vertex.
theorem commit_refines {s : GlobalStore V} (hs : s.Valid)
    {sel : SelectResult (heapQ V)} (hr : SelectSpec s.active s.store.degrees s.heap sel)
    {loc : ArcStore.LocalRunResult V} (hl : ArcStore.LocalRunSpec s.store sel.vertex loc) :
    GlobalStep s.logical (s.commit sel loc).logical := by
  refine ⟨sel.vertex, (s.mem_activeSet _).mpr hr.live, ?_, loc.pairs, hl.complete,
    commit_activeSet s sel loc, rfl⟩
  intro w hw
  change degree s.store.view sel.vertex ≤ degree s.store.view w
  rw [← hs.store.degrees_eq, ← hs.store.degrees_eq]
  exact hr.minimum w ((s.mem_activeSet w).mp hw)

-- Sketch: The old queue length is at most the total number of pushes; the
-- batch cannot make the queue larger than the new total. Use that common
-- size cap for both leftist comparison bounds and combine the exact costs.
theorem commit_charge {s : GlobalStore V} (hs : s.Valid)
    {sel : SelectResult (heapQ V)} (hr : SelectSpec s.active s.store.degrees s.heap sel)
    (hc : sel.charge ≤ 2 * (s.queueLen + 1).log2 * sel.pops)
    (loc : ArcStore.LocalRunResult V) :
    let out := s.commit sel loc
    out.charge ≤ s.charge + (1 + (out.pushes + 1).log2) * (out.pushes - s.pushes) +
      (2 * (out.pushes + 1).log2) * (out.pops - s.pops) := by
  let active := Function.update s.active sel.vertex false
  let xs := notifications active loc.store.degrees loc.touched
  let cap := s.pushes + xs.length
  have he := (heapQ V).pushAllMeasured_eq (heapM V).push (heapM V).push_eq xs sel.queue
  have hpop := hr.length_pops
  rw [← hs.queueLen] at hpop
  have ha := hs.accounting
  have hcap : s.queueLen ≤ cap := by dsimp [cap]; omega
  have hp : sel.charge ≤ 2 * (cap + 1).log2 * sel.pops :=
    hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Queue.log2_succ_le hcap)))
  have hb := (heapQ V).pushAllCost_le (fun x q => ((heapM V).push x q).2)
    (capacity := cap) (unit := 1 + (cap + 1).log2) heap_push_bound xs hr.valid
    (by dsimp [cap]; omega)
  change s.charge + sel.charge + (((heapQ V).pushAllMeasured (heapM V).push xs sel.queue).2) ≤
    s.charge + (1 + (cap + 1).log2) * (s.pushes + xs.length - s.pushes) +
      (2 * (cap + 1).log2) * (s.pops + sel.pops - s.pops)
  rw [he, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  omega

-- Sketch: Current snapshot cover and positive remaining cardinality make
-- live selection succeed. Balanced validity makes the locally indexed
-- elimination succeed. Commit preserves the representation invariant and
-- refines a mathematical global step, with counted work from both loops.
theorem step_correct (s : GlobalStore V) (hs : s.Valid) (hne : 0 < s.remainingCount)
    (hv : ∀ a ∈ s.store.view, a.Valid)
    (hb : ∀ v, s.active v = true → balance s.store.view v = 0) :
    ∃ out, s.step = some out ∧ StepSpec s out := by
  have hex : ∃ v, s.active v = true := by
    have hcard : 0 < s.activeSet.card := hs.count ▸ hne
    obtain ⟨v, hv⟩ := card_pos.mp hcard
    exact ⟨v, (s.mem_activeSet _).mp hv⟩
  obtain ⟨sel, he, hr, hc⟩ := takeLiveFuel_correct (heapM V) s.active s.store.degrees
    s.queueLen s.heap hs.queue hs.cover hex hs.queueLen.ge _ _
    hs.queueLen.ge heap_pop_bound
  obtain ⟨loc, hl, hloc⟩ := ArcStore.runLocal_correct s.store sel.vertex hs.store hv
    (hb _ hr.live)
  let out := s.commit sel loc
  let active := Function.update s.active sel.vertex false
  let xs := notifications active loc.store.degrees loc.touched
  have hnotify : xs.length ≤ 2 * loc.pairs :=
    (notifications_length_le active loc.store.degrees loc.touched).trans_eq hloc.touched_length
  refine ⟨out, by simp [step, he, hl, out], valid_commit hs hr hloc, commit_refines hs hr hloc,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, commit_charge hs hr hc loc⟩
  · change s.remainingCount - 1 + 1 = s.remainingCount
    omega
  · change s.pairs ≤ s.pairs + loc.pairs
    omega
  · change loc.store.slots.next ≤ s.store.slots.next + 2 * (s.pairs + loc.pairs - s.pairs)
    rw [Nat.add_sub_cancel_left]
    exact hloc.fresh_le
  · change loc.store.adjSize + (s.skipped + loc.skipped) ≤
      s.store.adjSize + s.skipped + 4 * (s.pairs + loc.pairs - s.pairs)
    rw [Nat.add_sub_cancel_left]
    have h := hloc.stale_budget
    omega
  · change s.pushes ≤ s.pushes + xs.length
    omega
  · change s.pushes + xs.length ≤ s.pushes + 2 * (s.pairs + loc.pairs - s.pairs)
    omega
  · change s.pops ≤ s.pops + sel.pops
    omega

end BlockFlow.Gen.Shortcut.GlobalStore
