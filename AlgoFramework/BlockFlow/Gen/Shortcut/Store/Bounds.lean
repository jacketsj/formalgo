import BlockFlow.Gen.Shortcut.Store.Initialize

/-!
# Work bounds for initialized indexed elimination

The mathematical harmonic bound controls the number of pairings.
Fresh-handle allocation, stale-incidence scans and queue insertions are
linear in the input size plus this pairing count. Pops are paid by
insertions. Leftist key comparisons add one logarithmic factor.
Extraction of the output scans the allocated handle range once.

These are operation counts of the abstract indexed service. Pricing
indexed reads/writes, stack operations and scalar arithmetic requires
the corresponding implementation-level cost model.
-/

namespace BlockFlow.Gen.Shortcut.GlobalStore

open Engine

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Structural bound on the number of pairings from a list initialization. -/
def pairingBudget (vertices records : ℕ) : ℕ := 2 * records * (Nat.clog 2 vertices + 1)

/-- Structural bound on the number of heap insertions. -/
def pushBudget (vertices records : ℕ) : ℕ := vertices + 2 * pairingBudget vertices records

/-- Global refinement and work envelope of the initialized indexed service. -/
structure InitializedSpec (vs : List V) (es : List (Arc V)) (out : GlobalStore V) : Prop where
  run : RunSpec (start vs es) out
  elimination : EliminationResult (State.start vs.toFinset es) out.logical
  pairings : out.pairs ≤ pairingBudget vs.length es.length
  handles : out.store.slots.next ≤ es.length + 2 * out.pairs
  stale : out.skipped ≤ 2 * es.length + 4 * out.pairs
  pushes : out.pushes ≤ vs.length + 2 * out.pairs
  pops : out.pops ≤ out.pushes
  comparisons : out.charge ≤ (1 + 3 * (out.pushes + 1).log2) * out.pushes

-- Sketch: The final insertion count dominates all previous heap sizes.
-- The seed and subsequent pushes cost at most one plus its logarithm per
-- operation. Pops cost at most twice that logarithm and number at most
-- the insertions. Combine the two terms by distributivity.
theorem initialized_charge {vs : List V} {es : List (Arc V)} {out : GlobalStore V}
    (h : RunSpec (start vs es) out) :
    out.charge ≤ (1 + 3 * (out.pushes + 1).log2) * out.pushes := by
  have hp : vs.length ≤ out.pushes := h.push_mono
  have hq := h.valid.accounting
  let L := (out.pushes + 1).log2
  have hseed : (start vs es).charge ≤ (1 + L) * vs.length :=
    (start_charge vs es).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Engine.Priority.Queue.log2_succ_le hp) 1))
  have hc : out.charge ≤ (start vs es).charge +
      (1 + L) * (out.pushes - vs.length) + (2 * L) * out.pops := by
    simpa [start] using h.charge
  calc
    _ ≤ (1 + L) * vs.length + (1 + L) * (out.pushes - vs.length) + (2 * L) * out.pops :=
      hc.trans (Nat.add_le_add_right (Nat.add_le_add_right hseed _) _)
    _ = (1 + L) * out.pushes + (2 * L) * out.pops := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hp]
    _ ≤ (1 + L) * out.pushes + (2 * L) * out.pushes :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    _ = (1 + 3 * L) * out.pushes := by
      rw [← Nat.add_mul]
      congr 1
      omega

-- Sketch: The list-initialized state is valid, and its balance and arc
-- validity agree with the input hypotheses. The successful run refines the
-- mathematical global path, so the harmonic bound applies to its pairings.
-- Exact seed counters and the telescoping path counters give all remaining
-- structural and heap bounds.
theorem initialized_correct (vs : List V) (es : List (Arc V)) (hn : vs.Nodup)
    (hv : ∀ a ∈ es, a.Valid) (hb : ∀ v ∈ vs, balance es v = 0) :
    ∃ out, (start vs es).run = some out ∧ InitializedSpec vs es out := by
  have hs := start_valid vs es hn
  have ha := congrArg State.arcs (start_logical vs es)
  change (start vs es).store.view = es at ha
  obtain ⟨out, he, h⟩ := run_correct _ hs (by rw [ha]; exact hv) (by
    intro v hv
    rw [ha]
    exact hb v ((activate_eq vs v).mp hv))
  have hr := h.elimination
  rw [start_logical] at hr
  have hwork := hr.work_le
  change out.pairs ≤ 0 + 2 * es.length * (Nat.clog 2 vs.toFinset.card + 1) at hwork
  rw [zero_add, List.toFinset_card_of_nodup hn] at hwork
  have hinit := start_resources vs es
  have hslots := h.fresh
  have hskip := h.stale
  have hpush := h.push_le
  have hpop := h.valid.accounting
  change out.store.slots.next ≤ (start vs es).store.slots.next + 2 * (out.pairs - 0) at hslots
  change out.store.adjSize + out.skipped ≤ (start vs es).store.adjSize + 0 +
    4 * (out.pairs - 0) at hskip
  change out.pushes ≤ vs.length + 2 * (out.pairs - 0) at hpush
  refine ⟨out, he, h, hr, hwork, ?_, ?_, by simpa using hpush, by omega, initialized_charge h⟩
  · rw [hinit.1, Nat.sub_zero] at hslots
    exact hslots
  · rw [hinit.2, Nat.sub_zero] at hskip
    omega

-- Sketch: The pairing budget bounds pushes and the monotonically increasing
-- comparison-rate envelope. Thus all heap work is bounded using input sizes.
theorem InitializedSpec.heap_bound {vs : List V} {es : List (Arc V)} {out : GlobalStore V}
    (h : InitializedSpec vs es out) :
    out.pushes ≤ pushBudget vs.length es.length ∧ out.pops ≤ pushBudget vs.length es.length ∧
    out.charge ≤ (1 + 3 * (pushBudget vs.length es.length + 1).log2) *
      pushBudget vs.length es.length := by
  have hp : out.pushes ≤ pushBudget vs.length es.length :=
    h.pushes.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h.pairings) _)
  refine ⟨hp, h.pops.trans hp, h.comparisons.trans ?_⟩
  exact Nat.mul_le_mul (Nat.add_le_add_left
    (Nat.mul_le_mul_left 3 (Engine.Priority.Queue.log2_succ_le hp)) 1) hp

end BlockFlow.Gen.Shortcut.GlobalStore
