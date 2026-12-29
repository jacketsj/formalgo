import BlockFlow.Gen.Shortcut.Store.GlobalStep

/-!
# Complete indexed minimum-degree elimination

The maintained active count supplies the global loop bound. Each
iteration refines a mathematical minimum-incidence elimination step.
The structural counters telescope along the loop, while logarithmic
queue charges use the final cumulative insertion count as their common
size bound. No ghost observation is used as a loop condition.
-/

namespace BlockFlow.Gen.Shortcut.GlobalStore

open Engine Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Eliminate every remaining vertex with a bounded sequence of indexed steps. -/
noncomputable def runFuel (s : GlobalStore V) (fuel : ℕ) : Option (GlobalStore V) :=
  if s.remainingCount = 0 then some s
  else match fuel with
    | 0 => none
    | k + 1 => do
      let next ← s.step
      runFuel next k

/-- Execute the global elimination, with fuel read from its active-count cell. -/
noncomputable def run (s : GlobalStore V) : Option (GlobalStore V) := runFuel s s.remainingCount

/-- Global refinement and telescoped structural/heap counters. -/
structure RunSpec (s out : GlobalStore V) : Prop where
  valid : out.Valid
  done : out.remainingCount = 0
  path : (globalModel (V := V)).Steps s.logical out.logical s.remainingCount
  pairs_mono : s.pairs ≤ out.pairs
  fresh : out.store.slots.next ≤ s.store.slots.next + 2 * (out.pairs - s.pairs)
  stale : out.store.adjSize + out.skipped ≤ s.store.adjSize + s.skipped + 4 * (out.pairs - s.pairs)
  push_mono : s.pushes ≤ out.pushes
  push_le : out.pushes ≤ s.pushes + 2 * (out.pairs - s.pairs)
  pop_mono : s.pops ≤ out.pops
  charge : out.charge ≤ s.charge + (1 + (out.pushes + 1).log2) * (out.pushes - s.pushes) +
    (2 * (out.pushes + 1).log2) * (out.pops - s.pops)

-- Sketch: At a completed state the active count is zero and the
-- representation cardinality agrees, so the reference dynamics returns.
theorem RunSpec.elimination {s out : GlobalStore V} (h : RunSpec s out) :
    EliminationResult s.logical out.logical := by
  apply global_correct h.path.reach
  refine ⟨?_, rfl⟩
  change out.activeSet = ∅
  apply card_eq_zero.mp
  rw [← h.valid.count, h.done]

-- Sketch: The zero-length path consumes no counters.
theorem RunSpec.id (s : GlobalStore V) (hs : s.Valid) (hz : s.remainingCount = 0) :
    RunSpec s s := by
  refine ⟨hs, hz, ?_, le_rfl, ?_, ?_, le_rfl, ?_, le_rfl, ?_⟩
  · rw [hz]
    exact .nil _
  all_goals simp

-- Sketch: Compose the counted reference path with the next step.
-- Natural differences telescope because all cumulative counters are
-- monotone. The intermediate comparison rate increases at most to
-- the final rate, and distributivity combines the resulting charges.
theorem RunSpec.prepend {s next out : GlobalStore V} (h : StepSpec s next)
    (r : RunSpec next out) : RunSpec s out := by
  have hn := h.pairs_mono
  have ho := r.pairs_mono
  have hpn := h.push_mono
  have hpo := r.push_mono
  have hqn := h.pop_mono
  have hqo := r.pop_mono
  refine ⟨r.valid, r.done, ?_, hn.trans ho, ?_, ?_, hpn.trans hpo, ?_, hqn.trans hqo, ?_⟩
  · rw [← h.count, Nat.add_comm]
    exact .cons h.refines r.path
  · have h₁ := h.fresh
    have h₂ := r.fresh
    omega
  · have h₁ := h.stale
    have h₂ := r.stale
    omega
  · have h₁ := h.push_le
    have h₂ := r.push_le
    omega
  · let L := (out.pushes + 1).log2
    have hlog : (next.pushes + 1).log2 ≤ L := Engine.Priority.Queue.log2_succ_le hpo
    have hnext : next.charge ≤ s.charge + (1 + L) * (next.pushes - s.pushes) +
        (2 * L) * (next.pops - s.pops) := h.charge.trans
      (Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_left hlog 1)) _)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hlog)))
    have hout : out.charge ≤ next.charge + (1 + L) * (out.pushes - next.pushes) +
        (2 * L) * (out.pops - next.pops) := r.charge
    calc
      out.charge ≤ (s.charge + (1 + L) * (next.pushes - s.pushes) +
          (2 * L) * (next.pops - s.pops)) + (1 + L) * (out.pushes - next.pushes) +
          (2 * L) * (out.pops - next.pops) := hout.trans
        (Nat.add_le_add_right (Nat.add_le_add_right hnext _) _)
      _ = s.charge + (1 + L) * (out.pushes - s.pushes) +
          (2 * L) * (out.pops - s.pops) := by
        rw [show out.pushes - s.pushes = next.pushes - s.pushes + (out.pushes - next.pushes) by omega,
          show out.pops - s.pops = next.pops - s.pops + (out.pops - next.pops) by omega,
          Nat.mul_add, Nat.mul_add]
        omega

-- Sketch: If the active count is positive, the indexed step succeeds and
-- decreases the count by one. Its mathematical refinement preserves
-- validity and balance at the remaining vertices, allowing induction.
theorem runFuel_correct (s : GlobalStore V) (fuel : ℕ) (hs : s.Valid)
    (hv : ∀ a ∈ s.store.view, a.Valid)
    (hb : ∀ v, s.active v = true → balance s.store.view v = 0) (hf : s.remainingCount ≤ fuel) :
    ∃ out, runFuel s fuel = some out ∧ RunSpec s out := by
  induction fuel generalizing s with
  | zero =>
    have hz : s.remainingCount = 0 := by omega
    exact ⟨s, by simp [runFuel, hz], .id s hs hz⟩
  | succ k ih =>
    by_cases hz : s.remainingCount = 0
    · exact ⟨s, by simp [runFuel, hz], .id s hs hz⟩
    obtain ⟨next, he, hstep⟩ := step_correct s hs (Nat.pos_of_ne_zero hz) hv hb
    obtain ⟨v, _, _, pairs, hlocal, hrem, _⟩ := hstep.refines
    have hav : ∀ a ∈ next.store.view, a.Valid := hlocal.valid hv
    have hab (w : V) (hw : next.active w = true) : balance next.store.view w = 0 := by
      have hm : w ∈ next.logical.remaining := (next.mem_activeSet w).mpr hw
      rw [hrem] at hm
      exact (hlocal.balance w).trans (hb w ((s.mem_activeSet w).mp (mem_erase.mp hm).2))
    have hc := hstep.count
    obtain ⟨out, ho, hrun⟩ := ih next hstep.valid hav hab (by omega)
    exact ⟨out, by simp [runFuel, hz, he, ho], hrun.prepend hstep⟩

-- Sketch: The initial loop bound is the maintained active count.
theorem run_correct (s : GlobalStore V) (hs : s.Valid)
    (hv : ∀ a ∈ s.store.view, a.Valid)
    (hb : ∀ v, s.active v = true → balance s.store.view v = 0) :
    ∃ out, s.run = some out ∧ RunSpec s out :=
  runFuel_correct s _ hs hv hb le_rfl

end BlockFlow.Gen.Shortcut.GlobalStore
