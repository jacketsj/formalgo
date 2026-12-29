import Engine.Library.IndexReach.Simulation

/-!
# Directed reachability by a bounded flat-array traversal

A concrete run and the existing verified frontier have the same
marks after n+m ticks. The returned array is exactly the indicator
of paths from the source along enabled directed edges.
-/

namespace Engine.Library.IndexReach.Network

open Engine.Library Frontier PartialMap

variable (g : Network)

/-- The vertices reached by repeatedly following enabled input records. -/
inductive Reached : Nat → Prop
  | root : Reached g.source
  | step (i : Nat) (hi : i < g.m) (live : g.use i = true)
      (before : Reached (g.tail i)) : Reached (g.dest i)

-- Sketch: Source and destinations are bounded on valid input.
theorem reached_lt (h : g.Valid) {v : Nat} (hv : g.Reached v) : v < g.n := by
  cases hv with
  | root => exact h.source
  | step i hi _ _ => exact h.dest i hi

/-- The actual bounded program after k iterations. -/
def run (k : Nat) : State := History.atStep (g.advance g.build) (g.start g.build) k

/-- The reference traversal at the same iteration. -/
def reference (k : Nat) : Frontier.State Nat :=
  History.atStep (Frontier.advance g.rows g.dest g.use) (Frontier.start g.rows g.source) k

-- Sketch: One extra slot per tick suffices, even without assumptions
-- on the edges. The allocated capacity never changes.
theorem run_space (k : Nat) :
    (g.run k).2.1.length = g.ticks + 1 ∧ (g.run k).2.2 ≤ k + 1 := by
  induction k with
  | zero => simp [run, start]
  | succ k ih =>
    have ha := g.advance_space g.build (g.run k)
    have he : g.run (k+1) = g.advance g.build (g.run k) := History.atStep_succ ..
    rw [he]
    exact ⟨ha.1.trans ih.1, ha.2.trans (Nat.succ_le_succ ih.2)⟩

-- Sketch: Each iteration begins with room for a push. Observe its
-- concrete effect and compose with the frontier simulation.
theorem run_rel (h : g.Valid) (k : Nat) (hk : k ≤ g.ticks) :
    g.Rel (observe (g.run k)) (g.reference k) := by
  induction k with
  | zero => exact g.rel_start h
  | succ k ih =>
    have hs := g.run_space k
    have hr : (g.run k).2.2 < (g.run k).2.1.length := by omega
    rw [show g.run (k+1) = g.advance g.build (g.run k) from History.atStep_succ ..,
      g.observe_advance _ _ hr,
      show g.reference (k+1) = Frontier.advance g.rows g.dest g.use (g.reference k)
        from History.atStep_succ ..]
    exact g.advance_rel h (ih (by omega))

-- Sketch: Substitute the exact frontier budget in the simulation.
theorem final_marks (h : g.Valid) :
    Marks g.n g.explore (Frontier.explore g.rows g.dest g.use g.source) := by
  rw [Frontier.explore, g.time_eq h]
  exact (g.run_rel h _ le_rfl).marks

-- Sketch: Induct on the chain stored by the frontier. Each last
-- label is an enabled outgoing edge at the previous endpoint.
theorem chain_reached (h : g.Valid) {t : Table Nat} {v : Nat} {vs es : List Nat}
    (p : Chain (edge g.rows g.dest g.use) g.source t v vs es) : g.Reached v := by
  induction p with
  | root => exact .root
  | @attach u v i vs es _ live _ _ ih =>
    obtain ⟨hi, hu, rfl⟩ := live
    rw [g.row_eq _ (g.reached_lt h ih), g.mem_outgoing] at hi
    exact .step i hi.1 hu (hi.2.symm ▸ ih)

-- Sketch: The frontier forest proves soundness. Conversely its root
-- is marked and its closedness extends marks along every allowed path.
theorem marked_iff (h : g.Valid) (v : Nat) :
    marked (Frontier.explore g.rows g.dest g.use g.source) v ↔ g.Reached v := by
  have hc := (explore_spec g.rows g.dest g.use g.source
    (g.rows_length.symm ▸ h.source) (g.bounded h)).2
  constructor
  · intro hm
    obtain ⟨_, _, p⟩ := hc.sound v hm
    exact g.chain_reached h p
  · intro hr
    induction hr with
    | root => exact hc.root
    | step i hi hu _ ih =>
      refine hc.closed _ i _ ih ⟨?_, hu, rfl⟩
      rw [g.row_eq _ (h.tail i hi), g.mem_outgoing]
      exact ⟨hi, rfl⟩

-- Sketch: The concrete bit is zero exactly on absent frontier cells.
theorem explore_spec (h : g.Valid) :
    g.explore.length = g.n ∧
    ∀ v, g.explore.getD v 0 ≠ 0 ↔ g.Reached v := by
  have hm := g.final_marks h
  refine ⟨hm.size, fun v => ?_⟩
  rw [← g.marked_iff h v, hm.read, marked]
  cases cells (Frontier.explore g.rows g.dest g.use g.source) v <;> simp

end Engine.Library.IndexReach.Network
