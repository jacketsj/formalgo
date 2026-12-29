import BlockFlow.Gen.Shortcut.EmbedRouting

/-!
# Sparse source-sink endpoint decomposition

Run the minimum-incidence elimination on the signed-flow embedding.
All remaining records go from source copies to sink copies. Project
those copies to original vertices, preserving exact source and sink
masses and the aggregate routing load. The output uses at most m+2n
records, with a proved bound on the counted pairing operations.
-/

namespace BlockFlow.Gen.Shortcut

open Engine Finset

variable {n m : ℕ} (G : Digraph n m)

/-- Project the source and sink copies of a terminal record back to their
original positions. The projected arc can be a loop when supply and
demand coexist at one vertex; this is a valid zero-distance transfer. -/
def projectArc (a : Arc (TerminalVertex n)) : Arc (Fin n) :=
  ⟨a.tail.position, a.head.position, a.amount⟩

/-- Source mass of a sparse list of endpoint records. -/
noncomputable def rowMass (es : List (Arc (Fin n))) (v : Fin n) : ℝ := mass es (fun a => a.tail = v)

/-- Sink mass of a sparse list of endpoint records. -/
noncomputable def colMass (es : List (Arc (Fin n))) (v : Fin n) : ℝ := mass es (fun a => a.head = v)

/-- All arcs go from source copies to sink copies. -/
def TerminalOnly (es : List (Arc (TerminalVertex n))) : Prop :=
  ∀ a ∈ es, ∃ u v, a.tail = .source u ∧ a.head = .sink v

-- Sketch: At the terminal state every inner vertex is isolated. The preserved
-- endpoint restrictions prohibit outgoing sink arcs and incoming source arcs.
-- Thus every live record goes from a source copy to a sink copy.
theorem terminalOnly_of_eliminated {a b : State (TerminalVertex n)} (h : EliminationResult a b)
    (hRem : a.remaining = TerminalVertex.originals n)
    (he : ∀ e ∈ b.arcs, TerminalVertex.tailAllowed e.tail ∧ TerminalVertex.headAllowed e.head) :
    TerminalOnly b.arcs := by
  intro e he'
  have hno (v : Fin n) : e.head ≠ .inner v ∧ e.tail ≠ .inner v :=
    (degree_zero_iff b.arcs _).mp (h.eliminated _ (hRem.symm ▸ TerminalVertex.mem_originals v)) e he'
  have ⟨ht, hh⟩ := he e he'
  have hs : ∃ u, e.tail = .source u := by
    cases ht' : e.tail with
    | inner u => exact ((hno u).2 ht').elim
    | source u => exact ⟨u, rfl⟩
    | sink u => simp [ht', TerminalVertex.tailAllowed] at ht
  have hg : ∃ v, e.head = .sink v := by
    cases hh' : e.head with
    | inner v => exact ((hno v).1 hh').elim
    | source v => simp [hh', TerminalVertex.headAllowed] at hh
    | sink v => exact ⟨v, rfl⟩
  obtain ⟨u, hu⟩ := hs
  obtain ⟨v, hv⟩ := hg
  exact ⟨u, v, hu, hv⟩

-- Sketch: The row mass after projection equals minus the net balance at the
-- source copy, since terminal-only records leave that copy and never enter it.
theorem rowMass_project {es : List (Arc (TerminalVertex n))} (h : TerminalOnly es) (v : Fin n) :
    rowMass (es.map projectArc) v = -balance es (.source v) := by
  unfold rowMass mass balance
  rw [List.map_map]
  have he : List.map ((fun a : Arc (Fin n) => if a.tail = v then a.amount else 0) ∘ projectArc) es =
      es.map (fun a => -a.contribution (.source v)) := by
    apply List.map_congr_left
    intro a ha
    obtain ⟨u, w, hu, hw⟩ := h a ha
    simp [projectArc, Arc.contribution, hu, hw, TerminalVertex.position]
  rw [he, List.sum_neg, List.map_map]
  rfl

-- Sketch: Terminal-only records enter each sink copy, so the corresponding
-- projected column mass equals its net inflow.
theorem colMass_project {es : List (Arc (TerminalVertex n))} (h : TerminalOnly es) (v : Fin n) :
    colMass (es.map projectArc) v = balance es (.sink v) := by
  unfold colMass mass balance
  rw [List.map_map]
  have he : List.map ((fun a : Arc (Fin n) => if a.head = v then a.amount else 0) ∘ projectArc) es =
      es.map (fun a => a.contribution (.sink v)) := by
    apply List.map_congr_left
    intro a ha
    obtain ⟨u, w, hu, hw⟩ := h a ha
    simp [projectArc, Arc.contribution, hu, hw, TerminalVertex.position]
  rw [he]

-- Sketch: The position map is now absorbed into the record endpoints. Its
-- demand on the original graph, and hence the same routing witnesses, are unchanged.
theorem Routed.project {cap : Fin m → ℝ} {es : List (Arc (TerminalVertex n))}
    (h : Routed G TerminalVertex.position cap es) : Routed G id cap (es.map projectArc) := by
  obtain ⟨fs, hrel, hload⟩ := h
  refine ⟨fs, List.forall₂_map_left_iff.mpr ?_, hload⟩
  exact hrel.imp (fun _ _ h => h)

/-- Quantitative endpoint decomposition of an original signed flow. -/
structure Decomposition (f : Fin m → ℝ) (s t : Fin n → ℝ) (es : List (Arc (Fin n))) (work : ℕ) : Prop where
  positive : ∀ a ∈ es, 0 < a.amount
  rows : ∀ v, rowMass es v = s v
  cols : ∀ v, colMass es v = t v
  routed : Routed G id (fun e => |f e|) es
  size : es.length ≤ m + 2 * n
  work_le : work ≤ 2 * (m + 2 * n) * (Nat.clog 2 n + 1)

-- Sketch: The embedding supplies an initially balanced interior and valid
-- records. A complete elimination is reachable and satisfies the global path
-- contract. The terminal endpoint projection preserves exact supply/absorption
-- masses, total routing load, and the live record bound. The harmonic pairing
-- count is bounded using the initial length and n original vertices.
theorem decompose_exists (f : Fin m → ℝ) {s t : Fin n → ℝ} (hs : ∀ v, 0 ≤ s v)
    (ht : ∀ v, 0 ≤ t v) (hdiv : ∀ v, G.inflow f v = t v - s v) :
    ∃ es work, Decomposition G f s t es work := by
  let a := State.start (TerminalVertex.originals n) (initialArcs G f s t)
  have ha : ∀ e ∈ a.arcs, e.Valid := initialArcs_valid G f s t
  have hbal (v : TerminalVertex n) (hv : v ∈ a.remaining) : Shortcut.balance a.arcs v = 0 := by
    change v ∈ TerminalVertex.originals n at hv
    obtain ⟨u, _, rfl⟩ := mem_map.mp hv
    change Shortcut.balance (initialArcs G f s t) (.inner u) = 0
    rw [initialArcs_balance G f hs ht]
    change G.inflow f u + s u - t u = 0
    rw [hdiv]
    ring
  obtain ⟨b, k, path, hdone⟩ := global_finish_exists a ha hbal
  have hresult := global_correct path.reach ⟨hdone, rfl⟩
  have hendpoint := global_endpoints path.reach (initialArcs_endpoints G f s t)
  have hterminal := terminalOnly_of_eliminated hresult rfl hendpoint
  have hroute := global_routed G TerminalVertex.position path.reach (initialArcs_routed G f s t)
  refine ⟨b.arcs.map projectArc, b.work, ⟨?_, ?_, ?_, hroute.project G, ?_, ?_⟩⟩
  · intro e he
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp he
    exact (hresult.valid ha _ ha').1
  · intro v
    rw [rowMass_project hterminal, hresult.balance (.source v)]
    simp only [a, State.start, initialArcs_balance G f hs ht, neg_neg]
  · intro v
    rw [colMass_project hterminal, hresult.balance (.sink v)]
    exact initialArcs_balance G f hs ht (.sink v)
  · rw [List.length_map]
    exact hresult.length_le.trans (initialArcs_length_le G f s t)
  · have hwork := hresult.work_le
    simp only [a, State.start, zero_add, TerminalVertex.originals_card] at hwork
    exact hwork.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (initialArcs_length_le G f s t)))

end BlockFlow.Gen.Shortcut
