import BlockFlow.Impl.Shortcut.EmbedEval
import BlockFlow.Impl.Shortcut.GlobalEval

/-!
# D12 sparse signed-flow decomposition service

Build the initial opaque terminal-copy records, run the measured
minimum-degree elimination with the harmonic surgery allowance, then
scan the allocated record slots and project terminal positions. The
generic scalar price charges input embedding and at most three asks
per allowed pairing, for every shape-level reply sequence. Exact
evaluation implements the verified indexed decomposition, including
its structural and comparison counters.
-/

namespace BlockFlow.Impl.Shortcut

open Engine BlockFlow.Spec BlockFlow.Gen.Shortcut

variable {A : Type} {n m : ℕ}

/-- Opaque endpoint decomposition data and operation counts. -/
structure DecompositionReply (A : Type) (n : ℕ) where
  records : List (Record A (Fin n))
  pairs : ℕ
  handles : ℕ
  skipped : ℕ
  pushes : ℕ
  pops : ℕ
  comparisons : ℕ

/-- Project the endpoint copies without touching the weight. -/
def projectRecord (a : Record A (TerminalVertex n)) : Record A (Fin n) :=
  ⟨a.tail.position, a.head.position, a.amount⟩

/-- Collect the actual allocated-range scan and counters. -/
def ofState (s : GlobalState A (TerminalVertex n) (3 * n)) : DecompositionReply A n :=
  ⟨s.store.records.map projectRecord, s.pairs, s.store.slots.size, s.skipped,
    s.pushes, s.pops, s.charge⟩

/-- Interpretation of the exact scalar reply. -/
def DecompositionReply.interpret (r : DecompositionReply ℝ n) : IndexedDecomposition n :=
  ⟨r.records.map Record.arc, r.pairs, r.handles, r.skipped, r.pushes, r.pops, r.comparisons⟩

/-- Execute opaque sparse decomposition from an explicit signed edge vector
and source/sink supply vectors. -/
def decompose (G : Digraph n m) (f : Fin m → A) (s t : Fin n → A) :
    Method (OpRet A) (Option (DecompositionReply A n)) := do
  let es ← initialRecords G f s t
  let out ← GlobalState.run (terminalIndex n) (TerminalVertex.originalList n) es
  pure (out.map ofState)

/-- The scalar allowance uses the input-size envelope for initial records. -/
def decomposeFee (n m : ℕ) : ℕ := 1 + 2 * m + 2 * n + 3 * GlobalStore.pairingBudget n (m + 2 * n)

-- Sketch: Initial embedding costs its three scalar traversals and guarantees
-- at most m+2n records for all replies. The initialized harmonic allowance
-- therefore bounds the scalar price of the remaining method. Final
-- extraction and endpoint projection are structural operations.
theorem decompose_within (G : Digraph n m) (f : Fin m → A) (s t : Fin n → A) (hCost : ℕ) :
    (decompose G f s t).Within (opFee hCost) (decomposeFee n m) := by
  unfold decompose decomposeFee
  refine (initialRecords_within G f s t hCost).bind_ensures
    (initialRecords_size G f s t) ?_
  intro es he
  have hcost := GlobalState.run_within (terminalIndex n) (TerminalVertex.originalList n) es hCost
  rw [TerminalVertex.originalList_length] at hcost
  have hb : GlobalStore.pairingBudget n es.length ≤ GlobalStore.pairingBudget n (m + 2 * n) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 he)
  exact ((hcost.mono (Nat.mul_le_mul_left 3 hb)).bind (m := 0) fun _ => Method.within_pure _ _)

-- Sketch: The allocated range scan is the interpreted store view.
-- Projecting a record before interpreting equals projecting its Arc
-- interpretation, and all stored counters have the same values.
theorem ofState_interpret (s : GlobalState ℝ (TerminalVertex n) (3 * n)) :
    (ofState s).interpret =
      let r := s.interpret (terminalIndex n)
      IndexedDecomposition.mk (r.store.view.map projectArc) r.pairs r.store.slots.next
        r.skipped r.pushes r.pops r.charge := by
  have hp : (Record.arc ∘ projectRecord : Record ℝ (TerminalVertex n) → Arc (Fin n)) =
      projectArc ∘ Record.arc := rfl
  unfold ofState DecompositionReply.interpret
  rw [List.map_map, hp, ← List.map_map, Store.records_interpret (terminalIndex n)]
  rfl

-- Sketch: Exact initial records are the mathematical clean embedding.
-- The indexed reference run on this balanced list succeeds within the
-- harmonic allowance. Exact opaque execution produces that same state,
-- and the final allocated-range output gives exactly decomposeIndexed.
theorem decompose_eval (G : Digraph n m) (f : Fin m → ℝ) {s t : Fin n → ℝ}
    (hs : ∀ v, 0 ≤ s v) (ht : ∀ v, 0 ≤ t v) (hdiv : ∀ v, G.inflow f v = t v - s v) :
    (evalExact (decompose G f s t)).map DecompositionReply.interpret = decomposeIndexed G f s t := by
  let es := evalExact (initialRecords G f s t)
  let vs := TerminalVertex.originalList n
  have hEs : es.map Record.arc = initialArcs G f s t := initialRecords_eval G f s t
  have hv : ∀ a ∈ initialArcs G f s t, a.Valid := initialArcs_valid G f s t
  have hbal (v : TerminalVertex n) (h : v ∈ vs) : balance (initialArcs G f s t) v = 0 := by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
    rw [initialArcs_balance G f hs ht]
    change G.inflow f u + s u - t u = 0
    rw [hdiv]
    ring
  obtain ⟨out, he, h⟩ := GlobalStore.initialized_correct vs (initialArcs G f s t)
    (TerminalVertex.originalList_nodup n) hv hbal
  have hstart : GlobalStore.runFuel ((GlobalState.start (terminalIndex n) vs es).interpret (terminalIndex n))
      vs.length = some out := by
    rw [GlobalState.start_interpret, hEs]
    exact he
  have hbudget : out.pairs - (GlobalState.start (terminalIndex n) vs es).pairs ≤
      GlobalStore.pairingBudget vs.length es.length := by
    have hp := h.pairings
    rw [← hEs, List.length_map] at hp
    exact (Nat.sub_le _ _).trans hp
  have heval := GlobalState.runFuel_eval (terminalIndex n) _ _ _ out hstart hbudget
  change (evalExact (GlobalState.run (terminalIndex n) vs es)).map
    (GlobalState.interpret (terminalIndex n)) = some out at heval
  cases ha : evalExact (GlobalState.run (terminalIndex n) vs es) with
  | none => simp [ha] at heval
  | some actual =>
    simp only [ha, Option.map_some, Option.some.injEq] at heval
    simp only [decompose, evalExact_bind, evalExact_pure, decomposeIndexed]
    change ((evalExact (GlobalState.run (terminalIndex n) vs es)).map ofState).map
      DecompositionReply.interpret =
      (do
        let a ← (GlobalStore.start vs (initialArcs G f s t)).run
        pure (IndexedDecomposition.mk (a.store.view.map projectArc) a.pairs a.store.slots.next
          a.skipped a.pushes a.pops a.charge))
    rw [ha, he]
    change some ((ofState actual).interpret) = some (IndexedDecomposition.mk
      (out.store.view.map projectArc) out.pairs out.store.slots.next
      out.skipped out.pushes out.pops out.charge)
    rw [ofState_interpret, heval]

-- Sketch: The exact linked service returns a successful actual result and
-- its interpretation has the verified sparse decomposition's mathematical
-- and operation-count guarantees.
theorem decompose_correct (G : Digraph n m) (f : Fin m → ℝ) {s t : Fin n → ℝ}
    (hs : ∀ v, 0 ≤ s v) (ht : ∀ v, 0 ≤ t v) (hdiv : ∀ v, G.inflow f v = t v - s v) :
    ((decompose G f s t).link exact).Ensures (fun out =>
      ∃ r, out = some r ∧ IndexedDecompositionSpec G f s t r.interpret) := by
  rw [link_exact_iff]
  obtain ⟨out, he, hc⟩ := decomposeIndexed_correct G f hs ht hdiv
  have h := decompose_eval G f hs ht hdiv
  rw [he] at h
  cases ha : evalExact (decompose G f s t) with
  | none => simp [ha] at h
  | some r =>
    simp only [ha, Option.map_some, Option.some.injEq] at h
    exact ⟨r, rfl, h.symm ▸ hc⟩

end BlockFlow.Impl.Shortcut
