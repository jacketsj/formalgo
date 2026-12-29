import BlockFlow.Gen.Shortcut.Store.Bounds
import BlockFlow.Gen.Shortcut.Decompose

/-!
# Indexed sparse decomposition of signed flows

Apply the counted indexed elimination to the terminal-copy embedding.
The realized loop eliminates all original vertices and projects its
terminal endpoints to original graph positions. The resulting sparse
list has exact row and column supplies and the same routing-load bound.
The output also reports handle allocation, stale-incidence skips,
queue operations and actual leftist key comparisons.
-/

namespace BlockFlow.Gen.Shortcut

open Finset

namespace TerminalVertex

/-- All three copies of a finite vertex type are finite. -/
def copyEquiv (n : ℕ) : TerminalVertex n ≃ Fin n ⊕ (Fin n ⊕ Fin n) where
  toFun
    | .inner v => .inl v
    | .source v => .inr (.inl v)
    | .sink v => .inr (.inr v)
  invFun
    | .inl v => .inner v
    | .inr (.inl v) => .source v
    | .inr (.inr v) => .sink v
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; rcases x with x | x; rfl; rcases x with x | x <;> rfl

instance (n : ℕ) : Fintype (TerminalVertex n) := Fintype.ofEquiv _ (copyEquiv n).symm

/-- Enumerate the elimination vertices once, in index order. -/
def originalList (n : ℕ) : List (TerminalVertex n) := (List.finRange n).map TerminalVertex.inner

-- Sketch: The enumeration is injective because the inner-copy constructor is.
theorem originalList_nodup (n : ℕ) : (originalList n).Nodup :=
  (List.nodup_finRange n).map (fun _ _ h => inner.inj h)

-- Sketch: The list and the finite-set image both contain exactly the inner copies.
theorem originalList_toFinset (n : ℕ) : (originalList n).toFinset = originals n := by
  ext v
  simp only [List.mem_toFinset, originalList, List.mem_map, List.mem_finRange, true_and, originals,
    Finset.mem_map, mem_univ, Function.Embedding.coeFn_mk]

-- Sketch: Index enumeration contributes exactly n vertices.
theorem originalList_length (n : ℕ) : (originalList n).length = n := by simp [originalList]

end TerminalVertex

variable {n m : ℕ} (G : Digraph n m)

/-- Executed decomposition result with structural work and comparison counters. -/
structure IndexedDecomposition (n : ℕ) where
  records : List (Arc (Fin n))
  pairs : ℕ
  handles : ℕ
  skipped : ℕ
  pushes : ℕ
  pops : ℕ
  comparisons : ℕ

/-- Perform the initialized elimination and scan the allocated range once. -/
noncomputable def decomposeIndexed (f : Fin m → ℝ) (s t : Fin n → ℝ) :
    Option (IndexedDecomposition n) := do
  let out ← (GlobalStore.start (TerminalVertex.originalList n) (initialArcs G f s t)).run
  pure ⟨out.store.view.map projectArc, out.pairs, out.store.slots.next,
    out.skipped, out.pushes, out.pops, out.charge⟩

/-- Mathematical correctness plus the witnessed operation counts. -/
structure IndexedDecompositionSpec (f : Fin m → ℝ) (s t : Fin n → ℝ)
    (out : IndexedDecomposition n) : Prop where
  decomposition : Decomposition G f s t out.records out.pairs
  handles : out.handles ≤ m + 2 * n + 2 * out.pairs
  skipped : out.skipped ≤ 2 * (m + 2 * n) + 4 * out.pairs
  pushes : out.pushes ≤ n + 2 * out.pairs
  pops : out.pops ≤ out.pushes
  comparisons : out.comparisons ≤ (1 + 3 * (out.pushes + 1).log2) * out.pushes

-- Sketch: The valid initial embedding is balanced at every inner copy.
-- Run the indexed algorithm, whose counted reference path ends with all
-- inner copies isolated. Routing, balances and endpoint restrictions
-- persist along this path; projection supplies exact terminal masses.
-- The initialized work envelope gives all structural and heap counts.
theorem decomposeIndexed_correct (f : Fin m → ℝ) {s t : Fin n → ℝ}
    (hs : ∀ v, 0 ≤ s v) (ht : ∀ v, 0 ≤ t v)
    (hdiv : ∀ v, G.inflow f v = t v - s v) :
    ∃ result, decomposeIndexed G f s t = some result ∧ IndexedDecompositionSpec G f s t result := by
  let es := initialArcs G f s t
  let vs := TerminalVertex.originalList n
  have hv : ∀ a ∈ es, a.Valid := initialArcs_valid G f s t
  have hbal (v : TerminalVertex n) (hv : v ∈ vs) : balance es v = 0 := by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    change balance (initialArcs G f s t) (.inner u) = 0
    rw [initialArcs_balance G f hs ht]
    change G.inflow f u + s u - t u = 0
    rw [hdiv]
    ring
  obtain ⟨out, he, h⟩ := GlobalStore.initialized_correct vs es
    (TerminalVertex.originalList_nodup n) hv hbal
  let result : IndexedDecomposition n := ⟨out.store.view.map projectArc, out.pairs, out.store.slots.next,
    out.skipped, out.pushes, out.pops, out.charge⟩
  have hpath := h.run.path.reach
  rw [GlobalStore.start_logical] at hpath
  have hendpoint := global_endpoints hpath (initialArcs_endpoints G f s t)
  have hroute := global_routed G TerminalVertex.position hpath (initialArcs_routed G f s t)
  have hterminal : TerminalOnly out.store.view :=
    terminalOnly_of_eliminated h.elimination (TerminalVertex.originalList_toFinset n) hendpoint
  have hsize : es.length ≤ m + 2 * n := initialArcs_length_le G f s t
  have hlen : vs.length = n := TerminalVertex.originalList_length n
  have he' : (GlobalStore.start (TerminalVertex.originalList n) (initialArcs G f s t)).run = some out := he
  refine ⟨result, by simp [decomposeIndexed, he', result],
    ⟨⟨?_, ?_, ?_, hroute.project G, ?_, ?_⟩, ?_, ?_, ?_, h.pops, h.comparisons⟩⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact (h.elimination.valid hv _ hb).1
  · intro v
    change rowMass (out.store.view.map projectArc) v = s v
    rw [rowMass_project hterminal,
      show balance out.store.view (.source v) = balance es (.source v) from h.elimination.balance _]
    rw [initialArcs_balance G f hs ht]
    exact neg_neg _
  · intro v
    change colMass (out.store.view.map projectArc) v = t v
    rw [colMass_project hterminal,
      show balance out.store.view (.sink v) = balance es (.sink v) from h.elimination.balance _]
    exact initialArcs_balance G f hs ht (.sink v)
  · change (out.store.view.map projectArc).length ≤ m + 2 * n
    rw [List.length_map]
    exact h.elimination.length_le.trans hsize
  · have hp := h.pairings
    rw [hlen] at hp
    exact hp.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsize))
  · exact h.handles.trans (Nat.add_le_add_right hsize _)
  · exact h.stale.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hsize) _)
  · simpa [result, hlen] using h.pushes

end BlockFlow.Gen.Shortcut
