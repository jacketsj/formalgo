import BlockFlow.Gen.Shortcut.Local

/-!
# Contract of a completed vertex elimination

Aggregate the elementary splice facts over a local pairing path. The
path provides the exact number of pairing operations, and its terminal
state has no incident records at the eliminated vertex.
-/

namespace BlockFlow.Gen.Shortcut

open Engine

variable {V : Type*} [DecidableEq V]

/-- A complete local elimination with a counted pairing path. -/
structure LocalElimination (v : V) (es fs : List (Arc V)) (k : ℕ) : Prop where
  path : (localModel v).Steps es fs k
  isolated : degree fs v = 0

namespace LocalElimination

variable {v : V} {es fs : List (Arc V)} {k : ℕ} (h : LocalElimination v es fs k)

include h

-- Sketch: The degree descent certificate bounds the number of pairings.
theorem work_le : k ≤ degree es v := local_duration v h.path

-- Sketch: Apply the path invariant with length bounded by the input length.
theorem length_le : fs.length ≤ es.length :=
  local_invariant h.path (fun cur => cur.length ≤ es.length) le_rfl
    (fun _ hcur p => p.next_length_le.trans hcur)

-- Sketch: Net balances agree at each vertex throughout the path.
theorem balance (w : V) : Shortcut.balance fs w = Shortcut.balance es w :=
  local_invariant h.path (fun cur => Shortcut.balance cur w = Shortcut.balance es w) rfl
    (fun _ hc p => (p.next_balance w).trans hc)

-- Sketch: Every elementary splice preserves validity of all records.
theorem valid (he : ∀ a ∈ es, a.Valid) : ∀ a ∈ fs, a.Valid :=
  local_invariant h.path (fun cur => ∀ a ∈ cur, a.Valid) he (fun _ hc p => p.next_valid hc)

-- Sketch: Endpoint restrictions are preserved at every pairing.
theorem endpoints {P Q : V → Prop} (he : ∀ a ∈ es, P a.tail ∧ Q a.head) :
    ∀ a ∈ fs, P a.tail ∧ Q a.head :=
  local_invariant h.path (fun cur => ∀ a ∈ cur, P a.tail ∧ Q a.head) he (fun _ hc p => p.next_endpoints hc)

-- Sketch: Isolation of any vertex is an endpoint restriction, so once a vertex
-- has been eliminated no subsequent elimination can create an incident arc.
theorem keeps_isolated (w : V) (hz : degree es w = 0) : degree fs w = 0 := by
  apply (degree_zero_iff fs w).mpr
  intro a ha
  have he (b : Arc V) (hb : b ∈ es) : b.tail ≠ w ∧ b.head ≠ w :=
    ((degree_zero_iff es w).mp hz b hb).symm
  exact (h.endpoints (P := fun u => u ≠ w) (Q := fun u => u ≠ w) he a ha).symm

-- Sketch: Apply the routing invariant to all local splices, without exposing
-- the ghost vectors in the arc records.
theorem routed {n m : ℕ} (G : Digraph n m) (loc : V → Fin n) {cap : Fin m → ℝ}
    (he : Routed G loc cap es) : Routed G loc cap fs :=
  local_invariant h.path (Routed G loc cap) he (fun _ hc p => p.next_routed G loc hc)

-- Sketch: The balanced-vertex path existence theorem supplies a complete local
-- elimination, including an actual path and pairing count.
omit h in
theorem exists_of_balanced (v : V) (es : List (Arc V)) (hvalid : ∀ a ∈ es, a.Valid)
    (hbal : Shortcut.balance es v = 0) : ∃ fs k, LocalElimination v es fs k := by
  obtain ⟨fs, k, hpath, hz⟩ := local_finish_exists v es hvalid hbal
  exact ⟨fs, k, hpath, hz⟩

end LocalElimination
end BlockFlow.Gen.Shortcut
