import BlockFlow.MaxFlow.Locate.Recover

/-!
# Stored threshold data from the edge sequence

This decoder uses a single array of the supplied endpoint triples.
A checked cast of each terminal protects the finite-index interface.
On valid inputs the fallback for malformed endpoints is unreachable.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.MaxFlow.Check

/-- An array paired with its actual length. -/
def edgeTable (xs : List Edge) : Σ m, Vector Edge m :=
  ⟨xs.length, ⟨xs.toArray, by simp⟩⟩

-- Sketch: Retaining the list length recovers the precise original vector.
theorem edgeTable_roundtrip {m : ℕ} (v : Vector Edge m) :
    edgeTable v.toList = ⟨m, v⟩ := by
  rcases v with ⟨a, rfl⟩
  rcases a with ⟨xs⟩
  rfl

/-- Checked endpoint conversion for the total read interface. -/
def vertex {n : ℕ} (s : Fin n) (i : ℕ) : Fin n := if h : i < n then ⟨i,h⟩ else s

/-- Read each endpoint and capacity by array index. -/
def fromTable {n : ℕ} (s t : Fin n) (h : s ≠ t) (a : Σ m, Vector Edge m) : Input :=
  ⟨n, a.1, ⟨fun i => vertex s (a.2[i.val]).1, fun i => vertex s (a.2[i.val]).2.1⟩,
    fun i => (a.2[i.val]).2.2, s, t, h⟩

/-- Reconstruct an indexed input from the public normalization output. -/
def readGraph (g : Graph) : Option Input :=
  if hs : g.2.1 < g.1 then
    if ht : g.2.2.1 < g.1 then
      if hd : g.2.1 ≠ g.2.2.1 then
        some (fromTable ⟨_,hs⟩ ⟨_,ht⟩ (fun e => hd (congrArg Fin.val e)) (edgeTable g.2.2.2))
      else none
    else none
  else none

-- Sketch: Each supplied edge in the canonical encoding is within
-- range. Array representation recovers both endpoints by lookup.
theorem readGraph_graph : readGraph (graph P) = some P := by
  have hd : P.s.val ≠ P.t.val := fun h => P.s_ne_t (Fin.ext h)
  simp only [readGraph, graph, dif_pos P.s.isLt, dif_pos P.t.isLt, dif_pos hd,
    ← Vector.toList_ofFn, edgeTable_roundtrip]
  simp [fromTable, vertex]

/-- Read the compact problem directly from a normalization result. -/
-- Sketch: The verified output exposes exactly the canonical compact graph.
theorem readGraph_pack (r : Pack.Output) (h : Pack.Valid (graph P) r) :
    readGraph r.1 = some P.normalized := by
  rw [(h.2 P rfl).1, readGraph_graph]

/-- One fill per endpoint column plus the all-edges-enabled mask. -/
def endpoints : Euler.Input P.n P.m :=
  ⟨Vector.ofFn P.G.tail, Vector.ofFn P.G.head, Vector.replicate P.m true⟩

def capacities : Vector ℕ P.m := Vector.ofFn P.cap

-- Sketch: Pointwise vector lookup restores the two endpoint maps.
theorem endpoints_eq : storedGraph P.endpoints = P.G := by
  simp [storedGraph, endpoints, Euler.Input.graph]

-- Sketch: Same observation for the capacity column.
theorem capacities_eq : vectorFn P.capacities = P.cap := by
  funext i
  simp [capacities, vectorFn]

end BlockFlow.MaxFlow.Input
