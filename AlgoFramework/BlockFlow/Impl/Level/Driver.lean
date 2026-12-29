import BlockFlow.Impl.Level.Labels
import BlockFlow.Impl.PackedGraph.Children
import BlockFlow.Impl.Repair.PackedSplit

/-!
# Represented recursive clustering driver

At each visited nonempty parent, prepare only its incident graph
and restricted sparse rows, using the shared scratch. The node
provider consumes those actual local arrays and returns a local
split mask or a completed cell. Recursion threads the reusable
scratch through the left and then the right subtree. Its returned
label records cover only the corresponding parent.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Gen BlockFlow.Gen.CutCoords BlockFlow.Gen.IncidentPack
open BlockFlow.Impl.PackedGraph Finset

variable {V : Type} {n m L : ℕ} {G : Digraph n m} {cuts : List (Finset (Fin n))}

/-- Shared graph and prefix row data of one clustering level. -/
structure Input (V : Type) (G : Digraph n m) (cuts : List (Finset (Fin n))) (L : ℕ) where
  inc : Incidence G
  top : Fin n → ℕ
  capacity : Fin m → V
  members : Fin n → List (Fin cuts.length)
  indexed : BlockFlow.Approx.PackedCuts.Indexed cuts members
  overlap : Overlap cuts L
  cover : ∀ v, {v} ∈ cuts

/-- Node provider consumes compact numerical data. A none reply denotes
a completed cell (or a failed branch already subject to its error bound).
The effect can include both scalar operations and fresh sign-tape draws. -/
abbrev NodeCall {Q : Type} (R : Q → Type) (V : Type) (n m : ℕ) :=
  ∀ {a k l : ℕ}, Data V n m a k l → Method R (Option (BlockFlow.Impl.Repair.SplitData k))

variable (x : Input V G cuts L)

/-- Local preparation uses the shared incidence and membership indices. -/
def Input.prepare (vs : List (Fin n)) (hn : vs.Nodup) (scratch : Scratch n) :=
  PackedGraph.prepare x.inc scratch vs hn x.top x.capacity x.members

-- Sketch: The local graph and row arrays represent an incident pack
-- of exactly the supplied parent vertex list.
theorem Input.prepare_rep (vs : List (Fin n)) (hn : vs.Nodup) (scratch : Scratch n) :
    let a := (x.prepare vs hn scratch).1
    ∃ p : IncidentPack G vs.toFinset (packedSize vs) a.1,
      Rep p a.2 x.top x.capacity cuts L :=
  PackedGraph.prepare_rep x.inc hn scratch x.top x.capacity x.indexed x.overlap x.cover

/-- Two duplicate-free child lists, computed from the actual local mask. -/
structure Children (n : ℕ) where
  left : List (Fin n)
  right : List (Fin n)
  left_nodup : left.Nodup
  right_nodup : right.Nodup

/-- Read the two already prepared inverse-index lists. The duplicate
freedom proof is erased. No preparation is repeated to emit a split. -/
def Children.ofData {a k l : ℕ} (d : Data V n m a k l) (ha : a ≤ k)
    (s : BlockFlow.Impl.Repair.SplitData k)
    (hn : (d.childLists ha (Method.readVector s.mask)).1.Nodup ∧
      (d.childLists ha (Method.readVector s.mask)).2.Nodup) : Children n :=
  let lr := d.childLists ha (Method.readVector s.mask)
  ⟨lr.1, lr.2, hn.1, hn.2⟩

/-- The actual prepared inverse map gives duplicate-free child lists. -/
theorem Input.children_nodup (vs : List (Fin n)) (hn : vs.Nodup) (scratch : Scratch n)
    (s : BlockFlow.Impl.Repair.SplitData (packedSize vs)) :
    ((x.prepare vs hn scratch).1.2.childLists (packedSize_ge hn) (Method.readVector s.mask)).1.Nodup ∧
      ((x.prepare vs hn scratch).1.2.childLists (packedSize_ge hn) (Method.readVector s.mask)).2.Nodup := by
  obtain ⟨p, hp⟩ := x.prepare_rep vs hn scratch
  exact hp.childLists_nodup (packedSize_ge hn) (Method.readVector s.mask)

-- This notation is a mathematical observation of the emitted lists.
def Input.children (vs : List (Fin n)) (hn : vs.Nodup) (scratch : Scratch n)
    (s : BlockFlow.Impl.Repair.SplitData (packedSize vs)) : Children n :=
  Children.ofData (x.prepare vs hn scratch).1.2 (packedSize_ge hn) s (x.children_nodup vs hn scratch s)

-- Sketch: The prepared inverse vertex array translates the local split
-- mask exactly to the lifted cut and its original parent complement.
theorem Input.children_sets (vs : List (Fin n)) (hn : vs.Nodup) (scratch : Scratch n)
    (s : BlockFlow.Impl.Repair.SplitData (packedSize vs))
    {p : IncidentPack G vs.toFinset (packedSize vs) (x.prepare vs hn scratch).1.1}
    (hp : Rep p (x.prepare vs hn scratch).1.2 x.top x.capacity cuts L) :
    let kids := x.children vs hn scratch s
    kids.left.toFinset = p.liftSet s.set ∧ kids.right.toFinset = vs.toFinset \ p.liftSet s.set :=
  hp.childLists_sets (packedSize_ge hn) (Method.readVector s.mask) s.set (fun v => by
    simp [BlockFlow.Impl.Repair.SplitData.set, Method.readVector])

variable {Q : Type} {R : Q → Type} (node : NodeCall R V n m)

/-- Visit a parent with bounded remaining depth. The scratch array is
passed sequentially, and the right completed branch returns just its
constant label records. Empty parents are completed before preparation. -/
def runM : ℕ → (vs : List (Fin n)) → vs.Nodup → Scratch n →
    Method R (Labels n × Scratch n)
  | 0, vs, _, scratch => pure (Labels.leaf vs, scratch)
  | fuel + 1, vs, hn, scratch =>
    if vs.isEmpty then pure (Labels.leaf vs, scratch)
    else do
      let prepared := x.prepare vs hn scratch
      let reply ← node prepared.1.2
      match reply with
      | none => pure (Labels.leaf vs, prepared.2)
      | some s =>
        let kids := Children.ofData prepared.1.2 (packedSize_ge hn) s (x.children_nodup vs hn scratch s)
        let left ← runM fuel kids.left kids.left_nodup prepared.2
        let right ← if s.recurRight then runM fuel kids.right kids.right_nodup left.2
          else pure (Labels.leaf kids.right, left.2)
        pure (Labels.merge left.1 right.1, right.2)

/-- Run one represented level from the full vertex list and scatter
its completed root records into a single indexed output vector. -/
def levelM (depth : ℕ) : Method R (Fin n → ℕ) := do
  let out ← runM x node depth (List.finRange n) (List.nodup_finRange n) (Scratch.empty n)
  pure (Method.readVector (out.1.scatter (Vector.replicate n 0)))

end BlockFlow.Impl.Level
