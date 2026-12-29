import BlockFlow.Impl.Hierarchy.Refinement
import BlockFlow.Impl.PackedFamily

/-!
# Shared sparse family index for the next represented level

The prefix's cut layout provides an actual indexed row vector.
Build the inverse vertex-to-row membership table once before the
level recursion. Cast its dependent row-count type to the semantic
cut-list length without constructing finite sets in the method.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine BlockFlow.Approx.Level BlockFlow.Approx.PackedCuts
open BlockFlow.Gen.IncidentPack BlockFlow.Impl

variable {n k : ℕ}

/-- Compute the transpose on the represented physical dimension,
then cast the entry type to the semantic row count. -/
def indexCast {cuts : List (Finset (Fin n))} (rs : Vector (List (Fin n)) k)
    (h : k = cuts.length) : Vector (List (Fin cuts.length)) n :=
  cast (by rw [h]) (PackedFamily.index rs)

-- Sketch: Eliminate the row-count equality, then use the standard
-- sparse inverse-membership correctness theorem.
theorem indexCast_indexed {cuts : List (Finset (Fin n))} (rs : Vector (List (Fin n)) k)
    (h : k = cuts.length) (hr : Layout.Rows cuts (rs.cast h)) :
    Indexed cuts (Buckets.row (indexCast rs h)) := by
  subst k
  exact PackedFamily.indexed hr

namespace RefinementData

variable {s : PrefixData n} (x : RefinementData s)
variable {m : ℕ} {G : Digraph n m} {V : Type}

/-- The actual level input retains one inverse membership table.
Every later compact parent scans only the memberships of its own
active vertex list. The semantic cut lists occur only in indices
and their erased correctness proofs. -/
def input (inc : Incidence G) (c : Fin m → V) :
    Level.Input V G x.cutLayers.cuts s.length :=
  let f := x.family
  let ix := indexCast f.rows x.family_count
  ⟨inc, s.top, c, Buckets.row ix, indexCast_indexed f.rows x.family_count x.family_rep,
    x.cutLayers.overlap, x.cutLayers.cover s.nonempty s.model_singletons⟩

-- Sketch: The supplied original capacities are kept unchanged as
-- the indexed accessor of the level input.
theorem input_capacity (inc : Incidence G) (c : Fin m → V) :
    (x.input inc c).capacity = c := rfl

-- Sketch: The packed level sees the last actual committed label vector.
theorem input_top (inc : Incidence G) (c : Fin m → V) :
    (x.input inc c).top = s.model.top := rfl

end RefinementData

end BlockFlow.Impl.Hierarchy
