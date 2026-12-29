import BlockFlow.Applications.Network

/-! # Attach local convex costs to a partitioned network

This constructor fixes the network data and collects the four cost
obligations common to the power and circuit applications.
-/
namespace BlockFlow.Applications

variable {n m J K : ℕ}

def Partition.problem (P : Partition m J K) (N : Network n m)
    (C : Fin K → (Fin J → ℝ) → ℝ)
    (locality : ∀ B x y, (∀ j, P.block j = B → x j = y j) → C B x = C B y)
    (nonneg : ∀ B x, x ∈ Nonneg J → 0 ≤ C B x)
    (convex : ∀ B, ConvexOn ℝ (Nonneg J) (C B))
    (cont : ∀ B, ContinuousOn (C B) (Nonneg J)) : BlockInstance where
  n := n
  m := m
  J := J
  K := K
  G := N.graph
  lower := N.lower
  upper := N.upper
  demand := N.demand
  group := P.group
  coeff := P.coeff
  block := P.block
  cost := C
  lower_lt_upper := N.room
  coeff_pos := P.pos
  group_nonempty := P.onto
  cost_local := locality
  cost_nonneg := nonneg
  cost_convex := convex
  cost_continuous := cont

end BlockFlow.Applications
