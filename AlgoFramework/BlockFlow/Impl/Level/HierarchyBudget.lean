import BlockFlow.Impl.Level.FairBudget
import BlockFlow.Impl.Fair.LevelProvider

/-!
# Actual represented hierarchy-level fee

The concrete game and repair callbacks use the same compact graph
and row table. Their all-reply sparse allowance supplies the local
node coefficient, independently of the randomized recursion invariant.
The complete represented level has an explicit polynomial-logarithmic
scalar and sign-bit fee times the original incidence size.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.IncidentPack
open BlockFlow.Impl.Fair BlockFlow.Impl.PackedGraph BlockFlow.Approx.Level

variable {V : Type} [Inhabited V] {n m L : ℕ} {G : Digraph n m}
variable {cuts : List (Finset (Fin n))} (x : Input V G cuts L)

-- Sketch: Every actual prepared parent has a valid packed row table
-- and dimensions bounded by the original graph. Apply the uniform
-- sparse fee to both callbacks, then the local size composition.
theorem hierarchyProviders_bounded (B r T hCost : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hL : L ≤ levelCountBound B)
    (ε qRound qRepair : V) :
    Providers.Bounded x (hierarchyProviders B r ε qRound qRepair) T hCost
      (2 * nodeUnit B r T) := by
  apply Providers.bounded_of_sparse x _ B r T hCost hn
  intro vs hd scratch
  obtain ⟨pack, hrep⟩ := x.prepare_rep vs hd scratch
  obtain ⟨hk, hl⟩ := preparedDims_le x vs hd scratch
  refine ⟨?_, ?_⟩
  · intro caps
    exact packedFairCall_sparse_within hrep B r hCost (hk.trans hn) (hl.trans hm) hL
      ε qRound caps
  · intro caps
    exact packedFairCall_sparse_within hrep B r hCost (hk.trans hn) (hl.trans hm) hL
      ε qRepair caps

-- Sketch: Compose the concrete fair allowances through the level's
-- all-reply affine recursion. Then enlarge its round and depth
-- coefficients using the public polynomial envelope.
theorem hierarchyLevel_within_poly (B r T depth hCost : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hL : L ≤ levelCountBound B)
    (hT : T ≤ roundBound B r) (hd : depth ≤ depthBound B r)
    (φ ε qRound qRepair : V) :
    (levelM x (concreteNode φ ε T (hierarchyProviders B r ε qRound qRepair)) depth).Within
      (queryFee hCost) (levelPolynomial B r * (1 + n + 2 * m)) := by
  have hb := hierarchyProviders_bounded x B r T hCost hn hm hL ε qRound qRepair
  have hw := concreteLevel_within x φ ε T hCost (2 * nodeUnit B r T) depth _ hb
  apply hw.mono
  simpa only [Nat.add_assoc] using levelBudget_le_poly B r T depth (n + 2 * m) hT hd

end BlockFlow.Impl.Level
