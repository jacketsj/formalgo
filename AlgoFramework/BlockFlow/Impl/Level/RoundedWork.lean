import BlockFlow.Impl.Level.RoundedPublicLevel
import BlockFlow.Impl.Level.PublicWork
import BlockFlow.Impl.Repair.RoundedWork

/-!
# Original scalar and tape allowances for the rounded level

The rounded game and greedy matching fit the old scalar allowances.
All other node and hierarchy costs retain their exact public shape,
and the grid floor is accounted as a separate finite operation.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.IncidentPack
open BlockFlow.Impl.CMGGame BlockFlow.Impl.PackedGraph BlockFlow.Impl.Fair BlockFlow.Approx.Level

section Local

variable {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)

-- Sketch: Compose the exact scalar allowances and the explicit
-- local sign-tape fee. A completed leaf makes no tape request.
theorem roundedNodeCore_within (c : Fin m → V) (P : Fin n → ℕ) (parent : Fin n → Bool)
    (φ ε : V) (T : ℕ) (round : V → Method (OpRet V) V) (game repair : FairCall V n m) (hCost gameFee repairFee : ℕ)
    (hround : ∀ x, (round x).Within (opFee hCost) 0)
    (hg : ∀ caps, (game caps).Within (opFee hCost) gameFee)
    (hr : ∀ caps, (repair caps).Within (opFee hCost) repairFee) :
    (roundedNodeCore G c P parent φ ε T round game repair).Within (queryFee hCost)
      (nodeFee n m T gameFee repairFee) := by
  unfold roundedNodeCore nodeFee
  refine (liftScalar_within (zeroWeightM_within G c P parent hCost)).bind ?_
  intro done
  cases done with
  | true => exact Method.within_pure _ _
  | false =>
    exact (Method.within_ask _ _).bind (fun tape =>
      liftScalar_within (BlockFlow.Impl.Repair.roundedSplitM_within G c P parent φ ε T round game repair
        tape hCost gameFee repairFee hround hg hr))


end Local

variable {V : Type} [Inhabited V] {n m L : ℕ} {G : Digraph n m}
variable {cuts : List (Finset (Fin n))} (x : Input V G cuts L)

-- Sketch: Apply the actual node's two-callback bound on the prepared
-- data and enlarge its fee to the local affine envelope.
theorem roundedConcreteNode_within (φ ε : V) (T hCost B : ℕ) (round : V → Method (OpRet V) V)
    (hround : ∀ x, (round x).Within (opFee hCost) 0) (calls : Providers V n m)
    (h : Providers.Bounded x calls T hCost B) :
    NodeWithin x (roundedConcreteNode φ ε T round calls) (queryFee hCost) B := by
  intro vs hn scratch
  obtain ⟨g, r, hg, hr, hfee⟩ := h vs hn scratch
  let d := (x.prepare vs hn scratch).1.2
  exact (roundedNodeCore_within d.geometry.graph d.geometry.cap d.geometry.labels
    (fun w => decide (w.val < vs.length)) φ ε T round (calls d).1 (calls d).2
    hCost g r hround hg hr).mono hfee

-- Sketch: Sum the local allowances over the binary recursive driver,
-- whose affine resource charge uses the child's disjoint incidence mass.
theorem roundedConcreteLevel_within (φ ε : V) (T hCost B depth : ℕ) (round : V → Method (OpRet V) V)
    (hround : ∀ x, (round x).Within (opFee hCost) 0) (calls : Providers V n m)
    (h : Providers.Bounded x calls T hCost B) :
    (levelM x (roundedConcreteNode φ ε T round calls) depth).Within (queryFee hCost)
      (B * (1 + (3 * depth + 1) * (n + 2 * m))) :=
  levelM_within x _ _ (roundedConcreteNode_within x φ ε T hCost B round hround calls h) depth


-- Sketch: Compose the concrete fair allowances through the level's
-- all-reply affine recursion. Then enlarge its round and depth
-- coefficients using the public polynomial envelope.
theorem roundedHierarchyLevel_within_poly (B r T depth hCost : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hL : L ≤ levelCountBound B)
    (hT : T ≤ roundBound B r) (hd : depth ≤ depthBound B r)
    (φ ε qRound qRepair : V) (round : V → Method (OpRet V) V)
    (hround : ∀ x, (round x).Within (opFee hCost) 0) :
    (levelM x (roundedConcreteNode φ ε T round (hierarchyProviders B r ε qRound qRepair)) depth).Within
      (queryFee hCost) (levelPolynomial B r * (1 + n + 2 * m)) := by
  have hb := hierarchyProviders_bounded x B r T hCost hn hm hL ε qRound qRepair
  have hw := roundedConcreteLevel_within x φ ε T hCost (2 * nodeUnit B r T) depth round hround _ hb
  apply hw.mono
  simpa only [Nat.add_assoc] using levelBudget_le_poly B r T depth (n + 2 * m) hT hd



-- Sketch: The four public injections precede the rounded level.
-- Its existing round and depth counts satisfy the same uniform bounds.
theorem roundedPublicLevelM_within_uniform (round : ℕ → V → Method (OpRet V) V)
    (B r hCost : ℕ) (hn : n ≤ B) (hm : m ≤ B) (hL : L ≤ levelCountBound B)
    (hround : ∀ D x, (round D x).Within (opFee hCost) 0) :
    (roundedPublicLevelM round x B r).Within (queryFee hCost)
      (4 + levelPolynomial B r * (1 + n + 2 * m)) := by
  unfold roundedPublicLevelM
  let a := (levelCountsPlan n m B r).value
  refine (liftScalar_within (constantsM_within a.rounds a.depth L hCost)).bind ?_
  intro c
  rw [hierarchyProviderPlan_value]
  exact roundedHierarchyLevel_within_poly x B r a.rounds a.depth hCost hn hm hL
    (publicCounts_le B r n m hn hm).1 (publicCounts_le B r n m hn hm).2
    c.φ c.ε c.roundQ c.repairQ (round _) (hround _)

end BlockFlow.Impl.Level
