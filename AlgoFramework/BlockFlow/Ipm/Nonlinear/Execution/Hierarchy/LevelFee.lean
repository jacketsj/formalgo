import BlockFlow.Impl.Level.RoundedPublicLevel
import BlockFlow.Impl.Level.PublicWork
import BlockFlow.Ipm.Nonlinear.Execution.Hierarchy.SplitFee

/-!
# Charged rounding throughout a hierarchy level

The public node allowance already dominates the number of rounded
coordinates. A factor of one plus the per-floor scalar fee therefore
pays for the original operations as well as comparison rounding.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.IncidentPack
open BlockFlow.Impl.CMGGame BlockFlow.Impl.PackedGraph BlockFlow.Impl.Fair BlockFlow.Approx.Level

section Local

variable {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)

-- Sketch: Compose the exact scalar allowances and the explicit
-- local sign-tape fee. A completed leaf makes no tape request.
theorem roundedNodeCore_within_fee (c : Fin m → V) (P : Fin n → ℕ) (parent : Fin n → Bool)
    (φ ε : V) (T : ℕ) (round : V → Method (OpRet V) V) (game repair : FairCall V n m) (hCost gameFee repairFee roundCost : ℕ)
    (hround : ∀ x, (round x).Within (opFee hCost) roundCost)
    (hg : ∀ caps, (game caps).Within (opFee hCost) gameFee)
    (hr : ∀ caps, (repair caps).Within (opFee hCost) repairFee) :
    (roundedNodeCore G c P parent φ ε T round game repair).Within (queryFee hCost)
      ((roundCost+1)*nodeFee n m T gameFee repairFee) := by
  have hbase : T*(T*n) ≤ nodeFee n m T gameFee repairFee := by
    have hh : T*n ≤ CMGGame.stepFee n m T gameFee := by
      unfold CMGGame.stepFee CMGGame.roundFee
      have hp := Nat.mul_le_mul_left T (show n ≤ (m+2*n)*8 by omega)
      omega
    refine (Nat.mul_le_mul_left T hh).trans ?_
    unfold nodeFee BlockFlow.Impl.Repair.splitFee CMGGame.gameFee
    omega
  have hextra : T*(T*(n*roundCost)) ≤ roundCost*nodeFee n m T gameFee repairFee := by
    rw [show T*(T*(n*roundCost)) = roundCost*(T*(T*n)) by ring]
    exact Nat.mul_le_mul_left _ hbase
  have hnode : nodeFee n m T gameFee repairFee + T*(T*(n*roundCost)) ≤
      (roundCost+1)*nodeFee n m T gameFee repairFee := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  apply Method.Within.mono _ hnode
  unfold roundedNodeCore nodeFee
  refine ((liftScalar_within (zeroWeightM_within G c P parent hCost)).bind
    (m := n*T + (BlockFlow.Impl.Repair.splitFee n m T gameFee repairFee + T*(T*(n*roundCost)))) ?_).mono (by omega)
  intro done
  cases done with
  | true => exact Method.within_pure _ _
  | false =>
    exact (Method.within_ask _ _).bind (fun tape =>
      liftScalar_within (BlockFlow.Impl.Repair.roundedSplitM_within_fee G c P parent φ ε T round game repair
        tape hCost gameFee repairFee roundCost hround hg hr))


end Local

variable {V : Type} [Inhabited V] {n m L : ℕ} {G : Digraph n m}
variable {cuts : List (Finset (Fin n))} (x : Input V G cuts L)

-- Sketch: Apply the actual node's two-callback bound on the prepared
-- data and enlarge its fee to the local affine envelope.
theorem roundedConcreteNode_within_fee (φ ε : V) (T hCost B roundCost : ℕ) (round : V → Method (OpRet V) V)
    (hround : ∀ x, (round x).Within (opFee hCost) roundCost) (calls : Providers V n m)
    (h : Providers.Bounded x calls T hCost B) :
    NodeWithin x (roundedConcreteNode φ ε T round calls) (queryFee hCost) ((roundCost+1)*B) := by
  intro vs hn scratch
  obtain ⟨g, r, hg, hr, hfee⟩ := h vs hn scratch
  let d := (x.prepare vs hn scratch).1.2
  exact (roundedNodeCore_within_fee d.geometry.graph d.geometry.cap d.geometry.labels
    (fun w => decide (w.val < vs.length)) φ ε T round (calls d).1 (calls d).2
    hCost g r roundCost hround hg hr).mono (by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hfee)

-- Sketch: Sum the local allowances over the binary recursive driver,
-- whose affine resource charge uses the child's disjoint incidence mass.
theorem roundedConcreteLevel_within_fee (φ ε : V) (T hCost B depth roundCost : ℕ) (round : V → Method (OpRet V) V)
    (hround : ∀ x, (round x).Within (opFee hCost) roundCost) (calls : Providers V n m)
    (h : Providers.Bounded x calls T hCost B) :
    (levelM x (roundedConcreteNode φ ε T round calls) depth).Within (queryFee hCost)
      ((roundCost+1) * B * (1 + (3 * depth + 1) * (n + 2 * m))) :=
  levelM_within x _ _ (roundedConcreteNode_within_fee x φ ε T hCost B roundCost round hround calls h) depth


-- Sketch: Compose the concrete fair allowances through the level's
-- all-reply affine recursion. Then enlarge its round and depth
-- coefficients using the public polynomial envelope.
set_option maxHeartbeats 1000000 in
theorem roundedHierarchyLevel_within_poly_fee (B r T depth hCost roundCost : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hL : L ≤ levelCountBound B)
    (hT : T ≤ roundBound B r) (hd : depth ≤ depthBound B r)
    (φ ε qRound qRepair : V) (round : V → Method (OpRet V) V)
    (hround : ∀ x, (round x).Within (opFee hCost) roundCost) :
    (levelM x (roundedConcreteNode φ ε T round (hierarchyProviders B r ε qRound qRepair)) depth).Within
      (queryFee hCost) ((roundCost+1)*levelPolynomial B r * (1 + n + 2 * m)) := by
  have hb := hierarchyProviders_bounded x B r T hCost hn hm hL ε qRound qRepair
  have hw := roundedConcreteLevel_within_fee x φ ε T hCost (2 * nodeUnit B r T) depth roundCost round hround _ hb
  have hbound : (roundCost+1)*2*nodeUnit B r T*(1+(3*depth+1)*(n+2*m)) ≤
      (roundCost+1)*levelPolynomial B r*(1+n+2*m) := by
    calc
      _ = (roundCost+1)*(2*nodeUnit B r T*(1+(3*depth+1)*(n+2*m))) := by ring
      _ ≤ (roundCost+1)*(levelPolynomial B r*(1+(n+2*m))) :=
        Nat.mul_le_mul_left _ (levelBudget_le_poly B r T depth (n+2*m) hT hd)
      _ = _ := by ring
  have hbound' : (roundCost+1)*(2*nodeUnit B r T)*(1+(3*depth+1)*(n+2*m)) ≤
      (roundCost+1)*levelPolynomial B r*(1+n+2*m) := by
    rw [← Nat.mul_assoc]
    exact hbound
  exact hw.mono hbound'



-- Sketch: The four public injections precede the rounded level.
-- Its existing round and depth counts satisfy the same uniform bounds.
theorem roundedPublicLevelM_within_uniform_fee (round : ℕ → V → Method (OpRet V) V)
    (B r hCost roundCost : ℕ) (hn : n ≤ B) (hm : m ≤ B) (hL : L ≤ levelCountBound B)
    (hround : ∀ D x, (round D x).Within (opFee hCost) roundCost) :
    (roundedPublicLevelM round x B r).Within (queryFee hCost)
      ((roundCost+1)*(4 + levelPolynomial B r * (1 + n + 2 * m))) := by
  unfold roundedPublicLevelM
  let a := (levelCountsPlan n m B r).value
  refine ((liftScalar_within (constantsM_within a.rounds a.depth L hCost)).bind
    (m := (roundCost+1)*levelPolynomial B r*(1+n+2*m)) ?_).mono (by
      rw [Nat.mul_add (roundCost+1) 4, ← Nat.mul_assoc]
      have h : 4 ≤ (roundCost+1)*4 := Nat.le_mul_of_pos_left _ (by omega)
      exact Nat.add_le_add_right h _)
  intro c
  rw [hierarchyProviderPlan_value]
  exact roundedHierarchyLevel_within_poly_fee x B r a.rounds a.depth hCost roundCost hn hm hL
    (publicCounts_le B r n m hn hm).1 (publicCounts_le B r n m hn hm).2
    c.φ c.ε c.roundQ c.repairQ (round _) (hround _)

end BlockFlow.Impl.Level
