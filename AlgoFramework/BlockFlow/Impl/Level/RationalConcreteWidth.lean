import BlockFlow.Impl.Level.PublicWork
import BlockFlow.Impl.Level.RationalFairAdapter
import BlockFlow.Impl.Level.RationalPublicWidth

/-!
# Public one-level trace from the actual fair service contract

Every actual compact parent inherits the original capacity grid
and dimension envelope. Its packed row lists satisfy public
overlap, so both specific fair callbacks satisfy the local
numeric contract. The checked game, repair and represented level
driver then give the common public width bound.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Gen.IncidentPack BlockFlow.Impl.PackedGraph
open BlockFlow.Impl.CMGGame BlockFlow.Impl.Fair

variable {n m L B r q D M : ℕ} {G : Digraph n m} {cuts : List (Finset (Fin n))}

-- Sketch: The original capacity grid is preserved by compact
-- preparation. Specialize the concrete fair bound to both
-- providers and apply the already checked local node trace.
theorem roundedPublicLevel_trace_checked (x : Input ℚ G cuts L)
    (hfair : FairTraceAvailable B r q) (hc : ∀ e, GridBound D M (x.capacity e))
    (hD : 0 < D) (hDb : D ≤ 2^q) (hMb : M ≤ 2^q)
    (hn : n ≤ B) (hm : m ≤ B) (hL : L ≤ levelCountBound B) :
    WidthTrace (hierarchyWidthPolynomial B r q)
      (roundedPublicLevelM (fun D a => pure (gridFloorRat D a)) x B r) := by
  let counts := (levelCountsPlan n m B r).value
  let T := counts.rounds
  let depth := counts.depth
  let c := rationalConstants T depth L
  have ⟨hT,hd⟩ := publicCounts_le B r n m hn hm
  have hcb := publicConstants_bound (q := q) hT hd hL
  have hconst : constantBits T depth L ≤ hierarchyWidthPolynomial B r q := by
    have h1 := publicConstantBits_le hT hd hL
    have h2 : publicConstantBits B r ≤ beforeFairBits B r q := by unfold beforeFairBits; omega
    have h3 : beforeFairBits B r q ≤ publicNodeBits B r q := by
      unfold publicNodeBits fairInputBits
      omega
    have h4 : publicNodeBits B r q ≤ hierarchyWidthPolynomial B r q := by
      unfold hierarchyWidthPolynomial
      exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 4000000)).trans
        (Nat.le_mul_of_pos_right _ (by omega))
    exact h1.trans (h2.trans (h3.trans h4))
  refine roundedPublicLevel_trace x B r hconst ?_
  dsimp only
  intro vs hvs scratch
  let prep := x.prepare vs hvs scratch
  let k := packedSize vs
  let l := prep.1.1
  let d := prep.1.2
  obtain ⟨p,hrep⟩ := x.prepare_rep vs hvs scratch
  have hdims := preparedDims_le x vs hvs scratch
  have hk : k ≤ B := hdims.1.trans hn
  have hl : l ≤ B := hdims.2.trans hm
  have hd' : ∀ e, GridBound D M (d.geometry.cap e) := x.prepare_grid hc vs hvs scratch
  let w := concreteGameWidth D M B r q T k l c.φ c.ε
  have hg := concreteFairCall_bound hrep hfair hk hl hL hD hDb hMb hT hcb.phi hcb.eps hcb.roundQ
  have hr := concreteFairCall_bound hrep hfair hk hl hL hD hDb hMb hT hcb.phi hcb.eps hcb.repairQ
  have hF : 0 < w.projectionGrid := by unfold w concreteGameWidth cmgGrid; positivity
  have htrace := roundedNodeCore_trace d.geometry.graph d.geometry.cap d.geometry.labels
    (fun v => decide (v.val < vs.length)) c.φ c.ε
    (hierarchyProviders B r c.ε c.roundQ c.repairQ d).1
    (hierarchyProviders B r c.ε c.roundQ c.repairQ d).2 w (publicFairBits B r q)
    hd' hcb.phi hcb.eps hg (fun caps hcaps => (hr caps hcaps).1) hD hF
    (concreteFairGrid_pos hD)
  exact htrace.mono (concreteNodeBits_le hDb hMb hk hl hT hcb.phi hcb.eps)

end BlockFlow.Impl.Level
