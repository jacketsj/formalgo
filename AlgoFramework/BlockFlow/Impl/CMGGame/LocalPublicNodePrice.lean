import BlockFlow.Impl.CMGGame.LocalPackedNodeBudget
import BlockFlow.Impl.CMGGame.LocalNodeRegion
import BlockFlow.Impl.Hierarchy.GraphRateBounded

/-! Install the actual compact local node fee in the bounded-prefix
hierarchy price contract. The only additional field is the already
maintained top-label magnitude bound. The coefficient is a fixed
degree-five polynomial in the public hierarchy width. -/
namespace BlockFlow.Impl.CMGGame.LocalNodeWords

open Engine MachineKit.Control BlockFlow.Gen BlockFlow.Gen.IncidentPack
open BlockFlow.Approx BlockFlow.Approx.Level BlockFlow.Impl.Level BlockFlow.Impl.PackedGraph
open BlockFlow.Impl.Hierarchy BlockFlow.Impl.Services BlockFlow.Impl.Fair
open LocalSetupWords LocalReplayData

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000

attribute [local irreducible] hierarchyWidthPolynomial fairInputBits rationalConstants publicCounts cmgGrid

-- Sketch: Use the exact packed representation of every actual
-- prepared node and transport the original capacity and label
-- bounds. The deterministic region cost is the checked source meter.
theorem public_node_priced (hf : PackedFairReplay) :
    ∃ K : Nat, ∀ B r ell S W : Nat,
      hierarchyWidthPolynomial B r (graphInputBits S ell) ≤ W →
      GraphMachine.PublicNodePricedBounded region.plan B r ell S (2^W) (K*(W+1)^5) := by
  obtain ⟨K,hK⟩ := packed_node_budget hf
  refine ⟨K,?_⟩
  intro B r ell S W hW n m L G cuts x hinc hn hm hL hS hSb hnonneg hcap htop
  let q := graphInputBits S ell
  let cs := (levelCountsPlan n m B r).value
  let ctr := publicControl S B r q cs.rounds cs.depth L
  have he : DriverWords.refresh (ControlWords.sourceControl (n,m,B,r,ell,S,2^W)) L=ctr :=
    control_source n m B r ell S (2^W) L
  rw [he]
  intro vs hv scratch xs i
  let p := x.prepare vs hv scratch
  let d := p.1.2
  let k := packedSize vs
  let l := p.1.1
  obtain ⟨pack,hrep⟩ := x.prepare_rep vs hv scratch
  have hdims := preparedDims_le x vs hv scratch
  have hk : k ≤ B := hdims.1.trans hn
  have hl : l ≤ B := hdims.2.trans hm
  have ha : vs.length ≤ B := (packedSize_ge hv).trans hk
  have hc := x.prepare_grid hcap vs hv scratch
  have hnonneg' : ∀ e,0≤d.geometry.cap e := by
    rw [hrep.cap]
    intro e
    exact hnonneg (pack.edge e)
  obtain ⟨hT,hdepth⟩ := publicCounts_le B r n m hn hm
  have hfee := hK hrep hm ha hk hl hL hS hSb hT hdepth hW hc hnonneg' htop xs i
  change LocalNodeWords.work (sourceInput ctr d.geometry d.rows,xs,i) ≤ K*(W+1)^5*(1+k+l)
  exact hfee.trans (by rw [show k+l+1=1+k+l by omega])

end BlockFlow.Impl.CMGGame.LocalNodeWords
