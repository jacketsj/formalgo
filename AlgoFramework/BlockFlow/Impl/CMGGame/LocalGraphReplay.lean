import BlockFlow.Impl.CMGGame.LocalPackedData
import BlockFlow.Impl.CMGGame.LocalNodeReplay
import BlockFlow.Impl.Hierarchy.GraphNode
import BlockFlow.Impl.Level.RationalDriverWidth
import BlockFlow.Impl.Level.PublicWork

/-! Every actual incident-packed parent inherits capacity-grid and
dimension bounds. Refreshing the public controls at the current
prefix specializes the concrete local replay to the hierarchy's
indexed sign driver. -/

namespace BlockFlow.Impl.CMGGame.LocalNodeWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.IncidentPack BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.PackedGraph BlockFlow.Impl.Level BlockFlow.Impl.Fair
open BlockFlow.Impl.Hierarchy BlockFlow.Impl.Services
open LocalSetupWords LocalReplayData

/-- The last source bridge at the fixed fair-provider boundary.
It uses the actual auxiliary graph/row data and the uniform
control envelope for either quality parameter. -/
def PackedFairReplay : Prop :=
  ∀ {n m a k l L B r q D T depth : Nat} {G : Digraph n m} {A : Finset (Fin n)}
    {pack : IncidentPack G A k l} {x : PackedGraph.Data ℚ n m a k l}
    {P : Fin n → Nat} {c : Fin m → ℚ} {cuts : List (Finset (Fin n))}
    (hrep : Rep pack x P c cuts L) (u : Fin l → Nat) (p : CMGGame.Prepared ℚ k)
    (hD : 0<D) (hDb : D≤2^q) (hk : k≤B) (hl : l≤B) (hT : T≤roundBound B r)
    (hd : depth≤depthBound B r) (hL : L≤levelCountBound B),
    let cst := rationalConstants T depth L
    let z := publicData x.geometry.graph D B r q T depth L u x.geometry.labels
      (fun v=>decide (v.val<a)) (sharedData x) p
    z.FairReplay (hierarchyProviders B r cst.ε cst.roundQ cst.repairQ x).1 0 ∧
      z.FairReplay (hierarchyProviders B r cst.ε cst.roundQ cst.repairQ x).2 1

attribute [local irreducible] rationalConstants cmgGrid hierarchyWidthPolynomial fairInputBits publicCounts

private theorem constants_tuple (D T depth F C : Nat) (u v : ConstantsWords.Output) (w : Nat × Nat × Nat × Nat × Nat) :
    DriverWords.changeConstants (D,T,depth,F,C,u,w) v=(D,T,depth,F,C,v,w) := rfl

-- Sketch: The public preamble fields and refreshed four rational
-- constants are definitionally the same local control tuple.
theorem control_source (n m B r ell S C L : Nat) :
    let c := (levelCountsPlan n m B r).value
    DriverWords.refresh (ControlWords.sourceControl (n,m,B,r,ell,S,C)) L =
      publicControl S B r (graphInputBits S ell) c.rounds c.depth L := by
  rw [ControlWords.refresh_eq]
  unfold ControlWords.sourceControl publicControl
  rw [constants_tuple]
  rfl

set_option maxHeartbeats 3000000 in
-- Sketch: Compact preparation retains the original grid and
-- overlap. Build the exact initial local game and apply both
-- concrete fair provider contracts to the indexed sign replay.
theorem compact_replay (hf : PackedFairReplay) : GraphMachine.CompactReplay output := by
  intro n m L G cuts x B r ell S C hinc hn hm hL hS hSb hnonneg hcap
  let q := graphInputBits S ell
  let cs := (levelCountsPlan n m B r).value
  let ctr := publicControl S B r q cs.rounds cs.depth L
  have hct : DriverWords.refresh (ControlWords.sourceControl (n,m,B,r,ell,S,C)) L=ctr := control_source n m B r ell S C L
  rw [hct]
  intro vs hv scratch xs i
  let prep := x.prepare vs hv scratch
  let d := prep.1.2
  let k := packedSize vs
  let l := prep.1.1
  obtain ⟨pack,hrep⟩ := x.prepare_rep vs hv scratch
  have hdims := preparedDims_le x vs hv scratch
  have hk : k≤B := hdims.1.trans hn
  have hl : l≤B := hdims.2.trans hm
  have hc := x.prepare_grid hcap vs hv scratch
  have hnonneg' : ∀ e, 0≤d.geometry.cap e := by rw [hrep.cap]; intro e; exact hnonneg (pack.edge e)
  obtain ⟨hT,hdepth⟩ := publicCounts_le B r n m hn hm
  obtain ⟨u,p,hcu,hvalid,hprep,hseed⟩ := prepare_data d S B r q cs.rounds cs.depth L hS hSb hk hl hT hdepth hL hc hnonneg'
  let z := publicData d.geometry.graph S B r q cs.rounds cs.depth L u d.geometry.labels
    (fun v=>decide (v.val<vs.length)) (sharedData d) p
  let cst := rationalConstants cs.rounds cs.depth L
  let game := (hierarchyProviders B r cst.ε cst.roundQ cst.repairQ d).1
  let repair := (hierarchyProviders B r cst.ε cst.roundQ cst.repairQ d).2
  have hFair := hf hrep u p hS hSb hk hl hT hdepth hL
  let y : Input := (sourceInput ctr d.geometry d.rows,xs,i)
  obtain ⟨out,j,he,ht,hmask⟩ := z.node_core hvalid game repair hFair.1 hFair.2 hprep y xs i (by
    change (LocalSeedWords.output (LocalSetupWords.output (sourceInput z.ctl d.geometry d.rows)),xs,i)=_
    change LocalSeedWords.output (LocalSetupWords.output (sourceInput z.ctl d.geometry d.rows))=_ at hseed
    rw [hseed])
  refine ⟨out,j,?_,ht,hmask⟩
  change Replay.run xs (roundedNodeCore d.geometry.graph d.geometry.cap d.geometry.labels (fun v=>decide (v.val<vs.length))
    cst.φ cst.ε cs.rounds (fun t=>pure (gridFloorRat (cmgGrid B r cs.rounds) t)) game repair) i=(some out,j)
  rw [← hcu]
  exact he

end BlockFlow.Impl.CMGGame.LocalNodeWords
