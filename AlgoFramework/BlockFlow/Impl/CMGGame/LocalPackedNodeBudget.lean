import BlockFlow.Impl.CMGGame.LocalNodePublicArithmetic
import BlockFlow.Impl.CMGGame.LocalPublicSetupMetric
import BlockFlow.Impl.CMGGame.LocalPublicFairPrice
import BlockFlow.Impl.CMGGame.LocalNodePrice
import BlockFlow.Impl.CMGGame.LocalGraphReplay

/-! Uniform sparse price of one actual represented and prepared
parent, independent of the length or contents of the external
sign tape. The public bit allowance covers the complete guarded
local state and all arithmetic requests. -/
namespace BlockFlow.Impl.CMGGame.LocalNodeWords

open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.IncidentPack BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.PackedGraph BlockFlow.Impl.Level BlockFlow.Impl.Fair
open BlockFlow.Impl.CMGPrep NaturalDegree
open LocalSetupWords LocalReplayData MachineKit.Control Formalgo.Lib.IR

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000

attribute [local irreducible] hierarchyWidthPolynomial fairInputBits rationalConstants publicCounts
  PairWords.ScheduleFormula.fairWidth Trace.fairMassBits cmgGrid

variable {n m a k l L B r q D T depth W : Nat} {G : Digraph n m} {A : Finset (Fin n)}
    {pack : IncidentPack G A k l} {d : PackedGraph.Data ℚ n m a k l}
    {P : Fin n → Nat} {c : Fin m → ℚ} {cuts : List (Finset (Fin n))}

-- The exact setup output supplies the actual seed input, with the
-- original sparse row tables and common-grid capacity numerators.
private theorem seed_input_eq (u : Fin l → Nat) (hD : 0 < D)
    (hu : ∀ e,d.geometry.cap e=numValue D (u e)) :
    LocalSetupWords.output (sourceInput (publicControl D B r q T depth L) d.geometry d.rows)=
      LocalSeedWords.sourceInput d.geometry.graph (publicControl D B r q T depth L)
        u d.geometry.labels (fun v=>decide (v.val < a)) (sharedData d) := by
  let ctl := publicControl D B r q T depth L
  let I := sourceInput ctl d.geometry d.rows
  change LocalSetupWords.output I=_
  rw [show LocalSetupWords.output I=(ctl,LocalSetupWords.graph I,LocalSetupWords.shared I) from rfl]
  rw [LocalSetupWords.graph_source ctl d.geometry d.rows u hD hu,shared_eq d D B r q T depth L]
  rfl

-- Sketch: Prepare once and use the same exact source state for the
-- fair replay, physical fee, and local live invariant. The bound
-- absorbs every counted visit including the unsuccessful terminal
-- visit and possible repair.
theorem packed_node_budget (hf : PackedFairReplay) :
    ∃ K : Nat, ∀ {n m a k l L B r q D T depth W : Nat} {G : Digraph n m} {A : Finset (Fin n)}
      {pack : IncidentPack G A k l} {d : PackedGraph.Data ℚ n m a k l}
      {P : Fin n → Nat} {c : Fin m → ℚ} {cuts : List (Finset (Fin n))}
      (_ : PackedGraph.Rep pack d P c cuts L),
      m ≤ B → a ≤ B → k ≤ B → l ≤ B → L ≤ levelCountBound B →
      0 < D → D ≤ 2^q → T ≤ roundBound B r → depth ≤ depthBound B r →
      hierarchyWidthPolynomial B r q ≤ W →
      (∀ e,GridBound D (2^q) (d.geometry.cap e)) →
      (∀ e,0 ≤ d.geometry.cap e) → (∀ v,P v ≤ 2^W) →
      ∀ (xs : List Nat) (i : Nat),
        work (sourceInput (publicControl D B r q T depth L) d.geometry d.rows,xs,i) ≤
          K*(W+1)^5*(k+l+1) := by
  obtain ⟨C,d₀,hseedLive⟩ := LocalSeedWords.seed_state_live
  obtain ⟨C',hprice⟩ := LocalReplayData.round_priced
  let κ := Layout.width (A := LocalGuardRound.Input)
  let J := C+12*d₀+3+Nat.clog 2 κ
  refine ⟨nodeUnit C' J,?_⟩
  intro n m a k l L B r q D T depth W G A pack d P c cuts hrep hm ha hk hl hL hD hDb hT hd hW hc hnonneg htop xs i
  let H := hierarchyWidthPolynomial B r q
  let ctl := publicControl D B r q T depth L
  let Q := LocalFairWords.publicUnit H
  let b := roundBits C d₀ κ W
  let M := 2^(stateBits C d₀ W)
  let I : LocalNodeWords.Input := (sourceInput ctl d.geometry d.rows,xs,i)
  have hTW : T ≤ W := by
    have h₁ : roundBound B r ≤ beforeFairBits B r q := by unfold beforeFairBits; omega
    have h₂ : beforeFairBits B r q ≤ publicNodeBits B r q := by unfold publicNodeBits fairInputBits; omega
    exact hT.trans (h₁.trans (h₂.trans ((node_le_hierarchy B r q).trans hW)))
  obtain ⟨u,p,hcu,hvalid,hprep,hseed⟩ := prepare_data d D B r q T depth L hD hDb hk hl hT hd hL hc hnonneg
  let z := publicData d.geometry.graph D B r q T depth L u d.geometry.labels
      (fun v=>decide (v.val < a)) (sharedData d) p
  let cst := rationalConstants T depth L
  let game := (hierarchyProviders B r cst.ε cst.roundQ cst.repairQ d).1
  have hFairRep := hf hrep u p hD hDb hk hl hT hd hL
  have hFair : z.FairPriced Q := by
    intro mode y hframe
    exact public_frame_price hrep u p hD hDb hk hl hT hd hL mode y hframe
  have hround := hprice z b Q hvalid hFair
  have hrepair := z.repair_priced hvalid hFair
  have hinput : LocalNodeWords.prepared I=
      (((z.static,LocalSeedWords.sourceHistory (m₀:=l) z.ctl z.prepared,
        LocalSeedWords.sourceFlags z.G z.ctl z.u z.P z.on,1),z.total,z.ctl),xs,i) :=
    Prod.ext hseed rfl
  have hsetup := public_setup_price hrep hk hl hL hW ctl
  have hu (e : Fin l) : d.geometry.cap e=numValue D (u e) := (congrFun hcu e).symm
  have hcu' : ∀ e,GridBound D (2^q) (numValue D (u e)) := fun e => hu e ▸ hc e
  have hseedPrice := public_seed_price (B := B) (r := r) (depth := depth) (L := L)
    d.geometry.graph u d.geometry.labels (fun v=>decide (v.val < a)) (sharedData d) hD hDb hk hl hT hW hcu'
  have hseedPrice' : LocalSeedWords.work (LocalSetupWords.output I.1) ≤ 4000*(W+1)*(k+l+1) := by
    change LocalSeedWords.work (LocalSetupWords.output (sourceInput ctl d.geometry d.rows)) ≤ _
    rw [seed_input_eq (B := B) (r := r) (q := q) (D := D) (T := T) (depth := depth) (L := L) u hD hu]
    exact hseedPrice
  have hmetric := public_setup_metric hrep hm ha hk hl hL hD hDb hT hd hW hc htop
  have hsize₀ := hseedLive I.1 (10*(W+1)) hmetric
  have hsize : SizeOK M (LocalSeedWords.output (LocalSetupWords.output I.1)).1 :=
    hsize₀.widen (Nat.pow_le_pow_right (by decide) (state_seed_bits C d₀ W))
  have hM : 1<M := state_cap_pos C d₀ W
  have hrmetric : κ*(M+T) ≤ 2^b := round_metric_bits C d₀ κ W T hTW
  have hcost := z.node_price hvalid game hFairRep.1 hround hrepair I xs i hinput hsetup hseedPrice' hM hsize hrmetric
  have hfee := node_fee_le (C := C') (J := J) hW hTW
  change LocalNodeWords.work I ≤ _
  exact hcost.trans (Nat.mul_le_mul_right (k+l+1) hfee)

end BlockFlow.Impl.CMGGame.LocalNodeWords
