import BlockFlow.Impl.CMGGame.LocalGraphReplay
import BlockFlow.Impl.CMGGame.LocalFairExact
import BlockFlow.Impl.Level.WordFairBounds

/-! Instantiate the local source fair boundary with the actual
compact hierarchy provider. Both qualities use the same checked
capacity envelope and auxiliary row representation. -/

namespace BlockFlow.Impl.CMGGame.LocalNodeWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.IncidentPack BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.PackedGraph BlockFlow.Impl.Level BlockFlow.Impl.Fair
open BlockFlow.Impl.Fair.PairWords
open LocalSetupWords LocalReplayData BlockFlow.Gen.BinaryRounding
open BlockFlow.Impl.CMGPrep NaturalDegree

variable {n m a k l L B r q D T depth : Nat} {G : Digraph n m} {A : Finset (Fin n)}
    {pack : IncidentPack G A k l} {x : PackedGraph.Data ℚ n m a k l}
    {P : Fin n → Nat} {c : Fin m → ℚ} {cuts : List (Finset (Fin n))}

attribute [local irreducible] rationalConstants cmgGrid hierarchyWidthPolynomial fairInputBits beforeFairBits
  publicNodeBits publicCounts roundBound depthBound ScheduleFormula.fairWidth Trace.fairMassBits

-- Sketch: Project the fixed tuple at symbolic fields before substituting
-- the public powers.
private theorem controls_tuple (D T H F C N k K M W n mode : Nat) (cst : Constants ℚ) :
    fairControls ((D,T,H,F,C,ConstantsWords.encode cst,N,k,K,M,W) : Control) n mode =
      ((n+1,n+2,encode cst.ε,encode (if mode=0 then cst.roundQ else cst.repairQ),N),M,W,k,K) := by
  unfold fairControls
  simp only [LocalSetupWords.ε,qRound,qRepair,LocalSetupWords.N,fairMass,fairGuard,
    LocalSetupWords.k,LocalSetupWords.K,ConstantsWords.encode]
  split <;> rfl

-- Sketch: The rational cell's dyadic magnitude bound is a
-- natural mass bound under the same deterministic common grid.
private theorem cell_bound {D w : Nat} {x : ℚ} (h : GridValue D w x) :
    GridBound D (2^w) x := ⟨h.grid,by exact_mod_cast h.mag⟩

set_option maxHeartbeats 1000000 in
-- Sketch: Use the actual packed row representation to obtain the
-- physical fair schedule. Its returned deterministic denominator
-- and numeric cell bounds are precisely the game width fields.
theorem public_fair_mode (hrep : Rep pack x P c cuts L) (u : Fin l → Nat) (p : CMGGame.Prepared ℚ k)
    (hD : 0<D) (hDb : D≤2^q) (hk : k≤B) (hl : l≤B) (hT : T≤roundBound B r)
    (hd : depth≤depthBound B r) (hL : L≤levelCountBound B)
    (mode : Nat) :
    let cst := rationalConstants T depth L
    let z := publicData x.geometry.graph D B r q T depth L u x.geometry.labels
      (fun v=>decide (v.val<a)) (sharedData x) p
    z.FairReplay (hierarchyFairCall (packedAuxPlan x).value (packedRowData x) B r cst.ε
      (if mode=0 then cst.roundQ else cst.repairQ)) mode := by
  intro cst z
  let qual := if mode=0 then cst.roundQ else cst.repairQ
  let g := (packedAuxPlan x).value
  let rows := packedRowData x
  let w := fairInputBits B r q
  let W := ScheduleFormula.fairWidth w (fairOverlap B) (publicCounts B r)
  have hb := publicConstants_bound (B := B) (r := r) (q := q) hT hd hL
  have hquality : RatWidth (beforeFairBits B r q) qual := by unfold qual; split; exact hb.roundQ; exact hb.repairQ
  intro req caps hgrid hrows hcap y
  change (∀ e, AuxBound D (2^q) (degreeMass l (2^q)) (beforeFairBits B r q) cst.φ cst.ε (caps e)) at hcap
  have hbound := packed_fair_bounds (B := B) (r := r) (q := q) (D := D) (M := 2^q) (T := T)
    (φ := cst.φ) (ε := cst.ε) (quality := qual) hrep hk hl hL hD hDb le_rfl hT hb.phi hb.eps hquality caps hcap
  have hs : y.2.1=(ArcRowsWords.sourceInput g,(ProgressWords.raw (storedGraph g) rows (CorrectionWords.Data.mask (k+3))).2) := rfl
  have hp : y.2.2=((k+1,k+2,encode cst.ε,encode qual,(publicCounts B r).outer),
      2^(Trace.fairMassBits w (publicCounts B r)),2^W,(publicCounts B r).residual,(publicCounts B r).correction) := by
    have he := controls_tuple D T depth (cmgGrid B r T) (2^hierarchyWidthPolynomial B r q)
      (publicCounts B r).outer (publicCounts B r).residual (publicCounts B r).correction
      (2^(Trace.fairMassBits w (publicCounts B r))) (2^W) k mode cst
    exact he
  obtain ⟨f,hf,hdecode,hden,hcell⟩ := LocalFairWords.callback_exact (B := B) (a := r) y g rows caps cst.ε qual hbound hgrid hrows hs hp
  refine ⟨f,hf,hdecode,hden,?_⟩
  intro out hout e
  have hh := hcell out hout e
  have hc := cell_bound hh
  rw [hden] at hc
  exact hc

-- Sketch: Specialize the two public quality choices separately.
theorem packed_fair_replay : PackedFairReplay := by
  intro n m a k l L B r q D T depth G A pack x P c cuts hrep u p hD hDb hk hl hT hd hL
  exact ⟨public_fair_mode hrep u p hD hDb hk hl hT hd hL 0,
    public_fair_mode hrep u p hD hDb hk hl hT hd hL 1⟩

theorem concrete_replay : BlockFlow.Impl.Hierarchy.GraphMachine.CompactReplay output := compact_replay packed_fair_replay

end BlockFlow.Impl.CMGGame.LocalNodeWords
