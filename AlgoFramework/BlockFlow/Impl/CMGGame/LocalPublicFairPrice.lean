import BlockFlow.Impl.CMGGame.LocalPriceFrames
import BlockFlow.Impl.CMGGame.LocalPackedShared
import BlockFlow.Impl.CMGGame.LocalPublicFairPriceCore

/-! The exact selected and repair capacity frames meet the checked
sparse fair price at the same public width for either quality. -/
namespace BlockFlow.Impl.CMGGame.LocalReplayData

open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.IncidentPack BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.PackedGraph BlockFlow.Impl.Level BlockFlow.Impl.Fair
open BlockFlow.Impl.Fair.PairWords LocalSetupWords

variable {n m a k l L B r q D T depth : Nat} {G : Digraph n m} {A : Finset (Fin n)}
    {pack : IncidentPack G A k l} {d : PackedGraph.Data ℚ n m a k l}
    {P : Fin n → Nat} {c : Fin m → ℚ} {cuts : List (Finset (Fin n))}

attribute [local irreducible] rationalConstants cmgGrid hierarchyWidthPolynomial fairInputBits beforeFairBits
  publicNodeBits publicCounts roundBound depthBound ScheduleFormula.fairWidth Trace.fairMassBits

private theorem controls_tuple (D T H F C N k K M W n mode : Nat) (cst : Constants ℚ) :
    fairControls ((D,T,H,F,C,ConstantsWords.encode cst,N,k,K,M,W) : Control) n mode =
      ((n+1,n+2,encode cst.ε,encode (if mode=0 then cst.roundQ else cst.repairQ),N),M,W,k,K) := by
  unfold fairControls
  simp only [LocalSetupWords.ε,qRound,qRepair,LocalSetupWords.N,fairMass,fairGuard,
    LocalSetupWords.k,LocalSetupWords.K,ConstantsWords.encode]
  split <;> rfl

set_option maxHeartbeats 200000 in
-- Sketch: Both capacity modes share the same uniform numerical
-- envelope and represented sparse row tables. Only the quality
-- selector changes, and both public choices obey the bound.
theorem public_frame_price (hrep : PackedGraph.Rep pack d P c cuts L) (u : Fin l → Nat) (p : Prepared ℚ k)
    (hD : 0<D) (hDb : D≤2^q) (hk : k≤B) (hl : l≤B) (hT : T≤roundBound B r)
    (hd : depth≤depthBound B r) (hL : L≤levelCountBound B) (mode : Nat)
    (y : LocalFairWords.Input)
    (hf : (publicData d.geometry.graph D B r q T depth L u d.geometry.labels
      (fun v=>decide (v.val<a)) (sharedData d) p).FairFrame mode y) :
    LocalFairWords.work y≤LocalFairWords.publicUnit (hierarchyWidthPolynomial B r q)*(k+l+1) := by
  let cst := rationalConstants T depth L
  let z := publicData d.geometry.graph D B r q T depth L u d.geometry.labels
      (fun v=>decide (v.val<a)) (sharedData d) p
  let qual := if mode=0 then cst.roundQ else cst.repairQ
  let w := fairInputBits B r q
  let W := ScheduleFormula.fairWidth w (fairOverlap B) (publicCounts B r)
  have hb := publicConstants_bound (B := B) (r := r) (q := q) hT hd hL
  have hquality : RatWidth (beforeFairBits B r q) qual := by
    unfold qual
    split
    · exact hb.roundQ
    · exact hb.repairQ
  have hcol : ∃ caps : Fin (l+(k+(k+k))) → ℚ,
      (NaturalCapsWords.output y.1).2.map (CMGPrep.NaturalDegree.numValue (auxGrid D cst.φ cst.ε))=List.ofFn caps ∧
      ∀ e, AuxBound D (2^q) (CMGPrep.degreeMass l (2^q)) (beforeFairBits B r q) cst.φ cst.ε (caps e) := hf.column
  obtain ⟨caps,hrows,hcap⟩ := hcol
  have hs : y.2.1=(ArcRowsWords.sourceInput (packedAuxPlan d).value,
    (ProgressWords.raw (storedGraph (packedAuxPlan d).value) (packedRowData d)
      (CorrectionWords.Data.mask (k+3))).2) := hf.shared
  have hp : y.2.2=((k+1,k+2,encode cst.ε,encode qual,(publicCounts B r).outer),
      2^(Trace.fairMassBits w (publicCounts B r)),2^W,(publicCounts B r).residual,(publicCounts B r).correction) := by
    have hr : y.2.2=fairControls z.ctl k mode := hf.controls
    have he := controls_tuple D T depth (cmgGrid B r T) (2^hierarchyWidthPolynomial B r q)
      (publicCounts B r).outer (publicCounts B r).residual (publicCounts B r).correction
      (2^(Trace.fairMassBits w (publicCounts B r))) (2^W) k mode cst
    exact hr.trans he
  have hg : NaturalCapsWords.grid y.1=auxGrid D cst.φ cst.ε := hf.grid
  exact LocalFairWords.public_price_core (B := B) (r := r) (q := q) (D := D) (T := T)
    hrep hD hDb hk hl hT hL cst.φ cst.ε qual hb.phi hb.eps hquality caps hcap y
    hf.vertices hf.edges hg hrows hs hp

end BlockFlow.Impl.CMGGame.LocalReplayData
