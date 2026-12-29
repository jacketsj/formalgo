import BlockFlow.Impl.CMGGame.LocalReplayData
import BlockFlow.Impl.CMGGame.LocalGuardLive
import BlockFlow.Impl.CMGGame.LocalCommitExact

/-! The scalar source round observes the same local selector,
capacity column, fair-pair answer and matching as the physical
guarded transition. The only provider-specific premise is the
common-grid fair service contract, shared by game and repair. -/

namespace BlockFlow.Impl.CMGGame.LocalReplayData
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx
open BlockFlow.Impl.CMGPrep NaturalDegree BlockFlow.Impl.Projection
open BlockFlow.Impl.Fair.PairWords BlockFlow.Impl.Fair
open BlockFlow.Impl.Shortcut.StoreWords
open LocalSetupWords LocalRoundWords

variable {n₀ m₀ : Nat} (d : LocalReplayData n₀ m₀)

def FairReplay (call : FairCall ℚ n₀ m₀) (mode : Nat) : Prop :=
  ∀ (z : NaturalCapsWords.Input) (caps : Fin (m₀+(n₀+(n₀+n₀))) → ℚ),
    NaturalCapsWords.grid z=auxGrid (LocalSetupWords.D d.ctl) d.φ d.ε →
    (NaturalCapsWords.output z).2.map (numValue (auxGrid (LocalSetupWords.D d.ctl) d.φ d.ε))=List.ofFn caps →
    (∀ e, AuxBound d.width.capGrid d.width.capMass (d.width.weights m₀) d.width.parameterBits d.φ d.ε (caps e)) →
    let x : LocalFairWords.Input := (z,d.sh,fairControls d.ctl n₀ mode)
    ∃ f, evalRat (call caps)=some f ∧ (match f with
        | none => (LocalFairWords.output x).2.1.1=0
        | some z => (LocalFairWords.output x).2.1=(1,SweepWords.marks z.cut,List.ofFn (encode ∘ z.f))) ∧
      (LocalFairWords.output x).2.2=d.width.fair.grid ∧
      ∀ out, f=some out → ∀ e, GridBound d.width.fair.grid d.width.fair.mass (out.f e)

/-- The success/failure observation of one complete physical round. -/
def Result (r : Option (CMGGame.State ℚ n₀ m₀)) (x : LocalRoundWords.State) : Prop :=
  match r with
  | none => status x≠1
  | some s => d.Rep s x

set_option maxHeartbeats 2000000 in
-- Sketch: The selected lists are exact. Materialize the natural
-- auxiliary column and query the common fair provider on that same
-- source array. The retained physical frame fixes the matching input.
theorem round_replay (h : d.Valid) (call : FairCall ℚ n₀ m₀) (hf : d.FairReplay call 0)
    {s : CMGGame.State ℚ n₀ m₀} {x : LocalRoundWords.State} (hx : d.Rep s x)
    (σ : Fin n₀ → Bool) (hc : s.count<T d.ctl) :
    ∃ r, evalRat (roundedRoundM d.G d.c d.on d.φ d.ε
      (fun z=>pure (gridFloorRat (F d.ctl) z)) d.prepared call s σ)=some r ∧
      d.Result r (LocalGuardRound.output (x,LocalFlagsWords.boolWords σ)) := by
  let I : LocalRoundWords.Input := (x,LocalFlagsWords.boolWords σ)
  let a := activeBit d.prepared d.on s.removedBit
  let z := LocalRoundWords.selectStage I
  have hD : 0<d.width.capGrid := by rw [h.capGrid]; exact h.grid_pos
  have hF : 0<d.width.projectionGrid := by rw [h.floor]; exact h.floor_pos
  have hct : s.count≤d.width.rounds := by rw [h.rounds]; omega
  have hactual : ∀ v, d.prepared.weights.actual v=numValue d.width.capGrid (d.actual v) := by rw [h.capGrid]; exact h.actual_eq
  obtain ⟨cut,hcut,hselect⟩ := LocalSelectWords.select_source d.prepared s (hist x) d.width d.φ d.actual d.on σ d.bits
    hx.2.1.rows hx.2.1.cap hx.2.1.grid h.prep hactual h.positive hx.2.2.2.2 hct hD hF h.fair_pos h.select h.replay
  let b := listBits cut.right
  have hf₀ : flags x=LocalFlagsWords.source d.actual d.on s.removedBit := hx.2.2.1
  have hg₀ : selectorCap x=2^d.bits := by
    unfold selectorCap
    rw [hx.1]
    exact h.guard
  have hsel : z=((hist x,LocalFlagsWords.source d.actual d.on s.removedBit,LocalFlagsWords.boolWords a,LocalFlagsWords.boolWords b,1),d.static) := by
    have hreq₀ : (selectPrepare I).1=(hist x,LocalFlagsWords.source d.actual d.on s.removedBit,LocalFlagsWords.boolWords σ,2^d.bits) := by
      change (hist x,flags x,LocalFlagsWords.boolWords σ,selectorCap x)=_
      rw [hf₀,hg₀]
    change (LocalSelectWords.output (selectPrepare I).1,x.1)=_
    rw [hreq₀,hselect,hx.1]
  let req := NaturalCapsWords.roundInput d.G (LocalSetupWords.D d.ctl) d.u d.P d.on a b d.actual (LocalSetupWords.params d.ctl)
  have hreq : (fairPrepare z).1=(req,d.sh,fairControls d.ctl n₀ 0) := by
    rw [hsel]
    rfl
  obtain ⟨caps,hcaps,hgrid,hrows⟩ := NaturalCapsWords.round_source d.G (LocalSetupWords.D d.ctl) d.u d.P d.on a b d.actual d.ctl d.φ d.ε h.phi h.eps h.grid_pos h.phi_nonneg h.eps_nonneg
  have hc' : evalRat (roundCaps d.G d.c d.on a b d.φ d.ε d.prepared.weights.actual)=some caps := by
    rw [funext h.actual_eq]
    exact hcaps
  have hcBound := (roundCaps_bound d.G d.c d.on a b d.prepared.weights.actual h.caps h.prep.weights.actual h.phi_width h.eps_width hD).2 caps hc'
  obtain ⟨fair,he,hdecode,hfg,hfc⟩ := hf req caps hgrid hrows hcBound
  let J := LocalRoundWords.commitPrepare (LocalGuardRound.before I)
  have hJall : J=((LocalFairWords.output (req,d.sh,fairControls d.ctl n₀ 0),hist x,LocalFlagsWords.boolWords s.removedBit,2^d.bits,fairMass d.ctl*(LocalSetupWords.φ d.ctl).2),
      LocalFlagsWords.boolWords d.on,2^d.bits,fairMass d.ctl*(LocalSetupWords.φ d.ctl).2,2^d.bits,1) := by
    change commitPrepare (fairStage z)=_
    rw [hsel]
    change ((LocalFairWords.output (req,d.sh,fairControls d.ctl n₀ 0),hist x,LocalFlagsWords.boolWords s.removedBit,cap d.ctl,fairMass d.ctl*(LocalSetupWords.φ d.ctl).2),
      LocalFlagsWords.boolWords d.on,cap d.ctl,fairMass d.ctl*(LocalSetupWords.φ d.ctl).2,cap d.ctl,1)=_
    rw [h.guard]
  have hJ : J.1=(LocalFairWords.output (req,d.sh,fairControls d.ctl n₀ 0),hist x,LocalFlagsWords.boolWords s.removedBit,2^d.bits,fairMass d.ctl*(LocalSetupWords.φ d.ctl).2) := congrArg Prod.fst hJall
  have hJstatus : J.2.2.2.2.2=1 := congrArg (fun y : LocalCommitWords.Input × LocalRoundWords.CommitSaved => y.2.2.2.2.2) hJall
  have hfg' : LocalCommitWords.fairGrid J.1=d.width.fair.grid := by rw [hJ]; exact hfg
  have hsource : evalRat (roundedRoundM d.G d.c d.on d.φ d.ε (fun z=>pure (gridFloorRat (F d.ctl) z)) d.prepared call s σ)=
      evalRat (do
        match fair with
        | none => pure none
        | some f => let rec ← greedyMatchingM d.G d.φ f.f (f.blocked d.on) (survivingLeft a b (f.blocked d.on)) d.prepared.weights.actual
                    pure (rec.map (s.advance (f.blocked d.on)))) := by
    unfold roundedRoundM
    rw [evalRat_bind,← h.floor]
    change ((evalRat (roundedSelectM _ d.prepared s σ (activeList d.prepared d.on s.removedBit))).bind _)=_
    rw [hcut]
    simp only [Option.bind_some,evalRat_bind]
    change ((evalRat (roundCaps d.G d.c d.on a b d.φ d.ε d.prepared.weights.actual)).bind _)=_
    rw [hc']
    simp only [Option.bind_some]
    change ((evalRat (call caps)).bind _)=_
    rw [he]
    cases fair <;> rfl
  cases fair with
  | none =>
    refine ⟨none,hsource,?_⟩
    change status (LocalGuardRound.output I)≠1
    have hd : (LocalCommitWords.fair J.1).1=0 := by rw [hJ]; exact hdecode
    unfold LocalGuardRound.output LocalGuardRound.endStage
    change status (LocalRoundWords.finish (LocalGuardRound.commit J.1,J.2))≠1
    unfold LocalGuardRound.commit LocalGuardRound.guardedCommit LocalGuardRound.guardedFinish LocalGuardRound.guardPrepare
    change (if (if (LocalCommitWords.fair J.1).1=1 ∧ _ then 1 else 0)=1 ∧ _ then 1 else 0)≠1
    simp [hd]
  | some f =>
    have hgraph : LocalCommitWords.graph J.1=NaturalWeightsWords.source d.G (LocalSetupWords.D d.ctl) d.u d.P d.on := by
      rw [hJ,LocalFairWords.output_eq]; rfl
    have hflags : LocalCommitWords.flags J.1=LocalFlagsWords.source d.actual d.on s.removedBit := by
      rw [hJ,LocalFairWords.output_eq]; rfl
    have hfair : LocalCommitWords.fair J.1=(1,SweepWords.marks f.cut,List.ofFn (encode ∘ f.f)) := by rw [hJ]; exact hdecode
    have ha : NaturalCapsWords.active (LocalCommitWords.caps J.1)=LocalFlagsWords.boolWords a := by rw [hJ,LocalFairWords.output_eq]; rfl
    have hb : NaturalCapsWords.side (LocalCommitWords.caps J.1)=LocalFlagsWords.boolWords b := by rw [hJ,LocalFairWords.output_eq]; rfl
    have hp : LocalCommitWords.phi J.1=encode d.φ := by
      rw [hJ,LocalFairWords.output_eq]
      change (((LocalSetupWords.φ d.ctl).1.1,0),(LocalSetupWords.φ d.ctl).2)=_
      rw [h.phi]
      have hn := Rat.num_nonneg.mpr h.phi_nonneg
      simp [encode,MachineKit.Signed.domain_encode,MachineKit.Signed.neg,Int.toNat_of_nonpos (neg_nonpos.mpr hn)]
    have hfd : ∀ e, Denom (LocalCommitWords.fairGrid J.1) (f.f e) := by rw [hfg']; exact fun e => (hfc f rfl e).1
    have hraw : ∀ e, |RawFlowWordLink.rawFlow d.G d.φ f.f (f.blocked d.on) e|≤J.1.2.2.2.2 := by
      rw [hJ]
      change ∀ e, |RawFlowWordLink.rawFlow d.G d.φ f.f (f.blocked d.on) e|≤(fairMass d.ctl*(LocalSetupWords.φ d.ctl).2:Nat)
      rw [h.phi,← h.fair_mass,Nat.cast_mul]
      exact rawFlow_abs d.G d.φ f.f (f.blocked d.on) (h.phi_pos (by omega)) (fun e => (hfc f rfl e).2)
    have hbits : rawScaleBits d.width.parameterBits≤d.bits := (le_max_left _ _).trans ((le_max_left _ _).trans h.matching)
    have hscale : RawScaleWord.scale (RawScaleWord.output (J.1.2.2.2.1,encode d.φ))=(1,encode (rawScale d.φ)) := by
      rw [hJ]; exact scale_in_guard h.phi_width hbits
    obtain ⟨out,hm,hmachine,hremoved⟩ := LocalCommitWords.matching_exact d.G J.1 (LocalSetupWords.D d.ctl) d.u d.P d.actual d.on s.removedBit a b f d.φ
      (encode d.φ).1.1 d.φ.den hgraph hflags hfair ha hb hp (congrArg (fun q : Words => q.1.1) hp)
      (encode_nonneg d.φ h.phi_nonneg).symm d.φ.den_pos h.grid_pos (by rw [hfg']; exact h.fair_pos) hfd hraw hscale
    let next := s.advance (f.blocked d.on) out
    have hm' : evalRat (greedyMatchingM d.G d.φ f.f (f.blocked d.on) (survivingLeft a b (f.blocked d.on)) d.prepared.weights.actual)=some (some out) := by
      rw [funext h.actual_eq]; exact hm
    have hr : ∀ a∈out.records, GridBound (d.width.recordGrid d.φ) (d.width.recordMass m₀) a.amount :=
      (greedyMatchingM_bound d.G d.φ h.phi_width f.f (f.blocked d.on) (survivingLeft a b (f.blocked d.on))
        d.prepared.weights.actual (hfc f rfl) h.prep.weights.actual h.fair_pos hD).2 _ hm' _ rfl
    refine ⟨some next,?_,?_⟩
    · rw [hsource,evalRat_bind,hm']; rfl
    · change d.Rep next (LocalGuardRound.output I)
      have hwrec : gridWidth (d.width.recordGrid d.φ) (d.width.recordMass m₀)≤d.bits :=
        (le_max_right _ _).trans ((le_max_right _ _).trans h.matching)
      have hhist := hx.2.1.advance (f.blocked d.on) out (by rw [h.rounds]; exact hc) d.φ (d.width.recordGrid_pos _ hD h.fair_pos) hwrec h.vertices hr
      have fields := LocalGuardRound.fields I
      have hmrows : LocalGuardRound.committedRows I=(replyWords out).1 := congrArg Prod.fst hmachine
      refine ⟨fields.1.trans hx.1,?_,?_,?_,CMGGame.State.advance_bound hx.2.2.2.2 _ _ hr⟩
      · change HistoryRep d.prepared next d.width d.bits (hist (LocalGuardRound.output I))
        rw [fields.2.1,hmrows]; exact hhist
      · change flags (LocalGuardRound.output I)=_
        rw [fields.2.2]
        change (NaturalWeightsWords.n (LocalRoundWords.graph x),LocalFlagsWords.weight (flags x),LocalFlagsWords.parent (flags x),LocalGuardRound.committedMask I)=_
        rw [hf₀]
        unfold LocalRoundWords.graph
        rw [hx.1]
        change (n₀,List.ofFn d.actual,LocalFlagsWords.boolWords d.on,LocalGuardRound.committedMask I)=_
        rw [show next.removedBit=(fun v=>s.removedBit v || f.blocked d.on v) from LocalFlagsWords.advance_mask s _ out]
        unfold LocalFlagsWords.source
        rw [← hremoved]
        rfl
      · unfold LocalGuardRound.output LocalGuardRound.endStage
        change status (LocalRoundWords.finish (LocalGuardRound.commit J.1,J.2))=1
        unfold LocalGuardRound.commit LocalGuardRound.guardedCommit LocalGuardRound.guardedFinish LocalGuardRound.guardPrepare
        change (if (if (LocalCommitWords.fair J.1).1=1 ∧ (LocalCommitWords.matchingStage (LocalCommitWords.columns J.1)).1.2.1=1 then 1 else 0)=1 ∧ J.2.2.2.2.2=1 then 1 else 0)=1
        have hfstatus : (LocalCommitWords.fair J.1).1=1 := congrArg Prod.fst hfair
        have hmstatus : (LocalCommitWords.matchingStage (LocalCommitWords.columns J.1)).1.2.1=1 := congrArg (fun y : MatchingWords.Output => y.2.1) hmachine
        simp only [hfstatus,hmstatus,hJstatus, and_self,if_true]

end BlockFlow.Impl.CMGGame.LocalReplayData
