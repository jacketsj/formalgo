import BlockFlow.Impl.CMGGame.LocalSelectWork
import BlockFlow.Impl.CMGGame.LocalMarkExact
import BlockFlow.Impl.Projection.HistoryReplayExact
import BlockFlow.Impl.Projection.RationalHistoryBound
import BlockFlow.Impl.CMGSelector.SelectWordBounds

/-! # Exact source observation of the local selector

The flat history replay and selected-list cursor give the same
ordered rational cut as the reference rounded replay. Its right
mask is the Boolean membership in local vertex order. -/

namespace BlockFlow.Impl.CMGGame.LocalSelectWords
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx
open BlockFlow.Impl.Projection BlockFlow.Impl.CMGSelector
open CMGPrep.NaturalDegree LocalFlagsWords
variable {n D E F L M R k : Nat}

-- Sketch: The history degree column has exactly n entries, so
-- an indexed copy observes its canonical encoding.
theorem copy_eq {p : HistoryReplay.Env} {d : Fin n → ℚ} {hs : List (List (Edge ℚ n))}
    (h : HistoryWords.Rep p d hs) : HistoryReplay.degreeCopy p=List.ofFn (encode ∘ d) := by
  apply List.ext_getElem
  · simp [HistoryReplay.degreeCopy,h.vertices]
  · intro i hi hj
    have hi' : i<n := by simpa using hj
    simp [HistoryReplay.degreeCopy,h.degree,h.vertices,Coordinates.read,hi']

-- Sketch: Increasing a public guard preserves every checked source
-- operand in the moment, energy, and threshold prefixes.
theorem fits_mono {C C' : Nat} {d p : Fin n → ℚ} {is : List (Fin n)} (h : SelectWords.Fits C d p is) (hC : C ≤ C') : SelectWords.Fits C' d p is := by
  have hw {q : Words} (h : Guard.within C q) : Guard.within C' q := by
    unfold Guard.within Guard.cap at *
    exact ⟨h.1.trans (max_le_max le_rfl hC),h.2.trans (max_le_max le_rfl hC)⟩
  refine ⟨⟨fun v hv => hw (h.prefixFit.weight v hv),fun v hv => hw (h.prefixFit.projection v hv),fun v hv => hw (h.prefixFit.product v hv),
    fun i hi => ⟨hw (h.prefixFit.momentPrefix i hi).1,hw (h.prefixFit.momentPrefix i hi).2⟩,hw h.prefixFit.mean,
    fun v hv => hw (h.prefixFit.centered v hv),fun v hv => hw (h.prefixFit.square v hv),fun v hv => hw (h.prefixFit.weighted v hv),
    fun i hi => ⟨hw (h.prefixFit.energyPrefix i hi).1,hw (h.prefixFit.energyPrefix i hi).2⟩⟩,
    hw h.two,hw h.nine,hw h.nineQuarter,hw h.halfEnergy,hw h.halfMass,hw h.denominator,hw h.rad,hw h.threshold,fun i hi => hw (h.nearPrefix i hi)⟩

-- Sketch: Replay supplies the exact normalized projection, and
-- active compaction supplies the source ordered vertex list. The
-- checked selector's right cursor then paints its membership.
theorem select_exact {p : HistoryReplay.Env} {d : Fin n → ℚ} {hs : List (List (Edge ℚ n))}
    (h : HistoryWords.Rep p d hs) (actual : Fin n → Nat) (on r σ : Fin n → Bool)
    (w C : Nat) (hC : 2^(selectorBits k) ≤ C) (hc : HistoryReplay.cap p=2^w) (hg : HistoryReplay.grid p=F)
    (hd : ∀ v, GridBound D L (d v)) (he : ∀ es∈hs,∀ e∈es,GridBound E M e.amount)
    (hl : ∀ es∈hs,es.length≤R) (hD : 0<D) (hE : 0<E) (hF : 0<F)
    (hw : ReplayWords.guardWidth D E F L M R ((replayGrowth D L M R)^hs.length)≤w)
    (hDb : D≤2^k) (hFb : F≤2^k) (hLb : L≤2^k) (hn : n≤2^k)
    (hZ : historyMass D L M R hs.length≤2^k) :
    let a (v : Fin n) := on v && !r v && decide (0<numValue D (actual v))
    let is := (List.finRange n).filter a
    let x : Input := (p,LocalFlagsWords.source actual on r,boolWords σ,C)
    ∃ q cut, evalRat (normalizedReplayM (fun z => pure (gridFloorRat F z)) d hs σ)=some q ∧
      evalRat (select d q is)=some cut ∧
      output x=(p,x.2.1,boolWords a,boolWords (fun v => decide (v∈cut.right)),1) := by
  intro a is x
  obtain ⟨q,hq,hphys⟩ := HistoryWords.output_exact h σ w hc hg hd he hl hD hE hF hw
  have hqbound := (normalizedReplay_bound (T := hs.length) d hs σ hd he hl le_rfl hD hE hF).2 q hq
  have his : is.length≤n := by unfold is; exact (List.length_filter_le ..).trans_eq List.length_finRange
  obtain ⟨cut,hcut,hselected⟩ := SelectWords.eval_exact _ d q is (fits_mono (SelectWords.fits_grid d q is hd hqbound hD hF hDb hFb hLb hZ his hn) hC)
  let z := replayStage (firstStage x)
  have ha := active_lists D hD actual on r
  change (active x.2.1).2.1=boolWords a ∧ (active x.2.1).2.2=is.map Fin.val at ha
  have hz : z=((p,(1,List.ofFn (encode ∘ q))),(x.2.1,boolWords a,is.map Fin.val),C) := by
    unfold z replayStage firstStage
    change ((p,HistoryReplay.output (p,boolWords σ)),active x.2.1,C)=_
    rw [show boolWords σ=List.ofFn (fun v => if σ v then 1 else 0) from rfl,hphys]
    have hactive : active x.2.1=(x.2.1,boolWords a,is.map Fin.val) := Prod.ext rfl (Prod.ext ha.1 ha.2)
    rw [hactive]
  have hs : selectPrepare (z,degreeCopy z)=(MomentWords.source C d q is,p,x.2.1,boolWords a,1) := by
    rw [hz]
    change ((C,(HistoryReplay.degreeCopy p,List.ofFn (encode ∘ q)),(is.map Fin.val).length,is.map Fin.val),p,x.2.1,boolWords a,1)=_
    rw [copy_eq h,List.length_map]
    rfl
  let y := SelectWords.output (MomentWords.source C d q is)
  have hy : y.2.1=1 ∧ SelectWords.selected y.2.2.1=cut.left.map Fin.val ∧ SelectWords.selected y.2.2.2=cut.right.map Fin.val := hselected
  have hm := marks_list (n,y.2.2.2.1,y.2.2.2.2) rfl (SelectWords.shape _).2 cut.right hy.2.2
  refine ⟨q,cut,hq,hcut,?_⟩
  change markStage (selectStage (z,degreeCopy z))=_
  unfold selectStage
  rw [hs]
  change (p,x.2.1,boolWords a,marks (n,y.2.2.2.1,y.2.2.2.2),min 1 y.2.1)=_
  rw [hm,hy.1]; rfl

end BlockFlow.Impl.CMGGame.LocalSelectWords
