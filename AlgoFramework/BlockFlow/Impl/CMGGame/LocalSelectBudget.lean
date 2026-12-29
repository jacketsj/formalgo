import BlockFlow.Impl.CMGGame.LocalSelectExact
import BlockFlow.Impl.CMGGame.RationalRoundBound
import BlockFlow.Impl.CMGGame.LocalBalanceExact

/-! Use the uniform round envelope directly for any prefix of the
actual represented state. The replay and selector widths need only
the public bound on the number of committed rounds. -/

namespace BlockFlow.Impl.CMGGame.LocalSelectWords
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx
open BlockFlow.Impl.Projection BlockFlow.Impl.CMGSelector CMGPrep.NaturalDegree

variable {n m : Nat}

-- Sketch: Replay growth is monotone because the base is positive.
-- Bound each of the selector's five input quantities by its
-- individual ceiling logarithm included in the public width.
theorem select_source (p : Prepared ℚ n) (s : State ℚ n m) (h : HistoryReplay.Env)
    (w : GameWidth) (φ : ℚ) (actual : Fin n → Nat) (on σ : Fin n → Bool) (b : Nat)
    (hh : HistoryWords.Rep h p.weights.padded s.replayHistory)
    (hc : HistoryReplay.cap h=2^b) (hg : HistoryReplay.grid h=w.projectionGrid)
    (hp : p.Bound w.capGrid w.capMass m w.rounds)
    (ha : ∀ v, p.weights.actual v=numValue w.capGrid (actual v))
    (hpos : ∀ v, p.positive v=decide (0<p.weights.actual v))
    (hs : s.Bound (w.recordGrid φ) (w.recordMass m)) (hT : s.count≤w.rounds)
    (hD : 0<w.capGrid) (hF : 0<w.projectionGrid) (hfair : 0<w.fair.grid)
    (hb : w.selectBits n m φ≤b)
    (hw : ReplayWords.guardWidth w.capGrid (w.recordGrid φ) w.projectionGrid (w.weights m)
      (w.recordMass m) (m+2*n) ((replayGrowth w.capGrid (w.weights m) (w.recordMass m) (m+2*n))^w.rounds)≤b) :
    let x : Input := (h,LocalFlagsWords.source actual on s.removedBit,LocalFlagsWords.boolWords σ,2^b)
    ∃ cut, evalRat (roundedSelectM (fun z => pure (gridFloorRat w.projectionGrid z)) p s σ (activeList p on s.removedBit))=some cut ∧
      output x=(h,x.2.1,LocalFlagsWords.boolWords (activeBit p on s.removedBit),LocalFlagsWords.boolWords (listBits cut.right),1) := by
  let D := w.capGrid
  let F := w.projectionGrid
  let E := w.recordGrid φ
  let L := w.weights m
  let M := w.recordMass m
  let R := m+2*n
  let Z := historyMass D L M R w.rounds
  let k := selectInputBits D F L Z n
  have hcount : s.replayHistory.length ≤ w.rounds := s.replayHistory_length.trans_le hT
  have hZ : historyMass D L M R s.replayHistory.length≤Z := by
    unfold historyMass Z
    apply Nat.pow_le_pow_right
    · unfold replayGrowth; omega
    · exact hcount
  have hpower (u : Nat) (hu : Nat.clog 2 u≤k) : u≤2^k :=
    (Nat.le_pow_clog (by decide : 1<2) u).trans (Nat.pow_le_pow_right (by decide) hu)
  have hDb := hpower D (by unfold k selectInputBits; omega)
  have hFb := hpower F (by unfold k selectInputBits; omega)
  have hLb := hpower L (by unfold k selectInputBits; omega)
  have hnb := hpower n (by unfold k selectInputBits; omega)
  have hZb := hpower Z (by unfold k selectInputBits; omega)
  have hk : 2^selectorBits k≤2^b := by
    apply Nat.pow_le_pow_right (by decide)
    change historyWidth D E F L M R w.rounds+selectorBits k≤b at hb
    omega
  have hw' : ReplayWords.guardWidth D E F L M R ((replayGrowth D L M R)^s.replayHistory.length)≤b :=
    (HistoryWords.width_mono (D := D) (E := E) (F := F) (L := L) (M := M) (R := R) hZ).trans hw
  obtain ⟨q,cut,hq,hcut,hout⟩ := select_exact (k := k) hh actual on s.removedBit σ b (2^b) hk hc hg
    hp.weights.padded hs.replay s.replayHistory_bounded hD (w.recordGrid_pos φ hD hfair) hF hw' hDb hFb hLb hnb (hZ.trans hZb)
  have hactive := LocalFlagsWords.active_source p D actual on s.removedBit ha hpos
  have hright : (fun v => decide (v∈cut.right))=listBits cut.right := by
    funext v
    simp [listBits_eq]
  intro x
  refine ⟨cut,?_,?_⟩
  · unfold roundedSelectM activeList
    rw [hactive,evalRat_bind,hq]
    exact hcut
  · rw [hactive,← hright]
    exact hout

end BlockFlow.Impl.CMGGame.LocalSelectWords
