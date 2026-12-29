import BlockFlow.Impl.CMGGame.LocalPriceFrames
import BlockFlow.Impl.CMGGame.LocalMatchingPrice
import BlockFlow.Impl.CMGGame.LocalSelectPrice

/-! Uniform sparse prices for one represented game visit and
the final repair. The fee of a fair invocation is separated from
the local replay, selector, matching and boundary traversals. -/
namespace BlockFlow.Impl.CMGGame.LocalReplayData
open Engine Engine.RationalWords BlockFlow.Spec Formalgo.Lib.IR
open BlockFlow.Impl.CMGPrep BlockFlow.Impl.Repair BlockFlow.Impl.CMGSelector
open LocalSetupWords LocalRoundWords

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000

variable {n₀ m₀ : Nat} (d : LocalReplayData n₀ m₀)

def FairPriced (A : Nat) : Prop :=
  ∀ mode x, d.FairFrame mode x → LocalFairWords.work x≤A*(n₀+m₀+1)

def RoundPriced (b A : Nat) : Prop :=
  ∀ (s : CMGGame.State ℚ n₀ m₀) (x : LocalRoundWords.State) (σ : Fin n₀ → Bool),
    d.Rep s x → s.count≤T d.ctl → inputMetric (x,LocalFlagsWords.boolWords σ)≤2^b →
    LocalGuardRound.work (x,LocalFlagsWords.boolWords σ)≤A*(n₀+m₀+1)

def RepairPriced (A : Nat) : Prop :=
  ∀ (s : CMGGame.State ℚ n₀ m₀) (x : LocalRoundWords.State),
    d.Rep s x → LocalRepairWords.work (x,d.ctl)≤A*(n₀+m₀+1)

-- Sketch: The projection grid's logarithm is one of the input
-- widths included in the selector's public guarded width.
theorem floor_cap (h : d.Valid) : d.width.projectionGrid≤2^d.bits := by
  have hs := h.select
  unfold GameWidth.selectBits roundSelectBits selectorBits selectInputBits at hs
  exact (Nat.le_pow_clog (by decide : 1<2) _).trans (Nat.pow_le_pow_right (by decide) (by omega))

-- Sketch: The represented header has the exact local dimensions
-- and executed count. Combine sparse selector and matching bounds
-- with the price of the actual represented fair request.
theorem round_priced :
    ∃ C : Nat, ∀ {n₀ m₀ : Nat} (d : LocalReplayData n₀ m₀) (b A : Nat), d.Valid → d.FairPriced A →
      d.RoundPriced b (A+LocalSelectWords.unitPrice d.bits (T d.ctl)+C*(b+1)^2+55) := by
  obtain ⟨C,hcommit⟩ := LocalGuardRound.commit_sparse
  refine ⟨C,?_⟩
  intro n₀ m₀ d b A h hfair s x σ hx ht hmet
  let I : LocalGuardRound.Input := (x,LocalFlagsWords.boolWords σ)
  have hn : LocalFlagsWords.n (flags x)=n₀ := congrArg LocalFlagsWords.n hx.2.2.1
  have hv := hx.2.1.rows.vertices
  have hs : HistoryReplay.stride (hist x)=m₀+2*n₀ := hx.2.1.stride
  have hct : HistoryReplay.rounds (hist x)≤T d.ctl := (hx.2.1.rows.count.trans s.replayHistory_length).le.trans ht
  have hcap : selectorCap x=2^d.bits := by unfold selectorCap; rw [hx.1]; exact h.guard
  have hg : HistoryReplay.grid (hist x)≤2^d.bits := by change HistoryReplay.grid x.2.1≤_; rw [hx.2.1.grid]; exact d.floor_cap h
  have hselect := LocalSelectWords.price_sparse (selectPrepare I).1 n₀ m₀ d.bits (T d.ctl) hn hv hs hct hx.2.1.cap hcap hg
  have hf := hfair 0 _ (d.round_fair_frame h hx σ ht)
  change LocalFairWords.work (fairPrepare (selectStage I)).1≤A*(n₀+m₀+1) at hf
  have hc := hcommit I b hmet
  have hdims : NaturalWeightsWords.n (LocalRoundWords.graph x)=n₀ ∧ NaturalWeightsWords.m (LocalRoundWords.graph x)=m₀ := by unfold LocalRoundWords.graph; rw [hx.1]; exact ⟨rfl,rfl⟩
  change LocalGuardRound.commitWork (commitPrepare (LocalGuardRound.before I)).1≤
    (C*(b+1)^2+40)*(NaturalWeightsWords.n (LocalRoundWords.graph x)+NaturalWeightsWords.m (LocalRoundWords.graph x)+1)+5*HistoryReplay.stride (hist x) at hc
  rw [hdims.1,hdims.2,hs] at hc
  change LocalGuardRound.work I≤_
  unfold LocalGuardRound.work
  simp only [Nat.add_mul] at ⊢
  rw [Nat.add_mul] at hc
  omega

-- Sketch: The original graph boundary traversal and mask
-- construction both use the same represented local dimensions.
theorem repair_priced (h : d.Valid) {A : Nat} (hfair : d.FairPriced A) :
    d.RepairPriced (A+24) := by
  intro s x hx
  have hf := hfair 1 _ (d.repair_fair_frame h hx)
  have hdims : NaturalWeightsWords.n (LocalRoundWords.graph x)=n₀ ∧ NaturalWeightsWords.m (LocalRoundWords.graph x)=m₀ := by unfold LocalRoundWords.graph; rw [hx.1]; exact ⟨rfl,rfl⟩
  unfold LocalRepairWords.work NaturalOuterWords.work
  change 5*NaturalWeightsWords.m (LocalRoundWords.graph x)+4*NaturalWeightsWords.n (LocalRoundWords.graph x)+17+
    LocalFairWords.work (LocalRepairWords.fairPrepare (LocalRepairWords.outerStage (x,d.ctl)))+
    3*NaturalWeightsWords.n (LocalRoundWords.graph x)+7≤_
  rw [hdims.1,hdims.2,Nat.add_mul]
  omega

end BlockFlow.Impl.CMGGame.LocalReplayData
