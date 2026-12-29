import BlockFlow.Impl.Hierarchy.ControlBounds

/-! All preamble scalar charges are logarithmic in the explicit
global magnitude cap and the public graph size. This uses the
actual subprogram meters, including all capped power loops. -/
namespace BlockFlow.Impl.Hierarchy.ControlWords

open Engine Engine.Library MachineKit.Control Formalgo Formalgo.Lib.IR
open BlockFlow.Approx.Level BlockFlow.Impl.Level

set_option maxHeartbeats 2000000 in
-- Compose the metered subcall bounds without unfolding their code.
theorem source_total_le {n m B r ell S W q : Nat}
    (h : Adequate (n,m,B,r,ell,S,2^W)) (hS : S ≤ 2^q) :
    total work (n,m,B,r,ell,S,2^W) ≤
      14*W+2*q+56*logCount B+42*Nat.clog 2 (r+8)+2*roundBound B r+668 := by
  have hsteps := StepsWords.source_total_le h.vertices h.edges
  have hcount := CountsWords.source_total_le (r:=r) (W:=W) h.vertices h.edges
  have hround := (publicCounts_le B r n m h.vertices h.edges).1
  have hc := count_source h
  have hT : (count (n,m,B,r,ell,S,2^W)).1 ≤ roundBound B r := by
    rw [hc]
    exact hround
  let T := (count (n,m,B,r,ell,S,2^W)).1
  change T ≤ roundBound B r at hT
  have hgrid := GridWords.source_total_le B r T W
  have henv := EnvelopeWords.source_total_le B r (inputBits (n,m,B,r,ell,S,2^W))
  have hpow := EnvelopeCaps.source_total (EnvelopeWords.output (envInput (n,m,B,r,ell,S,2^W))) W
  have hlog := Nat.log_mono_right (b:=2) hS
  rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two,Nat.log2_two_pow] at hlog
  have hr := (Nat.log_le_clog 2 (r+1)).trans
    (Nat.clog_mono_right 2 (show r+1 ≤ r+8 by omega))
  rw [← Nat.log2_eq_log_two] at hr
  have ht := Nat.log2_le_self (T+1)
  change StepsWords.work (n,m,B)+3+1 ≤ 6*logCount B+13 at hsteps
  change CountsWords.work (n,m,B,r,2^W)+5+1 ≤ 2*W+2*(r+1).log2+8*logCount B+48 at hcount
  change GridWords.work (B,r,T,2^W)+4+1 ≤ _ at hgrid
  change EnvelopeWords.work (envInput (n,m,B,r,ell,S,2^W))+3+1 ≤ _ at henv
  change EnvelopeCaps.work (powersInput (n,m,B,r,ell,S,2^W))+16+1 = _ at hpow
  change 2*S.log2+StepsWords.work (n,m,B)+CountsWords.work (n,m,B,r,2^W)+
      GridWords.work (B,r,T,2^W)+EnvelopeWords.work (envInput (n,m,B,r,ell,S,2^W))+
      EnvelopeCaps.work (powersInput (n,m,B,r,ell,S,2^W))+2*(2^W:Nat).log2+30+7+1 ≤ _
  rw [Nat.log2_two_pow]
  omega

theorem source_metric_le {n m B r ell S W : Nat} (hn : n ≤ B) (hm : m ≤ B)
    (hB : B ≤ 2^W) (hr : r ≤ 2^W) (he : ell ≤ 2^W) (hS : S ≤ 2^W) :
    inputMetric ((n,m,B,r,ell,S,2^W) : Input) ≤ 2^(W+3) := by
  have hf : WordMetric.Fits (2^W) ((n,m,B,r,ell,S,2^W) : Input) :=
    WordMetric.prod (WordMetric.nat (hn.trans hB)) (WordMetric.prod (WordMetric.nat (hm.trans hB))
      (WordMetric.prod (WordMetric.nat hB) (WordMetric.prod (WordMetric.nat hr)
        (WordMetric.prod (WordMetric.nat he) (WordMetric.prod (WordMetric.nat hS)
          (WordMetric.nat le_rfl))))))
  apply WordMetric.metric_le
  · exact fun i hi => (hf i hi).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · change 7 ≤ _
    rw [pow_add]
    have : 1 ≤ (2:Nat)^W := Nat.one_le_two_pow
    omega

end BlockFlow.Impl.Hierarchy.ControlWords
