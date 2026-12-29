import BlockFlow.Impl.CMGGame.LocalMatchingMetric

/-! The round's exact guarded matching request has a quadratic
bit-price coefficient multiplying the original local graph span.
The fixed-depth verified prefix supplies its word envelope and
covers both successful and unsuccessful fair answers. -/
namespace BlockFlow.Impl.CMGGame.LocalGuardRound

open Engine Engine.Library Engine.RationalWords MachineKit.Control
open Formalgo.Lib.IR BlockFlow.Impl.CMGPrep LocalCommitWords

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 1000000

private def fee (C d b : Nat) :=
  10000*(b+1)^2+20*(b+1)*(36*(C+d*(b+2)+1)+80)+500*(b+1)

private def coefficient (C d S : Nat) :=
  10000*S^2+20*S*(36*(C+d*(S+1)+1)+80)+500*S

private theorem fee_le {C d b z S : Nat} (h : z+1≤S*(b+1)) :
    fee C d z ≤ coefficient C d S*(b+1)^2 := by
  have h₁ : C+d*(z+2)+1≤(C+d*(S+1)+1)*(b+1) := by
    have hh : z+2≤(S+1)*(b+1) := by
      rw [Nat.add_mul]; omega
    have hd := Nat.mul_le_mul_left d hh
    have hc : C≤C*(b+1) := Nat.le_mul_of_pos_right _ (by omega)
    have ho : 1≤b+1 := by omega
    calc
      _ ≤ C*(b+1)+d*((S+1)*(b+1))+(b+1) := by omega
      _ = _ := by ring
  have h₂ : 36*(C+d*(z+2)+1)+80≤(36*(C+d*(S+1)+1)+80)*(b+1) := by
    rw [Nat.add_mul,Nat.mul_assoc]
    have hh := Nat.mul_le_mul_left 36 h₁
    have hc := Nat.le_mul_of_pos_right 80 (Nat.succ_pos b)
    omega
  have h₃ : z+1≤S*(b+1)^2 := h.trans
    (Nat.mul_le_mul_left _ (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos b)))
  unfold fee coefficient
  calc
    _ ≤ 10000*(S*(b+1))^2+20*(S*(b+1))*((36*(C+d*(S+1)+1)+80)*(b+1))+500*(S*(b+1)^2) := by gcongr
    _ = _ := by ring

-- Sketch: Bound both stored dimension words by the request metric.
-- The binary logarithm of their sum costs at most two further bits.
private theorem request_logs (x : MatchingWords.Input) {b : Nat} (h : inputMetric x≤2^b) :
    ShortcutPipeline.logSpan (MatchingWords.dim x)≤b+3 ∧
      Nat.clog 2 (ShortcutPipeline.n (MatchingWords.dim x))≤b := by
  let p := MatchingWords.dim x
  have hn : ShortcutPipeline.n p≤2^b := by
    have hm := Growth.MetricPath.le (u := fun z : MatchingWords.Input => z.2.1.2.2.1) x
    rw [WordMetric.metric_nat] at hm
    exact ((Nat.le_max_left _ _).trans hm).trans h
  have hm : ShortcutPipeline.m p≤2^b := by
    have hm := Growth.MetricPath.le (u := fun z : MatchingWords.Input => z.2.1.2.2.2.1) x
    rw [WordMetric.metric_nat] at hm
    exact ((Nat.le_max_left _ _).trans hm).trans h
  have hspan : ShortcutPipeline.span p+1≤2^(b+2) := by
    unfold ShortcutPipeline.span
    rw [pow_add]; simp only [Nat.reducePow]
    have ho : 1≤2^b := Nat.one_le_two_pow
    omega
  exact ⟨Nat.add_le_add_right (Nat.clog_le_of_le_pow hspan) 1, Nat.clog_le_of_le_pow hn⟩

-- Sketch: Apply the sparse matching theorem at the width of the
-- actual computed request. The coefficient is a fixed natural
-- constant since only a fixed number of compiled stages intervene.
theorem matching_sparse : ∃ A : Nat, ∀ (x : Input) (b : Nat),
    inputMetric x≤2^b →
    MatchingWords.work (matchingRequest x)≤
      A*(b+1)^2*(NaturalWeightsWords.n (LocalRoundWords.graph x.1)+
        NaturalWeightsWords.m (LocalRoundWords.graph x.1)+1) := by
  obtain ⟨C₀,d₀,hbits⟩ := matching_bits
  obtain ⟨C,d,hwork⟩ := MatchingWords.price_sparse
  let S := C₀+2*d₀+3
  refine ⟨coefficient C d S,?_⟩
  intro x b hx
  let z := C₀+d₀*(b+2)
  let a := matchingRequest x
  have ha : inputMetric a≤2^z := hbits x b hx
  obtain ⟨hl,hn⟩ := request_logs a ha
  have ha' : inputMetric a≤2^(z+2) := ha.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hwork' := hwork a (z+2) ha' (by omega) (by omega)
  have hf : fee C d (z+2)≤coefficient C d S*(b+1)^2 := fee_le (by unfold S z; nlinarith)
  have hdim : ShortcutPipeline.span (MatchingWords.dim a)=
      NaturalWeightsWords.n (LocalRoundWords.graph x.1)+NaturalWeightsWords.m (LocalRoundWords.graph x.1)+1 := rfl
  rw [← hdim]
  exact hwork'.trans (Nat.mul_le_mul_right _ hf)

-- Sketch: The other guarded commit charges are explicitly linear
-- in the retained graph and allocated history stride.
theorem commit_sparse : ∃ A : Nat, ∀ (x : Input) (b : Nat),
    inputMetric x≤2^b →
    commitWork (LocalRoundWords.commitPrepare (before x)).1≤
      (A*(b+1)^2+40)*(NaturalWeightsWords.n (LocalRoundWords.graph x.1)+
        NaturalWeightsWords.m (LocalRoundWords.graph x.1)+1)+
      5*HistoryReplay.stride (LocalRoundWords.hist x.1) := by
  obtain ⟨A,hA⟩ := matching_sparse
  refine ⟨A,?_⟩
  intro x b hx
  have hm := hA x b hx
  let n := NaturalWeightsWords.n (LocalRoundWords.graph x.1)
  let m := NaturalWeightsWords.m (LocalRoundWords.graph x.1)
  let z := HistoryReplay.stride (LocalRoundWords.hist x.1)
  change 9*n+3*m+17+MatchingWords.work (matchingRequest x)+(5*z+14)+2≤
    (A*(b+1)^2+40)*(n+m+1)+5*z
  rw [Nat.add_mul]
  change MatchingWords.work (matchingRequest x)≤A*(b+1)^2*(n+m+1) at hm
  omega

end BlockFlow.Impl.CMGGame.LocalGuardRound
