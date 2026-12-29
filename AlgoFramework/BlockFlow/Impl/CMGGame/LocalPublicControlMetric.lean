import BlockFlow.Impl.CMGGame.LocalPublicForm
import BlockFlow.Impl.Level.EnvelopeMetric
import BlockFlow.Impl.Finite.RationalService
import Engine.WordMetricRows

/-! Every scalar in the actual public setup control fits the
hierarchy magnitude cap. The numerical word sizes and the
three directed iteration counts are all included. -/
namespace BlockFlow.Impl.CMGGame.LocalReplayData

open Engine Engine.RationalWords BlockFlow.Gen BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.Level BlockFlow.Impl.Fair BlockFlow.Impl.Hierarchy PairWords
open BlockFlow.Impl.Finite.RationalService (width_fits)
open LocalSetupWords

attribute [local irreducible] rationalConstants cmgGrid hierarchyWidthPolynomial
  fairInputBits beforeFairBits publicNodeBits publicCounts roundBound depthBound
  ScheduleFormula.fairWidth Trace.fairMassBits

private theorem control_fit_tuple {C D T H F U N k K M W : Nat} (v : Constants ℚ)
    (hD : D≤C) (hT : T≤C) (hH : H≤C) (hF : F≤C) (hU : U≤C)
    (hv : WordMetric.Fits C (ConstantsWords.encode v))
    (hN : N≤C) (hk : k≤C) (hK : K≤C) (hM : M≤C) (hW : W≤C) :
    WordMetric.Fits C ((D,T,H,F,U,ConstantsWords.encode v,N,k,K,M,W) : Control) :=
  WordMetric.prod (WordMetric.nat hD) (WordMetric.prod (WordMetric.nat hT)
    (WordMetric.prod (WordMetric.nat hH) (WordMetric.prod (WordMetric.nat hF)
    (WordMetric.prod (WordMetric.nat hU) (WordMetric.prod hv
    (WordMetric.prod (WordMetric.nat hN) (WordMetric.prod (WordMetric.nat hk)
    (WordMetric.prod (WordMetric.nat hK) (WordMetric.prod (WordMetric.nat hM) (WordMetric.nat hW))))))))))

theorem public_control_fits {D B r q T depth L W : Nat}
    (hDb : D≤2^q) (hT : T≤roundBound B r) (hd : depth≤depthBound B r)
    (hL : L≤levelCountBound B) (hW : hierarchyWidthPolynomial B r q≤W) :
    WordMetric.Fits (2^W) (publicControl D B r q T depth L) := by
  let H := hierarchyWidthPolynomial B r q
  let v := fairInputBits B r q
  let b := beforeFairBits B r q
  let a := publicCounts B r
  let w := ScheduleFormula.fairWidth v (fairOverlap B) a
  have hf : ((a.outer≤H ∧ a.residual≤H ∧ a.correction≤H) ∧
      logCount B≤H ∧ roundBound B r≤H ∧ depthBound B r≤H ∧ fairOverlap B≤H ∧
      b≤H ∧ v≤H) ∧ Trace.fairMassBits v a≤H ∧ publicFairBits B r q≤H ∧ w≤H ∧
      publicFairOutputBits B r q≤H ∧ publicNodeBits B r q≤H ∧ H≤H := by
    simpa only [EnvelopeWords.source,Counts.encode,WordMetric.prod_iff,WordMetric.nat_iff] using
      EnvelopeCaps.source_fits B r q
  have hb : b≤W := hf.1.2.2.2.2.2.1.trans hW
  have hq : q≤b := by unfold b beforeFairBits; omega
  have hD : D≤2^W := hDb.trans (Nat.pow_le_pow_right (by decide) (hq.trans hb))
  have htw : T≤2^W := (hT.trans (hf.1.2.2.1.trans hW)).trans Nat.lt_two_pow_self.le
  have hdw : depth≤2^W := (hd.trans (hf.1.2.2.2.1.trans hW)).trans Nat.lt_two_pow_self.le
  have hg : cmgGrid B r T≤2^W := by
    unfold cmgGrid
    have he := cmgGridBits_le B r T hT
    have hp : gridWidthPolynomial B r≤b := by unfold b beforeFairBits; omega
    exact Nat.pow_le_pow_right (by decide) (he.trans (hp.trans hb))
  have hU : 2^H≤2^W := Nat.pow_le_pow_right (by decide) hW
  have hN : a.outer≤2^W := (hf.1.1.1.trans hW).trans Nat.lt_two_pow_self.le
  have hk : a.residual≤2^W := (hf.1.1.2.1.trans hW).trans Nat.lt_two_pow_self.le
  have hK : a.correction≤2^W := (hf.1.1.2.2.trans hW).trans Nat.lt_two_pow_self.le
  have hM : 2^(Trace.fairMassBits v a)≤2^W := Nat.pow_le_pow_right (by decide) (hf.2.1.trans hW)
  have hw : 2^w≤2^W := Nat.pow_le_pow_right (by decide) (hf.2.2.2.1.trans hW)
  have hconst := publicConstants_bound (B := B) (r := r) (q := q) hT hd hL
  have hRat {x : ℚ} (h : RatWidth b x) : WordMetric.Fits (2^W) (encode x) :=
    WordMetric.ratio (width_fits h) (Nat.pow_le_pow_right (by decide) hb)
  have hv : WordMetric.Fits (2^W) (ConstantsWords.encode (rationalConstants T depth L)) :=
    WordMetric.prod (hRat hconst.phi) (WordMetric.prod (hRat hconst.eps)
      (WordMetric.prod (hRat hconst.roundQ) (hRat hconst.repairQ)))
  exact control_fit_tuple (v := rationalConstants T depth L) hD htw hdw hg hU hv hN hk hK hM hw

end BlockFlow.Impl.CMGGame.LocalReplayData
