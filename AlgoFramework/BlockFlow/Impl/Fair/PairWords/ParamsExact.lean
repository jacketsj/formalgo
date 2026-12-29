import BlockFlow.Impl.Fair.PairWords.Params
import BlockFlow.Impl.Fair.Pair
import BlockFlow.Impl.Fair.TracePair
import BlockFlow.Impl.Finite.RationalServiceBound
import BlockFlow.Impl.BuildRat.Measured

/-! Exact shared fair-pair parameters. The literal natural product
24*N is a canonical integer word; the remaining three scalar
operations have additive rational widths. -/
namespace BlockFlow.Impl.Fair.PairWords.Params
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.Finite.RationalService (width_fits)

def sourceInput (ε q : ℚ) (N C : Nat) : Input := (C,encode ε,encode q,N)

/-- The original denominator is a product; division remains total
on zero denominators. -/
theorem source_eval (ε q : ℚ) (N : Nat) :
    evalRat (pairParamsM ε q N)=some (ε/4,ε/((24*(N:ℚ))*q)) := by
  simp [pairParamsM,evalRat_bind,evalRat_ask,replyRat,BuildRat.eval_map]

private theorem natWord_eq (v : Nat) : natWord v=encode (v:ℚ) := by
  simp [natWord,encode,MachineKit.Signed.domain_encode,MachineKit.Signed.pos,MachineKit.Signed.neg]

private theorem inside {a : ℚ} {b B C : Nat} (h : RatWidth b a) (hb : b ≤ B) (hc : 2^B ≤ C) :
    Guard.within C (encode a) :=
  Guard.within_of_fits (width_fits h) ((Nat.pow_le_pow_right (by decide) hb).trans hc)

private theorem div_run {a b : ℚ} {w v B C : Nat} (ha : RatWidth w a) (hb : RatWidth v b)
    (h : w+v ≤ B) (hc : 2^B ≤ C) :
    Guard.run (C,4,encode a,encode b)=(1,encode (a/b),0) := by
  have hdiv : RatWidth (w+v) (a/b) := by rw [div_eq_mul_inv]; exact ha.mul_tight hb.inv
  rw [Guard.run_exact (inside ha (by omega) hc) (inside hb (by omega) hc)]
  · simp [Service.reply,Service.scalar,div_encode]
  · simpa [Service.reply,Service.scalar,div_encode] using inside hdiv h hc

private theorem mul_run {a b : ℚ} {w v B C : Nat} (ha : RatWidth w a) (hb : RatWidth v b)
    (h : w+v ≤ B) (hc : 2^B ≤ C) :
    Guard.run (C,3,encode a,encode b)=(1,encode (a*b),0) := by
  rw [Guard.run_exact (inside ha (by omega) hc) (inside hb (by omega) hc)]
  · simp [Service.reply,Service.scalar,mul_encode]
  · simpa [Service.reply,Service.scalar,mul_encode] using inside (ha.mul_tight hb) h hc

/-- The computed parameters are exactly those of the source method
and both fit the chosen retained parameter width. -/
theorem output_source {ε q : ℚ} {w v N B C : Nat}
    (he : RatWidth w ε) (hq : RatWidth w q) (hn : N ≤ 2^v)
    (hB : 2*w+v+6 ≤ B) (hC : 2^B ≤ C) :
    let θ := ε/4
    let η := ε/((24*(N:ℚ))*q)
    output (sourceInput ε q N C)=(encode θ,encode η) ∧
      evalRat (pairParamsM ε q N)=some (θ,η) ∧ RatWidth B θ ∧ RatWidth B η := by
  intro θ η
  have h4 : RatWidth 3 (4:ℚ) := by unfold RatWidth; decide
  have hN : RatWidth (v+6) ((24*(N:ℚ))) := by
    have hh : 24*N ≤ 2^(v+5) := by
      rw [pow_add]
      exact (Nat.mul_le_mul (show 24≤2^5 by decide) hn).trans_eq (Nat.mul_comm _ _)
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using RatWidth.ofNat hh
  have ht : RatWidth (w+3) θ := by unfold θ; rw [div_eq_mul_inv]; exact he.mul_tight h4.inv
  have hden := hN.mul_tight hq
  have heta : RatWidth (w+(v+6+w)) η := by unfold η; rw [div_eq_mul_inv]; exact he.mul_tight hden.inv
  have hθ : Guard.run (thetaQuery (sourceInput ε q N C))=(1,encode θ,0) := by
    unfold thetaQuery sourceInput
    rw [natWord_eq]
    exact div_run he h4 (by omega) hC
  have hd : Guard.run (denomQuery (theta (sourceInput ε q N C)))=
      (1,encode (24*(N:ℚ)*q),0) := by
    unfold denomQuery theta sourceInput
    rw [natWord_eq]
    have hp : ((24*N:Nat):ℚ)=24*(N:ℚ) := by push_cast; rfl
    rw [hp]
    exact mul_run hN hq (by omega) hC
  have hh : Guard.run (etaQuery (denom (theta (sourceInput ε q N C))))=(1,encode η,0) := by
    unfold etaQuery denom
    rw [hd]
    change Guard.run (C,4,encode ε,encode (24*(N:ℚ)*q))=_
    exact div_run he hden (by omega) hC
  refine ⟨?_,source_eval ε q N,ht.mono (by omega),heta.mono (by omega)⟩
  unfold output finish
  rw [hh]
  change ((Guard.run (thetaQuery (sourceInput ε q N C))).2.1,encode η) = _
  rw [hθ]

end BlockFlow.Impl.Fair.PairWords.Params
