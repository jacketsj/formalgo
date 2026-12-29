import BlockFlow.Impl.BuildRat.BlockWidthTrace
import BlockFlow.Impl.BuildRat.SweepWidthTrace
import BlockFlow.Impl.BuildRat.PrefixWidthTrace
import BlockFlow.Impl.Build.DataWork

/-! All actual elementary scalar requests in the measured rational
sparse builder have linear width. The original residual and local
coefficient traces supply the first phases. The cut scan is bounded
by its actual sparse capacity. The final prefix trace is bounded
from the successful returned payload, without using a hypothetical
arithmetic oracle bound. -/

namespace BlockFlow.Impl.BuildRat
open Engine BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.BuildWords
open BlockFlow.Impl.Finite.Serialization.PayloadWords

variable {A B : Type}

private theorem traceKnown {T : Nat} {p : Method (OpRet ℚ) A} {f : A → Method (OpRet ℚ) B}
    {a : A} {z : B} (he : evalRat (p >>= f) = some z) (hp : RatWidthTrace T p)
    (ha : evalRat p = some a) (hf : evalRat (f a) = some z → RatWidthTrace T (f a)) :
    RatWidthTrace T (p >>= f) := by
  apply hp.atValue ha
  apply hf
  simpa only [evalRat_bind,ha,Option.bind_some] using he

private theorem traceSuccess {T : Nat} {p : Method (OpRet ℚ) A} {f : A → Method (OpRet ℚ) B}
    {z : B} (he : evalRat (p >>= f) = some z) (hp : RatWidthTrace T p)
    (hf : ∀ a, evalRat p = some a → evalRat (f a) = some z → RatWidthTrace T (f a)) :
    RatWidthTrace T (p >>= f) := by
  rw [evalRat_bind] at he
  obtain ⟨a,ha,hz⟩ := Option.bind_eq_some_iff.mp he
  exact hp.atValue ha (hf a ha hz)

def builderTraceWidth (W V C : Nat) : Nat :=
  max (sweepTraceWidth W V) (max (f0Width (coefficientWidth W)) (4*C+2))

private theorem const_trace {T : Nat} {a : ℚ} (ha : RatWidth T a) :
    RatWidthTrace T (l3a_const a : Method (OpRet ℚ) ℚ) := RatTrace.ask ha rfl

variable {n m J L K P D W V C S : Nat}
variable {x : IpmIn ℚ n m J L K}

/-- The exact successful builder run has only bounded operand queries.
The list sizes and injective block map are structural premises of the
reduced layout; the returned payload's width was proved independently. -/
theorem data_trace (h : SourceWidth x P D W)
    (hi : ∀ v, (x.inc v).length ≤ 2^W) (hj : ∀ j, (x.members j).length ≤ 2^W)
    (hg : ∀ j, x.groupSize j ≤ 2^W) (hblock : Function.Injective (l3a_blockOfCoord x))
    (hcap : Build.capacity x ≤ 2^V) (hC : W+1 ≤ C)
    {z : SysData ℚ (m+(m+J)) (L+J) (m+(m+K)) × FCoefs ℚ (m+(m+J))}
    (he : evalRat (Build.data x) = some z) (hp : PackWidth z.1 z.2 S C) :
    RatWidthTrace (builderTraceWidth W V C) (Build.data x) := by
  let T := builderTraceWidth W V C
  have hST : sweepTraceWidth W V ≤ T := le_max_left _ _
  have hFT : f0Width (coefficientWidth W) ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hPT : 4*C+2 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hW : W ≤ T := by unfold sweepTraceWidth CutWidth.traceWidth at hST; omega
  have h3 : 3 ≤ T := by unfold sweepTraceWidth CutWidth.traceWidth at hST; omega
  have hdenT : 4*W+1 ≤ T := by unfold sweepTraceWidth CutWidth.traceWidth at hST; omega
  have hcoefT : coefficientWidth W ≤ T := by unfold f0Width at hFT; omega
  have hzero : RatWidth 3 (0 : ℚ) := by norm_num [RatWidth]
  have hone : RatWidth 3 (1 : ℚ) := by norm_num [RatWidth]
  have hneg : RatWidth 3 (-1 : ℚ) := by norm_num [RatWidth]
  have hfour : RatWidth 3 (4 : ℚ) := by norm_num [RatWidth]
  have hquarter : RatWidth 3 (1/4 : ℚ) := by norm_num [RatWidth]
  have hd := h.alpha_width.mul h.step_width
  let d := x.alpha*x.h
  have hd' : RatWidth (4*W+1) d := hd.mono (by omega)
  let b := BalanceBatch.exactResidual x
  let u := CapacityBatch.exactResidual x
  let l := LoadBatch.exactResidual x
  let f := coefficientVal x d
  let sums (c : Fin (m+(m+J))) := |(f c).1*((f c).2.1-(f c).2.2)|
  have hres := residualCaps h hi hj
  have hf (c : Fin (m+(m+J))) := coefficient_trace h d hd' hg c
  have hs (c : Fin (m+(m+J))) := f0_trace (hf c).2.1 (hf c).2.2.1 (hf c).2.2.2
  unfold Build.data at he ⊢
  refine traceKnown he (const_trace (hzero.mono h3)) rfl ?_
  intro he
  refine traceKnown he (const_trace (hone.mono h3)) rfl ?_
  intro he
  refine traceKnown he (const_trace (hneg.mono h3)) rfl ?_
  intro he
  refine traceKnown he (const_trace (hfour.mono h3)) rfl ?_
  intro he
  refine traceKnown he (const_trace (hquarter.mono h3)) rfl ?_
  intro he
  refine traceKnown he (RatTrace.ask (P := OpWidth T) (q := .mul x.alpha x.h)
    ⟨h.alpha_width.mono hW,h.step_width.mono hW⟩ rfl) (show evalRat (l3a_mul x.alpha x.h) = some d from rfl) ?_
  intro he
  have hbTrace : RatWidthTrace T (Build.gather (fun v => l3a_resBalVertex x 0 v) 0) :=
    RatTrace.gather (fun v => ratWidthTrace_mono (balance_trace h v (hi v)) (by omega))
  have hbEval : evalRat (Build.gather (fun v => l3a_resBalVertex x 0 v) 0) = some b :=
    evalRat_gather (BalanceBatch.eval_residual x)
  refine traceKnown he hbTrace hbEval ?_
  intro he
  have huTrace : RatWidthTrace T (Build.gather (l3a_resCap x) 0) :=
    RatTrace.gather (fun e => ratWidthTrace_mono (capacity_trace h e) (by unfold sweepTraceWidth CutWidth.traceWidth at hST; omega))
  have huEval : evalRat (Build.gather (l3a_resCap x) 0) = some u :=
    evalRat_gather (CapacityBatch.eval_residual x)
  refine traceKnown he huTrace huEval ?_
  intro he
  have hlTrace : RatWidthTrace T (Build.gather (fun j => l3a_resLoadVertex x 0 j) 0) :=
    RatTrace.gather (fun j => ratWidthTrace_mono (load_trace h j (hj j)) (by omega))
  have hlEval : evalRat (Build.gather (fun j => l3a_resLoadVertex x 0 j) 0) = some l :=
    evalRat_gather (LoadBatch.eval_residual x h)
  refine traceKnown he hlTrace hlEval ?_
  intro he
  have hfTrace : RatWidthTrace T (Build.gather (l3a_coefAt x 1 d) (0,0,0)) :=
    RatTrace.gather (fun c => ratWidthTrace_mono (hf c).1 hcoefT)
  have hfEval : evalRat (Build.gather (l3a_coefAt x 1 d) (0,0,0)) = some f :=
    evalRat_gather (eval_coefficient (x := x) d)
  refine traceKnown he hfTrace hfEval ?_
  intro he
  have hsTrace : RatWidthTrace T (Build.gather (fun c => l3a_f0Coord (f c).1 (f c).2.1 (f c).2.2) 0) :=
    RatTrace.gather (fun c => ratWidthTrace_mono (hs c).1 hFT)
  have hsEval : evalRat (Build.gather (fun c => l3a_f0Coord (f c).1 (f c).2.1 (f c).2.2) 0) = some sums :=
    evalRat_gather (fun c => eval_f0 (f c).1 (f c).2.1 (f c).2.2)
  refine traceKnown he hsTrace hsEval ?_
  intro he
  have hblockTrace := blocks_trace hblock (fun c => ((hs c).2).mono hFT) (hzero.mono h3)
  refine traceSuccess he hblockTrace ?_
  intro f0 _ he
  have hsweep : RatWidthTrace T (Build.sweeps x 0 4 (1/4) b u l) := by
    rw [← Build.sweepsWork_erase]
    exact (ratWidthTrace_mono (sweepsWork_trace h hres hcap) hST).map Charged.value
  refine traceSuccess he hsweep ?_
  intro s _ he
  rw [← Build.finishWork_erase,BuildRat.eval_map] at he
  obtain ⟨z',hz',hzval⟩ := Option.map_eq_some_iff.mp he
  have hp' : PackWidth z'.value.1 z'.value.2 S C := by rw [hzval]; exact hp
  have hn : RatWidth C (-1 : ℚ) := by
    have hpow : 1 < 2^C := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 0 < C)
    have h1 : RatWidth C (1 : ℚ) := by simpa [RatWidth] using hpow
    exact h1.neg
  have ht := finishWork_trace hz' hp' hn (h.step_width.mono (by omega))
  rw [← Build.finishWork_erase]
  exact (ratWidthTrace_mono ht hPT).map Charged.value

/-- The exact measured builder has the same trace after erasing pure
structural charges. -/
theorem build_trace (h : SourceWidth x P D W)
    (hi : ∀ v, (x.inc v).length ≤ 2^W) (hj : ∀ j, (x.members j).length ≤ 2^W)
    (hg : ∀ j, x.groupSize j ≤ 2^W) (hblock : Function.Injective (l3a_blockOfCoord x))
    (hcap : Build.capacity x ≤ 2^V) (hC : W+1 ≤ C)
    {z : Charged (SysData ℚ (m+(m+J)) (L+J) (m+(m+K)) × FCoefs ℚ (m+(m+J)))}
    (he : build x = some z) (hp : PackWidth z.value.1 z.value.2 S C) :
    RatWidthTrace (builderTraceWidth W V C) (Build.dataWork x) := by
  have he' : evalRat (Build.data x) = some z.value := by
    rw [← Build.dataWork_erase,BuildRat.eval_map]
    exact congrArg (Option.map Charged.value) he
  apply RatTrace.of_map Charged.value
  rw [Build.dataWork_erase]
  exact data_trace h hi hj hg hblock hcap hC he' hp

end BlockFlow.Impl.BuildRat
